module

public import Anderson2D.Comparison.ScreenBand

/-!
# The outer block, (46.6)

The mean Hilbert–Schmidt mass of the block of the probed scattering matrix from the inputs to the
outer annulus and `j` is at most `N^{-9000B}` at every deterministic time of the outer clock,
including its start.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### Distances, tiles and balls on the torus -/

section TorusGeom

variable {L : ℕ} [NeZero L]

/-- The value of `-a`: `0` at `a = 0`, `L - a.val` otherwise. -/
private theorem outerBlock_neg_val (a : ZMod L) :
    (a.val = 0 ∧ (-a).val = 0) ∨ (0 < a.val ∧ (-a).val = L - a.val) := by
  rw [ZMod.neg_val]
  by_cases h : a = 0
  · left; simp [h]
  · right
    simp only [h, ite_false]
    exact ⟨Nat.pos_of_ne_zero (fun h' => h ((ZMod.val_eq_zero a).1 h')), trivial⟩

/-- The value of a sum: `a.val + b.val`, reduced once modulo `L`. -/
private theorem outerBlock_add_val (a b : ZMod L) :
    (a.val + b.val < L ∧ (a + b).val = a.val + b.val) ∨
      (L ≤ a.val + b.val ∧ (a + b).val = a.val + b.val - L) := by
  rcases lt_or_ge (a.val + b.val) L with h | h
  · exact Or.inl ⟨h, ZMod.val_add_of_lt h⟩
  · exact Or.inr ⟨h, ZMod.val_add_of_le h⟩

omit [NeZero L] in
/-- The cyclic distance is symmetric. -/
private theorem outerBlock_cyc_comm (x y : ZMod L) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

/-- The triangle inequality of the cyclic distance. -/
private theorem outerBlock_cyc_triangle (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have hxz : x - z = (x - y) + (y - z) := by ring
  have hzx : z - x = -((x - y) + (y - z)) := by ring
  have hyx : y - x = -(x - y) := by ring
  have hzy : z - y = -(y - z) := by ring
  simp only [cyclicDist, hxz, hzx, hyx, hzy]
  have h1 := outerBlock_neg_val (x - y)
  have h2 := outerBlock_neg_val (y - z)
  have h3 := outerBlock_neg_val ((x - y) + (y - z))
  have h4 := outerBlock_add_val (x - y) (y - z)
  have l1 := ZMod.val_lt (x - y)
  have l2 := ZMod.val_lt (y - z)
  omega

omit [NeZero L] in
/-- Translation invariance of the cyclic distance. -/
private theorem outerBlock_cyc_add (o a b : ZMod L) :
    cyclicDist (o + a) (o + b) = cyclicDist a b := by
  simp only [cyclicDist, add_sub_add_left_eq_sub]

omit [NeZero L] in
/-- The cyclic distance of `d` from `0` is at most `|d|`. -/
private theorem outerBlock_cyc_int_le (d : ℤ) :
    min ((d : ZMod L).val) ((-(d : ZMod L)).val) ≤ d.natAbs := by
  rcases d with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  · rw [Int.cast_negSucc, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by simp [Int.natAbs_negSucc])

omit [NeZero L] in
/-- The cyclic distance of two integers is at most their distance. -/
private theorem outerBlock_cyc_intCast_le (a b : ℤ) :
    cyclicDist (a : ZMod L) (b : ZMod L) ≤ (a - b).natAbs := by
  have h := outerBlock_cyc_int_le (L := L) (a - b)
  have e1 : ((a - b : ℤ) : ZMod L) = (a : ZMod L) - b := by push_cast; ring
  have e2 : -((a : ZMod L) - b) = (b : ZMod L) - a := by ring
  rw [e1, e2] at h
  exact h

omit [NeZero L] in
/-- A displacement by `d` moves a residue by at most `|d|`. -/
private theorem outerBlock_cyc_shift (u : ZMod L) (d : ℤ) :
    cyclicDist u (u + (d : ZMod L)) ≤ d.natAbs := by
  have h := outerBlock_cyc_add u ((0 : ℤ) : ZMod L) (d : ZMod L)
  rw [Int.cast_zero, add_zero] at h
  rw [h]
  have := outerBlock_cyc_intCast_le (L := L) 0 d
  simpa using this

omit [NeZero L] in
/-- Residues at cyclic distance `0` are equal. -/
private theorem outerBlock_cyc_eq_zero {x y : ZMod L} (h : cyclicDist x y = 0) : x = y := by
  simp only [cyclicDist] at h
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

omit [NeZero L] in
/-- The max distance is symmetric. -/
private theorem outerBlock_dist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  simp only [torusDist, outerBlock_cyc_comm x.1, outerBlock_cyc_comm x.2]

/-- The triangle inequality of the max distance. -/
private theorem outerBlock_dist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  exact max_le ((outerBlock_cyc_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((outerBlock_cyc_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Distinct candidates `c₀ + (P ℤ)²` lie at distance at least `P` when `P ∣ L`. -/
private theorem outerBlock_cand_sep {P : ℕ} (hPL : P ∣ L) {c₀ o o' : Site L}
    (ho : o ∈ candSet L P c₀) (ho' : o' ∈ candSet L P c₀) (hne : o ≠ o') :
    P ≤ torusDist o o' := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho ho'
  have hcast : ∀ x : ZMod L, ZMod.castHom hPL (ZMod P) x = (x.val : ZMod P) := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hdv : ∀ a b c : ZMod L, P ∣ (a - c).val → P ∣ (b - c).val → P ∣ (a - b).val := by
    intro a b c ha hb
    rw [← ZMod.natCast_eq_zero_iff, ← hcast,
      show a - b = (a - c) - (b - c) by ring, map_sub, hcast, hcast,
      (ZMod.natCast_eq_zero_iff _ _).2 ha, (ZMod.natCast_eq_zero_iff _ _).2 hb, sub_zero]
  have key : ∀ u u' c : ZMod L, P ∣ (u - c).val → P ∣ (u' - c).val → cyclicDist u u' < P →
      u = u' := by
    intro u u' c hu hu' hlt
    have h1 := hdv u u' c hu hu'
    have h2 := hdv u' u c hu' hu
    have hmin : P ∣ cyclicDist u u' := by
      unfold cyclicDist
      rcases min_choice (u - u').val (u' - u).val with h | h <;> rw [h]
      · exact h1
      · exact h2
    exact outerBlock_cyc_eq_zero (Nat.eq_zero_of_dvd_of_lt hmin hlt)
  by_contra hlt
  rw [not_le] at hlt
  simp only [torusDist, max_lt_iff] at hlt
  exact hne (Prod.ext (key _ _ _ ho.1 ho'.1 hlt.1) (key _ _ _ ho.2 ho'.2 hlt.2))

/-- The tile centre `o(y)` of §46.1.2 is a candidate. -/
private theorem outerBlock_tc_mem (Lc P : ℕ) (c₀ y : Site L) :
    tileCentre Lc P c₀ y ∈ candSet L P c₀ := by
  have key : ∀ u c : ZMod L, P ∣ (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % P : ℕ) : ZMod L) - c).val := by
    intro u c
    set w := u - c + ((50 * Lc : ℕ) : ZMod L) with hw
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((w.val % P : ℕ) : ZMod L) - c =
        ((w.val - w.val % P : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (Nat.mod_le _ _), ZMod.natCast_zmod_val, hw]
      ring
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))]
    exact Nat.dvd_sub_mod _
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, tileCentre]
  exact ⟨key _ _, key _ _⟩

omit [NeZero L] in
/-- Every site lies within `50 L_c` of its tile centre, `P_* = 100 L_c`. -/
private theorem outerBlock_tc_dist {Lc : ℕ} (hLc : 1 ≤ Lc) (c₀ y : Site L) :
    torusDist y (tileCentre Lc (100 * Lc) c₀ y) ≤ 50 * Lc := by
  have key : ∀ u c : ZMod L, cyclicDist u (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) : ℕ) : ZMod L)) ≤ 50 * Lc := by
    intro u c
    set r := (u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) with hr
    have hr1 : r < 100 * Lc := Nat.mod_lt _ (by omega)
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((r : ℕ) : ZMod L) =
        u + (((50 * Lc : ℕ) : ℤ) - (r : ℤ) : ℤ) := by
      push_cast; ring
    rw [e]
    refine (outerBlock_cyc_shift _ _).trans ?_
    omega
  simp only [torusDist, tileCentre]
  exact max_le (key _ _) (key _ _)

/-- A candidate is its own tile centre when `P_* = 100 L_c` divides the side. -/
private theorem outerBlock_tc_self {Lc : ℕ} (hLc : 1 ≤ Lc) (hPL : 100 * Lc ∣ L) {c₀ o : Site L}
    (ho : o ∈ candSet L (100 * Lc) c₀) : tileCentre Lc (100 * Lc) c₀ o = o := by
  by_contra hne
  have h1 := outerBlock_cand_sep hPL (outerBlock_tc_mem Lc (100 * Lc) c₀ o) ho hne
  have h2 := outerBlock_tc_dist hLc c₀ o
  rw [outerBlock_dist_comm] at h2
  omega

/-- The level `l(y) = d(i, o(y))` is within `50 L_c` of `d(i, y)`, `P_* = 100 L_c`. -/
private theorem outerBlock_level {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) (c₀ i y : Site L) :
    (torusDist i y : ℝ) - 50 * Lc ≤ tileLevel Lc P c₀ i y ∧
      (tileLevel Lc P c₀ i y : ℝ) ≤ torusDist i y + 50 * Lc := by
  subst hP
  have h0 := outerBlock_tc_dist hLc c₀ y
  have t1 := outerBlock_dist_triangle i y (tileCentre Lc (100 * Lc) c₀ y)
  have t2 := outerBlock_dist_triangle i (tileCentre Lc (100 * Lc) c₀ y) y
  rw [outerBlock_dist_comm (tileCentre Lc (100 * Lc) c₀ y) y] at t2
  unfold tileLevel
  constructor
  · have : (torusDist i y : ℝ) ≤ torusDist i (tileCentre Lc (100 * Lc) c₀ y) + 50 * Lc := by
      exact_mod_cast t2.trans (by omega)
    linarith
  · exact_mod_cast t1.trans (by omega)

end TorusGeom

/-! ### Measurability and the exposed law -/

section Meas

/-- `(M v_j)_x = M_{xj} c` for `v = c e_j`. -/
private theorem outerBlock_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (Mt : Matrix n n ℂ) (j x : n) (c : ℂ) : (Mt *ᵥ Pi.single j c) x = Mt x j * c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem outerBlock_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem outerBlock_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (outerBlock_meas_det hA).inv.mul (outerBlock_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem outerBlock_meas_arg {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ)
    (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of `G_ξ √a_j e_j` are measurable in (potential, strength). -/
private theorem outerBlock_meas_vec {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ)
    (j x : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      (scatResolvent (torusHam L w.1) (w.2 + γ) E ξ *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x := by
  simp only [outerBlock_mulVec_single]
  refine (outerBlock_meas_inv (outerBlock_meas_arg γ E ξ) x j).mul ?_
  fun_prop

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate and `σ ≥ 0`, all
strengths are nonnegative almost surely. -/
private theorem outerBlock_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (hσ0 : 0 ≤ σ) (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (st : Site L → Measure (ℝ × ℝ)) [∀ z, IsProbabilityMeasure (st z)]
    (hst : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ st, ∀ z, 0 ≤ w.2 z := by
  have : ∀ c, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hcell : ∀ c : Site L, ∀ᵐ cs ∂cellStateLaw μ (st c), 0 ≤ cs.2.1 := by
    intro c
    rw [cellStateLaw, ae_add_measure_iff]
    constructor
    · exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := st c)).ae (hst c)
    · refine (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae (p := fun q : ℝ × ℝ => 0 ≤ q.1) ?_
      rw [ae_dirac_eq]
      simp
  have hpi : ∀ᵐ c ∂(Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)),
      ∀ i, 0 ≤ (c i).2.1 :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun i : candSet L P c₀ => hcell i)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun c : candSet L P c₀ =>
    cellStateLaw μ (st c)) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z =>
      measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  filter_upwards [hprod] with x hx z
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact mul_nonneg hσ0 (hx _)
  · exact le_rfl
  · exact le_rfl

end Meas

/-! ### Constants -/

section Constants

/-- `10⁶ L_c ≤ M` for `M ≥ 40⁵`, `L_c = ⌈M^{1/5}⌉`. -/
private theorem outerBlock_big : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → (10 : ℝ) ^ 6 * cellSide M ≤ M := by
  refine ⟨40 ^ 5, fun M hM => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  set a := M ^ (1 / 5 : ℝ) with ha
  have ha5 : a ^ 5 = M := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have ha40 : 40 ≤ a := by
    have h1 : ((40 : ℝ) ^ 5) ^ (1 / 5 : ℝ) ≤ M ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hM (by norm_num)
    have h2 : ((40 : ℝ) ^ 5) ^ (1 / 5 : ℝ) = 40 := by
      rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    linarith
  have hLc : (cellSide M : ℝ) < a + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
  have h4 : (2560000 : ℝ) ≤ a ^ 4 := by
    have : (40 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha40 4
    norm_num at this ⊢; linarith
  have h5 : a * 2560000 ≤ a * a ^ 4 := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : a ^ 5 = a * a ^ 4 := by ring
  have h7 : (10 : ℝ) ^ 6 * cellSide M ≤ a ^ 5 := by nlinarith
  linarith

/-- The setting of §46 at `M ≥ 2` with `9 log M ≤ K`: `T ≥ 0`, `0 ≤ τ < 1`, `P_* ∣ N`,
`L_c ≥ 1` and `n ≥ 1`. -/
private theorem outerBlock_setting {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
    {n N : ℕ} [NeZero N] (hM : 2 ≤ M) (hCT : 1 ≤ CT)
    (hS : CompSetting κ C₀ C c M Y CT CN τ T cc n N)
    (hK9 : 9 * Real.log M ≤ trialMass M / Y) :
    0 ≤ T ∧ 0 ≤ τ ∧ τ < 1 ∧ candPeriod M ∣ N ∧ 1 ≤ cellSide M ∧ 1 ≤ n := by
  obtain ⟨-, hn, -, hN, hT, hτ⟩ := hS
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hKpos : 0 < trialMass M / Y := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  refine ⟨by rw [hT]; exact mul_nonneg (by linarith) hKpos.le,
    by rw [hτ]; exact (Real.exp_pos _).le,
    ?_, by rw [hN]; unfold refSide; exact dvd_mul_right _ _,
    Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _), hn⟩
  rw [hτ, Real.exp_lt_one_iff, neg_lt_zero]
  unfold passTime
  rw [← hN]
  have h1 : 0 ≤ Real.log (10 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have h2 : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) hKpos
  positivity

/-- `M ≤ h` when `M ≥ 1`, `M⁴ ≤ N` and `N^{1/3} ≤ h`. -/
private theorem outerBlock_h_ge {M h : ℝ} {N : ℕ} (hM : 1 ≤ M) (hM4N : M ^ 4 ≤ (N : ℝ))
    (hh : (N : ℝ) ^ (1 / 3 : ℝ) ≤ h) : M ≤ h := by
  have hM0 : 0 ≤ M := by linarith
  have h3 : M ^ 3 ≤ (N : ℝ) := le_trans (pow_le_pow_right₀ hM (by norm_num)) hM4N
  have h1 : (M ^ 3) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have h2 : (M ^ 3) ^ (1 / 3 : ℝ) = M := by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hM0 (by norm_num)
  linarith

/-- The exponent bookkeeping of the outer block: for `c ≤ N²`, `M ≤ N` and `N ≥ 10²⁶`,
`c · 8 N^{-10⁷} + 2 (12 √M N² N^{-10⁶}) ≤ N^{-9·10⁵}`. -/
private theorem outerBlock_arith {n m c : ℝ} (hn : (10 : ℝ) ^ 26 ≤ n) (hmn : m ≤ n)
    (hc : c ≤ n ^ 2) :
    c * (8 * n ^ (-(10000000 : ℝ))) + 2 * (12 * Real.sqrt m * n ^ 2 * n ^ (-(1000000 : ℝ))) ≤
      n ^ (-(900000 : ℝ)) := by
  have hn32 : (32 : ℝ) ≤ n := by linarith [show (32 : ℝ) ≤ 10 ^ 26 by norm_num]
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hsq : Real.sqrt m ≤ n :=
    Real.sqrt_le_iff.2 ⟨hn0.le, by nlinarith⟩
  set a : ℝ := n ^ (-(1000000 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hn0 _
  have e7 : n ^ (-(10000000 : ℝ)) ≤ a :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have e7' : 0 ≤ n ^ (-(10000000 : ℝ)) := (Real.rpow_pos_of_pos hn0 _).le
  have hb : n ^ (-(900000 : ℝ)) = a * n ^ (100000 : ℝ) := by
    rw [ha, ← Real.rpow_add hn0]; norm_num
  have h4 : n ^ 4 ≤ n ^ (100000 : ℝ) := by
    calc n ^ 4 = n ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast n 4).symm
      _ ≤ n ^ (100000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have k1 : c * (8 * n ^ (-(10000000 : ℝ))) ≤ n ^ 2 * (8 * a) :=
    mul_le_mul hc (by linarith) (by positivity) (by positivity)
  have k2 : 2 * (12 * Real.sqrt m * n ^ 2 * a) ≤ 2 * (12 * n * n ^ 2 * a) := by
    gcongr
  have hn2 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn3 : 32 * n ^ 3 ≤ n ^ 4 := by nlinarith [pow_pos hn0 3]
  calc c * (8 * n ^ (-(10000000 : ℝ))) + 2 * (12 * Real.sqrt m * n ^ 2 * n ^ (-(1000000 : ℝ)))
      ≤ n ^ 2 * (8 * a) + 2 * (12 * n * n ^ 2 * a) := add_le_add k1 k2
    _ ≤ a * n ^ 4 := by nlinarith [mul_pos ha0 (pow_pos hn0 3)]
    _ ≤ a * n ^ (100000 : ℝ) := mul_le_mul_of_nonneg_left h4 ha0.le
    _ = n ^ (-(900000 : ℝ)) := hb.symm

end Constants
/-! ### The block through the resolvent -/

section Block

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem outerBlock_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem outerBlock_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, outerBlock_hop_transpose, Matrix.diagonal_transpose]

/-- Off the diagonal, the entry of `S_ξ` is `2i √a_y G_{yx} √a_x`, so its squared modulus is
`4 a_y |v_y|²` for `v = G (√a_x e_x)`. -/
private theorem outerBlock_entry {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E ξ : ℝ) {x y : Site N} (hxy : x ≠ y) :
    ‖scatMatrix H a E ξ x y‖ ^ 2 =
      4 * a y * ‖(scatResolvent H a E ξ *ᵥ Pi.single x ((Real.sqrt (a x) : ℝ) : ℂ)) y‖ ^ 2 := by
  have hsym := congrFun (congrFun (scatMatrix_transpose hH a E ξ) x) y
  simp only [Matrix.transpose_apply] at hsym
  rw [← hsym, outerBlock_mulVec_single]
  have hent : scatMatrix H a E ξ y x = 2 * Complex.I *
      (((Real.sqrt (a y) : ℝ) : ℂ) * scatResolvent H a E ξ y x *
        ((Real.sqrt (a x) : ℝ) : ℂ)) := by
    simp [scatMatrix, hxy.symm, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_assoc]
  rw [hent]
  have hy : ‖((Real.sqrt (a y) : ℝ) : ℂ)‖ ^ 2 = a y := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ha y)]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  simp only [norm_mul, Complex.norm_I, mul_one, h2]
  calc (2 * (‖((Real.sqrt (a y) : ℝ) : ℂ)‖ * ‖scatResolvent H a E ξ y x‖ *
          ‖((Real.sqrt (a x) : ℝ) : ℂ)‖)) ^ 2
      = 4 * ‖((Real.sqrt (a y) : ℝ) : ℂ)‖ ^ 2 *
          (‖scatResolvent H a E ξ y x‖ * ‖((Real.sqrt (a x) : ℝ) : ℂ)‖) ^ 2 := by ring
    _ = _ := by rw [hy]

/-- The pointwise bound behind the outer block: for `x ∈ X`, `y ∈ Y` distinct, with every `y ∈ Y`
beyond the cut `t`, the squared entries of `S_0` summed over `X × Y` are at most
`8 Σ_x Σ_{ν(y) ≥ t} (δ + a_y) |v^x_y|²` plus twice the Hilbert–Schmidt distance `‖S_δ - S_0‖²`. -/
private theorem outerBlock_pointwise {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E δ : ℝ) (hδ : 0 ≤ δ) (X Y : Finset (Site N))
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) (lev : Site N → ℝ) (t : ℝ) (hY : ∀ y ∈ Y, t ≤ lev y) :
    ∑ x ∈ X, ∑ y ∈ Y, ‖scatMatrix H a E 0 x y‖ ^ 2 ≤
      8 * (∑ x ∈ X, ∑ y ∈ Finset.univ.filter (fun y => t ≤ lev y),
          (δ + a y) * ‖(scatResolvent H a E δ *ᵥ Pi.single x ((Real.sqrt (a x) : ℝ) : ℂ)) y‖ ^ 2) +
        2 * ∑ x, ∑ y, ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ ^ 2 := by
  classical
  have hrow : ∀ x ∈ X, ∑ y ∈ Y, ‖scatMatrix H a E 0 x y‖ ^ 2 ≤
      8 * (∑ y ∈ Finset.univ.filter (fun y => t ≤ lev y),
          (δ + a y) * ‖(scatResolvent H a E δ *ᵥ Pi.single x ((Real.sqrt (a x) : ℝ) : ℂ)) y‖ ^ 2) +
        2 * ∑ y, ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ ^ 2 := by
    intro x hx
    set V : Site N → ℂ := fun y =>
      (scatResolvent H a E δ *ᵥ Pi.single x ((Real.sqrt (a x) : ℝ) : ℂ)) y with hV
    have hterm : ∀ y ∈ Y, ‖scatMatrix H a E 0 x y‖ ^ 2 ≤
        8 * (a y * ‖V y‖ ^ 2) + 2 * ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ ^ 2 := by
      intro y hy
      have hne := hXY x hx y hy
      have he := outerBlock_entry hH ha E δ hne
      have hn1 : ‖scatMatrix H a E 0 x y‖ ≤ ‖scatMatrix H a E δ x y‖ +
          ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ := by
        have := norm_sub_le (scatMatrix H a E δ x y) ((scatMatrix H a E δ - scatMatrix H a E 0) x y)
        rw [Matrix.sub_apply, sub_sub_cancel] at this
        exact this
      have hq2 : ‖scatMatrix H a E δ x y‖ ^ 2 = 4 * (a y * ‖V y‖ ^ 2) := by
        rw [he, hV]; ring
      have hn0 := norm_nonneg (scatMatrix H a E δ x y)
      have hn2 := norm_nonneg ((scatMatrix H a E δ - scatMatrix H a E 0) x y)
      have hn3 := norm_nonneg (scatMatrix H a E 0 x y)
      nlinarith [sq_nonneg (‖scatMatrix H a E δ x y‖ -
        ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖)]
    have hVnn : ∀ y, 0 ≤ ‖V y‖ ^ 2 := fun y => sq_nonneg _
    calc ∑ y ∈ Y, ‖scatMatrix H a E 0 x y‖ ^ 2
        ≤ ∑ y ∈ Y, (8 * (a y * ‖V y‖ ^ 2) +
            2 * ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 8 * (∑ y ∈ Y, a y * ‖V y‖ ^ 2) +
            2 * ∑ y ∈ Y, ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * (∑ y ∈ Finset.univ.filter (fun y => t ≤ lev y), (δ + a y) * ‖V y‖ ^ 2) +
            2 * ∑ y, ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ ^ 2 := by
          have hsub : ∑ y ∈ Y, a y * ‖V y‖ ^ 2 ≤
              ∑ y ∈ Finset.univ.filter (fun y => t ≤ lev y), (δ + a y) * ‖V y‖ ^ 2 := by
            refine (Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right (by linarith : a y ≤ δ + a y) (hVnn y)).trans ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
              mul_nonneg (add_nonneg hδ (ha y)) (hVnn y)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hY y hy
          exact add_le_add (mul_le_mul_of_nonneg_left hsub (by norm_num))
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (by norm_num))
  calc ∑ x ∈ X, ∑ y ∈ Y, ‖scatMatrix H a E 0 x y‖ ^ 2
      ≤ ∑ x ∈ X, (8 * (∑ y ∈ Finset.univ.filter (fun y => t ≤ lev y), (δ + a y) *
          ‖(scatResolvent H a E δ *ᵥ Pi.single x ((Real.sqrt (a x) : ℝ) : ℂ)) y‖ ^ 2) +
        2 * ∑ y, ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ ^ 2) := Finset.sum_le_sum hrow
    _ = 8 * (∑ x ∈ X, ∑ y ∈ Finset.univ.filter (fun y => t ≤ lev y), (δ + a y) *
          ‖(scatResolvent H a E δ *ᵥ Pi.single x ((Real.sqrt (a x) : ℝ) : ℂ)) y‖ ^ 2) +
        2 * ∑ x ∈ X, ∑ y, ‖(scatMatrix H a E δ - scatMatrix H a E 0) x y‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
          Finset.sum_nonneg fun y _ => sq_nonneg _

end Block

/-- (46.6): `E ‖S_{X, Z_o ∪ {j}}‖²_HS ≤ N^{-9000B}` at every deterministic time
`s ∈ [0, s_*]` of the outer clock, including its start. -/
theorem outer_block {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN →
      0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
      ∀ s ∈ Set.Icc 0 (passTime M CT CN (trialMass M / Y)),
        ∫⁻ w, ENNReal.ofReal (∑ x ∈ insert i P',
            ∑ y ∈ insert j (annulusOut (candPeriod M) c₀ i h),
            ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x y‖ ^ 2)
            ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulusIn (candPeriod M) c₀ i h)
              (annulusOut (candPeriod M) c₀ i h) s ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(900000 : ℝ))) := by
  obtain ⟨D₂₁, hsb⟩ := screen_band hK
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := hK
  refine ⟨max D₂₁ (2 * C₀ + 5), fun D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hsb D₂ (le_of_max_le_left hD₂) CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hea⟩ := exposed_average hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁
    (le_of_max_le_right hD₂) hDb
  obtain ⟨M₃, hcs⟩ := Filter.eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₄, hbig⟩ := outerBlock_big
  refine ⟨max (max M₁ M₂) (max M₃ (max M₄ 2)), fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ i j hfree h
    hh1 hh2 hij P' hP' s hs => ?_⟩
  obtain ⟨⟨hM1, hM2⟩, hM3, hM4, hM5⟩ := by simpa only [max_le_iff] using hM
  obtain ⟨-, -, -, -, hM4N, h26, -, hK9, -⟩ := hcs M hM3 Y hY1 hY2
  obtain ⟨hT0, hτ0, hτ1, hPL, hLc, hn⟩ := outerBlock_setting hM5 hCT hS hK9
  have hadm := hS.1
  have hN : N = refSide M CN (trialMass M / Y) := hS.2.2.2.1
  rw [← hN] at hM4N h26
  have hM0 : 0 < M := by linarith
  have hM1' : (1 : ℝ) ≤ M := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hMN : M ≤ N := (le_self_pow₀ hM1' (by norm_num)).trans hM4N
  have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hh1
  have hhL : (10 : ℝ) ^ 6 * cellSide M ≤ h :=
    (hbig M hM4).trans (outerBlock_h_ge hM1' hM4N hh1)
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hLc
  have hσ0 : 0 < markProb M := Real.exp_pos _
  -- the statuses and the law
  have hst := fun c => stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0
    (P' ∪ annulusIn (candPeriod M) c₀ i h) (annulusOut (candPeriod M) c₀ i h) hs.1 c
  set st := stageStatus χ M τ T n (P' ∪ annulusIn (candPeriod M) c₀ i h)
    (annulusOut (candPeriod M) c₀ i h) s with hstdef
  have hstp : ∀ z, IsProbabilityMeasure (st z) := fun z => (hst z).1
  have hst0 : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1 := fun z => (hst z).2
  have hband := (hM₁ M hM1 Y hY1 hY2 cc τ T n N hS c₀ i j hfree h hh1 hh2 hij P' hP').2.2 s hs
  change ∫⁻ w, ENNReal.ofReal (∑ x ∈ insert i P',
      ∑ y ∈ insert j (annulusOut (candPeriod M) c₀ i h),
      ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x y‖ ^ 2)
      ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤ _
  set μ := stdExposed χ M D₁ D₂ Db cc N c₀ st with hμ
  set δ : ℝ := (N : ℝ) ^ (-(1000000 : ℝ)) with hδdef
  set γ : Site N → ℝ := probeVec i j ((N : ℝ) ^ (-(2 : ℝ))) with hγdef
  set X : Finset (Site N) := insert i P' with hXdef
  set Y' : Finset (Site N) := insert j (annulusOut (candPeriod M) c₀ i h) with hYdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN0 _
  have hγ0 : ∀ z, 0 ≤ γ z := fun z => by
    simp only [hγdef, probeVec]
    split_ifs
    · exact (Real.rpow_pos_of_pos hN0 _).le
    · exact le_rfl
  have hstd : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  have _ := hstp
  have hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ w.2 z :=
    outerBlock_ae_str (P := candPeriod M) c₀ M (markProb M) hσ0.le _ st hst0
  -- the geometry of the inputs and outputs
  have hd0 : ∀ x : Site N, torusDist x x = 0 := fun x => by simp [torusDist, cyclicDist]
  have hXd : ∀ x ∈ X, (torusDist i x : ℝ) ≤ h := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h' | hx'
    · rw [h', hd0]; simpa using hh0.le
    · have := (Finset.mem_inter.1 (hP' hx')).2
      simpa only [maxBall, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hZd : ∀ y ∈ annulusOut (candPeriod M) c₀ i h,
      y ∈ candSet N (candPeriod M) c₀ ∧ 3 * h ≤ (torusDist i y : ℝ) := by
    intro y hy
    simp only [annulusOut, Finset.mem_sdiff] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy1' := hy1
    simp only [annulus, Finset.mem_filter] at hy1'
    refine ⟨hy1'.1, ?_⟩
    by_contra hlt
    exact hy2 (by simp only [annulusIn, Finset.mem_filter]; exact ⟨hy1, not_le.1 hlt⟩)
  have hne : ∀ x ∈ X, ∀ y ∈ Y', x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    have h1 := hXd x hx
    rcases Finset.mem_insert.1 hy with h' | hy'
    · rw [h'] at h1; linarith
    · have := (hZd x hy').2; linarith
  have hlev : ∀ y ∈ Y',
      2.9 * h ≤ ((tileLevel (cellSide M) (candPeriod M) c₀ i y : ℕ) : ℝ) := by
    intro y hy
    rcases Finset.mem_insert.1 hy with h' | hy'
    · rw [h']
      have := (outerBlock_level (rfl : candPeriod M = 100 * cellSide M) hLc c₀ i j).1
      linarith
    · obtain ⟨hyc, hy3⟩ := hZd y hy'
      have hself : tileCentre (cellSide M) (candPeriod M) c₀ y = y :=
        outerBlock_tc_self hLc hPL hyc
      have : tileLevel (cellSide M) (candPeriod M) c₀ i y = torusDist i y := by
        simp only [tileLevel, hself]
      rw [this]; linarith
  -- the integrands
  set G : Site N → Sample N → ℝ := fun x w =>
    ∑ y ∈ Finset.univ.filter (fun y =>
        2.9 * h ≤ ((tileLevel (cellSide M) (candPeriod M) c₀ i y : ℕ) : ℝ)),
      (δ + (w.2 + γ) y) * ‖(scatResolvent (torusHam N w.1) (w.2 + γ) cc.E δ *ᵥ
        Pi.single x ((Real.sqrt ((w.2 + γ) x) : ℝ) : ℂ)) y‖ ^ 2 with hGdef
  set B : Sample N → ℝ := fun w => ∑ x, ∑ y, ‖(scatMatrix (torusHam N w.1) (w.2 + γ) cc.E δ -
    scatMatrix (torusHam N w.1) (w.2 + γ) cc.E 0) x y‖ ^ 2 with hBdef
  have hGfar : ∀ x, ∫⁻ w, ENNReal.ofReal (G x w) ∂μ =
      farAbsorb μ cc.E δ γ (fun y => tileLevel (cellSide M) (candPeriod M) c₀ i y) x (2.9 * h) :=
    fun x => rfl
  have hma : ∀ y, Measurable fun w : Sample N => (w.2 + γ) y := fun y =>
    (measurable_pi_apply y).comp (measurable_snd.add_const γ)
  have hGm : ∀ x, Measurable fun w : Sample N => G x w := fun x =>
    Finset.measurable_sum _ fun y _ => (measurable_const.add (hma y)).mul
      ((outerBlock_meas_vec γ cc.E δ x y).norm.pow_const 2)
  have hG0 : ∀ x w, (∀ z, 0 ≤ w.2 z) → 0 ≤ G x w := fun x w hw =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (add_nonneg hδ.le (add_nonneg (hw y) (hγ0 y))) (sq_nonneg _)
  have hB0 : ∀ w, 0 ≤ B w := fun w =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hpt : ∀ w : Sample N, (∀ z, 0 ≤ w.2 z) →
      ∑ x ∈ X, ∑ y ∈ Y', ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x y‖ ^ 2 ≤
        8 * (∑ x ∈ X, G x w) + 2 * B w := fun w hw =>
    outerBlock_pointwise (outerBlock_ham_transpose w.1)
      (fun z => add_nonneg (hw z) (hγ0 z)) cc.E δ hδ.le X Y' hne
      (fun y => ((tileLevel (cellSide M) (candPeriod M) c₀ i y : ℕ) : ℝ)) (2.9 * h) hlev
  -- the two inputs
  have hF : ∀ x ∈ X, ∫⁻ w, ENNReal.ofReal (G x w) ∂μ ≤
      ENNReal.ofReal ((N : ℝ) ^ (-(10000000 : ℝ))) := fun x hx => hband x hx
  have hB : ∫⁻ w, ENNReal.ofReal (B w) ∂μ ≤ ENNReal.ofReal (12 * Real.sqrt M * (N : ℝ) ^ 2 * δ) :=
    (hea M hM2 cc hadm N hPL c₀ st hstp hst0 γ hγ0 cc.E 0 δ le_rfl hδ).2
  have hcard : (X.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : X.card ≤ N ^ 2 := by
      have := Finset.card_le_univ X
      simpa [Fintype.card_prod, ZMod.card, sq] using this
    exact_mod_cast h1
  calc ∫⁻ w, ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ Y',
        ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x y‖ ^ 2) ∂μ
      ≤ ∫⁻ w, ((∑ x ∈ X, ENNReal.ofReal 8 * ENNReal.ofReal (G x w)) +
          ENNReal.ofReal 2 * ENNReal.ofReal (B w)) ∂μ := by
        refine lintegral_mono_ae (hae.mono fun w hw => ?_)
        have hGs : 0 ≤ ∑ x ∈ X, G x w := Finset.sum_nonneg fun x _ => hG0 x w hw
        have hBw := hB0 w
        calc _ ≤ ENNReal.ofReal (8 * (∑ x ∈ X, G x w) + 2 * B w) :=
              ENNReal.ofReal_le_ofReal (hpt w hw)
          _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_sum_of_nonneg (fun x _ => hG0 x w hw), Finset.mul_sum]
    _ = (∑ x ∈ X, ENNReal.ofReal 8 * ∫⁻ w, ENNReal.ofReal (G x w) ∂μ) +
          ENNReal.ofReal 2 * ∫⁻ w, ENNReal.ofReal (B w) ∂μ := by
        have hm : ∀ x ∈ X, Measurable fun w : Sample N =>
            ENNReal.ofReal 8 * ENNReal.ofReal (G x w) := fun x _ =>
          measurable_const.mul (ENNReal.measurable_ofReal.comp (hGm x))
        rw [lintegral_add_left (Finset.measurable_sum _ hm), lintegral_finsetSum _ hm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hGm x))
    _ ≤ (∑ x ∈ X, ENNReal.ofReal 8 * ENNReal.ofReal ((N : ℝ) ^ (-(10000000 : ℝ)))) +
          ENNReal.ofReal 2 * ENNReal.ofReal (12 * Real.sqrt M * (N : ℝ) ^ 2 * δ) := by
        gcongr with x hx
        exact hF x hx
    _ = ENNReal.ofReal ((X.card : ℝ) * (8 * (N : ℝ) ^ (-(10000000 : ℝ))) +
          2 * (12 * Real.sqrt M * (N : ℝ) ^ 2 * δ)) := by
        have hp1 : (0 : ℝ) ≤ (N : ℝ) ^ (-(10000000 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := (X.card : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := 8) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-(900000 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (outerBlock_arith h26 hMN hcard)

end Anderson2D.Comparison
