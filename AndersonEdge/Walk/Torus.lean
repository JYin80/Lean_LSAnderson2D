module

public import AndersonEdge.Heat.Total
public import AndersonEdge.Walk.Series

/-!
# The path formula on a torus

(9.4) [disp:density:4] at finite volume, at the upper edge, and at the lower edge with the sign of a
winding path.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The right side of (9.4) [disp:density:4], `h⁻² e^{-t c_h} E₀[1_{X_T = 0} exp(h² |{X_s = X_r}|)]`
with `T = t / h²`, on the plane or on a torus. -/
def bridgeTrace (X : Space) (h t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((h ^ 2)⁻¹ * Real.exp (-(t * edgeShift h))) *
    ∫⁻ w in walkReturn X (t / h ^ 2), ENNReal.ofReal (Real.exp (h ^ 2 * walkMeet X (t / h ^ 2) w))
      ∂walkLaw (t / h ^ 2).toNNReal

/-! ### Occupation times -/

/-- The occupation time `L_T(z)` of the site `z` of the torus by the path started at `x`,
§9.2 [ss:density:2]. -/
def torus_occ {l : ℕ} (x : Site l) (T : ℝ) (w : WalkSample) (z : Site l) : ℝ :=
  volume.real {s : ℝ | s ∈ Set.Ioo 0 T ∧ walkSite x (walkPos T w s) = z}

/-- The position is jointly measurable in the sample and the time. -/
private lemma torus_pos_joint (T : ℝ) :
    Measurable fun q : WalkSample × ℝ => walkPos T q.1 q.2 := by
  have h : Measurable fun q : ℕ × ((ℕ → unitInterval) × (ℕ → Fin 4)) × ℝ =>
      walkPos T (q.1, q.2.1) q.2.2 := by
    refine measurable_from_prod_countable_right fun n => ?_
    have hi : ∀ i ∈ Finset.range n, Measurable fun q : ((ℕ → unitInterval) × (ℕ → Fin 4)) × ℝ =>
        if T * (q.1.1 i : ℝ) ≤ q.2 then unitStep (q.1.2 i) else 0 := fun i _ => by
      have h1 : Measurable fun q : ((ℕ → unitInterval) × (ℕ → Fin 4)) × ℝ =>
          T * (q.1.1 i : ℝ) := by fun_prop
      have h2 : Measurable fun q : ((ℕ → unitInterval) × (ℕ → Fin 4)) × ℝ => q.1.2 i := by
        fun_prop
      exact Measurable.ite (measurableSet_le h1 measurable_snd)
        ((measurable_of_countable unitStep).comp h2) measurable_const
    exact Finset.measurable_fun_sum _ hi
  exact h.comp (f := fun q : WalkSample × ℝ => (q.1.1, q.1.2, q.2)) (by fun_prop)

/-- The occupied times of a site form a measurable set, jointly with the sample. -/
private lemma occ_joint {l : ℕ} (x : Site l) (T : ℝ) (z : Site l) :
    MeasurableSet {q : WalkSample × ℝ | q.2 ∈ Set.Ioo 0 T ∧
      walkSite x (walkPos T q.1 q.2) = z} :=
  (measurable_snd measurableSet_Ioo).inter
    (torus_pos_joint T (Set.to_countable {y : Plane | walkSite x y = z}).measurableSet)

/-- The occupied times of a site form a measurable set. -/
private lemma occ_set {l : ℕ} (x : Site l) (T : ℝ) (w : WalkSample) (z : Site l) :
    MeasurableSet {s : ℝ | s ∈ Set.Ioo 0 T ∧ walkSite x (walkPos T w s) = z} :=
  (measurable_const.prodMk measurable_id : Measurable fun s : ℝ => (w, s)) (occ_joint x T z)

/-- The occupation time is a measurable function of the sample. -/
private lemma torus_occ_meas {l : ℕ} (x : Site l) (T : ℝ) (z : Site l) :
    Measurable fun w => torus_occ x T w z :=
  (measurable_measure_prodMk_left (occ_joint x T z)).ennreal_toReal

/-- The occupied times of a site have finite length. -/
private lemma occ_finite {l : ℕ} (x : Site l) (T : ℝ) (w : WalkSample) (z : Site l) :
    volume {s : ℝ | s ∈ Set.Ioo 0 T ∧ walkSite x (walkPos T w s) = z} ≠ ∞ := by
  have h : {s : ℝ | s ∈ Set.Ioo 0 T ∧ walkSite x (walkPos T w s) = z} ⊆ Set.Ioo 0 T :=
    fun _ hs => hs.1
  exact ((measure_mono h).trans_lt measure_Ioo_lt_top).ne

/-- The integral of a function along the path is its sum against the occupation times,
§9.2 [ss:density:2]. -/
private lemma occ_integral {l : ℕ} [NeZero l] (x : Site l) {T : ℝ} (hT : 0 ≤ T) (w : WalkSample)
    (D : Site l → ℝ) :
    ∫ s in (0 : ℝ)..T, D (walkSite x (walkPos T w s)) = ∑ z, D z * torus_occ x T w z := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  let A : Site l → Set ℝ := fun z => {s : ℝ | s ∈ Set.Ioo 0 T ∧ walkSite x (walkPos T w s) = z}
  have h : ∀ s, (Set.Ioo 0 T).indicator (fun s => D (walkSite x (walkPos T w s))) s =
      ∑ z, (A z).indicator (fun _ => D z) s := by
    intro s
    have hA : ∀ z, s ∈ A z → s ∈ Set.Ioo 0 T ∧ walkSite x (walkPos T w s) = z := fun z h => h
    by_cases hs : s ∈ Set.Ioo 0 T
    · rw [Set.indicator_of_mem hs, Finset.sum_eq_single (walkSite x (walkPos T w s))]
      · have h1 : s ∈ A (walkSite x (walkPos T w s)) := ⟨hs, rfl⟩
        rw [Set.indicator_of_mem h1]
      · exact fun z _ hz => Set.indicator_of_notMem (fun h => hz (hA z h).2.symm) _
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Set.indicator_of_notMem hs]
      exact (Finset.sum_eq_zero fun z _ => Set.indicator_of_notMem (fun h => hs (hA z h).1) _).symm
  simp only [h]
  rw [integral_finsetSum _ fun z _ => (integrable_indicator_iff (occ_set x T w z)).2
    (integrableOn_const (occ_finite x T w z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator_const _ (occ_set x T w z), smul_eq_mul, mul_comm, torus_occ]

/-- Two sites of the path on the torus agree when the lifted positions agree modulo the period. -/
private lemma site_same {l : ℕ} (hl : 0 < l) (x : Site l) (y y' : Plane) :
    walkSite x y = walkSite x y' ↔ (Space.torus l hl).same y y' := by
  simp only [walkSite, Space.same, Prod.ext_iff, add_right_inj]

/-- The diagonal of the plane of two times has area zero. -/
private lemma diag_null : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  rw [Measure.volume_eq_prod,
    Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
  refine ae_of_all _ fun s => ?_
  have h : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {s} := by
    ext r; exact eq_comm
  simp only [h, Real.volume_singleton, Pi.zero_apply]

/-- The squares of the occupation times add up to twice the ordered time set of equal positions,
§9.2 [ss:density:2]. -/
private lemma occ_sq {l : ℕ} [NeZero l] (hl : 0 < l) (x : Site l) (T : ℝ) (w : WalkSample) :
    ∑ z, torus_occ x T w z ^ 2 = 2 * walkMeet (Space.torus l hl) T w := by
  let A : Site l → Set ℝ := fun z => {s : ℝ | s ∈ Set.Ioo 0 T ∧ walkSite x (walkPos T w s) = z}
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T ∧
    (Space.torus l hl).same (walkPos T w p.1) (walkPos T w p.2)}
  let S : Set (ℝ × ℝ) := ⋃ z, A z ×ˢ A z
  have hA : ∀ z, MeasurableSet (A z) := occ_set x T w
  have hS : volume S = ∑ z, volume (A z) * volume (A z) := by
    have hd : Pairwise (Function.onFun Disjoint fun z => A z ×ˢ A z) := fun z z' hz =>
      Set.disjoint_left.2 fun p h h' => hz (h.1.2.symm.trans h'.1.2)
    rw [measure_iUnion hd fun z => (hA z).prod (hA z), tsum_fintype]
    exact Finset.sum_congr rfl fun z _ => by rw [Measure.volume_eq_prod, Measure.prod_prod]
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun z => (hA z).prod (hA z)
  have hlt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hmem : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Set.Ioo 0 T ∧ p.2 ∈ Set.Ioo 0 T ∧
      walkSite x (walkPos T w p.1) = walkSite x (walkPos T w p.2) := fun p => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z, h1, h2⟩ := Set.mem_iUnion.1 h
      exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩
    · exact Set.mem_iUnion.2 ⟨_, ⟨h.1, rfl⟩, ⟨h.2.1, h.2.2.symm⟩⟩
  have hU : S ∩ {p | p.1 < p.2} = U := by
    ext p
    refine ⟨fun h => ?_, fun h => ⟨(hmem p).2 ?_, h.2.1⟩⟩
    · have h1 := (hmem p).1 h.1
      exact ⟨h1.1.1, h.2, h1.2.1.2, (site_same hl x _ _).1 h1.2.2⟩
    · exact ⟨⟨h.1, h.2.1.trans h.2.2.1⟩, ⟨h.1.trans h.2.1, h.2.2.1⟩,
        (site_same hl x _ _).2 h.2.2.2⟩
  have hUm : MeasurableSet U := hU ▸ hSm.inter hlt
  have hU' : volume (S \ {p | p.1 < p.2}) = volume U := by
    have hsw : volume (Prod.swap ⁻¹' U) = volume U := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap.measure_preimage hUm.nullMeasurableSet
    rw [← hsw]
    refine measure_congr ?_
    have hd : ∀ᵐ p : ℝ × ℝ, p.1 ≠ p.2 := by
      rw [ae_iff]; simpa using diag_null
    filter_upwards [hd] with p hp
    refine ⟨fun h => ?_, fun h => ⟨(hmem p).2 ?_, not_lt.2 h.2.1.le⟩⟩
    · have h1 := (hmem p).1 h.1
      exact ⟨h1.2.1.1, lt_of_le_of_ne (not_lt.1 h.2) hp.symm, h1.1.2,
        (site_same hl x _ _).1 h1.2.2.symm⟩
    · exact ⟨⟨h.1.trans h.2.1, h.2.2.1⟩, ⟨h.1, h.2.1.trans h.2.2.1⟩,
        ((site_same hl x _ _).2 h.2.2.2).symm⟩
  have h2 : volume S = 2 * volume U := by
    rw [← measure_inter_add_sdiff S hlt, hU, hU', two_mul]
  have h3 := congrArg ENNReal.toReal (hS.symm.trans h2)
  rw [ENNReal.toReal_sum fun z _ => ENNReal.mul_ne_top (occ_finite x T w z) (occ_finite x T w z),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h3
  rw [walkMeet, ← h3]
  exact Finset.sum_congr rfl fun z _ => by rw [ENNReal.toReal_mul, ← sq, torus_occ, Measure.real]

/-! ### The Gaussian integral -/

/-- The law of the potential is a probability measure. -/
private lemma noise_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- The exponential moment of a linear form of independent standard Gaussian variables. -/
private lemma noise_exp {l : ℕ} [NeZero l] (c : Site l → ℝ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (∑ z, V z * c z)) ∂noiseLaw l =
      ENNReal.ofReal (Real.exp (∑ z, c z ^ 2 / 2)) := by
  have hi : Integrable (fun V : Site l → ℝ => ∏ z, Real.exp (c z * V z)) (noiseLaw l) :=
    Integrable.fintype_prod (f := fun z v => Real.exp (c z * v))
      fun z => ProbabilityTheory.integrable_exp_mul_gaussianReal (c z)
  have h1 : ∀ z, ∫ v, Real.exp (c z * v) ∂ProbabilityTheory.gaussianReal 0 1 =
      Real.exp (c z ^ 2 / 2) := fun z => by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) (c z)
    simpa [ProbabilityTheory.mgf] using h
  have h2 : ∀ V : Site l → ℝ, Real.exp (∑ z, V z * c z) = ∏ z, Real.exp (c z * V z) := fun V => by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun z _ => by rw [mul_comm]
  simp only [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun V => Finset.prod_nonneg fun z _ => (Real.exp_pos _).le), noiseLaw,
    integral_fintype_prod_eq_prod fun z v => Real.exp (c z * v), Real.exp_sum]
  simp only [h1]

/-- The Gaussian integral of the weight written with the occupation times. -/
private lemma occ_gauss {l : ℕ} [NeZero l] (hl : 0 < l) (h T : ℝ) (w : WalkSample) (x : Site l) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (∑ z, V z * (h * torus_occ x T w z))) ∂noiseLaw l =
      ENNReal.ofReal (Real.exp (h ^ 2 * walkMeet (Space.torus l hl) T w)) := by
  rw [noise_exp]
  refine congrArg (fun r => ENNReal.ofReal (Real.exp r)) ?_
  rw [show h ^ 2 * walkMeet (Space.torus l hl) T w =
    h ^ 2 / 2 * (2 * walkMeet (Space.torus l hl) T w) by ring, ← occ_sq hl x T w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The integral of the potential along the path, with its factor, by the occupation times. -/
private lemma occ_weight {l : ℕ} [NeZero l] (h : ℝ) {T : ℝ} (hT : 0 ≤ T) (w : WalkSample)
    (x : Site l) (V : Site l → ℝ) :
    h * ∫ s in (0 : ℝ)..T, V (walkSite x (walkPos T w s)) =
      ∑ z, V z * (h * torus_occ x T w z) := by
  rw [occ_integral x hT w V, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-! ### The sign -/

/-- One step of the walk reverses the staggering sign. -/
private lemma stagger_step (y : Plane) (e : Fin 4) :
    stagger (-1) (y + unitStep e) = -stagger (-1) y := by
  have h : Odd ((y + unitStep e).1 + (y + unitStep e).2) ↔ ¬ Odd (y.1 + y.2) := by
    have he : Odd ((unitStep e).1 + (unitStep e).2) := by revert e; decide
    rw [Prod.fst_add, Prod.snd_add, add_add_add_comm, Int.odd_add, Int.not_odd_iff_even,
      iff_iff_eq]
    simp [he, ← Int.not_odd_iff_even]
  unfold stagger
  by_cases hy : Odd (y.1 + y.2)
  · rw [ite_eq_right fun h' => h.1 h'.2 hy, ite_eq_left ⟨rfl, hy⟩, neg_neg]
  · rw [ite_eq_left ⟨rfl, h.2 hy⟩, ite_eq_right fun h' => hy h'.2]

/-- The parity of the number of jumps is that of the end point: a return of winding `m` to an odd
torus carries the sign `(-1)^(m₁ + m₂)`, §9.2 [ss:density:2]. -/
theorem walk_parity {T : ℝ} (hT : 0 ≤ T) (w : WalkSample) :
    (((-1) ^ w.1 : ℝ) : ℂ) = stagger (-1) (walkPos T w T) := by
  have hle : ∀ i, T * (w.2.1 i : ℝ) ≤ T := fun i =>
    mul_le_of_le_one_right hT (w.2.1 i).property.2
  simp only [walkPos, hle, ite_true]
  induction w.1 with
  | zero => simp [stagger]
  | succ n ih =>
    rw [Finset.sum_range_succ, stagger_step, ← ih, pow_succ]
    push_cast
    ring

/-- The power of the edge sign in the jump series is the staggering sign of the end point. -/
private lemma sign_pow {sg T : ℝ} (hsg : IsEdgeSign sg) (hT : 0 ≤ T) (w : WalkSample) :
    sg ^ w.1 = (stagger sg (walkPos T w T)).re := by
  rcases hsg with rfl | rfl
  · have h : ¬ ((1 : ℝ) = -1) := by norm_num
    simp [stagger, h]
  · rw [← walk_parity hT w, Complex.ofReal_re]

/-! ### The trace at a fixed potential -/

/-- The exponential of a matrix shifted by a scalar. -/
private lemma exp_shift {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (r : ℝ) :
    NormedSpace.exp (B + (r : ℂ) • (1 : Matrix n n ℂ)) =
      ((Real.exp r : ℝ) : ℂ) • NormedSpace.exp B := by
  have hc : Commute B ((r : ℂ) • (1 : Matrix n n ℂ)) := (Commute.one_right B).smul_right _
  have hd : (r : ℂ) • (1 : Matrix n n ℂ) = Matrix.diagonal fun _ => (r : ℂ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    exact congrArg _ (funext fun _ => by simp)
  have he : NormedSpace.exp ((r : ℂ) • (1 : Matrix n n ℂ)) =
      ((Real.exp r : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [hd, Matrix.exp_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    refine congrArg _ (funext fun _ => ?_)
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    simp
  rw [Matrix.exp_add_of_commute _ _ hc, he, Matrix.mul_smul, Matrix.mul_one]

/-- The weight of a path from `x` at a fixed potential, with the power of the edge sign. -/
def torus_weight {l : ℕ} [NeZero l] (sg h T : ℝ) (x : Site l) (V : Site l → ℝ)
    (w : WalkSample) : ℝ :=
  sg ^ w.1 * Real.exp (∑ z, V z * (h * torus_occ x T w z))

/-- The generator times `-t` is the time `T` times the hopping matrix with the potential, up to a
scalar. -/
private lemma torusK_split {l : ℕ} [NeZero l] {sg h t T : ℝ} (hh : 0 < h) (hT : t = T * h ^ 2)
    (V : Site l → ℝ) :
    (-(t : ℂ)) • torusK sg h (h ^ 2)⁻¹ (shiftedEdge h) V =
      (T : ℂ) • ((sg : ℂ) • hopping l + Matrix.diagonal fun z => ((h * V z : ℝ) : ℂ)) +
        ((-(4 * T) + -(t * edgeShift h) : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) := by
  have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : (t : ℂ) * ((h : ℂ) ^ 2)⁻¹ = T := by
    rw [hT]; push_cast; field_simp
  rw [torusK, torusH, smul_smul, smul_sub, smul_smul]
  have h2 : (-(t : ℂ)) * (((h ^ 2)⁻¹ : ℝ) : ℂ) = -T := by
    push_cast; rw [neg_mul, h1]
  have h3 : (-(t : ℂ)) * (((h ^ 2)⁻¹ : ℝ) : ℂ) * (shiftedEdge h : ℂ) =
      ((-(4 * T) + -(t * edgeShift h) : ℝ) : ℂ) := by
    rw [h2, shiftedEdge, hT]; push_cast; ring
  rw [h3, h2, neg_smul, sub_neg_eq_add, add_comm]

/-- The sum of `e^{-t v}` over the eigenvalues at a fixed potential is the sum over the starting
sites of the mean weight of the returns, §9.2 [ss:density:2]. -/
private lemma eigen_walk {l : ℕ} [NeZero l] (hl : 0 < l) {sg h t : ℝ} {T : ℝ≥0} (hh : 0 < h)
    (hT : t = T * h ^ 2) (V : Site l → ℝ) :
    ∑ i, Real.exp (-(t * (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹
        (shiftedEdge h) V).eigenvalues i)) =
      Real.exp (-(t * edgeShift h)) * ∑ x, ∫ w in walkReturn (Space.torus l hl) T,
        torus_weight sg h T x V w ∂walkLaw T := by
  have hset : ∀ x : Site l, {w : WalkSample | walkSite x (walkPos T w T) = x} =
      walkReturn (Space.torus l hl) T := fun x => by
    ext w
    have h0 : walkSite x 0 = x := by simp [walkSite]
    have h := site_same hl x (walkPos T w T) 0
    rw [h0] at h
    exact h
  have h1 := trace_exp_eigen (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) t
  rw [torusK_split hh hT, exp_shift, Matrix.trace_smul, Matrix.trace] at h1
  simp only [Matrix.diag_apply, walk_exp, hset] at h1
  rw [← Complex.ofReal_sum, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
  rw [← h1, ← Finset.mul_sum, ← mul_assoc, ← Real.exp_add]
  refine congrArg₂ _ (congrArg _ (by ring)) (Finset.sum_congr rfl fun x _ => ?_)
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [torus_weight]
  rw [← occ_weight h T.coe_nonneg w x V, ← intervalIntegral.integral_const_mul]

/-! ### The interchange of the two integrals -/

/-- The weight is integrable in the potential and the sample together: the bound
`e^{h² T² / 2}` of §9.2 [ss:density:2]. -/
private lemma weight_integrable {l : ℕ} [NeZero l] (hl : 0 < l) {sg : ℝ} (h : ℝ)
    (hsg : IsEdgeSign sg) (T : ℝ≥0) (R : Set WalkSample) (x : Site l) :
    Integrable (fun q : (Site l → ℝ) × WalkSample => torus_weight sg h T x q.1 q.2)
      ((noiseLaw l).prod ((walkLaw T).restrict R)) := by
  have := noise_prob l
  have := walkLaw_prob T
  have hm1 : Measurable fun q : (Site l → ℝ) × WalkSample => sg ^ q.2.1 :=
    (measurable_of_countable fun n : ℕ => sg ^ n).comp (by fun_prop)
  have hm2 : Measurable fun q : (Site l → ℝ) × WalkSample =>
      Real.exp (∑ z, q.1 z * (h * torus_occ x T q.2 z)) := by
    refine Real.measurable_exp.comp (Finset.measurable_fun_sum _ fun z _ => ?_)
    exact ((measurable_pi_apply z).comp measurable_fst).mul
      (((torus_occ_meas x T z).comp measurable_snd).const_mul h)
  have hn : ∀ q : (Site l → ℝ) × WalkSample, ‖torus_weight sg h T x q.1 q.2‖ₑ =
      ENNReal.ofReal (Real.exp (∑ z, q.1 z * (h * torus_occ x T q.2 z))) := fun q => by
    have hs : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp
    rw [torus_weight, ← ofReal_norm, norm_mul, norm_pow, Real.norm_eq_abs sg, hs, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨(hm1.mul hm2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [hn]
  rw [lintegral_prod_symm _ hm2.ennreal_ofReal.aemeasurable]
  simp only [occ_gauss hl h T _ x]
  refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (walkMeet_bounds (Space.torus l hl) T.coe_nonneg w).2
      (sq_nonneg h)))).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The mean over the potential of the weight at a fixed path. -/
private lemma weight_mean {l : ℕ} [NeZero l] (hl : 0 < l) (sg h T : ℝ) (x : Site l)
    (w : WalkSample) : ∫ V, torus_weight sg h T x V w ∂noiseLaw l =
      sg ^ w.1 * Real.exp (h ^ 2 * walkMeet (Space.torus l hl) T w) := by
  simp only [torus_weight]
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun V => (Real.exp_pos _).le)
    (Measurable.aestronglyMeasurable (by fun_prop)), occ_gauss hl,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The mean over the potential of the mean weight of the returns, for each starting site. -/
private lemma return_mean {l : ℕ} [NeZero l] (hl : 0 < l) {sg : ℝ} (h : ℝ) (hsg : IsEdgeSign sg)
    (T : ℝ≥0) (R : Set WalkSample) (x : Site l) :
    ∫ V, ∫ w in R, torus_weight sg h T x V w ∂walkLaw T ∂noiseLaw l =
      ∫ w in R, sg ^ w.1 * Real.exp (h ^ 2 * walkMeet (Space.torus l hl) T w) ∂walkLaw T := by
  have := noise_prob l
  have := walkLaw_prob T
  rw [integral_integral_swap (weight_integrable hl h hsg T R x)]
  simp only [weight_mean hl]

/-! ### The path formula -/

/-- The path formula with the power of the edge sign, for the walk time as a nonnegative real. -/
private lemma trace_walk {l : ℕ} [NeZero l] (hl : 0 < l) {sg h t : ℝ} {T : ℝ≥0}
    (hsg : IsEdgeSign sg) (hh : 0 < h) (hT : t = T * h ^ 2) :
    heatTrace (Space.torus l hl) sg h t = ENNReal.ofReal ((h ^ 2)⁻¹ *
      Real.exp (-(t * edgeShift h)) * ∫ w in walkReturn (Space.torus l hl) T,
        sg ^ w.1 * Real.exp (h ^ 2 * walkMeet (Space.torus l hl) T w) ∂walkLaw T) := by
  have := noise_prob l
  have := walkLaw_prob T
  let F : (Site l → ℝ) → ℝ := fun V => Real.exp (-(t * edgeShift h)) *
    ∑ x, ∫ w in walkReturn (Space.torus l hl) T, torus_weight sg h T x V w ∂walkLaw T
  have hi : ∀ x : Site l, Integrable (fun V => ∫ w in walkReturn (Space.torus l hl) T,
      torus_weight sg h T x V w ∂walkLaw T) (noiseLaw l) := fun x =>
    (weight_integrable hl h hsg T _ x).integral_prod_left
  have hF : Integrable F (noiseLaw l) := (integrable_finsetSum _ fun x _ => hi x).const_mul _
  have hF0 : ∀ V, 0 ≤ F V := fun V => by
    rw [show F V = _ from (eigen_walk hl hh hT V).symm]
    exact Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  have hsum : ∀ V, ∑ i, ENNReal.ofReal (Real.exp (-(t * (torusK_isHermitian (l := l) sg h
      (h ^ 2)⁻¹ (shiftedEdge h) V).eigenvalues i))) = ENNReal.ofReal (F V) := fun V => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le]
    exact congrArg _ (eigen_walk hl hh hT V)
  have hmean : ∫ V, F V ∂noiseLaw l = Real.exp (-(t * edgeShift h)) * ((l : ℝ) ^ 2 *
      ∫ w in walkReturn (Space.torus l hl) T,
        sg ^ w.1 * Real.exp (h ^ 2 * walkMeet (Space.torus l hl) T w) ∂walkLaw T) := by
    rw [integral_const_mul, integral_finsetSum _ fun x _ => hi x]
    simp only [return_mean hl h hsg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [heatTrace, edgeTotal_torus hl hsg hh (by fun_prop)]
  simp only [hsum]
  rw [← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hF0), hmean,
    ← ENNReal.ofReal_mul (by positivity)]
  refine congrArg _ ?_
  have hh0 := hh.ne'
  field_simp

/-- (9.4) [disp:density:4] on a torus at both edges: at the lower edge a return carries the sign of
its winding, §9.2 [ss:density:2]. -/
theorem heatTrace_torus_sign {l : ℕ} (hl : 0 < l) {sg h t : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (ht : 0 < t) :
    heatTrace (Space.torus l hl) sg h t = ENNReal.ofReal ((h ^ 2)⁻¹ *
      Real.exp (-(t * edgeShift h)) * ∫ w in walkReturn (Space.torus l hl) (t / h ^ 2),
        (stagger sg (walkPos (t / h ^ 2) w (t / h ^ 2))).re *
          Real.exp (h ^ 2 * walkMeet (Space.torus l hl) (t / h ^ 2) w)
        ∂walkLaw (t / h ^ 2).toNNReal) := by
  have : NeZero l := ⟨hl.ne'⟩
  have h0 : 0 ≤ t / h ^ 2 := by positivity
  have h1 := trace_walk hl (T := (t / h ^ 2).toNNReal) (t := t) hsg hh (by
    rw [Real.coe_toNNReal _ h0]
    have := hh.ne'
    field_simp)
  rw [Real.coe_toNNReal _ h0] at h1
  simpa only [sign_pow hsg h0] using h1

/-- (9.4) [disp:density:4] on a torus at the upper edge, for every period. -/
theorem heatTrace_torus {l : ℕ} (hl : 0 < l) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    heatTrace (Space.torus l hl) 1 h t = bridgeTrace (Space.torus l hl) h t := by
  have h0 : 0 ≤ t / h ^ 2 := by positivity
  have := walkLaw_prob (t / h ^ 2).toNNReal
  have hm : Measurable fun w => Real.exp (h ^ 2 * walkMeet (Space.torus l hl) (t / h ^ 2) w) :=
    Real.measurable_exp.comp ((walk_measurable (Space.torus l hl) (t / h ^ 2)).2.1.const_mul _)
  have hi : Integrable (fun w => Real.exp (h ^ 2 * walkMeet (Space.torus l hl) (t / h ^ 2) w))
      ((walkLaw (t / h ^ 2).toNNReal).restrict (walkReturn (Space.torus l hl) (t / h ^ 2))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (h ^ 2 * ((t / h ^ 2) ^ 2 / 2)))
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (walkMeet_bounds _ h0 w).2 (sq_nonneg h))
  have hs : ∀ w : WalkSample, (stagger 1 (walkPos (t / h ^ 2) w (t / h ^ 2))).re = 1 := fun w => by
    rw [← sign_pow (Or.inl rfl) h0 w, one_pow]
  rw [heatTrace_torus_sign hl (Or.inl rfl) hh ht, ENNReal.ofReal_mul (by positivity), bridgeTrace]
  simp only [hs, one_mul]
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => (Real.exp_pos _).le)]

end AndersonEdge
