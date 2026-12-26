module

public import AndersonEdge.Exposure.Image
public import AndersonEdge.Screen.Basic

/-!
# Auxiliary pins by translations

Translations of the Gaussian field at one fixed site in each cell, for the scales at which `√M` is a
power of `u`, §51.2 [sub:screen-2].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Screen

variable {N : ℕ} [NeZero N]

/-! ### Translations of the Gaussian field -/

/-- The standard Gaussian law translated by `a`, §51.2 [sub:screen-2]. -/
private theorem auxShift_gauss_one (a : ℝ) : gaussianReal a 1 =
    (gaussianReal 0 1).withDensity fun u => ENNReal.ofReal (Real.exp (a * u - a ^ 2 / 2)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext u
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 3
  simp
  ring

/-- The product standard Gaussian law translated by the vector `v`, §51.2 [sub:screen-2]. -/
private theorem auxShift_gauss_translate {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (stdGauss ι).map (fun x => x + v) = (stdGauss ι).withDensity
      fun x => ENNReal.ofReal (Real.exp (∑ i, (v i * x i - v i ^ 2 / 2))) := by
  unfold stdGauss
  have h1 : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => x + v) =
      Measure.pi fun i : ι => gaussianReal (v i) 1 := by
    have := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
      (f := fun i (u : ℝ) => u + v i) (fun i => by fun_prop)
    simp only [gaussianReal_map_add_const, zero_add] at this
    exact this
  rw [h1]
  refine Measure.pi_eq fun B hB => ?_
  set g : ι → ℝ → ℝ≥0∞ := fun i =>
    (B i).indicator fun u => ENNReal.ofReal (Real.exp (v i * u - v i ^ 2 / 2)) with hgdef
  have hg : ∀ i, Measurable (g i) := fun i => Measurable.indicator (by fun_prop) (hB i)
  have hrw : (Set.univ.pi B).indicator
      (fun x => ENNReal.ofReal (Real.exp (∑ i, (v i * x i - v i ^ 2 / 2)))) =
      fun x => ∏ i, g i (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi B
    · have hx' : ∀ i, x i ∈ B i := fun i => hx i (Set.mem_univ i)
      rw [Set.indicator_of_mem hx, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _]
      exact Finset.prod_congr rfl fun i _ => by simp [hgdef, hx' i]
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ B i := by simpa [Set.mem_pi] using hx
      rw [Set.indicator_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hgdef, hi])]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hB),
    ← lintegral_indicator (MeasurableSet.univ_pi hB), hrw]
  have := lintegral_prod_eq_prod_lintegral_of_indepFun
    (μ := Measure.pi fun _ : ι => gaussianReal 0 1) Finset.univ (fun i (x : ι → ℝ) => g i (x i))
    (iIndepFun_pi (X := g) fun i => (hg i).aemeasurable)
    (fun i => (hg i).comp (measurable_pi_apply i))
  rw [this]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp (hg i), hgdef,
    lintegral_indicator (hB i), auxShift_gauss_one (v i), withDensity_apply _ (hB i)]

omit [NeZero N] in
/-- At the site of a pin the vector of the shifts is the shift of that pin, §51.2 [sub:screen-2]. -/
private theorem auxShift_vec_pos {κ : Type*} [Fintype κ] {pos : κ → Site N}
    (hp : Function.Injective pos) (s : κ → ℝ) (i : κ) :
    (∑ j, if pos j = pos i then s j else 0) = s i := by
  classical
  simp [hp.eq_iff]

/-- The exponent of the density of the translated Gaussian law, §51.2 [sub:screen-2]. -/
private theorem auxShift_exponent {κ : Type*} [Fintype κ] {pos : κ → Site N}
    (hp : Function.Injective pos) (s : κ → ℝ) (y : Site N → ℝ) :
    ∑ x, ((∑ j, if pos j = x then s j else 0) * y x -
        (∑ j, if pos j = x then s j else 0) ^ 2 / 2) =
      ∑ j, (s j * y (pos j) - s j ^ 2 / 2) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pos)), Finset.sum_image hp.injOn]
  · exact Finset.sum_congr rfl fun j _ => by rw [auxShift_vec_pos hp]
  · intro x _ hx
    have : (∑ j, if pos j = x then s j else 0) = 0 := Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun h => hx (Finset.mem_image.2 ⟨j, Finset.mem_univ j, h⟩)
    rw [this]; ring

omit [NeZero N] in
/-- The fields with `|X| ≤ r` at all sites `pos j` form a measurable set, §51.2
[sub:screen-2]. -/
private theorem auxShift_meas_box {κ : Type*} [Finite κ] (pos : κ → Site N) (r : ℝ) :
    MeasurableSet {X : Site N → ℝ | ∀ j, |X (pos j)| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)

/-- The two comparisons for the translation by the vector of the shifts, §51.2 [sub:screen-2]. -/
private theorem auxShift_two_sided {κ : Type*} [Fintype κ] {pos : κ → Site N}
    (hp : Function.Injective pos) {G : ℝ} (s : κ → ℝ) (hs : ∀ j, |s j| ≤ G / 2) :
    ((stdGauss (Site N)).restrict {X | ∀ j, |X (pos j)| ≤ G}).map
          (fun X => X + fun x => ∑ j, if pos j = x then s j else 0) ≤
        ENNReal.ofReal (Real.exp (∑ j, (G * |s j| + s j ^ 2 / 2))) • stdGauss (Site N) ∧
      (stdGauss (Site N)).restrict {X | ∀ j, |X (pos j)| ≤ G / 2} ≤
        ENNReal.ofReal (Real.exp (∑ j, (G * |s j| + s j ^ 2 / 2))) •
          ((stdGauss (Site N)).restrict {X | ∀ j, |X (pos j)| ≤ G}).map
            (fun X => X + fun x => ∑ j, if pos j = x then s j else 0) := by
  set v : Site N → ℝ := fun x => ∑ j, if pos j = x then s j else 0 with hv
  set k := ∑ j, (G * |s j| + s j ^ 2 / 2) with hk
  set γ := stdGauss (Site N) with hγ
  set A : Set (Site N → ℝ) := {X | ∀ j, |X (pos j)| ≤ G} with hA
  set ρ : (Site N → ℝ) → ℝ≥0∞ :=
    fun y => ENNReal.ofReal (Real.exp (∑ i, (v i * y i - v i ^ 2 / 2))) with hρ
  set A' : Set (Site N → ℝ) := (fun y => y - v) ⁻¹' A with hA'
  have hAm : MeasurableSet A := auxShift_meas_box pos G
  have hA'm : MeasurableSet A' := hAm.preimage (measurable_id.sub_const v)
  have hTm : Measurable fun X : Site N → ℝ => X + v := measurable_add_const v
  have hpre : (fun X => X + v) ⁻¹' A' = A := by
    ext X
    simp only [hA', Set.mem_preimage, add_sub_cancel_right]
  have hmem : ∀ y, y ∈ A' ↔ ∀ j, |y (pos j) - s j| ≤ G := fun y => by
    simp only [hA', hA, Set.mem_preimage, Set.mem_ofPred_eq, Pi.sub_apply, hv,
      auxShift_vec_pos hp]
  have hμ : ∀ B, MeasurableSet B →
      (γ.restrict A).map (fun X => X + v) B = ∫⁻ y in B ∩ A', ρ y ∂γ := by
    intro B hB
    rw [Measure.map_apply hTm hB, Measure.restrict_apply (hTm hB), ← hpre, ← Set.preimage_inter,
      ← Measure.map_apply hTm (hB.inter hA'm), hγ, auxShift_gauss_translate,
      withDensity_apply _ (hB.inter hA'm)]
  have hρk : ∀ y, ρ y = ENNReal.ofReal (Real.exp (∑ j, (s j * y (pos j) - s j ^ 2 / 2))) := by
    intro y
    simp only [hρ, hv, auxShift_exponent hp]
  constructor
  · refine Measure.le_iff.2 fun B hB => ?_
    rw [hμ B hB, smul_apply, smul_eq_mul]
    have hle : ∫⁻ y in B ∩ A', ρ y ∂γ ≤ ∫⁻ _ in B ∩ A', ENNReal.ofReal (Real.exp k) ∂γ := by
      refine setLIntegral_mono measurable_const fun y hy => ?_
      rw [hρk]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (Finset.sum_le_sum fun j _ => ?_))
      have h1 : |y (pos j) - s j| ≤ G := (hmem y).1 hy.2 j
      have h2 : s j * (y (pos j) - s j) ≤ |s j| * G :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      nlinarith [h2]
    rw [setLIntegral_const] at hle
    exact hle.trans (mul_le_mul_right (measure_mono Set.inter_subset_left) _)
  · refine Measure.le_iff.2 fun B hB => ?_
    set C : Set (Site N → ℝ) := {X | ∀ j, |X (pos j)| ≤ G / 2} with hC
    have hCm : MeasurableSet C := auxShift_meas_box pos (G / 2)
    have hCA : C ⊆ A' := fun y hy => (hmem y).2 fun j => by
      have h1 := abs_sub (y (pos j)) (s j)
      have h2 : |y (pos j)| ≤ G / 2 := hy j
      linarith [hs j]
    rw [Measure.restrict_apply hB, smul_apply, smul_eq_mul, hμ B hB]
    have hle : ∫⁻ _ in B ∩ C, ENNReal.ofReal (Real.exp (-k)) ∂γ ≤ ∫⁻ y in B ∩ A', ρ y ∂γ := by
      refine le_trans (setLIntegral_mono (by fun_prop) fun y hy => ?_)
        (lintegral_mono_set (Set.inter_subset_inter_right B hCA))
      rw [hρk]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [hk, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : |y (pos j)| ≤ G / 2 := hy.2 j
      have h2 : |s j * y (pos j)| ≤ |s j| * G := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [hs j, abs_nonneg (s j)]) (abs_nonneg _)
      nlinarith [neg_abs_le (s j * y (pos j)), h2]
    rw [setLIntegral_const] at hle
    calc γ (B ∩ C)
        = ENNReal.ofReal (Real.exp k) * (ENNReal.ofReal (Real.exp (-k)) * γ (B ∩ C)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right hle _

/-! ### The guard -/

/-- The two tails of the standard Gaussian law, §51.2 [sub:screen-2]. -/
private theorem auxShift_tail {G : ℝ} (hG : 0 ≤ G) :
    gaussianReal 0 1 {x | G < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(G ^ 2 / 2))) := by
  have h1 : gaussianReal 0 1 {x | G ≤ x} ≤ ENNReal.ofReal (Real.exp (-(G ^ 2 / 2))) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := G) G hG
      (integrable_exp_mul_gaussianReal G)
    rw [mgf_id_gaussianReal] at h
    simp only [id_eq, NNReal.coe_one] at h
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : gaussianReal 0 1 {x | G ≤ -x} = gaussianReal 0 1 {x | G ≤ x} := by
    have hm : MeasurableSet {x : ℝ | G ≤ x} := measurableSet_le measurable_const measurable_id
    have h := Measure.map_apply (μ := gaussianReal 0 1) measurable_neg hm
    rw [show (Neg.neg : ℝ → ℝ) = fun x => -x from rfl, gaussianReal_map_neg, neg_zero] at h
    exact h.symm
  have hsub : {x : ℝ | G < |x|} ⊆ {x | G ≤ x} ∪ {x | G ≤ -x} := fun x hx => by
    rcases lt_abs.1 (show G < |x| from hx) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [h2, two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  exact add_le_add h1 h1

/-- The Gaussian mass at which one of the coordinates `pos j` exceeds `G`. -/
theorem guard_mass {κ : Type*} [Fintype κ] (pos : κ → Site N) {G : ℝ} (hG : 0 ≤ G) :
    stdGauss (Site N) {X | ¬ ∀ j, |X (pos j)| ≤ G} ≤
      ENNReal.ofReal (2 * Fintype.card κ * Real.exp (-(G ^ 2 / 2))) := by
  have hset : {X : Site N → ℝ | ¬ ∀ j, |X (pos j)| ≤ G} = ⋃ j, {X | G < |X (pos j)|} := by
    ext X
    simp
  have h1 : ∀ j, stdGauss (Site N) {X | G < |X (pos j)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(G ^ 2 / 2))) := by
    intro j
    have hm : MeasurableSet {y : ℝ | G < |y|} :=
      measurableSet_lt measurable_const (by fun_prop)
    refine le_of_eq_of_le ?_ (auxShift_tail hG)
    exact (measurePreserving_eval (fun _ : Site N => gaussianReal 0 1) (pos j)).measure_preimage
      hm.nullMeasurableSet
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-! ### The auxiliary pins -/

omit [NeZero N] in
/-- The literal shifts `t_j` of `H` translate the standardized field by `√M t_j`, §51.2
[sub:screen-2]. -/
private theorem auxShift_map {κ : Type*} [Fintype κ] (pos : κ → Site N) (M : ℝ) (t : κ → ℝ)
    (X : Site N → ℝ) :
    (fun x => X x + Real.sqrt M * ∑ j, if pos j = x then t j else 0) =
      X + fun x => ∑ j, if pos j = x then Real.sqrt M * t j else 0 := by
  funext x
  simp only [Pi.add_apply, Finset.mul_sum, mul_ite, mul_zero]

/-- A density which is the indicator of a set of fields restricts the Gaussian law, §51.2
[sub:screen-2]. -/
private theorem auxShift_base {A : Set (Site N → ℝ)} (hA : MeasurableSet A) :
    ((Measure.dirac ()).prod (stdGauss (Site N))).withDensity
        (fun q : Unit × (Site N → ℝ) => A.indicator 1 q.2) =
      (Measure.dirac ()).prod ((stdGauss (Site N)).restrict A) := by
  have : IsProbabilityMeasure (stdGauss (Site N)) := by unfold stdGauss; infer_instance
  have hd : (fun q : Unit × (Site N → ℝ) => A.indicator (1 : (Site N → ℝ) → ℝ≥0∞) q.2) =
      (Set.univ ×ˢ A).indicator 1 := by
    classical
    funext q
    simp [Set.indicator_apply]
  rw [hd, withDensity_indicator_one (MeasurableSet.univ.prod hA), ← Measure.prod_restrict,
    Measure.restrict_univ]

omit [NeZero N] in
/-- The single label does not change the output law of a translation, §51.2 [sub:screen-2]. -/
private theorem auxShift_law (ν : Measure (Site N → ℝ)) [SFinite ν] (v : Site N → ℝ) :
    ((Measure.dirac ()).prod ν).map (fun q : Unit × (Site N → ℝ) => q.2 + v) =
      ν.map (fun X => X + v) := by
  refine (Measure.map_map (measurable_add_const v) measurable_snd).symm.trans ?_
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- Under the law of the cube all variables are in `[-1, 1]`, §51.2 [sub:screen-2]. -/
private theorem auxShift_cube (κ : Type) [Fintype κ] :
    ∀ᵐ t ∂cubeLaw κ, ∀ j, |t j| ≤ 1 := by
  have : IsProbabilityMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have h : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  exact ae_all_iff.2 fun j =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : κ => jitter)).eventually h

omit [NeZero N] in
/-- The potential of the mapped field divided by `√M` is the potential with the literal shifts,
§51.2 [sub:screen-2]. -/
private theorem auxShift_pot {κ : Type*} [Fintype κ] (pos : κ → Site N) {M : ℝ}
    (hM : 0 < Real.sqrt M) (t : κ → ℝ) (X : Site N → ℝ) :
    (fun x => (X x + Real.sqrt M * ∑ j, if pos j = x then t j else 0) / Real.sqrt M) =
      shiftPot M X pos t := by
  funext x
  change (X x + Real.sqrt M * ∑ j, if pos j = x then t j else 0) / Real.sqrt M =
    X x / Real.sqrt M + ∑ j, if pos j = x then t j else 0
  rw [add_div, mul_div_cancel_left₀ _ hM.ne']

/-- A real matrix on an empty set of indices is invertible, §51.2 [sub:screen-2]. -/
private theorem auxShift_det_empty {ι : Type*} [IsEmpty ι] {_ : Fintype ι} {_ : DecidableEq ι}
    (A : Matrix ι ι ℝ) : IsUnit A.det := by
  rw [Matrix.det_isEmpty]
  exact isUnit_one

/-- The zero matrix has norm at most every nonnegative number, §51.2 [sub:screen-2]. -/
private theorem auxShift_opLe_zero {ι κ : Type*} {_ : Fintype ι} {_ : Fintype κ} {ε : ℝ}
    (hε : 0 ≤ ε) : Chart.OpLe (0 : Matrix ι κ ℝ) ε := fun w => by
  rw [Matrix.zero_mulVec]
  refine le_of_eq_of_le ?_ (mul_nonneg hε (Real.sqrt_nonneg _))
  simp [Chart.vlen]

/-- The comparison (29.9) [eq:P34] on the empty set for two equal matrices,
§51.2 [sub:screen-2]. -/
private theorem auxShift_schur {ε : ℝ} (hε : 0 ≤ ε) (A : Matrix (Site N) (Site N) ℝ) :
    SchurClose (∅ : Set (Site N)) ε A A := by
  refine ⟨auxShift_det_empty _, auxShift_det_empty _, ?_⟩
  rw [sub_self]
  exact auxShift_opLe_zero hε

/-- The exponent of the two comparisons is at most `0.69` for `n ≤ u^{Cn}` shifts of modulus at
most `u^{Cn - W}`, with the guard `G² = 8 X u`, §51.2 [sub:screen-2]. -/
private theorem auxShift_small {κ : Type} [Fintype κ] {u Cn W X G : ℝ} (hX : 2 ≤ X)
    (hu : 200 * X ≤ u) (hW : 2 * Cn + 1 ≤ W) (hG : 0 ≤ G) (hG2 : G ^ 2 = 8 * X * u)
    (hn : (Fintype.card κ : ℝ) ≤ u ^ Cn) (s : κ → ℝ) (hs : ∀ j, |s j| ≤ u ^ (Cn - W)) :
    ∑ j, (G * |s j| + s j ^ 2 / 2) ≤ 0.69 := by
  have hu1 : 400 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  set σ : ℝ := u ^ (Cn - W) with hσ
  have hσ0 : 0 ≤ σ := Real.rpow_nonneg hu0.le _
  have hnσ : (Fintype.card κ : ℝ) * σ ≤ u⁻¹ := by
    calc (Fintype.card κ : ℝ) * σ ≤ u ^ Cn * σ := mul_le_mul_of_nonneg_right hn hσ0
      _ = u ^ (Cn + (Cn - W)) := (Real.rpow_add hu0 _ _).symm
      _ ≤ u ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = u⁻¹ := Real.rpow_neg_one u
  have hGu : G * u⁻¹ ≤ 1 / 5 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hu0]
    have h1 : G ^ 2 ≤ (u / 5) ^ 2 := by
      rw [hG2]
      nlinarith [mul_le_mul_of_nonneg_right hu hu0.le]
    have h2 := abs_le_of_sq_le_sq h1 (by linarith)
    linarith [le_abs_self G]
  have hcard : (Fintype.card κ : ℝ) * σ ^ 2 ≤ 1 := by
    rcases isEmpty_or_nonempty κ with h | h
    · simp
    have h1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have h2 : (Fintype.card κ : ℝ) * σ ≤ 1 := hnσ.trans (inv_le_one_of_one_le₀ (by linarith))
    have h3 : σ ≤ 1 := le_trans (le_mul_of_one_le_left hσ0 h1) h2
    calc (Fintype.card κ : ℝ) * σ ^ 2 = Fintype.card κ * σ * σ := by ring
      _ ≤ 1 * 1 := mul_le_mul h2 h3 hσ0 zero_le_one
      _ = 1 := one_mul 1
  have hsq : (Fintype.card κ : ℝ) * σ ^ 2 ≤ u⁻¹ := by
    rcases isEmpty_or_nonempty κ with h | h
    · simp [hu0.le]
    have h1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have h3 : σ ≤ 1 :=
      le_trans (le_mul_of_one_le_left hσ0 h1) (hnσ.trans (inv_le_one_of_one_le₀ (by linarith)))
    calc (Fintype.card κ : ℝ) * σ ^ 2 = Fintype.card κ * σ * σ := by ring
      _ ≤ u⁻¹ * 1 := mul_le_mul hnσ h3 hσ0 (inv_nonneg.2 hu0.le)
      _ = u⁻¹ := mul_one _
  have hinv : u⁻¹ ≤ 1 / 400 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hu1
  have hterm : ∀ j, G * |s j| + s j ^ 2 / 2 ≤ G * σ + σ ^ 2 / 2 := by
    intro j
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hs j) 2
    rw [sq_abs] at h1
    exact add_le_add (mul_le_mul_of_nonneg_left (hs j) hG) (by linarith)
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : (Fintype.card κ : ℝ) * (G * σ) ≤ 1 / 5 := by
    calc (Fintype.card κ : ℝ) * (G * σ) = G * (Fintype.card κ * σ) := by ring
      _ ≤ G * u⁻¹ := mul_le_mul_of_nonneg_left hnσ hG
      _ ≤ 1 / 5 := hGu
  calc (Fintype.card κ : ℝ) * (G * σ + σ ^ 2 / 2)
      = Fintype.card κ * (G * σ) + Fintype.card κ * σ ^ 2 / 2 := by ring
    _ ≤ 0.69 := by
      have h5 : (Fintype.card κ : ℝ) * σ ^ 2 ≤ 1 / 400 := hsq.trans hinv
      norm_num
      linarith

/-- The mass at which the guard at `G/2` fails, `2n e^{-X u}`, is at most `e^{-D u}`,
§51.2 [sub:screen-2]. -/
private theorem auxShift_guard {u Cn D X G n : ℝ} (hu : 1 ≤ u) (hCn : 1 ≤ Cn)
    (hX : D + Cn + 1 ≤ X) (hG2 : G ^ 2 = 8 * X * u) (hn : n ≤ u ^ Cn) :
    2 * n * Real.exp (-((G / 2) ^ 2 / 2)) ≤ Real.exp (-(D * u)) := by
  have hu0 : 0 < u := by linarith
  have h1 : (G / 2) ^ 2 / 2 = X * u := by
    rw [div_pow, hG2]
    ring
  rw [h1]
  have h2 : 2 * u ^ Cn ≤ Real.exp ((Cn + 1) * u) := by
    have h3 : u ^ Cn ≤ Real.exp (Cn * u) := by
      rw [Real.rpow_def_of_pos hu0, mul_comm Cn]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        ((Real.log_le_sub_one_of_pos hu0).trans (by linarith)) (by linarith))
    have h4 : (2 : ℝ) ≤ Real.exp u := by
      have := Real.add_one_le_exp u
      linarith
    calc 2 * u ^ Cn ≤ Real.exp u * Real.exp (Cn * u) :=
          mul_le_mul h4 h3 (Real.rpow_nonneg hu0.le _) (Real.exp_nonneg _)
      _ = Real.exp ((Cn + 1) * u) := by
          rw [← Real.exp_add]
          congr 1
          ring
  calc 2 * n * Real.exp (-(X * u)) ≤ 2 * u ^ Cn * Real.exp (-(X * u)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ ≤ Real.exp ((Cn + 1) * u) * Real.exp (-(X * u)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ ≤ Real.exp (-(D * u)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_right hX hu0.le]

/-- Auxiliary pins at one site in each cell, without chart interiors, when the number of cells and
`√M` are at most `u^{Cn}`. The accuracy `ε` is arbitrary, since the maps are the literal shifts. -/
theorem exists_aux_shift : ∀ Cn D : ℝ, 1 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ u₀ : ℝ,
    ∀ (u M E : ℝ), u₀ ≤ u → 1 ≤ M → Real.sqrt M ≤ u ^ Cn → ∀ (N : ℕ) [NeZero N] (κ : Type)
    [Fintype κ] (mid : κ → Finset (Site N)) (pos : κ → Site N), (∀ j, pos j ∈ mid j) →
    Function.Injective pos → (Fintype.card κ : ℝ) ≤ u ^ Cn →
    ∃ S : PinSys N κ, (∀ ε : ℝ, 0 ≤ ε → IsAux M E (u ^ (-W)) ε (Real.exp (-(D * u))) mid S) ∧
      (∀ l, S.pos l = pos) ∧ ∀ l, S.reg l = ∅ := by
  intro Cn D hCn
  refine ⟨2 * Cn + 1, fun W hW => ?_⟩
  set X : ℝ := max D 0 + Cn + 1 with hXdef
  have hX2 : 2 ≤ X := by linarith [le_max_right D 0]
  have hXD : D + Cn + 1 ≤ X := by linarith [le_max_left D 0]
  refine ⟨200 * X, fun u M E hu hM hsM N _ κ _ mid pos hmid hp hn => ?_⟩
  have hu1 : 400 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  set G : ℝ := Real.sqrt (8 * X * u) with hGdef
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hG2 : G ^ 2 = 8 * X * u := Real.sq_sqrt (mul_nonneg (by linarith) hu0.le)
  have hG80 : 2 ≤ G := by
    have h1 : (2 : ℝ) ^ 2 ≤ G ^ 2 := by
      rw [hG2]
      nlinarith [mul_le_mul hX2 hu1 (by norm_num) (by linarith : (0 : ℝ) ≤ X)]
    have h2 := abs_le_of_sq_le_sq h1 hG0
    rwa [abs_two] at h2
  have hsM0 : 0 < Real.sqrt M := Real.sqrt_pos.2 (by linarith)
  set w : ℝ := u ^ (-W) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hu0.le _
  have hσ : Real.sqrt M * w ≤ u ^ (Cn - W) := by
    rw [sub_eq_add_neg, Real.rpow_add hu0]
    exact mul_le_mul_of_nonneg_right hsM hw0
  have hσ1 : u ^ (Cn - W) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hshift : ∀ t : κ → ℝ, (∀ j, |t j| ≤ w) → ∀ j, |Real.sqrt M * t j| ≤ u ^ (Cn - W) := by
    intro t ht j
    rw [abs_mul, abs_of_nonneg hsM0.le]
    exact (mul_le_mul_of_nonneg_left (ht j) hsM0.le).trans hσ
  have htwo : ∀ t : κ → ℝ, (∀ j, |t j| ≤ w) →
      (∀ j, |Real.sqrt M * t j| ≤ G / 2) ∧
        ENNReal.ofReal (Real.exp (∑ j, (G * |Real.sqrt M * t j| + (Real.sqrt M * t j) ^ 2 / 2))) ≤
          2 := by
    intro t ht
    refine ⟨fun j => ((hshift t ht j).trans hσ1).trans (by linarith), ?_⟩
    have h1 := auxShift_small hX2 hu hW hG0 hG2 hn _ (hshift t ht)
    have h2 : Real.exp (∑ j, (G * |Real.sqrt M * t j| + (Real.sqrt M * t j) ^ 2 / 2)) ≤ 2 := by
      refine (Real.exp_le_exp.2 (h1.trans ?_)).trans_eq (Real.exp_log two_pos)
      have := Real.log_two_gt_d9
      norm_num
      linarith
    exact (ENNReal.ofReal_le_ofReal h2).trans_eq (ENNReal.ofReal_ofNat 2)
  have : IsProbabilityMeasure (stdGauss (Site N)) := by unfold stdGauss; infer_instance
  have hbox := auxShift_meas_box pos G
  set A : Set (Site N → ℝ) := {X | ∀ j, |X (pos j)| ≤ G} with hA
  let S : PinSys N κ :=
    { Lb := Unit
      lab := Measure.dirac ()
      dens := fun q => A.indicator 1 q.2
      pos := fun _ => pos
      reg := fun _ => ∅
      map := fun t q x => q.2 x + Real.sqrt M * ∑ j, if pos j = x then t j else 0 }
  have hmeas : Measurable fun q : (κ → ℝ) × (Unit × (Site N → ℝ)) => S.map q.1 q.2 := by
    refine Measurable.of_eval fun x => ?_
    change Measurable fun q : (κ → ℝ) × (Unit × (Site N → ℝ)) =>
      q.2.2 x + Real.sqrt M * ∑ j, if pos j = x then q.1 j else 0
    refine Measurable.add (by fun_prop) (Measurable.const_mul (Finset.measurable_sum _
      fun j _ => ?_) _)
    split_ifs <;> fun_prop
  have hlaw : ∀ t : κ → ℝ, S.base.map (S.map t) = ((stdGauss (Site N)).restrict A).map
      (fun X => X + fun x => ∑ j, if pos j = x then Real.sqrt M * t j else 0) := by
    intro t
    have h1 : S.map t = fun q : Unit × (Site N → ℝ) =>
        q.2 + fun x => ∑ j, if pos j = x then Real.sqrt M * t j else 0 :=
      funext fun q => auxShift_map pos M t q.2
    have h2 : S.base = (Measure.dirac ()).prod ((stdGauss (Site N)).restrict A) :=
      auxShift_base hbox
    rw [h1, h2]
    exact auxShift_law _ _
  refine ⟨S, fun ε hε => ?_, fun _ => rfl, fun _ => rfl⟩
  refine
    { prob := by change IsProbabilityMeasure (Measure.dirac ()); infer_instance
      meas_dens := (measurable_one.indicator hbox).comp measurable_snd
      dens_le := fun q => Set.indicator_le (fun _ _ => le_rfl) _
      meas_pos := fun j x => by
        change MeasurableSet {_l : Unit | pos j = x}
        exact .const _
      meas_map := hmeas
      pos_mem := fun _ j => hmid j
      reg_sub := fun _ x hx => absurd hx (Set.notMem_empty x)
      off := fun _ _ _ _ => rfl
      upper := fun t ht => ?_
      lower := fun f hf B hfB => ?_
      schur := ?_ }
  · obtain ⟨hhalf, hexp⟩ := htwo t ht
    rw [hlaw]
    refine (auxShift_two_sided hp _ hhalf).1.trans (Measure.le_iff.2 fun E _ => ?_)
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_left hexp _
  · have : IsProbabilityMeasure (cubeLaw κ) := cubeLaw_isProbability _
    set C : Set (Site N → ℝ) := {Y | ∀ j, |Y (pos j)| ≤ G / 2} with hC
    have hCm : MeasurableSet C := auxShift_meas_box pos (G / 2)
    have hbad : stdGauss (Site N) Cᶜ ≤ ENNReal.ofReal (Real.exp (-(D * u))) := by
      refine (guard_mass pos (by linarith : (0 : ℝ) ≤ G / 2)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact auxShift_guard (by linarith) hCn hXD hG2 hn
    have main : ∀ᵐ t ∂cubeLaw κ, ∫⁻ x, f x ∂stdGauss (Site N) ≤
        2 * (∫⁻ q, f (S.map (fun j => w * t j) q) ∂S.base) +
          B * ENNReal.ofReal (Real.exp (-(D * u))) := by
      filter_upwards [auxShift_cube κ] with t ht
      have hwt : ∀ j, |w * t j| ≤ w := fun j => by
        rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_of_le_one_right hw0 (ht j)
      obtain ⟨hhalf, hexp⟩ := htwo _ hwt
      have hm : Measurable (S.map fun j => w * t j) :=
        hmeas.comp (measurable_prodMk_left (x := fun j => w * t j))
      have h1 := lintegral_mono' (auxShift_two_sided hp _ hhalf).2 (le_refl f)
      rw [lintegral_smul_measure, ← hlaw, lintegral_map hf hm, smul_eq_mul] at h1
      have h2 : ∫⁻ x in Cᶜ, f x ∂stdGauss (Site N) ≤
          B * ENNReal.ofReal (Real.exp (-(D * u))) := by
        refine (setLIntegral_mono measurable_const fun x _ => hfB x).trans ?_
        rw [setLIntegral_const]
        exact mul_le_mul_right hbad _
      rw [← lintegral_add_compl f hCm]
      exact add_le_add (h1.trans (mul_le_mul_left hexp _)) h2
    calc ∫⁻ x, f x ∂stdGauss (Site N)
        = ∫⁻ _, (∫⁻ x, f x ∂stdGauss (Site N)) ∂cubeLaw κ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono_ae main
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const, measure_univ, mul_one]
  · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun r hr => ?_) measure_empty) zero_le
    refine absurd ?_ hr
    have h : (fun x => S.map (fun j => w * r.2 j) r.1 x / Real.sqrt M) =
        shiftPot M r.1.2 pos fun j => w * r.2 j :=
      auxShift_pot pos hsM0 _ r.1.2
    change SchurClose (∅ : Set (Site N)) ε
      (fieldMat E fun x => S.map (fun j => w * r.2 j) r.1 x / Real.sqrt M)
      (fieldMat E (shiftPot M r.1.2 pos fun j => w * r.2 j))
    rw [h]
    exact auxShift_schur hε _

end AndersonEdge.Screen
