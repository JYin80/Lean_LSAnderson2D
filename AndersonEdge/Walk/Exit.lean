module

public import AndersonEdge.Walk.Kernel
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Exits from a large box

`h⁻² P(X_T = 0, exit) ≤ C_t R⁻²` of §9.2 [ss:density:2], in walk units, on the plane and on a torus.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The lifted path reaches max distance `ρ` from the origin before time `s`,
§9.2 [ss:density:2]. -/
def walkExit (T s ρ : ℝ) : Set WalkSample :=
  {w | ∃ r : ℝ, 0 ≤ r ∧ r ≤ s ∧ ρ ≤ planeDist (walkPos T w r) 0}

/-- The step opposite to a step of the walk, §9.2 [ss:density:2]. -/
def exit_flip : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- The reversal of a path of the walk, §9.2 [ss:density:2]: the jump time `u` becomes `1 - u` and
each step becomes the opposite step. -/
def exit_reverse (w : WalkSample) : WalkSample :=
  (w.1, fun i => unitInterval.symm (w.2.1 i), fun i => exit_flip (w.2.2 i))

/-- The squared Euclidean length of a site, for the maximal second moment of §9.2
[ss:density:2]. -/
def exit_sq (x : Plane) : ℝ := (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2

/-! ### The path at its jump times -/

/-- The position is jointly measurable in the time and the sample. -/
private lemma exit_joint (T : ℝ) : Measurable fun q : ℝ × WalkSample => walkPos T q.2 q.1 := by
  have h : Measurable fun q : ℕ × ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
      walkPos T (q.1, q.2.2) q.2.1 := by
    refine measurable_from_prod_countable_right fun n => ?_
    have hi : ∀ i ∈ Finset.range n, Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
        if T * (q.2.1 i : ℝ) ≤ q.1 then unitStep (q.2.2 i) else 0 := fun i _ => by
      have h1 : Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
        T * (q.2.1 i : ℝ) := by fun_prop
      have h2 : Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) => q.2.2 i := by
        fun_prop
      exact Measurable.ite (measurableSet_le h1 measurable_fst)
        ((measurable_of_countable unitStep).comp h2) measurable_const
    exact Finset.measurable_fun_sum _ hi
  exact h.comp (f := fun q : ℝ × WalkSample => (q.2.1, q.1, q.2.2)) (by fun_prop)

/-- The position is the sum of the steps of the jumps made so far. -/
private lemma exit_pos (T r : ℝ) (n : ℕ) (u : ℕ → unitInterval) (d : ℕ → Fin 4) :
    walkPos T (n, u, d) r =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => T * (u i : ℝ) ≤ r), unitStep (d i) := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range
    (fun i => if T * (u i : ℝ) ≤ r then unitStep (d i) else 0)]
  simp only [walkPos]

/-- The position at a time `r ≥ 0` is taken at the time `0` or at a jump time before `r`. -/
private lemma exit_last (T : ℝ) (w : WalkSample) {r : ℝ} (hr : 0 ≤ r) :
    ∃ r' : ℝ, 0 ≤ r' ∧ r' ≤ r ∧ (r' = 0 ∨ ∃ i < w.1, r' = T * (w.2.1 i : ℝ)) ∧
      walkPos T w r' = walkPos T w r := by
  classical
  set A : Finset ℝ := insert 0 (((Finset.range w.1).image fun i => T * (w.2.1 i : ℝ)).filter
    (· ≤ r)) with hA
  have h0 : (0 : ℝ) ∈ A := Finset.mem_insert_self _ _
  have hne : A.Nonempty := ⟨0, h0⟩
  have hle : A.max' hne ≤ r := A.max'_le hne _ fun y hy => by
    rcases Finset.mem_insert.1 hy with h | h
    · exact h ▸ hr
    · exact (Finset.mem_filter.1 h).2
  refine ⟨A.max' hne, A.le_max' 0 h0, hle, ?_, ?_⟩
  · rcases Finset.mem_insert.1 (A.max'_mem hne) with h | h
    · exact Or.inl h
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h).1
      exact Or.inr ⟨i, Finset.mem_range.1 hi, he.symm⟩
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : T * (w.2.1 i : ℝ) ≤ A.max' hne ↔ T * (w.2.1 i : ℝ) ≤ r :=
      ⟨fun h => h.trans hle, fun h => A.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hi, h⟩))⟩
    simp only [this]

/-- The exit event is measurable. -/
private lemma exit_measurable (T s ρ : ℝ) : MeasurableSet (walkExit T s ρ) := by
  have hm : ∀ t : WalkSample → ℝ, Measurable t →
      MeasurableSet {w | ρ ≤ (planeDist (walkPos T w (t w)) 0 : ℝ)} := fun t ht => by
    have h : Measurable fun w => walkPos T w (t w) :=
      (exit_joint T).comp (f := fun w => (t w, w)) (ht.prodMk measurable_id)
    exact h (Set.to_countable {z : Plane | ρ ≤ (planeDist z 0 : ℝ)}).measurableSet
  have e : walkExit T s ρ =
      {w | 0 ≤ s ∧ ρ ≤ (planeDist (walkPos T w 0) 0 : ℝ)} ∪
      ⋃ i : ℕ, {w | i < w.1 ∧ 0 ≤ T * (w.2.1 i : ℝ) ∧ T * (w.2.1 i : ℝ) ≤ s ∧
        ρ ≤ (planeDist (walkPos T w (T * (w.2.1 i : ℝ))) 0 : ℝ)} := by
    ext w
    simp only [walkExit, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr0, hrs, h⟩
      obtain ⟨r', h0, h1, h2, h3⟩ := exit_last T w hr0
      rw [← h3] at h
      rcases h2 with h2 | ⟨i, hi, h2⟩
      · rw [h2] at h
        exact Or.inl ⟨hr0.trans hrs, h⟩
      · rw [h2] at h h0 h1
        exact Or.inr ⟨i, hi, h0, h1.trans hrs, h⟩
    · rintro (⟨hs, h⟩ | ⟨i, -, h0, hs, h⟩)
      · exact ⟨0, le_rfl, hs, h⟩
      · exact ⟨_, h0, hs, h⟩
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun i => ?_)
  · exact (MeasurableSet.const _).inter (hm _ measurable_const)
  · have h1 : Measurable fun w : WalkSample => T * (w.2.1 i : ℝ) := by fun_prop
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const h1).inter
        ((measurableSet_le h1 measurable_const).inter (hm _ h1)))

/-! ### Kolmogorov's inequality for the steps -/

/-- The sum of a product with a step that the other factor does not see is zero. -/
private lemma exit_cross {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (F : (ι → Fin 4) → Plane) (hF : ∀ ξ v, F (Function.update ξ i v) = F ξ) :
    ∑ ξ : ι → Fin 4, (((F ξ).1 : ℝ) * (unitStep (ξ i)).1 +
      ((F ξ).2 : ℝ) * (unitStep (ξ i)).2) = 0 := by
  have hflip : ∀ e, unitStep (exit_flip e) = -unitStep e := by decide
  have hinv : Function.Involutive fun ξ : ι → Fin 4 =>
      Function.update ξ i (exit_flip (ξ i)) := fun ξ => by
    have h2 : ∀ e, exit_flip (exit_flip e) = e := by decide
    simp [h2]
  have := Equiv.sum_comp (Function.Involutive.toPerm _ hinv) fun ξ =>
    ((F ξ).1 : ℝ) * (unitStep (ξ i)).1 + ((F ξ).2 : ℝ) * (unitStep (ξ i)).2
  simp only [Function.Involutive.coe_toPerm, hF, Function.update_self, hflip, Prod.fst_neg,
    Prod.snd_neg, Int.cast_neg, mul_neg, ← neg_add, Finset.sum_neg_distrib] at this
  linarith

/-- The mean of the squared length of a sum of independent steps is the number of steps. -/
private lemma exit_second {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    ∑ ξ : ι → Fin 4, exit_sq (∑ i ∈ J, unitStep (ξ i)) =
      (J.card : ℝ) * 4 ^ Fintype.card ι := by
  induction J using Finset.induction with
  | empty => simp [exit_sq]
  | insert i J hi ih =>
    have h1 : ∀ e, ((unitStep e).1 : ℝ) ^ 2 + ((unitStep e).2 : ℝ) ^ 2 = 1 := fun e => by
      fin_cases e <;> simp [unitStep]
    have hexp : ∀ ξ : ι → Fin 4, exit_sq (∑ j ∈ insert i J, unitStep (ξ j)) =
        exit_sq (∑ j ∈ J, unitStep (ξ j)) + 1 +
          2 * ((((∑ j ∈ J, unitStep (ξ j)).1 : ℤ) : ℝ) * (unitStep (ξ i)).1 +
            (((∑ j ∈ J, unitStep (ξ j)).2 : ℤ) : ℝ) * (unitStep (ξ i)).2) := fun ξ => by
      rw [Finset.sum_insert hi]
      simp only [exit_sq, Prod.fst_add, Prod.snd_add, Int.cast_add]
      linear_combination h1 (ξ i)
    have hc := exit_cross i (fun ξ => ∑ j ∈ J, unitStep (ξ j)) fun ξ v =>
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    simp only [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hc, ih,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring

/-- Kolmogorov's inequality for the sums of steps over an increasing family of sets of jumps: the
words whose path reaches the squared length `a` are at most `1 / a` times the second moment. -/
private lemma exit_kolmogorov {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Finset ℝ}
    {J : ℝ → Finset ι} (hJ : Monotone J) {Jm : Finset ι} (hm : ∀ r ∈ R, J r ⊆ Jm) {a : ℝ}
    (ha : 0 ≤ a) :
    a * ((Finset.univ.filter fun ξ : ι → Fin 4 =>
        ∃ r ∈ R, a ≤ exit_sq (∑ i ∈ J r, unitStep (ξ i))).card : ℝ) ≤
      (Jm.card : ℝ) * 4 ^ Fintype.card ι := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ → (ι → Fin 4) → Plane, ∀ r ξ, S r ξ = ∑ i ∈ J r, unitStep (ξ i) :=
    ⟨fun r ξ => ∑ i ∈ J r, unitStep (ξ i), fun _ _ => rfl⟩
  simp only [← hS]
  set B : ℝ → Finset (ι → Fin 4) := fun r => Finset.univ.filter fun ξ =>
    a ≤ exit_sq (S r ξ) ∧ ∀ r' ∈ R, r' < r → ¬ a ≤ exit_sq (S r' ξ) with hB
  have hsub : (Finset.univ.filter fun ξ : ι → Fin 4 => ∃ r ∈ R, a ≤ exit_sq (S r ξ)) ⊆
      R.biUnion B := by
    intro ξ hξ
    obtain ⟨r, hr, h⟩ := (Finset.mem_filter.1 hξ).2
    have hne : (R.filter fun r => a ≤ exit_sq (S r ξ)).Nonempty :=
      ⟨r, Finset.mem_filter.2 ⟨hr, h⟩⟩
    have hmin := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    refine Finset.mem_biUnion.2 ⟨_, hmin.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin.2, ?_⟩⟩
    intro r' hr' hlt h'
    exact absurd (Finset.min'_le _ r' (Finset.mem_filter.2 ⟨hr', h'⟩)) (not_le.2 hlt)
  have hdisj : (R : Set ℝ).PairwiseDisjoint B := by
    intro r hr r' hr' hne
    refine Finset.disjoint_left.2 fun ξ h h' => ?_
    have h1 := (Finset.mem_filter.1 h).2
    have h2 := (Finset.mem_filter.1 h').2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h2.2 r hr hlt h1.1
    · exact h1.2 r' hr' hlt h2.1
  have hone : ∀ r ∈ R, a * ((B r).card : ℝ) ≤
      ∑ ξ ∈ B r, exit_sq (∑ i ∈ Jm, unitStep (ξ i)) := by
    intro r hr
    set D : (ι → Fin 4) → Plane := fun ξ => ∑ i ∈ Jm \ J r, unitStep (ξ i) with hD
    set c : (ι → Fin 4) → ℝ := fun ξ => (((S r ξ).1 : ℤ) : ℝ) * (D ξ).1 +
      (((S r ξ).2 : ℤ) : ℝ) * (D ξ).2 with hc
    have hpt : ∀ ξ ∈ B r, a + 2 * c ξ ≤ exit_sq (∑ i ∈ Jm, unitStep (ξ i)) := by
      intro ξ hξ
      have h1 := (Finset.mem_filter.1 hξ).2.1
      have e : ∑ i ∈ Jm, unitStep (ξ i) = S r ξ + D ξ := by
        rw [add_comm, hS]
        exact (Finset.sum_sdiff (hm r hr)).symm
      have e2 : exit_sq (S r ξ + D ξ) = exit_sq (S r ξ) + 2 * c ξ + exit_sq (D ξ) := by
        simp only [exit_sq, hc, Prod.fst_add, Prod.snd_add, Int.cast_add]
        ring
      have h3 : 0 ≤ exit_sq (D ξ) := by unfold exit_sq; positivity
      rw [e, e2]
      linarith
    have hzero : ∑ ξ ∈ B r, c ξ = 0 := by
      have hcoord : ∀ ξ, (if ξ ∈ B r then c ξ else 0) = ∑ i ∈ Jm \ J r,
          ((((if ξ ∈ B r then S r ξ else 0).1 : ℤ) : ℝ) * (unitStep (ξ i)).1 +
            (((if ξ ∈ B r then S r ξ else 0).2 : ℤ) : ℝ) * (unitStep (ξ i)).2) := by
        intro ξ
        by_cases h : ξ ∈ B r
        · simp only [ite_eq_left h, hc, hD, Prod.fst_sum, Prod.snd_sum, Int.cast_sum,
            Finset.mul_sum, ← Finset.sum_add_distrib]
        · simp [ite_eq_right h]
      rw [← Finset.univ_inter (B r), ← Finset.sum_ite_mem]
      simp only [hcoord]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ∉ J r := (Finset.mem_sdiff.1 hi).2
      refine exit_cross i (fun ξ => if ξ ∈ B r then S r ξ else 0) fun ξ v => ?_
      have hsame : ∀ r' ≤ r, S r' (Function.update ξ i v) = S r' ξ := fun r' h => by
        rw [hS, hS]
        exact Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem (hJ h hj) hi')]
      have hmem : Function.update ξ i v ∈ B r ↔ ξ ∈ B r := by
        simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr (by rw [hsame r le_rfl]) (forall₂_congr fun r' _ => ?_)
        exact imp_congr_right fun h => by rw [hsame r' h.le]
      simp only [hmem, hsame r le_rfl]
    calc a * ((B r).card : ℝ) = ∑ ξ ∈ B r, (a + 2 * c ξ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum hpt
  have hcard : (Finset.univ.filter fun ξ : ι → Fin 4 => ∃ r ∈ R, a ≤ exit_sq (S r ξ)).card ≤
      ∑ r ∈ R, (B r).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have s1 : a * ((Finset.univ.filter fun ξ : ι → Fin 4 => ∃ r ∈ R, a ≤ exit_sq (S r ξ)).card : ℝ)
      ≤ a * ∑ r ∈ R, ((B r).card : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) ha
  have s2 : a * ∑ r ∈ R, ((B r).card : ℝ) ≤
      ∑ r ∈ R, ∑ ξ ∈ B r, exit_sq (∑ i ∈ Jm, unitStep (ξ i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hone
  have s3 : ∑ ξ ∈ R.biUnion B, exit_sq (∑ i ∈ Jm, unitStep (ξ i)) ≤
      ∑ ξ : ι → Fin 4, exit_sq (∑ i ∈ Jm, unitStep (ξ i)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ξ _ _ => ?_
    unfold exit_sq
    positivity
  rw [Finset.sum_biUnion hdisj] at s3
  exact (s1.trans s2).trans (s3.trans (le_of_eq (exit_second Jm)))

/-! ### The law of the samples -/

/-- The law of one step is a probability measure. -/
private lemma exit_step_prob :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Each of the four steps has probability `1/4`. -/
private lemma exit_step_atom (e : Fin 4) :
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)) {e} = 4⁻¹ := by
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  simp

/-- Each word of the first `n` steps has probability `4⁻ⁿ`. -/
private lemma exit_words (n : ℕ) (G : Finset (Fin n → Fin 4)) :
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))
      {d | (fun i : Fin n => d i) ∈ G} = (G.card : ℝ≥0∞) * 4⁻¹ ^ n := by
  have := exit_step_prob
  have hm : Measurable fun (d : ℕ → Fin 4) (i : Fin n) => d i := by fun_prop
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))
    (f := fun i : Fin n => (i : ℕ)) Fin.val_injective
  have e : {d : ℕ → Fin 4 | (fun i : Fin n => d i) ∈ G} =
      (fun (d : ℕ → Fin 4) (i : Fin n) => d i) ⁻¹' (G : Set (Fin n → Fin 4)) := by
    ext d
    simp
  rw [e, ← Measure.map_apply hm G.measurableSet, h, Measure.infinitePi_eq_pi,
    ← sum_measure_singleton]
  simp [Measure.pi_singleton, exit_step_atom]

/-- A uniform jump time falls before `s` with probability at most `s / T`. -/
private lemma exit_time {T s : ℝ≥0} (hs : s ≤ T) :
    (T : ℝ≥0∞) * volume {v : unitInterval | (T : ℝ) * (v : ℝ) ≤ s} ≤ s := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with h | h
  · simp [← h]
  have h' : (0 : ℝ) < T := by exact_mod_cast h
  have hs' : (s : ℝ) ≤ T := by exact_mod_cast hs
  have e : {v : unitInterval | (T : ℝ) * (v : ℝ) ≤ s} =
      Set.Iic ⟨s / T, div_nonneg s.property h'.le, (div_le_one h').2 hs'⟩ := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_Iic, ← Subtype.coe_le_coe]
    exact (le_div_iff₀' h').symm
  rw [e, unitInterval.volume_Iic, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul h'.le,
    mul_div_cancel₀ _ h'.ne', ENNReal.ofReal_coe_nnreal]

/-- The mean of the Poisson number of jumps is its parameter. -/
private lemma exit_mean (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂ProbabilityTheory.poissonMeasure r = r := by
  have h1 : ∑' n : ℕ, ProbabilityTheory.poissonMeasure r {n} = 1 := by
    have := lintegral_countable' (μ := ProbabilityTheory.poissonMeasure r)
      fun _ => (1 : ℝ≥0∞)
    simpa using this.symm
  have hstep : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * ProbabilityTheory.poissonMeasure r {n + 1} =
      r * ProbabilityTheory.poissonMeasure r {n} := fun n => by
    rw [ProbabilityTheory.poissonMeasure_singleton, ProbabilityTheory.poissonMeasure_singleton,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal (p := r),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  rw [lintegral_countable', tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add, hstep, ENNReal.tsum_mul_left, h1, mul_one]

/-! ### The maximal inequality -/

/-- The maximal inequality for the lifted walk, §9.2 [ss:density:2]. -/
theorem walk_maximal : ∃ C : ℝ, 0 < C ∧ ∀ (T s : ℝ≥0) (ρ : ℝ), s ≤ T → 0 < ρ →
    walkLaw T (walkExit T s ρ) ≤ ENNReal.ofReal (C * s / ρ ^ 2) := by
  refine ⟨4, by norm_num, fun T s ρ hs hρ => ?_⟩
  have := exit_step_prob
  have hE := exit_measurable T s ρ
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  set p := volume {v : unitInterval | (T : ℝ) * (v : ℝ) ≤ s} with hp
  set c := ENNReal.ofReal (ρ ^ 2)⁻¹ with hc
  have hA : ∀ n : ℕ, ∀ i : Fin n,
      MeasurableSet {u : ℕ → unitInterval | (T : ℝ) * (u i : ℝ) ≤ s} := fun n i => by
    have : Measurable fun u : ℕ → unitInterval => (T : ℝ) * (u i : ℝ) := by fun_prop
    exact measurableSet_le this measurable_const
  -- for given jump times the steps obey Kolmogorov's inequality
  have key : ∀ (n : ℕ) (u : ℕ → unitInterval),
      Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))
        (Prod.mk u ⁻¹' (Prod.mk n ⁻¹' walkExit T s ρ)) ≤
      c * ∑ i : Fin n, {u : ℕ → unitInterval | (T : ℝ) * (u i : ℝ) ≤ s}.indicator 1 u := by
    intro n u
    classical
    set J : ℝ → Finset (Fin n) := fun r =>
      Finset.univ.filter fun i : Fin n => (T : ℝ) * (u i : ℝ) ≤ r with hJ
    set R : Finset ℝ := insert 0 ((Finset.univ.image fun i : Fin n => (T : ℝ) * (u i : ℝ)).filter
      (· ≤ (s : ℝ))) with hR
    have hJm : Monotone J := fun r r' h i hi => by
      simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans h
    have hRs : ∀ r ∈ R, r ≤ (s : ℝ) := fun r hr => by
      rcases Finset.mem_insert.1 hr with h | h
      · exact h ▸ s.property
      · exact (Finset.mem_filter.1 h).2
    set G : Finset (Fin n → Fin 4) := Finset.univ.filter fun ξ =>
      ∃ r ∈ R, ρ ^ 2 ≤ exit_sq (∑ i ∈ J r, unitStep (ξ i)) with hG
    have hsub : Prod.mk u ⁻¹' (Prod.mk n ⁻¹' walkExit T s ρ) ⊆
        {d : ℕ → Fin 4 | (fun i : Fin n => d i) ∈ G} := by
      intro d hd
      obtain ⟨r, hr0, hrs, h⟩ := hd
      obtain ⟨r', h0, h1, h2, h3⟩ := exit_last T (n, u, d) hr0
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, r', ?_, ?_⟩
      · rcases h2 with h2 | ⟨i, hi, h2⟩
        · exact h2 ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨?_, h1.trans hrs⟩)
          exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, h2.symm⟩
      · rw [← h3, exit_pos] at h
        set x := ∑ i ∈ J r', unitStep (d i)
        change ρ ≤ (planeDist x 0 : ℝ) at h
        have hx : (planeDist x 0 : ℝ) ^ 2 ≤ exit_sq x := by
          have e : planeDist x 0 = max x.1.natAbs x.2.natAbs := by simp [planeDist]
          have a1 : ((x.1.natAbs : ℕ) : ℝ) ^ 2 = (x.1 : ℝ) ^ 2 := by
            rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
          have a2 : ((x.2.natAbs : ℕ) : ℝ) ^ 2 = (x.2 : ℝ) ^ 2 := by
            rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
          rw [e, exit_sq]
          rcases max_choice x.1.natAbs x.2.natAbs with hm | hm <;> rw [hm]
          · rw [a1]; exact le_add_of_nonneg_right (sq_nonneg _)
          · rw [a2]; exact le_add_of_nonneg_left (sq_nonneg _)
        exact (pow_le_pow_left₀ hρ.le h 2).trans hx
    have hkol := exit_kolmogorov hJm (Jm := J s) (R := R) (fun r hr => hJm (hRs r hr))
      hρ2.le
    rw [Fintype.card_fin] at hkol
    have hreal : (G.card : ℝ) * (4⁻¹) ^ n ≤ (ρ ^ 2)⁻¹ * ((J s).card : ℝ) := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_assoc,
        le_inv_mul_iff₀ hρ2]
      exact hkol
    have hsum : ∑ i : Fin n, {u : ℕ → unitInterval | (T : ℝ) * (u i : ℝ) ≤ s}.indicator
        (1 : (ℕ → unitInterval) → ℝ≥0∞) u = ((J s).card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, hJ, Finset.sum_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Set.indicator_apply]
    refine (measure_mono hsub).trans ?_
    rw [exit_words, hsum, hc]
    have h4 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal 4⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [h4, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast G.card,
      ← ENNReal.ofReal_natCast (J s).card, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hn : ∀ n : ℕ, ((Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))))
        (Prod.mk n ⁻¹' walkExit T s ρ) ≤ c * p * (n : ℝ≥0∞) := by
    intro n
    rw [Measure.prod_apply (measurable_prodMk_left hE)]
    refine (lintegral_mono (key n)).trans (le_of_eq ?_)
    have hm : ∀ i : Fin n, Measurable
        ({u : ℕ → unitInterval | (T : ℝ) * (u i : ℝ) ≤ s}.indicator
          (1 : (ℕ → unitInterval) → ℝ≥0∞)) := fun i => measurable_one.indicator (hA n i)
    have hev : ∀ i : Fin n, (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))
        {u | (T : ℝ) * (u i : ℝ) ≤ s} = p := fun i => by
      have h1 : Measurable fun v : unitInterval => (T : ℝ) * (v : ℝ) := by fun_prop
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
        (i : ℕ)).measure_preimage (measurableSet_le h1 measurable_const).nullMeasurableSet
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hm i),
      lintegral_finsetSum _ fun i _ => hm i]
    simp only [lintegral_indicator_one (hA n _), hev, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold walkLaw
  rw [Measure.prod_apply hE]
  refine (lintegral_mono hn).trans ?_
  rw [lintegral_const_mul _ (measurable_of_countable _), exit_mean]
  calc c * p * ((4 * T : ℝ≥0) : ℝ≥0∞) = c * 4 * ((T : ℝ≥0∞) * p) := by push_cast; ring
    _ ≤ c * 4 * s := mul_le_mul_right (exit_time hs) _
    _ = ENNReal.ofReal (4 * s / ρ ^ 2) := by
        rw [hc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine congrArg ENNReal.ofReal ?_
        ring

/-! ### Reversal of the path -/

/-- The reversal of the path preserves the law of the walk. -/
private lemma exit_reverse_law (T : ℝ≥0) :
    MeasurePreserving exit_reverse (walkLaw T) (walkLaw T) := by
  have := exit_step_prob
  have hu : MeasurePreserving (fun (u : ℕ → unitInterval) i => unitInterval.symm (u i))
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => (volume : Measure unitInterval))
      fun _ => unitInterval.measurable_symm]
    simp only [unitInterval.measurePreserving_symm.map_eq]
  have hflip : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))).map exit_flip =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)) := by
    refine Measure.ext_of_singleton fun e => ?_
    have h2 : ∀ a b, exit_flip a = b ↔ a = exit_flip b := by decide
    have h3 : exit_flip ⁻¹' {e} = {exit_flip e} := by
      ext a
      exact h2 a e
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), h3,
      exit_step_atom, exit_step_atom]
  have hd : MeasurePreserving (fun (d : ℕ → Fin 4) i => exit_flip (d i))
      (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))
      (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) := by
    have hf : Measurable exit_flip := measurable_of_countable _
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi
      (fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) fun _ => hf]
    simp only [hflip]
  unfold walkLaw
  exact (MeasurePreserving.id _).prod (hu.prod hd)

/-- Almost surely the jump times are distinct and lie strictly inside the time interval. -/
private lemma exit_generic (T : ℝ≥0) : ∀ᵐ w ∂walkLaw T,
    (∀ i, (w.2.1 i : ℝ) ≠ 0 ∧ (w.2.1 i : ℝ) ≠ 1) ∧ ∀ i j, i ≠ j → w.2.1 i ≠ w.2.1 j := by
  have := exit_step_prob
  have h : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)),
      (∀ i, u i ≠ 0 ∧ u i ≠ 1) ∧ ∀ i j, i ≠ j → u i ≠ u j := by
    refine Filter.Eventually.and (ae_all_iff.2 fun i => ?_)
      (ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_)
    · have h := (measurePreserving_eval_infinitePi
        (fun _ : ℕ => (volume : Measure unitInterval)) i).quasiMeasurePreserving
      exact (h.ae (Measure.ae_ne volume (0 : unitInterval))).and (h.ae (Measure.ae_ne volume 1))
    · rcases eq_or_ne i j with hij | hij
      · exact ae_of_all _ fun _ h => absurd hij h
      have hd : ∀ᵐ q ∂(volume : Measure unitInterval).prod volume, q.1 ≠ q.2 := by
        refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun x =>
          (Measure.ae_ne volume x).mono fun y hy => hy.symm)
        exact (measurableSet_eq_fun measurable_fst measurable_snd).compl
      rw [← Measure.infinitePi_map_eval_prod
        (P := fun _ : ℕ => (volume : Measure unitInterval)) hij] at hd
      have hm : Measurable fun u : ℕ → unitInterval => (u i, u j) := by fun_prop
      exact (ae_of_ae_map hm.aemeasurable hd).mono fun u hu _ => hu
  unfold walkLaw
  refine ((Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae h).mono
    fun w hw => ⟨fun i => ⟨fun h0 => (hw.1 i).1 (Subtype.ext h0),
      fun h1 => (hw.1 i).2 (Subtype.ext h1)⟩, hw.2⟩

/-- A site at max distance `ρ` stays at distance at least `ρ` after the subtraction of a return,
when `2ρ` is at most the side. -/
private lemma exit_far (X : Space) {ρ : ℕ} (hX : X.SideGE (2 * ρ)) {x y : Plane}
    (hx : planeDist x 0 = ρ) (hy : X.same y 0) : ρ ≤ planeDist (x - y) 0 := by
  cases X with
  | plane =>
    simp only [Space.same] at hy
    rw [hy, sub_zero, hx]
  | torus l hl =>
    simp only [Space.SideGE] at hX
    have h2 : 2 * ρ ≤ l := by exact_mod_cast hX
    simp only [Space.same, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
    have key : ∀ a b : ℤ, a.natAbs ≤ ρ → (l : ℤ) ∣ b → a.natAbs ≤ (a - b).natAbs := by
      intro a b ha hb
      rcases eq_or_ne b 0 with h | h
      · simp [h]
      have : l ≤ b.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 h) (Int.natCast_dvd.1 hb)
      omega
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_sub,
      Prod.snd_sub] at hx ⊢
    have k1 := key x.1 y.1 (by omega) hy.1
    have k2 := key x.2 y.2 (by omega) hy.2
    omega

/-- The return event is symmetric under the change of sign of the end point. -/
private lemma exit_same_neg (X : Space) {y : Plane} (h : X.same y 0) : X.same (-y) 0 := by
  cases X with
  | plane =>
    simp only [Space.same] at h ⊢
    rw [h, neg_zero]
  | torus l hl =>
    simp only [Space.same, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Prod.fst_zero, Prod.snd_zero,
      Int.cast_zero] at h ⊢
    simp [h.1, h.2]

/-- A returning path that leaves the box in the second half of the time only is reversed into a
returning path that leaves it in the first half. -/
private lemma exit_reversed (X : Space) {T : ℝ} (hT : 0 < T) {ρ : ℕ} (hρ : 0 < ρ)
    (hX : X.SideGE (2 * ρ)) {w : WalkSample}
    (h0 : ∀ i, (w.2.1 i : ℝ) ≠ 0 ∧ (w.2.1 i : ℝ) ≠ 1) (hd : ∀ i j, i ≠ j → w.2.1 i ≠ w.2.1 j)
    (hret : w ∈ walkReturn X T) (hex : w ∈ walkExit T T ρ) (hnot : w ∉ walkExit T (T / 2) ρ) :
    exit_reverse w ∈ walkReturn X T ∩ walkExit T (T / 2) ρ := by
  obtain ⟨n, u, d⟩ := w
  change ∀ i, (u i : ℝ) ≠ 0 ∧ (u i : ℝ) ≠ 1 at h0
  change ∀ i j, i ≠ j → u i ≠ u j at hd
  have hpos : ∀ i, (0 : ℝ) < u i := fun i => lt_of_le_of_ne (u i).property.1 (h0 i).1.symm
  have hlt : ∀ i, (u i : ℝ) < 1 := fun i => lt_of_le_of_ne (u i).property.2 (h0 i).2
  have hle : ∀ i j : Fin n, T * (u i : ℝ) ≤ T * (u j : ℝ) ↔ (u i : ℝ) ≤ u j := fun i j =>
    mul_le_mul_iff_of_pos_left hT
  set F : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
    (ρ : ℝ) ≤ planeDist (walkPos T (n, u, d) (T * (u i : ℝ))) 0 with hF
  have hFne : F.Nonempty := by
    obtain ⟨r, hr0, -, h⟩ := hex
    obtain ⟨r', -, -, h2, h3⟩ := exit_last T (n, u, d) hr0
    rw [← h3] at h
    rcases h2 with h2 | ⟨i, hi, h2⟩
    · have e : walkPos T (n, u, d) 0 = 0 := by
        rw [exit_pos, Finset.sum_eq_zero]
        intro i hi
        exact absurd (Finset.mem_filter.1 hi).2 (not_le.2 (mul_pos hT (hpos i)))
      rw [h2, e] at h
      have : (ρ : ℝ) ≤ 0 := by simpa [planeDist] using h
      exact absurd this (not_le.2 (by exact_mod_cast hρ))
    · rw [h2] at h
      exact ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨i0, hi0, hmin⟩ := F.exists_min_image (fun i => (u i : ℝ)) hFne
  have hi0' : ρ ≤ planeDist (walkPos T (n, u, d) (T * (u i0 : ℝ))) 0 := by
    exact_mod_cast (Finset.mem_filter.1 hi0).2
  set before : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (u i : ℝ) < u i0 with hbef
  set after : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (u i0 : ℝ) < u i with haft
  have hsplit : (Finset.univ.filter fun i : Fin n => T * (u i : ℝ) ≤ T * (u i0 : ℝ)) =
      insert i0 before := by
    ext i
    simp only [hbef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hle]
    constructor
    · intro h
      rcases eq_or_ne i i0 with h' | h'
      · exact Or.inl h'
      exact Or.inr (lt_of_le_of_ne h fun e =>
        hd i i0 (fun c => h' (Fin.ext c)) (Subtype.ext e))
    · rintro (h | h)
      · rw [h]
      · exact h.le
  have hτ : walkPos T (n, u, d) (T * (u i0 : ℝ)) =
      unitStep (d i0) + ∑ i ∈ before, unitStep (d i) := by
    rw [exit_pos, hsplit, Finset.sum_insert (by simp [hbef])]
  have hbefore : planeDist (∑ i ∈ before, unitStep (d i)) 0 < ρ := by
    rcases before.eq_empty_or_nonempty with h | h
    · simpa [h, planeDist] using hρ
    obtain ⟨j, hj, hmax⟩ := before.exists_max_image (fun i => (u i : ℝ)) h
    have hj' : (u j : ℝ) < u i0 := (Finset.mem_filter.1 hj).2
    have e : (Finset.univ.filter fun i : Fin n => T * (u i : ℝ) ≤ T * (u j : ℝ)) = before := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hle]
      exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans_lt hj'⟩, fun h => hmax i h⟩
    have hjF : j ∉ F := fun c => absurd (hmin j c) (not_le.2 hj')
    have : ¬ (ρ : ℝ) ≤ planeDist (walkPos T (n, u, d) (T * (u j : ℝ))) 0 := fun c =>
      hjF (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩)
    rw [exit_pos, e] at this
    exact_mod_cast not_le.1 this
  have hdist : planeDist (walkPos T (n, u, d) (T * (u i0 : ℝ))) 0 = ρ := by
    have hstep : ∀ e, (unitStep e).1.natAbs ≤ 1 ∧ (unitStep e).2.natAbs ≤ 1 := by decide
    have h1 := hstep (d i0)
    rw [hτ] at hi0' ⊢
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_add,
      Prod.snd_add] at hi0' hbefore ⊢
    omega
  have hhalf : T / 2 < T * (u i0 : ℝ) := by
    by_contra c
    exact hnot ⟨_, (mul_pos hT (hpos i0)).le, not_lt.1 c, (Finset.mem_filter.1 hi0).2⟩
  set A : Finset ℝ := insert 0 (after.image fun i : Fin n => T * (1 - (u i : ℝ))) with hA
  have h0A : (0 : ℝ) ∈ A := Finset.mem_insert_self _ _
  have hne : A.Nonempty := ⟨0, h0A⟩
  set r := A.max' hne with hr
  have hr0 : 0 ≤ r := A.le_max' 0 h0A
  have hrh : r ≤ T / 2 := by
    refine A.max'_le hne _ fun y hy => ?_
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]; positivity
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    have h1 : (u i0 : ℝ) < u i := (Finset.mem_filter.1 hi).2
    have h2 := mul_lt_mul_of_pos_left h1 hT
    linarith
  have hiff : ∀ i : Fin n, T * (1 - (u i : ℝ)) ≤ r ↔ (u i0 : ℝ) < u i := by
    intro i
    constructor
    · intro h
      rcases Finset.mem_insert.1 (A.max'_mem hne) with c | c
      · rw [← hr] at c
        have := mul_pos hT (sub_pos.2 (hlt i))
        linarith
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 c
      rw [← hr] at e
      rw [← e] at h
      have h1 : (u i0 : ℝ) < u j := (Finset.mem_filter.1 hj).2
      have h2 := le_of_mul_le_mul_left h hT
      linarith
    · intro h
      exact A.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
  set Z := ∑ i : Fin n, unitStep (d i) with hZ
  have hend : walkPos T (n, u, d) T = Z := by
    rw [exit_pos, Finset.filter_true_of_mem fun (i : Fin n) _ =>
      mul_le_of_le_one_right hT.le (u i).property.2]
  have hZsplit : walkPos T (n, u, d) (T * (u i0 : ℝ)) + ∑ i ∈ after, unitStep (d i) = Z := by
    have e : (Finset.univ.filter fun i : Fin n => ¬ T * (u i : ℝ) ≤ T * (u i0 : ℝ)) = after :=
      Finset.filter_congr fun i _ => by rw [hle, not_le]
    rw [exit_pos, ← e]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hflip : ∀ e, unitStep (exit_flip e) = -unitStep e := by decide
  have hrev : ∀ t : ℝ, walkPos T (exit_reverse (n, u, d)) t =
      -∑ i ∈ Finset.univ.filter (fun i : Fin n => T * (1 - (u i : ℝ)) ≤ t), unitStep (d i) := by
    intro t
    rw [exit_reverse, exit_pos, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i _ => hflip _
    rw [unitInterval.coe_symm_eq]
  refine ⟨?_, r, hr0, hrh, ?_⟩
  · have e : walkPos T (exit_reverse (n, u, d)) T = -Z := by
      rw [hrev, Finset.filter_true_of_mem fun (i : Fin n) _ =>
        mul_le_of_le_one_right hT.le (by linarith [(u i).property.1])]
    rw [walkReturn, Set.mem_ofPred_eq, e]
    refine exit_same_neg X ?_
    rw [← hend]
    exact hret
  · have e : walkPos T (exit_reverse (n, u, d)) r =
        walkPos T (n, u, d) (T * (u i0 : ℝ)) - Z := by
      have e1 : (Finset.univ.filter fun i : Fin n => T * (1 - (u i : ℝ)) ≤ r) = after :=
        Finset.filter_congr fun i _ => hiff i
      rw [hrev, e1, ← hZsplit]
      abel
    have hZret : X.same Z 0 := by
      rw [← hend]
      exact hret
    rw [e]
    exact_mod_cast exit_far X hX hdist hZret

/-- By reversal of the returning paths the exit may be assumed in the first half of the time. On a
torus the radius is at most half of the side, so that the exit is one in the periodic distance,
§9.2 [ss:density:2]. -/
theorem walk_exit_half (X : Space) (T : ℝ≥0) {ρ : ℕ} (hρ : 0 < ρ) (hX : X.SideGE (2 * ρ)) :
    walkLaw T (walkReturn X T ∩ walkExit T T ρ) ≤
      2 * walkLaw T (walkReturn X T ∩ walkExit T (T / 2) ρ) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with hT | hT
  · have e : (T : ℝ) / 2 = T := by rw [← hT]; simp
    rw [e, two_mul]
    exact le_self_add
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set A := walkReturn X T ∩ walkExit T (T / 2) ρ with hA
  have hAm : MeasurableSet A := (walk_measurable X T).2.2.inter (exit_measurable _ _ _)
  have hsub : (walkReturn X T ∩ walkExit T T ρ : Set WalkSample) ≤ᵐ[walkLaw T]
      (A ∪ exit_reverse ⁻¹' A : Set WalkSample) := by
    filter_upwards [exit_generic T] with w hw
    intro h
    by_cases h' : w ∈ walkExit T (T / 2) ρ
    · exact Or.inl ⟨h.1, h'⟩
    · exact Or.inr (exit_reversed X hT' hρ hX hw.1 hw.2 h.1 h.2 h')
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (le_of_eq ?_))
  rw [(exit_reverse_law T).measure_preimage hAm.nullMeasurableSet, two_mul]

/-! ### The split at half of the time -/

/-- Almost surely the walk starts at the origin. -/
private lemma exit_start (T : ℝ≥0) : ∀ᵐ w ∂walkLaw T, walkPos T w 0 = 0 := by
  have := exit_step_prob
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with hT | hT
  · have h : ∀ᵐ n : ℕ ∂ProbabilityTheory.poissonMeasure (4 * T), n = 0 := by
      refine ae_iff_of_countable.2 fun n hn => ?_
      by_contra c
      apply hn
      rw [ProbabilityTheory.poissonMeasure_singleton, ← hT]
      simp [zero_pow c]
    unfold walkLaw
    refine (Measure.quasiMeasurePreserving_fst.ae h).mono fun w hw => ?_
    simp [walkPos, hw]
  refine (exit_generic T).mono fun w hw => Finset.sum_eq_zero fun i _ => ite_eq_right ?_
  have h1 : (0 : ℝ) < w.2.1 i := lt_of_le_of_ne (w.2.1 i).property.1 (hw.1 i).1.symm
  exact not_le.2 (mul_pos (by exact_mod_cast hT) h1)

/-- The return after an exit seen on a finite grid of the first half of the time: the increments
over the grid and the increment over the second half are independent. -/
private lemma exit_grid (X : Space) (T : ℝ≥0) (ρ : ℝ) {K : ℝ≥0∞}
    (hK : ∀ y : Plane, walkLaw (T / 2) {w | X.same (walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0)) y} ≤ K)
    (M : ℕ) (σ : ℕ → ℝ≥0) (hσ : Monotone σ) (h0 : σ 0 = 0) (hM : σ M = T / 2) :
    walkLaw T (walkReturn X T ∩ {w | ∃ k ≤ M, ρ ≤ planeDist (walkPos T w (σ k)) 0}) ≤
      walkLaw T {w | ∃ k ≤ M, ρ ≤ planeDist (walkPos T w (σ k)) 0} * K := by
  have hprob := fun S : ℝ≥0 => walkLaw_prob S
  have hm : ∀ s : ℝ, Measurable fun w => walkPos T w s := fun s =>
    (walk_measurable Space.plane T).1 s
  set V : WalkSample → Fin M → Plane := fun w m =>
    walkPos T w (σ (m + 1)) - walkPos T w (σ m) with hV
  set Δ : WalkSample → Plane := fun w =>
    walkPos T w T - walkPos T w (T / 2 : ℝ≥0) with hΔ
  have hVm : Measurable V := Measurable.of_eval fun m => (hm _).sub (hm _)
  have hΔm : Measurable Δ := (hm _).sub (hm _)
  set P : (Fin M → Plane) → ℕ → Plane := fun v k =>
    ∑ m ∈ Finset.range k, if h : m < M then v ⟨m, h⟩ else 0 with hP
  set S : Set (Fin M → Plane) := {v | ∃ k ≤ M, ρ ≤ planeDist (P v k) 0} with hS
  set B : (Fin M → Plane) → Set Plane := fun v => {x | X.same (x + P v M) 0} with hB
  have hae : ∀ᵐ w ∂walkLaw T, ∀ k ≤ M, P (V w) k = walkPos T w (σ k) := by
    refine (exit_start T).mono fun w hw k hk => ?_
    have e : P (V w) k = ∑ m ∈ Finset.range k,
        (walkPos T w (σ (m + 1)) - walkPos T w (σ m)) :=
      Finset.sum_congr rfl fun m hm => by
        simp only [hV, dite_eq_left (lt_of_lt_of_le (Finset.mem_range.1 hm) hk)]
    rw [e, Finset.sum_range_sub (fun m => walkPos T w (σ m)), h0, NNReal.coe_zero, hw, sub_zero]
  have hG : ({w | ∃ k ≤ M, ρ ≤ planeDist (walkPos T w (σ k)) 0} : Set WalkSample)
      =ᵐ[walkLaw T] (V ⁻¹' S : Set WalkSample) := by
    refine Filter.eventuallyEqSet_iff.2 (hae.mono fun w hw => ?_)
    simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq]
    exact exists_congr fun k => and_congr_right fun hk => by rw [hw k hk]
  have hRG : (walkReturn X T ∩ {w | ∃ k ≤ M, ρ ≤ planeDist (walkPos T w (σ k)) 0} :
      Set WalkSample) =ᵐ[walkLaw T] ({w | V w ∈ S ∧ Δ w ∈ B (V w)} : Set WalkSample) := by
    refine Filter.eventuallyEqSet_iff.2
      ((hae.and (Filter.eventuallyEqSet_iff.1 hG)).mono fun w hw => ?_)
    have e : Δ w + P (V w) M = walkPos T w T := by
      rw [hw.1 M le_rfl, hM]
      exact sub_add_cancel _ _
    simp only [Set.mem_inter_iff, hB, Set.mem_ofPred_eq, e]
    exact ⟨fun h => ⟨hw.2.1 h.2, h.1⟩, fun h => ⟨h.2, hw.2.2 h.1⟩⟩
  -- the increments over the grid and over the second half are independent
  have hhalf : T - T / 2 = T / 2 := by
    refine NNReal.eq ?_
    rw [NNReal.coe_sub (NNReal.half_le_self T)]
    push_cast
    ring
  have hfac : ∀ v x, walkLaw T {w | V w = v ∧ Δ w = x} = walkLaw T (V ⁻¹' {v}) *
      walkLaw (T / 2) {w | walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0) = x} := by
    intro v x
    set τ : Fin (M + 1) → ℝ≥0 := fun i => σ i with hτ
    have hτm : Monotone τ := hσ.comp Fin.val_strictMono.monotone
    have hτl : τ (Fin.last M) = T / 2 := by simp [hτ, hM]
    have hτT : τ (Fin.last M) ≤ T := hτl ▸ NNReal.half_le_self T
    set τ' : Fin (M + 2) → ℝ≥0 := Fin.snoc τ T with hτ'
    have hτ'm : Monotone τ' := by
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.succ_last, hτ', Fin.snoc_castSucc, Fin.snoc_last]
        exact hτT
      · rw [Fin.succ_castSucc, hτ', Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hτm Fin.castSucc_lt_succ.le
    have h1 := walk_increments T hτm hτT v
    have h2 := walk_increments T hτ'm (by simp [hτ']) (Fin.snoc v x)
    have e1 : {w | ∀ i : Fin M, walkPos T w (τ i.succ) - walkPos T w (τ i.castSucc) = v i} =
        V ⁻¹' {v} := by
      ext w
      simp [hτ, hV, funext_iff]
    have e2 : {w | ∀ i : Fin (M + 1),
        walkPos T w (τ' i.succ) - walkPos T w (τ' i.castSucc) =
          (Fin.snoc v x : Fin (M + 1) → Plane) i} = {w | V w = v ∧ Δ w = x} := by
      ext w
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ' (n := M), Fin.succ_castSucc,
        Fin.succ_last, hτ', Fin.snoc_castSucc, Fin.snoc_last, hτl]
      simp [hτ, hV, hΔ, funext_iff]
    rw [e1] at h1
    rw [e2, Fin.prod_univ_castSucc] at h2
    simp only [Fin.succ_castSucc, Fin.succ_last, hτ', Fin.snoc_castSucc, Fin.snoc_last, hτl,
      hhalf] at h2
    rw [h2, ← h1, walkProb, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hunion : {w | V w ∈ S ∧ Δ w ∈ B (V w)} ⊆
      ⋃ v ∈ S, ⋃ x ∈ B v, {w | V w = v ∧ Δ w = x} := fun w hw =>
    Set.mem_biUnion hw.1 (Set.mem_biUnion hw.2 ⟨rfl, rfl⟩)
  have hsecond : ∀ v, ∑' x : B v,
      walkLaw (T / 2) {w | walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0) = x} ≤ K := by
    intro v
    have hmf : Measurable fun w => walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0) :=
      (walk_measurable Space.plane (T / 2 : ℝ≥0)).1 _
    have h := tsum_measure_preimage_singleton (μ := walkLaw (T / 2)) (Set.to_countable (B v))
      (f := fun w => walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0))
      (fun y _ => hmf (measurableSet_singleton y))
    refine h.le.trans ((measure_mono fun w hw => ?_).trans (hK (-P v M)))
    change X.same (walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0) + P v M) 0 at hw
    change X.same (walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0)) (-P v M)
    cases X with
    | plane =>
      simp only [Space.same] at hw ⊢
      exact eq_neg_of_add_eq_zero_left hw
    | torus l hl =>
      simp only [Space.same, Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.fst_neg, Prod.snd_neg,
        Int.cast_neg, Prod.fst_zero, Prod.snd_zero, Int.cast_zero] at hw ⊢
      exact ⟨eq_neg_of_add_eq_zero_left hw.1, eq_neg_of_add_eq_zero_left hw.2⟩
  rw [measure_congr hRG, measure_congr hG]
  refine (measure_mono hunion).trans ?_
  refine (measure_biUnion_le _ (Set.to_countable S) _).trans ?_
  have hV1 : ∑' v : S, walkLaw T (V ⁻¹' {(v : Fin M → Plane)}) = walkLaw T (V ⁻¹' S) :=
    tsum_measure_preimage_singleton (Set.to_countable S)
      fun y _ => hVm (measurableSet_singleton y)
  rw [← hV1, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun v => ?_
  refine (measure_biUnion_le _ (Set.to_countable (B v)) _).trans ?_
  simp only [hfac]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (hsecond v) _

/-- The return after an exit in the first half of the time costs the supremum of the kernel at time
`T / 2`, §9.2 [ss:density:2]. -/
theorem walk_exit_sup (X : Space) (T : ℝ≥0) (ρ : ℝ) {K : ℝ≥0∞}
    (hK : ∀ y : Plane, walkLaw (T / 2) {w | X.same (walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0)) y} ≤ K) :
    walkLaw T (walkReturn X T ∩ walkExit T (T / 2) ρ) ≤ walkLaw T (walkExit T (T / 2) ρ) * K := by
  set σ : ℕ → ℕ → ℝ≥0 := fun j k => T / 2 * k / 2 ^ j with hσ
  set G : ℕ → Set WalkSample := fun j =>
    {w | ∃ k ≤ 2 ^ j, ρ ≤ planeDist (walkPos T w (σ j k)) 0} with hG
  have hcast : ∀ j k, (σ j k : ℝ) = (T : ℝ) / 2 * k / 2 ^ j := fun j k => by
    simp [hσ]
  have hmono : Monotone G := by
    refine monotone_nat_of_le_succ fun j w hw => ?_
    obtain ⟨k, hk, h⟩ := hw
    refine ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
    have e : σ (j + 1) (2 * k) = σ j k := by
      refine NNReal.eq ?_
      rw [hcast, hcast, pow_succ]
      push_cast
      field_simp
    rwa [e]
  have hsub : ∀ j, G j ⊆ walkExit T (T / 2) ρ := by
    intro j w hw
    obtain ⟨k, hk, h⟩ := hw
    refine ⟨σ j k, (σ j k).property, ?_, h⟩
    rw [hcast, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  have hcover : walkExit T (T / 2) ρ ⊆ ⋃ j, G j := by
    intro w hw
    obtain ⟨r, hr0, hr, h⟩ := hw
    refine Set.mem_iUnion.2 ?_
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (T : ℝ) / 2 by positivity) with hH | hH
    · have e : r = 0 := le_antisymm (hH ▸ hr) hr0
      refine ⟨0, 0, Nat.zero_le _, ?_⟩
      rw [hcast, Nat.cast_zero, mul_zero, zero_div]
      rwa [e] at h
    obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (walkPos_path T r w).1
    have hrb : 0 < b - r := sub_pos.2 hb
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hrb hH) (show (1 / 2 : ℝ) < 1 by norm_num)
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    set k := ⌈r * 2 ^ j / ((T : ℝ) / 2)⌉₊ with hk
    have hk1 : r * 2 ^ j / ((T : ℝ) / 2) ≤ k := Nat.le_ceil _
    have hk2 : (k : ℝ) < r * 2 ^ j / ((T : ℝ) / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk3 : k ≤ 2 ^ j := by
      refine Nat.ceil_le.2 ?_
      rw [div_le_iff₀ hH]
      push_cast
      rw [mul_comm ((2 : ℝ) ^ j)]
      exact mul_le_mul_of_nonneg_right hr h2.le
    have hg1 : r ≤ (T : ℝ) / 2 * k / 2 ^ j := by
      rw [le_div_iff₀ h2, ← div_le_iff₀' hH]
      exact hk1
    have hg2 : (T : ℝ) / 2 * k / 2 ^ j < b := by
      have h3 : (T : ℝ) / 2 * k / 2 ^ j < r + (T : ℝ) / 2 * (1 / 2) ^ j := by
        have e : r + (T : ℝ) / 2 * (1 / 2) ^ j =
            (T : ℝ) / 2 * (r * 2 ^ j / ((T : ℝ) / 2) + 1) / 2 ^ j := by
          rw [mul_add, mul_div_cancel₀ _ hH.ne', one_div, inv_pow]
          field_simp
        rw [e, div_lt_div_iff_of_pos_right h2]
        exact mul_lt_mul_of_pos_left hk2 hH
      have h4 : (T : ℝ) / 2 * (1 / 2) ^ j < b - r := by
        rw [← lt_div_iff₀' hH]
        exact hj
      linarith
    refine ⟨j, k, hk3, ?_⟩
    rw [hcast]
    rcases eq_or_lt_of_le hg1 with e | hlt
    · rwa [← e]
    · have e : walkPos T w ((T : ℝ) / 2 * k / 2 ^ j) = walkPos T w r := hbs ⟨hlt, hg2⟩
      rwa [e]
  have hcov : walkReturn X T ∩ walkExit T (T / 2) ρ ⊆ ⋃ j, walkReturn X T ∩ G j := by
    rw [← Set.inter_iUnion]
    exact Set.inter_subset_inter_right _ hcover
  have hmonoR : Monotone fun j => walkReturn X T ∩ G j := fun i j h =>
    Set.inter_subset_inter_right _ (hmono h)
  refine (measure_mono hcov).trans ?_
  rw [hmonoR.measure_iUnion]
  refine iSup_le fun j => ?_
  have hmσ : Monotone (σ j) := fun a b h => by
    refine NNReal.coe_le_coe.1 ?_
    rw [hcast, hcast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h)
      (by positivity)) (by positivity)
  have h0 : σ j 0 = 0 := by simp [hσ]
  have h1 : σ j (2 ^ j) = T / 2 := by
    refine NNReal.eq ?_
    rw [hcast, NNReal.coe_div, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc,
      div_self (by positivity), mul_one, NNReal.coe_ofNat]
  exact (exit_grid X T ρ hK (2 ^ j) (σ j) hmσ h0 h1).trans
    (mul_le_mul_left (measure_mono (hsub j)) _)

/-! ### The exits of the returning paths -/

/-- The return with an exit from the ball of radius `l / 4`, on the torus of side `l` and on the
plane, §9.2 [ss:density:2]. -/
theorem walk_exit_le : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ≥0) (l : ℕ) (hl : 0 < l), 0 < T →
    walkLaw T (walkReturn (Space.torus l hl) T ∩ walkExit T T (l / 4)) ≤
        ENNReal.ofReal (C * (1 + T / (l : ℝ) ^ 2) / (l : ℝ) ^ 2) ∧
      walkLaw T (walkReturn Space.plane T ∩ walkExit T T (l / 4)) ≤
        ENNReal.ofReal (C / (l : ℝ) ^ 2) := by
  obtain ⟨A, hA, hmax⟩ := walk_maximal
  obtain ⟨B, hB, hret⟩ := walkReturn_le
  obtain ⟨-, D, hD, hpl⟩ := walkProb_le
  refine ⟨32 * A * (B + D) + 1, by positivity, fun T l hl hT => ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hT2 : 0 < T / 2 := by positivity
  have hc2 : ((T / 2 : ℝ≥0) : ℝ) = (T : ℝ) / 2 := by
    rw [NNReal.coe_div, NNReal.coe_ofNat]
  have hprob := walkLaw_prob T
  rcases Nat.lt_or_ge l 2 with h2 | h2
  · have hl1 : (l : ℝ) = 1 := by exact_mod_cast (show l = 1 by omega)
    refine ⟨prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_),
      prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)⟩ <;> rw [hl1]
    · have : 0 ≤ (32 * A * (B + D) + 1) * T := by positivity
      have : 0 < A * (B + D) := by positivity
      norm_num
      nlinarith
    · have : 0 < A * (B + D) := by positivity
      norm_num
      linarith
  set ρ := (l + 3) / 4 with hρ
  have hρ0 : 0 < ρ := by omega
  have hρl : (l : ℝ) / 4 ≤ ρ := by
    have : l ≤ 4 * ρ := by omega
    have : (l : ℝ) ≤ 4 * ρ := by exact_mod_cast this
    linarith
  have hρ2 : (2 * ρ : ℝ) ≤ l := by
    have : 2 * ρ ≤ l := by omega
    exact_mod_cast this
  have hex : walkExit T T (l / 4) ⊆ walkExit T T ρ := fun w ⟨r, h0, h1, h⟩ => by
    refine ⟨r, h0, h1, ?_⟩
    have : (l : ℝ) ≤ 4 * planeDist (walkPos T w r) 0 := by linarith
    have : l ≤ 4 * planeDist (walkPos T w r) 0 := by exact_mod_cast this
    have : ρ ≤ planeDist (walkPos T w r) 0 := by omega
    exact_mod_cast this
  have hmid := hmax T (T / 2) ρ (NNReal.half_le_self T) (by exact_mod_cast hρ0)
  rw [hc2] at hmid
  have all : ∀ (X : Space) (K : ℝ), 0 ≤ K → X.SideGE (2 * ρ) → (∀ y : Plane, walkLaw (T / 2)
      {w | X.same (walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0)) y} ≤ ENNReal.ofReal K) →
      walkLaw T (walkReturn X T ∩ walkExit T T (l / 4)) ≤
        ENNReal.ofReal (16 * A * T / (l : ℝ) ^ 2 * K) := fun X K hK hX hy => by
    refine (measure_mono (Set.inter_subset_inter_right _ hex)).trans
      ((walk_exit_half X T hρ0 hX).trans ?_)
    refine (mul_le_mul_right ((walk_exit_sup X T ρ hy).trans (mul_le_mul_left hmid _)) 2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : A * (T / 2) / (ρ : ℝ) ^ 2 ≤ A * (T / 2) / ((l : ℝ) / 4) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hρl 2)
    calc 2 * (A * (T / 2) / (ρ : ℝ) ^ 2 * K) ≤ 2 * (A * (T / 2) / ((l : ℝ) / 4) ^ 2 * K) := by
          gcongr
      _ = _ := by field_simp; ring
  constructor
  · refine (all (Space.torus l hl) (B * (((T / 2 : ℝ≥0) : ℝ)⁻¹ + ((l : ℝ) ^ 2)⁻¹)) (by positivity)
      hρ2 fun y => hret (T / 2) l hl y hT2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hc2, le_div_iff₀ (by positivity)]
    have : 16 * A * T / (l : ℝ) ^ 2 * (B * ((T / 2 : ℝ)⁻¹ + ((l : ℝ) ^ 2)⁻¹)) * (l : ℝ) ^ 2 =
        32 * A * B + 16 * A * B * (T / (l : ℝ) ^ 2) := by field_simp; ring
    rw [this]
    have q1 : 0 ≤ (T : ℝ) / (l : ℝ) ^ 2 := by positivity
    have q2 : 0 < A * D := by positivity
    have q3 : 0 < A * B := by positivity
    nlinarith [mul_nonneg q2.le q1, mul_nonneg q3.le q1]
  · refine (all Space.plane (D / (1 + ((T / 2 : ℝ≥0) : ℝ))) (by positivity) trivial
      fun y => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have := walkLaw_prob (T / 2)
      have e : {w | Space.plane.same (walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0)) y} =
          {w | walkPos (T / 2 : ℝ≥0) w (T / 2 : ℝ≥0) = y} := by
        ext w
        simp only [Space.same]
      rw [e, ← ENNReal.ofReal_toReal (measure_ne_top (walkLaw (T / 2)) _)]
      exact ENNReal.ofReal_le_ofReal (hpl (T / 2) y)
    · rw [hc2, le_div_iff₀ (by positivity)]
      have : 16 * A * T / (l : ℝ) ^ 2 * (D / (1 + T / 2)) * (l : ℝ) ^ 2 =
          16 * A * D * (T / (1 + T / 2)) := by field_simp
      rw [this]
      have q1 : (T : ℝ) / (1 + T / 2) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have q2 : 0 < A * B := by positivity
      have q3 : 0 < A * D := by positivity
      nlinarith [mul_le_mul_of_nonneg_left q1 (show 0 ≤ 16 * A * D by positivity)]

end AndersonEdge
