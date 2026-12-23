module

public import Anderson2D.Grid.Law

/-!
# Refinement consistency

The model built on a finer node set, read at the nodes of a coarser set that it contains, has
the law of the model built on the coarser set. The evolution in question is (4.1) [eq:native].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

omit [Fintype ι] in
/-- The native diagonal at a node `m ≤ k` is measurable for the past at `k`. -/
private theorem refine_measurable_gridX (g : GridNodes n) (γ : ℝ) {m k : ℕ} (hmk : m ≤ k) :
    Measurable[gridPast k] (fun (ω : GridSpace ι n Ωs) (x : ι) => gridX g γ m ω x) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs with h
  · have hj : Measurable (fun ω : GridSpace ι n Ωs => ω.2.1 j) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le j (lt_of_lt_of_le h hmk) le_rfl))
    exact ((measurable_pi_apply x).comp hj).const_mul _
  · exact measurable_const

/-- If `X_b` is measurable for `F a` whenever `b < a`, and each `X_a` is independent of `F a`,
then the variables `X_a` are independent. -/
private theorem refine_iIndepFun {Ω β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (F : Fin m → MeasurableSpace Ω)
    (X : Fin m → Ω → β) (had : ∀ a b, b < a → Measurable[F a] (X b))
    (hind : ∀ a, Indep (F a) (MeasurableSpace.comap (X a) inferInstance) μ) :
    iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets H
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.set_biInter_insert, Finset.prod_insert hnot,
      ← ih fun i hi => H i (Finset.mem_insert_of_mem hi), Set.inter_comm, mul_comm]
    refine (Indep_iff _ _ _).1 (hind a) _ _ ?_ ⟨sets a, H a (Finset.mem_insert_self a s), rfl⟩
    exact Finset.measurableSet_biInter (m := F a) s fun b hb =>
      had a b (hlt b hb) (H b (Finset.mem_insert_of_mem hb))

/-- The increments over the steps before node `k` sum to the value at `k` minus the value at
node `0`. -/
private theorem refine_sum_sub (Y : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (∑ a : Fin n, if a.castSucc < k then Y a.succ - Y a.castSucc else 0) = Y k - Y 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h : ∀ a : Fin n, (if a.castSucc < i.succ then Y a.succ - Y a.castSucc else 0) =
        (if a.castSucc < i.castSucc then Y a.succ - Y a.castSucc else 0) +
          if a = i then Y a.succ - Y a.castSucc else 0 := by
      intro a
      rcases lt_trichotomy a i with h | h | h
      · simp [h.ne, h, h.le]
      · subst h; simp
      · simp [h.ne', not_le.2 h, not_lt.2 h.le]
    rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ i)]
    ring

/-- Along strictly increasing nodes `e 0 < ⋯ < e m` of a grid, the increments of the native
diagonal of (4.1) [eq:native] are independent Gaussian vectors, with variance the drop of the
remaining variance between the two nodes. -/
private theorem refine_law_increments (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (e : Fin (m + 1) → Fin (n + 1))
    (he : StrictMono e) :
    (gridMeasure P).map (fun ω (a : Fin m) (x : ι) =>
        gridX g γ (e a.succ) ω x - gridX g γ (e a.castSucc) ω x) =
      Measure.pi fun a : Fin m => Measure.pi fun _ : ι => gaussianReal 0
        (remVar γ (g.time (e a.castSucc)) - remVar γ (g.time (e a.succ))).toNNReal := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hstep : ∀ a : Fin m, e a.castSucc ≤ e a.succ := fun a =>
    he.monotone (Fin.castSucc_lt_succ (i := a)).le
  have hmeasX : ∀ j : ℕ, Measurable fun (ω : GridSpace ι n Ωs) (x : ι) => gridX g γ j ω x :=
    fun j => (refine_measurable_gridX g γ (le_refl j)).mono (gridPast_le j) le_rfl
  have hmeas : ∀ a : Fin m, Measurable fun (ω : GridSpace ι n Ωs) (x : ι) =>
      gridX g γ (e a.succ) ω x - gridX g γ (e a.castSucc) ω x :=
    fun a => (hmeasX _).sub (hmeasX _)
  have h : iIndepFun (fun (a : Fin m) (ω : GridSpace ι n Ωs) (x : ι) =>
      gridX g γ (e a.succ) ω x - gridX g γ (e a.castSucc) ω x) (gridMeasure P) := by
    refine refine_iIndepFun (fun a => gridPast (e a.castSucc)) _ (fun a b hba => ?_)
      fun a => (gridX_increment P g hγ _ _ (hstep a)).1
    have h₁ : e b.succ ≤ e a.castSucc := he.monotone (Fin.succ_le_castSucc_iff.2 hba)
    have h₂ : e b.castSucc ≤ e a.castSucc := (hstep b).trans h₁
    exact (refine_measurable_gridX g γ (Fin.le_def.1 h₁)).sub
      (refine_measurable_gridX g γ (Fin.le_def.1 h₂))
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun a => (hmeas a).aemeasurable).1 h]
  congr 1
  funext a
  exact (gridX_increment P g hγ _ _ (hstep a)).2

/-- L7: refinement consistency; the fine model read at the coarse nodes has the coarse law. -/
theorem gridX_refine (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {n' : ℕ} {Ωs' : Fin (n' + 1) → Type*} [∀ k, MeasurableSpace (Ωs' k)]
    (P' : ∀ k, Measure (Ωs' k)) [∀ k, IsProbabilityMeasure (P' k)]
    (g : GridNodes n) (g' : GridNodes n') (e : Fin (n + 1) → Fin (n' + 1)) (he : g.Embeds g' e)
    {γ : ℝ} (hγ : 0 < γ) :
    (gridMeasure (ι := ι) P').map (fun ω (k : Fin (n + 1)) x => gridX g' γ (e k) ω x) =
      (gridMeasure (ι := ι) P).map (fun ω (k : Fin (n + 1)) x => gridX g γ k ω x) := by
  have h0 : e 0 = 0 := by
    apply g'.strictMono.injective
    rw [he.time_eq, g.time_zero, g'.time_zero]
  have hfine := refine_law_increments (ι := ι) P' g' hγ e he.mono
  have hcoarse := refine_law_increments (ι := ι) P g hγ id strictMono_id
  simp only [he.time_eq] at hfine
  simp only [id_eq] at hcoarse
  have hlaw := hfine.trans hcoarse.symm
  set Φ : (Fin n → ι → ℝ) → Fin (n + 1) → ι → ℝ :=
    fun d k x => ∑ a : Fin n, if a.castSucc < k then d a x else 0 with hΦdef
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun k => Measurable.of_eval fun x =>
      Finset.measurable_sum _ fun a _ => ?_
    split_ifs
    · exact (measurable_pi_apply x).comp (measurable_pi_apply a)
    · exact measurable_const
  have h1 : (fun (ω : GridSpace ι n' Ωs') (k : Fin (n + 1)) x => gridX g' γ (e k) ω x) =
      Φ ∘ fun ω (a : Fin n) x => gridX g' γ (e a.succ) ω x - gridX g' γ (e a.castSucc) ω x := by
    funext ω k x
    simp only [hΦdef, Function.comp_apply]
    rw [refine_sum_sub (fun j => gridX g' γ (e j) ω x) k, h0]
    simp [gridX]
  have h2 : (fun (ω : GridSpace ι n Ωs) (k : Fin (n + 1)) x => gridX g γ k ω x) =
      Φ ∘ fun ω (a : Fin n) x => gridX g γ a.succ ω x - gridX g γ a.castSucc ω x := by
    funext ω k x
    simp only [hΦdef, Function.comp_apply]
    rw [refine_sum_sub (fun j => gridX g γ j ω x) k]
    simp [gridX]
  have hmX : ∀ (j : ℕ), Measurable fun (ω : GridSpace ι n Ωs) (x : ι) => gridX g γ j ω x :=
    fun j => (refine_measurable_gridX g γ (le_refl j)).mono (gridPast_le j) le_rfl
  have hmX' : ∀ (j : ℕ), Measurable fun (ω : GridSpace ι n' Ωs') (x : ι) => gridX g' γ j ω x :=
    fun j => (refine_measurable_gridX g' γ (le_refl j)).mono (gridPast_le j) le_rfl
  have hD : Measurable fun (ω : GridSpace ι n Ωs) (a : Fin n) (x : ι) =>
      gridX g γ a.succ ω x - gridX g γ a.castSucc ω x :=
    Measurable.of_eval fun a => (hmX _).sub (hmX _)
  have hD' : Measurable fun (ω : GridSpace ι n' Ωs') (a : Fin n) (x : ι) =>
      gridX g' γ (e a.succ) ω x - gridX g' γ (e a.castSucc) ω x :=
    Measurable.of_eval fun a => (hmX' _).sub (hmX' _)
  rw [h1, h2, ← Measure.map_map hΦ hD', ← Measure.map_map hΦ hD, hlaw]

end Anderson2D.Grid
