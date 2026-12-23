module

public import Anderson2D.Grid.Space
public import Anderson2D.Gaussian.Bridge

/-!
# Laws on the grid

The native diagonal `X_k = Σ_{j<k} √v_j g_j` at the grid nodes and its final value, with the
exact Gaussian law at every node and independent increments after each node: the discrete form
of the native evolution of (4.1) [eq:native].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- Native diagonal `X_k = ∑_{j<k} √v_j g_j`. -/
def gridX (g : GridNodes n) (γ : ℝ) (k : ℕ) (ω : GridSpace ι n Ωs) (x : ι) : ℝ :=
  ∑ j : Fin n, if (j : ℕ) < k then Real.sqrt (g.stepVar γ j) * ω.2.1 j x else 0

/-! ### Gaussian laws of sums of draws -/

/-- Independent vectors with i.i.d. centered Gaussian coordinates add their variances. -/
private theorem law_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ι → ℝ} (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) {a b : ℝ≥0}
    (hXl : μ.map X = Measure.pi fun _ : ι => gaussianReal 0 a)
    (hYl : μ.map Y = Measure.pi fun _ : ι => gaussianReal 0 b) :
    μ.map (fun ω => X ω + Y ω) = Measure.pi fun _ : ι => gaussianReal 0 (a + b) := by
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h
  rw [hXl, hYl, ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => gaussianReal 0 a)
    (fun _ => gaussianReal 0 b)).map_eq] at hp
  have h2 := congrArg (Measure.map fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) hp
  rw [Measure.map_map (by fun_prop) (hX.prodMk hY),
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)] at h2
  refine h2.trans ?_
  refine (Measure.pi_map_pi (μ := fun _ : ι => (gaussianReal 0 a).prod (gaussianReal 0 b))
    (f := fun _ p => p.1 + p.2) fun _ => by fun_prop).trans ?_
  exact congrArg Measure.pi (funext fun _ => Anderson2D.Gaussian.pairLaw_map_sum a b)

/-- A multiple of a standard Gaussian vector has i.i.d. centered Gaussian coordinates. -/
private theorem law_smul_std (c : ℝ) :
    (stdGauss ι).map (fun w x => c * w x) =
      Measure.pi fun _ : ι => gaussianReal 0 (c ^ 2).toNNReal := by
  unfold stdGauss
  refine (Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ y => c * y)
    fun _ => by fun_prop).trans ?_
  refine congrArg Measure.pi (funext fun _ => ?_)
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, Real.toNNReal_of_nonneg (sq_nonneg c)]

/-- The weighted sum of a finite set of draws has the sum of the weights as its variance. -/
private theorem law_draws (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (t : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n => stdGauss ι).map
        (fun w x => ∑ j ∈ t, Real.sqrt (a j) * w j x) =
      Measure.pi fun _ : ι => gaussianReal 0 (∑ j ∈ t, a j).toNNReal := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ _ => (0 : ℝ))
      fun _ => aemeasurable_const
    simp only [Measure.map_const, measure_univ, one_smul] at h
    rw [Measure.map_const, measure_univ, one_smul]
    exact h
  | insert i t hi ih =>
    have hind : iIndepFun (fun (j : Fin n) (w : Fin n → ι → ℝ) => Real.sqrt (a j) • w j)
        (Measure.pi fun _ : Fin n => stdGauss ι) :=
      iIndepFun_pi (μ := fun _ : Fin n => stdGauss ι)
        (X := fun j (v : ι → ℝ) => Real.sqrt (a j) • v) fun j => by fun_prop
    have hsum : (fun (w : Fin n → ι → ℝ) (x : ι) => ∑ j ∈ t, Real.sqrt (a j) * w j x) =
        ∑ j ∈ t, fun w : Fin n → ι → ℝ => Real.sqrt (a j) • w j := by
      funext w x
      simp [Finset.sum_apply]
    have hstep : (Measure.pi fun _ : Fin n => stdGauss ι).map
        (fun w x => Real.sqrt (a i) * w i x) =
        Measure.pi fun _ : ι => gaussianReal 0 (a i).toNNReal := by
      have h := law_smul_std (ι := ι) (Real.sqrt (a i))
      rw [Real.sq_sqrt (ha i), ← (measurePreserving_eval (fun _ : Fin n => stdGauss ι) i).map_eq]
        at h
      exact (Measure.map_map (μ := Measure.pi fun _ : Fin n => stdGauss ι)
        (g := fun (v : ι → ℝ) x => Real.sqrt (a i) * v x) (by fun_prop)
        (measurable_pi_apply i)).symm.trans h
    have hxy : IndepFun (fun (w : Fin n → ι → ℝ) (x : ι) => Real.sqrt (a i) * w i x)
        (fun (w : Fin n → ι → ℝ) (x : ι) => ∑ j ∈ t, Real.sqrt (a j) * w j x)
        (Measure.pi fun _ : Fin n => stdGauss ι) := by
      rw [hsum]
      exact (hind.indepFun_finsetSum_of_notMem (fun j => by fun_prop) hi).symm
    have h := law_add (by fun_prop) (by fun_prop) hxy hstep ih
    rw [Finset.sum_insert hi, Real.toNNReal_add (ha i) (Finset.sum_nonneg fun j _ => ha j), ← h]
    refine congrArg (fun F => Measure.map F _) (funext fun w => funext fun x => ?_)
    rw [Finset.sum_insert hi]
    rfl

/-! ### Step variances and increments between nodes -/

/-- The step variances are nonnegative. -/
private theorem law_stepVar_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : Fin n) :
    0 ≤ g.stepVar γ j := by
  have h : g.time j.castSucc ≤ g.time j.succ :=
    (g.strictMono (Fin.castSucc_lt_succ (i := j))).le
  unfold GridNodes.stepVar remVar
  exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hγ.le)

/-- The step variances between two nodes telescope. -/
private theorem law_sum_stepVar (g : GridNodes n) (γ : ℝ) (k m : Fin (n + 1)) (hkm : k ≤ m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => (k : ℕ) ≤ j ∧ (j : ℕ) < m), g.stepVar γ j =
      remVar γ (g.time k) - remVar γ (g.time m) := by
  set f : ℕ → ℝ := fun i => if h : i < n + 1 then remVar γ (g.time ⟨i, h⟩) else 0 with hf
  have hfv : ∀ i : Fin (n + 1), f i = remVar γ (g.time i) := fun i => by
    simp only [hf, dite_eq_left i.isLt, Fin.eta]
  have hstep : ∀ j : Fin n, g.stepVar γ j = f j - f (j + 1) := fun j => by
    rw [GridNodes.stepVar, ← hfv j.castSucc, ← hfv j.succ, Fin.val_castSucc, Fin.val_succ]
  have hkm' : (k : ℕ) ≤ m := hkm
  have hm : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.isLt
  have hset : (Finset.range n).filter (fun i => (k : ℕ) ≤ i ∧ i < m) = Finset.Ico (k : ℕ) m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.sum_filter, Finset.sum_congr rfl fun j _ => by rw [hstep j],
    Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i ∧ i < m then f i - f (i + 1) else 0) n,
    ← Finset.sum_filter, hset, Finset.sum_Ico_eq_sum_range]
  have htel := Finset.sum_range_sub' (fun i => f (k + i)) ((m : ℕ) - k)
  simp only [← add_assoc, add_zero, Nat.add_sub_cancel' hkm', hfv] at htel
  exact htel

/-- The increment `X_m − X_k` is the sum of the weighted draws of the steps `k ≤ j < m`. -/
private theorem law_gridX_sub (g : GridNodes n) (γ : ℝ) {k m : ℕ} (hkm : k ≤ m)
    (ω : GridSpace ι n Ωs) (x : ι) :
    gridX g γ m ω x - gridX g γ k ω x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ (j : ℕ) ∧ (j : ℕ) < m),
        Real.sqrt (g.stepVar γ j) * ω.2.1 j x := by
  rw [gridX, gridX, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h₁ : (j : ℕ) < k
  · rw [ite_eq_left (lt_of_lt_of_le h₁ hkm), ite_eq_left h₁, sub_self,
      ite_eq_right fun h => by omega]
  · by_cases h₂ : (j : ℕ) < m
    · rw [ite_eq_left h₂, ite_eq_right h₁, sub_zero, ite_eq_left ⟨by omega, h₂⟩]
    · rw [ite_eq_right h₂, ite_eq_right h₁, sub_zero, ite_eq_right fun h => h₂ h.2]

/-- At the first node the native diagonal vanishes. -/
private theorem law_gridX_zero (g : GridNodes n) (γ : ℝ) (ω : GridSpace ι n Ωs) (x : ι) :
    gridX g γ 0 ω x = 0 := by
  simp [gridX]

/-- A draw from step `k` on is measurable for the future after `k`. -/
private theorem law_measurable_draw {k : ℕ} {j : Fin n} (hj : k ≤ (j : ℕ)) :
    Measurable[gridFuture k] (fun ω : GridSpace ι n Ωs => ω.2.1 j) :=
  Measurable.of_comap_le
    (le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)))

set_option linter.unusedFintypeInType false in
/-- A weighted sum of draws from step `k` on is measurable for the future after `k`. -/
private theorem law_measurable_sum {k : ℕ} (c : Fin n → ℝ) (t : Finset (Fin n))
    (ht : ∀ j ∈ t, k ≤ (j : ℕ)) :
    Measurable[gridFuture k]
      (fun (ω : GridSpace ι n Ωs) (x : ι) => ∑ j ∈ t, c j * ω.2.1 j x) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridFuture k
  refine Measurable.of_eval fun x => Finset.measurable_sum _ fun j hj => ?_
  exact ((measurable_pi_apply x).comp (law_measurable_draw (ht j hj))).const_mul _

section Laws

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- A function of the draws and the final draw has its law under their product law. -/
private theorem law_map_snd {β : Type*} [MeasurableSpace β]
    {H : (Fin n → ι → ℝ) × (ι → ℝ) → β} (hH : Measurable H) :
    (gridMeasure P).map (fun ω => H ω.2) =
      ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι)).map H := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have h : (gridMeasure (ι := ι) P).map Prod.snd =
      (Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι) :=
    measurePreserving_snd.map_eq
  rw [← h, Measure.map_map hH measurable_snd]
  rfl

/-- The law of the increment between two nodes. -/
private theorem law_increment (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k m : Fin (n + 1))
    (hkm : k ≤ m) :
    (gridMeasure P).map (fun ω x => gridX g γ m ω x - gridX g γ k ω x) =
      Measure.pi fun _ : ι =>
        gaussianReal 0 (remVar γ (g.time k) - remVar γ (g.time m)).toNNReal := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hkm' : (k : ℕ) ≤ m := hkm
  have h := law_map_snd (ι := ι) P
    (H := fun p x => ∑ j ∈ Finset.univ.filter (fun j : Fin n => (k : ℕ) ≤ j ∧ (j : ℕ) < m),
      Real.sqrt (g.stepVar γ j) * p.1 j x) (by fun_prop)
  simp only [law_gridX_sub g γ hkm']
  refine h.trans ?_
  have h1 : ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι)).map Prod.fst =
      Measure.pi fun _ : Fin n => stdGauss ι := measurePreserving_fst.map_eq
  rw [← law_sum_stepVar g γ k m hkm, ← law_draws _ (law_stepVar_nonneg g hγ)]
  conv_rhs => rw [← h1, Measure.map_map (by fun_prop) measurable_fst]
  rfl

/-- L1: native law at every node. -/
theorem gridX_law (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : Fin (n + 1)) :
    (gridMeasure (ι := ι) P).map (gridX g γ k) =
      Measure.pi fun _ : ι => gaussianReal 0 (γ - remVar γ (g.time k)).toNNReal := by
  have h := law_increment (ι := ι) P g hγ 0 k (Fin.zero_le k)
  simp only [Fin.val_zero, law_gridX_zero, sub_zero, g.time_zero] at h
  have h0 : remVar γ 0 = γ := by simp [remVar]
  rw [h0] at h
  exact h

/-- L3: increments after a node are independent of its past, with the exact law. -/
theorem gridX_increment (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k m : Fin (n + 1))
    (hkm : k ≤ m) :
    Indep (gridPast (ι := ι) (Ωs := Ωs) k)
      (MeasurableSpace.comap (fun ω x => gridX g γ m ω x - gridX g γ k ω x) inferInstance)
      (gridMeasure P) ∧
    (gridMeasure P).map (fun ω x => gridX g γ m ω x - gridX g γ k ω x) =
      Measure.pi fun _ : ι =>
        gaussianReal 0 (remVar γ (g.time k) - remVar γ (g.time m)).toNNReal := by
  refine ⟨indep_of_indep_of_le_right (gridFuture_indep P k) (Measurable.comap_le ?_),
    law_increment P g hγ k m hkm⟩
  have hkm' : (k : ℕ) ≤ m := hkm
  simp only [law_gridX_sub g γ hkm']
  exact law_measurable_sum _ _ fun j hj => (Finset.mem_filter.1 hj).2.1

end Laws

end Anderson2D.Grid
