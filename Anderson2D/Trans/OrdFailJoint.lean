module

public import Anderson2D.Return.Joint

/-!
# Prescribed components with a cutoff on each block

The joint lemma [re:joint] for a prescription known at the start of the last window, with the cutoff
of the increment taken block by block.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return
open scoped NNReal ENNReal

noncomputable section

namespace Anderson2D.Trans

open Anderson2D.Host

variable {L : ℕ} [NeZero L]

/-! ### Gaussian law of a block increment -/

/-- Independent vectors with i.i.d. centered Gaussian coordinates add their variances. -/
private theorem ord_law_add {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ι → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y μ) {a b : ℝ≥0}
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
private theorem ord_law_smul {ι : Type*} [Fintype ι] (c : ℝ) :
    (stdGauss ι).map (fun w x => c * w x) =
      Measure.pi fun _ : ι => gaussianReal 0 (c ^ 2).toNNReal := by
  unfold stdGauss
  refine (Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ y => c * y)
    fun _ => by fun_prop).trans ?_
  refine congrArg Measure.pi (funext fun _ => ?_)
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, Real.toNNReal_of_nonneg (sq_nonneg c)]

/-- The weighted sum `∑_{j ∈ t} √a_j w_j` of independent standard Gaussian vectors has i.i.d.
centered Gaussian coordinates of variance `∑_{j ∈ t} a_j`. -/
private theorem ord_law_draws {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (t : Finset κ) :
    (Measure.pi fun _ : κ => stdGauss ι).map
        (fun w x => ∑ j ∈ t, Real.sqrt (a j) * w j x) =
      Measure.pi fun _ : ι => gaussianReal 0 (∑ j ∈ t, a j).toNNReal := by
  classical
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
    have hind : iIndepFun (fun (j : κ) (w : κ → ι → ℝ) => Real.sqrt (a j) • w j)
        (Measure.pi fun _ : κ => stdGauss ι) :=
      iIndepFun_pi (μ := fun _ : κ => stdGauss ι)
        (X := fun j (v : ι → ℝ) => Real.sqrt (a j) • v) fun j => by fun_prop
    have hsum : (fun (w : κ → ι → ℝ) (x : ι) => ∑ j ∈ t, Real.sqrt (a j) * w j x) =
        ∑ j ∈ t, fun w : κ → ι → ℝ => Real.sqrt (a j) • w j := by
      funext w x
      simp [Finset.sum_apply]
    have hstep : (Measure.pi fun _ : κ => stdGauss ι).map
        (fun w x => Real.sqrt (a i) * w i x) =
        Measure.pi fun _ : ι => gaussianReal 0 (a i).toNNReal := by
      have h := ord_law_smul (ι := ι) (Real.sqrt (a i))
      rw [Real.sq_sqrt (ha i), ← (measurePreserving_eval (fun _ : κ => stdGauss ι) i).map_eq]
        at h
      exact (Measure.map_map (μ := Measure.pi fun _ : κ => stdGauss ι)
        (g := fun (v : ι → ℝ) x => Real.sqrt (a i) * v x) (by fun_prop)
        (measurable_pi_apply i)).symm.trans h
    have hxy : IndepFun (fun (w : κ → ι → ℝ) (x : ι) => Real.sqrt (a i) * w i x)
        (fun (w : κ → ι → ℝ) (x : ι) => ∑ j ∈ t, Real.sqrt (a j) * w j x)
        (Measure.pi fun _ : κ => stdGauss ι) := by
      rw [hsum]
      exact (hind.indepFun_finsetSum_of_notMem (fun j => by fun_prop) hi).symm
    have h := ord_law_add (by fun_prop) (by fun_prop) hxy hstep ih
    rw [Finset.sum_insert hi, Real.toNNReal_add (ha i) (Finset.sum_nonneg fun j _ => ha j), ← h]
    refine congrArg (fun F => Measure.map F _) (funext fun w => funext fun x => ?_)
    rw [Finset.sum_insert hi]
    rfl

/-- Currying `ℝ^{κ × ι} → (ℝ^ι)^κ` carries the standard Gaussian law to the product of standard
Gaussian laws. -/
private theorem ord_mp_curry {κ ι : Type*} [Fintype κ] [Fintype ι] :
    MeasurePreserving (MeasurableEquiv.curry κ ι ℝ) (stdGauss (κ × ι))
      (Measure.pi fun _ : κ => stdGauss ι) := by
  have h : MeasurePreserving (MeasurableEquiv.curry κ ι ℝ).symm
      (Measure.pi fun _ : κ => stdGauss ι) (stdGauss (κ × ι)) := by
    unfold stdGauss
    refine ⟨(MeasurableEquiv.curry κ ι ℝ).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [MeasurableEquiv.map_apply]
    have h : (MeasurableEquiv.curry κ ι ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext w
      simp [Set.mem_pi, MeasurableEquiv.coe_curry_symm, Prod.forall]
    rw [h, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : κ × ι => gaussianReal 0 1 (s p))).symm
  exact h.symm _

/-- The block increment `z ↦ ∑_j √v_j w_{(j,z)}` of standard Gaussian block draws has i.i.d.
centered Gaussian coordinates of variance `σ_b² = ∑_j v_j` (proof of Lemma 14 [re:joint]). -/
private theorem ord_blockLaw {κ ι : Type*} [Fintype κ] [Fintype ι] (v : κ → ℝ)
    (hv : ∀ j, 0 ≤ v j) :
    (stdGauss (κ × ι)).map (fun w z => ∑ j, Real.sqrt (v j) * w (j, z)) =
      Measure.pi fun _ : ι => gaussianReal 0 (∑ j, v j).toNNReal := by
  have hc := (ord_mp_curry (κ := κ) (ι := ι)).map_eq
  have h := ord_law_draws (ι := ι) v hv Finset.univ
  rw [← hc, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)] at h
  exact h

/-! ### Step variances of the window -/

/-- The step variances are nonnegative for `γ > 0`. -/
private theorem ord_stepVar_nonneg {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (j : Fin n) : 0 ≤ g.stepVar γ j := by
  have h : g.time j.castSucc ≤ g.time j.succ :=
    (g.strictMono (Fin.castSucc_lt_succ (i := j))).le
  unfold GridNodes.stepVar remVar
  exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hγ.le)

/-- The step variances between two nodes telescope: `∑_{k ≤ j < m} v_j = β_{s_k} − β_{s_m}`. -/
private theorem ord_sum_stepVar {n : ℕ} (g : GridNodes n) (γ : ℝ) (k m : Fin (n + 1))
    (hkm : k ≤ m) :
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

/-- The block variance of the window `[k_τ, k_T)`:
`σ_b² = ∑_{window} v_j = β_{s_{k_τ}} − β_{s_{k_T}}`. -/
private theorem ord_sum_window {n : ℕ} (g : GridNodes n) (γ : ℝ) (k m : Fin (n + 1))
    (hkm : k ≤ m) :
    ∑ j : jointWindow n k m, g.stepVar γ j.val = remVar γ (g.time k) - remVar γ (g.time m) := by
  rw [← ord_sum_stepVar g γ k m hkm]
  exact (Finset.sum_subtype _ (fun j => by simp) _).symm

/-! ### Sections of the past -/

/-- Points with the same image under `f` lie together in every set measurable for the pullback of
a σ-algebra along `f`. -/
private theorem ord_comap_iff {α β : Type*} [mβ : MeasurableSpace β] {f : α → β}
    {U : Set α} (hU : MeasurableSet[MeasurableSpace.comap f mβ] U) {ω ω' : α}
    (h : f ω = f ω') : ω ∈ U ↔ ω' ∈ U := by
  obtain ⟨t, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hU
  simp only [Set.mem_preimage, h]

omit [NeZero L] in
/-- The native diagonal at a site depends only on the draws at that site. -/
private theorem ord_gridX_congr {n : ℕ} {Ωs : Fin (n + 1) → Type*} (g : GridNodes n)
    (γ : ℝ) (k : ℕ) {ω ω' : GridSpace (Site L) n Ωs} {x : Site L}
    (h : ∀ j : Fin n, ω.2.1 j x = ω'.2.1 j x) : gridX g γ k ω x = gridX g γ k ω' x := by
  simp only [gridX, h]

/-! ### Products with exceptional blocks -/

/-- Sections covered by products, block by block: `D i` is an exceptional set of the block `i` and
two points of a section with the same exceptional blocks and the same values there lie in one
product of small sets over the other blocks. -/
theorem ord_product_bound {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (ν : Measure Ω₀) [SFinite ν]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (S : Set (Ω₀ × ∀ i, α i))
    (hS : MeasurableSet S) (D : ∀ i, Set (α i)) (hD : ∀ i, MeasurableSet (D i)) (q ρ : ℝ≥0∞)
    (hq : ∀ i, μ i (D i) ≤ q)
    (hcov : ∀ ω₀ x₀, (ω₀, x₀) ∈ S → ∃ C : ∀ i, Set (α i), (∀ i, μ i (C i) ≤ ρ) ∧
      ∀ x, (ω₀, x) ∈ S → (∀ i, x i = x₀ i ∨ (x i ∉ D i ∧ x₀ i ∉ D i)) →
        ∀ i, x₀ i ∉ D i → x i ∈ C i) :
    ν.prod (Measure.pi μ) S ≤ ν Set.univ * (q + ρ) ^ Fintype.card ι := by
  classical
  have key : ∀ t : Finset ι, ν.prod (Measure.pi μ) (S ∩ {p | ∀ i, p.2 i ∈ D i ↔ i ∈ t}) ≤
      ν Set.univ * (q ^ t.card * ρ ^ (Fintype.card ι - t.card)) := by
    intro t
    have hE : MeasurableSet {p : Ω₀ × ∀ i, α i | ∀ i, p.2 i ∈ D i ↔ i ∈ t} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      have h1 : MeasurableSet {p : Ω₀ × ∀ i, α i | p.2 i ∈ D i} :=
        ((measurable_pi_apply i).comp measurable_snd) (hD i)
      by_cases hi : i ∈ t
      · simpa [hi] using h1
      · have e1 : {p : Ω₀ × ∀ i, α i | p.2 i ∈ D i ↔ i ∈ t} = {p | p.2 i ∈ D i}ᶜ := by
          ext p
          simp [hi]
        rw [e1]
        exact h1.compl
    obtain ⟨P, hP⟩ : ∃ P : ι → Prop, ∀ i, P i ↔ i ∈ t := ⟨fun i => i ∈ t, fun _ => Iff.rfl⟩
    set e := MeasurableEquiv.piEquivPiSubtypeProd α P with he
    set μ₁ := Measure.pi fun i : {i // P i} => μ i with hμ₁
    set μ₂ := Measure.pi fun i : {i // ¬ P i} => μ i with hμ₂
    have hmp : MeasurePreserving e (Measure.pi μ) (μ₁.prod μ₂) :=
      measurePreserving_piEquivPiSubtypeProd μ P
    have hc₁ : Fintype.card {i // P i} = t.card := by
      rw [Fintype.card_subtype]
      exact congrArg Finset.card (Finset.ext fun i => by simp [hP])
    have hc₂ : Fintype.card {i // ¬ P i} = Fintype.card ι - t.card := by
      rw [Fintype.card_subtype_compl, hc₁]
    -- the reordering of the coordinates
    have h1 : MeasurePreserving (Prod.map id e) (ν.prod (Measure.pi μ)) (ν.prod (μ₁.prod μ₂)) :=
      (MeasurePreserving.id ν).prod hmp
    have h2 := (measurePreserving_prodAssoc ν μ₁ μ₂).symm
    have h3 := h2.comp h1
    set f := (MeasurableEquiv.prodAssoc (α := Ω₀) (β := ∀ i : {i // P i}, α i)
      (γ := ∀ i : {i // ¬ P i}, α i)).symm ∘ Prod.map id e with hf
    set g : (Ω₀ × ∀ i : {i // P i}, α i) × (∀ i : {i // ¬ P i}, α i) → Ω₀ × ∀ i, α i :=
      fun r => (r.1.1, e.symm (r.1.2, r.2)) with hg
    have hgm : Measurable g := by fun_prop
    set S' := g ⁻¹' (S ∩ {p | ∀ i, p.2 i ∈ D i ↔ i ∈ t}) with hS'
    have hS'm : MeasurableSet S' := hgm (hS.inter hE)
    have hfg : f ⁻¹' S' = S ∩ {p | ∀ i, p.2 i ∈ D i ↔ i ∈ t} := by
      ext p
      have : g (f p) = p := by
        simp only [hg, hf, Function.comp, MeasurableEquiv.prodAssoc]
        exact Prod.ext rfl (e.symm_apply_apply p.2)
      simp only [hS', Set.mem_preimage, this]
    have hval1 : ∀ r (i : {i // P i}), (g r).2 i = r.1.2 i := fun r i => by
      have := congrFun (congrArg Prod.fst (e.apply_symm_apply (r.1.2, r.2))) i
      exact this
    have hval2 : ∀ r (i : {i // ¬ P i}), (g r).2 i = r.2 i := fun r i => by
      have := congrFun (congrArg Prod.snd (e.apply_symm_apply (r.1.2, r.2))) i
      exact this
    set B : Set (Ω₀ × ∀ i : {i // P i}, α i) :=
      Set.univ ×ˢ Set.pi Set.univ (fun i : {i // P i} => D i) with hB
    have hSB : S' ⊆ B ×ˢ Set.univ := by
      intro r hr
      refine ⟨⟨Set.mem_univ _, fun i _ => ?_⟩, Set.mem_univ _⟩
      rw [← hval1]
      exact (hr.2 i).2 ((hP i).1 i.property)
    have hres : ((ν.prod μ₁).prod μ₂) S' = (((ν.prod μ₁).restrict B).prod μ₂) S' := by
      have h := Measure.prod_restrict (μ := ν.prod μ₁) (ν := μ₂) B Set.univ
      rw [Measure.restrict_univ] at h
      rw [h, Measure.restrict_apply hS'm, Set.inter_eq_left.2 hSB]
    have hBm : (ν.prod μ₁) B ≤ ν Set.univ * q ^ t.card := by
      rw [hB, Measure.prod_prod, Measure.pi_pi]
      refine mul_le_mul' le_rfl ((Finset.prod_le_prod fun (i : {i // P i}) _ =>
        hq i).trans_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, hc₁]
    have hsec := section_product_bound ((ν.prod μ₁).restrict B)
      (fun i : {i // ¬ P i} => μ i) S' hS'm (fun _ => ρ) fun ω₁ => ?_
    · rw [← hfg, h3.measure_preimage hS'm.nullMeasurableSet, hres]
      refine hsec.trans ?_
      rw [Measure.restrict_apply_univ, Finset.prod_const, Finset.card_univ, ← mul_assoc]
      rw [hc₂]
      exact mul_le_mul' hBm le_rfl
    · by_cases hx : ∃ y, (ω₁, y) ∈ S'
      swap
      · exact ⟨fun _ => ∅, fun i => by simp, fun y hy => absurd ⟨y, hy⟩ hx⟩
      obtain ⟨y₀, hy₀⟩ := hx
      obtain ⟨C, hC, hmem⟩ := hcov _ _ hy₀.1
      refine ⟨fun i => C i, fun i => hC i, fun y hy i _ => ?_⟩
      have h4 := hmem (g (ω₁, y)).2 hy.1 (fun j => ?_) i
        ((not_congr ((hy₀.2 i).trans (hP i).symm)).2 i.property)
      · rwa [hval2 (ω₁, y) i] at h4
      · by_cases hj : j ∈ t
        · left
          rw [hval1 (ω₁, y) ⟨j, (hP j).2 hj⟩]
          exact (hval1 (ω₁, y₀) ⟨j, (hP j).2 hj⟩).symm
        · exact Or.inr ⟨(not_congr (hy.2 j)).2 hj, (not_congr (hy₀.2 j)).2 hj⟩
  have hU : S = ⋃ t : Finset ι, S ∩ {p | ∀ i, p.2 i ∈ D i ↔ i ∈ t} := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨Finset.univ.filter fun i => p.2 i ∈ D i, h, fun i => by simp⟩,
      fun ⟨_, h, _⟩ => h⟩
  calc ν.prod (Measure.pi μ) S
      ≤ ∑ t : Finset ι, ν.prod (Measure.pi μ) (S ∩ {p | ∀ i, p.2 i ∈ D i ↔ i ∈ t}) := by
        conv_lhs => rw [hU]
        exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ t : Finset ι, ν Set.univ * (q ^ t.card * ρ ^ (Fintype.card ι - t.card)) :=
        Finset.sum_le_sum fun t _ => key t
    _ = _ := by rw [← Finset.mul_sum, Fintype.sum_pow_mul_eq_add_pow]


/-- The tail of a centered Gaussian law beyond `r`. -/
private theorem ord_gauss_tail {v : ℝ≥0} {w r : ℝ} (hw : 0 < w) (hv : (v : ℝ) ≤ w) (hr : 0 ≤ r) :
    gaussianReal 0 v {t | r < |t|} ≤ ENNReal.ofReal (2 * Real.exp (-(r ^ 2 / (2 * w)))) := by
  have hmgf : ∀ t : ℝ, mgf (fun s : ℝ => s) (gaussianReal 0 v) t = Real.exp (v * t ^ 2 / 2) :=
    fun t => by simp [mgf_gaussianReal (p := gaussianReal 0 v) (X := fun s : ℝ => s)
      (μ := 0) (v := v) HasLaw.id]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = r / w := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ div_nonneg hr hw.le
  have e1 : r ^ 2 / (2 * w) = r * m - w * m ^ 2 / 2 := by
    rw [hm]
    field_simp
    ring
  have hvm : (v : ℝ) * m ^ 2 / 2 ≤ w * m ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hv (sq_nonneg m)
    linarith
  have hup : (gaussianReal 0 v).real {t : ℝ | r ≤ id t} ≤ Real.exp (-(r ^ 2 / (2 * w))) := by
    refine (measure_ge_le_exp_mul_mgf r hm0 (integrable_exp_mul_gaussianReal m)).trans ?_
    rw [hmgf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [e1]; linarith)
  have hlo : (gaussianReal 0 v).real {t : ℝ | id t ≤ -r} ≤ Real.exp (-(r ^ 2 / (2 * w))) := by
    refine (measure_le_le_exp_mul_mgf (-r) (neg_nonpos.2 hm0)
      (integrable_exp_mul_gaussianReal (-m))).trans ?_
    rw [hmgf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [e1, neg_sq]; linarith)
  have hsub : {t : ℝ | r < |t|} ⊆ {t : ℝ | r ≤ id t} ∪ {t : ℝ | id t ≤ -r} := by
    intro t (ht : r < |t|)
    rcases lt_abs.1 ht with h | h
    · exact Or.inl h.le
    · exact Or.inr (show t ≤ -r by linarith)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [measureReal_mono (μ := gaussianReal 0 v) hsub,
    measureReal_union_le (μ := gaussianReal 0 v) {t : ℝ | r ≤ id t} {t : ℝ | id t ≤ -r}]

/-! ### The joint lemma with the cutoff on the blocks -/

/-- Lemma 14 [re:joint] without the cutoff of the increment in the event: the prescription
(supports, blocks, changes and pairs) is a function of the history at the window start `k_τ` and
has its properties on an event `Ev` of that history; the reference matrix is a function of that
history plus the diagonal of the increment. A block on which the increment exceeds `K e^{−τT/2}`
has probability `e^{−K³/5}` and takes the place of its failure. -/
theorem ord_joint_block {τ d₁ ε α T K γ r₀ : ℝ} {k r : ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) (hd : 0 < d₁) (hd' : d₁ ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ τ / 200) (hα : 0 < α) (hα' : α ≤ τ / 10 ^ 5)
    (hT : max (30 / τ) (2 / α) ≤ T) (hk : ⌈24 * (3 * τ + 7) / (d₁ * τ)⌉₊ ≤ k)
    (hr : (r : ℝ) ≤ d₁ / 72 * k)
    {n : ℕ} (g : GridNodes n) (hK : 1 ≤ K) (hγ : γ = 1 / K)
    (hKZ : K ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (kτ kT : Fin (n + 1)) (hτk : kτ < kT) (hgτ : g.time kτ ≤ τ * T)
    (hgτ' : τ * T ≤ g.time kτ + 1 / 8) (hgT : g.time kT = T)
    (hcut : α * T + 2 + d₁ * τ / 12 * T * k ≤ K ^ 3 / 4)
    (hrate : r₀ + 1 ≤ d₁ * τ / 12 * T * k)
    {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {ι' : Type*} [Fintype ι'] (Ev : Set (GridSpace (Site L) n Ωs))
    (hEv : MeasurableSet[gridPast kτ] Ev)
    (F A : ι' → GridSpace (Site L) n Ωs → Finset (Site L))
    (Δ : ι' → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (pairs : ι' → GridSpace (Site L) n Ωs → Finset (Finset (Site L) × Finset (Site L)))
    (hFm : ∀ i s, MeasurableSet[gridPast kτ] {ω | F i ω = s})
    (hAm : ∀ i s, MeasurableSet[gridPast kτ] {ω | A i ω = s})
    (hpm : ∀ i s, MeasurableSet[gridPast kτ] {ω | pairs i ω = s})
    (hΔm : ∀ i, Measurable[gridPast kτ] (Δ i))
    (hF : ∀ i, ∀ ω ∈ Ev, (F i ω).Nonempty) (hFA : ∀ i, ∀ ω ∈ Ev, F i ω ⊆ A i ω)
    (hFc : ∀ i, ∀ ω ∈ Ev, ((F i ω).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hAc : ∀ i, ∀ ω ∈ Ev, ((A i ω).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hΔ : ∀ i, ∀ ω ∈ Ev, RealSym (Δ i ω))
    (hΔF : ∀ i, ∀ ω ∈ Ev, ∀ x z, x ∉ F i ω ∨ z ∉ F i ω → Δ i ω x z = 0)
    (hΔr : ∀ i, ∀ ω ∈ Ev, (Δ i ω).rank ≤ r)
    (hΔn : ∀ i, ∀ ω ∈ Ev, OpNormLe (Δ i ω) (Real.exp (α * T) ^ (1 / 10 : ℝ)))
    (hsep : ∀ ω ∈ Ev, ∀ i j, i ≠ j → ∀ x ∈ A i ω, ∀ z ∈ A j ω,
      Real.exp (10 * T) / 2 ≤ (torusDist x z : ℝ))
    (hpairs : ∀ i, ∀ ω ∈ Ev, ∀ p ∈ pairs i ω, p.2 ⊆ p.1 ∧ p.1 ⊆ A i ω)
    (Href Hp : GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (hHp : Measurable[gridPast kτ] Hp)
    (d : GridSpace (Site L) n Ωs → RespData L)
    (Good : Set (GridSpace (Site L) n Ωs)) (hGood : MeasurableSet Good) (hGE : Good ⊆ Ev)
    (Fail : ι' → Set (GridSpace (Site L) n Ωs)) (hFail : ∀ i, MeasurableSet (Fail i))
    (hH1 : ∀ ω ∈ Good, Href ω = Hp ω + diagonal (fun x => (jointXinc g γ 1 kτ kT ω x : ℂ)))
    (hH2 : ∀ ω ∈ Good, JointGood' (d ω) (Href ω) (Real.exp (α * T)) T ∧
      (d ω).β = K⁻¹ * Real.exp (-T))
    (hH3 : ∀ ω ∈ Good, ∀ i,
      JointProtected (Href ω) (d ω).β (d ω).ν (pairs i ω) d₁ k ε T)
    (hH4 : ∀ i, ∀ ω ∈ Good ∩ Fail i, ∃ isNorm x χ,
      JointWitness (gB (d ω) (Δ i ω)) (F i ω) (A i ω) (Real.exp (α * T)) τ T isNorm x χ ∧
      ∃ p ∈ pairs i ω, ∀ z ∈ p.2, Real.exp (-(ε * T)) ≤
        ‖jointWitnessVec (gB (d ω) (Δ i ω)) (F i ω) χ z‖)
    (hH5 : Real.log (Fintype.card (Site L)) ≤ Real.exp T) :
    JointFailureBound (gridMeasure P) (gridPast kτ) (Good ∩ ⋂ i, Fail i)
      (Real.exp (-(r₀ * Fintype.card ι'))) := by
  classical
  -- scalar rows: the clock, the block variance, the cutoff and the rate
  have hK0 : 0 < K := by linarith
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hαT : 2 ≤ α * T := by
    have := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hα] at this
    linarith
  have hv : ∀ j : jointWindow n kτ kT, 0 ≤ g.stepVar γ j.val := fun j =>
    ord_stepVar_nonneg g hγ0 j.val
  have hσ : jointVar K τ T ≤ ∑ j : jointWindow n kτ kT, g.stepVar γ j.val := by
    rw [ord_sum_window g γ kτ kT hτk.le, remVar, remVar, hgT, jointVar, hγ, one_div]
    have h1 : Real.exp (-(τ * T)) ≤ Real.exp (-g.time kτ) := Real.exp_le_exp.2 (by linarith)
    have h2 : 0 ≤ K⁻¹ := by positivity
    nlinarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 * K⁻¹ * Real.exp (-(τ * T)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hσw : ∑ j : jointWindow n kτ kT, g.stepVar γ j.val ≤ w := by
    rw [ord_sum_window g γ kτ kT hτk.le, remVar, remVar, hgT, hγ, one_div, hw]
    have h1 : Real.exp (-g.time kτ) ≤ 2 * Real.exp (-(τ * T)) := by
      have h3 : Real.exp (1 / 8) ≤ 2 := by
        have h4 := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 1 / 8 by norm_num)
          (by norm_num)
        exact h4.trans (by norm_num)
      calc Real.exp (-g.time kτ) ≤ Real.exp (1 / 8 + -(τ * T)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (1 / 8) * Real.exp (-(τ * T)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have h2 : 0 ≤ K⁻¹ := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 := mul_nonneg h2 (Real.exp_pos (-T)).le
    linarith
  have h2K : 2 * K ≤ Real.exp (α * T) := by
    have h1 : Real.exp (α * T) ^ (1 / 10 : ℝ) = Real.exp (α * T / 10) := by
      rw [← Real.exp_mul]
      ring_nf
    have h2 : Real.exp (α * T) = Real.exp (α * T / 10) * Real.exp (9 * (α * T) / 10) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : 2 ≤ Real.exp (9 * (α * T) / 10) := by
      have := Real.add_one_le_exp (9 * (α * T) / 10)
      linarith
    have hKZ' := hKZ
    rw [h1] at hKZ'
    rw [h2]
    nlinarith [Real.exp_pos (α * T / 10)]
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = jointCount (Real.exp (α * T)) T τ r *
    jointRatio K τ ε T ^ ⌈d₁ * k⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.exp (-(d₁ * τ / 12) * T * k) := ⟨_, rfl⟩
  have hrows : Bd ≤ ρ := by
    rw [hBd, hρ]
    exact joint_rows hτ hτ' hd hd' hε hε' hα hα' hT hk hr hK hKZ
  -- the probability that the increment is large on one block
  obtain ⟨cu, hcu⟩ : ∃ cu : ℝ, cu = K * Real.exp (-(τ * T / 2)) := ⟨_, rfl⟩
  have hcu0 : 0 ≤ cu := by rw [hcu]; positivity
  have hcuw : cu ^ 2 / (2 * w) = K ^ 3 / 4 := by
    have h1 : Real.exp (-(τ * T / 2)) ^ 2 = Real.exp (-(τ * T)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hcu, hw, mul_pow, h1]
    have := (Real.exp_pos (-(τ * T))).ne'
    field_simp
    ring
  have hrate' : (ENNReal.ofReal ρ + ENNReal.ofReal ρ) ^ Fintype.card ι' ≤
      ENNReal.ofReal (Real.exp (-(r₀ * Fintype.card ι'))) := by
    have h1 : ENNReal.ofReal ρ + ENNReal.ofReal ρ ≤ ENNReal.ofReal (Real.exp (-r₀)) := by
      rw [← ENNReal.ofReal_add (hρ ▸ (Real.exp_pos _).le) (hρ ▸ (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc ρ + ρ = 2 * ρ := by ring
        _ ≤ Real.exp 1 * ρ := mul_le_mul_of_nonneg_right h2 (hρ ▸ (Real.exp_pos _).le)
        _ = Real.exp (1 + -(d₁ * τ / 12) * T * k) := by rw [hρ, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    refine (pow_le_pow_left' h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 2
    ring
  -- the pieces `{A = a}` of the prescription
  have hPm : ∀ a : ι' → Finset (Site L),
      MeasurableSet[gridPast kτ] {ω : GridSpace (Site L) n Ωs | ∀ c, A c ω = a c} := by
    intro a
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun c => hAm c (a c)
  have hpiece : ∀ (a : ι' → Finset (Site L)) (E : Set (GridSpace (Site L) n Ωs)),
      MeasurableSet[gridPast kτ] E → E ⊆ Ev →
      gridMeasure P ((E ∩ {ω | ∀ c, A c ω = a c}) ∩ (Good ∩ ⋂ i, Fail i)) ≤
        ENNReal.ofReal (Real.exp (-(r₀ * Fintype.card ι'))) *
          gridMeasure P (E ∩ {ω | ∀ c, A c ω = a c}) := by
    intro a E hE hEE
    set Ea := E ∩ {ω | ∀ c, A c ω = a c} with hEa
    have hEam : MeasurableSet[gridPast kτ] Ea := hE.inter (hPm a)
    by_cases hne : ∃ ω₁ ∈ Ev, ∀ c, A c ω₁ = a c
    swap
    · have h0 : Ea = ∅ := by
        ext ω
        simp only [hEa, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hne ⟨ω, hEE h.1, h.2⟩
      simp [h0]
    obtain ⟨ω₁, hω₁E, hω₁⟩ := hne
    -- the blocks are disjoint
    have hdisj : Pairwise fun i j => Disjoint (a i) (a j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have h := hsep ω₁ hω₁E i j hij x (by rw [hω₁]; exact hxi) x (by rw [hω₁]; exact hxj)
      have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      rw [h0] at h
      have := Real.exp_pos (10 * T)
      push_cast at h
      linarith
    have hac : ∀ c, ((a c).card : ℝ) ≤ Real.exp (α * T) := by
      intro c
      have h1 := hAc c ω₁ hω₁E
      rw [hω₁] at h1
      exact h1.trans (Real.rpow_le_self_of_one_le (Real.one_le_exp (by linarith)) (by norm_num))
    -- the block law (J1)
    obtain ⟨e, he, hpast, hinc, -, hagree⟩ := joint_blockLaw P a hdisj g γ kτ kT hτk.le
    obtain ⟨B, hBm, hB⟩ := MeasurableSpace.measurableSet_comap.1 (hpast _ hEam)
    set ν := (Measure.pi P).prod ((stdGauss (jointRestIdx n kτ kT a)).prod (stdGauss (Site L)))
      with hν
    set μ := fun i => stdGauss (jointBlockIdx n kτ kT (a i)) with hμ
    have hBadm : MeasurableSet (Good ∩ ⋂ i, Fail i) := hGood.inter (MeasurableSet.iInter hFail)
    have hEa' : MeasurableSet Ea := gridPast_le _ _ hEam
    set S := e.symm ⁻¹' (Ea ∩ (Good ∩ ⋂ i, Fail i)) with hS
    have hSm : MeasurableSet S := e.symm.measurable (hEa'.inter hBadm)
    have hPS : (ν.prod (Measure.pi μ)) S = gridMeasure P (Ea ∩ (Good ∩ ⋂ i, Fail i)) :=
      (he.symm _).measure_preimage (hEa'.inter hBadm).nullMeasurableSet
    have hPE : gridMeasure P Ea = ν B := by
      rw [← hB]
      have h1 : (fun ω => (e ω).1) ⁻¹' B = e ⁻¹' (Prod.fst ⁻¹' B) := rfl
      rw [h1, he.measure_preimage (measurable_fst hBm).nullMeasurableSet, ← Set.prod_univ,
        Measure.prod_prod, measure_univ, mul_one]
    have hSB : S ⊆ B ×ˢ Set.univ := by
      intro p hp
      have h1 : e.symm p ∈ Ea := hp.1
      rw [← hB] at h1
      simpa using h1
    have hres : (ν.prod (Measure.pi μ)) S = ((ν.restrict B).prod (Measure.pi μ)) S := by
      have h := Measure.prod_restrict (μ := ν) (ν := Measure.pi μ) B Set.univ
      rw [Measure.restrict_univ] at h
      rw [h, Measure.restrict_apply hSm, Set.inter_eq_left.2 hSB]
    -- the increments of a block and their law
    let Λ : ∀ c, (jointBlockIdx n kτ kT (a c) → ℝ) → (a c → ℝ) := fun c w z =>
      ∑ j : jointWindow n kτ kT, Real.sqrt (g.stepVar γ j.val) * w (j, z)
    have hΛm : ∀ c, Measurable (Λ c) := fun c => by fun_prop
    have hlaw : ∀ c, (μ c).map (Λ c) = Measure.pi fun _ : a c =>
        gaussianReal 0 (∑ j : jointWindow n kτ kT, g.stepVar γ j.val).toNNReal := fun c => by
      rw [hμ]
      exact ord_blockLaw (κ := jointWindow n kτ kT) (ι := a c) (fun j => g.stepVar γ j.val) hv
    let D : ∀ c, Set (jointBlockIdx n kτ kT (a c) → ℝ) := fun c =>
      Λ c ⁻¹' ⋃ z : a c, {f | cu < |f z|}
    have hDz : ∀ c, MeasurableSet (⋃ z : a c, {f : a c → ℝ | cu < |f z|}) := fun c =>
      MeasurableSet.iUnion fun z => measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_pi_apply z))
    have hDm : ∀ c, MeasurableSet (D c) := fun c => hΛm c (hDz c)
    have hDq : ∀ c, μ c (D c) ≤ ENNReal.ofReal ρ := by
      intro c
      rw [← Measure.map_apply (hΛm c) (hDz c), hlaw c]
      have h1 : ∀ z : a c, (Measure.pi fun _ : a c =>
          gaussianReal 0 (∑ j : jointWindow n kτ kT, g.stepVar γ j.val).toNNReal)
          {f | cu < |f z|} ≤ ENNReal.ofReal (2 * Real.exp (-(K ^ 3 / 4))) := by
        intro z
        have hE : MeasurableSet {t : ℝ | cu < |t|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        have h2 := (measurePreserving_eval (fun _ : a c => gaussianReal 0
          (∑ j : jointWindow n kτ kT, g.stepVar γ j.val).toNNReal) z).measure_preimage
          hE.nullMeasurableSet
        refine h2.trans_le ?_
        rw [← hcuw]
        refine ord_gauss_tail hw0 ?_ hcu0
        rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => hv j)]
        exact hσw
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun z _ => h1 z).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      calc ((a c).card : ℝ) * (2 * Real.exp (-(K ^ 3 / 4)))
          ≤ Real.exp (α * T) * (Real.exp 2 * Real.exp (-(K ^ 3 / 4))) :=
            mul_le_mul (hac c) (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (α * T + (2 + -(K ^ 3 / 4))) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ ρ := by
            rw [hρ]
            exact Real.exp_le_exp.2 (by linarith)
    -- the cover of each section (J5′ at a comparison point)
    have hcov : ∀ ω₀ x₀, (ω₀, x₀) ∈ S → ∃ C : ∀ i, Set (jointBlockIdx n kτ kT (a i) → ℝ),
        (∀ i, μ i (C i) ≤ ENNReal.ofReal ρ) ∧ ∀ x, (ω₀, x) ∈ S →
          (∀ i, x i = x₀ i ∨ (x i ∉ D i ∧ x₀ i ∉ D i)) → ∀ i, x₀ i ∉ D i → x i ∈ C i := by
      intro ω₀ x₀ hx₀
      set ωa := e.symm (ω₀, x₀) with hωa
      have hωaE : ωa ∈ Ea ∩ (Good ∩ ⋂ i, Fail i) := hx₀
      have hωaA : ∀ c, A c ωa = a c := hωaE.1.2
      have hωaG : ωa ∈ Good := hωaE.2.1
      have hωaV : ωa ∈ Ev := hGE hωaG
      obtain ⟨hga, hβa⟩ := hH2 ωa hωaG
      have hsepa : ∀ j j', j ≠ j' → ∀ x ∈ a j, ∀ z ∈ a j',
          Real.exp (10 * T) / 2 ≤ (torusDist x z : ℝ) := by
        intro j j' hjj x hx z hz
        exact hsep ωa hωaV j j' hjj x (by rw [hωaA]; exact hx) z (by rw [hωaA]; exact hz)
      choose C hCμ hCmem using fun c => joint_cover' hτ hτ' hd hd' hε hε' hα hα' hT hK hKZ hσ
        (d ωa) (jointXinc g γ 1 kτ kT ωa) hga hβa a c (F c ωa) (Δ c ωa) (pairs c ωa)
        (hH3 ωa hωaG c) (by rw [← hωaA c]; exact hpairs c ωa hωaV) hsepa (hΔ c ωa hωaV)
        (hΔF c ωa hωaV) (hΔr c ωa hωaV) (hΔn c ωa hωaV) (hF c ωa hωaV)
        (by rw [← hωaA c]; exact hFA c ωa hωaV) (hFc c ωa hωaV)
        (by rw [← hωaA c]; exact hAc c ωa hωaV) hH5
      refine ⟨fun c => Λ c ⁻¹' C c, fun c => ?_, fun x hxS hxx c hcD => ?_⟩
      · calc μ c (Λ c ⁻¹' C c) ≤ (μ c).map (Λ c) (C c) :=
              Measure.le_map_apply (hΛm c).aemeasurable _
          _ = _ := by rw [hlaw c]
          _ ≤ ENNReal.ofReal Bd := hBd ▸ hCμ c
          _ ≤ _ := ENNReal.ofReal_le_ofReal hrows
      · simp only [Set.mem_preimage]
        set ω := e.symm (ω₀, x) with hω
        have hωE : ω ∈ Ea ∩ (Good ∩ ⋂ i, Fail i) := hxS
        have heω : e ω = (ω₀, x) := e.apply_symm_apply _
        have heωa : e ωa = (ω₀, x₀) := e.apply_symm_apply _
        have hfst : (e ωa).1 = (e ω).1 := by rw [heω, heωa]
        have hag := hagree ωa ω hfst
        have hωA : ∀ c, A c ω = a c := hωE.1.2
        have hωG : ω ∈ Good := hωE.2.1
        have hωF : ω ∈ Fail c := Set.mem_iInter.1 hωE.2.2 c
        obtain ⟨hgω, hβω⟩ := hH2 ω hωG
        have hpastiff : ∀ U, MeasurableSet[gridPast kτ] U → (ωa ∈ U ↔ ω ∈ U) := fun U hU =>
          ord_comap_iff (hpast _ hU) hfst
        have hFeq : F c ω = F c ωa := ((hpastiff _ (hFm c (F c ωa))).1 rfl)
        have hpeq : pairs c ω = pairs c ωa := ((hpastiff _ (hpm c (pairs c ωa))).1 rfl)
        have hΔeq : Δ c ω = Δ c ωa := by
          have h1 : MeasurableSet[gridPast kτ] (Δ c ⁻¹' {Δ c ωa}) :=
            hΔm c (measurableSet_singleton _)
          exact (hpastiff _ h1).1 rfl
        have hHeq : Hp ω = Hp ωa := by
          have h1 : MeasurableSet[gridPast kτ] (Hp ⁻¹' {Hp ωa}) := hHp (measurableSet_singleton _)
          exact (hpastiff _ h1).1 rfl
        obtain ⟨isNorm, x', χ, hW, p, hp, hpz⟩ := hH4 c ω ⟨hωG, hωF⟩
        rw [hΔeq, hFeq, hωA c] at hW
        rw [hΔeq, hFeq] at hpz
        rw [hpeq] at hp
        set Xa := jointXinc g γ 1 kτ kT ωa with hXa
        set Xω := jointXinc g γ 1 kτ kT ω with hXω
        have hΛa : ∀ c (z : a c), Xa z = Λ c (x₀ c) z := fun c z => by
          rw [hXa, jointXinc, one_mul, hinc ωa c z, heωa]
        have hΛω : ∀ c (z : a c), Xω z = Λ c (x c) z := fun c z => by
          rw [hXω, jointXinc, one_mul, hinc ω c z, heω]
        have hoff : ∀ z, (∀ i, z ∉ a i) → Xa z - Xω z = 0 := by
          intro z hz
          have hj : ∀ j : Fin n, ωa.2.1 j z = ω.2.1 j z := fun j =>
            hag.2.2 j z fun h => hz h.2.2.choose h.2.2.choose_spec
          rw [hXa, hXω, jointXinc, jointXinc, ord_gridX_congr g γ kT hj,
            ord_gridX_congr g γ kτ hj, sub_self]
        have hmem := hCmem c (d ω) (Href ω) (fun z => Xa z - Xω z) isNorm x' χ hgω
          (by rw [hβω, hβa]) ?_ hoff ?_ hW ⟨p, hp, hpz⟩
        · have hΛ : Λ c (x c) = fun z : a c => Xa z - (Xa z - Xω z) := by
            funext z
            rw [sub_sub_cancel, hΛω]
          rw [hΛ]
          exact hmem
        · have h2 : diagonal (fun z => ((Xa z - Xω z : ℝ) : ℂ)) =
              diagonal (fun z => (Xa z : ℂ)) - diagonal (fun z => (Xω z : ℂ)) := by
            rw [diagonal_sub]
            congr 1
            funext z
            push_cast
            rfl
          rw [h2, hH1 ωa hωaG, hH1 ω hωG, hHeq]
          abel
        · intro z
          have he0 := Real.exp_pos (-(τ * T / 2))
          have h3 : 2 * cu ≤ Real.exp (α * T) * Real.exp (-(τ * T / 2)) := by
            have := mul_le_mul_of_nonneg_right h2K he0.le
            rw [hcu]
            linarith
          by_cases hz : ∃ i, z ∈ a i
          · obtain ⟨i, hz⟩ := hz
            rcases hxx i with h4 | ⟨h4, h5⟩
            · have h6 : Xa z - Xω z = 0 := by
                rw [hΛa i ⟨z, hz⟩, hΛω i ⟨z, hz⟩, h4, sub_self]
              rw [h6, abs_zero]
              positivity
            · have h6 : ∀ y, y ∉ D i → |Λ i y ⟨z, hz⟩| ≤ cu := by
                intro y hy
                by_contra hcon
                exact hy (Set.mem_iUnion.2 ⟨⟨z, hz⟩, not_le.1 hcon⟩)
              have h7 := h6 _ h4
              have h8 := h6 _ h5
              rw [← hΛω] at h7
              rw [← hΛa] at h8
              exact (abs_sub _ _).trans (by linarith)
          · rw [hoff z fun i hi => hz ⟨i, hi⟩, abs_zero]
            positivity
    -- the product over the components
    have hsec := ord_product_bound (ν.restrict B) μ S hSm D hDm (ENNReal.ofReal ρ)
      (ENNReal.ofReal ρ) hDq hcov
    rw [Measure.restrict_apply_univ] at hsec
    calc gridMeasure P (Ea ∩ (Good ∩ ⋂ i, Fail i)) = (ν.prod (Measure.pi μ)) S := hPS.symm
      _ = ((ν.restrict B).prod (Measure.pi μ)) S := hres
      _ ≤ ν B * (ENNReal.ofReal ρ + ENNReal.ofReal ρ) ^ Fintype.card ι' := hsec
      _ ≤ ν B * ENNReal.ofReal (Real.exp (-(r₀ * Fintype.card ι'))) :=
          mul_le_mul' le_rfl hrate'
      _ = _ := by rw [hPE, mul_comm]
  -- the sum over the pieces
  intro E₀ hE₀
  obtain ⟨E, hEdef⟩ : ∃ E, E = E₀ ∩ Ev := ⟨_, rfl⟩
  have hE : MeasurableSet[gridPast kτ] E := hEdef ▸ hE₀.inter hEv
  have hEE : E ⊆ Ev := hEdef ▸ Set.inter_subset_right
  have hE₁ : E₀ ∩ (Good ∩ ⋂ i, Fail i) = E ∩ (Good ∩ ⋂ i, Fail i) := by
    ext ω
    simp only [hEdef, Set.mem_inter_iff]
    exact ⟨fun h => ⟨⟨h.1, hGE h.2.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hEm : MeasurableSet E := gridPast_le _ _ hE
  have hPa : ∀ a : ι' → Finset (Site L),
      MeasurableSet {ω : GridSpace (Site L) n Ωs | ∀ c, A c ω = a c} := fun a =>
    gridPast_le _ _ (hPm a)
  have hcov1 : E ∩ (Good ∩ ⋂ i, Fail i) =
      ⋃ a : ι' → Finset (Site L), (E ∩ {ω | ∀ c, A c ω = a c}) ∩ (Good ∩ ⋂ i, Fail i) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun c => A c ω, ⟨h.1, fun _ => rfl⟩, h.2⟩, fun ⟨_, h1, h2⟩ => ⟨h1.1, h2⟩⟩
  have hcov2 : E = ⋃ a : ι' → Finset (Site L), E ∩ {ω | ∀ c, A c ω = a c} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun c => A c ω, h, fun _ => rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun a : ι' → Finset (Site L) => E ∩ {ω | ∀ c, A c ω = a c}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab (funext fun c => ?_)
    rw [← h1.2 c, ← h2.2 c]
  rw [hE₁]
  refine le_trans ?_ (mul_le_mul' le_rfl (measure_mono (hEdef ▸ Set.inter_subset_left)))
  calc gridMeasure P (E ∩ (Good ∩ ⋂ i, Fail i))
      ≤ ∑' a : ι' → Finset (Site L),
          gridMeasure P ((E ∩ {ω | ∀ c, A c ω = a c}) ∩ (Good ∩ ⋂ i, Fail i)) := by
        rw [hcov1]
        exact measure_iUnion_le _
    _ ≤ ∑' a : ι' → Finset (Site L), ENNReal.ofReal (Real.exp (-(r₀ * Fintype.card ι'))) *
            gridMeasure P (E ∩ {ω | ∀ c, A c ω = a c}) :=
        tsum_le_tsum fun a => hpiece a E hE hEE
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj fun a => hEm.inter (hPa a), ← hcov2]

end Anderson2D.Trans
