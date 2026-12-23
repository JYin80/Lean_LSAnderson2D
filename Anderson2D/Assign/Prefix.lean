module

public import Anderson2D.Assign.Bridge
public import Anderson2D.Assign.Retry
public import Mathlib.Probability.Kernel.Representation

/-!
# Prefixes and fresh seeds

The conditional bounds for almost every prefix, the domination along the order of the variables,
and tests that do not read the seeds of their own stage, §27.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ}

/-! ### The seed of one stage as an image of a real variable -/

/-- The distribution function of a law on the line with values in the unit interval. -/
def prefix_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) : unitInterval :=
  ⟨ν.real (Set.Iic t), measureReal_nonneg, measureReal_le_one⟩

/-- The distribution function of a law without atoms takes every value between `0` and `1`. -/
private theorem prefix_cdf_surj (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ∃ t, ν.real (Set.Iic t) = s := by
  have hc : Continuous (cdf ν) := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    refine ((monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim).2 ?_
    rw [StieltjesFunction.rightLim_eq]
    refine le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) ?_
    have h := StieltjesFunction.measure_singleton (cdf ν) a
    rw [measure_cdf, measure_singleton] at h
    have := ENNReal.ofReal_eq_zero.1 h.symm
    linarith
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const h0).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt h1).exists
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  exact ⟨t, by rw [← cdf_eq_real]; exact ht⟩

/-- A real variable without atoms, read through its distribution function, is uniform. -/
private theorem prefix_cdf_map (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Measurable (prefix_cdf ν) ∧ ν.map (prefix_cdf ν) = volume := by
  have hmono : Monotone fun t => ν.real (Set.Iic t) := fun a b hab =>
    measureReal_mono (Set.Iic_subset_Iic.2 hab)
  have hm : Measurable (prefix_cdf ν) := hmono.measurable.subtype_mk
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure (ν.map (prefix_cdf ν)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun s => ?_
  rw [Measure.map_apply hm measurableSet_Iic, unitInterval.volume_Iic]
  have hset : prefix_cdf ν ⁻¹' Set.Iic s = {t | ν.real (Set.Iic t) ≤ s} := rfl
  rw [hset]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    rcases le_or_gt 1 a with h1 | h1
    · exact prob_le_one.trans h1
    have ha' : a ≠ ∞ := (h1.trans ENNReal.one_lt_top).ne
    have hs : (s : ℝ) < a.toReal := (ENNReal.ofReal_lt_iff_lt_toReal s.2.1 ha').1 ha
    obtain ⟨t, ht⟩ := prefix_cdf_surj ν (lt_of_le_of_lt s.2.1 hs)
      (by simpa using (ENNReal.toReal_lt_toReal ha' ENNReal.one_ne_top).2 h1)
    calc ν {t | ν.real (Set.Iic t) ≤ s} ≤ ν (Set.Iic t) := measure_mono fun v hv => by
          by_contra hvt
          have h2 := hmono (le_of_lt (not_le.1 hvt))
          simp only [Set.mem_ofPred_eq] at hv h2
          linarith
      _ = a := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Set.Iic t))]
          change ENNReal.ofReal (ν.real (Set.Iic t)) = a
          rw [ht, ENNReal.ofReal_toReal ha']
  · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    rcases eq_or_ne a 0 with h0 | h0
    · simp [h0]
    have ha' : a ≠ ∞ := (ha.trans ENNReal.ofReal_lt_top).ne
    have hs : a.toReal < s := (ENNReal.lt_ofReal_iff_toReal_lt ha').1 ha
    obtain ⟨t, ht⟩ := prefix_cdf_surj ν (ENNReal.toReal_pos h0 ha') (hs.trans_le s.2.2)
    calc a = ν (Set.Iic t) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Set.Iic t))]
          change a = ENNReal.ofReal (ν.real (Set.Iic t))
          rw [ht, ENNReal.ofReal_toReal ha']
      _ ≤ _ := measure_mono fun v hv => by
          have h2 := hmono (Set.mem_Iic.1 hv)
          simp only [Set.mem_ofPred_eq] at h2 ⊢
          linarith

/-- The Gaussian law conditioned on a section of positive mass, and the Gaussian law itself at the
other sections, as a kernel. -/
private theorem prefix_kernel {Z : Type*} [MeasurableSpace Z] {A : Set (Z × ℝ)}
    (hA : MeasurableSet A) : ∃ η : Kernel Z ℝ, IsMarkovKernel η ∧
      ∀ z, η z ≪ gaussianReal 0 1 ∧
        (gaussianReal 0 1 {v | (z, v) ∈ A} ≠ 0 → ∀ᵐ v ∂(η z), (z, v) ∈ A) := by
  classical
  have hAz : ∀ z, MeasurableSet {v | (z, v) ∈ A} := fun z => measurable_prodMk_left hA
  have hmass : Measurable fun z => gaussianReal 0 1 {v | (z, v) ∈ A} :=
    measurable_measure_prodMk_left hA
  let f : Z → Measure ℝ := fun z => if gaussianReal 0 1 {v | (z, v) ∈ A} = 0 then gaussianReal 0 1
    else (gaussianReal 0 1 {v | (z, v) ∈ A})⁻¹ • (gaussianReal 0 1).restrict {v | (z, v) ∈ A}
  have hf : Measurable f := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : (fun z => f z s) = fun z => if gaussianReal 0 1 {v | (z, v) ∈ A} = 0 then
        gaussianReal 0 1 s else (gaussianReal 0 1 {v | (z, v) ∈ A})⁻¹ *
          gaussianReal 0 1 (Prod.mk z ⁻¹' (A ∩ Prod.snd ⁻¹' s)) := by
      funext z
      by_cases h : gaussianReal 0 1 {v | (z, v) ∈ A} = 0
      · simp only [f, ite_eq_left h]
      · simp only [f, ite_eq_right h, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
        congr 2
        ext v
        simp [and_comm]
    rw [h1]
    exact Measurable.ite (hmass (measurableSet_singleton 0)) measurable_const
      (hmass.inv.mul (measurable_measure_prodMk_left (hA.inter (measurable_snd hs))))
  refine ⟨⟨f, hf⟩, ⟨fun z => ?_⟩, fun z => ⟨?_, fun h => ?_⟩⟩
  · change IsProbabilityMeasure (f z)
    by_cases h : gaussianReal 0 1 {v | (z, v) ∈ A} = 0
    · simp only [f, ite_eq_left h]
      infer_instance
    · simp only [f, ite_eq_right h]
      constructor
      rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
  · change f z ≪ _
    by_cases h : gaussianReal 0 1 {v | (z, v) ∈ A} = 0
    · simp only [f, ite_eq_left h]
      exact Measure.AbsolutelyContinuous.rfl
    · simp only [f, ite_eq_right h]
      exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
  · change ∀ᵐ v ∂(f z), _
    simp only [f, ite_eq_right h]
    exact Measure.ae_smul_measure (ae_restrict_mem (hAz z)) _

/-- The seed of one stage. For a law `P` and a measurable set of accepted values of a Gaussian
variable `v` there are a map `g` onto the seeds and a map `S` back: for every past `z`, the value
`S(z, e, x)` at a seed `e` and an independent Gaussian `x` has a law dominated by the Gaussian
law, is accepted when the section has positive mass, and `g` returns the seed `e`. -/
private theorem prefix_stage {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (P : Measure E) [IsProbabilityMeasure P]
    {A : Set (Z × ℝ)} (hA : MeasurableSet A) :
    ∃ (g : Z × ℝ → E) (S : Z × E × ℝ → ℝ), Measurable g ∧ Measurable S ∧
      ∀ z, (P.prod (gaussianReal 0 1)).map (fun q => S (z, q)) ≪ gaussianReal 0 1 ∧
        ∀ᵐ q ∂(P.prod (gaussianReal 0 1)), g (z, S (z, q)) = q.1 ∧
          (gaussianReal 0 1 {v | (z, v) ∈ A} ≠ 0 → (z, S (z, q)) ∈ A) := by
  classical
  obtain ⟨η, hη, hη2⟩ := prefix_kernel hA
  have hna : ∀ z, NullSingletonClass (η z) := fun z =>
    ⟨fun x => (hη2 z).1 (by
      have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      exact measure_singleton x)⟩
  obtain ⟨q, hq, hqP⟩ := P.exists_measurable_map_eq
  -- the conditional distribution function, jointly measurable
  have hF : Measurable fun p : Z × ℝ => prefix_cdf (η p.1) p.2 := by
    have h1 : Measurable fun p : Z × ℝ => η p.1 (Set.Iic p.2) := by
      have hs : MeasurableSet {w : (Z × ℝ) × ℝ | w.2 ≤ w.1.2} :=
        measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
      exact Kernel.measurable_kernel_prodMk_left (κ := η.comap Prod.fst measurable_fst) hs
    exact h1.ennreal_toReal.subtype_mk
  let g : Z × ℝ → E := fun p => q (prefix_cdf (η p.1) p.2)
  have hg : Measurable g := hq.comp hF
  have hgP : ∀ z, (η z).map (fun v => g (z, v)) = P := fun z => by
    have h1 := prefix_cdf_map (η z)
    rw [← hqP, ← h1.2, Measure.map_map hq h1.1]
    rfl
  -- the joint law of the seed and the accepted variable
  let J : Kernel Z (E × ℝ) := (Kernel.id ×ₖ η).map fun p => (g p, p.2)
  have hJm : Measurable fun p : Z × ℝ => (g p, p.2) := hg.prodMk measurable_snd
  have hJz : ∀ z, Measurable fun v : ℝ => (g (z, v), v) := fun z => hJm.comp measurable_prodMk_left
  have hJ : ∀ z, J z = (η z).map fun v => (g (z, v), v) := fun z => by
    simp only [J]
    rw [Kernel.map_apply _ hJm, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hJm measurable_prodMk_left]
    rfl
  have hJM : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ hJm
  have hfst : ∀ z, J.fst z = P := fun z => by
    rw [Kernel.fst_apply, hJ, Measure.map_map measurable_fst (hJz z), ← hgP z]
    rfl
  obtain ⟨f, hf, hfC⟩ := Kernel.exists_measurable_map_eq_unitInterval J.condKernel
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hx := prefix_cdf_map (gaussianReal 0 1)
  let S : Z × E × ℝ → ℝ := fun w => f (w.1, w.2.1) (prefix_cdf (gaussianReal 0 1) w.2.2)
  have hS : Measurable S := by
    have h1 : Measurable fun w : Z × E × ℝ =>
        ((w.1, w.2.1), prefix_cdf (gaussianReal 0 1) w.2.2) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (hx.1.comp (measurable_snd.comp measurable_snd))
    exact hf.comp h1
  have hSz : ∀ z, Measurable fun p : E × ℝ => (p.1, S (z, p)) := fun z =>
    measurable_fst.prodMk (hS.comp measurable_prodMk_left)
  have key : ∀ z, (P.prod (gaussianReal 0 1)).map (fun p => (p.1, S (z, p))) =
      (η z).map fun v => (g (z, v), v) := fun z => by
    rw [← hJ]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (hSz z) hs, Measure.prod_apply (hSz z hs)]
    conv_rhs => rw [← Kernel.disintegrate J J.condKernel]
    rw [Kernel.compProd_apply hs, hfst]
    refine lintegral_congr fun e => ?_
    have h2 : Measurable (f (z, e)) := hf.comp measurable_prodMk_left
    rw [← hfC (z, e), ← hx.2, Measure.map_map h2 hx.1,
      Measure.map_apply (h2.comp hx.1) (measurable_prodMk_left hs)]
    rfl
  refine ⟨g, S, hg, hS, fun z => ⟨?_, ?_⟩⟩
  · have h1 : (P.prod (gaussianReal 0 1)).map (fun p => S (z, p)) = η z := by
      have h2 := congrArg (Measure.map Prod.snd) (key z)
      rw [Measure.map_map measurable_snd (hSz z), Measure.map_map measurable_snd (hJz z)] at h2
      refine h2.trans ?_
      exact Measure.map_id
    rw [h1]
    exact (hη2 z).1
  · have hset : MeasurableSet {p : E × ℝ | g (z, p.2) = p.1 ∧
        (gaussianReal 0 1 {v | (z, v) ∈ A} ≠ 0 → (z, p.2) ∈ A)} := by
      have h0 : MeasurableSet {p : E × ℝ | g (z, p.2) = p.1} :=
        measurableSet_eq_fun ((hg.comp measurable_prodMk_left).comp measurable_snd) measurable_fst
      by_cases h : gaussianReal 0 1 {v | (z, v) ∈ A} = 0
      · simpa [h] using h0
      · simp only [ne_eq, h, not_false_eq_true, forall_true_left]
        exact h0.inter ((measurable_prodMk_left.comp measurable_snd) hA)
    have h1 : ∀ᵐ p ∂((η z).map fun v => (g (z, v), v)), g (z, p.2) = p.1 ∧
        (gaussianReal 0 1 {v | (z, v) ∈ A} ≠ 0 → (z, p.2) ∈ A) := by
      rw [ae_map_iff (hJz z).aemeasurable hset]
      by_cases h : gaussianReal 0 1 {v | (z, v) ∈ A} = 0
      · exact Filter.Eventually.of_forall fun v => ⟨rfl, fun h' => absurd h h'⟩
      · filter_upwards [(hη2 z).2 h] with v hv using ⟨rfl, fun _ => hv⟩
    rw [← key z, ae_map_iff (hSz z).aemeasurable hset] at h1
    exact h1

/-! ### The past of a node and the mixing of coordinates -/

section Grid

variable {ι : Type*} {Ωs : Fin (n + 1) → Type*}

/-- Two points agree in the past of the node `k`: the seeds up to `k` and the draws before `k`. -/
def Prefix_Agr (k : ℕ) (ω ω' : GridSpace ι n Ωs) : Prop :=
  (∀ i : Fin (n + 1), (i : ℕ) ≤ k → ω.1 i = ω'.1 i) ∧
    ∀ i : Fin n, (i : ℕ) < k → ω.2.1 i = ω'.2.1 i

/-- The past of an earlier node contains less. -/
private theorem prefix_agr_mono {k k' : ℕ} (h : k ≤ k') {ω ω' : GridSpace ι n Ωs}
    (hω : Prefix_Agr k' ω ω') : Prefix_Agr k ω ω' :=
  ⟨fun i hi => hω.1 i (hi.trans h), fun i hi => hω.2 i (hi.trans_le h)⟩

/-- A point with fixed values after the node `k`. -/
def prefix_cut (e : ∀ i, Ωs i) (k : ℕ) (ω : GridSpace ι n Ωs) : GridSpace ι n Ωs :=
  (fun i => if (i : ℕ) ≤ k then ω.1 i else e i, fun i => if (i : ℕ) < k then ω.2.1 i else 0, 0)

/-- The values after the node do not change the past. -/
private theorem prefix_cut_agr (e : ∀ i, Ωs i) (k : ℕ) (ω : GridSpace ι n Ωs) :
    Prefix_Agr k (prefix_cut e k ω) ω :=
  ⟨fun i hi => by simp [prefix_cut, hi], fun i hi => by simp [prefix_cut, hi]⟩

/-- Points that agree in the past have the same image. -/
private theorem prefix_cut_eq (e : ∀ i, Ωs i) {k : ℕ} {ω ω' : GridSpace ι n Ωs}
    (h : Prefix_Agr k ω ω') : prefix_cut e k ω = prefix_cut e k ω' := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · by_cases hi : (i : ℕ) ≤ k
    · simp [prefix_cut, hi, h.1 i hi]
    · simp [prefix_cut, hi]
  · by_cases hi : (i : ℕ) < k
    · simp [prefix_cut, hi, h.2 i hi]
    · simp [prefix_cut, hi]

variable [∀ k, MeasurableSpace (Ωs k)]

/-- An event of the past does not distinguish points that agree in the past. -/
private theorem prefix_congr {k : ℕ} {S : Set (GridSpace ι n Ωs)}
    (hS : MeasurableSet[gridPast k] S) {ω ω' : GridSpace ι n Ωs} (h : Prefix_Agr k ω ω') :
    ω ∈ S ↔ ω' ∈ S := by
  let m : MeasurableSpace (GridSpace ι n Ωs) :=
    { MeasurableSet' := fun s => ∀ ω ω', Prefix_Agr k ω ω' → (ω ∈ s ↔ ω' ∈ s)
      measurableSet_empty := fun _ _ _ => Iff.rfl
      measurableSet_compl := fun s hs ω ω' h => not_congr (hs ω ω' h)
      measurableSet_iUnion := fun f hf ω ω' h => by
        simp only [Set.mem_iUnion]
        exact exists_congr fun i => hf i ω ω' h }
  have hle : gridPast k ≤ m := by
    refine sup_le (iSup₂_le fun j hj => ?_) (iSup₂_le fun j hj => ?_)
    · rintro _ ⟨t, _, rfl⟩ ω ω' h
      simp only [Set.mem_preimage, h.1 j hj]
    · rintro _ ⟨t, _, rfl⟩ ω ω' h
      simp only [Set.mem_preimage, h.2 j hj]
  exact hle S hS ω ω' h

/-- A function of the past has the same value at points that agree in the past. -/
private theorem prefix_fun_congr {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {k : ℕ} {f : GridSpace ι n Ωs → β} (hf : Measurable[gridPast k] f)
    {ω ω' : GridSpace ι n Ωs} (h : Prefix_Agr k ω ω') : f ω = f ω' :=
  (prefix_congr (S := f ⁻¹' {f ω'}) (hf (measurableSet_singleton _)) h).2 rfl

/-- Measurability of a point of the grid space, coordinate by coordinate. -/
private theorem prefix_point_meas {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ∀ i, Ωs i}
    {g : Ω → Fin n → ι → ℝ} (hf : ∀ i, Measurable fun ω => f ω i)
    (hg : ∀ i, Measurable fun ω => g ω i) :
    Measurable fun ω => ((f ω, g ω, 0) : GridSpace ι n Ωs) :=
  (measurable_pi_iff.2 hf).prodMk ((measurable_pi_iff.2 hg).prodMk measurable_const)

/-- The map that fixes the values after the node is measurable in the past. -/
private theorem prefix_cut_past (e : ∀ i, Ωs i) (k : ℕ) :
    Measurable[gridPast k] (prefix_cut (ι := ι) e k) := by
  refine prefix_point_meas (m := gridPast k) (fun i => ?_) fun i => ?_
  · by_cases hi : (i : ℕ) ≤ k
    · simp only [hi, ite_true]
      exact Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl))
    · simp only [hi, ite_false]
      exact measurable_const
  · by_cases hi : (i : ℕ) < k
    · simp only [hi, ite_true]
      exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))
    · simp only [hi, ite_false]
      exact measurable_const

/-- A measurable function that has the same value at points that agree in the past is a function
of the past. -/
private theorem prefix_fun_of {β : Type*} [MeasurableSpace β] (e : ∀ i, Ωs i) {k : ℕ}
    {f : GridSpace ι n Ωs → β} (hf : Measurable f)
    (h : ∀ ω ω', Prefix_Agr k ω ω' → f ω = f ω') : Measurable[gridPast k] f := by
  have h1 : f = f ∘ prefix_cut e k := funext fun ω => (h _ _ (prefix_cut_agr e k ω)).symm
  rw [h1]
  exact hf.comp (prefix_cut_past e k)

/-- A measurable set that does not distinguish points that agree in the past is an event of the
past. -/
private theorem prefix_of_congr (e : ∀ i, Ωs i) {k : ℕ} {S : Set (GridSpace ι n Ωs)}
    (hS : MeasurableSet S) (h : ∀ ω ω', Prefix_Agr k ω ω' → (ω ∈ S ↔ ω' ∈ S)) :
    MeasurableSet[gridPast k] S := by
  have h1 : S = prefix_cut e k ⁻¹' S := Set.ext fun ω => (h _ _ (prefix_cut_agr e k ω)).symm
  rw [h1]
  exact prefix_cut_past e k hS

variable [Fintype ι]

/-- Two independent copies of a product law, mixed coordinate by coordinate, give the law. -/
private theorem prefix_pi_mix {α : Type*} [Fintype α] {X : α → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : α → Prop) [DecidablePred p] :
    MeasurePreserving (fun q : (∀ i, X i) × (∀ i, X i) => fun i => if p i then q.1 i else q.2 i)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable fun q : (∀ i, X i) × (∀ i, X i) =>
      fun i => if p i then q.1 i else q.2 i := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : p i
    · simp only [hi, ite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [hi, ite_false]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun q : (∀ i, X i) × (∀ i, X i) => fun i => if p i then q.1 i else q.2 i) ⁻¹'
      Set.univ.pi s = (Set.univ.pi fun i => if p i then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if p i then Set.univ else s i) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    rw [← forall_and]
    refine forall_congr' fun i => ?_
    by_cases hi : p i <;> simp [hi]
  rw [h1, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : p i <;> simp [hi]

/-- The law of the draws: standard Gaussian steps and the final draw. -/
def prefix_drawLaw (ι : Type*) [Fintype ι] (n : ℕ) : Measure ((Fin n → ι → ℝ) × (ι → ℝ)) :=
  (Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι)

/-- The standard Gaussian law has mass one. -/
private theorem prefix_std_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The law of the draws has mass one. -/
instance prefix_drawLaw_prob : IsProbabilityMeasure (prefix_drawLaw ι n) := by
  have := prefix_std_prob ι
  unfold prefix_drawLaw
  infer_instance

/-- The draws before `k` of the first point and the other draws of the second point. -/
def prefix_mix (k : ℕ) (d d' : (Fin n → ι → ℝ) × (ι → ℝ)) : (Fin n → ι → ℝ) × (ι → ℝ) :=
  (fun i => if (i : ℕ) < k then d.1 i else d'.1 i, d'.2)

/-- Mixing the draws of two independent points gives the law of the draws. -/
private theorem prefix_mix_law (k : ℕ) :
    MeasurePreserving (fun q : ((Fin n → ι → ℝ) × (ι → ℝ)) × (Fin n → ι → ℝ) × (ι → ℝ) =>
      prefix_mix k q.1 q.2) ((prefix_drawLaw ι n).prod (prefix_drawLaw ι n))
      (prefix_drawLaw ι n) := by
  have := prefix_std_prob ι
  have h1 := prefix_pi_mix (fun _ : Fin n => stdGauss ι) fun i => (i : ℕ) < k
  have hm : Measurable fun q : ((Fin n → ι → ℝ) × (ι → ℝ)) × (Fin n → ι → ℝ) × (ι → ℝ) =>
      prefix_mix k q.1 q.2 :=
    (h1.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
  refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply (hm (hs.prod ht))]
  rw [← h1.map_eq, Measure.map_apply h1.measurable hs, Measure.prod_apply (h1.measurable hs)]
  have h2 : ∀ d : (Fin n → ι → ℝ) × (ι → ℝ), prefix_drawLaw ι n (Prod.mk d ⁻¹'
      ((fun q : ((Fin n → ι → ℝ) × (ι → ℝ)) × (Fin n → ι → ℝ) × (ι → ℝ) =>
        prefix_mix k q.1 q.2) ⁻¹' s ×ˢ t)) =
      (Measure.pi fun _ : Fin n => stdGauss ι) (Prod.mk d.1 ⁻¹'
        ((fun q : (Fin n → ι → ℝ) × (Fin n → ι → ℝ) =>
          fun i : Fin n => if (i : ℕ) < k then q.1 i else q.2 i) ⁻¹' s)) * stdGauss ι t := by
    intro d
    rw [prefix_drawLaw, ← Measure.prod_prod]
    rfl
  simp_rw [h2]
  have h3 : Measurable fun a : Fin n → ι → ℝ => (Measure.pi fun _ : Fin n => stdGauss ι)
      (Prod.mk a ⁻¹' ((fun q : (Fin n → ι → ℝ) × (Fin n → ι → ℝ) =>
        fun i : Fin n => if (i : ℕ) < k then q.1 i else q.2 i) ⁻¹' s)) :=
    measurable_measure_prodMk_left (h1.measurable hs)
  refine (lintegral_mul_const _ (h3.comp measurable_fst)).trans ?_
  congr 1
  have h4 : (prefix_drawLaw ι n).map Prod.fst = Measure.pi fun _ : Fin n => stdGauss ι :=
    Measure.fst_prod
  rw [← h4, lintegral_map (h4 ▸ h3) measurable_fst, h4]
  rfl

section Laws

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- The grid law has mass one. -/
private theorem prefix_grid_prob :
    IsProbabilityMeasure (gridMeasure P : Measure (GridSpace ι n Ωs)) := by
  have := prefix_std_prob ι
  unfold gridMeasure
  infer_instance

/-- An event of the past at `k`, intersected with any event: integrate the draws from `k` on. -/
private theorem prefix_past_inter {k : ℕ} {E B : Set (GridSpace ι n Ωs)}
    (hE : MeasurableSet[gridPast k] E) (hB : MeasurableSet B) :
    Measurable (fun ω : GridSpace ι n Ωs =>
      prefix_drawLaw ι n {d | (ω.1, prefix_mix k ω.2 d) ∈ B}) ∧
    gridMeasure P (E ∩ B) = ∫⁻ ω in E,
      prefix_drawLaw ι n {d | (ω.1, prefix_mix k ω.2 d) ∈ B} ∂(gridMeasure P) := by
  have hE' := gridPast_le k _ hE
  have h1 := prefix_mix_law (ι := ι) (n := n) k
  have h2 : MeasurePreserving (fun q : GridSpace ι n Ωs × (Fin n → ι → ℝ) × (ι → ℝ) =>
      (q.1.1, prefix_mix k q.1.2 q.2))
      ((gridMeasure P).prod (prefix_drawLaw ι n)) (gridMeasure P) :=
    ((MeasurePreserving.id (Measure.pi P)).prod h1).comp
      (measurePreserving_prodAssoc (Measure.pi P) (prefix_drawLaw ι n) (prefix_drawLaw ι n))
  refine ⟨measurable_measure_prodMk_left (h2.measurable hB), ?_⟩
  conv_lhs => rw [← h2.map_eq, Measure.map_apply h2.measurable (hE'.inter hB)]
  have := prefix_grid_prob (ι := ι) P
  rw [Measure.prod_apply (h2.measurable (hE'.inter hB)), ← lintegral_indicator hE']
  refine lintegral_congr fun ω => ?_
  have h3 : ∀ d, ((ω.1, prefix_mix k ω.2 d) : GridSpace ι n Ωs) ∈ E ↔ ω ∈ E := fun d =>
    prefix_congr hE ⟨fun _ _ => rfl, fun i hi => by simp [prefix_mix, hi]⟩
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω]
    congr 1
    ext d
    simp [h3 d, hω]
  · rw [Set.indicator_of_notMem hω]
    convert measure_empty (μ := prefix_drawLaw ι n)
    ext d
    simp [h3 d, hω]

/-- A function of some seeds and the draws, and a function of the other seeds, are independent:
their joint law is the product law. -/
private theorem prefix_seed_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : Fin (n + 1) → Prop) [DecidablePred p] {X : GridSpace ι n Ωs → α}
    {Y : (∀ i, Ωs i) → β} (hX : Measurable X) (hY : Measurable Y)
    (hXp : ∀ ω ω' : GridSpace ι n Ωs, (∀ i, p i → ω.1 i = ω'.1 i) → ω.2 = ω'.2 → X ω = X ω')
    (hYp : ∀ e e' : ∀ i, Ωs i, (∀ i, ¬p i → e i = e' i) → Y e = Y e') :
    (gridMeasure P).map (fun ω => (X ω, Y ω.1)) =
      ((gridMeasure P).map X).prod ((Measure.pi P).map Y) := by
  have := prefix_std_prob ι
  have := prefix_grid_prob (ι := ι) P
  have h2 : MeasurePreserving (fun q : GridSpace ι n Ωs × (∀ i, Ωs i) =>
      ((fun i => if p i then q.1.1 i else q.2 i, q.1.2) : GridSpace ι n Ωs))
      ((gridMeasure P).prod (Measure.pi P)) (gridMeasure P) := by
    refine (((prefix_pi_mix P p).prod (MeasurePreserving.id (prefix_drawLaw ι n))).comp
      (measurePreserving_prodAssoc (Measure.pi P) (Measure.pi P) (prefix_drawLaw ι n)).symm).comp
      (((MeasurePreserving.id (Measure.pi P)).prod
        (Measure.measurePreserving_swap (μ := prefix_drawLaw ι n) (ν := Measure.pi P))).comp
        (measurePreserving_prodAssoc (Measure.pi P) (prefix_drawLaw ι n) (Measure.pi P)))
  have hXY : Measurable fun ω : GridSpace ι n Ωs => (X ω, Y ω.1) :=
    hX.prodMk (hY.comp measurable_fst)
  rw [Measure.map_prod_map _ _ hX hY]
  conv_lhs => rw [← h2.map_eq, Measure.map_map hXY h2.measurable]
  congr 1
  funext q
  refine Prod.ext (hXp _ _ (fun i hi => ?_) rfl) (hYp _ _ fun i hi => ?_)
  · simp [hi]
  · simp [hi]

end Laws

/-- A family of independent pairs is a pair of independent families. -/
private theorem prefix_unzip (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {Ωt : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωt k)] (Q : ∀ k, Measure (Ωt k))
    [∀ k, IsProbabilityMeasure (Q k)] :
    (Measure.pi fun k => (P k).prod (Q k)).map
      (fun w => ((fun i => (w i).1, fun i => (w i).2) : (∀ i, Ωs i) × (∀ i, Ωt i))) =
      (Measure.pi P).prod (Measure.pi Q) := by
  have hz : Measurable fun q : (∀ i, Ωs i) × (∀ i, Ωt i) => fun i => (q.1 i, q.2 i) := by
    fun_prop
  have hu : Measurable fun w : ∀ i, Ωs i × Ωt i =>
      ((fun i => (w i).1, fun i => (w i).2) : (∀ i, Ωs i) × (∀ i, Ωt i)) := by
    fun_prop
  have h1 : (Measure.pi fun k => (P k).prod (Q k)) =
      ((Measure.pi P).prod (Measure.pi Q)).map fun q => fun i => (q.1 i, q.2 i) := by
    refine Measure.pi_eq_generateFrom (fun i => generateFrom_prod) (fun i => isPiSystem_prod)
      (fun i => (P i).toFiniteSpanningSetsIn.prod (Q i).toFiniteSpanningSetsIn) fun s hs => ?_
    choose a ha b hb hab using hs
    have hs' : s = fun i => a i ×ˢ b i := funext fun i => (hab i).symm
    subst hs'
    rw [Measure.map_apply hz (MeasurableSet.univ_pi fun i => (ha i).prod (hb i))]
    have h2 : (fun q : (∀ i, Ωs i) × (∀ i, Ωt i) => fun i => (q.1 i, q.2 i)) ⁻¹'
        Set.univ.pi (fun i => a i ×ˢ b i) = Set.univ.pi a ×ˢ Set.univ.pi b := by
      ext q
      simp [forall_and]
    rw [h2, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    simp only [Measure.prod_prod]
  rw [h1, Measure.map_map hu hz]
  exact Measure.map_id

end Grid

/-! ### The stages: blocks of nodes, accepted seeds and the return to the auxiliary variables -/

section Stages

variable {ι : Type} {Ωs : Fin (n + 1) → Type}

/-- The grid space with one real seed at every node. -/
abbrev Prefix_Aux (ι : Type) (n : ℕ) : Type := GridSpace ι n (fun _ : Fin (n + 1) => ℝ)

/-- The node `i` is in the block of the join `j`: after the earlier joins and not after `j`. -/
def prefix_blk (nd : ℕ → Fin (n + 1)) (j : ℕ) (i : Fin (n + 1)) : Prop :=
  i ≤ nd j ∧ ∀ j' < j, nd j' < i

/-- The seeds at the joins before `j`, and all draws. -/
def prefix_tr (nd : ℕ → Fin (n + 1)) (j : ℕ) (u : Prefix_Aux ι n) : Prefix_Aux ι n := by
  classical exact (fun i => if ∃ j' < j, nd j' = i then u.1 i else 0, u.2)

/-- Replace the seed at one node. -/
def prefix_upd (z : Prefix_Aux ι n) (i : Fin (n + 1)) (v : ℝ) : Prefix_Aux ι n :=
  (Function.update z.1 i v, z.2)

/-- The seeds of the block of the join `j`, with fixed values elsewhere. -/
def prefix_bl (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i) (j : ℕ) (e : ∀ i, Ωs i) : ∀ i, Ωs i := by
  classical exact fun i => if prefix_blk nd j i then e i else e₀ i

/-- The seeds of the first `j` blocks as functions of the auxiliary point; fixed values later. -/
def prefix_em (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i)
    (G : ℕ → Prefix_Aux ι n × ℝ → ∀ i, Ωs i) : ℕ → Prefix_Aux ι n → ∀ i, Ωs i
  | 0, _ => e₀
  | j + 1, u => by
    classical exact fun i =>
      if prefix_blk nd j i then G j (prefix_tr nd j u, u.1 (nd j)) i else prefix_em nd e₀ G j u i

/-- The auxiliary variables of the first `j` joins as functions of the seeds, the additional seeds
and the draws. -/
def prefix_ret (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i)
    (S : ℕ → Prefix_Aux ι n × (∀ i, Ωs i) × ℝ → ℝ) :
    ℕ → GridSpace ι n (extS Ωs) → Prefix_Aux ι n
  | 0, ω => (0, ω.2)
  | j + 1, ω => prefix_upd (prefix_ret nd e₀ S j ω) (nd j)
      (S j (prefix_ret nd e₀ S j ω, prefix_bl nd e₀ j fun i => (ω.1 i).1, (ω.1 (nd j)).2))

/-- The section of the test at the variable of the join `j` has positive mass. -/
def prefix_acc (nd : ℕ → Fin (n + 1)) (t : ℕ → Set (Prefix_Aux ι n)) (j : ℕ)
    (z : Prefix_Aux ι n) : Prop :=
  gaussianReal 0 1 {v | prefix_upd z (nd j) v ∈ t j} ≠ 0

section Point

variable {nd : ℕ → Fin (n + 1)} {N : ℕ} {e₀ : ∀ i, Ωs i}
  {G : ℕ → Prefix_Aux ι n × ℝ → ∀ i, Ωs i} {S : ℕ → Prefix_Aux ι n × (∀ i, Ωs i) × ℝ → ℝ}

/-- Replacing the same seed keeps the agreement in the past. -/
private theorem prefix_upd_agr {k : ℕ} {z z' : Prefix_Aux ι n} (h : Prefix_Agr k z z')
    (i : Fin (n + 1)) (v : ℝ) : Prefix_Agr k (prefix_upd z i v) (prefix_upd z' i v) := by
  refine ⟨fun i' hi' => ?_, h.2⟩
  by_cases hi : i' = i
  · subst hi
    simp [prefix_upd]
  · simp [prefix_upd, hi, h.1 i' hi']

/-- The seed of a later join is not among the earlier ones. -/
private theorem prefix_tr_upd (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j) {j' j : ℕ}
    (h : j' ≤ j) (hj : j ≤ N) (z : Prefix_Aux ι n) (v : ℝ) :
    prefix_tr nd j' (prefix_upd z (nd j) v) = prefix_tr nd j' z := by
  classical
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : ∃ j'' < j', nd j'' = i
  · have hne : i ≠ nd j := by
      obtain ⟨j'', hj'', rfl⟩ := hi
      exact (hnd _ _ (hj''.trans_le h) hj).ne
    simp [prefix_tr, prefix_upd, hne]
  · simp only [prefix_tr, hi, ite_false]

/-- One more join. -/
private theorem prefix_tr_succ (nd : ℕ → Fin (n + 1)) (j : ℕ) (u : Prefix_Aux ι n) :
    prefix_tr nd (j + 1) u = prefix_upd (prefix_tr nd j u) (nd j) (u.1 (nd j)) := by
  classical
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i = nd j
  · subst hi
    have h1 : ∃ j' < j + 1, nd j' = nd j := ⟨j, Nat.lt_succ_self j, rfl⟩
    simp only [prefix_tr, prefix_upd, h1, ite_true, Function.update_self]
  · have h1 : (∃ j' < j + 1, nd j' = i) ↔ ∃ j' < j, nd j' = i := by
      refine ⟨fun ⟨j', h, h'⟩ => ⟨j', ?_, h'⟩, fun ⟨j', h, h'⟩ => ⟨j', by omega, h'⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h2 | h2
      · exact h2
      · exact absurd (h2 ▸ h'.symm) hi
    simp only [prefix_tr, prefix_upd, h1, Function.update_of_ne hi]

/-- The later joins are not in the past of the join `j`. -/
private theorem prefix_tr_agr (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j) {j m : ℕ}
    (h : j < m) (hm : m ≤ N + 1) (u : Prefix_Aux ι n) :
    Prefix_Agr (nd j) (prefix_tr nd (j + 1) u) (prefix_tr nd m u) := by
  classical
  refine ⟨fun i hi => ?_, fun _ _ => rfl⟩
  have h1 : (∃ j' < j + 1, nd j' = i) ↔ ∃ j' < m, nd j' = i := by
    refine ⟨fun ⟨j', h, h'⟩ => ⟨j', by omega, h'⟩, fun ⟨j', h2, h'⟩ => ⟨j', ?_, h'⟩⟩
    by_contra h3
    have h4 := hnd j j' (by omega) (by omega)
    rw [h'] at h4
    exact absurd hi (not_le.2 h4)
  simp only [prefix_tr, h1]

/-- The draws are unchanged. -/
private theorem prefix_ret_snd (j : ℕ) (ω : GridSpace ι n (extS Ωs)) :
    (prefix_ret nd e₀ S j ω).2 = ω.2 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

/-- Only the seeds at the joins are set. -/
private theorem prefix_ret_zero {j : ℕ} (ω : GridSpace ι n (extS Ωs)) {i : Fin (n + 1)}
    (h : ∀ j' < j, nd j' ≠ i) : (prefix_ret nd e₀ S j ω).1 i = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : i ≠ nd j := (h j (Nat.lt_succ_self j)).symm
    simp only [prefix_ret, prefix_upd, Function.update_of_ne h1]
    exact ih fun j' hj' => h j' (by omega)

/-- The earlier variables are kept. -/
private theorem prefix_tr_ret (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j) {j' j : ℕ}
    (h : j' ≤ j) (hj : j ≤ N + 1) (ω : GridSpace ι n (extS Ωs)) :
    prefix_tr nd j' (prefix_ret nd e₀ S j ω) = prefix_ret nd e₀ S j' ω := by
  classical
  have hself : ∀ j, prefix_tr nd j (prefix_ret nd e₀ S j ω) = prefix_ret nd e₀ S j ω := by
    intro j
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases hi : ∃ j' < j, nd j' = i
    · simp only [prefix_tr, hi, ite_true]
    · simp only [prefix_tr, hi, ite_false]
      push Not at hi
      exact (prefix_ret_zero ω hi).symm
  induction j with
  | zero =>
    obtain rfl : j' = 0 := by omega
    exact hself 0
  | succ j ih =>
    rcases Nat.lt_or_ge j j' with h1 | h1
    · obtain rfl : j' = j + 1 := by omega
      exact hself _
    · rw [← ih h1 (by omega)]
      exact prefix_tr_upd hnd h1 (by omega) _ _

/-- The variable of the join `j`. -/
private theorem prefix_ret_last (j : ℕ) (ω : GridSpace ι n (extS Ωs)) :
    (prefix_ret nd e₀ S (j + 1) ω).1 (nd j) = S j (prefix_ret nd e₀ S j ω,
      prefix_bl nd e₀ j fun i => (ω.1 i).1, (ω.1 (nd j)).2) := by
  simp [prefix_ret, prefix_upd]

/-- The variables of the first joins read the past of these joins. -/
private theorem prefix_ret_congr
    (hS : ∀ j z z', Prefix_Agr (nd j) z z' → ∀ q, S j (z, q) = S j (z', q)) {j : ℕ}
    {ω ω' : GridSpace ι n (extS Ωs)} (h : ∀ j' < j, Prefix_Agr (nd j') ω ω') :
    (prefix_ret nd e₀ S j ω).1 = (prefix_ret nd e₀ S j ω').1 := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := ih fun j' hj' => h j' (by omega)
    have h2 := h j (Nat.lt_succ_self j)
    have h3 : Prefix_Agr (nd j) (prefix_ret nd e₀ S j ω) (prefix_ret nd e₀ S j ω') := by
      refine ⟨fun i _ => congrFun h1 i, fun i hi => ?_⟩
      rw [prefix_ret_snd, prefix_ret_snd]
      exact h2.2 i hi
    have h4 : (prefix_bl nd e₀ j fun i => (ω.1 i).1) = prefix_bl nd e₀ j fun i => (ω'.1 i).1 := by
      funext i
      by_cases hi : prefix_blk nd j i
      · simp only [prefix_bl, hi, ite_true]
        rw [h2.1 i hi.1]
      · simp only [prefix_bl, hi, ite_false]
    simp only [prefix_ret, prefix_upd]
    rw [hS j _ _ h3, h1, h4, h2.1 (nd j) le_rfl]

/-- The constructed seeds up to the join `j'` read the past of that join. -/
private theorem prefix_em_agr (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j)
    (hG : ∀ j z z', Prefix_Agr (nd j) z z' → ∀ v, G j (z, v) = G j (z', v)) {j j' : ℕ}
    (hj' : j' ≤ N) {u u' : Prefix_Aux ι n} (h : Prefix_Agr (nd j') u u') {i : Fin (n + 1)}
    (hi : i ≤ nd j') : prefix_em nd e₀ G j u i = prefix_em nd e₀ G j u' i := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hb : prefix_blk nd j i
    · have hle : nd j ≤ nd j' := by
        by_contra h1
        have h2 : j' < j := by
          by_contra h3
          rcases Nat.lt_or_ge j j' with h4 | h4
          · exact h1 (hnd _ _ h4 hj').le
          · obtain rfl : j = j' := by omega
            exact h1 le_rfl
        exact absurd (hb.2 j' h2) (not_lt.2 hi)
      have h3 : Prefix_Agr (nd j) (prefix_tr nd j u) (prefix_tr nd j u') := by
        refine ⟨fun i' hi' => ?_, fun i' hi' => h.2 i' (hi'.trans_le hle)⟩
        simp only [prefix_tr]
        rw [h.1 i' (hi'.trans hle)]
      simp only [prefix_em, hb, ite_true]
      rw [hG j _ _ h3, h.1 (nd j) hle]
    · simp only [prefix_em, hb, ite_false]
      exact ih

/-- After the constructed blocks the seeds have the fixed values. -/
private theorem prefix_em_late {j : ℕ} (u : Prefix_Aux ι n) {i : Fin (n + 1)}
    (h : ∀ j' < j, nd j' < i) : prefix_em nd e₀ G j u i = e₀ i := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    have hb : ¬prefix_blk nd j i := fun hb => absurd (h j (Nat.lt_succ_self j)) (not_lt.2 hb.1)
    simp only [prefix_em, hb, ite_false]
    exact ih fun j' hj' => h j' (by omega)

/-- Later stages do not change the constructed seeds. -/
private theorem prefix_em_stable {j j' : ℕ} (h : j' < j) (u : Prefix_Aux ι n) {i : Fin (n + 1)}
    (hi : i ≤ nd j') : prefix_em nd e₀ G j u i = prefix_em nd e₀ G (j' + 1) u i := by
  classical
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge j' j with h1 | h1
    · have hb : ¬prefix_blk nd j i := fun hb => absurd (hb.2 j' h1) (not_lt.2 hi)
      rw [← ih h1]
      simp only [prefix_em, hb, ite_false]
    · obtain rfl : j' = j := by omega
      rfl

end Point

section Prob

variable [Fintype ι] [∀ k, MeasurableSpace (Ωs k)] {nd : ℕ → Fin (n + 1)} {N : ℕ}
  {e₀ : ∀ i, Ωs i} {G : ℕ → Prefix_Aux ι n × ℝ → ∀ i, Ωs i}
  {S : ℕ → Prefix_Aux ι n × (∀ i, Ωs i) × ℝ → ℝ} {t : ℕ → Set (Prefix_Aux ι n)}

omit [Fintype ι] in
/-- The seeds of the first joins are a measurable function. -/
private theorem prefix_tr_meas (nd : ℕ → Fin (n + 1)) (j : ℕ) :
    Measurable (prefix_tr (ι := ι) nd j) := by
  classical
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) measurable_snd
  by_cases hi : ∃ j' < j, nd j' = i
  · simp only [hi, ite_true]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [hi, ite_false]
    exact measurable_const

omit [Fintype ι] in
/-- The replacement of a seed is measurable. -/
private theorem prefix_upd_meas (i : Fin (n + 1)) :
    Measurable fun p : Prefix_Aux ι n × ℝ => prefix_upd p.1 i p.2 := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i' => ?_) (measurable_snd.comp measurable_fst)
  by_cases hi : i' = i
  · subst hi
    simp only [Function.update_self]
    exact measurable_snd
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i').comp (measurable_fst.comp measurable_fst)

/-- The seeds of one block are a measurable function. -/
private theorem prefix_bl_meas (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i) (j : ℕ) :
    Measurable (prefix_bl nd e₀ j) := by
  classical
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : prefix_blk nd j i
  · simp only [prefix_bl, hi, ite_true]
    exact measurable_pi_apply i
  · simp only [prefix_bl, hi, ite_false]
    exact measurable_const

omit [Fintype ι] in
/-- The constructed seeds are measurable. -/
private theorem prefix_em_meas (hG : ∀ j, Measurable (G j)) (j : ℕ) :
    Measurable (prefix_em nd e₀ G j) := by
  classical
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : prefix_blk nd j i
    · simp only [prefix_em, hi, ite_true]
      exact (measurable_pi_apply i).comp ((hG j).comp ((prefix_tr_meas nd j).prodMk
        ((measurable_pi_apply (nd j)).comp measurable_fst)))
    · simp only [prefix_em, hi, ite_false]
      exact (measurable_pi_apply i).comp ih

omit [Fintype ι] in
/-- The block and the additional seed of a stage are measurable. -/
private theorem prefix_pair_meas (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i) (j : ℕ) :
    Measurable fun e : ∀ i, extS Ωs i => (prefix_bl nd e₀ j fun i => (e i).1, (e (nd j)).2) :=
  ((prefix_bl_meas nd e₀ j).comp (measurable_pi_iff.2 fun i =>
    measurable_fst.comp (measurable_pi_apply i))).prodMk
    (measurable_snd.comp (measurable_pi_apply (nd j)))

omit [Fintype ι] in
/-- The auxiliary variables are measurable. -/
private theorem prefix_ret_meas (hS : ∀ j, Measurable (S j)) (j : ℕ) :
    Measurable (prefix_ret nd e₀ S j) := by
  induction j with
  | zero => exact measurable_const.prodMk measurable_snd
  | succ j ih =>
    exact (prefix_upd_meas (nd j)).comp (ih.prodMk ((hS j).comp
      (ih.prodMk ((prefix_pair_meas nd e₀ j).comp measurable_fst))))

omit [Fintype ι] in
/-- The points at which the section has positive mass are a measurable set. -/
private theorem prefix_acc_meas {j : ℕ} (ht : MeasurableSet (t j)) :
    MeasurableSet {z | prefix_acc nd t j z} := by
  have h1 : Measurable fun z : Prefix_Aux ι n =>
      gaussianReal 0 1 {v | prefix_upd z (nd j) v ∈ t j} :=
    measurable_measure_prodMk_left (prefix_upd_meas (nd j) ht)
  exact (h1 (measurableSet_singleton 0)).compl

/-- The auxiliary seed laws: a Gaussian variable at every join and no seed at the other nodes. -/
def prefix_auxLaw (nd : ℕ → Fin (n + 1)) (N : ℕ) (i : Fin (n + 1)) : Measure ℝ := by
  classical exact if ∃ j ≤ N, nd j = i then gaussianReal 0 1 else Measure.dirac 0

/-- The auxiliary seed laws have mass one. -/
instance prefix_auxLaw_prob (nd : ℕ → Fin (n + 1)) (N : ℕ) (i : Fin (n + 1)) :
    IsProbabilityMeasure (prefix_auxLaw nd N i) := by
  unfold prefix_auxLaw
  split_ifs <;> infer_instance

/-- The maps `g` and `s` of one stage for the test `t`. The seeds of the block are the image of the
accepted variable under `g`, and `s` returns to the variable from the seeds. -/
structure Prefix_Sel (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i) (P : ∀ k, Measure (Ωs k)) (j : ℕ)
    (t : Set (Prefix_Aux ι n)) (g : Prefix_Aux ι n × ℝ → ∀ i, Ωs i)
    (s : Prefix_Aux ι n × (∀ i, Ωs i) × ℝ → ℝ) : Prop where
  /-- The map onto the seeds is measurable. -/
  g_meas : Measurable g
  /-- The map back is measurable. -/
  s_meas : Measurable s
  /-- The map onto the seeds reads the past of the join. -/
  g_agr : ∀ z z', Prefix_Agr (nd j) z z' → ∀ v, g (z, v) = g (z', v)
  /-- The map back reads the past of the join. -/
  s_agr : ∀ z z', Prefix_Agr (nd j) z z' → ∀ q, s (z, q) = s (z', q)
  /-- The law of the variable is dominated by the Gaussian law. -/
  dom : ∀ z, (((Measure.pi P).map (prefix_bl nd e₀ j)).prod (gaussianReal 0 1)).map
    (fun q => s (z, q)) ≪ gaussianReal 0 1
  /-- The image of the variable is the seed, and the variable is accepted. -/
  ret : MeasurableSet[gridPast (nd j)] t → ∀ z,
    ∀ᵐ q ∂(((Measure.pi P).map (prefix_bl nd e₀ j)).prod (gaussianReal 0 1)),
      g (z, s (z, q)) = q.1 ∧ (gaussianReal 0 1 {v | prefix_upd z (nd j) v ∈ t} ≠ 0 →
        prefix_upd z (nd j) (s (z, q)) ∈ t)

/-- The law of the seeds of one block has mass one. -/
private theorem prefix_bl_prob (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i) (j : ℕ) :
    IsProbabilityMeasure ((Measure.pi P).map (prefix_bl nd e₀ j)) :=
  (Measure.isProbabilityMeasure_map_iff (prefix_bl_meas nd e₀ j).aemeasurable).2 inferInstance

/-- The maps of one stage exist for every test. -/
private theorem prefix_sel_exists [∀ k, StandardBorelSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i) (j : ℕ)
    (t : Set (Prefix_Aux ι n)) : ∃ g s, Prefix_Sel nd e₀ P j t g s := by
  classical
  have := prefix_bl_prob P nd e₀ j
  have : Nonempty (∀ i, Ωs i) := ⟨e₀⟩
  let A : Set (Prefix_Aux ι n × ℝ) :=
    if MeasurableSet[gridPast (nd j)] t then {p | prefix_upd p.1 (nd j) p.2 ∈ t} else ∅
  have hA : MeasurableSet A := by
    by_cases h : MeasurableSet[gridPast (nd j)] t
    · simp only [A, h, ite_true]
      exact prefix_upd_meas (nd j) (gridPast_le _ _ h)
    · simp only [A, h, ite_false]
      exact MeasurableSet.empty
  obtain ⟨g, s, hg, hs, h⟩ := prefix_stage ((Measure.pi P).map (prefix_bl nd e₀ j)) hA
  have hc : Measurable (prefix_cut (ι := ι) (Ωs := fun _ : Fin (n + 1) => ℝ) 0 (nd j)) :=
    (prefix_cut_past _ _).mono (gridPast_le _) le_rfl
  refine ⟨fun p => g (prefix_cut 0 (nd j) p.1, p.2), fun p => s (prefix_cut 0 (nd j) p.1, p.2),
    hg.comp ((hc.comp measurable_fst).prodMk measurable_snd),
    hs.comp ((hc.comp measurable_fst).prodMk measurable_snd), fun z z' hz v => ?_,
    fun z z' hz q => ?_, fun z => (h (prefix_cut 0 (nd j) z)).1, fun ht z => ?_⟩
  · simp only [prefix_cut_eq _ hz]
  · simp only [prefix_cut_eq _ hz]
  · have h1 : ∀ v, (prefix_cut 0 (nd j) z, v) ∈ A ↔ prefix_upd z (nd j) v ∈ t := fun v => by
      simp only [A, ht, ite_true, Set.mem_ofPred_eq]
      exact prefix_congr ht (prefix_upd_agr (prefix_cut_agr _ _ z) _ _)
    filter_upwards [(h (prefix_cut 0 (nd j) z)).2] with q hq
    simp only [h1] at hq
    exact hq

variable {P : ∀ k, Measure (Ωs k)} [∀ k, IsProbabilityMeasure (P k)]

/-- The variables of the earlier joins, and the seeds of the block with the additional seed, are
independent. -/
private theorem prefix_ret_indep (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j)
    (hsel : ∀ j, Prefix_Sel nd e₀ P j (t j) (G j) (S j)) {j : ℕ} (hj : j ≤ N) :
    (gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)).map (fun ω =>
      (prefix_ret nd e₀ S j ω, prefix_bl nd e₀ j fun i => (ω.1 i).1, (ω.1 (nd j)).2)) =
    ((gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)).map
      (prefix_ret nd e₀ S j)).prod
      (((Measure.pi P).map (prefix_bl nd e₀ j)).prod (gaussianReal 0 1)) := by
  classical
  have h1 := prefix_seed_indep (ι := ι) (Ωs := extS Ωs) (fun k => (P k).prod (gaussianReal 0 1))
    (fun i => ∃ j' < j, i ≤ nd j') (X := prefix_ret nd e₀ S j)
    (Y := fun e => (prefix_bl nd e₀ j fun i => (e i).1, (e (nd j)).2))
    (prefix_ret_meas (fun j => (hsel j).s_meas) j) (prefix_pair_meas nd e₀ j)
    (fun ω ω' h h' => Prod.ext (prefix_ret_congr (fun j => (hsel j).s_agr)
      fun j' hj' => ⟨fun i hi => h i ⟨j', hj', hi⟩, fun i _ => by rw [h']⟩)
      (by rw [prefix_ret_snd, prefix_ret_snd, h']))
    (fun e e' h => by
      refine Prod.ext (funext fun i => ?_) ?_
      · by_cases hi : prefix_blk nd j i
        · simp only [prefix_bl, hi, ite_true]
          rw [h i fun ⟨j', hj', h'⟩ => absurd (hi.2 j' hj') (not_lt.2 h')]
        · simp only [prefix_bl, hi, ite_false]
      · change (e (nd j)).2 = (e' (nd j)).2
        rw [h (nd j) fun ⟨j', hj', h'⟩ => absurd (hnd j' j hj' hj) (not_lt.2 h')])
  refine h1.trans ?_
  congr 1
  have hu : Measurable fun w : ∀ i, Ωs i × ℝ =>
      ((fun i => (w i).1, fun i => (w i).2) : (∀ i, Ωs i) × (Fin (n + 1) → ℝ)) := by
    fun_prop
  have h2 := prefix_unzip P (fun _ => gaussianReal 0 1)
  have h3 := measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 1) (nd j)
  have h4 : ((Measure.pi P).map (prefix_bl nd e₀ j)).prod
      ((Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).map (Function.eval (nd j))) =
      (Measure.pi fun k => (P k).prod (gaussianReal 0 1)).map
        (fun e => (prefix_bl nd e₀ j fun i => (e i).1, (e (nd j)).2)) := by
    rw [Measure.map_prod_map _ _ (prefix_bl_meas nd e₀ j) h3.measurable, ← h2,
      Measure.map_map ((prefix_bl_meas nd e₀ j).prodMap h3.measurable) hu]
    rfl
  rw [← h4, h3.map_eq]

/-- In the auxiliary space the variable of a join is independent of the earlier ones and the
draws. -/
private theorem prefix_tr_indep (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j) {j : ℕ} (hj : j ≤ N) :
    (gridMeasure (ι := ι) (prefix_auxLaw nd N)).map (fun u => (prefix_tr nd j u, u.1 (nd j))) =
    ((gridMeasure (ι := ι) (prefix_auxLaw nd N)).map (prefix_tr nd j)).prod
      (gaussianReal 0 1) := by
  classical
  refine (prefix_seed_indep (ι := ι) (prefix_auxLaw nd N) (fun i => ∃ j' < j, nd j' = i)
    (X := prefix_tr nd j) (Y := fun e => e (nd j)) (prefix_tr_meas nd j)
    (measurable_pi_apply (nd j)) (fun ω ω' h h' => Prod.ext (funext fun i => ?_) h')
    (fun e e' h => h (nd j) fun ⟨j', hj', h'⟩ => absurd (hnd j' j hj' hj) (by simp [h']))).trans ?_
  · by_cases hi : ∃ j' < j, nd j' = i
    · simp only [prefix_tr, hi, ite_true]
      exact h i hi
    · simp only [prefix_tr, hi, ite_false]
  · congr 1
    have h1 : ∃ j' ≤ N, nd j' = nd j := ⟨j, hj, rfl⟩
    refine (measurePreserving_eval (prefix_auxLaw nd N) (nd j)).map_eq.trans ?_
    simp only [prefix_auxLaw, h1, ite_true]

/-- Before the first join there are only the draws. -/
private theorem prefix_zero_law :
    (gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)).map (prefix_ret nd e₀ S 0) =
      (gridMeasure (ι := ι) (prefix_auxLaw nd N)).map (prefix_tr nd 0) := by
  have hm : Measurable fun d : (Fin n → ι → ℝ) × (ι → ℝ) => ((0, d) : Prefix_Aux ι n) :=
    measurable_const.prodMk measurable_id
  have h0 : ∀ u : Prefix_Aux ι n, prefix_tr nd 0 u = (0, u.2) := fun u =>
    Prod.ext (funext fun i => by simp [prefix_tr]) rfl
  have := prefix_std_prob ι
  have h1 : (gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)).map Prod.snd =
      prefix_drawLaw ι n := Measure.snd_prod
  have h2 : (gridMeasure (ι := ι) (prefix_auxLaw nd N)).map Prod.snd = prefix_drawLaw ι n :=
    Measure.snd_prod
  have h3 : prefix_ret nd e₀ S 0 = (fun d : (Fin n → ι → ℝ) × (ι → ℝ) =>
      ((0, d) : Prefix_Aux ι n)) ∘ Prod.snd := rfl
  have h4 : prefix_tr nd 0 = (fun d : (Fin n → ι → ℝ) × (ι → ℝ) =>
      ((0, d) : Prefix_Aux ι n)) ∘ Prod.snd := funext h0
  rw [h3, h4, ← Measure.map_map hm measurable_snd, ← Measure.map_map hm measurable_snd, h1, h2]

/-- The law of the auxiliary variables of the first joins and the draws is dominated by the
auxiliary law. -/
private theorem prefix_ret_dom (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j)
    (hsel : ∀ j, Prefix_Sel nd e₀ P j (t j) (G j) (S j)) {j : ℕ} (hj : j ≤ N + 1) :
    (gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)).map (prefix_ret nd e₀ S j) ≪
      (gridMeasure (ι := ι) (prefix_auxLaw nd N)).map (prefix_tr nd j) := by
  have := prefix_std_prob ι
  have := prefix_grid_prob (ι := ι) fun k => (P k).prod (gaussianReal 0 1)
  have := prefix_grid_prob (ι := ι) (prefix_auxLaw nd N)
  induction j with
  | zero => rw [prefix_zero_law (N := N)]
  | succ j ih =>
    have := prefix_bl_prob P nd e₀ j
    have hu := prefix_upd_meas (ι := ι) (nd j)
    have hSm := (hsel j).s_meas
    have hR := prefix_ret_meas (e₀ := e₀) (nd := nd) (fun j => (hsel j).s_meas) j
    have hs1 : Measurable fun p : Prefix_Aux ι n × (∀ i, Ωs i) × ℝ => (p.1, S j p) :=
      measurable_fst.prodMk hSm
    have e1 : prefix_ret nd e₀ S (j + 1) =
        ((fun p : Prefix_Aux ι n × ℝ => prefix_upd p.1 (nd j) p.2) ∘ fun p => (p.1, S j p)) ∘
          fun ω => (prefix_ret nd e₀ S j ω, prefix_bl nd e₀ j fun i => (ω.1 i).1,
            (ω.1 (nd j)).2) := rfl
    have e2 : prefix_tr (ι := ι) nd (j + 1) =
        (fun p : Prefix_Aux ι n × ℝ => prefix_upd p.1 (nd j) p.2) ∘
          fun u => (prefix_tr nd j u, u.1 (nd j)) := funext fun u => prefix_tr_succ nd j u
    have hT : Measurable fun ω : GridSpace ι n (extS Ωs) => (prefix_ret nd e₀ S j ω,
        prefix_bl nd e₀ j fun i => (ω.1 i).1, (ω.1 (nd j)).2) :=
      hR.prodMk ((prefix_pair_meas nd e₀ j).comp measurable_fst)
    have hT' : Measurable fun u : Prefix_Aux ι n => (prefix_tr nd j u, u.1 (nd j)) :=
      (prefix_tr_meas nd j).prodMk ((measurable_pi_apply (nd j)).comp measurable_fst)
    rw [e1, ← Measure.map_map (hu.comp hs1) hT,
      prefix_ret_indep hnd hsel (by omega), ← Measure.map_map hu hs1, e2,
      ← Measure.map_map hu hT', prefix_tr_indep hnd (by omega)]
    refine Measure.AbsolutelyContinuous.map ?_ hu
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.measure_prod_null hs] at h0
    rw [Measure.map_apply hs1 hs, Measure.measure_prod_null (hs1 hs)]
    filter_upwards [(ih (by omega)).ae_le h0] with z hz
    have h1 := (hsel j).dom z hz
    have hSz : Measurable fun q => S j (z, q) := hSm.comp measurable_prodMk_left
    rwa [Measure.map_apply hSz (measurable_prodMk_left hs)] at h1

/-- Almost surely the auxiliary point has seeds at the joins only. -/
private theorem prefix_tr_ae (nd : ℕ → Fin (n + 1)) (N : ℕ) :
    ∀ᵐ u ∂(gridMeasure (ι := ι) (prefix_auxLaw nd N)), prefix_tr nd (N + 1) u = u := by
  classical
  have := prefix_std_prob ι
  have h1 : ∀ i, (¬∃ j < N + 1, nd j = i) →
      ∀ᵐ u ∂(gridMeasure (ι := ι) (prefix_auxLaw nd N)), u.1 i = 0 := by
    intro i hi
    have h2 : (gridMeasure (ι := ι) (prefix_auxLaw nd N)).map (fun u => u.1 i) =
        Measure.dirac 0 := by
      have h3 : (gridMeasure (ι := ι) (prefix_auxLaw nd N)).map Prod.fst =
          Measure.pi (prefix_auxLaw nd N) := Measure.fst_prod
      have h4 : (fun u : Prefix_Aux ι n => u.1 i) = Function.eval i ∘ Prod.fst := rfl
      rw [h4, ← Measure.map_map (measurable_pi_apply i) measurable_fst, h3,
        (measurePreserving_eval (prefix_auxLaw nd N) i).map_eq]
      have h5 : ¬∃ j ≤ N, nd j = i := fun ⟨j, hj, h⟩ => hi ⟨j, by omega, h⟩
      simp only [prefix_auxLaw, h5, ite_false]
    have h6 : ∀ᵐ v ∂((gridMeasure (ι := ι) (prefix_auxLaw nd N)).map fun u => u.1 i), v = 0 := by
      rw [h2, ae_dirac_iff (measurableSet_singleton 0)]
    exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_fst).aemeasurable h6
  have h7 : ∀ᵐ u ∂(gridMeasure (ι := ι) (prefix_auxLaw nd N)),
      ∀ i, (¬∃ j < N + 1, nd j = i) → u.1 i = 0 := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : ∃ j < N + 1, nd j = i
    · exact Filter.Eventually.of_forall fun u h => absurd hi h
    · filter_upwards [h1 i hi] with u hu using fun _ => hu
  filter_upwards [h7] with u hu
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : ∃ j < N + 1, nd j = i
  · simp only [prefix_tr, hi, ite_true]
  · simp only [prefix_tr, hi, ite_false]
    exact (hu i hi).symm

/-- A section without mass is almost surely not accepted in the auxiliary space. -/
private theorem prefix_tr_acc (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j) {j : ℕ} (hj : j ≤ N)
    (ht : MeasurableSet (t j)) : ∀ᵐ u ∂(gridMeasure (ι := ι) (prefix_auxLaw nd N)),
      prefix_tr nd (j + 1) u ∈ t j → prefix_acc nd t j (prefix_tr nd j u) := by
  have := prefix_grid_prob (ι := ι) (prefix_auxLaw nd N)
  have hm : MeasurableSet {p : Prefix_Aux ι n × ℝ | prefix_upd p.1 (nd j) p.2 ∈ t j →
      prefix_acc nd t j p.1} := by
    have h1 : {p : Prefix_Aux ι n × ℝ | prefix_upd p.1 (nd j) p.2 ∈ t j →
        prefix_acc nd t j p.1} = {p | prefix_upd p.1 (nd j) p.2 ∈ t j}ᶜ ∪
          {p | prefix_acc nd t j p.1} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
    rw [h1]
    exact (prefix_upd_meas (nd j) ht).compl.union (measurable_fst (prefix_acc_meas ht))
  have h2 : ∀ᵐ p ∂((gridMeasure (ι := ι) (prefix_auxLaw nd N)).map fun u =>
      (prefix_tr nd j u, u.1 (nd j))), prefix_upd p.1 (nd j) p.2 ∈ t j →
        prefix_acc nd t j p.1 := by
    rw [prefix_tr_indep hnd hj, Measure.ae_prod_iff_ae_ae hm]
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases h : prefix_acc nd t j z
    · exact Filter.Eventually.of_forall fun _ _ => h
    · have h3 : gaussianReal 0 1 {v | prefix_upd z (nd j) v ∈ t j} = 0 := not_not.1 h
      have h4 : ∀ᵐ v ∂(gaussianReal 0 1), prefix_upd z (nd j) v ∉ t j := by
        rw [ae_iff]
        simpa using h3
      filter_upwards [h4] with v hv hv' using absurd hv' hv
  have h5 := ae_of_ae_map ((prefix_tr_meas nd j).prodMk
    ((measurable_pi_apply (nd j)).comp measurable_fst)).aemeasurable h2
  filter_upwards [h5] with u hu h
  rw [prefix_tr_succ] at h
  exact hu h

/-- The seeds of a block are recovered from the variable of its join, and the variable is accepted
when the section has positive mass. -/
private theorem prefix_ret_acc [∀ k, StandardBorelSpace (Ωs k)]
    (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j)
    (hsel : ∀ j, Prefix_Sel nd e₀ P j (t j) (G j) (S j)) {j : ℕ} (hj : j ≤ N)
    (ht : MeasurableSet[gridPast (nd j)] (t j)) :
    ∀ᵐ ω ∂(gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)),
      G j (prefix_ret nd e₀ S j ω, (prefix_ret nd e₀ S (j + 1) ω).1 (nd j)) =
        prefix_bl nd e₀ j (fun i => (ω.1 i).1) ∧
      (prefix_acc nd t j (prefix_ret nd e₀ S j ω) → prefix_ret nd e₀ S (j + 1) ω ∈ t j) := by
  have := prefix_grid_prob (ι := ι) fun k => (P k).prod (gaussianReal 0 1)
  have := prefix_bl_prob P nd e₀ j
  have ht' := gridPast_le _ _ ht
  have hSm := (hsel j).s_meas
  have hs1 : Measurable fun p : Prefix_Aux ι n × (∀ i, Ωs i) × ℝ => (p.1, S j p) :=
    measurable_fst.prodMk hSm
  have hm : MeasurableSet {p : Prefix_Aux ι n × (∀ i, Ωs i) × ℝ | G j (p.1, S j p) = p.2.1 ∧
      (prefix_acc nd t j p.1 → prefix_upd p.1 (nd j) (S j p) ∈ t j)} := by
    have h0 : MeasurableSet {p : Prefix_Aux ι n × (∀ i, Ωs i) × ℝ | G j (p.1, S j p) = p.2.1} :=
      measurableSet_eq_fun ((hsel j).g_meas.comp hs1) (measurable_fst.comp measurable_snd)
    have h1 : {p : Prefix_Aux ι n × (∀ i, Ωs i) × ℝ | G j (p.1, S j p) = p.2.1 ∧
        (prefix_acc nd t j p.1 → prefix_upd p.1 (nd j) (S j p) ∈ t j)} =
        {p | G j (p.1, S j p) = p.2.1} ∩ ({p | prefix_acc nd t j p.1}ᶜ ∪
          {p | prefix_upd p.1 (nd j) (S j p) ∈ t j}) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
        imp_iff_not_or]
    rw [h1]
    exact h0.inter ((measurable_fst (prefix_acc_meas ht')).compl.union
      (((prefix_upd_meas (nd j)).comp hs1) ht'))
  have h2 : ∀ᵐ p ∂((gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)).map fun ω =>
      (prefix_ret nd e₀ S j ω, prefix_bl nd e₀ j fun i => (ω.1 i).1, (ω.1 (nd j)).2)),
      G j (p.1, S j p) = p.2.1 ∧
      (prefix_acc nd t j p.1 → prefix_upd p.1 (nd j) (S j p) ∈ t j) := by
    rw [prefix_ret_indep hnd hsel hj, Measure.ae_prod_iff_ae_ae hm]
    exact Filter.Eventually.of_forall fun z => (hsel j).ret ht z
  have h5 := ae_of_ae_map ((prefix_ret_meas (e₀ := e₀) (nd := nd)
    (fun j => (hsel j).s_meas) j).prodMk
      ((prefix_pair_meas nd e₀ j).comp measurable_fst)).aemeasurable h2
  filter_upwards [h5] with ω hω
  rw [prefix_ret_last]
  exact hω

omit [Fintype ι] [∀ k, MeasurableSpace (Ωs k)] in
/-- The first variables are in the past of their join. -/
private theorem prefix_ret_agr (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j) {i m : ℕ} (h : i < m)
    (hm : m ≤ N + 1) (ω : GridSpace ι n (extS Ωs)) :
    Prefix_Agr (nd i) (prefix_ret nd e₀ S (i + 1) ω) (prefix_ret nd e₀ S m ω) := by
  have h1 := prefix_tr_agr hnd h hm (prefix_ret nd e₀ S m ω)
  rwa [prefix_tr_ret hnd h hm, prefix_tr_ret hnd le_rfl hm] at h1

/-- A bound on the integral over every event of the past is a bound almost everywhere. -/
private theorem prefix_ae_past {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {f : α → ℝ≥0∞} (hf : Measurable[m] f) (c : ℝ≥0∞)
    (h : ∀ E, MeasurableSet[m] E → ∫⁻ a in E, f a ∂μ ≤ c * μ E) : ∀ᵐ a ∂μ, f a ≤ c := by
  refine ae_of_ae_trim hm ?_
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := μ.trim hm) hf fun E hE _ => ?_
  rw [setLIntegral_trim hm hf hE, setLIntegral_const, trim_measurableSet_eq hm hE]
  exact h E hE

/-- **Rejection by the tests that do not read the seeds of their stage.** If the auxiliary run
rejects a reached history with probability at most `c` on every past event, then so does the run
that asks for a section of positive mass. -/
private theorem prefix_reject [∀ k, StandardBorelSpace (Ωs k)]
    (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j)
    (hsel : ∀ j, Prefix_Sel nd e₀ P j (t j) (G j) (S j))
    (ht : ∀ j ≤ N, MeasurableSet[gridPast (nd j)] (t j)) {j : ℕ} (hj : j < N) (c : ℝ≥0∞)
    (hc : ∀ E, MeasurableSet[gridPast (nd j)] E → gridMeasure (ι := ι) (prefix_auxLaw nd N)
      (E ∩ {u | (∀ i ≤ j, u ∈ t i) ∧ u ∉ t (j + 1)}) ≤
        c * gridMeasure (ι := ι) (prefix_auxLaw nd N) E)
    {E : Set (GridSpace ι n (extS Ωs))} (hE : MeasurableSet[gridPast (nd j)] E) :
    gridMeasure (ι := ι) (fun k => (P k).prod (gaussianReal 0 1))
      (E ∩ {ω | (∀ i ≤ j, prefix_acc nd t i (prefix_ret nd e₀ S i ω)) ∧
        ¬prefix_acc nd t (j + 1) (prefix_ret nd e₀ S (j + 1) ω)}) ≤
      c * gridMeasure (ι := ι) (fun k => (P k).prod (gaussianReal 0 1)) E := by
  classical
  have := prefix_grid_prob (ι := ι) fun k => (P k).prod (gaussianReal 0 1)
  have := prefix_grid_prob (ι := ι) (prefix_auxLaw nd N)
  have htm : ∀ i ≤ N, MeasurableSet (t i) := fun i hi => gridPast_le _ _ (ht i hi)
  have hR := prefix_ret_meas (e₀ := e₀) (nd := nd) (fun j => (hsel j).s_meas) (j + 1)
  have hT := prefix_tr_meas (ι := ι) nd (j + 1)
  -- the bad points: reached, with a section without mass
  let B : Set (Prefix_Aux ι n) := {z | (∀ i ≤ j, z ∈ t i) ∧ ¬prefix_acc nd t (j + 1) z}
  have hB : MeasurableSet B := by
    have h1 : B = (⋂ i ∈ Set.Iic j, t i) ∩ {z | prefix_acc nd t (j + 1) z}ᶜ := by
      ext z
      simp [B]
    rw [h1]
    exact (MeasurableSet.biInter (Set.to_countable _) fun i hi =>
      htm i ((Set.mem_Iic.1 hi).trans hj.le)).inter (prefix_acc_meas (htm _ hj)).compl
  let f : Prefix_Aux ι n → ℝ≥0∞ := fun z =>
    prefix_drawLaw ι n {d | (z.1, prefix_mix (nd j) z.2 d) ∈ B}
  have hf : Measurable f := (prefix_past_inter (prefix_auxLaw nd N) (k := nd j)
    (@MeasurableSet.empty _ (gridPast (nd j))) hB).1
  -- the bound in the auxiliary space
  have h1 : ∀ᵐ u ∂(gridMeasure (ι := ι) (prefix_auxLaw nd N)),
      f (prefix_tr nd (j + 1) u) ≤ c := by
    have hF : Measurable[gridPast (nd j)] fun u => f (prefix_tr (ι := ι) nd (j + 1) u) := by
      refine prefix_fun_of 0 (hf.comp hT) fun u u' h => ?_
      have h2 : (prefix_tr nd (j + 1) u).1 = (prefix_tr nd (j + 1) u').1 := by
        funext i
        by_cases hi : ∃ j' < j + 1, nd j' = i
        · simp only [prefix_tr, hi, ite_true]
          obtain ⟨j', hj', rfl⟩ := hi
          refine h.1 _ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h3 | h3
          · exact Fin.le_def.1 (hnd _ _ h3 hj.le).le
          · rw [h3]
        · simp only [prefix_tr, hi, ite_false]
      have h3 : ∀ d, prefix_mix (nd j) (prefix_tr nd (j + 1) u).2 d =
          prefix_mix (nd j) (prefix_tr nd (j + 1) u').2 d := fun d => by
        refine Prod.ext (funext fun i => ?_) rfl
        by_cases hi : (i : ℕ) < nd j
        · simp only [prefix_mix, hi, ite_true]
          exact h.2 i hi
        · simp only [prefix_mix, hi, ite_false]
      simp only [f, h2, h3]
    refine prefix_ae_past (m := gridPast (nd j)) (gridPast_le (nd j)) hF c fun E₀ hE₀ => ?_
    · have h2 := (prefix_past_inter (prefix_auxLaw nd N) hE₀ (hT hB)).2
      have h3 : ∀ (u : Prefix_Aux ι n) (d : (Fin n → ι → ℝ) × (ι → ℝ)),
          prefix_tr nd (j + 1) (u.1, prefix_mix (nd j) u.2 d) =
            ((prefix_tr nd (j + 1) u).1, prefix_mix (nd j) (prefix_tr nd (j + 1) u).2 d) :=
        fun u d => rfl
      simp only [Set.mem_preimage, h3] at h2
      refine (le_of_eq h2.symm).trans (le_trans (measure_mono_ae ?_) (hc E₀ hE₀))
      filter_upwards [prefix_tr_ae (ι := ι) nd N,
        prefix_tr_acc (ι := ι) hnd (Nat.succ_le_of_lt hj) (htm (j + 1) hj)] with u hu1 hu2 hu3
      refine ⟨hu3.1, fun i hi => ?_, fun h => hu3.2.2 (hu2 ?_)⟩
      · have h4 := prefix_tr_agr hnd (show i < j + 1 by omega) (by omega) u
        have h5 := prefix_tr_agr hnd (show i < N + 1 by omega) le_rfl u
        rw [hu1] at h5
        exact (prefix_congr (ht i (by omega)) h5).1
          ((prefix_congr (ht i (by omega)) h4).2 (hu3.2.1 i hi))
      · have h5 := prefix_tr_agr hnd (show j + 1 < N + 1 by omega) le_rfl u
        rw [hu1] at h5
        exact (prefix_congr (ht (j + 1) hj) h5).2 h
  -- the same bound along the auxiliary variables of the run
  have h2 : ∀ᵐ ω ∂(gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)),
      f (prefix_ret nd e₀ S (j + 1) ω) ≤ c := by
    have h3 : ∀ᵐ z ∂((gridMeasure (ι := ι) (prefix_auxLaw nd N)).map
        (prefix_tr nd (j + 1))), f z ≤ c :=
      (ae_map_iff hT.aemeasurable (measurableSet_le hf measurable_const)).2 h1
    exact ae_of_ae_map hR.aemeasurable ((prefix_ret_dom hnd hsel (by omega)).ae_le h3)
  have h3 := (prefix_past_inter (fun k => (P k).prod (gaussianReal 0 1)) hE (hR hB)).2
  have h4 : ∀ (ω : GridSpace ι n (extS Ωs)) (d : (Fin n → ι → ℝ) × (ι → ℝ)),
      prefix_ret nd e₀ S (j + 1) (ω.1, prefix_mix (nd j) ω.2 d) =
        ((prefix_ret nd e₀ S (j + 1) ω).1,
          prefix_mix (nd j) (prefix_ret nd e₀ S (j + 1) ω).2 d) := fun ω d => by
    refine Prod.ext (prefix_ret_congr (fun j => (hsel j).s_agr) fun j' hj' =>
      ⟨fun _ _ => rfl, fun i hi => ?_⟩) (by rw [prefix_ret_snd, prefix_ret_snd])
    have h5 : (i : ℕ) < nd j := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h6 | h6
      · exact hi.trans (Fin.lt_def.1 (hnd _ _ h6 hj.le))
      · rwa [h6] at hi
    simp [prefix_mix, h5]
  simp only [Set.mem_preimage, h4] at h3
  calc _ ≤ gridMeasure (ι := ι) (fun k => (P k).prod (gaussianReal 0 1))
        (E ∩ prefix_ret nd e₀ S (j + 1) ⁻¹' B) := by
        refine measure_mono_ae ?_
        have h5 : ∀ᵐ ω ∂(gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)), ∀ i ≤ j,
            prefix_acc nd t i (prefix_ret nd e₀ S i ω) → prefix_ret nd e₀ S (i + 1) ω ∈ t i := by
          refine ae_all_iff.2 fun i => ?_
          by_cases hi : i ≤ j
          · filter_upwards [prefix_ret_acc hnd hsel (show i ≤ N by omega) (ht i (by omega))]
              with ω hω _ using hω.2
          · exact Filter.Eventually.of_forall fun ω h => absurd h hi
        filter_upwards [h5] with ω hω hω'
        refine ⟨hω'.1, fun i hi => ?_, hω'.2.2⟩
        exact (prefix_congr (ht i (by omega)) (prefix_ret_agr hnd (by omega) (by omega) ω)).1
          (hω i hi (hω'.2.1 i hi))
    _ = ∫⁻ ω in E, f (prefix_ret nd e₀ S (j + 1) ω)
        ∂(gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)) := h3
    _ ≤ ∫⁻ _ in E, c ∂(gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)) :=
        lintegral_mono_ae (ae_restrict_of_ae h2)
    _ = _ := setLIntegral_const _ _

/-- The start event keeps its mass when it is replaced by the draws with a section of positive
mass. -/
private theorem prefix_start (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j)
    (hS : ∀ j, Measurable (S j)) (ht : MeasurableSet[gridPast (nd 0)] (t 0)) :
    gridMeasure (ι := ι) (prefix_auxLaw nd N) (t 0) ≤
      gridMeasure (ι := ι) (fun k => (P k).prod (gaussianReal 0 1))
        {ω | prefix_acc nd t 0 (prefix_ret nd e₀ S 0 ω)} := by
  have ht' := gridPast_le _ _ ht
  have h1 : gridMeasure (ι := ι) (fun k => (P k).prod (gaussianReal 0 1))
      {ω | prefix_acc nd t 0 (prefix_ret nd e₀ S 0 ω)} =
      gridMeasure (ι := ι) (prefix_auxLaw nd N) {u | prefix_acc nd t 0 (prefix_tr nd 0 u)} := by
    have h2 := prefix_acc_meas (nd := nd) ht'
    have h3 := congrArg (fun μ => μ {z | prefix_acc nd t 0 z})
      (prefix_zero_law (ι := ι) (P := P) (nd := nd) (N := N) (e₀ := e₀) (S := S))
    simp only [Measure.map_apply (prefix_ret_meas hS 0) h2,
      Measure.map_apply (prefix_tr_meas nd 0) h2] at h3
    exact h3
  rw [h1]
  refine measure_mono_ae ?_
  filter_upwards [prefix_tr_ae (ι := ι) nd N, prefix_tr_acc (ι := ι) hnd (Nat.zero_le N) ht']
    with u hu1 hu2 hu3
  have h5 := prefix_tr_agr hnd (show 0 < N + 1 by omega) le_rfl u
  rw [hu1] at h5
  exact hu2 ((prefix_congr ht h5).2 hu3)

/-- On a reached history the auxiliary point is reached, and the constructed seeds up to the last
join are the original ones. -/
private theorem prefix_final [∀ k, StandardBorelSpace (Ωs k)]
    (hnd : ∀ i j, i < j → j ≤ N → nd i < nd j)
    (hsel : ∀ j, Prefix_Sel nd e₀ P j (t j) (G j) (S j))
    (ht : ∀ j ≤ N, MeasurableSet[gridPast (nd j)] (t j)) :
    ∀ᵐ ω ∂(gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)),
      (∀ i ≤ N, prefix_acc nd t i (prefix_ret nd e₀ S i ω) →
        prefix_ret nd e₀ S (N + 1) ω ∈ t i) ∧
      ∀ i ≤ nd N, prefix_em nd e₀ G (N + 1) (prefix_ret nd e₀ S (N + 1) ω) i = (ω.1 i).1 := by
  classical
  have h5 : ∀ᵐ ω ∂(gridMeasure (ι := ι) fun k => (P k).prod (gaussianReal 0 1)), ∀ j ≤ N,
      G j (prefix_ret nd e₀ S j ω, (prefix_ret nd e₀ S (j + 1) ω).1 (nd j)) =
        prefix_bl nd e₀ j (fun i => (ω.1 i).1) ∧
      (prefix_acc nd t j (prefix_ret nd e₀ S j ω) → prefix_ret nd e₀ S (j + 1) ω ∈ t j) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : i ≤ N
    · filter_upwards [prefix_ret_acc hnd hsel hi (ht i hi)] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hi
  filter_upwards [h5] with ω hω
  refine ⟨fun i hi h => (prefix_congr (ht i hi)
    (prefix_ret_agr hnd (show i < N + 1 by omega) le_rfl ω)).1 ((hω i hi).2 h), fun i hi => ?_⟩
  have hex : ∃ j, i ≤ nd j := ⟨N, hi⟩
  have hj1 := Nat.find_spec hex
  have hj2 : Nat.find hex ≤ N := Nat.find_min' hex hi
  have hj3 : ∀ j' < Nat.find hex, nd j' < i := fun j' hj' => not_le.1 (Nat.find_min hex hj')
  generalize Nat.find hex = j at hj1 hj2 hj3
  have hb : prefix_blk nd j i := ⟨hj1, hj3⟩
  rw [prefix_em_stable (show j < N + 1 by omega) _ hj1]
  simp only [prefix_em, hb, ite_true]
  rw [prefix_tr_ret hnd (by omega) le_rfl,
    ← (prefix_ret_agr hnd (show j < N + 1 by omega) le_rfl ω).1 (nd j) le_rfl, (hω j hj2).1]
  simp only [prefix_bl, hb, ite_true]

end Prob

end Stages

/-! ### The run with tests that do not read the seeds of their stage -/

section Run

variable {l : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} {κ : Type}

/-- The corrections read at seeds that are functions of the auxiliary point. -/
def prefix_pull (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (e : Prefix_Aux (Site l) n → ∀ i, Ωs i) : StageCorr' l (Prefix_Aux (Site l) n) κ :=
  ⟨c.cell, fun j u => c.V j (e u, u.2), fun j u => c.Φ j (e u, u.2)⟩

/-- The seeds of the first `j` blocks for tests that are chosen from the seeds of the earlier
blocks. -/
def prefix_seed {ι : Type} (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i)
    (g : ℕ → Set (Prefix_Aux ι n) → Prefix_Aux ι n × ℝ → ∀ i, Ωs i)
    (T : ℕ → (Prefix_Aux ι n → ∀ i, Ωs i) → Set (Prefix_Aux ι n)) :
    ℕ → Prefix_Aux ι n → ∀ i, Ωs i
  | 0 => fun _ => e₀
  | j + 1 => fun u => by
    classical exact fun i =>
      if prefix_blk nd j i then g j (T j (prefix_seed nd e₀ g T j)) (prefix_tr nd j u, u.1 (nd j)) i
      else prefix_seed nd e₀ g T j u i

/-- The recursion of the seeds and the tests, read with the tests fixed. -/
private theorem prefix_seed_eq {ι : Type} (nd : ℕ → Fin (n + 1)) (e₀ : ∀ i, Ωs i)
    (g : ℕ → Set (Prefix_Aux ι n) → Prefix_Aux ι n × ℝ → ∀ i, Ωs i)
    (T : ℕ → (Prefix_Aux ι n → ∀ i, Ωs i) → Set (Prefix_Aux ι n)) (j : ℕ) :
    prefix_seed nd e₀ g T j =
      prefix_em nd e₀ (fun j => g j (T j (prefix_seed nd e₀ g T j))) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext u i
    simp only [prefix_seed, prefix_em]
    rw [← ih]

/-- The tests of a run, with the start event first. -/
def prefix_tests {Ω : Type} (S₀ : Set Ω) (T₀ : StageCorr' l Ω κ → ℕ → Set Ω) :
    ℕ → StageCorr' l Ω κ → Set Ω
  | 0, _ => S₀
  | j + 1, c => T₀ c j

/-- A history is reached when the start event and the earlier tests hold. -/
private theorem prefix_reached {Ω : Type*} (S₀ : Set Ω) (T₀ : ℕ → Set Ω) (j : ℕ) (ω : Ω) :
    ω ∈ stageReached S₀ T₀ j ↔ ω ∈ S₀ ∧ ∀ i < j, ω ∈ T₀ i := by
  induction j with
  | zero => simp [stageReached]
  | succ j ih =>
    simp only [stageReached, Set.mem_inter_iff, ih, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun i hi => hi.elim (h2 i) fun h => h ▸ h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun i hi => h2 i (Or.inl hi)⟩, h2 j (Or.inr rfl)⟩

/-- Positive mass of a section depends on the past of the join only. -/
private theorem prefix_acc_congr {ι : Type} [Fintype ι] {nd : ℕ → Fin (n + 1)}
    {t : ℕ → Set (Prefix_Aux ι n)} {j : ℕ} (ht : MeasurableSet[gridPast (nd j)] (t j))
    {z z' : Prefix_Aux ι n} (h : Prefix_Agr (nd j) z z') :
    prefix_acc nd t j z ↔ prefix_acc nd t j z' := by
  unfold prefix_acc
  have h1 : {v | prefix_upd z (nd j) v ∈ t j} = {v | prefix_upd z' (nd j) v ∈ t j} :=
    Set.ext fun v => prefix_congr ht (prefix_upd_agr h _ v)
  rw [h1]

variable [∀ k, MeasurableSpace (Ωs k)]

/-- Corrections read at seeds that are causal functions of the auxiliary point stay in the class. -/
private theorem prefix_pull_class {F : Fr n} {Cc : ℝ}
    {c : StageCorr' l (GridSpace (Site l) n Ωs) κ} (hc : InClass F Cc c)
    {e : Prefix_Aux (Site l) n → ∀ i, Ωs i} (he : Measurable e)
    (hcau : ∀ (j : ℕ) (u u' : Prefix_Aux (Site l) n), Prefix_Agr (F.k j) u u' →
      ∀ i : Fin (n + 1), (i : ℕ) ≤ F.k j → e u i = e u' i) : InClass F Cc (prefix_pull c e) := by
  have hm : Measurable fun u : Prefix_Aux (Site l) n => ((e u, u.2) : GridSpace (Site l) n Ωs) :=
    he.prodMk measurable_snd
  have ha : ∀ (j : ℕ) (u u' : Prefix_Aux (Site l) n), Prefix_Agr (F.k j) u u' →
      Prefix_Agr (F.k j) ((e u, u.2) : GridSpace (Site l) n Ωs) (e u', u'.2) :=
    fun j u u' h => ⟨hcau j u u' h, h.2⟩
  refine ⟨fun j i => ?_, fun j i => ?_, fun j u hj => hc.2.2.1 j (e u, u.2) hj,
    fun j u hj => hc.2.2.2 j (e u, u.2) hj⟩
  · exact prefix_fun_of 0 (((hc.1 j i).mono (gridPast_le _) le_rfl).comp hm)
      fun u u' h => prefix_fun_congr (hc.1 j i) (ha j u u' h)
  · exact prefix_fun_of 0 (((hc.2.1 j i).mono (gridPast_le _) le_rfl).comp hm)
      fun u u' h => prefix_fun_congr (hc.2.1 j i) (ha j u u' h)

end Run

/-- Tests that do not read the external data of their own stage. The external datum `e_j` of a
join is written as `g(past, draws, x_j)` with `x_j` uniform and `g` chosen after the tests, onto
the external space from the accepted set of `x_j`. -/
theorem fresh_run {l : ℕ} [NeZero l] (F : Fr n) {cY : ℝ} (hF : F.OK cY) {Cc r : ℝ} (hr : r < 1)
    {W : HistProp l n} (h : LocalRun l F Cc r W) : FreshRun l F Cc r W := by
  classical
  intro Ωs _ _ P _ κ _ _ μ
  have hkm : StrictMono F.k := hF.2.2.2.2.1
  have hkn : F.k F.N ≤ n := hF.2.2.2.2.2.1
  -- the nodes of the joins
  let nd : ℕ → Fin (n + 1) := fun j => ⟨min (F.k j) n, by omega⟩
  have hk : ∀ j ≤ F.N, (nd j : ℕ) = F.k j := fun j hj =>
    min_eq_left ((hkm.monotone hj).trans hkn)
  have hnd : ∀ i j, i < j → j ≤ F.N → nd i < nd j := fun i j hij hj => by
    rw [Fin.lt_def, hk i (by omega), hk j hj]
    exact hkm hij
  have e₀ : ∀ i, Ωs i := fun i => Classical.choice (P i).nonempty_of_neZero
  -- the auxiliary run
  obtain ⟨S₀, T₀, hT₀, hS₀m, hS₀, hrun⟩ := h (fun _ => ℝ) (prefix_auxLaw nd F.N) κ
  choose g s hsel using fun j t => prefix_sel_exists (ι := Site l) P nd e₀ j t
  let Cor := StageCorr' l (GridSpace (Site l) n Ωs) κ
  let sd : Cor → ℕ → Prefix_Aux (Site l) n → ∀ i, Ωs i := fun c =>
    prefix_seed nd e₀ g fun j e => prefix_tests S₀ T₀ j (prefix_pull c e)
  let t : Cor → ℕ → Set (Prefix_Aux (Site l) n) := fun c j =>
    prefix_tests S₀ T₀ j (prefix_pull c (sd c j))
  let G : Cor → ℕ → Prefix_Aux (Site l) n × ℝ → ∀ i, Ωs i := fun c j => g j (t c j)
  let S : Cor → ℕ → Prefix_Aux (Site l) n × (∀ i, Ωs i) × ℝ → ℝ := fun c j => s j (t c j)
  have hsd : ∀ c j, sd c j = prefix_em nd e₀ (G c) j := fun c j => prefix_seed_eq nd e₀ g _ j
  have hSel : ∀ c j, Prefix_Sel nd e₀ P j (t c j) (G c j) (S c j) := fun c j => hsel j (t c j)
  let X : Cor → ℕ → GridSpace (Site l) n (extS Ωs) → Prefix_Aux (Site l) n := fun c =>
    prefix_ret nd e₀ (S c)
  -- causal seed maps
  have hcau : ∀ e : Prefix_Aux (Site l) n → ∀ i, Ωs i,
      (∀ j ≤ F.N, ∀ u u', Prefix_Agr (nd j) u u' → ∀ i ≤ nd j, e u i = e u' i) →
      (∀ i, nd F.N < i → ∀ u u', e u i = e u' i) →
      ∀ (j : ℕ) (u u' : Prefix_Aux (Site l) n), Prefix_Agr (F.k j) u u' →
        ∀ i : Fin (n + 1), (i : ℕ) ≤ F.k j → e u i = e u' i := by
    intro e h1 h2 j u u' hu i hi
    by_cases hj : j ≤ F.N
    · rw [← hk j hj] at hu hi
      exact h1 j hj u u' hu i (Fin.le_def.2 hi)
    · by_cases hi' : i ≤ nd F.N
      · refine h1 F.N le_rfl u u' (prefix_agr_mono ?_ hu) i hi'
        rw [hk F.N le_rfl]
        exact hkm.monotone (by omega)
      · exact h2 i (not_le.1 hi') u u'
  have hsdm : ∀ c j, Measurable (sd c j) := fun c j => by
    rw [hsd]
    exact prefix_em_meas (fun j => (hSel c j).g_meas) j
  have hsda : ∀ c j j', j' ≤ F.N → ∀ u u', Prefix_Agr (nd j') u u' → ∀ i ≤ nd j',
      sd c j u i = sd c j u' i := fun c j j' hj' u u' hu i hi => by
    rw [hsd]
    exact prefix_em_agr hnd (fun j => (hSel c j).g_agr) hj' hu hi
  have hcls : ∀ c, InClass F Cc c → ∀ j ≤ F.N + 1, InClass F Cc (prefix_pull c (sd c j)) := by
    intro c hc j hj
    refine prefix_pull_class hc (hsdm c j) (hcau _ (hsda c j) fun i hi u u' => ?_)
    have h1 : ∀ j' < j, nd j' < i := fun j' hj' => by
      rcases Nat.lt_or_ge j' F.N with h2 | h2
      · exact (hnd _ _ h2 le_rfl).trans hi
      · obtain rfl : j' = F.N := by omega
        exact hi
    rw [hsd, prefix_em_late u h1, prefix_em_late u' h1]
  have ht : ∀ c, InClass F Cc c → ∀ j ≤ F.N, MeasurableSet[gridPast (nd j)] (t c j) := by
    intro c hc j hj
    rw [hk j hj]
    cases j with
    | zero => exact hS₀m
    | succ j => exact (hrun _ (hcls c hc (j + 1) (by omega))).1 j hj
  -- the full seed map with a fixed value after the last join
  let full : Cor → (∀ i, Ωs i) → Prefix_Aux (Site l) n → ∀ i, Ωs i := fun c z u i =>
    if i ≤ nd F.N then sd c (F.N + 1) u i else z i
  have hfull : ∀ c, InClass F Cc c → ∀ z, InClass F Cc (prefix_pull c (full c z)) := by
    intro c hc z
    refine prefix_pull_class hc (measurable_pi_iff.2 fun i => ?_) (hcau _ ?_ ?_)
    · by_cases hi : i ≤ nd F.N
      · simp only [full, hi, ite_true]
        exact (measurable_pi_apply i).comp (hsdm c (F.N + 1))
      · simp only [full, hi, ite_false]
        exact measurable_const
    · intro j hj u u' hu i hi
      have h1 : full c z u i = if i ≤ nd F.N then sd c (F.N + 1) u i else z i := rfl
      have h2 : full c z u' i = if i ≤ nd F.N then sd c (F.N + 1) u' i else z i := rfl
      rw [h1, h2, hsda c _ j hj u u' hu i hi]
    · intro i hi u u'
      simp only [full, not_le.2 hi, ite_false]
  have hfullT : ∀ c, InClass F Cc c → ∀ z, ∀ i < F.N,
      T₀ (prefix_pull c (full c z)) i = t c (i + 1) := by
    intro c hc z i hi
    ext u
    have ha : ∀ j' ≤ i, Prefix_Agr (F.k j') ((full c z u, u.2) : GridSpace (Site l) n Ωs)
        (sd c (i + 1) u, u.2) := by
      intro j' hj'
      refine ⟨fun i₀ hi₀ => ?_, fun _ _ => rfl⟩
      rw [← hk j' (by omega)] at hi₀
      have h1 : i₀ ≤ nd i := by
        refine (Fin.le_def.2 hi₀).trans ?_
        rcases Nat.lt_or_ge j' i with h2 | h2
        · exact (hnd _ _ h2 hi.le).le
        · obtain rfl : j' = i := by omega
          exact le_rfl
      have h2 : i₀ ≤ nd F.N := h1.trans (hnd _ _ hi le_rfl).le
      simp only [full, h2, ite_true]
      rw [hsd, hsd]
      exact prefix_em_stable (by omega) u h1
    exact hT₀ _ _ i u fun j' hj' => ⟨rfl,
      funext fun x => prefix_fun_congr (hc.2.1 j' x) (ha j' hj'),
      funext fun x => prefix_fun_congr (hc.1 j' x) (ha j' hj')⟩
  have hreach : ∀ c, InClass F Cc c → ∀ z, ∀ j ≤ F.N, ∀ u,
      u ∈ stageReached S₀ (T₀ (prefix_pull c (full c z))) j ↔ ∀ i ≤ j, u ∈ t c i := by
    intro c hc z j hj u
    rw [prefix_reached]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => exact h1
      | succ i =>
        rw [← hfullT c hc z i (by omega)]
        exact h2 i (by omega)
    · intro h1
      refine ⟨h1 0 (Nat.zero_le _), fun i hi => ?_⟩
      rw [hfullT c hc z i (by omega)]
      exact h1 (i + 1) (by omega)
  -- the new start event and tests
  let St : Set (GridSpace (Site l) n (extS Ωs)) :=
    {ω | prefix_acc nd (fun _ => S₀) 0 ((0, ω.2) : Prefix_Aux (Site l) n)}
  let Tn : Cor → ℕ → Set (GridSpace (Site l) n (extS Ωs)) := fun c j =>
    {ω | j < F.N → prefix_acc nd (t c) (j + 1) (X c (j + 1) ω)}
  have hS₀' : MeasurableSet[gridPast (nd 0)] S₀ := by
    rw [hk 0 (Nat.zero_le _)]
    exact hS₀m
  have hStr : ∀ ω ω' : GridSpace (Site l) n (extS Ωs),
      (∀ i : Fin n, (i : ℕ) < F.k 0 → ω.2.1 i = ω'.2.1 i) → (ω ∈ St ↔ ω' ∈ St) := by
    intro ω ω' hω
    refine prefix_acc_congr (t := fun _ => S₀) hS₀' ⟨fun _ _ => rfl, fun i hi => hω i ?_⟩
    rwa [hk 0 (Nat.zero_le _)] at hi
  have hTnr : ∀ c, InClass F Cc c → ∀ j < F.N, ∀ ω ω' : GridSpace (Site l) n (extS Ωs),
      (∀ i : Fin n, (i : ℕ) < F.k (j + 1) → ω.2.1 i = ω'.2.1 i) →
      (∀ i : Fin (n + 1), (i : ℕ) ≤ F.k j → ω.1 i = ω'.1 i) → (ω ∈ Tn c j ↔ ω' ∈ Tn c j) := by
    intro c hc j hj ω ω' h1 h2
    refine forall_congr' fun _ => prefix_acc_congr (ht c hc (j + 1) hj) ⟨fun i _ => ?_, ?_⟩
    · refine congrFun (prefix_ret_congr (fun j => (hSel c j).s_agr) fun j' hj' => ?_) i
      have h3 : (nd j' : ℕ) ≤ F.k j := by
        rw [hk j' (by omega)]
        exact hkm.monotone (by omega)
      exact ⟨fun i hi => h2 i (hi.trans h3), fun i hi =>
        h1 i (hi.trans_le (h3.trans (hkm (Nat.lt_succ_self j)).le))⟩
    · intro i hi
      rw [prefix_ret_snd, prefix_ret_snd]
      rw [hk (j + 1) hj] at hi
      exact h1 i hi
  have hStm : MeasurableSet St := by
    have h1 : Measurable fun ω : GridSpace (Site l) n (extS Ωs) =>
        ((0, ω.2) : Prefix_Aux (Site l) n) := measurable_const.prodMk measurable_snd
    exact h1 (prefix_acc_meas (t := fun _ => S₀) (j := 0) (gridPast_le _ _ hS₀'))
  have hTnreach : ∀ c j, j ≤ F.N → ∀ ω, ω ∈ stageReached St (Tn c) j ↔
      ∀ i ≤ j, prefix_acc nd (t c) i (X c i ω) := by
    intro c j hj ω
    rw [prefix_reached]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => exact h1
      | succ i => exact h2 i (by omega) (by omega)
    · exact fun h1 => ⟨h1 0 (Nat.zero_le _), fun i hi _ => h1 (i + 1) (by omega)⟩
  have := prefix_grid_prob (ι := Site l) fun k => (P k).prod (gaussianReal 0 1)
  refine ⟨St, Tn, ?_, ?_, ?_, hStr, fun c hc => ⟨fun j hj => ?_, hTnr c hc, fun j hj => ?_,
    fun j hj => ?_⟩⟩
  · -- two families that agree through a join have the same tests
    intro c c' _ _ j ω hcc
    have h1 : ∀ i ≤ j + 1, sd c i = sd c' i ∧ t c i = t c' i := by
      have h2 : ∀ i ≤ j + 1, sd c i = sd c' i → t c i = t c' i := by
        intro i hi h3
        cases i with
        | zero => rfl
        | succ i =>
          ext u
          refine hT₀ _ _ i u fun j' hj' => ?_
          have h4 := hcc j' (by omega)
          refine ⟨h4.1, ?_, ?_⟩
          · change c.V j' (sd c (i + 1) u, u.2) = c'.V j' (sd c' (i + 1) u, u.2)
            rw [h3]
            exact (h4.2 _).1
          · change c.Φ j' (sd c (i + 1) u, u.2) = c'.Φ j' (sd c' (i + 1) u, u.2)
            rw [h3]
            exact (h4.2 _).2
      intro i
      induction i with
      | zero => exact fun hi => ⟨rfl, rfl⟩
      | succ i ih =>
        intro hi
        have h3 := ih (by omega)
        have h4 : sd c (i + 1) = sd c' (i + 1) := by
          rw [hsd, hsd]
          funext u i₀
          simp only [prefix_em]
          rw [← hsd, ← hsd, h3.1]
          simp only [G, h3.2]
        exact ⟨h4, h2 (i + 1) hi h4⟩
    have h2 : ∀ i ≤ j + 1, X c i ω = X c' i ω := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        have h3 := ih (by omega)
        have h4 : S c i = S c' i := by simp only [S, (h1 i (by omega)).2]
        simp only [X, prefix_ret] at h3 ⊢
        rw [h3, h4]
    change (j < F.N → prefix_acc nd (t c) (j + 1) (X c (j + 1) ω)) ↔
      (j < F.N → prefix_acc nd (t c') (j + 1) (X c' (j + 1) ω))
    simp only [prefix_acc, h2 (j + 1) le_rfl, (h1 (j + 1) le_rfl).2]
  · exact prefix_of_congr (fun i => (e₀ i, 0)) hStm fun ω ω' hω => hStr ω ω' hω.2
  · refine hS₀.trans ?_
    exact ENNReal.toReal_mono (measure_ne_top _ _) (prefix_start (P := P) (e₀ := e₀)
      (S := fun j => s j ∅) (t := fun _ => S₀) hnd (fun j => (hsel j ∅).s_meas) hS₀')
  · refine prefix_of_congr (fun i => (e₀ i, 0)) ?_ fun ω ω' hω => hTnr c hc j hj ω ω' hω.2
      fun i hi => hω.1 i (hi.trans (hkm (Nat.lt_succ_self j)).le)
    have h1 : Tn c j = X c (j + 1) ⁻¹' {z | prefix_acc nd (t c) (j + 1) z} := by
      ext ω
      simp [Tn, hj]
    rw [h1]
    exact prefix_ret_meas (fun j => (hSel c j).s_meas) (j + 1)
      (prefix_acc_meas (gridPast_le _ _ (ht c hc (j + 1) hj)))
  · intro E hE
    rw [← hk j hj.le] at hE
    have h1 := prefix_reject (P := P) hnd (hSel c) (ht c hc) hj (ENNReal.ofReal r)
      (fun E₀ hE₀ => by
        rw [hk j hj.le] at hE₀
        have h2 := (hrun _ (hfull c hc e₀)).2.1 j hj E₀ hE₀
        have h3 : stageRej S₀ (T₀ (prefix_pull c (full c e₀))) j =
            {u | (∀ i ≤ j, u ∈ t c i) ∧ u ∉ t c (j + 1)} := by
          ext u
          simp only [stageRej, Set.mem_sdiff, hreach c hc e₀ j hj.le, hfullT c hc e₀ j hj,
            Set.mem_ofPred_eq]
        rwa [h3] at h2) hE
    have h4 : stageRej St (Tn c) j = {ω | (∀ i ≤ j, prefix_acc nd (t c) i (X c i ω)) ∧
        ¬prefix_acc nd (t c) (j + 1) (X c (j + 1) ω)} := by
      ext ω
      simp only [stageRej, Set.mem_sdiff, hTnreach c j hj.le, Set.mem_ofPred_eq, Tn, hj,
        forall_true_left]
    rw [h4]
    exact h1
  · filter_upwards [prefix_final (P := P) hnd (hSel c) (ht c hc)] with ω hω hr'
    rw [hTnreach c j hj] at hr'
    have h1 := (hrun _ (hfull c hc fun i => (ω.1 i).1)).2.2 j hj (X c (F.N + 1) ω)
      ((hreach c hc _ j hj _).2 fun i hi => hω.1 i (by omega) (hr' i hi))
    have h2 : full c (fun i => (ω.1 i).1) (X c (F.N + 1) ω) = fun i => (ω.1 i).1 := by
      funext i
      by_cases hi : i ≤ nd F.N
      · simp only [full, hi, ite_true]
        rw [hsd]
        exact hω.2 i hi
      · simp only [full, hi, ite_false]
    have h3 : histOf (prefix_pull c (full c fun i => (ω.1 i).1)) (X c (F.N + 1) ω) =
        histOf c (prE ω) := by
      have h4 : (X c (F.N + 1) ω).2 = ω.2 := prefix_ret_snd _ _
      simp only [histOf, prefix_pull, h2, h4]
      rfl
    rwa [h3] at h1

end Anderson2D.Assign
