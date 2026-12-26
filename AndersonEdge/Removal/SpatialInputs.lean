module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.EntropyGen
public import Anderson2D.Profiles.SpatialInputs

/-!
# Measurability and means of the removal process

The facts on node states, conditional means and energies that §§56.2 to 56.4 use.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Measurability on the clock grid -/

/-- The entries of the state at node `k` are measurable on the grid space. -/
theorem spatialInputs_nodeS_meas (e : Removal) [e.IsRegular] {n : ℕ} (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ n => e.nodeS ω k i j :=
  e.nodeS_measurable k i j

/-- The samples with nonnegative strengths form a measurable set of the grid space. -/
theorem spatialInputs_guard_meas (e : Removal) [h : e.IsRegular] {n : ℕ} :
    MeasurableSet {ω : e.GridΩ n | ∀ x, 0 ≤ e.str ω.1 x} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x =>
    measurableSet_le measurable_const ((h.meas_str x).comp measurable_fst)

/-- The guarded node state is entrywise measurable on the grid space. -/
theorem spatialInputs_gS_meas (e : Removal) [e.IsRegular] {n : ℕ} (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ n =>
      (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 :
        Matrix (Site e.N) (Site e.N) ℂ) i j := by
  have : (fun ω : e.GridΩ n =>
      (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 :
        Matrix (Site e.N) (Site e.N) ℂ) i j) =
      fun ω => if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k i j
        else (1 : Matrix (Site e.N) (Site e.N) ℂ) i j := by
    funext ω; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite (spatialInputs_guard_meas e) (spatialInputs_nodeS_meas e k i j)
    measurable_const

/-- The guarded node state is a symmetric unitary for `0 ≤ τ ≤ 1`. -/
theorem spatialInputs_gS_unitary (e : Removal) [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {n : ℕ} (ω : e.GridΩ n) (k : ℕ) :
    (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) ∈
        unitaryGroup (Site e.N) ℂ ∧
      (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ)ᵀ =
        (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 :
          Matrix (Site e.N) (Site e.N) ℂ) := by
  split_ifs with h
  · exact e.state_unitary hτ0 hτ1 h _ _
  · exact ⟨one_mem _, Matrix.transpose_one⟩

/-- Almost every grid sample has nonnegative strengths. -/
theorem spatialInputs_guard_ae (e : Removal) [e.IsRegular] (hν : IsProbabilityMeasure e.shift)
    {n : ℕ} (gr : GridNodes n) : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ x, 0 ≤ e.str ω.1 x :=
  e.grid_str_nonneg hν gr

/-- The grid law is finite. -/
theorem spatialInputs_grid_fin (e : Removal) [e.IsRegular] (hν : IsProbabilityMeasure e.shift)
    {n : ℕ} (gr : GridNodes n) : IsFiniteMeasure (e.gridLaw hν gr) :=
  inferInstance

/-! ### The averages of the step data -/

section Averages

variable (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The centre average as an integral over the product of the grid law and the box. -/
theorem spatialInputs_cAvg_eq [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (H : ℝ × ℝ → e.GridΩ ng → ℝ)
    (hH : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) =>
      {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2}.indicator (fun p => H p.2 p.1) p)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ p, {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2}.indicator (fun p => H p.2 p.1) p
        ∂((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
  have := spatialInputs_grid_fin e hν gr
  have := si_box_fin e.N
  have : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  have : SFinite (volume.restrict (torusBox e.N)) := instSFiniteOfSigmaFinite
  unfold Removal.cAvg
  rw [integral_prod_symm _ hH]
  rfl

/-- The average of the step data of §56.2 [sub:decay-2] is the grid sum of the centre averages at
the nodes. -/
theorem spatialInputs_avg_eq [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt m : ℕ) (Bs D Z : ℝ)
    (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (U : (e.GridΩ ng × ℝ) × (ℝ × ℝ) → ℝ)
    (hU : ∀ i, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => U ((p.1, clockTime gr i), p.2))
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).avg U =
      ∑ i ∈ Finset.range jt, clockStep gr i *
        e.cAvg hν gr 𝒜 fun y ω => U ((ω, clockTime gr i), y) := by
  have hfin := spatialInputs_grid_fin e hν gr
  have hbox := si_box_fin e.N
  set μ := e.gridLaw hν gr with hμ
  set ν := volume.restrict (torusBox e.N) with hνd
  have : SFinite μ := instSFiniteOfSigmaFinite
  have : SFinite ν := instSFiniteOfSigmaFinite
  set E : Set ((e.GridΩ ng × ℝ) × (ℝ × ℝ)) := {q | q.1.1 ∈ 𝒜 q.2} with hE
  have hEm : MeasurableSet E := by
    have : E = (fun q : (e.GridΩ ng × ℝ) × (ℝ × ℝ) => (q.2, q.1.1)) ⁻¹'
        {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} := rfl
    rw [this]
    exact (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) h𝒜
  have hEi : ∀ i, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) =>
      {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2}.indicator
        (fun p => U ((p.1, clockTime gr i), p.2)) p) (μ.prod ν) := fun i => by
    refine (hU i).indicator ?_
    have : {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2} =
        (fun p : e.GridΩ ng × (ℝ × ℝ) => (p.2, p.1)) ⁻¹'
          {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} := rfl
    rw [this]
    exact measurable_swap h𝒜
  have hcomp : ∀ i (p : e.GridΩ ng × (ℝ × ℝ)), E.indicator U ((p.1, clockTime gr i), p.2) =
      {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2}.indicator
        (fun p => U ((p.1, clockTime gr i), p.2)) p := fun i p => rfl
  unfold FSData.avg
  change ((e.N : ℝ) ^ 2)⁻¹ * ∫ q in E, U q ∂((∑ i ∈ Finset.range jt,
    ENNReal.ofReal (clockStep gr i) • μ.prod (Measure.dirac (clockTime gr i))).prod ν) = _
  rw [si_sum_prod _ _ (fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top) ν,
    ← integral_indicator hEm,
    integral_finsetSum_measure]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.prod_smul_left, integral_smul_measure, si_prod_dirac,
      (si_emb (clockTime gr i)).integral_map]
    simp only [hcomp i]
    rw [spatialInputs_cAvg_eq e hν gr 𝒜 _ (hEi i),
      ENNReal.toReal_ofReal (si_step_nonneg gr i), smul_eq_mul]
    ring
  · intro i _
    rw [Measure.prod_smul_left, si_prod_dirac]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [(si_emb (clockTime gr i)).integrable_map_iff]
    exact hEi i

/-- A measurable function bounded on the offsets `[0, Z]`: integrability on the slices and the
exchange of the offset integral with the centre average. -/
theorem spatialInputs_slice [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {Z : ℝ} (hZ : 0 ≤ Z)
    (f : e.GridΩ ng × (ℝ × ℝ) → ℝ → ℝ)
    (hf : Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => f p.1 p.2) (B : ℝ)
    (hB : ∀ p z, z ∈ Set.Icc 0 Z → |f p z| ≤ B) :
    (∀ z ∈ Set.Icc 0 Z, Integrable (fun p => f p z)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) ∧
    Integrable (fun p => ∫ z in (0 : ℝ)..Z, f p z)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) ∧
    IntervalIntegrable (fun z => e.cAvg hν gr 𝒜 (fun y ω => f (ω, y) z)) volume 0 Z ∧
    ∫ z in (0 : ℝ)..Z, e.cAvg hν gr 𝒜 (fun y ω => f (ω, y) z) =
      e.cAvg hν gr 𝒜 (fun y ω => ∫ z in (0 : ℝ)..Z, f (ω, y) z) := by
  have hfin := spatialInputs_grid_fin e hν gr
  have hbox := si_box_fin e.N
  set μ := e.gridLaw hν gr
  set ν := volume.restrict (torusBox e.N)
  have : SFinite μ := instSFiniteOfSigmaFinite
  have : SFinite ν := instSFiniteOfSigmaFinite
  set lam := volume.restrict (Set.Ioc (0 : ℝ) Z)
  have hlam : IsFiniteMeasure lam := isFiniteMeasure_restrict.2 (by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have : SFinite lam := instSFiniteOfSigmaFinite
  set E : Set (e.GridΩ ng × (ℝ × ℝ)) := {p | p.1 ∈ 𝒜 p.2}
  have hE : MeasurableSet E := measurable_swap h𝒜
  set f' : e.GridΩ ng × (ℝ × ℝ) → ℝ → ℝ := fun p z => if z ∈ Set.Icc 0 Z then f p z else 0
  have hm' : Measurable fun w : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => f' w.1 w.2 :=
    Measurable.ite (measurable_snd measurableSet_Icc) hf measurable_const
  have hB' : ∀ p z, |f' p z| ≤ max B 0 := fun p z => by
    simp only [f']
    split_ifs with hz
    · exact (hB p z hz).trans (le_max_left _ _)
    · simp
  have hint : ∀ z, Integrable (fun p => f' p z) (μ.prod ν) := fun z =>
    Integrable.of_bound (hm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (max B 0) (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hB' p z))
  have hI1 : ∀ z ∈ Set.Icc 0 Z, Integrable (fun p => f p z) (μ.prod ν) := fun z hz =>
    (hint z).congr (ae_of_all _ fun p => by simp only [f', ite_eq_left hz])
  have heq : ∀ p, ∫ z in (0 : ℝ)..Z, f p z = ∫ z, f' p z ∂lam := fun p => by
    rw [intervalIntegral.integral_of_le hZ]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    simp only [f', ite_eq_left (Set.Ioc_subset_Icc_self hz)]
  have hmeasI : Measurable fun p => ∫ z, f' p z ∂lam :=
    (hm'.stronglyMeasurable.integral_prod_right' (ν := lam)).measurable
  have hI2 : Integrable (fun p => ∫ z in (0 : ℝ)..Z, f p z) (μ.prod ν) := by
    simp_rw [heq]
    refine Integrable.of_bound hmeasI.aestronglyMeasurable (max B 0 * lam.real Set.univ)
      (ae_of_all _ fun p => ?_)
    refine (norm_integral_le_of_norm_le_const (C := max B 0) (ae_of_all _ fun z =>
      (Real.norm_eq_abs _).le.trans (hB' p z))).trans (le_of_eq ?_)
    ring
  set F : (e.GridΩ ng × (ℝ × ℝ)) × ℝ → ℝ := fun w => E.indicator (fun p => f' p w.2) w.1
  have hFm : Measurable F := by
    refine Measurable.ite (measurable_fst hE) hm' measurable_const
  have hFi : Integrable F ((μ.prod ν).prod lam) :=
    Integrable.of_bound hFm.aestronglyMeasurable (max B 0) (ae_of_all _ fun w => by
      simp only [F, Set.indicator]
      split_ifs
      · exact (Real.norm_eq_abs _).le.trans (hB' _ _)
      · simp)
  have hcz : ∀ z ∈ Set.Icc 0 Z, e.cAvg hν gr 𝒜 (fun y ω => f (ω, y) z) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, F (p, z) ∂(μ.prod ν) := fun z hz => by
    rw [spatialInputs_cAvg_eq e hν gr 𝒜 _ ((hI1 z hz).indicator hE)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [F, f', Set.indicator, ite_eq_left hz]
    rfl
  refine ⟨hI1, hI2, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hZ]
    have h1 : Integrable (fun z => ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, F (p, z) ∂(μ.prod ν)) lam :=
      hFi.integral_prod_right.const_mul _
    refine (show IntegrableOn _ (Set.Ioc 0 Z) volume from h1).congr_fun
      (fun z hz => (hcz z (Set.Ioc_subset_Icc_self hz)).symm) measurableSet_Ioc
  · rw [intervalIntegral.integral_of_le hZ, setIntegral_congr_fun measurableSet_Ioc
      fun z hz => hcz z (Set.Ioc_subset_Icc_self hz), integral_const_mul,
      ← integral_integral_swap (f := fun p z => F (p, z)) hFi,
      spatialInputs_cAvg_eq e hν gr 𝒜 _ (hI2.indicator hE)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [F, Set.indicator]
    split_ifs with hp
    · exact (heq p).symm
    · simp

/-- Linearity and monotonicity of the centre average for integrands integrable on the product. -/
theorem spatialInputs_cAvg_lin [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    (H H' : ℝ × ℝ → e.GridΩ ng → ℝ)
    (hH : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))))
    (hH' : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H' p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) :
    e.cAvg hν gr 𝒜 (fun y ω => H y ω + H' y ω) = e.cAvg hν gr 𝒜 H + e.cAvg hν gr 𝒜 H' ∧
    ((∀ y ω, H y ω ≤ H' y ω) → e.cAvg hν gr 𝒜 H ≤ e.cAvg hν gr 𝒜 H') := by
  have hE : MeasurableSet {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2} := measurable_swap h𝒜
  refine ⟨?_, fun hle => ?_⟩
  · rw [spatialInputs_cAvg_eq e hν gr 𝒜 _ ((hH.add hH').indicator hE),
      spatialInputs_cAvg_eq e hν gr 𝒜 _ (hH.indicator hE),
      spatialInputs_cAvg_eq e hν gr 𝒜 _ (hH'.indicator hE), ← mul_add,
      ← integral_add (hH.indicator hE) (hH'.indicator hE)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Set.indicator]
    split_ifs <;> simp
  · rw [spatialInputs_cAvg_eq e hν gr 𝒜 _ (hH.indicator hE),
      spatialInputs_cAvg_eq e hν gr 𝒜 _ (hH'.indicator hE)]
    refine mul_le_mul_of_nonneg_left (integral_mono (hH.indicator hE) (hH'.indicator hE)
      fun p => ?_) (by positivity)
    simp only [Set.indicator]
    split_ifs
    · exact hle _ _
    · exact le_rfl

/-- The centre average of a constant multiple. -/
theorem spatialInputs_cAvg_smul (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (c : ℝ)
    (H : ℝ × ℝ → e.GridΩ ng → ℝ) :
    e.cAvg hν gr 𝒜 (fun y ω => c * H y ω) = c * e.cAvg hν gr 𝒜 H := by
  unfold Removal.cAvg
  have : ∀ y, (fun ω => (𝒜 y).indicator (fun ω => c * H y ω) ω) =
      fun ω => c * (𝒜 y).indicator (H y) ω := fun y => by
    funext ω; simp only [Set.indicator]; split_ifs <;> simp
  simp_rw [this, integral_const_mul]
  ring

/-- Centre averages of integrands that agree almost surely for every centre are equal. -/
theorem spatialInputs_cAvg_congr (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (H H' : ℝ × ℝ → e.GridΩ ng → ℝ) (h : ∀ y, ∀ᵐ ω ∂e.gridLaw hν gr, H y ω = H' y ω) :
    e.cAvg hν gr 𝒜 H = e.cAvg hν gr 𝒜 H' := by
  unfold Removal.cAvg
  congr 2
  funext y
  refine integral_congr_ae ?_
  filter_upwards [h y] with ω hω
  simp only [Set.indicator, hω]

/-- The bracket of the step data of §56.2 [sub:decay-2] as the offset integral of the grid
integral, for integrands measurable on every time slice and bounded on the offsets `[0, Z]`. -/
theorem spatialInputs_brk [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt m : ℕ) (Bs D : ℝ)
    {Z : ℝ} (hZ : 0 ≤ Z) (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (Φ : (e.GridΩ ng × ℝ) × (ℝ × ℝ) → ℝ → ℝ)
    (hΦ : ∀ s, Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => Φ ((p.1.1, s), p.1.2) p.2)
    (B : ℝ) (hB : ∀ q z, z ∈ Set.Icc 0 Z → |Φ q z| ≤ B) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).brk Φ =
      ∫ z in (0 : ℝ)..Z, e.cInt hν gr 𝒜 (fun k y ω => Φ ((ω, clockTime gr k), y) z) jt ∧
    IntervalIntegrable (fun z => e.cInt hν gr 𝒜 (fun k y ω => Φ ((ω, clockTime gr k), y) z) jt)
      volume 0 Z ∧
    ∀ s, ∀ z ∈ Set.Icc 0 Z, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => Φ ((p.1, s), p.2) z)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
  have hs := fun s => spatialInputs_slice e hν gr 𝒜 h𝒜 hZ (fun p z => Φ ((p.1, s), p.2) z)
    (hΦ s) B fun p z hz => hB _ z hz
  have hII : ∀ i ∈ Finset.range jt, IntervalIntegrable (fun z => clockStep gr i *
      e.cAvg hν gr 𝒜 (fun y ω => Φ ((ω, clockTime gr i), y) z)) volume 0 Z :=
    fun i _ => (hs (clockTime gr i)).2.2.1.const_mul _
  refine ⟨?_, ?_, fun s => (hs s).1⟩
  · have h := spatialInputs_avg_eq e hν gr 𝒜 h𝒜 jt m Bs D Z b₀ g
      (fun q => ∫ z in (0 : ℝ)..Z, Φ q z) fun i => (hs (clockTime gr i)).2.1
    unfold FSData.brk
    refine h.trans ?_
    unfold Removal.cInt
    rw [intervalIntegral.integral_finsetSum hII]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, (hs (clockTime gr i)).2.2.2]
  · unfold Removal.cInt
    have := IntervalIntegrable.sum (Finset.range jt) fun i hi => hII i hi
    refine this.congr fun z _ => ?_
    simp only [Finset.sum_apply]

end Averages

/-! ### Measurability of the resolvent and of the integrand of the angular input -/

/-- The resolvent of the experiment is entrywise measurable in the sample and the shifts. -/
theorem spatialInputs_resolvent_meas (e : Removal) [e.IsRegular] (A : Finset (Fin e.m))
    (i j : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.resolvent p.1 A p.2 i j := by
  have hH : ∀ i j, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      physHam (e.ham p.1) (e.str p.1) (e.closed A) (p.2 ∘ e.lab) i j := e.ham_measurable A
  have ha : ∀ x, Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.absorb p.1 A x :=
    e.absorb_measurable A
  have hA : ∀ i j, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      scatArg (physHam (e.ham p.1) (e.str p.1) (e.closed A) (p.2 ∘ e.lab)) (e.absorb p.1 A)
        e.E 0 i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      have := hH i i
      have := ha i
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      have := hH i j
      fun_prop
  unfold Removal.resolvent
  simp only [scatResolvent_eq]
  exact si_meas_inv _ hA i j

/-- The site energies of the state are measurable. -/
theorem spatialInputs_site_meas (e : Removal) [e.IsRegular] (A : Finset (Fin e.m))
    (i : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  unfold siteEnergy scatW
  simp only [Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((e.state_measurable A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The integrand of the angular input (54.2) [eq:C1] is measurable. -/
theorem spatialInputs_F_meas (e : Removal) [e.IsRegular] [SFinite e.shift]
    (A : Finset (Fin e.m)) (κc q : ℝ) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := by
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (spatialInputs_site_meas e A i)
  have hμ : Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
    unfold Removal.copyMean
    split_ifs
    · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
      exact measurable_const.add (measurable_const.mul
        ((e.state_measurable A i i).sub measurable_const))
    · exact measurable_const
  refine hμ.norm.add (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_le (measurable_const.mul (spatialInputs_resolvent_meas e A i i).norm)
    measurable_const

/-- The integrand of the angular input (54.2) [eq:C1] is bounded at a sample with nonnegative
strengths. -/
theorem spatialInputs_F_le (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (κc q : ℝ) :
    |∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i| ≤
      (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
        (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hB1 : 0 ≤ 16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    have := mul_pos hβ hτ0
    positivity
  have hS := (e.state_unitary hτ0.le hτ1.le hw A y).1
  have hind : ∀ i, 0 ≤ (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) := fun i => by
    split_ifs <;> norm_num
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (norm_nonneg _)
    (hind i)) (si_site_nonneg _ i))]
  have hmu : ∀ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
      16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    intro i
    unfold Removal.copyMean
    split_ifs with hn
    · obtain ⟨hp0, hp1, hpp⟩ := si_copyP hncp hτ0 hτ1 (e.closed A) i hn
      refine (si_mean_site_le hS i hp0 hp1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      gcongr
    · simp only [norm_zero, zero_mul]; exact hB1
  have hsplit : ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      ∑ i, (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) +
        siteEnergy (e.state w A y) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := si_site_nonneg (e.state w A y) i
    have h1 : (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) *
        siteEnergy (e.state w A y) i ≤ siteEnergy (e.state w A y) i := by
      split_ifs <;> simp [h0]
    rw [add_mul]
    exact add_le_add (hmu i) h1
  refine hsplit.trans ?_
  rw [Finset.sum_add_distrib, ← transEnergy_eq_sum_siteEnergy, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  have := transEnergy_le hS
  nlinarith

/-! ### Means of state functions -/

/-- Each state law is a probability law. -/
theorem spatialInputs_stateLaw_prob (e : Removal) [IsProbabilityMeasure e.shift]
    (A : Finset (Fin e.m)) :
    IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  unfold stateLaw
  have : ∀ a : Fin e.m, IsProbabilityMeasure
      (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

/-- The shift average of a measurable, almost surely bounded state function is integrable in the
sample. -/
theorem spatialInputs_wint (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2)
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) (A : Finset (Fin e.m)) :
    Integrable (fun w => ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A)) e.law ∧
    ∀ᵐ w ∂e.law, Integrable (fun y => G w A y) (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := spatialInputs_stateLaw_prob e A
  refine ⟨Integrable.of_bound (StronglyMeasurable.integral_prod_right (f := fun w y => G w A y)
    (hm A).stronglyMeasurable).measurable.aestronglyMeasurable B ?_, ?_⟩
  · filter_upwards [hb] with w hw
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  · filter_upwards [hb] with w hw
    exact Integrable.of_bound
      ((hm A).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)

/-- The mean of a measurable, almost surely bounded state function is a finite combination of the
clock weights; it is continuous in time. -/
theorem spatialInputs_mean_sum (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    (∀ s, e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law) ∧
    Continuous fun s => e.mean G s := by
  have hs : ∀ s, e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := fun s => by
    unfold Removal.mean clockMix
    rw [integral_finsetSum _ fun A _ => (spatialInputs_wint e hm hb A).1.const_mul _]
    exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _
  refine ⟨hs, ?_⟩
  simp only [hs]
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  unfold clockWeight
  fun_prop

/-- The mean is monotone: `0 ≤ G ≤ H` almost surely, `H` measurable and almost surely bounded;
it is nonnegative for nonnegative `G`. -/
theorem spatialInputs_mean_mono (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    {s : ℝ} (hs : 0 ≤ s)
    {G H : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hG : ∀ w A y, 0 ≤ G w A y)
    (hle : ∀ᵐ w ∂e.law, ∀ A y, G w A y ≤ H w A y)
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => H p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |H w A y| ≤ B) : 0 ≤ e.mean G s ∧ e.mean G s ≤ e.mean H s := by
  have hpos : ∀ w, 0 ≤ clockMix (fun _ => e.shift) (G w) s := fun w =>
    Finset.sum_nonneg fun A _ => mul_nonneg (si_cw_nonneg e.m hs A)
      (integral_nonneg fun y => hG w A y)
  refine ⟨integral_nonneg hpos, ?_⟩
  unfold Removal.mean
  have hmix : Integrable (fun w => clockMix (fun _ => e.shift) (H w) s) e.law := by
    unfold clockMix
    exact integrable_finsetSum _ fun A _ => (spatialInputs_wint e hm hb A).1.const_mul _
  refine integral_mono_of_nonneg (ae_of_all _ hpos) hmix ?_
  have hi := fun A => (spatialInputs_wint e hm hb A).2
  rw [← ae_all_iff] at hi
  filter_upwards [hle, hi] with w hw hwi
  unfold clockMix
  refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (si_cw_nonneg e.m hs A)
  exact integral_mono_of_nonneg (ae_of_all _ fun y => hG w A y) (hwi A)
    (ae_of_all _ fun y => hw A y)

/-! ### The energy facts -/

/-- `ω_j ≤ 1`, so `𝒥 ≤ Σ_j |μ_j| d_j`. -/
private theorem spatialInputs_feedJ_le (e : Removal) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (w : e.Ω) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.feedJ w A y ≤ ∑ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i := by
  unfold Removal.feedJ
  refine Finset.sum_le_sum fun i _ => ?_
  have hd : 0 ≤ siteEnergy (e.state w A y) i := si_site_nonneg _ i
  have hω : copyOmega e.τ (e.closed A) i ≤ 1 := by
    unfold copyOmega copyP copyT
    have hβ : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have hn : (0 : ℝ) ≤ (openCount (e.closed A) i : ℝ) := Nat.cast_nonneg _
    rcases (add_nonneg hτ0 (mul_nonneg hβ hn)).eq_or_lt with h | h
    · rw [← h, div_zero, mul_zero]
      exact zero_le_one
    · rw [mul_div_assoc', div_le_one h]
      nlinarith
  have hm : 0 ≤ ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i :=
    mul_nonneg (norm_nonneg _) hd
  calc copyOmega e.τ (e.closed A) i * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i
      = copyOmega e.τ (e.closed A) i * (‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) := by
        ring
    _ ≤ 1 * (‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) :=
        mul_le_mul_of_nonneg_right hω hm
    _ = ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i := one_mul _

/-- The energy facts of the experiment on `[0, T]`: `f̄ ≥ 0`, `f̄` is at most its largest value, and
under the incident bound of §54.1 the integrated angular input is at most `ε` times the integrated
energy. -/
theorem spatialInputs_energy (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {T κc q ε F : ℝ} (hε : 0 ≤ ε)
    (hinc : e.Incident κc q ε T) (hF : e.fsup T ≤ F) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) :
    0 ≤ ∫ s in (0 : ℝ)..t₀, e.energy s ∧ ∫ s in (0 : ℝ)..t₀, e.energy s ≤ t₀ * F ∧
    0 ≤ ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ∧
    ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ≤
      ε * ∫ s in (0 : ℝ)..t₀, e.energy s := by
  have hw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ e.str w x := e.str_nonneg
  have htm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) :=
    fun A => by
      simp only [transEnergy_eq_sum_siteEnergy]
      exact Finset.measurable_sum _ fun i _ => spatialInputs_site_meas e A i
  have hnn : ∀ w A y, 0 ≤ transEnergy (e.state w A y) := fun w A y => by
    rw [transEnergy_eq_sum_siteEnergy]; exact Finset.sum_nonneg fun i _ => si_site_nonneg _ i
  have htb : ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
    filter_upwards [hw] with w hw A y
    rw [abs_of_nonneg (hnn w A y)]
    exact transEnergy_le (e.state_unitary hτ0.le hτ1.le hw A y).1
  have hcont : Continuous e.energy := by
    unfold Removal.energy
    exact continuous_const.mul (spatialInputs_mean_sum e htm htb).2
  have hE0 : ∀ s, 0 ≤ s → 0 ≤ e.energy s := fun s hs => mul_nonneg (by positivity)
    (spatialInputs_mean_mono e hs hnn (ae_of_all _ fun _ _ _ => le_rfl) htm htb).1
  have hbdd : BddAbove (e.energy '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
  have hEF : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ F := fun s hs =>
    (le_csSup hbdd (Set.mem_image_of_mem _ hs)).trans hF
  have hD0 : 0 ≤ ∫ s in (0 : ℝ)..t₀, e.energy s :=
    intervalIntegral.integral_nonneg ht₀ fun s hs => hE0 s hs.1
  have hFm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := fun A => spatialInputs_F_meas e A κc q
  have hFb := hw.mono fun w hw A y => spatialInputs_F_le e hncp hτ0 hτ1 hw A y κc q
  have hJ0 : ∀ w A y, 0 ≤ e.feedJ w A y := fun w A y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (div_nonneg (by linarith) (Nat.cast_nonneg _)) (add_nonneg hτ0.le (mul_nonneg
        (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))))
      (norm_nonneg _)) (si_site_nonneg _ i)
  have hJF : ∀ s ∈ Set.Icc 0 T, 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ∧
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ≤ ε * e.energy s := by
    intro s hs
    have h := spatialInputs_mean_mono e hs.1 hJ0 (ae_of_all _ fun w A y =>
      (spatialInputs_feedJ_le e hτ0.le hτ1.le w A y).trans (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by split_ifs <;> norm_num))
          (si_site_nonneg _ i))) hFm hFb
    refine ⟨mul_nonneg (by positivity) h.1, ?_⟩
    unfold Removal.energy
    have := mul_le_mul_of_nonneg_left (h.2.trans (hinc.2 s hs))
      (inv_nonneg.2 (sq_nonneg (e.N : ℝ)))
    linarith
  refine ⟨hD0, ?_, intervalIntegral.integral_nonneg ht₀ fun s hs =>
    (hJF s ⟨hs.1, hs.2.trans ht₀T⟩).1, ?_⟩
  · have := intervalIntegral.integral_mono_on ht₀ (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := F)) fun s hs => hEF s ⟨hs.1, hs.2.trans ht₀T⟩
    simpa [mul_comm] using this
  · by_cases hi : IntervalIntegrable (fun s => ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s) volume 0 t₀
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht₀ hi ((hcont.intervalIntegrable _ _).const_mul _)
        fun s hs => (hJF s ⟨hs.1, hs.2.trans ht₀T⟩).2
    · rw [intervalIntegral.integral_undef hi]
      exact mul_nonneg hε hD0

end AndersonEdge
