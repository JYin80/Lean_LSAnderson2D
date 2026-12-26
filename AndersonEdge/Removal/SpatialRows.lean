module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.SphereEnds
public import AndersonEdge.Removal.EntropyLink
public import AndersonEdge.Removal.Recursion
public import AndersonEdge.Removal.ApertureActive
public import AndersonEdge.Removal.SpatialInputs
public import Anderson2D.Profiles.SpatialStepInputs

/-!
# The loss and the crowded rows

The loss of the kernel and (56.6) [eq:C21] of §56.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The step data at the nodes -/

section Step

variable (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- At a node time the state of the step data is the guarded node state. -/
private theorem spr_S_node (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m : ℕ) (Bs D Z : ℝ)
    (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (ω : e.GridΩ ng) {k : ℕ} (hk : k ≤ ng) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (ω, clockTime gr k) =
      (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) := by
  change (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω (gridIdx gr (clockTime gr k)) else 1) = _
  rw [si_gridIdx_time gr hk]

/-- The guarded node state is the node state almost surely. -/
private theorem spr_guard [e.IsRegular] (k : ℕ) :
    ∀ᵐ ω ∂e.gridLaw hν gr,
      (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) =
        e.nodeS ω k := by
  filter_upwards [spatialInputs_guard_ae e hν gr] with ω hω
  simp only [hω, implies_true, ite_true]

/-- Grid integrals over the first `j` nodes agree when the integrands agree almost surely at
those nodes. -/
private theorem spr_cInt_congr (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    (H H' : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ)
    (h : ∀ k < j, ∀ y, ∀ᵐ ω ∂e.gridLaw hν gr, H k y ω = H' k y ω) :
    e.cInt hν gr 𝒜 H j = e.cInt hν gr 𝒜 H' j := by
  unfold Removal.cInt
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [spatialInputs_cAvg_congr e hν gr 𝒜 (H k) (H' k) (h k (Finset.mem_range.1 hk))]

/-- The bracket of the step data as the offset integral of the grid integral, for integrands
measurable and bounded on every time slice. -/
private theorem spr_brk [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt m : ℕ) (Bs D : ℝ)
    {Z : ℝ} (hZ : 0 ≤ Z) (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (Φ : (e.GridΩ ng × ℝ) × (ℝ × ℝ) → ℝ → ℝ)
    (hΦ : ∀ s, Measurable (fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => Φ ((p.1.1, s), p.1.2) p.2) ∧
      ∃ B, ∀ (p : e.GridΩ ng × (ℝ × ℝ)) z, z ∈ Set.Icc 0 Z → |Φ ((p.1, s), p.2) z| ≤ B) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).brk Φ =
      ∫ z in (0 : ℝ)..Z, e.cInt hν gr 𝒜 (fun k y ω => Φ ((ω, clockTime gr k), y) z) jt ∧
    IntervalIntegrable (fun z => e.cInt hν gr 𝒜 (fun k y ω => Φ ((ω, clockTime gr k), y) z) jt)
      volume 0 Z ∧
    ∀ s, (∀ z ∈ Set.Icc 0 Z, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => Φ ((p.1, s), p.2) z)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) ∧
      Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => ∫ z in (0 : ℝ)..Z, Φ ((p.1, s), p.2) z)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
  have hs := fun s => spatialInputs_slice e hν gr 𝒜 h𝒜 hZ (fun p z => Φ ((p.1, s), p.2) z)
    (hΦ s).1 (hΦ s).2.choose (hΦ s).2.choose_spec
  have hII : ∀ i ∈ Finset.range jt, IntervalIntegrable (fun z => clockStep gr i *
      e.cAvg hν gr 𝒜 (fun y ω => Φ ((ω, clockTime gr i), y) z)) volume 0 Z :=
    fun i _ => (hs (clockTime gr i)).2.2.1.const_mul _
  refine ⟨?_, ?_, fun s => ⟨(hs s).1, (hs s).2.1⟩⟩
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

/-- A grid integral of nonnegative integrands is nonnegative. -/
private theorem spr_cInt_nonneg (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    (H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ) (h : ∀ k < j, ∀ y ω, 0 ≤ H k y ω) :
    0 ≤ e.cInt hν gr 𝒜 H j := by
  unfold Removal.cInt Removal.cAvg
  refine Finset.sum_nonneg fun k hk => mul_nonneg (si_step_nonneg gr k)
    (mul_nonneg (by positivity) (integral_nonneg fun y => integral_nonneg fun ω => ?_))
  exact Set.indicator_nonneg (fun ω _ => h k (Finset.mem_range.1 hk) y ω) ω

/-- The bracket of an integrand `F(S, G, b₀(s) + z)` of the step data as the offset integral
of the grid integrals at the guarded node states, which agree with those at the node states. -/
private theorem spr_node [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {jt : ℕ} (hjt : jt ≤ ng)
    (m : ℕ) (Bs D : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (F : Matrix (Site e.N) (Site e.N) ℂ → (Site e.N → ℝ) → ℝ → ℝ)
    (hF : ∀ s, Measurable (fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
        F (if ∀ x, 0 ≤ e.str p.1.1.1 x then e.nodeS p.1.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.1.2 (siteEmb i)) (b₀ s + p.2)) ∧
      ∃ B, ∀ p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ,
        0 ≤ F (if ∀ x, 0 ≤ e.str p.1.1.1 x then e.nodeS p.1.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.1.2 (siteEmb i)) (b₀ s + p.2) ∧
        F (if ∀ x, 0 ≤ e.str p.1.1.1 x then e.nodeS p.1.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.1.2 (siteEmb i)) (b₀ s + p.2) ≤ B) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).brk (fun q z =>
        F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1)
          ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).G q.2) (b₀ q.1.2 + z)) =
      ∫ z in (0 : ℝ)..Z, e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt ∧
    IntervalIntegrable (fun z => e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt) volume 0 Z ∧
    (∀ z, 0 ≤ e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt) ∧
    (∀ z, e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt =
      e.cInt hν gr 𝒜 (fun k y ω => F (e.nodeS ω k)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt) ∧
    ∀ z ∈ Set.Icc 0 Z, ∀ k ≤ ng, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) =>
        F (if ∀ x, 0 ≤ e.str p.1.1 x then e.nodeS p.1 k else 1)
          (fun i => gKer e.N (m + 1) g p.2 (siteEmb i)) (b₀ (clockTime gr k) + z))
        ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
  have hΦ : ∀ s, Measurable (fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
      F (if ∀ x, 0 ≤ e.str p.1.1.1 x then e.nodeS p.1.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.1.2 (siteEmb i)) (b₀ s + p.2)) ∧
      ∃ B, ∀ (p : e.GridΩ ng × (ℝ × ℝ)) z, z ∈ Set.Icc 0 Z →
        |F (if ∀ x, 0 ≤ e.str p.1.1 x then e.nodeS p.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.2 (siteEmb i)) (b₀ s + z)| ≤ B := fun s => by
    obtain ⟨hm, B, hB⟩ := hF s
    exact ⟨hm, B, fun p z _ => by rw [abs_of_nonneg (hB (p, z)).1]; exact (hB (p, z)).2⟩
  obtain ⟨h1, h2, h3⟩ := spr_brk e hν gr 𝒜 h𝒜 jt m Bs D hZ b₀ g
    (fun q z => F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1)
      ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).G q.2) (b₀ q.1.2 + z)) hΦ
  have hc : ∀ z, e.cInt hν gr 𝒜 (fun k y ω =>
      F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (ω, clockTime gr k))
        ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).G y) (b₀ (clockTime gr k) + z)) jt =
      e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt :=
    fun z => spr_cInt_congr e hν gr 𝒜 jt _ _ fun k hk y => ae_of_all _ fun ω => by
      rw [spr_S_node e hν gr 𝒜 jt m Bs D Z b₀ g ω (hk.le.trans hjt)]; rfl
  refine ⟨h1.trans (intervalIntegral.integral_congr fun z _ => hc z), h2.congr fun z _ => hc z,
    fun z => spr_cInt_nonneg e hν gr 𝒜 jt _ fun k hk y ω => ?_,
    fun z => spr_cInt_congr e hν gr 𝒜 jt _ _ fun k _ y => ?_, fun z hz k hk => ?_⟩
  · have := ((hF (clockTime gr k)).2.choose_spec ((ω, y), z)).1
    rwa [si_gridIdx_time gr (hk.le.trans hjt)] at this
  · filter_upwards [spr_guard e hν gr k] with ω hω
    rw [hω]
  · refine ((h3 (clockTime gr k)).1 z hz).congr (ae_of_all _ fun p => ?_)
    change F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, clockTime gr k)) _ _ = _
    rw [spr_S_node e hν gr 𝒜 jt m Bs D Z b₀ g p.1 hk]; rfl

/-- The energy, the loss and the crowded mass of §56.3 [sub:decay-3] on a time slice of the step
data are measurable and bounded. -/
private theorem spr_good [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (m : ℕ) (b₀ : ℝ → ℝ) (s : ℝ) {β : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) :
    let S := fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
      (if ∀ x, 0 ≤ e.str p.1.1.1 x then e.nodeS p.1.1 (gridIdx gr s) else 1 :
        Matrix (Site e.N) (Site e.N) ℂ)
    let G := fun (p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ) (i : Site e.N) =>
      gKer e.N (m + 1) g p.1.2 (siteEmb i)
    let ψ := fun v : ℝ => β / 2 * Real.exp (-(β * |v|))
    let Good := fun F : (e.GridΩ ng × (ℝ × ℝ)) × ℝ → ℝ => Measurable F ∧
      ∃ B, ∀ p, 0 ≤ F p ∧ F p ≤ B
    Good (fun p => wEnergy (S p) fun i k =>
      G p i * profU ψ (b₀ s + p.2) ‖siteVec e.N i - siteVec e.N k‖) ∧
    (∀ A, 1 ≤ A → Good (fun p => lossPmax A (S p) fun i k =>
      G p i * profU ψ (b₀ s + p.2) ‖siteVec e.N i - siteVec e.N k‖)) ∧
    (∀ h a A δ Kap D, Good (fun p => fsCrowd (S p) (G p) β (b₀ s + p.2) h a A δ Kap D)) := by
  intro S G ψ Good
  have hS : ∀ i k, Measurable fun p => S p i k := fun i k =>
    (spatialInputs_gS_meas e (n := ng) (gridIdx gr s) i k).comp (measurable_fst.comp measurable_fst)
  have hG : ∀ i, Measurable fun p => G p i := fun i =>
    (si_G_meas hg (m + 1)).comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
  have hb : Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => b₀ s + p.2 :=
    measurable_const.add measurable_snd
  have hU : ∀ p, S p ∈ unitaryGroup (Site e.N) ℂ := fun p =>
    (spatialInputs_gS_unitary e hτ0 hτ1 p.1.1 (gridIdx gr s)).1
  have h := si_integrands hS hG hb hU (fun p i => (si_G_bound hg (m + 1) _ _).1)
    (fun p i => (si_G_bound hg (m + 1) _ _).2) hβ hβ8
  have e1 : ∀ p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ, (fun i k =>
      G p i * profU ψ (b₀ s + p.2) ‖siteVec e.N i - siteVec e.N k‖) =
      fun i k => G p i * fsQ β (b₀ s + p.2) ‖siteVec e.N i - siteVec e.N k‖ := fun p => by
    funext i k; rw [si_profU]
  simp only [e1]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The node state is almost surely symmetric. -/
private theorem spr_node_symm [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (k : ℕ) :
    ∀ᵐ ω ∂e.gridLaw hν gr, (e.nodeS ω k)ᵀ = e.nodeS ω k := by
  filter_upwards [spr_guard e hν gr k] with ω hω
  rw [← hω]; exact (spatialInputs_gS_unitary e hτ0 hτ1 ω k).2

/-- A centre average of `0 ≤ H_y ≤ Σ_j G(y − j) V_j` with a spread kernel `G` is at most
`V⁻¹ Σ_j E V_j`. -/
private theorem spr_cAvg_spread [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    {C L : ℝ} {G : ℝ × ℝ → Site e.N → ℝ} (hG : IsSpreadKernel e.N C L G)
    (H : ℝ × ℝ → e.GridΩ ng → ℝ) (V : Site e.N → e.GridΩ ng → ℝ)
    (hV : ∀ j, Measurable (V j)) {B : ℝ} (hVB : ∀ j ω, 0 ≤ V j ω ∧ V j ω ≤ B)
    (hH : ∀ y ω, 0 ≤ H y ω ∧ H y ω ≤ ∑ j, G y j * V j ω) :
    e.cAvg hν gr 𝒜 H ≤ ((e.N : ℝ) ^ 2)⁻¹ * ∑ j, ∫ ω, V j ω ∂e.gridLaw hν gr := by
  have := spatialInputs_grid_fin e hν gr
  have hVi : ∀ j, Integrable (V j) (e.gridLaw hν gr) := fun j =>
    Integrable.of_bound (hV j).aestronglyMeasurable B (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hVB j ω).1]; exact (hVB j ω).2)
  have hGi : ∀ j, Integrable (fun y => G y j) (volume.restrict (torusBox e.N)) := fun j =>
    Integrable.of_integral_ne_zero (by rw [hG.mass j]; exact one_ne_zero)
  unfold Removal.cAvg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hin : ∀ y, ∫ ω, (𝒜 y).indicator (H y) ω ∂e.gridLaw hν gr ≤
      ∑ j, G y j * ∫ ω, V j ω ∂e.gridLaw hν gr := by
    intro y
    have hint : Integrable (fun ω => ∑ j, G y j * V j ω) (e.gridLaw hν gr) :=
      integrable_finsetSum _ fun j _ => (hVi j).const_mul _
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω =>
      Set.indicator_nonneg (fun ω _ => (hH y ω).1) ω) hint (ae_of_all _ fun ω => ?_)).trans_eq ?_
    · exact (Set.indicator_le_self' (fun ω _ => (hH y ω).1) ω).trans (hH y ω).2
    · rw [integral_finsetSum _ fun j _ => (hVi j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hint2 : Integrable (fun y => ∑ j, G y j * ∫ ω, V j ω ∂e.gridLaw hν gr)
      (volume.restrict (torusBox e.N)) :=
    integrable_finsetSum _ fun j _ => (hGi j).mul_const _
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg fun ω =>
    Set.indicator_nonneg (fun ω _ => (hH y ω).1) ω) hint2 (ae_of_all _ hin)).trans_eq ?_
  rw [integral_finsetSum _ fun j _ => (hGi j).mul_const _]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const, hG.mass j, one_mul]

/-- The node of the stage time `min(T, 16(k − a))` of a stage grid. -/
private theorem spr_stage_node {h₀ T : ℝ} (hgr : StageGrid gr h₀ T) (a k : ℕ) :
    gridIdx gr (min T (16 * ((k - a : ℕ) : ℝ))) ≤ ng ∧
      clockTime gr (gridIdx gr (min T (16 * ((k - a : ℕ) : ℝ)))) =
        min T (16 * ((k - a : ℕ) : ℝ)) := by
  rcases le_total T (16 * ((k - a : ℕ) : ℝ)) with h | h
  · rw [min_eq_left h, ← hgr.1.2, si_gridIdx_time gr le_rfl]
    exact ⟨le_rfl, rfl⟩
  · rw [min_eq_right h]
    obtain ⟨j, hj, hjt⟩ := hgr.2 (k - a) h
    rw [← hjt, si_gridIdx_time gr hj]
    exact ⟨hj, rfl⟩

end Step

/-! ### Row facts -/

section Rows

variable {N : ℕ} [NeZero N]

/-- The profile of §56.2 [sub:decay-2] at one length is in `[0, 1]`. -/
private theorem spr_psi_bd {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) (b r : ℝ) :
    0 ≤ fsPsi β b r ∧ fsPsi β b r ≤ 1 := by
  unfold fsPsi
  split_ifs
  · have h1 : Real.exp (-(β * |Real.logb 2 r - b|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ.le (abs_nonneg _)))
    have h2 := Real.exp_pos (-(β * |Real.logb 2 r - b|))
    exact ⟨by positivity, by nlinarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The profile of §56.2 [sub:decay-2] at one length is continuous in the offset. -/
private theorem spr_psi_cont (β c r : ℝ) : Continuous fun z => fsPsi β (c + z) r := by
  unfold fsPsi
  split_ifs <;> fun_prop

/-- `Q(r) ≥ 0`. -/
private theorem spr_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  (si_Q_bd hβ b r).1

/-- The local aperture decreases in the threshold `δ`. -/
private theorem spr_localAp_mono (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (R A : ℝ) {δ δ' : ℝ} (hδ : δ' ≤ δ) (j : Site N) :
    localAp W R A δ j ≤ localAp W R A δ' j := by
  unfold localAp
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
    fun i _ _ => Finset.sum_nonneg fun k _ => hW i k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hδ.trans hi.2⟩

/-- `E_i ≥ 0`. -/
private theorem spr_E_nonneg (S : Matrix (Site N) (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ)
    (i : Site N) : 0 ≤ fsE S β b i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (si_P_nonneg S i k) (spr_Q_nonneg hβ b _)

/-- `log₂ R_i` is the integer exponent of the dyadic row radius. -/
private theorem spr_logb_R (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (i : Site N) :
    ∃ κ : ℤ, rowRadius S β b i = (2 : ℝ) ^ κ ∧ Real.logb 2 (rowRadius S β b i) = κ := by
  refine ⟨sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b i}, rfl, ?_⟩
  unfold rowRadius
  rw [← Real.rpow_intCast, Real.logb_rpow two_pos (by norm_num)]

/-- The crowded mass of §56.3 [sub:decay-3] on a window row `R_j = 2^n` is at most
`5 c⁻² ψ(n − b) R_n² α_j q_j(R_n)²`, `ψ(v) = (β/2)e^{−β|v|}`, with the aperture indicator at
`δ' ≤ δ`, at the index `k` with `n = k + G'` that the window provides. -/
private theorem spr_crowd_pt {S : Matrix (Site N) (Site N) ℂ} {G : Site N → ℝ}
    (hG : ∀ i, 0 ≤ G i) {β b h a A δ δ' Kap D ca : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (hca0 : 0 < ca) (hδ : δ' ≤ δ)
    (hca : ∀ j, IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j)
    {s : Finset ℕ} {G' : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hwin : ∀ n : ℤ, |(n : ℝ) - b| ≤ 16 * h ^ 2 → ∃ k ∈ s, ((k + G' : ℕ) : ℤ) = n ∧ P k) :
    fsCrowd S G β b h a A δ Kap D ≤ ∑ j, G j * ∑ k ∈ s, if P k then
      5 / ca ^ 2 * fsPsi β b ((2 : ℝ) ^ (k + G')) *
        (((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha S j * rowQR (scatW S) (2 ^ (k + G')) j ^ 2 *
        (if Kap * D < localAp (scatW S) (2 ^ (k + G')) A δ' j then 1 else 0)) else 0 := by
  have hW0 : ∀ i k, 0 ≤ scatW S i k := si_W_nonneg S
  have hβ2 : β ≤ 2 := by have := Real.log_two_lt_d9; linarith
  have hterm : ∀ j (k : ℕ), 0 ≤ (if P k then
      5 / ca ^ 2 * fsPsi β b ((2 : ℝ) ^ (k + G')) *
        (((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha S j * rowQR (scatW S) (2 ^ (k + G')) j ^ 2 *
        (if Kap * D < localAp (scatW S) (2 ^ (k + G')) A δ' j then (1 : ℝ) else 0)) else 0) := by
    intro j k
    by_cases hP : P k
    · rw [ite_eq_left hP]
      refine mul_nonneg (mul_nonneg (by positivity) (spr_psi_bd hβ hβ2 _ _).1)
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (si_alpha_nonneg S j))
          (sq_nonneg _)) ?_)
      split_ifs <;> norm_num
    · rw [ite_eq_right hP]
  unfold fsCrowd
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hc
  swap
  · exact mul_nonneg (hG j) (Finset.sum_nonneg fun k _ => hterm j k)
  obtain ⟨hw, hcr⟩ := hc
  obtain ⟨κ, hκ, hlog⟩ := spr_logb_R S β b j
  have hwin' := hw.2
  rw [hlog] at hwin'
  obtain ⟨k, hks, hkn, hPk⟩ := hwin κ hwin'
  have hR : rowRadius S β b j = (2 : ℝ) ^ (k + G') := by
    rw [hκ, ← hkn, zpow_natCast]
  obtain ⟨hR0, -, hE5, -⟩ := rowRadius_spec S hβ hβ8 hw.1.1
  have hq := hca j hw.1
  rw [hR] at hq hcr hR0 hE5
  have hcr' := lt_of_lt_of_le hcr (spr_localAp_mono (scatW S) hW0 _ A hδ j)
  have hψ0 := (spr_psi_bd hβ hβ2 b ((2 : ℝ) ^ (k + G'))).1
  unfold fsQ at hE5
  set ψ := fsPsi β b ((2 : ℝ) ^ (k + G'))
  set R := (2 : ℝ) ^ (k + G')
  set q := rowQR (scatW S) R j
  have hα := si_alpha_nonneg S j
  have hq1 : 1 ≤ q ^ 2 / ca ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hca0.le hq 2
  have key : scatAlpha S j * fsE S β b j ≤
      5 / ca ^ 2 * ψ * (R ^ 2 * scatAlpha S j * q ^ 2 * 1) := by
    calc scatAlpha S j * fsE S β b j ≤ scatAlpha S j * (5 * (R ^ 2 * ψ)) :=
          mul_le_mul_of_nonneg_left hE5 hα
      _ ≤ scatAlpha S j * (5 * (R ^ 2 * ψ)) * (q ^ 2 / ca ^ 2) :=
          le_mul_of_one_le_right (by positivity) hq1
      _ = 5 / ca ^ 2 * ψ * (R ^ 2 * scatAlpha S j * q ^ 2 * 1) := by ring
  have hsingle := Finset.single_le_sum (fun k _ => hterm j k) hks
  rw [ite_eq_left hPk, ite_eq_left hcr'] at hsingle
  calc G j * scatAlpha S j * fsE S β b j = G j * (scatAlpha S j * fsE S β b j) := by ring
    _ ≤ G j * (5 / ca ^ 2 * ψ * (R ^ 2 * scatAlpha S j * q ^ 2 * 1)) :=
        mul_le_mul_of_nonneg_left key (hG j)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (hG j)

/-- `0 ≤ q_i(R) ≤ |Λ|`. -/
private theorem spr_rowQR_bd (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i : Site N) :
    0 ≤ rowQR (scatW S) R i ∧ rowQR (scatW S) R i ≤ Fintype.card (Site N) := by
  change 0 ≤ ∑ k, scatP S i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ∧
    ∑ k, scatP S i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ≤ _
  have h := si_sum_bd (Finset.univ : Finset (Site N)) (M := 1)
    (f := fun k => scatP S i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2)) zero_le_one
    fun k _ => (si_mul_bd ⟨si_P_nonneg S i k, si_P_le_one S i k⟩
      ⟨le_min zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _)), min_le_left _ _⟩).imp_right
      fun h => h.trans_eq (one_mul 1)
  simpa using h

/-- The aperture integrand `R² α_r q_r(R)² 1{K D < 𝒩_r(R; A, δ)}` of (55.1) [eq:C11] at
`R = 2^n` is measurable and bounded for a measurable unitary matrix. -/
private theorem spr_Y_good {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (hU : ∀ p, S p ∈ unitaryGroup (Site N) ℂ) (n : ℕ) (KD A δ : ℝ) (r : Site N) :
    Measurable (fun p => ((2 : ℝ) ^ n) ^ 2 * scatAlpha (S p) r *
      rowQR (scatW (S p)) (2 ^ n) r ^ 2 *
      (if KD < localAp (scatW (S p)) (2 ^ n) A δ r then 1 else 0)) ∧
    ∀ p, 0 ≤ ((2 : ℝ) ^ n) ^ 2 * scatAlpha (S p) r * rowQR (scatW (S p)) (2 ^ n) r ^ 2 *
      (if KD < localAp (scatW (S p)) (2 ^ n) A δ r then 1 else 0) ∧
      ((2 : ℝ) ^ n) ^ 2 * scatAlpha (S p) r * rowQR (scatW (S p)) (2 ^ n) r ^ 2 *
      (if KD < localAp (scatW (S p)) (2 ^ n) A δ r then 1 else 0) ≤
      ((2 : ℝ) ^ n) ^ 2 * (Fintype.card (Site N) * 4) * (Fintype.card (Site N) : ℝ) ^ 2 := by
  have hl2 := Real.log_two_gt_d9
  have hrm := si_row_meas hS (b := fun _ => (0 : ℝ)) (R := fun _ => (2 : ℝ) ^ n)
    measurable_const measurable_const (β := 1) one_pos (by linarith) r
  refine ⟨?_, fun p => ?_⟩
  · exact ((measurable_const.mul (si_alpha_meas hS r)).mul (hrm.2.2.2.1.pow_const 2)).mul
      (Measurable.ite (measurableSet_lt measurable_const (hrm.2.2.2.2 A δ)) measurable_const
        measurable_const)
  · have hq := spr_rowQR_bd (S p) ((2 : ℝ) ^ n) r
    have hι : 0 ≤ (if KD < localAp (scatW (S p)) (2 ^ n) A δ r then (1 : ℝ) else 0) ∧
        (if KD < localAp (scatW (S p)) (2 ^ n) A δ r then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have h := si_mul_bd (si_mul_bd (si_mul_bd
      (show 0 ≤ ((2 : ℝ) ^ n) ^ 2 ∧ ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 from
        ⟨by positivity, le_rfl⟩)
      ⟨si_alpha_nonneg _ r, si_alpha_le (hU p) r⟩)
      ⟨sq_nonneg _, pow_le_pow_left₀ hq.1 hq.2 2⟩) hι
    exact ⟨h.1, h.2.trans_eq (by ring)⟩

end Rows

/-! ### The profile and the initial term -/

section Prof

/-- The tail `ξ` of §55.2 [sub:entropy-2] for `ψ(v) = (β/2)e^{−β|v|}` when the gap `log₂ L₀ − b(s)`
is at least `γ` on `[0, t₀]`. -/
private theorem spr_profTail_le {β γ L₀ t₀ : ℝ} (hβ : 0 < β) {b : ℝ → ℝ}
    (hb : ∀ s ∈ Set.Icc 0 t₀, γ ≤ Real.logb 2 L₀ - b s) :
    profTail (fun v => β / 2 * Real.exp (-(β * |v|))) b L₀ t₀ ≤
      β / 2 * Real.exp (-(β * γ)) := by
  unfold profTail
  refine Real.sSup_le ?_ (by positivity)
  rintro x ⟨v, ⟨s, hs, hv⟩, rfl⟩
  have h1 : γ ≤ |v| := (hb s hs).trans (hv.trans (le_abs_self v))
  have := Real.exp_le_exp.2 (show -(β * |v|) ≤ -(β * γ) by nlinarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- The pair profile at time zero: `u_0(r) ≤ e^{−βγ} r² + 2^{−2a₀} r⁴` when `b(0) ≥ a₀ + γ`. -/
private theorem spr_profU_le {β γ B : ℝ} {a₀ : ℕ} (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hB : (a₀ : ℝ) + γ ≤ B) (r : ℝ) :
    profU (fun v => β / 2 * Real.exp (-(β * |v|))) B r ≤
      Real.exp (-(β * γ)) * r ^ 2 + (((2 : ℝ) ^ a₀) ^ 2)⁻¹ * (r ^ 2) ^ 2 := by
  have h1 : 0 ≤ Real.exp (-(β * γ)) * r ^ 2 := by positivity
  have h2 : 0 ≤ (((2 : ℝ) ^ a₀) ^ 2)⁻¹ * (r ^ 2) ^ 2 := by positivity
  unfold profU
  split_ifs with hr0
  swap
  · linarith
  have hψ1 : β / 2 * Real.exp (-(β * |Real.logb 2 r - B|)) ≤ 1 := by
    have : Real.exp (-(β * |Real.logb 2 r - B|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - B)])
    nlinarith
  have hψ0 : 0 ≤ β / 2 * Real.exp (-(β * |Real.logb 2 r - B|)) := by positivity
  rcases lt_or_ge r ((2 : ℝ) ^ a₀) with hlt | hge
  · have hlog : Real.logb 2 r < a₀ := by
      rw [Real.logb_lt_iff_lt_rpow one_lt_two hr0, Real.rpow_natCast]; exact hlt
    have hψ : β / 2 * Real.exp (-(β * |Real.logb 2 r - B|)) ≤ Real.exp (-(β * γ)) := by
      have hab : γ ≤ |Real.logb 2 r - B| := le_abs.2 (Or.inr (by linarith))
      have := Real.exp_le_exp.2 (show -(β * |Real.logb 2 r - B|) ≤ -(β * γ) by nlinarith)
      nlinarith [Real.exp_pos (-(β * |Real.logb 2 r - B|))]
    nlinarith [mul_le_mul_of_nonneg_left hψ (sq_nonneg r)]
  · have h4 : r ^ 2 ≤ (((2 : ℝ) ^ a₀) ^ 2)⁻¹ * (r ^ 2) ^ 2 := by
      have hp : 0 < ((2 : ℝ) ^ a₀) ^ 2 := by positivity
      rw [inv_mul_eq_div, le_div_iff₀ hp]
      have := pow_le_pow_left₀ (by positivity) hge 2
      nlinarith [sq_nonneg r]
    nlinarith [mul_le_mul_of_nonneg_left hψ1 (sq_nonneg r)]

/-- The product of Dirac masses at `0` is the Dirac mass at the zero vector. -/
private theorem spr_pi_dirac (m : ℕ) :
    Measure.pi (fun _ : Fin m => Measure.dirac (0 : ℝ)) =
      Measure.dirac (fun _ : Fin m => (0 : ℝ)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · have : (fun _ : Fin m => (0 : ℝ)) ∈ Set.pi Set.univ s := fun i _ => h i
    rw [Set.indicator_of_mem this]
    simp [Set.indicator_of_mem (h _)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have : (fun _ : Fin m => (0 : ℝ)) ∉ Set.pi Set.univ s := fun hh => hi (hh i (Set.mem_univ i))
    rw [Set.indicator_of_notMem this]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])).symm

/-- At time zero the clock mixture is the state with no closed copy and no shift. -/
private theorem spr_clockMix_zero (m : ℕ) (ν : Fin m → Measure ℝ)
    (F : Finset (Fin m) → (Fin m → ℝ) → ℝ) : clockMix ν F 0 = F ∅ 0 := by
  unfold clockMix
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · have hw : clockWeight m 0 ∅ = 1 := by simp [clockWeight]
    have hl : stateLaw ν ∅ = Measure.dirac (fun _ : Fin m => (0 : ℝ)) := by
      unfold stateLaw
      simp only [Finset.notMem_empty, ite_false]
      exact spr_pi_dirac m
    rw [hw, hl, one_mul, integral_dirac]
    rfl
  · intro A _ hA
    have hc : A.card ≠ 0 := Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hA)
    have : clockWeight m 0 A = 0 := by simp [clockWeight, zero_pow hc]
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- With no closed copy and no shift the aggregate state is `S(0)`. -/
private theorem spr_state_empty (e : Removal) (hncp : 0 < e.ncp) (w : e.Ω) :
    e.state w ∅ 0 = e.initial w := by
  have hc : e.closed ∅ = ∅ := by simp [Removal.closed]
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  unfold Removal.state Removal.initial physCopyState
  rw [hc]
  have h1 : physHam (e.ham w) (e.str w) (∅ : Finset e.Lab) ((0 : Fin e.m → ℝ) ∘ e.lab) =
      e.ham w := by
    simp [physHam]
  have h2 : physAbsorb (e.str w) e.τ (∅ : Finset e.Lab) = e.str w := by
    funext x
    simp only [physAbsorb, copyT, copyBeta, openCount]
    simp
    field_simp
    ring
  rw [h1, h2]

/-- `f̄(0) = V⁻¹ E d(S(0))`. -/
private theorem spr_energy_zero (e : Removal) (hncp : 0 < e.ncp) :
    e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
  unfold Removal.energy Removal.mean
  simp only [spr_clockMix_zero, spr_state_empty e hncp]

/-- The initial entries are measurable and the initial state is a.s. a symmetric unitary. -/
private theorem spr_initial (e : Removal) [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) :
    (∀ i k, Measurable fun w : e.Ω => e.initial w i k) ∧
    ∀ᵐ w ∂e.law, e.initial w ∈ unitaryGroup (Site e.N) ℂ ∧ (e.initial w)ᵀ = e.initial w := by
  refine ⟨fun i k => ?_, ?_⟩
  · have h := (e.state_measurable ∅ i k).comp (measurable_id.prodMk
      (measurable_const : Measurable fun _ : e.Ω => (0 : Fin e.m → ℝ)))
    simpa only [Function.comp_def, spr_state_empty e hncp, id] using h
  · filter_upwards [e.str_nonneg] with w hw
    rw [← spr_state_empty e hncp]
    exact e.state_unitary hτ0 hτ1 hw ∅ 0

/-- The initial energy and fourth moment are integrable. -/
private theorem spr_initial_int (e : Removal) [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) :
    Integrable (fun w => transEnergy (e.initial w)) e.law ∧
    Integrable (fun w => fourthEnergy (e.initial w)) e.law := by
  obtain ⟨hm, hu⟩ := spr_initial e hncp hτ0 hτ1
  have hW : ∀ i k, Measurable fun w => scatW (e.initial w) i k := si_W_meas hm
  have hc0 : ∀ i k : Site e.N, 0 ≤ chordSq e.N i k := fun i k => by
    rw [← siteVec_dist_sq]; positivity
  set Dm : ℝ := 8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2
  refine ⟨Integrable.of_bound (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
    fun j _ => (hW i j).mul measurable_const).aestronglyMeasurable
    ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)) ?_,
    Integrable.of_bound (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
    fun j _ => (hW i j).mul measurable_const).aestronglyMeasurable
    (Fintype.card (Site e.N) * (Fintype.card (Site e.N) * (4 * Dm ^ 2))) ?_⟩
  · filter_upwards [hu] with w hw
    have h0 : 0 ≤ transEnergy (e.initial w) := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hc0 i j)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact transEnergy_le hw.1
  · filter_upwards [hu] with w hw
    have hb := si_sum_bd (Finset.univ : Finset (Site e.N)) (by positivity) fun i _ =>
      si_sum_bd (Finset.univ : Finset (Site e.N)) (M := 4 * Dm ^ 2) (by positivity) fun j _ =>
        si_mul_bd ⟨si_W_nonneg _ i j, si_W_le hw.1 i j⟩
          ⟨sq_nonneg _, pow_le_pow_left₀ (hc0 i j) (chordSq_le_diam i j) 2⟩
    change |∑ i, ∑ j, scatW (e.initial w) i j * chordSq e.N i j ^ 2| ≤ _
    rw [abs_of_nonneg hb.1]
    exact hb.2

/-- The initial term `𝓑₀` of §55.2 [sub:entropy-2] for `ψ(v) = (β/2)e^{−β|v|}` when `b(0) ≥ a₀ + γ`:
split at `R_{a₀}`, `𝓑₀ ≤ e^{−βγ} f̄(0) + 2^{−2a₀} V⁻¹ E F⁽⁴⁾(0)`. -/
private theorem spr_initB_le (e : Removal) [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) {β γ : ℝ} {a₀ : ℕ} (hβ : 0 < β)
    (hβ2 : β ≤ 2) {b : ℝ → ℝ} (hb : (a₀ : ℝ) + γ ≤ b 0) :
    e.initB (fun v => β / 2 * Real.exp (-(β * |v|))) b ≤
      Real.exp (-(β * γ)) * (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law) +
        (((2 : ℝ) ^ a₀) ^ 2)⁻¹ *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law) := by
  obtain ⟨hd, hF⟩ := spr_initial_int e hncp hτ0 hτ1
  set c := (((2 : ℝ) ^ a₀) ^ 2)⁻¹
  have hpt : ∀ w : e.Ω, ∑ i, ∑ k, scatW (e.initial w) i k *
      profU (fun v => β / 2 * Real.exp (-(β * |v|))) (b 0) ‖siteVec e.N i - siteVec e.N k‖ ≤
      Real.exp (-(β * γ)) * transEnergy (e.initial w) + c * fourthEnergy (e.initial w) := by
    intro w
    have e1 : transEnergy (e.initial w) =
        ∑ i, ∑ k, scatW (e.initial w) i k * ‖siteVec e.N i - siteVec e.N k‖ ^ 2 := by
      simp only [siteVec_dist_sq]; rfl
    have e2 : fourthEnergy (e.initial w) =
        ∑ i, ∑ k, scatW (e.initial w) i k * (‖siteVec e.N i - siteVec e.N k‖ ^ 2) ^ 2 := by
      simp only [siteVec_dist_sq]; rfl
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (spr_profU_le hβ hβ2 hb ‖siteVec e.N i - siteVec e.N k‖)
      (si_W_nonneg (e.initial w) i k)
    linarith
  have hnn : ∀ w : e.Ω, 0 ≤ ∑ i, ∑ k, scatW (e.initial w) i k *
      profU (fun v => β / 2 * Real.exp (-(β * |v|))) (b 0) ‖siteVec e.N i - siteVec e.N k‖ :=
    fun w => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg
      (si_W_nonneg _ i k) (by unfold profU; split_ifs <;> positivity)
  unfold Removal.initB
  have hmono := integral_mono_of_nonneg (ae_of_all _ hnn)
    ((hd.const_mul (Real.exp (-(β * γ)))).add (hF.const_mul c)) (ae_of_all _ hpt)
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hd.const_mul _) (hF.const_mul _), integral_const_mul,
    integral_const_mul] at hmono
  have := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (sq_nonneg (e.N : ℝ)))
  linarith

/-- `V⁻¹ E d(S(0)) = f̄(0) ≤ 𝔣`. -/
private theorem spr_energy0_le (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {T F : ℝ} (hT : 0 ≤ T) (hF : e.fsup T ≤ F) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law ≤ F := by
  have hw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ e.str w x := e.str_nonneg
  have htm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      transEnergy (e.state p.1 A p.2) := fun A => by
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
  have hbdd : BddAbove (e.energy '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
  rw [← spr_energy_zero e hncp]
  exact (le_csSup hbdd (Set.mem_image_of_mem _ ⟨le_rfl, hT⟩)).trans hF

end Prof

/-! ### Elementary facts -/

section Elem

/-- `e^{(a_f + 1)K} ≤ 2^{a₀}` for `a₀ ≥ C_s K` and `C_s log 2 > a_f + 1`. -/
private theorem spr_two_pow {K af Cs : ℝ} {a₀ : ℕ} (hK : 0 ≤ K) (haf : af + 1 < Cs * Real.log 2)
    (ha₀ : Cs * K ≤ a₀) : Real.exp ((af + 1) * K) ≤ (2 : ℝ) ^ a₀ := by
  have h2 : (2 : ℝ) ^ a₀ = Real.exp (a₀ * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
  rw [h2, Real.exp_le_exp]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc (af + 1) * K ≤ Cs * Real.log 2 * K := mul_le_mul_of_nonneg_right haf.le hK
    _ = Cs * K * Real.log 2 := by ring
    _ ≤ a₀ * Real.log 2 := mul_le_mul_of_nonneg_right ha₀ hl.le

/-- The window arithmetic of §56.3 [sub:decay-3]: for `a₀ + 2h³ + t/16 ≤ b ≤ m − 3h³` and
`16h² + G' + 2 ≤ 2h³`, every integer `n` with `|n − b| ≤ 16h²` is `k + G'` with
`a₀ ≤ k ≤ m − G'`, and every such `k` has `t < 16(k − a₀)`. -/
private theorem spr_hwin {a₀ m G' : ℕ} {h b t : ℝ} (h0 : 0 ≤ h)
    (hG : 16 * h ^ 2 + G' + 2 ≤ 2 * h ^ 3) (hb1 : a₀ + 2 * h ^ 3 + t / 16 ≤ b)
    (hb2 : b + 3 * h ^ 3 ≤ m) (ht : 0 ≤ t) :
    (∀ n : ℤ, |(n : ℝ) - b| ≤ 16 * h ^ 2 → ∃ k ∈ Finset.Icc a₀ (m - G'),
      ((k + G' : ℕ) : ℤ) = n ∧ |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2) ∧
    ∀ k : ℕ, |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2 → a₀ ≤ k ∧ t < 16 * ((k - a₀ : ℕ) : ℝ) := by
  have h3 : 0 ≤ h ^ 3 := by positivity
  refine ⟨fun n hn => ?_, fun k hk => ?_⟩
  · obtain ⟨hn1, hn2⟩ := abs_le.1 hn
    have e1 : (((a₀ + G' + 2 : ℕ) : ℤ) : ℝ) ≤ n := by push_cast; linarith
    have e2 : (n : ℝ) ≤ ((m : ℤ) : ℝ) := by push_cast; linarith
    have i1 := Int.cast_le.1 e1
    have i2 := Int.cast_le.1 e2
    have hk : ((n.toNat - G' + G' : ℕ) : ℤ) = n := by omega
    refine ⟨n.toNat - G', Finset.mem_Icc.2 ⟨by omega, by omega⟩, hk, ?_⟩
    rw [← Int.cast_natCast, hk]
    exact hn
  · obtain ⟨hk1, hk2⟩ := abs_le.1 hk
    push_cast at hk1 hk2
    have hka : (a₀ : ℝ) + 2 ≤ k := by linarith
    have hka' : a₀ ≤ k := by exact_mod_cast (by linarith : (a₀ : ℝ) ≤ k)
    refine ⟨hka', ?_⟩
    rw [Nat.cast_sub hka']
    linarith

/-- Copy counts and meshes for finitely many indices, with the copy-count threshold fixed before
the experiment and one probability proof. -/
private theorem spr_fin_grid {P Q : Removal → Prop} {T : ℝ} (s : Finset ℕ)
    {R : ℕ → (e : Removal) → Q e → (ng : ℕ) → GridNodes ng → Prop}
    (h : ∀ k ∈ s, ∃ n₀ : ℕ, ∀ e, P e → n₀ ≤ e.ncp → ∃ hq : Q e, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → R k e hq ng gr) :
    ∃ n₀ : ℕ, ∀ e, P e → n₀ ≤ e.ncp → ∀ hq : Q e, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ k ∈ s,
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → R k e hq ng gr := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun e _ _ _ => ⟨1, one_pos, fun k hk => absurd hk (Finset.notMem_empty k)⟩⟩
  | insert a s ha ih =>
    obtain ⟨n₁, h₁⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨n₂, h₂⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max n₁ n₂, fun e he hn hq => ?_⟩
    obtain ⟨g₁, hg₁, H₁⟩ := h₁ e he ((le_max_left _ _).trans hn) hq
    obtain ⟨_, g₂, hg₂, H₂⟩ := h₂ e he ((le_max_right _ _).trans hn)
    refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun k hk ng gr hgr => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact H₂ ng gr (gridFits_mono hgr (min_le_right _ _))
    · exact H₁ k hk ng gr (gridFits_mono hgr (min_le_left _ _))

/-- The size conditions on `K` for `K⁴ ≤ ℬ` and `log ℬ ≤ (log K)⁴`: for large `K`, `3 ≤ K`,
`q ≤ log ℬ`, `100 log ℬ ≤ K` and `q log ℬ ≤ (log ℬ)² log K`. -/
private theorem spr_large (q : ℝ) :
    ∃ K₀ : ℝ, ∀ K ℬ : ℝ, K₀ ≤ K → K ^ 4 ≤ ℬ → Real.log ℬ ≤ Real.log K ^ 4 →
      3 ≤ K ∧ 0 < ℬ ∧ q ≤ Real.log ℬ ∧ 100 * Real.log ℬ ≤ K ∧
      q * Real.log ℬ ≤ Real.log ℬ ^ 2 * Real.log K := by
  refine ⟨Real.exp (max 12000 q), fun K ℬ hK h4 hle => ?_⟩
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hK
  have hL : max 12000 q ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 hK
  have hKe : Real.exp (Real.log K) = K := Real.exp_log hK0
  set L := Real.log K
  have hL1 : 12000 ≤ L := (le_max_left _ _).trans hL
  have hLq : q ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hB : 4 * L ≤ Real.log ℬ := by
    have := Real.log_le_log (by positivity) h4
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h5 := Real.pow_div_factorial_le_exp L hL0 5
  have hf : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hf, hKe] at h5
  have hL4 : 0 ≤ L ^ 4 := by positivity
  have h6 : 12000 * L ^ 4 ≤ L ^ 5 := by
    calc 12000 * L ^ 4 ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right hL1 hL4
      _ = L ^ 5 := by ring
  have hh0 : 0 ≤ Real.log ℬ := by linarith
  have hqh : q ≤ Real.log ℬ := by linarith
  refine ⟨?_, (by positivity : 0 < K ^ 4).trans_le h4, hqh, by linarith, ?_⟩
  · have := Real.add_one_le_exp L
    rw [hKe] at this; linarith
  · calc q * Real.log ℬ ≤ Real.log ℬ * Real.log ℬ := mul_le_mul_of_nonneg_right hqh hh0
      _ = Real.log ℬ ^ 2 * 1 := by ring
      _ ≤ Real.log ℬ ^ 2 * L := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end Elem

/-! ### The error terms -/

section Bounds

/-- The error terms of §55.2 [sub:entropy-2] at the step data: `0 ≤ 𝒟 ≤ K⁴`,
`0 ≤ ℰ ≤ ℬ^{−100} 𝒟` and `𝓑₀ ≤ 2ℬ^{−50}`. -/
private theorem spr_errs (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    (hncp : 0 < e.ncp) {K ℬ af Cs T κc q ε : ℝ} (hK : 3 ≤ K)
    (hsc : Scales K ℬ af Cs T e.τ e.N) (hst : StageHyp e K ℬ af T κc q ε)
    (h50 : 50 ≤ Real.log ℬ) (hKh : 100 * Real.log ℬ ≤ K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) {a₀ : ℕ} (ha₀ : Cs * K ≤ a₀) {b : ℝ → ℝ}
    (hb : (a₀ : ℝ) + 2 * Real.log ℬ ^ 3 ≤ b 0) :
    0 ≤ ∫ s in (0 : ℝ)..t₀, e.energy s ∧ ∫ s in (0 : ℝ)..t₀, e.energy s ≤ K ^ 4 ∧
    0 ≤ ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ∧
    ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ≤
      ℬ ^ (-100 : ℝ) * ∫ s in (0 : ℝ)..t₀, e.energy s ∧
    e.initB (fun v => 1 / Real.log ℬ / 2 * Real.exp (-(1 / Real.log ℬ * |v|))) b ≤
      2 * ℬ ^ (-50 : ℝ) := by
  have hK0 : 0 < K := by linarith
  have hBpos : 0 < ℬ := (by positivity : 0 < K ^ 4).trans_le hsc.box_ge
  have hTK := hsc.time_le
  have hKT := hsc.time_ge
  have hτ0 := hsc.tau_pos
  set h := Real.log ℬ
  have hB : ℬ = Real.exp h := (Real.exp_log hBpos).symm
  have hrp : ℬ ^ (-50 : ℝ) = Real.exp (-(50 * h)) := by
    rw [Real.rpow_def_of_pos hBpos]; congr 1; ring
  have hT0 : 0 ≤ T := by linarith
  have hτ1 : e.τ < 1 := hsc.tau_le.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  obtain ⟨hD0, hDle, hE0, hEle⟩ :=
    spatialInputs_energy e hncp hτ0 hτ1 hst.eps_nonneg hst.incident hst.fsup_le ht₀ ht₀T
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have hDK : t₀ * K ^ 2 ≤ K ^ 4 := by
    calc t₀ * K ^ 2 ≤ K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right (ht₀T.trans hTK) hK2
      _ = K ^ 4 := by ring
  refine ⟨hD0, hDle.trans hDK, hE0,
    hEle.trans (mul_le_mul_of_nonneg_right hst.eps_le hD0), ?_⟩
  have hh0 : 0 < h := by linarith
  have hβ2 : 1 / h ≤ 2 := by rw [div_le_iff₀ hh0]; linarith
  have hI := spr_initB_le e hncp hτ0.le hτ1.le (β := 1 / h) (γ := 2 * h ^ 3)
    (by positivity) hβ2 hb
  have hE0' := spr_energy0_le e hncp hτ0 hτ1 hT0 hst.fsup_le
  have hex : Real.exp (-(1 / h * (2 * h ^ 3))) = Real.exp (-(2 * h ^ 2)) := by
    congr 1; field_simp
  rw [hex] at hI
  have h1 : Real.exp (-(2 * h ^ 2)) * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ w, transEnergy (e.initial w) ∂e.law) ≤ ℬ ^ (-50 : ℝ) := by
    calc _ ≤ Real.exp (-(2 * h ^ 2)) * K ^ 2 :=
          mul_le_mul_of_nonneg_left hE0' (Real.exp_pos _).le
      _ ≤ Real.exp (-(2 * h ^ 2)) * Real.exp h := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← hB]; refine le_trans ?_ hsc.box_ge
          exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ ℬ ^ (-50 : ℝ) := by
          rw [← Real.exp_add, hrp, Real.exp_le_exp]; nlinarith
  have h2 : (((2 : ℝ) ^ a₀) ^ 2)⁻¹ * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ w, fourthEnergy (e.initial w) ∂e.law) ≤ ℬ ^ (-50 : ℝ) := by
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le (spr_two_pow hK0.le hsc.first ha₀) 2
    have hp0 : 0 < ((2 : ℝ) ^ a₀) ^ 2 := by positivity
    have haf := hsc.af_pos
    calc _ ≤ (((2 : ℝ) ^ a₀) ^ 2)⁻¹ * Real.exp (af * K) :=
          mul_le_mul_of_nonneg_left hst.fourth (inv_nonneg.2 hp0.le)
      _ ≤ (Real.exp ((af + 1) * K) ^ 2)⁻¹ * Real.exp (af * K) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hp) (Real.exp_pos _).le
      _ = Real.exp (-((af + 2) * K)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
          congr 1; push_cast; ring
      _ ≤ _ := by
          rw [hrp, Real.exp_le_exp]
          have := mul_pos haf hK0
          linarith
  convert hI.trans (add_le_add h1 h2) using 1
  ring

/-- `ψ(v) = (β/2) e^{−β|v|}` is a profile with `β`-Lipschitz logarithm for `0 < β ≤ 2`. -/
private theorem spr_logLip {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) :
    IsLogLip β (fun v => β / 2 * Real.exp (-(β * |v|))) where
  pos v := by positivity
  le_one v := by
    have : Real.exp (-(β * |v|)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg v])
    nlinarith [Real.exp_pos (-(β * |v|))]
  lip u v := by
    have h2 : (0 : ℝ) < β / 2 := by positivity
    rw [Real.log_mul h2.ne' (Real.exp_pos _).ne', Real.log_mul h2.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp,
      show Real.log (β / 2) + -(β * |u|) - (Real.log (β / 2) + -(β * |v|)) =
        -(β * (|u| - |v|)) by ring, abs_neg, abs_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v) hβ.le

/-- `s ↦ b(s) + z` has the Lipschitz constant of `b`. -/
private theorem spr_lip_add {b : ℝ → ℝ} {ν : ℝ} (hb : LipschitzWith ν.toNNReal b) (z : ℝ) :
    LipschitzWith ν.toNNReal fun s => b s + z :=
  LipschitzWith.of_dist_le_mul fun x y => by
    have := hb.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at this
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
    exact this

/-- The error of (55.2) [eq:C12] at the step data:
`C ℓ (𝓑₀ + ξ𝒟 + √(𝒟ℰ) + √(ξ𝒟)) ≤ 15 C h K⁴ e^{−25h}`. -/
private theorem spr_err_arith {h K CE ℓ D E I ξ : ℝ} (h50 : 50 ≤ h) (hK : 1 ≤ K)
    (hCE : 0 < CE) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * h + 2) (hD0 : 0 ≤ D) (hD : D ≤ K ^ 4)
    (hE : E ≤ Real.exp (h * -100) * D) (hI : I ≤ 2 * Real.exp (h * -50))
    (hξ : ξ ≤ Real.exp (-(50 * h))) :
    CE * ℓ * (I + ξ * D + Real.sqrt (D * E) + Real.sqrt (ξ * D)) ≤
      15 * CE * h * K ^ 4 * Real.exp (-(25 * h)) := by
  set u := Real.exp (-(25 * h))
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hu2 : Real.exp (h * -50) = u ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hu2' : Real.exp (-(50 * h)) = u ^ 2 := by rw [← hu2]; congr 1; ring
  have hu4 : Real.exp (h * -100) = u ^ 4 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hu2] at hI; rw [hu2'] at hξ; rw [hu4] at hE
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hK2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have s2 : ξ * D ≤ u ^ 2 * K ^ 4 :=
    (mul_le_mul_of_nonneg_right hξ hD0).trans (mul_le_mul_of_nonneg_left hD (by positivity))
  have s3 : Real.sqrt (D * E) ≤ u ^ 2 * K ^ 4 := by
    have : D * E ≤ (u ^ 2 * D) ^ 2 := by
      calc D * E ≤ D * (u ^ 4 * D) := mul_le_mul_of_nonneg_left hE hD0
        _ = (u ^ 2 * D) ^ 2 := by ring
    refine (Real.sqrt_le_sqrt this).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have s4 : Real.sqrt (ξ * D) ≤ u * K ^ 2 := by
    refine (Real.sqrt_le_sqrt s2).trans ?_
    rw [show u ^ 2 * K ^ 4 = (u * K ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsum : I + ξ * D + Real.sqrt (D * E) + Real.sqrt (ξ * D) ≤ 5 * u * K ^ 4 := by
    have : u ^ 2 ≤ u := by nlinarith
    nlinarith
  calc CE * ℓ * (I + ξ * D + Real.sqrt (D * E) + Real.sqrt (ξ * D))
      ≤ CE * ℓ * (5 * u * K ^ 4) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ CE * (2 * h + 2) * (5 * u * K ^ 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ hCE.le) (by positivity)
    _ ≤ 15 * CE * h * K ^ 4 * u := by
        have : 0 ≤ CE * (u * K ^ 4) := by positivity
        nlinarith

/-- The offset integral of the error: `Z (P h K⁴ e^{−25h} + η) ≤ e^{−5h}` for `Z ≤ c₁K`,
`K⁴ ≤ e^h`, `2c₁P ≤ h` and `η = e^{−5h}/(2(c₁K + 1))`. -/
private theorem spr_Z_arith {h K c₁ Z P : ℝ} (h50 : 50 ≤ h) (hK : 1 ≤ K) (hc₁ : 0 < c₁)
    (hZ : Z ≤ c₁ * K) (hP0 : 0 ≤ P) (hP : 2 * (c₁ * P) ≤ h) (hK4 : K ^ 4 ≤ Real.exp h) :
    Z * (P * h * K ^ 4 * Real.exp (-(25 * h)) +
      Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) ≤ Real.exp (-(5 * h)) := by
  have hK0 : 0 < K := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hu0 := Real.exp_pos (-(25 * h))
  have hv0 := Real.exp_pos (-(5 * h))
  have hck : 0 < c₁ * K + 1 := by positivity
  have hE0 : 0 ≤ P * h * K ^ 4 * Real.exp (-(25 * h)) +
      Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)) := by positivity
  have hK1 : K ≤ Real.exp h := (le_self_pow₀ hK (by norm_num)).trans hK4
  have h2 : h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have h3 : c₁ * K * (P * h * K ^ 4 * Real.exp (-(25 * h))) ≤ Real.exp (-(5 * h)) / 2 := by
    calc c₁ * K * (P * h * K ^ 4 * Real.exp (-(25 * h)))
        = c₁ * P * h * (K * K ^ 4) * Real.exp (-(25 * h)) := by ring
      _ ≤ Real.exp h / 2 * Real.exp h * (Real.exp h * Real.exp h) * Real.exp (-(25 * h)) := by
          have hcP : 0 ≤ c₁ * P := mul_nonneg hc₁.le hP0
          have e1 : c₁ * P ≤ Real.exp h / 2 := by linarith
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul e1 h2 hh0 (by positivity))
            (mul_le_mul hK1 hK4 (by positivity) (by positivity)) (by positivity)
            (by positivity)) hu0.le
      _ = Real.exp (-(21 * h)) / 2 := by
          rw [show -(21 * h) = h + h + (h + h) + -(25 * h) by ring, Real.exp_add, Real.exp_add,
            Real.exp_add]
          ring
      _ ≤ Real.exp (-(5 * h)) / 2 := by
          have := Real.exp_le_exp.2 (show -(21 * h) ≤ -(5 * h) by linarith)
          linarith
  have h4 : c₁ * K * (Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) ≤ Real.exp (-(5 * h)) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_pos hc₁ hK0]
  calc Z * (P * h * K ^ 4 * Real.exp (-(25 * h)) +
        Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)))
      ≤ c₁ * K * (P * h * K ^ 4 * Real.exp (-(25 * h)) +
        Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) := mul_le_mul_of_nonneg_right hZ hE0
    _ = c₁ * K * (P * h * K ^ 4 * Real.exp (-(25 * h))) +
        c₁ * K * (Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) := by ring
    _ ≤ _ := by linarith

/-- The error of (55.1) [eq:C11] at an index `k ≥ a₀ ≥ C_s K`:
`e^{−c D} + V⁻¹ E‖Q_k − P_k ∗ d(0)‖₁ + (ℬ^{−50} + ε + e^{−T}) V⁻¹ ∫_0^T E d ≤
(4 + C) K⁴ e^{−50h}`, with the gap at time zero bounded by the fourth moment and the energy. -/
private theorem spr_rest (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    (hncp : 0 < e.ncp) {K ℬ af Cs T κc q ε : ℝ} (hK : 3 ≤ K)
    (hsc : Scales K ℬ af Cs T e.τ e.N) (hst : StageHyp e K ℬ af T κc q ε)
    (h50 : 50 ≤ Real.log ℬ) (hKh : 100 * Real.log ℬ ≤ K) {a₀ k : ℕ}
    (ha₀ : Cs * K ≤ a₀) (hk : a₀ ≤ k) {Csi : ℝ} (hCsi : 0 < Csi)
    (hSI : ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
          ∑ j, kerP e.N k x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law ≤
        Csi / ((2 : ℝ) ^ k * (e.N : ℝ) ^ 2) *
          Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
            ∫ w, transEnergy (e.initial w) ∂e.law))
    {cD : ℝ} (hcD : 50 * Real.log (ℬ) ≤ cD) :
    Real.exp (-cD) + (∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
          ∑ j, kerP e.N k x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law) +
      (ℬ ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ *
        (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) ≤
      (4 + Csi) * K ^ 4 * Real.exp (-(50 * Real.log (ℬ))) := by
  set h := Real.log (ℬ)
  have hBpos : 0 < ℬ := (by positivity : 0 < K ^ 4).trans_le hsc.box_ge
  have hTK := hsc.time_le
  have hKT := hsc.time_ge
  have hτ0 := hsc.tau_pos
  have haf := hsc.af_pos
  have hF4 := hst.fourth
  have hrp : ∀ y, ℬ ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hh0 : 0 < h := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hτ1 : e.τ < 1 := hsc.tau_le.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have hK1 : 1 ≤ K := by linarith
  have hK1' : 0 < K := by linarith
  set u := Real.exp (-(50 * h))
  have hu0 : 0 < u := Real.exp_pos _
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
  -- the first term
  have t1 : Real.exp (-cD) ≤ u := Real.exp_le_exp.2 (by linarith)
  -- the initial gap
  have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    positivity
  have hc0 : ∀ i j : Site e.N, 0 ≤ chordSq e.N i j := fun i j => by
    rw [← siteVec_dist_sq]; positivity
  have hF40 : 0 ≤ ∫ w, fourthEnergy (e.initial w) ∂e.law := integral_nonneg fun w =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (si_W_nonneg _ i j) (sq_nonneg _)
  have hE00 : 0 ≤ ∫ w, transEnergy (e.initial w) ∂e.law := integral_nonneg fun w =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (hc0 i j)
  have hE0 := spr_energy0_le e hncp hτ0 hτ1 hT0 hst.fsup_le
  have hsq : Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
      ∫ w, transEnergy (e.initial w) ∂e.law) ≤ (e.N : ℝ) ^ 2 * (K * Real.exp (af * K / 2)) := by
    have e1 : (∫ w, fourthEnergy (e.initial w) ∂e.law) * ∫ w, transEnergy (e.initial w) ∂e.law =
        ((e.N : ℝ) ^ 2) ^ 2 * ((((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law) *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law)) := by
      have : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      field_simp
    have e2 : (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law) *
        (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law) ≤
        (K * Real.exp (af * K / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      have : ((2 : ℕ) : ℝ) * (af * K / 2) = af * K := by push_cast; ring
      rw [this, mul_comm (K ^ 2)]
      exact mul_le_mul hF4 hE0 (by positivity) (Real.exp_pos _).le
    rw [e1]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left e2 (by positivity))).trans ?_
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hpk : Real.exp ((af + 1) * K) ≤ (2 : ℝ) ^ k :=
    (spr_two_pow (by linarith) hsc.first ha₀).trans (pow_le_pow_right₀ (by norm_num) hk)
  have t2 : ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
      ∑ j, kerP e.N k x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law ≤ Csi * K * u := by
    refine hSI.trans ?_
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    calc Csi / ((2 : ℝ) ^ k * (e.N : ℝ) ^ 2) * Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
          ∫ w, transEnergy (e.initial w) ∂e.law)
        ≤ Csi / ((2 : ℝ) ^ k * (e.N : ℝ) ^ 2) * ((e.N : ℝ) ^ 2 * (K * Real.exp (af * K / 2))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Csi * K * (Real.exp (af * K / 2) / 2 ^ k) := by
          have : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
          field_simp
      _ ≤ Csi * K * (Real.exp (af * K / 2) / Real.exp ((af + 1) * K)) := by
          gcongr
      _ = Csi * K * Real.exp (-((af / 2 + 1) * K)) := by
          rw [← Real.exp_sub]; congr 2; ring
      _ ≤ Csi * K * u := by
          gcongr; exact Real.exp_le_exp.2 (by nlinarith [mul_pos haf hK1'])
  -- the energy integral
  have hEn : ((e.N : ℝ) ^ 2)⁻¹ *
      (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) =
      ∫ s in (0 : ℝ)..T, e.energy s := by
    rw [← intervalIntegral.integral_const_mul]; rfl
  obtain ⟨hD0, hD, -, -⟩ := 
    spatialInputs_energy e hncp hτ0 hτ1 hst.eps_nonneg hst.incident hst.fsup_le hT0 le_rfl
  have hDK : ∫ s in (0 : ℝ)..T, e.energy s ≤ K ^ 4 := hD.trans (by nlinarith)
  have hc3 : ℬ ^ (-50 : ℝ) + ε + Real.exp (-T) ≤ 3 * u := by
    have a1 : ℬ ^ (-50 : ℝ) = u := by rw [hrp]; congr 1; ring
    have a2 : ε ≤ u := hst.eps_le.trans (by rw [hrp]; exact Real.exp_le_exp.2 (by linarith))
    have a3 : Real.exp (-T) ≤ u := Real.exp_le_exp.2 (by linarith)
    linarith
  have t3 : (ℬ ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ *
      (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) ≤
      3 * u * K ^ 4 := by
    rw [mul_assoc, hEn]
    exact mul_le_mul hc3 hDK hD0 (by positivity)
  have : Csi * K * u ≤ Csi * K ^ 4 * u := by
    have : K ≤ K ^ 4 := le_self_pow₀ hK1 (by norm_num)
    gcongr
  nlinarith

/-- The closing arithmetic of (56.6) [eq:C21]: with `n_S ≤ m + 1 ≤ 2(1 + log N)` and `K⁴ ≤ e^h`,
the sum over the indices is at most `(10/c²)(C(5 + C') + 1)(1 + log N)(ε_H + e^{−10h})`. -/
private theorem spr_crowd_arith {ca Cd Csi K h εH lN : ℝ} {m nS : ℕ}
    (hca0 : 0 < ca) (hCd : 0 < Cd) (hCsi : 0 < Csi) (h50 : 50 ≤ h)
    (hεH : 0 ≤ εH) (hlN : (m : ℝ) + 1 ≤ 2 * (1 + lN)) (hnS : nS ≤ m + 1)
    (hK4 : K ^ 4 ≤ Real.exp h) :
    5 / ca ^ 2 * (nS * (Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) +
      Real.exp (-(10 * h)))) ≤
    10 / ca ^ 2 * (Cd * (5 + Csi) + 1) * (1 + lN) * (εH + Real.exp (-(10 * h))) := by
  have hnS' : (nS : ℝ) ≤ 2 * (1 + lN) := le_trans (by exact_mod_cast hnS) hlN
  have hn0 : (0 : ℝ) ≤ nS := Nat.cast_nonneg _
  set v := Real.exp (-(10 * h))
  have hv0 : 0 < v := Real.exp_pos _
  have p1 : K ^ 4 * Real.exp (-(50 * h)) ≤ v := by
    refine (mul_le_mul_of_nonneg_right hK4 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have p2 : Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) + v ≤
      (Cd * (5 + Csi) + 1) * (εH + v) := by
    have q1 : Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) ≤ Cd * (4 + Csi) * v := by
      calc _ = Cd * (4 + Csi) * (K ^ 4 * Real.exp (-(50 * h))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p1 (by positivity)
    have q2 : 0 ≤ Cd * (4 + Csi) * εH := by positivity
    have q3 : 0 ≤ Cd * v := by positivity
    have e1 : (Cd * (5 + Csi) + 1) * (εH + v) = Cd * εH + Cd * (4 + Csi) * v + v +
        (Cd * (4 + Csi) * εH + Cd * v + εH) := by ring
    linarith
  have hX : 0 ≤ (Cd * (5 + Csi) + 1) * (εH + v) := by positivity
  calc _ ≤ 5 / ca ^ 2 * (2 * (1 + lN) * ((Cd * (5 + Csi) + 1) * (εH + v))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left p2 hn0).trans (mul_le_mul_of_nonneg_right hnS' hX)
    _ = _ := by ring

end Bounds

/-! ### The loss bound -/

section Loss

/-- The loss of the kernel in §56.3 [sub:decay-3]: (55.2) [eq:C12] with `A = ℬ²` at every offset,
integrated over the offset, with the copy-count threshold fixed before the experiment. -/
private theorem spr_loss {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CH c₀ : ℝ, 0 < CH ∧ 0 < c₀ ∧ ∀ c₁ : ℝ, 0 < c₁ → ∀ K ℬ : ℝ, 3 ≤ K →
    50 ≤ Real.log ℬ → c₀ * c₁ ≤ Real.log ℬ → 100 * Real.log ℬ ≤ K →
    ∀ (af Cs T τ : ℝ) (N : ℕ) [NeZero N] (sig Astar : ℝ), 0 < sig → 0 < Astar →
    Scales K ℬ af Cs T τ N → ∀ m : ℕ, (2 : ℝ) ^ m ≤ N →
    ∀ (C₀ L : ℝ) (g : ℝ × ℝ → ℝ), TorusDensity N C₀ L g →
    ∀ κc q ε D Z : ℝ, 0 ≤ Z → Z ≤ c₁ * K →
    ∃ n₀ : ℕ, ∀ e : Removal, e.IsRegular → e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar →
      e.τ = τ → n₀ ≤ e.ncp → StageHyp e K ℬ af T κc q ε →
      ∃ hν : IsProbabilityMeasure e.shift, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ∀ a₀ : ℕ, Cs * K ≤ a₀ → ∀ b₀ : ℝ → ℝ, LipschitzWith (1 / 16 : ℝ).toNNReal b₀ →
      (∀ s z, 0 ≤ z → z ≤ Z → (a₀ : ℝ) + 2 * Real.log ℬ ^ 3 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log ℬ ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set (e.GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep e hν gr 𝒜 jt m ℬ D Z b₀ g
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤
          CH * X.FF + ℬ ^ (-5 : ℝ) := by
  obtain ⟨CE, hCE, hEL⟩ := entropy_link hχ 15 (by norm_num)
  refine ⟨5 * CE, 30 * CE, by positivity, by positivity, fun c₁ hc₁ K ℬ hK h50 hcB hKh af Cs T τ
    N _ sig Astar hsig hAstar hsc m hm C₀ L g hg κc q ε D Z hZ0 hZ => ?_⟩
  have hK1 : 1 ≤ K := by linarith
  have hBpos : 0 < ℬ := (by positivity : 0 < K ^ 4).trans_le hsc.box_ge
  have hKT := hsc.time_ge
  set h := Real.log ℬ with hh
  have hrp : ∀ y, ℬ ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hB : ℬ = Real.exp h := (Real.exp_log hBpos).symm
  have hh0 : 0 < h := by linarith
  set η := Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)) with hη
  have hη0 : 0 < η := by positivity
  set A := (ℬ ^ (-2 : ℝ))⁻¹ with hAdef
  have hA : A = Real.exp (2 * h) := by rw [hAdef, hrp, ← Real.exp_neg]; congr 1; ring
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_exp (by linarith)
  obtain ⟨n₁, hn₁⟩ := hEL N sig Astar τ hsig hAstar T A (1 / 16) (by linarith) hA1
    (by norm_num) hsc.tau_pos hsc.tau_le η hη0
  refine ⟨max n₁ 1, fun e hreg hχe hNe hsige hAe hτe hncp hst => ?_⟩
  obtain ⟨hν, h₀, hh₀, H⟩ := hn₁ e hreg hχe hNe hsige hAe hτe (le_of_max_le_left hncp)
  subst hNe hsige hAe hτe
  have := hreg
  refine ⟨hν, h₀, hh₀, fun ng gr hgr jt hjt a₀ ha₀ b₀ hb₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X
  have := hν
  have hncp' : 0 < e.ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  have hτ0 := hsc.tau_pos
  have hτ1 : e.τ < 1 := hsc.tau_le.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have ht₀ : 0 ≤ clockTime gr jt := si_time_nonneg gr jt
  have ht₀T : clockTime gr jt ≤ T := hgr.2 ▸ si_time_mono gr hjt
  have hβ0 : 0 < 1 / h := by positivity
  have hl2 := Real.log_two_gt_d9
  have hβ8 : 1 / h ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hh0]; nlinarith
  have hβ2 : 1 / h ≤ Real.log 2 / 2 := by linarith
  have hψ := spr_logLip hβ0 (by linarith [Real.log_two_lt_d9] : 1 / h ≤ 2)
  have hsp := isSpreadKernel_gKer hm hg
  set ψ : ℝ → ℝ := fun v => 1 / h / 2 * Real.exp (-(1 / h * |v|)) with hψdef
  set G : ℝ × ℝ → Site e.N → ℝ := fun y i =>
    gKer e.N (m + 1) g y (siteEmb i) with hGdef
  set FL : Matrix (Site e.N) (Site e.N) ℂ →
      (Site e.N → ℝ) → ℝ → ℝ := fun S G b =>
    lossPmax A S fun i k => G i * profU ψ b
      ‖siteVec e.N i - siteVec e.N k‖ with hFL
  set FW : Matrix (Site e.N) (Site e.N) ℂ →
      (Site e.N → ℝ) → ℝ → ℝ := fun S G b =>
    wEnergy S fun i k => G i * profU ψ b
      ‖siteVec e.N i - siteVec e.N k‖ with hFW
  obtain ⟨hLb, hLi, -, hLe, -⟩ := spr_node e hν gr 𝒜 h𝒜 hjt m ℬ D
    hZ0 b₀ g FL
    fun s => (spr_good e gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).2.1 A hA1
  obtain ⟨hWb, hWi, hWn, hWe, -⟩ := spr_node e hν gr 𝒜 h𝒜 hjt m ℬ D
    hZ0 b₀ g FW
    fun s => (spr_good e gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).1
  have hX1 : X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) =
      X.brk (fun q z => FL (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX2 : X.FF = X.brk (fun q z => FW (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  rw [hX1, hX2]
  simp only [X]
  rw [hLb, hWb]
  set Eb := 15 * CE * h * K ^ 4 * Real.exp (-(25 * h)) + η with hEb
  have hℓ0 : 0 ≤ Real.log (2 + A) := Real.log_nonneg (by linarith)
  have hℓ : Real.log (2 + A) ≤ 2 * h + 2 := by
    rw [Real.log_le_iff_le_exp (by linarith), show 2 * h + 2 = 2 + 2 * h by ring, Real.exp_add,
      ← hA]
    have := Real.add_one_le_exp 2
    nlinarith
  have hpt : ∀ z ∈ Set.Icc 0 Z,
      e.cInt hν gr 𝒜 (fun k y ω =>
        FL (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
        (fun i => gKer e.N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt ≤
      5 * CE * e.cInt hν gr 𝒜 (fun k y ω =>
        FW (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
        (fun i => gKer e.N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt + Eb := by
    rintro z ⟨hz0, hzZ⟩
    have hbL : ∀ s ∈ Set.Icc 0 (clockTime gr jt), b₀ s + z ≤ Real.logb 2 ((2 : ℝ) ^ m) := by
      intro s _
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      have := (hwin s z hz0 hzZ).2
      have : 0 ≤ h ^ 3 := by positivity
      linarith
    have HE := (H ng gr hgr jt hjt ((2 : ℝ) ^ m) (1 / h) (fun s => b₀ s + z) ψ G
      (one_le_pow₀ (by norm_num)) hm hsp (spr_lip_add hb₀ z) hbL hβ0 hβ2 hψ 𝒜 h𝒜).2.2
    obtain ⟨hD0, hD4, hE0, hEle, hI⟩ := spr_errs e hncp' hK hsc hst h50 hKh ht₀ ht₀T ha₀
      (b := fun s => b₀ s + z) (hwin 0 z hz0 hzZ).1
    have hξ := spr_profTail_le (β := 1 / h) (γ := 3 * h ^ 3) (L₀ := (2 : ℝ) ^ m)
      (t₀ := clockTime gr jt) hβ0 (b := fun s => b₀ s + z) fun s hs => by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        linarith [(hwin s z hz0 hzZ).2]
    have hξ' : profTail ψ (fun s => b₀ s + z) ((2 : ℝ) ^ m) (clockTime gr jt) ≤
        Real.exp (-(50 * h)) := by
      refine hξ.trans ?_
      have e3 : 1 / h * (3 * h ^ 3) = 3 * h ^ 2 := by field_simp
      rw [e3]
      have h1 : 1 / h / 2 ≤ 1 := by rw [div_div, div_le_one (by positivity)]; linarith
      calc 1 / h / 2 * Real.exp (-(3 * h ^ 2)) ≤ 1 * Real.exp (-(3 * h ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ Real.exp (-(50 * h)) := by
          rw [one_mul]
          have : 0 ≤ h * (3 * h - 50) := mul_nonneg hh0.le (by linarith)
          exact Real.exp_le_exp.2 (by linarith)
    rw [hrp] at hEle hI
    have harith := spr_err_arith h50 hK1 hCE hℓ0 hℓ hD0 hD4 hEle hI hξ'
    have hsym : e.cInt hν gr 𝒜 (fun k y ω => wEnergy (e.nodeS ω k)
        (symWeight ψ (fun s => b₀ s + z) G (clockTime gr k) y)) jt =
        e.cInt hν gr 𝒜 (fun k y ω => FW (e.nodeS ω k)
          (fun i => gKer e.N (m + 1) g y (siteEmb i))
          (b₀ (clockTime gr k) + z)) jt :=
      spr_cInt_congr e hν gr 𝒜 jt _ _ fun k _ y => by
        filter_upwards [spr_node_symm e hν gr hτ0.le hτ1.le k] with ω hω
        exact (oneWeight_energy hω _ _ _ _ _).symm
    rw [hLe z, hWe z]
    refine HE.trans ?_
    rw [hsym]
    have hc5 : CE * (1 + Real.log (2 + A) * (1 / h) * (1 + 1 / 16)) ≤ 5 * CE := by
      have : Real.log (2 + A) * (1 / h) ≤ 3 := by
        rw [mul_one_div, div_le_iff₀ hh0]; linarith
      calc CE * (1 + Real.log (2 + A) * (1 / h) * (1 + 1 / 16)) ≤ CE * 5 :=
            mul_le_mul_of_nonneg_left (by linarith) hCE.le
        _ = 5 * CE := by ring
    have hWn' := hWn z
    rw [hWe z] at hWn'
    have := mul_le_mul_of_nonneg_right hc5 hWn'
    linarith
  have hFF0 : 0 ≤ ∫ z in (0 : ℝ)..Z, e.cInt hν gr 𝒜 (fun k y ω =>
      FW (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
        (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hWn z
  have hmono := intervalIntegral.integral_mono_on hZ0 hLi
    ((hWi.const_mul (5 * CE)).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hWi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hmono
  have hZE := spr_Z_arith (P := 15 * CE) h50 hK1 hc₁ hZ (by positivity) (by linarith)
    (hB ▸ hsc.box_ge)
  rw [hrp]
  have : h * (-5 : ℝ) = -(5 * h) := by ring
  rw [this]
  linarith

end Loss

/-! ### The crowded mass (56.6) [eq:C21] -/

section Crowd

variable (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The centre average of the crowded mass (56.6) [eq:C21] at one node: at most
`V⁻¹ Σ_k 5c⁻² ψ(n − b) E Σ_r R_n² α_r q_r(R_n)² 1{K D < 𝒩_r(R_n; A, δ')}`, `n = k + G'`, over the
stage indices `k` whose window contains the node. -/
private theorem spr_crowd_node [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {β b h a A δ δ' Kap D ca : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (hca0 : 0 < ca) (hδ : δ' ≤ δ)
    (hca : ∀ (S : Matrix (Site e.N) (Site e.N) ℂ) j, IsBroad S β b a j →
      ca ≤ rowQR (scatW S) (rowRadius S β b j) j)
    {s : Finset ℕ} {G' : ℕ} (i : ℕ) (J : ℕ → ℕ)
    (hwin : ∀ n : ℤ, |(n : ℝ) - b| ≤ 16 * h ^ 2 → ∃ k ∈ s, ((k + G' : ℕ) : ℤ) = n ∧
      |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2)
    (hJ : ∀ k ∈ s, |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2 → i < J k) :
    e.cAvg hν gr 𝒜 (fun y ω => fsCrowd (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω i else 1)
      (fun j => gKer e.N (m + 1) g y (siteEmb j)) β b h a A δ Kap D) ≤
    ((e.N : ℝ) ^ 2)⁻¹ * ∑ k ∈ s,
      (if i < J k then 5 / ca ^ 2 * fsPsi β b ((2 : ℝ) ^ (k + G')) else 0) *
      ∫ ω, ∑ r, ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha (e.nodeS ω i) r *
        rowQR (scatW (e.nodeS ω i)) (2 ^ (k + G')) r ^ 2 *
        (if Kap * D < localAp (scatW (e.nodeS ω i)) (2 ^ (k + G')) A δ' r then 1 else 0)
        ∂e.gridLaw hν gr := by
  classical
  have := spatialInputs_grid_fin e hν gr
  set S : e.GridΩ ng → Matrix (Site e.N) (Site e.N) ℂ := fun ω =>
    if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω i else 1 with hS
  have hSm : ∀ a b, Measurable fun ω => S ω a b := spatialInputs_gS_meas e i
  have hSU : ∀ ω, S ω ∈ unitaryGroup (Site e.N) ℂ := fun ω =>
    (spatialInputs_gS_unitary e hτ0 hτ1 ω i).1
  set Y : ℕ → Site e.N → Matrix (Site e.N) (Site e.N) ℂ → ℝ := fun k r M =>
    ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha M r * rowQR (scatW M) (2 ^ (k + G')) r ^ 2 *
      (if Kap * D < localAp (scatW M) (2 ^ (k + G')) A δ' r then 1 else 0) with hY
  have hYg := fun k r => spr_Y_good hSm hSU (k + G') (Kap * D) A δ' r
  set c : ℕ → ℝ := fun k =>
    if i < J k then 5 / ca ^ 2 * fsPsi β b ((2 : ℝ) ^ (k + G')) else 0 with hc
  have hβ2 : β ≤ 2 := by have := Real.log_two_lt_d9; linarith
  have hc0 : ∀ k, 0 ≤ c k ∧ c k ≤ 5 / ca ^ 2 := fun k => by
    simp only [hc]; split_ifs
    · have hψ := spr_psi_bd hβ hβ2 b ((2 : ℝ) ^ (k + G'))
      exact ⟨mul_nonneg (by positivity) hψ.1, mul_le_of_le_one_right (by positivity) hψ.2⟩
    · exact ⟨le_rfl, by positivity⟩
  have hYi : ∀ k r, Integrable (fun ω => Y k r (S ω)) (e.gridLaw hν gr) := fun k r =>
    Integrable.of_bound (hYg k r).1.aestronglyMeasurable _ (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hYg k r).2 ω).1]; exact ((hYg k r).2 ω).2)
  have hsp := isSpreadKernel_gKer hm hg
  have h1 := spr_cAvg_spread e hν gr 𝒜 hsp
    (fun y ω => fsCrowd (S ω) (fun j => gKer e.N (m + 1) g y (siteEmb j)) β b h a A δ Kap D)
    (fun j ω => ∑ k ∈ s, c k * Y k j (S ω))
    (fun j => Finset.measurable_sum _ fun k _ => measurable_const.mul (hYg k j).1)
    (B := ∑ k ∈ s, 5 / ca ^ 2 * (((2 : ℝ) ^ (k + G')) ^ 2 * (Fintype.card (Site e.N) * 4) *
      (Fintype.card (Site e.N) : ℝ) ^ 2))
    (fun j ω => ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k).1 ((hYg k j).2 ω).1,
      Finset.sum_le_sum fun k _ => mul_le_mul (hc0 k).2 ((hYg k j).2 ω).2 ((hYg k j).2 ω).1
        (by positivity)⟩)
    (fun y ω => ?_)
  · refine h1.trans (le_of_eq ?_)
    congr 1
    have e1 : ∀ j, ∫ ω, ∑ k ∈ s, c k * Y k j (S ω) ∂e.gridLaw hν gr =
        ∑ k ∈ s, c k * ∫ ω, Y k j (S ω) ∂e.gridLaw hν gr := fun j => by
      rw [integral_finsetSum _ fun k _ => (hYi k j).const_mul _]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun r _ => hYi k r]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [spr_guard e hν gr i] with ω hω
    simp only [hY, hS, hω]
  · have hG0 : ∀ j : Site e.N, 0 ≤ gKer e.N (m + 1) g y (siteEmb j) := fun j =>
      And.left (si_G_bound hg (m + 1) y (siteEmb j))
    refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
    · split_ifs
      · exact mul_nonneg (mul_nonneg (hG0 j) (si_alpha_nonneg _ _)) (spr_E_nonneg _ hβ.le _ _)
      · exact le_rfl
    refine (spr_crowd_pt (S := S ω) (b := b) (h := h) (a := a) (A := A) (δ := δ) (δ' := δ')
      (Kap := Kap) (D := D) (s := s) (G' := G') hG0 hβ hβ8 hca0 hδ (hca (S ω))
      (P := fun k => |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2) hwin).trans ?_
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k hk => ?_) (hG0 j)
    by_cases hP : |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2
    · rw [ite_eq_left hP]
      have : c k = 5 / ca ^ 2 * fsPsi β b ((2 : ℝ) ^ (k + G')) := by
        simp only [hc]; exact ite_eq_left (hJ k hk hP)
      rw [this]
    · rw [ite_eq_right hP]
      exact mul_nonneg (hc0 k).1 ((hYg k j).2 ω).1

end Crowd

section CrowdMain

/-- (56.6) [eq:C21] at the step data, by (55.1) [eq:C11] at every index `a₀ ≤ k ≤ m − G'` whose
window meets the curve: the crowded mass is at most a multiple of `(1 + log N)(ε_H + ℬ^{−10})`,
with `ε_H` the excess at an earlier index `a' ≤ a₀` and the level `H'`. The profile is integrated
over the offset, so there is no factor `Z`. -/
private theorem spr_crowd {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A δ Cht : ℝ) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hCht : 0 < Cht) :
    ∃ Kap Cc : ℝ, 0 < Kap ∧ 0 < Cc ∧ ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ K₁ q₁ : ℝ, ∀ a ca : ℝ, 0 < ca →
    (∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N), 0 < β →
      β ≤ Real.log 2 / 8 → IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j) →
    ∀ K ℬ : ℝ, K₁ ≤ K → 3 ≤ K →
    3 * G₀ + 50 ≤ Real.log ℬ → q₁ * Real.log ℬ ≤ Real.log ℬ ^ 2 * Real.log K →
    100 * Real.log ℬ ≤ K →
    ∀ (af Cs T τ : ℝ) (N : ℕ) [NeZero N] (sig Astar : ℝ), 0 < sig → 0 < Astar →
    Scales K ℬ af Cs T τ N →
    ∀ a' a₀ : ℕ, Cs * K ≤ a' → a' ≤ a₀ → ∀ H' D : ℝ, 0 < H' → Width K ℬ Cht H' D →
    ∀ m : ℕ, m ≤ topIndex T → (2 : ℝ) ^ m ≤ N →
    ∀ (C₀ L : ℝ) (g : ℝ × ℝ → ℝ), TorusDensity N C₀ L g → ∀ κc q ε Z : ℝ, 0 ≤ Z →
    ∃ n₀ : ℕ, ∀ e : Removal, e.IsRegular → e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar →
      e.τ = τ → n₀ ≤ e.ncp → StageHyp e K ℬ af T κc q ε →
      ∀ hν : IsProbabilityMeasure e.shift,
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ T →
      ∀ jt : ℕ, jt ≤ ng → ∀ b₀ : ℝ → ℝ,
      (∀ s z, 0 ≤ s → s ≤ clockTime gr jt → 0 ≤ z → z ≤ Z →
        (a₀ : ℝ) + 2 * Real.log ℬ ^ 3 + s / 16 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log ℬ ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set (e.GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep e hν gr 𝒜 jt m ℬ D Z b₀ g
        X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A δ Kap
          X.D) ≤
          10 / ca ^ 2 * Cc * (1 + Real.log e.N) *
            (stageExcess (stageObs e gr ℬ G₀) (topIndex T) T a' H' + ℬ ^ (-10 : ℝ)) := by
  obtain ⟨Kd, cd, Cd, hKd, hcd, hCd, hAA⟩ := active_aperture hχ A (min δ (1 / 2)) Cht hA
    (lt_min hδ (by norm_num)) (min_lt_of_right_lt (by norm_num)) hCht
  obtain ⟨Csi, hCsi, hSI⟩ := sphere_initial
  refine ⟨Kd, Cd * (5 + Csi) + 1, hKd, by positivity, fun G₀ hG₀ => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hAA G₀ hG₀
  refine ⟨K₁, 50 / cd, fun a ca hca0 hca K ℬ hKK hK h50 hq₁ hKh af Cs T τ N _ sig Astar hsig
    hAstar hsc a' a₀ ha' haa H' D hH0 hWd m hmT hm C₀ L g hg κc q ε Z hZ0 => ?_⟩
  have hBpos : 0 < ℬ := (by positivity : 0 < K ^ 4).trans_le hsc.box_ge
  have hKT := hsc.time_ge
  have haK : Cs * K ≤ a₀ := ha'.trans (by exact_mod_cast haa)
  set h := Real.log ℬ with hh
  have hrp : ∀ y, ℬ ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hh0 : 0 < h := by linarith
  have h50' : 50 ≤ h := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hl2 := Real.log_two_gt_d9
  set G' := ⌈2 * G₀ * Real.logb 2 ℬ⌉₊ with hG'
  have hG'le : (G' : ℝ) ≤ 3 * G₀ * h + 1 := by
    have hlb : Real.logb 2 ℬ = h / Real.log 2 := rfl
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * G₀ * Real.logb 2 ℬ by
      rw [hlb]; have : 0 < Real.log 2 := by linarith
      positivity)).le
    have hGh0 : 0 ≤ G₀ * h := by positivity
    have h2 : 2 * G₀ * Real.logb 2 ℬ ≤ 3 * G₀ * h := by
      rw [hlb, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 3 * Real.log 2 by linarith) hGh0]
    linarith
  have hGh : 16 * h ^ 2 + G' + 2 ≤ 2 * h ^ 3 := by
    have a1 : (3 * G₀ + 50) * h ^ 2 ≤ h * h ^ 2 := mul_le_mul_of_nonneg_right (by linarith)
      (sq_nonneg h)
    have a2 : 3 * G₀ * h ≤ 3 * G₀ * h ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have a3 : 1 ≤ h ^ 2 := by nlinarith
    have a4 : 0 ≤ h ^ 3 := by positivity
    nlinarith
  set s := Finset.Icc a₀ (m - G') with hs
  have ha₀1 : 1 ≤ a₀ := by
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h3 : 1 < Cs := by
      have := hsc.first
      have := hsc.af_pos
      by_contra hle
      nlinarith
    have h4 : 1 * 1 ≤ Cs * K := mul_le_mul h3.le hK1 zero_le_one (by linarith)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ a₀)
  have hkm : ∀ k ∈ s, a₀ ≤ k ∧ k + G' ≤ m := fun k hk => by
    have := Finset.mem_Icc.1 hk; omega
  have hpow : ∀ k ∈ s, (2 : ℝ) ^ (k + G') ≤ N := fun k hk =>
    (pow_le_pow_right₀ (by norm_num) (hkm k hk).2).trans hm
  set η := Real.exp (-(10 * h)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hT0' : 0 ≤ T := by linarith
  have hβ0 : 0 < 1 / h := by positivity
  have hβ8 : 1 / h ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hh0]
    have := mul_le_mul_of_nonneg_left hl2.le hh0.le
    linarith
  have hlN : (m : ℝ) + 1 ≤ 2 * (1 + Real.log N) := by
    have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log N := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at h1
    have : (m : ℝ) * (1 / 2) ≤ m * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    linarith
  have hD0 : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le hH0 hWd.level) hCht.le
  have hcD : 50 * h ≤ cd * D := by
    have h1 := mul_le_mul_of_nonneg_left (hq₁.trans hWd.large) hcd.le
    rwa [show cd * (50 / cd * h) = 50 * h by field_simp] at h1
  obtain ⟨n₁, hn₁⟩ := spr_fin_grid (T := T) s
    (P := fun e => e.IsRegular ∧ e.χ = χ ∧ e.N = N ∧ e.sig = sig ∧ e.Astar = Astar ∧ e.τ = τ ∧
      e.Incident κc q ε T)
    (Q := fun e => IsProbabilityMeasure e.shift)
    (R := fun k e hν ng gr => ∀ j ≤ ng,
      (∑ i ∈ Finset.range j, clockStep gr i * (((e.N : ℝ) ^ 2)⁻¹ *
        ∫ ω, (∑ r, ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha (e.nodeS ω i) r *
          rowQR (scatW (e.nodeS ω i)) (2 ^ (k + G')) r ^ 2 *
          if Kd * D < localAp (scatW (e.nodeS ω i)) (2 ^ (k + G')) A (min δ (1 / 2)) r
            then 1 else 0) ∂e.gridLaw hν gr)) ≤
        Cd * (e.retainExcess hν gr ℬ G₀ k j H' + Real.exp (-(cd * D)) +
          (∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
              ∑ r, kerP e.N k x (siteEmb r) * siteEnergy (e.initial w) r) ∂e.law) +
          (ℬ ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ *
            (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s)) + η)
    fun k hk => by
    obtain ⟨n₀, hn₀⟩ := hK₁ K ℬ hKK af Cs T τ N sig Astar hsig hAstar hsc (k + G') k (hpow k hk)
      rfl H' D hH0 hWd η hη0 κc q ε
    exact ⟨n₀, fun e hP hn => hn₀ e hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1
      hn hP.2.2.2.2.2.2⟩
  refine ⟨max n₁ 1, fun e hreg hχe hNe hsige hAe hτe hncp hst hν => ?_⟩
  obtain ⟨h₀, hh₀, HA⟩ := hn₁ e ⟨hreg, hχe, hNe, hsige, hAe, hτe, hst.incident⟩
    (le_of_max_le_left hncp) hν
  subst hNe hsige hAe hτe
  have := hreg
  have hτ0 := hsc.tau_pos
  have hτ1 : e.τ < 1 := hsc.tau_le.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  refine ⟨h₀, hh₀, fun ng gr hgr jt hjt b₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X
  have := hν
  have hncp' : 0 < e.ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  have htT : clockTime gr jt ≤ T := hgr.1.2 ▸ si_time_mono gr hjt
  set J : ℕ → ℕ := fun k => gridIdx gr (min T (16 * ((k - a' : ℕ) : ℝ))) with hJdef
  have hJ : ∀ k, J k ≤ ng ∧ clockTime gr (J k) = min T (16 * ((k - a' : ℕ) : ℝ)) :=
    fun k => spr_stage_node gr hgr a' k
  set x : ℕ → ℕ → ℝ := fun i k => clockStep gr i * (((e.N : ℝ) ^ 2)⁻¹ *
    ∫ ω, (∑ r, ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha (e.nodeS ω i) r *
      rowQR (scatW (e.nodeS ω i)) (2 ^ (k + G')) r ^ 2 *
      if Kd * D < localAp (scatW (e.nodeS ω i))
        (2 ^ (k + G')) A (min δ (1 / 2)) r then 1 else 0) ∂e.gridLaw hν gr)
    with hxdef
  have hx0 : ∀ i k, 0 ≤ x i k := fun i k => mul_nonneg (si_step_nonneg gr i)
    (mul_nonneg (by positivity) (integral_nonneg fun ω => Finset.sum_nonneg fun r _ => by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (si_alpha_nonneg _ _))
        (sq_nonneg _)) ?_
      split_ifs <;> norm_num))
  set FC : Matrix (Site e.N) (Site e.N) ℂ →
      (Site e.N → ℝ) → ℝ → ℝ := fun S G b =>
    fsCrowd S G (1 / h) b h a A δ Kd (D) with hFC
  obtain ⟨hCb, hCi, -, -, -⟩ := spr_node e hν gr 𝒜 h𝒜 hjt m ℬ
    (D) hZ0 b₀ g FC fun s =>
      (spr_good e gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).2.2 h a A δ Kd
        (D)
  have hX : X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A δ Kd
      X.D) = X.brk (fun q z => FC (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  rw [hX]
  simp only [X]
  rw [hCb]
  have hJr : ∀ k ∈ s, a' ≤ k := fun k hk => haa.trans (hkm k hk).1
  set ψ : ℕ → ℕ → ℝ → ℝ := fun i k z =>
    fsPsi (1 / h) (b₀ (clockTime gr i) + z) ((2 : ℝ) ^ (k + G')) with hψdef
  have hβ2 : 1 / h ≤ 2 := by linarith [Real.log_two_lt_d9]
  have hψ0 : ∀ i k z, 0 ≤ ψ i k z := fun i k z => (spr_psi_bd hβ0 hβ2 _ _).1
  have hψi : ∀ i k, IntervalIntegrable (ψ i k) volume 0 Z := fun i k =>
    (spr_psi_cont _ _ _).intervalIntegrable _ _
  -- the bound at one offset keeps the profile
  have hz : ∀ z ∈ Set.Icc 0 Z, e.cInt hν gr 𝒜 (fun k y ω =>
      FC (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
        (fun i => gKer e.N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt ≤
      ∑ k ∈ s, ∑ i ∈ Finset.range (J k), 5 / ca ^ 2 * x i k * ψ i k z := by
    rintro z ⟨hz0, hzZ⟩
    unfold Removal.cInt
    have hi : ∀ i ∈ Finset.range jt, clockStep gr i * e.cAvg hν gr 𝒜 (fun y ω =>
        FC (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω i else 1)
          (fun j => gKer e.N (m + 1) g y (siteEmb j))
          (b₀ (clockTime gr i) + z)) ≤
        ∑ k ∈ s, if i < J k then 5 / ca ^ 2 * x i k * ψ i k z else 0 := by
      intro i hi
      have hij : i < jt := Finset.mem_range.1 hi
      have hti0 := si_time_nonneg gr i
      have htij : clockTime gr i < clockTime gr jt := si_time_lt gr hij hjt
      obtain ⟨hw1, hw2⟩ := hwin (clockTime gr i) z hti0 htij.le hz0 hzZ
      obtain ⟨hH1', hH2'⟩ := spr_hwin (a₀ := a₀) (m := m) (G' := G') hh0.le hGh hw1 hw2 hti0
      have hJi : ∀ k ∈ s, |((k + G' : ℕ) : ℝ) - (b₀ (clockTime gr i) + z)| ≤ 16 * h ^ 2 →
          i < J k := fun k _ hP => by
        obtain ⟨-, hlt⟩ := hH2' k hP
        have hle : ((k - a₀ : ℕ) : ℝ) ≤ ((k - a' : ℕ) : ℝ) :=
          Nat.cast_le.2 (Nat.sub_le_sub_left haa k)
        have hlt' : clockTime gr i < clockTime gr (J k) := by
          rw [(hJ k).2]; exact lt_min (htij.trans_le htT) (by linarith)
        have := si_gridIdx_node gr (hJ k).1 hlt'
        rwa [si_gridIdx_time gr (hJ k).1] at this
      have hnode := spr_crowd_node e hν gr hτ0.le hτ1.le 𝒜 hg hm hβ0 hβ8
        hca0 (min_le_left δ (1 / 2)) (A := A) (Kap := Kd) (D := D)
        (fun S j hb => hca _ S _ _ j hβ0 hβ8 hb) i J hH1' hJi
      refine (mul_le_mul_of_nonneg_left hnode (si_step_nonneg gr i)).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i < J k
      · simp only [hik, ite_true, hxdef, hψdef]
        ring
      · simp only [hik, ite_false]
        ring
    calc _ ≤ ∑ i ∈ Finset.range jt, ∑ k ∈ s,
            if i < J k then 5 / ca ^ 2 * x i k * ψ i k z else 0 := Finset.sum_le_sum hi
      _ = ∑ k ∈ s, ∑ i ∈ Finset.range jt,
            if i < J k then 5 / ca ^ 2 * x i k * ψ i k z else 0 := Finset.sum_comm
      _ ≤ ∑ k ∈ s, ∑ i ∈ Finset.range (J k), 5 / ca ^ 2 * x i k * ψ i k z := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
            mul_nonneg (mul_nonneg (by positivity) (hx0 i k)) (hψ0 i k z)
          exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
  -- the offset integral of the profile is at most one
  have hII : ∀ k ∈ s, ∀ i ∈ Finset.range (J k),
      IntervalIntegrable (fun z => 5 / ca ^ 2 * x i k * ψ i k z) volume 0 Z :=
    fun k _ i _ => (hψi i k).const_mul _
  have hIs : ∀ k ∈ s, IntervalIntegrable (fun z => ∑ i ∈ Finset.range (J k),
      5 / ca ^ 2 * x i k * ψ i k z) volume 0 Z := fun k hk => by
    have h1 := IntervalIntegrable.sum (Finset.range (J k)) fun i hi => hII k hk i hi
    refine h1.congr fun z _ => ?_
    simp only [Finset.sum_apply]
  have hIt : IntervalIntegrable (fun z => ∑ k ∈ s, ∑ i ∈ Finset.range (J k),
      5 / ca ^ 2 * x i k * ψ i k z) volume 0 Z := by
    have h1 := IntervalIntegrable.sum s fun k hk => hIs k hk
    refine h1.congr fun z _ => ?_
    simp only [Finset.sum_apply]
  have hint := intervalIntegral.integral_mono_on hZ0 hCi hIt hz
  have hΓ : ∫ z in (0 : ℝ)..Z, ∑ k ∈ s, ∑ i ∈ Finset.range (J k), 5 / ca ^ 2 * x i k * ψ i k z ≤
      5 / ca ^ 2 * ∑ k ∈ s, ∑ i ∈ Finset.range (J k), x i k := by
    rw [intervalIntegral.integral_finsetSum hIs, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [intervalIntegral.integral_finsetSum (hII k hk), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (hx0 i k))
      (offset_integral hβ0 (by positivity) hZ0)
  set εH := stageExcess (stageObs e gr ℬ G₀) (topIndex T) T a' H' with hεH
  have hεH0 : 0 ≤ εH := by
    rw [hεH]; unfold stageExcess; exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hkb : ∀ k ∈ s, ∑ i ∈ Finset.range (J k), x i k ≤
      Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) + η := by
    intro k hk
    have hk1 := (hkm k hk).1
    have hkT : k ≤ topIndex T := by have := (hkm k hk).2; omega
    have hA' := HA k hk ng gr hgr.1 (J k) (hJ k).1
    have hret : e.retainExcess hν gr ℬ G₀ k (J k) H' ≤ εH := by
      have h1 := le_stageExcess (Exc := stageObs e gr ℬ G₀) (ntop := topIndex T) (T := T)
        (H := H') (hJr k hk) hkT
      have e1 : stageObs e gr ℬ G₀ k (min T (16 * ((k - a' : ℕ) : ℝ))) H' =
          e.retainExcess hν gr ℬ G₀ k (J k) H' := by
        simp only [stageObs, hν, ↓reduceDIte, hJdef]
      rwa [e1] at h1
    have hkN : (2 : ℝ) ^ k ≤ e.N :=
      (pow_le_pow_right₀ (by norm_num) (by have := (hkm k hk).2; omega)).trans hm
    have hrest := spr_rest e hncp' hK hsc hst h50' hKh haK hk1 hCsi (hSI e k hkN) hcD
    calc ∑ i ∈ Finset.range (J k), x i k ≤ _ := hA'
      _ ≤ Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) + η := by
        have := mul_le_mul_of_nonneg_left hrest hCd.le
        have := mul_le_mul_of_nonneg_left hret hCd.le
        linarith
  have hΓb : 5 / ca ^ 2 * ∑ k ∈ s, ∑ i ∈ Finset.range (J k), x i k ≤
      5 / ca ^ 2 * (s.card * (Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) + η)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum hkb).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hnS : s.card ≤ m + 1 := by rw [hs, Nat.card_Icc]; omega
  have hK4 : K ^ 4 ≤ Real.exp h := by rw [hh, Real.exp_log hBpos]; exact hsc.box_ge
  have hfin := spr_crowd_arith hca0 hCd hCsi h50' hεH0 hlN hnS hK4
  rw [hrp, show h * (-10 : ℝ) = -(10 * h) by ring]
  exact hint.trans (hΓ.trans (hΓb.trans hfin))

end CrowdMain

/-! ### Assembly -/

section Main

/-- The curve `s ↦ a + 2h³ + min(max(s, 0), t)/16 + u` of §56.2 [sub:decay-2] is `1/16`-Lipschitz.
-/
private theorem spr_curve_lip (a : ℕ) (h u t : ℝ) :
    LipschitzWith (1 / 16 : ℝ).toNNReal (moveCurve a h (1 / 16) u t) := by
  have h1 : LipschitzWith 1 (fun s : ℝ => min (max s 0) t) :=
    (LipschitzWith.id.max_const 0).min_const t
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := h1.dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by norm_num)]
  unfold moveCurve
  rw [show (a : ℝ) + 2 * h ^ 3 + 1 / 16 * min (max x 0) t + u -
      ((a : ℝ) + 2 * h ^ 3 + 1 / 16 * min (max y 0) t + u) =
      1 / 16 * (min (max x 0) t - min (max y 0) t) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  exact mul_le_mul_of_nonneg_left this (by norm_num)

/-- The window of §56.2 [sub:decay-2] for `b₀ = a + 2h³ + min(max(s, 0), t)/16 + u₀ + Z`: with `u₀ ≤
W − 2Z` and `a + w + t/16 ≤ m`, `w ≥ 5h³ + W`, every `b₀(s) + z` with `z ∈ [0, Z]` lies in `[a + 2h³
+ min(s, t)/16, m − 3h³]`. -/
private theorem spr_window {a₀ sw m : ℕ} {h t u₀ Z W : ℝ} (ht : 0 ≤ t) (hu₀ : 0 ≤ u₀)
    (hZ : 0 ≤ Z) (hu₀W : u₀ ≤ W - 2 * Z) (hsw : 5 * h ^ 3 + W ≤ sw)
    (hwin : ((a₀ + sw : ℕ) : ℝ) + t / 16 ≤ m) :
    (∀ s z, 0 ≤ z → z ≤ Z → (a₀ : ℝ) + 2 * h ^ 3 ≤ moveCurve a₀ h (1 / 16) (u₀ + Z) t s + z ∧
      moveCurve a₀ h (1 / 16) (u₀ + Z) t s + z + 3 * h ^ 3 ≤ m) ∧
    (∀ s z, 0 ≤ s → s ≤ t → 0 ≤ z → z ≤ Z →
      (a₀ : ℝ) + 2 * h ^ 3 + s / 16 ≤ moveCurve a₀ h (1 / 16) (u₀ + Z) t s + z ∧
      moveCurve a₀ h (1 / 16) (u₀ + Z) t s + z + 3 * h ^ 3 ≤ m) := by
  push_cast at hwin
  have hmn : ∀ s, 0 ≤ min (max s 0) t ∧ min (max s 0) t ≤ t :=
    fun s => ⟨le_min (le_max_right _ _) ht, min_le_right _ _⟩
  unfold moveCurve
  refine ⟨fun s z hz0 hzZ => ⟨?_, ?_⟩, fun s z hs0 hst hz0 hzZ => ⟨?_, ?_⟩⟩
  · linarith [(hmn s).1]
  · linarith [(hmn s).2]
  · rw [max_eq_left hs0, min_eq_left hst]; linarith
  · linarith [(hmn s).2]

end Main

/-- The loss of the kernel and (56.6) [eq:C21], at a free width `D`: the first two inputs of the
spatial lower bound of §56, the crowded mass against the excess at an earlier index `a' ≤ a₀` and a
higher level `H' ≥ H`, without the factor `Z`. -/
theorem spatial_rows {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (af Cs : ℝ) :
    ∃ CH : ℝ, 0 < CH ∧ ∀ Cpad Cht : ℝ, 0 < Cpad → 0 < Cht →
    ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ Kap Ccr : ℝ → ℝ → ℝ → ℝ, (∀ a A δ, 0 < Kap a A δ) ∧
    ∀ a A δ : ℝ, 0 < a → a < 1 → 1 ≤ A → 0 < δ →
    ∀ Cw U Hfin : ℝ, 0 < Cw → 0 < U → 0 < Hfin → ∃ K₀ : ℝ, ∀ K ℬ : ℝ, K₀ ≤ K →
    ∀ (T τ : ℝ) (N : ℕ) [NeZero N] (sig Astar : ℝ), 0 < sig → 0 < Astar →
    Scales K ℬ af Cs T τ N →
    ∀ a' a₀ : ℕ, Cs * K ≤ a' → a' ≤ a₀ → ∀ H H' D : ℝ, Hfin ≤ H → H ≤ H' → H' ≤ 2 * Cpad * K →
    Width K ℬ Cht H' D →
    ∀ m : ℕ, m ≤ topIndex T → ℬ ^ G₀ * 2 ^ m ≤ N →
    ∀ κc q ε : ℝ, ∃ n₀ : ℕ, ∀ e : Removal, e.IsRegular →
      e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar → e.τ = τ → n₀ ≤ e.ncp →
      StageHyp e K ℬ af T κc q ε →
      let h := Real.log ℬ
      let Z := U * D
      let W := Cw * U * D * (1 + max 0 (Real.log (K / H)))
      let g := stageG e.N (ℬ ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ((a₀ + stageLen ℬ Cw U K H D : ℕ) : ℝ) + clockTime gr jt / 16 ≤ m →
      ∀ 𝒜 : ℝ × ℝ → Set (e.GridΩ ng), MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      ∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ W - 2 * Z →
        let X := moveStep e hν gr 𝒜 jt m ℬ D Z
          (moveCurve a₀ h (1 / 16) (u₀ + Z) (clockTime gr jt)) g
        let εH := stageExcess (stageObs e gr ℬ G₀) (topIndex T) T a' H'
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤ CH * X.FF + ℬ ^ (-5 : ℝ) ∧
        X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A δ
          (Kap a A δ) X.D) ≤ Ccr a A δ * (1 + Real.log e.N) * (εH + ℬ ^ (-10 : ℝ)) := by
  obtain ⟨CH, c₀, hCH, hc₀, HL⟩ := spr_loss hχ
  refine ⟨CH, hCH, fun Cpad Cht hCpad hCht G₀ hG₀ => ?_⟩
  obtain ⟨ca, hcadef⟩ : ∃ ca : ℝ → ℝ, ca = fun a => ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 *
      (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16)) := ⟨_, rfl⟩
  have hca0 : ∀ a, 0 < a → 0 < ca a := fun a ha => by rw [hcadef]; positivity
  have hC : ∀ A δ : ℝ, 1 ≤ A ∧ 0 < δ → _ := fun A δ h => spr_crowd hχ A δ Cht h.1 h.2 hCht
  choose! Kd Cc hKd hCc HC using hC
  obtain ⟨Kap, hKap⟩ : ∃ Kap : ℝ → ℝ → ℝ → ℝ, Kap = fun _ A δ =>
    if 1 ≤ A ∧ 0 < δ then Kd A δ else 1 := ⟨_, rfl⟩
  refine ⟨Kap,
    fun a A δ => 10 / ca a ^ 2 * Cc A δ, fun a A δ => ?_,
    fun a A δ ha ha1 hA hδ Cw U Hfin hCw hU hHfin => ?_⟩
  · rw [hKap]
    dsimp only
    split_ifs with h
    · exact hKd A δ h
    · exact one_pos
  have hAδ : 1 ≤ A ∧ 0 < δ := ⟨hA, hδ⟩
  have eK : Kap a A δ = Kd A δ := by rw [hKap]; exact ite_eq_left hAδ
  have hca : ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N),
      0 < β → β ≤ Real.log 2 / 8 → IsBroad S β b a j →
      ca a ≤ rowQR (scatW S) (rowRadius S β b j) j := fun N _ S β b j hβ hβ8 hb => by
    rw [hcadef]; exact (broad_annulus S hβ hβ8 ha ha1 hb).2
  obtain ⟨K₁, q₁, HK⟩ := HC A δ hAδ G₀ hG₀
  have HK' := HK a (ca a) (hca0 a ha) hca
  rw [← eK] at HK'
  obtain ⟨Kl, hKl⟩ := spr_large (3 * G₀ + 50 + |q₁| + c₀ * U)
  refine ⟨max Kl K₁, fun K ℬ hK T τ N _ sig Astar hsig hAstar hsc a' a₀ ha' haa H H' D hH1 hHH _
    hWd m hmT hmN κc q ε => ?_⟩
  obtain ⟨hK3, hB0, hqB, hKh, hqL⟩ := hKl K ℬ (le_of_max_le_left hK) hsc.box_ge hsc.box_le
  have hcU : 0 < c₀ * U := mul_pos hc₀ hU
  have hq0 := abs_nonneg q₁
  have h50 : 50 ≤ Real.log ℬ := by linarith
  have hq₁ : q₁ * Real.log ℬ ≤ Real.log ℬ ^ 2 * Real.log K :=
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self q₁]) (by linarith)).trans hqL
  have hH0 : 0 < H' := hHfin.trans_le (hH1.trans hHH)
  have hD0 : 0 < D := pos_of_mul_pos_right (hH0.trans_le hWd.level) hCht.le
  have hZ0 : 0 ≤ U * D := (mul_pos hU hD0).le
  have hB1 : 1 ≤ ℬ := (one_le_pow₀ (by linarith)).trans hsc.box_ge
  have hmL : (2 : ℝ) ^ m ≤ ℬ ^ G₀ * 2 ^ m :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hB1 (by linarith))
  have hm : (2 : ℝ) ^ m ≤ N := hmL.trans hmN
  have hg := stageG_density N (lt_of_lt_of_le (by positivity) hmL) hmN
  have haK : Cs * K ≤ a₀ := ha'.trans (by exact_mod_cast haa)
  obtain ⟨nL, HLn⟩ := HL U hU K ℬ hK3 h50 (by linarith) hKh af Cs T τ N sig Astar hsig hAstar hsc
    m hm 64 _ _ hg κc q ε D (U * D) hZ0 (mul_le_mul_of_nonneg_left hWd.le hU.le)
  obtain ⟨nC, HCn⟩ := HK' K ℬ (le_of_max_le_right hK) hK3 (by linarith) hq₁ hKh af Cs T τ N sig
    Astar hsig hAstar hsc a' a₀ ha' haa H' D hH0 hWd m hmT hm 64 _ _ hg κc q ε (U * D) hZ0
  refine ⟨max nL nC, fun e hreg hχe hNe hsige hAe hτe hncp hst => ?_⟩
  obtain ⟨hν, h₁, hh₁, HL2⟩ := HLn e hreg hχe hNe hsige hAe hτe (le_of_max_le_left hncp) hst
  obtain ⟨h₂, hh₂, HC2⟩ := HCn e hreg hχe hNe hsige hAe hτe (le_of_max_le_right hncp) hst hν
  subst hNe hsige hAe hτe
  intro h Z W g
  refine ⟨hν, min h₁ h₂, lt_min hh₁ hh₂, fun ng gr hgr jt hjt hwin 𝒜 h𝒜 u₀ hu₀ hu₀W => ?_⟩
  have hsw : 5 * Real.log ℬ ^ 3 + Cw * U * D * (1 + max 0 (Real.log (K / H))) ≤
      (stageLen ℬ Cw U K H D : ℝ) := Nat.le_ceil _
  obtain ⟨hwL, hwC⟩ := spr_window (si_time_nonneg gr jt) hu₀ hZ0 hu₀W hsw hwin
  have hlip := spr_curve_lip a₀ (Real.log ℬ) (u₀ + U * D) (clockTime gr jt)
  exact ⟨HL2 ng gr (gridFits_mono hgr.1 (min_le_left _ _)) jt hjt a₀ haK _ hlip hwL 𝒜 h𝒜,
    HC2 ng gr ⟨gridFits_mono hgr.1 (min_le_right _ _), hgr.2⟩ jt hjt _ hwC 𝒜 h𝒜⟩

end AndersonEdge
