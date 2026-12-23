module

public import Anderson2D.Profiles.SpatialInputs
public import Anderson2D.Profiles.KernelShift
public import Anderson2D.Profiles.StageAssembly
public import Anderson2D.Profiles.SpatialLower
public import Anderson2D.Profiles.ClipWeak
public import Anderson2D.Profiles.ApertureActive
public import Anderson2D.Profiles.ThresholdBound
public import Anderson2D.Profiles.PadBound
public import Anderson2D.Profiles.ReverseBound

/-!
# The spatial inputs at the step data

The inputs (44.3) [eq:FS3]–(44.5) [eq:FS5] of the spatial step at the step data of §45.2.6, by
(45.28) [eq:FL19]–(45.30) [eq:FL20] of §45.2.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The step data at the nodes -/

section SsiStep

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- At a node time the state of the step data is the guarded node state. -/
private theorem ssi_S_node (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m : ℕ) (Bs D Z : ℝ)
    (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (ω : e.GridΩ ng) {k : ℕ} (hk : k ≤ ng) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (ω, clockTime gr k) =
      (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) := by
  change (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω (gridIdx gr (clockTime gr k)) else 1) = _
  rw [si_gridIdx_time gr hk]

/-- The guarded node state is the node state almost surely. -/
private theorem ssi_guard (k : ℕ) :
    ∀ᵐ ω ∂e.gridLaw hν gr,
      (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) =
        e.nodeS ω k := by
  filter_upwards [si_guard_ae e hν gr] with ω hω
  simp only [hω, implies_true, ite_true]

/-- Grid integrals over the first `j` nodes agree when the integrands agree almost surely at
those nodes. -/
private theorem ssi_cInt_congr (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    (H H' : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ)
    (h : ∀ k < j, ∀ y, ∀ᵐ ω ∂e.gridLaw hν gr, H k y ω = H' k y ω) :
    e.cInt hν gr 𝒜 H j = e.cInt hν gr 𝒜 H' j := by
  unfold Experiment.cInt
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [si_cAvg_congr e hν gr 𝒜 (H k) (H' k) (h k (Finset.mem_range.1 hk))]

/-- The bracket of the step data as the offset integral of the grid integral, for integrands
measurable and bounded on every time slice. -/
private theorem ssi_brk (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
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
  have hs := fun s => si_slice e hν gr hmass 𝒜 h𝒜 hZ (fun p z => Φ ((p.1, s), p.2) z)
    (hΦ s).1 (hΦ s).2.choose (hΦ s).2.choose_spec
  have hII : ∀ i ∈ Finset.range jt, IntervalIntegrable (fun z => clockStep gr i *
      e.cAvg hν gr 𝒜 (fun y ω => Φ ((ω, clockTime gr i), y) z)) volume 0 Z :=
    fun i _ => (hs (clockTime gr i)).2.2.1.const_mul _
  refine ⟨?_, ?_, fun s => ⟨(hs s).1, (hs s).2.1⟩⟩
  · have h := si_avg_eq e hν gr hmass 𝒜 h𝒜 jt m Bs D Z b₀ g
      (fun q => ∫ z in (0 : ℝ)..Z, Φ q z) fun i => (hs (clockTime gr i)).2.1
    unfold FSData.brk
    refine h.trans ?_
    unfold Experiment.cInt
    rw [intervalIntegral.integral_finsetSum hII]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, (hs (clockTime gr i)).2.2.2]
  · unfold Experiment.cInt
    have := IntervalIntegrable.sum (Finset.range jt) fun i hi => hII i hi
    refine this.congr fun z _ => ?_
    simp only [Finset.sum_apply]

/-- A grid integral of nonnegative integrands is nonnegative. -/
private theorem ssi_cInt_nonneg (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    (H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ) (h : ∀ k < j, ∀ y ω, 0 ≤ H k y ω) :
    0 ≤ e.cInt hν gr 𝒜 H j := by
  unfold Experiment.cInt Experiment.cAvg
  refine Finset.sum_nonneg fun k hk => mul_nonneg (si_step_nonneg gr k)
    (mul_nonneg (by positivity) (integral_nonneg fun y => integral_nonneg fun ω => ?_))
  exact Set.indicator_nonneg (fun ω _ => h k (Finset.mem_range.1 hk) y ω) ω

/-- The bracket of an integrand `F(S, G, b₀(s) + z)` of the step data as the offset integral
of the grid integrals at the guarded node states, which agree with those at the node states. -/
private theorem ssi_node (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {jt : ℕ} (hjt : jt ≤ ng)
    (m : ℕ) (Bs D : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (F : Matrix (Site e.N) (Site e.N) ℂ → (Site e.N → ℝ) → ℝ → ℝ)
    (hF : ∀ s, Measurable (fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
        F (if ∀ x, 0 ≤ p.1.1.1.2 x then e.nodeS p.1.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.1.2 (siteEmb i)) (b₀ s + p.2)) ∧
      ∃ B, ∀ p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ,
        0 ≤ F (if ∀ x, 0 ≤ p.1.1.1.2 x then e.nodeS p.1.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.1.2 (siteEmb i)) (b₀ s + p.2) ∧
        F (if ∀ x, 0 ≤ p.1.1.1.2 x then e.nodeS p.1.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.1.2 (siteEmb i)) (b₀ s + p.2) ≤ B) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).brk (fun q z =>
        F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1)
          ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).G q.2) (b₀ q.1.2 + z)) =
      ∫ z in (0 : ℝ)..Z, e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt ∧
    IntervalIntegrable (fun z => e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt) volume 0 Z ∧
    (∀ z, 0 ≤ e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt) ∧
    (∀ z, e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt =
      e.cInt hν gr 𝒜 (fun k y ω => F (e.nodeS ω k)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt) ∧
    ∀ z ∈ Set.Icc 0 Z, ∀ k ≤ ng, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) =>
        F (if ∀ x, 0 ≤ p.1.1.2 x then e.nodeS p.1 k else 1)
          (fun i => gKer e.N (m + 1) g p.2 (siteEmb i)) (b₀ (clockTime gr k) + z))
        ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
  have hΦ : ∀ s, Measurable (fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
      F (if ∀ x, 0 ≤ p.1.1.1.2 x then e.nodeS p.1.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.1.2 (siteEmb i)) (b₀ s + p.2)) ∧
      ∃ B, ∀ (p : e.GridΩ ng × (ℝ × ℝ)) z, z ∈ Set.Icc 0 Z →
        |F (if ∀ x, 0 ≤ p.1.1.2 x then e.nodeS p.1 (gridIdx gr s) else 1)
          (fun i => gKer e.N (m + 1) g p.2 (siteEmb i)) (b₀ s + z)| ≤ B := fun s => by
    obtain ⟨hm, B, hB⟩ := hF s
    exact ⟨hm, B, fun p z _ => by rw [abs_of_nonneg (hB (p, z)).1]; exact (hB (p, z)).2⟩
  obtain ⟨h1, h2, h3⟩ := ssi_brk e hν gr hmass 𝒜 h𝒜 jt m Bs D hZ b₀ g
    (fun q z => F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1)
      ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).G q.2) (b₀ q.1.2 + z)) hΦ
  have hc : ∀ z, e.cInt hν gr 𝒜 (fun k y ω =>
      F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (ω, clockTime gr k))
        ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).G y) (b₀ (clockTime gr k) + z)) jt =
      e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt :=
    fun z => ssi_cInt_congr e hν gr 𝒜 jt _ _ fun k hk y => ae_of_all _ fun ω => by
      rw [ssi_S_node e hν gr 𝒜 jt m Bs D Z b₀ g ω (hk.le.trans hjt)]; rfl
  refine ⟨h1.trans (intervalIntegral.integral_congr fun z _ => hc z), h2.congr fun z _ => hc z,
    fun z => ssi_cInt_nonneg e hν gr 𝒜 jt _ fun k hk y ω => ?_,
    fun z => ssi_cInt_congr e hν gr 𝒜 jt _ _ fun k _ y => ?_, fun z hz k hk => ?_⟩
  · have := ((hF (clockTime gr k)).2.choose_spec ((ω, y), z)).1
    rwa [si_gridIdx_time gr (hk.le.trans hjt)] at this
  · filter_upwards [ssi_guard e hν gr k] with ω hω
    rw [hω]
  · refine ((h3 (clockTime gr k)).1 z hz).congr (ae_of_all _ fun p => ?_)
    change F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, clockTime gr k)) _ _ = _
    rw [ssi_S_node e hν gr 𝒜 jt m Bs D Z b₀ g p.1 hk]; rfl

/-- The integrands of (44.1) [eq:FS1]–(44.5) [eq:FS5] on a time slice of the step data are
measurable and bounded. -/
private theorem ssi_good (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (m : ℕ) (b₀ : ℝ → ℝ) (s : ℝ) {β : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) :
    let S := fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
      (if ∀ x, 0 ≤ p.1.1.1.2 x then e.nodeS p.1.1 (gridIdx gr s) else 1 :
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
    (∀ h a A δ Kap D, Good (fun p => fsCrowd (S p) (G p) β (b₀ s + p.2) h a A δ Kap D)) ∧
    (∀ h a σ₀ A Af εf, Good (fun p => fsAnnulus (S p) (G p) β (b₀ s + p.2) h a σ₀ A Af εf)) ∧
    (∀ c cl C₀ ϑ, Good (fun p => clipWeak (S p) (G p)
      (fun j => rowRadius (S p) β (b₀ s + p.2) j) ψ (b₀ s + p.2) c cl C₀ ϑ)) := by
  intro S G ψ Good
  have hS : ∀ i k, Measurable fun p => S p i k := fun i k =>
    (si_gS_meas e (n := ng) (gridIdx gr s) i k).comp (measurable_fst.comp measurable_fst)
  have hG : ∀ i, Measurable fun p => G p i := fun i =>
    (si_G_meas hg (m + 1)).comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
  have hb : Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => b₀ s + p.2 :=
    measurable_const.add measurable_snd
  have hU : ∀ p, S p ∈ unitaryGroup (Site e.N) ℂ := fun p =>
    (si_gS_unitary e hτ0 hτ1 p.1.1 (gridIdx gr s)).1
  have h := si_integrands hS hG hb hU (fun p i => (si_G_bound hg (m + 1) _ _).1)
    (fun p i => (si_G_bound hg (m + 1) _ _).2) hβ hβ8
  have e1 : ∀ p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ, (fun i k =>
      G p i * profU ψ (b₀ s + p.2) ‖siteVec e.N i - siteVec e.N k‖) =
      fun i k => G p i * fsQ β (b₀ s + p.2) ‖siteVec e.N i - siteVec e.N k‖ := fun p => by
    funext i k; rw [si_profU]
  simp only [e1]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The node state is almost surely symmetric. -/
private theorem ssi_node_symm (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (k : ℕ) :
    ∀ᵐ ω ∂e.gridLaw hν gr, (e.nodeS ω k)ᵀ = e.nodeS ω k := by
  filter_upwards [ssi_guard e hν gr k] with ω hω
  rw [← hω]; exact (si_gS_unitary e hτ0 hτ1 ω k).2

/-- The grid law is finite. -/
private theorem ssi_grid_fin (hmass : e.law Set.univ ≤ 1) : IsFiniteMeasure (e.gridLaw hν gr) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  unfold Experiment.gridLaw
  infer_instance

/-- A centre average of `0 ≤ H_y ≤ Σ_j G(y − j) V_j` with a spread kernel `G` is at most
`V⁻¹ Σ_j E V_j`. -/
private theorem ssi_cAvg_spread (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    {C L : ℝ} {G : ℝ × ℝ → Site e.N → ℝ} (hG : IsSpreadKernel e.N C L G)
    (H : ℝ × ℝ → e.GridΩ ng → ℝ) (V : Site e.N → e.GridΩ ng → ℝ)
    (hV : ∀ j, Measurable (V j)) {B : ℝ} (hVB : ∀ j ω, 0 ≤ V j ω ∧ V j ω ≤ B)
    (hH : ∀ y ω, 0 ≤ H y ω ∧ H y ω ≤ ∑ j, G y j * V j ω) :
    e.cAvg hν gr 𝒜 H ≤ ((e.N : ℝ) ^ 2)⁻¹ * ∑ j, ∫ ω, V j ω ∂e.gridLaw hν gr := by
  have := ssi_grid_fin e hν gr hmass
  have hVi : ∀ j, Integrable (V j) (e.gridLaw hν gr) := fun j =>
    Integrable.of_bound (hV j).aestronglyMeasurable B (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hVB j ω).1]; exact (hVB j ω).2)
  have hGi : ∀ j, Integrable (fun y => G y j) (volume.restrict (torusBox e.N)) := fun j =>
    Integrable.of_integral_ne_zero (by rw [hG.mass j]; exact one_ne_zero)
  unfold Experiment.cAvg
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
private theorem ssi_stage_node {h₀ T : ℝ} (hgr : StageGrid gr h₀ T) (a k : ℕ) :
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

/-- A grid integral of `H ≤ H₁ + c H₂ + d H₃` with integrable slices is at most the same
combination of grid integrals. -/
private theorem ssi_cInt_split (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (j : ℕ)
    (H H₁ H₂ H₃ : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ) (c d : ℝ)
    (hI : ∀ k < j,
      Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H k p.2 p.1)
        ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) ∧
      Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H₁ k p.2 p.1)
        ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) ∧
      Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H₂ k p.2 p.1)
        ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) ∧
      Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H₃ k p.2 p.1)
        ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))))
    (hle : ∀ k < j, ∀ y ω, H k y ω ≤ H₁ k y ω + c * H₂ k y ω + d * H₃ k y ω) :
    e.cInt hν gr 𝒜 H j ≤
      e.cInt hν gr 𝒜 H₁ j + c * e.cInt hν gr 𝒜 H₂ j + d * e.cInt hν gr 𝒜 H₃ j := by
  unfold Experiment.cInt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  obtain ⟨i0, i1, i2, i3⟩ := hI k hk'
  have l1 := (si_cAvg_lin e hν gr hmass 𝒜 h𝒜 (H k)
    (fun y ω => H₁ k y ω + c * H₂ k y ω + d * H₃ k y ω) i0
    ((i1.add (i2.const_mul c)).add (i3.const_mul d))).2 (hle k hk')
  have l2 := (si_cAvg_lin e hν gr hmass 𝒜 h𝒜 (fun y ω => H₁ k y ω + c * H₂ k y ω)
    (fun y ω => d * H₃ k y ω) (i1.add (i2.const_mul c)) (i3.const_mul d)).1
  have l3 := (si_cAvg_lin e hν gr hmass 𝒜 h𝒜 (H₁ k) (fun y ω => c * H₂ k y ω) i1
    (i2.const_mul c)).1
  rw [l2, l3, si_cAvg_smul, si_cAvg_smul] at l1
  calc clockStep gr k * e.cAvg hν gr 𝒜 (H k)
      ≤ clockStep gr k * (e.cAvg hν gr 𝒜 (H₁ k) + c * e.cAvg hν gr 𝒜 (H₂ k) +
        d * e.cAvg hν gr 𝒜 (H₃ k)) := mul_le_mul_of_nonneg_left l1 (si_step_nonneg gr k)
    _ = _ := by ring

end SsiStep

/-! ### Row facts -/

section SsiRows

variable {N : ℕ} [NeZero N]

/-- `Q(r) ≥ 0`. -/
private theorem ssi_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  (si_Q_bd hβ b r).1

/-- `W_{ji} ≤ 2 h_{ji} α_j α_i` when `h_{ji} ≤ 1/2`, for a symmetric matrix. -/
private theorem ssi_W_le_h {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) {j i : Site N}
    (hh : wH (scatW S) j i ≤ 1 / 2) :
    scatW S j i ≤ 2 * wH (scatW S) j i * scatAlpha S j * scatAlpha S i := by
  have hW0 := si_W_nonneg S j i
  have hαj := si_alpha_nonneg S j
  have hαi := si_alpha_nonneg S i
  have hq0 := si_wQ_nonneg S j i
  set q := wQ (scatW S) j i with hq
  have hh' : wH (scatW S) j i = q / (1 + q) := rfl
  have hq1 : q ≤ 2 * wH (scatW S) j i := by
    rw [hh'] at hh ⊢
    rw [div_le_iff₀ (by linarith)] at hh
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  rcases (mul_nonneg hαj hαi).eq_or_lt with h0 | h0
  · have hWj : scatW S j i ≤ scatAlpha S j := si_W_le_alpha S j i
    have hWi : scatW S j i ≤ scatAlpha S i := by
      rw [si_W_symm hT j i]; exact si_W_le_alpha S i j
    rcases mul_eq_zero.1 h0.symm with h | h
    · nlinarith
    · nlinarith
  · have hqe : q * (scatAlpha S j * scatAlpha S i) = scatW S j i := by
      rw [hq]
      change scatW S j i / (scatAlpha S j * scatAlpha S i) * (scatAlpha S j * scatAlpha S i) = _
      rw [div_mul_cancel₀ _ h0.ne']
    rw [← hqe]
    have := mul_le_mul_of_nonneg_right hq1 h0.le
    linarith

/-- `exp|x| ≤ e^x + e^{-x}`. -/
private theorem ssi_exp_abs (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos h]; linarith [Real.exp_pos x]

/-- `Q(R) ≤ (1 + σ₀⁻¹)³ Q(r)` for `σ₀ R ≤ r`, `R > 0`, `0 < β ≤ log 2/8`. -/
private theorem ssi_Q_ratio {β b R r σ₀ : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
    (hR : 0 < R) (hσ₀ : 0 < σ₀) (hr : σ₀ * R ≤ r) :
    fsQ β b R ≤ (1 + σ₀⁻¹) ^ 3 * fsQ β b r := by
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hσ₀ hR) hr
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set ρ := R / r with hρ
  have hρ0 : 0 < ρ := div_pos hR hr0
  have hρs : ρ ≤ σ₀⁻¹ := by
    rw [hρ, div_le_iff₀ hr0, ← div_eq_inv_mul, le_div_iff₀ hσ₀]; linarith
  unfold fsQ fsPsi
  simp only [hR, hr0, ite_true]
  set u := Real.logb 2 R - b
  set v := Real.logb 2 r - b
  have huv : u - v = Real.log ρ / Real.log 2 := by
    simp only [u, v, Real.logb, hρ, Real.log_div hR.ne' hr0.ne']; ring
  have h1 : -(β * |u|) ≤ -(β * |v|) + β * |u - v| := by
    have := abs_sub_abs_le_abs_sub v u
    rw [abs_sub_comm v u] at this
    nlinarith
  have h2 : β * |u - v| ≤ |Real.log ρ| := by
    rw [huv, abs_div, abs_of_pos hl2]
    rw [mul_div_assoc', div_le_iff₀ hl2]
    have := abs_nonneg (Real.log ρ)
    nlinarith
  have h3 : Real.exp (-(β * |u|)) ≤ Real.exp (-(β * |v|)) * (ρ + ρ⁻¹) := by
    calc Real.exp (-(β * |u|)) ≤ Real.exp (-(β * |v|) + |Real.log ρ|) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-(β * |v|)) * Real.exp |Real.log ρ| := Real.exp_add _ _
      _ ≤ Real.exp (-(β * |v|)) * (ρ + ρ⁻¹) := by
          refine mul_le_mul_of_nonneg_left ((ssi_exp_abs _).trans (le_of_eq ?_))
            (Real.exp_pos _).le
          rw [Real.exp_log hρ0, Real.exp_neg, Real.exp_log hρ0]
  have hRr : R = ρ * r := by rw [hρ, div_mul_cancel₀ _ hr0.ne']
  have h4 : ρ ^ 2 * (ρ + ρ⁻¹) ≤ (1 + σ₀⁻¹) ^ 3 := by
    have e : ρ ^ 2 * (ρ + ρ⁻¹) = ρ ^ 3 + ρ := by field_simp
    rw [e]
    have hs0 : 0 ≤ σ₀⁻¹ := inv_nonneg.2 hσ₀.le
    have := pow_le_pow_left₀ hρ0.le hρs 3
    nlinarith
  have hE : 0 ≤ β / 2 * Real.exp (-(β * |v|)) := by positivity
  calc R ^ 2 * (β / 2 * Real.exp (-(β * |u|)))
      ≤ (ρ * r) ^ 2 * (β / 2 * (Real.exp (-(β * |v|)) * (ρ + ρ⁻¹))) := by
        rw [← hRr]; gcongr
    _ = ρ ^ 2 * (ρ + ρ⁻¹) * (r ^ 2 * (β / 2 * Real.exp (-(β * |v|)))) := by ring
    _ ≤ (1 + σ₀⁻¹) ^ 3 * (r ^ 2 * (β / 2 * Real.exp (-(β * |v|)))) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)

/-- The local aperture decreases in the threshold `δ`. -/
private theorem ssi_localAp_mono (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (R A : ℝ) {δ δ' : ℝ} (hδ : δ' ≤ δ) (j : Site N) :
    localAp W R A δ j ≤ localAp W R A δ' j := by
  unfold localAp
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
    fun i _ _ => Finset.sum_nonneg fun k _ => hW i k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hδ.trans hi.2⟩

/-- `E_i ≥ 0`. -/
private theorem ssi_E_nonneg (S : Matrix (Site N) (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ)
    (i : Site N) : 0 ≤ fsE S β b i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (si_P_nonneg S i k) (ssi_Q_nonneg hβ b _)

/-- The annulus integrand of (44.4) [eq:FS4] split as in §45.2.7: crowded rows by the crowded
mass at `δ = ϑ`, targets with `q_i(R_j) ≥ ϑ` on the other rows by the floor `2A_fε_f K_{ap} D`,
and the remaining targets by the weak-link sum of (43.22) [eq:FF2] at the annulus
`[σ₀R_j, C₀R_j]`, with `Q(R_j) ≤ (1 + σ₀⁻¹)³ Q(r_{ji})` there. -/
private theorem ssi_ann_split {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S)
    {G : Site N → ℝ} (hG : ∀ i, 0 ≤ G i) {β b h a σ₀ A Af εf ϑ Kap D ca C₀ : ℝ}
    (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hσ₀ : 0 < σ₀) (hAC : A ≤ C₀)
    (hAf : 0 ≤ Af * εf) (hAf2 : Af * εf ≤ 1 / 2) (hAfϑ : Af * εf ≤ ϑ) (hKD : 0 ≤ Kap * D)
    (hca : ∀ j, IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j) :
    fsAnnulus S G β b h a σ₀ A Af εf ≤ fsCrowd S G β b h a A ϑ Kap D +
      2 * Af * εf * Kap * D * (∑ j, G j * scatAlpha S j * fsE S β b j) +
      (1 + σ₀⁻¹) ^ 3 * clipWeak S G (fun j => rowRadius S β b j)
        (fun v => β / 2 * Real.exp (-(β * |v|))) b ca σ₀ C₀ ϑ := by
  set C := (1 + σ₀⁻¹) ^ 3 with hC
  have hC0 : 0 ≤ C := by positivity
  set c := 2 * Af * εf * Kap * D with hc
  have hc0 : 0 ≤ c := by rw [hc]; nlinarith
  have hβ0 := hβ.le
  unfold fsAnnulus fsCrowd clipWeak
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  set R := rowRadius S β b j with hR
  have hEj := ssi_E_nonneg S hβ0 b j
  have hclip0 : ∀ i, 0 ≤ (if ca ≤ rowQR (scatW S) R j ∧ σ₀ * R ≤ ‖siteVec N i - siteVec N j‖ ∧
      ‖siteVec N i - siteVec N j‖ ≤ C₀ * R ∧ rowQR (scatW S) R i ≤ ϑ ∧
      wH (scatW S) i j ≤ ϑ then G j * scatW S j i *
        profU (fun v => β / 2 * Real.exp (-(β * |v|))) b ‖siteVec N i - siteVec N j‖ else 0) := by
    intro i
    split_ifs
    · rw [si_profU]
      exact mul_nonneg (mul_nonneg (hG j) (si_W_nonneg S j i)) (ssi_Q_nonneg hβ0 b _)
    · exact le_rfl
  have hfl0 : 0 ≤ c * (G j * scatAlpha S j * fsE S β b j) :=
    mul_nonneg hc0 (mul_nonneg (mul_nonneg (hG j) (si_alpha_nonneg S j)) hEj)
  have hcl0 : 0 ≤ C * ∑ i, (if ca ≤ rowQR (scatW S) R j ∧ σ₀ * R ≤ ‖siteVec N i - siteVec N j‖ ∧
      ‖siteVec N i - siteVec N j‖ ≤ C₀ * R ∧ rowQR (scatW S) R i ≤ ϑ ∧
      wH (scatW S) i j ≤ ϑ then G j * scatW S j i *
        profU (fun v => β / 2 * Real.exp (-(β * |v|))) b ‖siteVec N i - siteVec N j‖ else 0) :=
    mul_nonneg hC0 (Finset.sum_nonneg fun i _ => hclip0 i)
  by_cases hw : IsWindowRow S β b a h j
  swap
  · rw [ite_eq_right hw, ite_eq_right (fun h' => hw h'.1)]
    linarith
  rw [ite_eq_left hw]
  obtain ⟨hR0, hQE, -, -⟩ := rowRadius_spec S hβ hβ8 hw.1.1
  rw [← hR] at hR0 hQE
  have hGQ : 0 ≤ G j * fsQ β b R := mul_nonneg (hG j) (ssi_Q_nonneg hβ0 b R)
  set F := Finset.univ.filter (fun i => σ₀ * R ≤ ‖siteVec N j - siteVec N i‖ ∧
      ‖siteVec N j - siteVec N i‖ ≤ A * R ∧ wH (scatW S) j i ≤ Af * εf) with hF
  have hWF : ∑ i ∈ F, scatW S j i ≤ scatAlpha S j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => si_W_nonneg S j i
  by_cases hcr : Kap * D < localAp (scatW S) R A ϑ j
  · rw [ite_eq_left ⟨hw, hcr⟩]
    have : G j * fsQ β b R * ∑ i ∈ F, scatW S j i ≤ G j * scatAlpha S j * fsE S β b j := by
      calc G j * fsQ β b R * ∑ i ∈ F, scatW S j i ≤ G j * fsQ β b R * scatAlpha S j :=
            mul_le_mul_of_nonneg_left hWF hGQ
        _ ≤ G j * fsE S β b j * scatAlpha S j :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQE (hG j))
              (si_alpha_nonneg S j)
        _ = _ := by ring
    linarith
  rw [ite_eq_right (fun h' => hcr h'.2)]
  push Not at hcr
  rw [← Finset.sum_filter_add_sum_filter_not F (fun i => ϑ ≤ rowQR (scatW S) R i)]
  have h1 : ∑ i ∈ F.filter (fun i => ϑ ≤ rowQR (scatW S) R i), scatW S j i ≤
      2 * (Af * εf) * scatAlpha S j * (Kap * D) := by
    calc ∑ i ∈ F.filter (fun i => ϑ ≤ rowQR (scatW S) R i), scatW S j i
        ≤ ∑ i ∈ F.filter (fun i => ϑ ≤ rowQR (scatW S) R i),
            2 * (Af * εf) * scatAlpha S j * scatAlpha S i := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine (ssi_W_le_h hT (hi.1.2.2.trans hAf2)).trans ?_
          have := mul_nonneg (si_alpha_nonneg S j) (si_alpha_nonneg S i)
          nlinarith [hi.1.2.2]
      _ = 2 * (Af * εf) * scatAlpha S j *
            ∑ i ∈ F.filter (fun i => ϑ ≤ rowQR (scatW S) R i), scatAlpha S i := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (Af * εf) * scatAlpha S j * localAp (scatW S) R A ϑ j := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (by linarith) (si_alpha_nonneg S j))
          unfold localAp
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
            fun i _ _ => si_alpha_nonneg S i
          simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨by rw [norm_sub_rev]; exact hi.1.2.1, hi.2⟩
      _ ≤ 2 * (Af * εf) * scatAlpha S j * (Kap * D) :=
          mul_le_mul_of_nonneg_left hcr (mul_nonneg (by linarith) (si_alpha_nonneg S j))
  have h2 : G j * fsQ β b R * ∑ i ∈ F.filter (fun i => ¬ϑ ≤ rowQR (scatW S) R i), scatW S j i ≤
      C * ∑ i, (if ca ≤ rowQR (scatW S) R j ∧ σ₀ * R ≤ ‖siteVec N i - siteVec N j‖ ∧
        ‖siteVec N i - siteVec N j‖ ≤ C₀ * R ∧ rowQR (scatW S) R i ≤ ϑ ∧
        wH (scatW S) i j ≤ ϑ then G j * scatW S j i *
          profU (fun v => β / 2 * Real.exp (-(β * |v|))) b ‖siteVec N i - siteVec N j‖
        else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => ?_).trans' (Finset.sum_le_sum fun i hi => ?_)
    · exact mul_nonneg hC0 (hclip0 i)
    · simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      have hca' := hca j hw.1
      rw [← hR] at hca'
      have hwH : wH (scatW S) i j ≤ ϑ := by
        have : wH (scatW S) i j = wH (scatW S) j i := by
          unfold wH wQ wAlpha
          rw [si_W_symm hT i j, mul_comm (∑ k, scatW S i k)]
        rw [this]; exact hi.1.2.2.trans hAfϑ
      rw [ite_eq_left ⟨hca', (by rw [norm_sub_rev]; exact hi.1.1),
        (by rw [norm_sub_rev]; exact hi.1.2.1.trans (mul_le_mul_of_nonneg_right hAC hR0.le)),
        hi.2.le, hwH⟩, si_profU, norm_sub_rev (siteVec N i)]
      have hq := ssi_Q_ratio (b := b) hβ hβ8 hR0 hσ₀ hi.1.1
      have hW0 := si_W_nonneg S j i
      calc G j * fsQ β b R * scatW S j i ≤
            G j * ((1 + σ₀⁻¹) ^ 3 * fsQ β b ‖siteVec N j - siteVec N i‖) * scatW S j i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (hG j)) hW0
        _ = C * (G j * scatW S j i * fsQ β b ‖siteVec N j - siteVec N i‖) := by ring
  have h3 : G j * fsQ β b R * (2 * (Af * εf) * scatAlpha S j * (Kap * D)) ≤
      c * (G j * scatAlpha S j * fsE S β b j) := by
    have := mul_le_mul_of_nonneg_left hQE (mul_nonneg (mul_nonneg (hG j) (si_alpha_nonneg S j))
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (Af * εf)) hKD))
    rw [hc]
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 hGQ
  rw [mul_add]
  linarith

/-- `log₂ R_i` is the integer exponent of the dyadic row radius. -/
private theorem ssi_logb_R (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (i : Site N) :
    ∃ κ : ℤ, rowRadius S β b i = (2 : ℝ) ^ κ ∧ Real.logb 2 (rowRadius S β b i) = κ := by
  refine ⟨sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b i}, rfl, ?_⟩
  unfold rowRadius
  rw [← Real.rpow_intCast, Real.logb_rpow two_pos (by norm_num)]

/-- The crowded mass of (44.5) [eq:FS5] on a window row `R_j = 2^n` is at most
`5 c⁻² R_n² α_j q_j(R_n)²` with the aperture indicator at `δ' ≤ δ`, at the index `k` with
`n = k + G'` that the window provides. -/
private theorem ssi_crowd_pt {S : Matrix (Site N) (Site N) ℂ} {G : Site N → ℝ}
    (hG : ∀ i, 0 ≤ G i) {β b h a A δ δ' Kap D ca : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (hca0 : 0 < ca) (hδ : δ' ≤ δ)
    (hca : ∀ j, IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j)
    {s : Finset ℕ} {G' : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hwin : ∀ n : ℤ, |(n : ℝ) - b| ≤ 16 * h ^ 2 → ∃ k ∈ s, ((k + G' : ℕ) : ℤ) = n ∧ P k) :
    fsCrowd S G β b h a A δ Kap D ≤ ∑ j, G j * ∑ k ∈ s, if P k then
      5 / ca ^ 2 * (((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha S j *
        rowQR (scatW S) (2 ^ (k + G')) j ^ 2 *
        (if Kap * D < localAp (scatW S) (2 ^ (k + G')) A δ' j then 1 else 0)) else 0 := by
  have hW0 : ∀ i k, 0 ≤ scatW S i k := si_W_nonneg S
  have hterm : ∀ j (k : ℕ), 0 ≤ (if P k then
      5 / ca ^ 2 * (((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha S j *
        rowQR (scatW S) (2 ^ (k + G')) j ^ 2 *
        (if Kap * D < localAp (scatW S) (2 ^ (k + G')) A δ' j then (1 : ℝ) else 0)) else 0) := by
    intro j k
    by_cases hP : P k
    · rw [ite_eq_left hP]
      refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (si_alpha_nonneg S j)) (sq_nonneg _)) ?_)
      split_ifs <;> norm_num
    · rw [ite_eq_right hP]
  unfold fsCrowd
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hc
  swap
  · exact mul_nonneg (hG j) (Finset.sum_nonneg fun k _ => hterm j k)
  obtain ⟨hw, hcr⟩ := hc
  obtain ⟨κ, hκ, hlog⟩ := ssi_logb_R S β b j
  have hwin' := hw.2
  rw [hlog] at hwin'
  obtain ⟨k, hks, hkn, hPk⟩ := hwin κ hwin'
  have hR : rowRadius S β b j = (2 : ℝ) ^ (k + G') := by
    rw [hκ, ← hkn, zpow_natCast]
  obtain ⟨hR0, -, hE5, -⟩ := rowRadius_spec S hβ hβ8 hw.1.1
  have hq := hca j hw.1
  rw [hR] at hq hcr hR0 hE5
  have hcr' := lt_of_lt_of_le hcr (ssi_localAp_mono (scatW S) hW0 _ A hδ j)
  have hQ := (si_Q_bd hβ.le b ((2 : ℝ) ^ (k + G'))).2
  set R := (2 : ℝ) ^ (k + G')
  set q := rowQR (scatW S) R j
  have hα := si_alpha_nonneg S j
  have hq1 : 1 ≤ q ^ 2 / ca ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hca0.le hq 2
  have hβ2 : β / 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have key : scatAlpha S j * fsE S β b j ≤
      5 / ca ^ 2 * (R ^ 2 * scatAlpha S j * q ^ 2 * 1) := by
    have h1 : fsE S β b j ≤ 5 * R ^ 2 := by nlinarith [sq_nonneg R]
    calc scatAlpha S j * fsE S β b j ≤ scatAlpha S j * (5 * R ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hα
      _ ≤ scatAlpha S j * (5 * R ^ 2) * (q ^ 2 / ca ^ 2) :=
          le_mul_of_one_le_right (by positivity) hq1
      _ = 5 / ca ^ 2 * (R ^ 2 * scatAlpha S j * q ^ 2 * 1) := by ring
  have hsingle := Finset.single_le_sum (fun k _ => hterm j k) hks
  rw [ite_eq_left hPk, ite_eq_left hcr'] at hsingle
  calc G j * scatAlpha S j * fsE S β b j = G j * (scatAlpha S j * fsE S β b j) := by ring
    _ ≤ G j * (5 / ca ^ 2 * (R ^ 2 * scatAlpha S j * q ^ 2 * 1)) :=
        mul_le_mul_of_nonneg_left key (hG j)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (hG j)

/-- `0 ≤ q_i(R) ≤ |Λ|`. -/
private theorem ssi_rowQR_bd (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i : Site N) :
    0 ≤ rowQR (scatW S) R i ∧ rowQR (scatW S) R i ≤ Fintype.card (Site N) := by
  change 0 ≤ ∑ k, scatP S i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ∧
    ∑ k, scatP S i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ≤ _
  have h := si_sum_bd (Finset.univ : Finset (Site N)) (M := 1)
    (f := fun k => scatP S i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2)) zero_le_one
    fun k _ => (si_mul_bd ⟨si_P_nonneg S i k, si_P_le_one S i k⟩
      ⟨le_min zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _)), min_le_left _ _⟩).imp_right
      fun h => h.trans_eq (one_mul 1)
  simpa using h

/-- The aperture integrand `R² α_r q_r(R)² 1{K D < 𝒩_r(R; A, δ)}` of Lemma 45.4 at `R = 2^n`
is measurable and bounded for a measurable unitary matrix. -/
private theorem ssi_Y_good {α : Type*} [MeasurableSpace α]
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
  · have hq := ssi_rowQR_bd (S p) ((2 : ℝ) ^ n) r
    have hι : 0 ≤ (if KD < localAp (scatW (S p)) (2 ^ n) A δ r then (1 : ℝ) else 0) ∧
        (if KD < localAp (scatW (S p)) (2 ^ n) A δ r then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have h := si_mul_bd (si_mul_bd (si_mul_bd
      (show 0 ≤ ((2 : ℝ) ^ n) ^ 2 ∧ ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 from
        ⟨by positivity, le_rfl⟩)
      ⟨si_alpha_nonneg _ r, si_alpha_le (hU p) r⟩)
      ⟨sq_nonneg _, pow_le_pow_left₀ hq.1 hq.2 2⟩) hι
    exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- `Σ_j G_j α_j E_j = Σ_{jk} W_{jk} G_j Q(r_{jk})`: the integrand of `𝓕` in (44.1). -/
private theorem ssi_E_wEnergy (S : Matrix (Site N) (Site N) ℂ) (G : Site N → ℝ) (β b : ℝ) :
    ∑ j, G j * scatAlpha S j * fsE S β b j = wEnergy S fun i k =>
      G i * profU (fun v => β / 2 * Real.exp (-(β * |v|))) b ‖siteVec N i - siteVec N k‖ := by
  unfold wEnergy fsE
  simp only [si_profU]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [si_W_eq]; ring

end SsiRows

/-! ### The error terms of the entropy and weak-link bounds -/

section SsiErr

/-- The tail `ξ` of (43.11) for `ψ(v) = (β/2)e^{−β|v|}` when the gap `log₂ L₀ − b(s)` is at
least `γ` on `[0, t₀]`. -/
private theorem ssi_profTail_le {β γ L₀ t₀ : ℝ} (hβ : 0 < β) {b : ℝ → ℝ}
    (hb : ∀ s ∈ Set.Icc 0 t₀, γ ≤ Real.logb 2 L₀ - b s) :
    profTail (fun v => β / 2 * Real.exp (-(β * |v|))) b L₀ t₀ ≤
      β / 2 * Real.exp (-(β * γ)) := by
  unfold profTail
  refine Real.sSup_le ?_ (by positivity)
  rintro x ⟨v, ⟨s, hs, hv⟩, rfl⟩
  have h1 : γ ≤ |v| := (hb s hs).trans (hv.trans (le_abs_self v))
  have := Real.exp_le_exp.2 (show -(β * |v|) ≤ -(β * γ) by nlinarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- The bound `Δ ≤ 2e^{−20h}` of §45.2.7 for the curve `b = c + z`, `r_*(s) = 2^{c(s) − 40h²}`,
`β h = 1`, when `c + z + 3h³ ≤ m` on `[0, t₀]`. -/
private theorem ssi_clipDelta_le {β h z t₀ : ℝ} {m : ℕ} {c : ℝ → ℝ} (hβ : 0 < β)
    (hβh : β * h = 1) (h14 : 14 ≤ h) (hz : 0 ≤ z)
    (hm : ∀ s ∈ Set.Icc 0 t₀, c s + z + 3 * h ^ 3 ≤ m) :
    clipDelta (fun v => β / 2 * Real.exp (-(β * |v|))) (fun s => c s + z)
      (fun s => (2 : ℝ) ^ (c s - 40 * h ^ 2)) (2 ^ m) t₀ ≤ 2 * Real.exp (-(20 * h)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hβ1 : β ≤ 1 := by nlinarith
  have hpow : ∀ x : ℝ, x ≤ -(20 * h ^ 2) → (2 : ℝ) ^ x ≤ Real.exp (-(20 * h)) := by
    intro x hx
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  unfold clipDelta
  refine Real.sSup_le ?_ (by positivity)
  rintro x ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
  simp only [Set.mem_Ioi] at hr
  simp only
  set v := Real.logb 2 r - (c s + z) with hv
  have hb1 : min 1 (r / 2 ^ m) + min 1 ((2 : ℝ) ^ (c s - 40 * h ^ 2) / r) ≤ 2 := by
    linarith [min_le_left (1 : ℝ) (r / 2 ^ m),
      min_le_left (1 : ℝ) ((2 : ℝ) ^ (c s - 40 * h ^ 2) / r)]
  have hb0 : 0 ≤ min 1 (r / 2 ^ m) + min 1 ((2 : ℝ) ^ (c s - 40 * h ^ 2) / r) :=
    add_nonneg (le_min zero_le_one (by positivity)) (le_min zero_le_one (by positivity))
  have hψ0 : 0 ≤ β / 2 * Real.exp (-(β * |v|)) := by positivity
  rcases le_or_gt (20 * h ^ 2) |v| with hvb | hvb
  · have hψ : β / 2 * Real.exp (-(β * |v|)) ≤ Real.exp (-(20 * h)) := by
      have h1 : -(β * |v|) ≤ -(20 * h) := by nlinarith
      have := Real.exp_le_exp.2 h1
      have : β / 2 ≤ 1 := by linarith
      nlinarith [Real.exp_pos (-(β * |v|))]
    nlinarith [Real.exp_pos (-(20 * h))]
  · have hψ : β / 2 * Real.exp (-(β * |v|)) ≤ 1 := by
      have : Real.exp (-(β * |v|)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg v])
      nlinarith
    have hrr : r = (2 : ℝ) ^ (Real.logb 2 r) := (Real.rpow_logb two_pos (by norm_num) hr).symm
    have hm' := hm s hs
    have e1 : r / 2 ^ m = (2 : ℝ) ^ (v + (c s + z) - m) := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, hv, sub_add_cancel, ← hrr]
    have e2 : (2 : ℝ) ^ (c s - 40 * h ^ 2) / r = (2 : ℝ) ^ (-(40 * h ^ 2) - v - z) := by
      conv_lhs => rw [hrr]
      rw [← Real.rpow_sub two_pos, hv]
      ring_nf
    have hv' := abs_lt.1 hvb
    have h3 : 40 * h ^ 2 ≤ 3 * h ^ 3 := by nlinarith
    have t1 : min 1 (r / 2 ^ m) ≤ Real.exp (-(20 * h)) :=
      (min_le_right _ _).trans (by rw [e1]; exact hpow _ (by nlinarith))
    have t2 : min 1 ((2 : ℝ) ^ (c s - 40 * h ^ 2) / r) ≤ Real.exp (-(20 * h)) :=
      (min_le_right _ _).trans (by rw [e2]; exact hpow _ (by nlinarith))
    calc β / 2 * Real.exp (-(β * |v|)) *
          (min 1 (r / 2 ^ m) + min 1 ((2 : ℝ) ^ (c s - 40 * h ^ 2) / r))
        ≤ 1 * (Real.exp (-(20 * h)) + Real.exp (-(20 * h))) :=
          mul_le_mul hψ (add_le_add t1 t2) hb0 zero_le_one
      _ = 2 * Real.exp (-(20 * h)) := by ring

/-- The pair profile at time zero: `u_0(r) ≤ e^{−βγ} r² + 2^{−2a₀} r⁴` when `b(0) ≥ a₀ + γ`. -/
private theorem ssi_profU_le {β γ B : ℝ} {a₀ : ℕ} (hβ : 0 < β) (hβ2 : β ≤ 2)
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
private theorem ssi_pi_dirac (m : ℕ) :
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
private theorem ssi_clockMix_zero (m : ℕ) (ν : Fin m → Measure ℝ)
    (F : Finset (Fin m) → (Fin m → ℝ) → ℝ) : clockMix ν F 0 = F ∅ 0 := by
  unfold clockMix
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · have hw : clockWeight m 0 ∅ = 1 := by simp [clockWeight]
    have hl : stateLaw ν ∅ = Measure.dirac (fun _ : Fin m => (0 : ℝ)) := by
      unfold stateLaw
      simp only [Finset.notMem_empty, ite_false]
      exact ssi_pi_dirac m
    rw [hw, hl, one_mul, integral_dirac]
    rfl
  · intro A _ hA
    have hc : A.card ≠ 0 := Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hA)
    have : clockWeight m 0 A = 0 := by simp [clockWeight, zero_pow hc]
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- With no closed copy and no shift the aggregate state is `S(0)`. -/
private theorem ssi_state_empty (e : Experiment) (hncp : 0 < e.ncp) (w : e.Sample) :
    e.state w ∅ 0 = e.initial w := by
  have hc : e.closed ∅ = ∅ := by simp [Experiment.closed]
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  unfold Experiment.state Experiment.initial physCopyState
  rw [hc]
  have h1 : physHam (torusHam e.N w.1) w.2 (∅ : Finset (Site e.N × Fin e.ncp))
      ((0 : Fin e.m → ℝ) ∘ e.lab) = torusHam e.N w.1 := by
    simp [physHam]
  have h2 : physAbsorb w.2 e.τ (∅ : Finset (Site e.N × Fin e.ncp)) = w.2 := by
    funext x
    simp only [physAbsorb, copyT, copyBeta, openCount]
    simp
    field_simp
    ring
  rw [h1, h2]

/-- `f̄(0) = V⁻¹ E d(S(0))`. -/
private theorem ssi_energy_zero (e : Experiment) (hncp : 0 < e.ncp) :
    e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
  unfold Experiment.energy Experiment.mean
  simp only [ssi_clockMix_zero, ssi_state_empty e hncp]

/-- The initial entries are measurable and the initial state is a.s. a symmetric unitary. -/
private theorem ssi_initial (e : Experiment) (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) :
    (∀ i k, Measurable fun w : e.Sample => e.initial w i k) ∧
    ∀ᵐ w ∂e.law, e.initial w ∈ unitaryGroup (Site e.N) ℂ ∧ (e.initial w)ᵀ = e.initial w := by
  refine ⟨fun i k => ?_, ?_⟩
  · have h := (e.state_measurable ∅ i k).comp (measurable_id.prodMk
      (measurable_const : Measurable fun _ : e.Sample => (0 : Fin e.m → ℝ)))
    simpa only [Function.comp_def, ssi_state_empty e hncp, id] using h
  · filter_upwards [e.law_marks] with w hw
    have hw' : ∀ x, 0 ≤ w.2 x := fun x => by
      rcases hw x with h | h
      · rw [h]
      · rw [h]; unfold markProb; positivity
    rw [← ssi_state_empty e hncp]
    exact e.state_unitary hτ0 hτ1 hw' ∅ 0

/-- The initial energy and fourth moment are integrable. -/
private theorem ssi_initial_int (e : Experiment) (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) (hmass : e.law Set.univ ≤ 1) :
    Integrable (fun w => transEnergy (e.initial w)) e.law ∧
    Integrable (fun w => fourthEnergy (e.initial w)) e.law := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  obtain ⟨hm, hu⟩ := ssi_initial e hncp hτ0 hτ1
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

/-- The initial term `𝓑₀` of (43.11) for `ψ(v) = (β/2)e^{−β|v|}` when `b(0) ≥ a₀ + γ`: split
at `R_{a₀}`, `𝓑₀ ≤ e^{−βγ} f̄(0) + 2^{−2a₀} V⁻¹ E F⁽⁴⁾(0)`. -/
private theorem ssi_initB_le (e : Experiment) (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) (hmass : e.law Set.univ ≤ 1) {β γ : ℝ} {a₀ : ℕ} (hβ : 0 < β)
    (hβ2 : β ≤ 2) {b : ℝ → ℝ} (hb : (a₀ : ℝ) + γ ≤ b 0) :
    e.initB (fun v => β / 2 * Real.exp (-(β * |v|))) b ≤
      Real.exp (-(β * γ)) * (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law) +
        (((2 : ℝ) ^ a₀) ^ 2)⁻¹ *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law) := by
  obtain ⟨hd, hF⟩ := ssi_initial_int e hncp hτ0 hτ1 hmass
  set c := (((2 : ℝ) ^ a₀) ^ 2)⁻¹
  have hpt : ∀ w : e.Sample, ∑ i, ∑ k, scatW (e.initial w) i k *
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
    have := mul_le_mul_of_nonneg_left (ssi_profU_le hβ hβ2 hb ‖siteVec e.N i - siteVec e.N k‖)
      (si_W_nonneg (e.initial w) i k)
    linarith
  have hnn : ∀ w : e.Sample, 0 ≤ ∑ i, ∑ k, scatW (e.initial w) i k *
      profU (fun v => β / 2 * Real.exp (-(β * |v|))) (b 0) ‖siteVec e.N i - siteVec e.N k‖ :=
    fun w => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg
      (si_W_nonneg _ i k) (by unfold profU; split_ifs <;> positivity)
  unfold Experiment.initB
  have hmono := integral_mono_of_nonneg (ae_of_all _ hnn)
    ((hd.const_mul (Real.exp (-(β * γ)))).add (hF.const_mul c)) (ae_of_all _ hpt)
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hd.const_mul _) (hF.const_mul _), integral_const_mul,
    integral_const_mul] at hmono
  have := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (sq_nonneg (e.N : ℝ)))
  linarith

/-- `V⁻¹ E d(S(0)) = f̄(0) ≤ 𝔣`. -/
private theorem ssi_energy0_le (e : Experiment) [IsProbabilityMeasure e.shift]
    (hmass : e.law Set.univ ≤ 1) (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    {T F : ℝ} (hT : 0 ≤ T) (hF : e.fsup T ≤ F) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law ≤ F := by
  have hw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
    filter_upwards [e.law_marks] with w hw x
    rcases hw x with h | h
    · rw [h]
    · rw [h]; unfold markProb; positivity
  have htm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      transEnergy (e.state p.1 A p.2) := fun A => by
    simp only [transEnergy_eq_sum_siteEnergy]
    exact Finset.measurable_sum _ fun i _ => si_site_meas e A i
  have hnn : ∀ w A y, 0 ≤ transEnergy (e.state w A y) := fun w A y => by
    rw [transEnergy_eq_sum_siteEnergy]; exact Finset.sum_nonneg fun i _ => si_site_nonneg _ i
  have htb : ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
    filter_upwards [hw] with w hw A y
    rw [abs_of_nonneg (hnn w A y)]
    exact transEnergy_le (e.state_unitary hτ0.le hτ1.le hw A y).1
  have hcont : Continuous e.energy := by
    unfold Experiment.energy
    exact continuous_const.mul (si_mean_sum e hmass htm htb).2
  have hbdd : BddAbove (e.energy '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
  rw [← ssi_energy_zero e hncp]
  exact (le_csSup hbdd (Set.mem_image_of_mem _ ⟨le_rfl, hT⟩)).trans hF

/-- `0 ≤ Z_j ≤ 4c²α_j` when every `|X_l| ≤ c`. -/
private theorem ssi_rowZ_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (j : Site N) :
    0 ≤ rowZ (scatW S) f j ∧ rowZ (scatW S) f j ≤ 4 * c ^ 2 * scatAlpha S j := by
  have hα := si_alpha_nonneg S j
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf j)
  have h0 : 0 ≤ rowZ (scatW S) f j := div_nonneg (sq_nonneg _) hα
  refine ⟨h0, ?_⟩
  have hn : ‖rowCent (scatW S) f j‖ ≤ 2 * c * scatAlpha S j := by
    unfold rowCent scatAlpha
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (si_W_nonneg S j k)]
    have : ‖f k - f j‖ ≤ 2 * c := (norm_sub_le _ _).trans (by linarith [hf k, hf j])
    nlinarith [si_W_nonneg S j k]
  rcases hα.eq_or_lt with h | h
  · change ‖rowCent (scatW S) f j‖ ^ 2 / scatAlpha S j ≤ _
    rw [← h, div_zero]; positivity
  · change ‖rowCent (scatW S) f j‖ ^ 2 / scatAlpha S j ≤ _
    rw [div_le_iff₀ h]
    have := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith

/-- The weighted tagged centroid `Z'_{ψ,≥}` of §43.3.1 is measurable and bounded in a
parameter on which the matrix, the centre, the offset curve and `r_*` depend measurably. -/
private theorem ssi_clipZ_good {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) (m : ℕ) {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (hU : ∀ p, S p ∈ unitaryGroup (Site N) ℂ) {y : α → ℝ × ℝ} (hy : Measurable y)
    {bs rs : α → ℝ} (hbs : Measurable bs) (hrs : Measurable rs) {β : ℝ} (hβ : 0 < β) :
    Measurable (fun p => clipZ N m g (y p) (S p) (fun v => β / 2 * Real.exp (-(β * |v|)))
      (bs p) (rs p)) ∧
    ∃ B, ∀ p, |clipZ N m g (y p) (S p) (fun v => β / 2 * Real.exp (-(β * |v|)))
      (bs p) (rs p)| ≤ B := by
  set n := (Fintype.card (Site N) : ℝ)
  set c := |sphereC N (2 ^ m)|
  have hX : ∀ x l, ‖sphereTest N (2 ^ m) x l‖ ≤ c := fun x l => (sphere_norm_stereo _ _ _ _).le
  have hW : ∀ i k, Measurable fun p => scatW (S p) i k := si_W_meas hS
  have hψ : ∀ (b r : ℝ), 0 ≤ profPsi (fun v => β / 2 * Real.exp (-(β * |v|))) b r ∧
      profPsi (fun v => β / 2 * Real.exp (-(β * |v|))) b r ≤ β / 2 := fun b r => by
    rw [si_profPsi]
    unfold fsPsi
    split_ifs
    · refine ⟨by positivity, mul_le_of_le_one_right (by positivity) ?_⟩
      exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (Real.logb 2 r - b)])
    · exact ⟨le_rfl, by positivity⟩
  have hψm : ∀ r : ℝ, Measurable fun p =>
      profPsi (fun v => β / 2 * Real.exp (-(β * |v|))) (bs p) r := fun r => by
    simp only [si_profPsi]
    unfold fsPsi
    split_ifs
    · fun_prop
    · exact measurable_const
  unfold clipZ
  refine ⟨si_tA_meas hg m hy ?_, ⟨C₀ / L ^ 2 * (volume.real (torusBox N) *
    (n * ((n * (1 * (β / 2))) * (4 * c ^ 2 * (n * 4))))), fun p => si_tA_bd hg m (y p)
    fun x => ?_⟩⟩
  · simp only [Finset.sum_filter]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ?_ measurable_const
    · have hE : Measurable fun v : α × (ℝ × ℝ) =>
          rowEn (scatW (S v.1)) (siteVec N) j / scatAlpha (S v.1) j :=
        (Finset.measurable_sum _ fun k _ => ((hW j k).comp measurable_fst).mul
          measurable_const).div ((si_alpha_meas hS j).comp measurable_fst)
      exact measurableSet_le ((hrs.comp measurable_fst).pow_const 2) hE
    · refine (Finset.measurable_sum _ fun i _ => ((si_P_meas hS j i).comp measurable_fst).mul
        ((hψm _).comp measurable_fst)).mul ?_
      have hXm : ∀ l, Measurable fun v : α × (ℝ × ℝ) => sphereTest N (2 ^ m) v.2 l :=
        fun l => (si_test_cont _ l).measurable.comp measurable_snd
      unfold rowZ rowCent wAlpha
      exact ((Finset.measurable_sum _ fun k _ => ((hW j k).comp measurable_fst).smul
        ((hXm k).sub (hXm j))).norm.pow_const 2).div
        (Finset.measurable_sum _ fun k _ => (hW j k).comp measurable_fst)
  · have hb := si_sum_bd (Finset.univ.filter fun j => rs p ^ 2 ≤
        rowEn (scatW (S p)) (siteVec N) j / scatAlpha (S p) j)
      (M := (n * (1 * (β / 2))) * (4 * c ^ 2 * (n * 4))) (by positivity) fun j _ =>
      si_mul_bd (si_sum_bd (Finset.univ : Finset (Site N))
        (f := fun i => scatP (S p) j i * profPsi (fun v => β / 2 * Real.exp (-(β * |v|)))
          (bs p) ‖siteVec N i - siteVec N j‖) (M := 1 * (β / 2)) (by positivity) fun i _ =>
        si_mul_bd ⟨si_P_nonneg _ _ _, si_P_le_one _ _ _⟩ (hψ _ _))
        ((ssi_rowZ_le (S p) (hX x) j).imp_right fun h2 =>
          h2.trans (mul_le_mul_of_nonneg_left (si_alpha_le (hU p) j) (by positivity)))
    rw [abs_of_nonneg hb.1]
    exact hb.2

end SsiErr

section SsiZ

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The tagged centroid term of (43.22) [eq:FF2] at the step data: for `r_*(s) =
2^{b₀(s) − 40h²}` its offset integral over `[0, Z]` is at most `⟨𝒵⟩` of (44.7) [eq:FS6]. -/
private theorem ssi_brZ (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {jt : ℕ} (hjt : jt ≤ ng) (m : ℕ) {Bs : ℝ} (hBs : 0 < Real.log Bs) (D : ℝ) {Z : ℝ}
    (hZ : 0 ≤ Z) (b₀ : ℝ → ℝ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) :
    IntervalIntegrable (fun z => e.cInt hν gr 𝒜 (fun k y ω => clipZ e.N m g y (e.nodeS ω k)
      (fun v => 1 / Real.log Bs / 2 * Real.exp (-(1 / Real.log Bs * |v|)))
      (b₀ (clockTime gr k) + z) ((2 : ℝ) ^ (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2))) jt)
      volume 0 Z ∧
    (∀ z, 0 ≤ e.cInt hν gr 𝒜 (fun k y ω => clipZ e.N m g y (e.nodeS ω k)
      (fun v => 1 / Real.log Bs / 2 * Real.exp (-(1 / Real.log Bs * |v|)))
      (b₀ (clockTime gr k) + z) ((2 : ℝ) ^ (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2))) jt) ∧
    ∫ z in (0 : ℝ)..Z, e.cInt hν gr 𝒜 (fun k y ω => clipZ e.N m g y (e.nodeS ω k)
      (fun v => 1 / Real.log Bs / 2 * Real.exp (-(1 / Real.log Bs * |v|)))
      (b₀ (clockTime gr k) + z) ((2 : ℝ) ^ (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2))) jt ≤
      (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).Zavg := by
  set β := 1 / Real.log Bs with hβdef
  have hβ : 0 < β := by positivity
  set ψ : ℝ → ℝ := fun v => β / 2 * Real.exp (-(β * |v|)) with hψ
  have hfin := si_grid_fin e hν gr hmass
  have hbox := si_box_fin e.N
  have hSm : ∀ s i k, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
      (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, s) i k :=
    fun s i k => (si_gS_meas e (n := ng) (gridIdx gr s) i k).comp measurable_fst
  have hSU : ∀ s (p : e.GridΩ ng × (ℝ × ℝ)),
      (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, s) ∈ unitaryGroup (Site e.N) ℂ :=
    fun s p => (si_gS_unitary e hτ0 hτ1 p.1 (gridIdx gr s)).1
  have hclip0 : ∀ y S (bs rs : ℝ), 0 ≤ clipZ e.N m g y S ψ bs rs := fun y S bs rs => by
    unfold clipZ
    refine si_tA_nonneg hg m y fun f => Finset.sum_nonneg fun j _ => mul_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (si_P_nonneg _ _ _) ?_) ?_
    · unfold profPsi; split_ifs <;> positivity
    · unfold rowZ
      exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => si_W_nonneg _ _ _)
  set Φ : (e.GridΩ ng × ℝ) × (ℝ × ℝ) → ℝ → ℝ := fun q z =>
    clipZ e.N m g q.2 ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1) ψ (b₀ q.1.2 + z)
      ((2 : ℝ) ^ (b₀ q.1.2 - 40 * Real.log Bs ^ 2))
    with hΦdef
  have hΦ : ∀ s, Measurable (fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => Φ ((p.1.1, s), p.1.2) p.2) ∧
      ∃ B, ∀ (p : e.GridΩ ng × (ℝ × ℝ)) z, z ∈ Set.Icc 0 Z → |Φ ((p.1, s), p.2) z| ≤ B := by
    intro s
    obtain ⟨hm, B, hB⟩ := ssi_clipZ_good hg m (α := (e.GridΩ ng × (ℝ × ℝ)) × ℝ)
      (S := fun p => (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1.1, s))
      (fun i k => (hSm s i k).comp measurable_fst)
      (fun p => hSU s p.1) (y := fun p => p.1.2) (measurable_snd.comp measurable_fst)
      (bs := fun p => b₀ s + p.2) (rs := fun _ => (2 : ℝ) ^ (b₀ s - 40 * Real.log Bs ^ 2))
      (measurable_const.add measurable_snd) measurable_const hβ
    exact ⟨hm, B, fun p z _ => hB (p, z)⟩
  obtain ⟨h1, h2, h3⟩ := ssi_brk e hν gr hmass 𝒜 h𝒜 jt m Bs D hZ b₀ g Φ hΦ
  have hc : ∀ z, e.cInt hν gr 𝒜 (fun k y ω => Φ ((ω, clockTime gr k), y) z) jt =
      e.cInt hν gr 𝒜 (fun k y ω => clipZ e.N m g y (e.nodeS ω k) ψ
        (b₀ (clockTime gr k) + z) ((2 : ℝ) ^ (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2))) jt :=
    fun z => ssi_cInt_congr e hν gr 𝒜 jt _ _ fun k hk y => by
      filter_upwards [ssi_guard e hν gr k] with ω hω
      change clipZ e.N m g y (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω (gridIdx gr (clockTime gr k))
        else 1) ψ _ _ = _
      rw [si_gridIdx_time gr (hk.le.trans hjt), hω]
  refine ⟨h2.congr fun z _ => hc z, fun z => ?_, ?_⟩
  · rw [← hc z]
    exact ssi_cInt_nonneg e hν gr 𝒜 jt _ fun k _ y ω => hclip0 _ _ _ _
  rw [← intervalIntegral.integral_congr fun z _ => hc z, ← h1]
  -- the tagged variance on a slice
  set V : (e.GridΩ ng × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
    testAt e.N m g q.2 fun f => fsVar ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1)
      ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).chi q.1)
      (vecYsq ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1) f) with hV
  have hVi : ∀ i, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => V ((p.1, clockTime gr i), p.2))
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
    intro i
    set s := clockTime gr i
    have hW : ∀ j k, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
        scatW ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, s)) j k :=
      si_W_meas (hSm s)
    have hχm : ∀ j, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
        (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).chi (p.1, s) j := fun j => by
      have hE : Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
          rowEn (scatW ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, s))) (siteVec e.N) j /
            scatAlpha ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, s)) j :=
        (Finset.measurable_sum _ fun k _ => (hW j k).mul measurable_const).div
          (si_alpha_meas (hSm s) j)
      refine Measurable.ite (measurableSet_le ?_ hE) measurable_const measurable_const
      change Measurable fun _ => (2 : ℝ) ^ (2 * (b₀ s - 40 * Real.log Bs ^ 2))
      exact measurable_const
    have hχ1 : ∀ (p : e.GridΩ ng × (ℝ × ℝ)) j,
        0 ≤ (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).chi (p.1, s) j ∧
          (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).chi (p.1, s) j ≤ 1 :=
      fun p j => by unfold FSData.chi; split_ifs <;> norm_num
    obtain ⟨hm, B, hB⟩ := si_Zint hg m (hSm s) (hSU s) hχm hχ1 measurable_snd
    refine Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_of_nonneg (hB p).1).le.trans (hB p).2
  have hZa : (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).Zavg =
      (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).avg V := rfl
  rw [hZa, si_avg_eq e hν gr hmass 𝒜 h𝒜 jt m Bs D Z b₀ g V hVi]
  change (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).avg (fun q => ∫ z in (0 : ℝ)..Z, Φ q z) ≤ _
  refine le_of_eq_of_le (si_avg_eq e hν gr hmass 𝒜 h𝒜 jt m Bs D Z b₀ g
    (fun q => ∫ z in (0 : ℝ)..Z, Φ q z) fun i => (h3 (clockTime gr i)).2) ?_
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (si_step_nonneg gr i)
  refine (si_cAvg_lin e hν gr hmass 𝒜 h𝒜 _ _ (h3 (clockTime gr i)).2 (hVi i)).2 fun y ω => ?_
  simp only [hΦdef, hV]
  have hsq : ((2 : ℝ) ^ (b₀ (clockTime gr i) - 40 * Real.log Bs ^ 2)) ^ 2 =
      (2 : ℝ) ^ (2 * (b₀ (clockTime gr i) - 40 * Real.log Bs ^ 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring_nf
  have hle := si_clipZ_le hg m y (hSU (clockTime gr i) (ω, y)) hβ hZ (b₀ (clockTime gr i))
    ((2 : ℝ) ^ (b₀ (clockTime gr i) - 40 * Real.log Bs ^ 2))
  rw [hsq] at hle
  exact hle

end SsiZ


/-! ### Elementary facts -/

section SsiReal

/-- If `x ≤ y + c(λa + b/λ)/2` for every `λ > 0`, then `x ≤ y + c√(ab)`. -/
private theorem ssi_opt {x y c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → x ≤ y + c * ((l * a + b / l) / 2)) :
    x ≤ y + c * Real.sqrt (a * b) := by
  by_contra hlt
  push Not at hlt
  set δ := x - (y + c * Real.sqrt (a * b)) with hδ
  have hδ0 : 0 < δ := by linarith
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have hl : 0 < (c * b + 1) / δ := by positivity
    have h1 := h _ hl
    have key : c * ((((c * b + 1) / δ) * 0 + b / ((c * b + 1) / δ)) / 2) < δ := by
      have e1 : c * ((((c * b + 1) / δ) * 0 + b / ((c * b + 1) / δ)) / 2) =
          δ * (c * b / (c * b + 1)) / 2 := by
        rw [mul_zero, zero_add, div_div_eq_mul_div]; ring
      have e2 : c * b / (c * b + 1) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith [mul_nonneg hc hb]
      rw [e1]; nlinarith
    simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at hδ
    linarith
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    have hl : 0 < δ / (c * a + 1) := by positivity
    have h1 := h _ hl
    have key : c * ((δ / (c * a + 1) * a + 0 / (δ / (c * a + 1))) / 2) < δ := by
      have e1 : c * ((δ / (c * a + 1) * a + 0 / (δ / (c * a + 1))) / 2) =
          δ * (c * a / (c * a + 1)) / 2 := by
        rw [zero_div, add_zero]; ring
      have e2 : c * a / (c * a + 1) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith [mul_nonneg hc ha]
      rw [e1]; nlinarith
    simp only [mul_zero, Real.sqrt_zero, add_zero] at hδ
    linarith
  · have hl : 0 < Real.sqrt b / Real.sqrt a := div_pos (Real.sqrt_pos.2 hb0) (Real.sqrt_pos.2 ha0)
    have h1 := h _ hl
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have hsa0 := Real.sqrt_pos.2 ha0
    have hsb0 := Real.sqrt_pos.2 hb0
    have e : (Real.sqrt b / Real.sqrt a * a + b / (Real.sqrt b / Real.sqrt a)) / 2 =
        Real.sqrt (a * b) := by
      rw [Real.sqrt_mul ha]
      field_simp
      nlinarith
    rw [e] at h1
    linarith

/-- For all large `K`: `3 ≤ K`, `q ≤ (log K)⁴`, `c K⁸ ≤ 𝓑 = e^{(log K)⁴}` and
`q (log K)⁴ ≤ r √K`. -/
private theorem ssi_large (c q r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → 3 ≤ K ∧ q ≤ Real.log K ^ 4 ∧ c * K ^ 8 ≤ boxScale K ∧
      q * Real.log K ^ 4 ≤ r * Real.sqrt K := by
  refine ⟨Real.exp (max (max (max 2 (8 + |Real.log c|)) q) (3840 * q / r)), fun K hK => ?_⟩
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hK
  have hKe : Real.exp (Real.log K) = K := Real.exp_log hK0
  have hL : max (max (max 2 (8 + |Real.log c|)) q) (3840 * q / r) ≤ Real.log K := by
    rw [← Real.exp_le_exp, hKe]; exact hK
  set L := Real.log K
  have hL2 : 2 ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hL
  have hL8 : 8 + |Real.log c| ≤ L := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_left _ _)) (le_max_left _ _)) hL
  have hLq : q ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLr : 3840 * q / r ≤ L := le_trans (le_max_right _ _) hL
  have hL4 : L ≤ L ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨?_, hLq.trans hL4, ?_, ?_⟩
  · have := Real.add_one_le_exp L
    rw [hKe] at this; linarith
  · unfold boxScale
    have h1 : c * K ^ 8 = Real.exp (Real.log c + 8 * L) := by
      rw [Real.exp_add, Real.exp_log hc, show (8 : ℝ) * L = ((8 : ℕ) : ℝ) * L by norm_num,
        Real.exp_natCast_mul, hKe]
    rw [h1, Real.exp_le_exp]
    have h3 : L ≤ L ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have : L ^ 4 = L * L ^ 3 := by ring
    have hab := le_abs_self (Real.log c)
    have ha0 := abs_nonneg (Real.log c)
    change Real.log c + 8 * L ≤ L ^ 4
    have h4 : L * (8 + |Real.log c|) ≤ L * L ^ 3 :=
      mul_le_mul_of_nonneg_left (hL8.trans h3) (by linarith)
    nlinarith
  · have hs : Real.sqrt K = Real.exp (L / 2) := by rw [Real.exp_half, hKe]
    have h5 := Real.pow_div_factorial_le_exp (x := L / 2) (by linarith) 5
    rw [hs]
    have hf : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hf] at h5
    have hqL : q ≤ r * L / 3840 := by
      rw [div_le_iff₀ hr] at hLr; rw [le_div_iff₀ (by norm_num)]; linarith
    have hL40 : 0 ≤ L ^ 4 := by positivity
    calc q * L ^ 4 ≤ r * L / 3840 * L ^ 4 := mul_le_mul_of_nonneg_right hqL hL40
      _ = r * ((L / 2) ^ 5 / 120) := by ring
      _ ≤ r * Real.exp (L / 2) := mul_le_mul_of_nonneg_left h5 hr.le

/-- `log 𝓑 = (log K)⁴` and `𝓑^y = e^{(log K)⁴ y}`. -/
private theorem ssi_Bs (K y : ℝ) :
    Real.log (boxScale K) = Real.log K ^ 4 ∧
      boxScale K ^ y = Real.exp (Real.log K ^ 4 * y) := by
  unfold boxScale
  exact ⟨Real.log_exp _, by rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]⟩

/-- `e^{2K} ≤ (2^{a₀})²` for `a₀ ≥ 3K`. -/
private theorem ssi_two_pow {K : ℝ} {a₀ : ℕ} (ha₀ : 3 * K ≤ a₀) :
    Real.exp (2 * K) ≤ ((2 : ℝ) ^ a₀) ^ 2 := by
  have h2 : (2 : ℝ) ^ a₀ = Real.exp (a₀ * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
  rw [h2, ← Real.exp_natCast_mul]
  rw [Real.exp_le_exp]
  have := Real.log_two_gt_d9
  push_cast
  nlinarith

/-- The window arithmetic of (45.29) [eq:FL21]: for `a₀ + 2h³ + t/16 ≤ b ≤ m − 3h³` and
`16h² + G' + 2 ≤ 2h³`, every integer `n` with `|n − b| ≤ 16h²` is `k + G'` with
`a₀ ≤ k ≤ m − G'`, and every such `k` has `t < 16(k − a₀)`. -/
private theorem ssi_hwin {a₀ m G' : ℕ} {h b t : ℝ} (h0 : 0 ≤ h)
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

/-- Copy counts and meshes for finitely many indices, given one probability proof. -/
private theorem ssi_fin_grid {Q : ℕ → Prop} {T : ℝ} (s : Finset ℕ)
    {R : ℕ → (n : ℕ) → Q n → (ng : ℕ) → GridNodes ng → Prop}
    (h : ∀ k ∈ s, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ hq : Q n, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → R k n hq ng gr) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ hq : Q n, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ k ∈ s,
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → R k n hq ng gr := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun n _ _ => ⟨1, one_pos, fun k hk => absurd hk (Finset.notMem_empty k)⟩⟩
  | insert a s ha ih =>
    obtain ⟨n₁, h₁⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨n₂, h₂⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max n₁ n₂, fun n hn hq => ?_⟩
    obtain ⟨g₁, hg₁, H₁⟩ := h₁ n ((le_max_left _ _).trans hn) hq
    obtain ⟨_, g₂, hg₂, H₂⟩ := h₂ n ((le_max_right _ _).trans hn)
    refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun k hk ng gr hgr => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact H₂ ng gr (gridFits_mono hgr (min_le_right _ _))
    · exact H₁ k hk ng gr (gridFits_mono hgr (min_le_left _ _))

end SsiReal




/-! ### The error terms -/

section SsiBounds

/-- The error terms of (43.11) and (43.21) at the step data: `0 ≤ 𝒟 ≤ K⁴`,
`0 ≤ ℰ ≤ 𝓑^{−100} 𝒟`, `𝓑₀ ≤ 2𝓑^{−50}` and `e^{−K} ≤ 𝓑^{−50}`. -/
private theorem ssi_errs (e : Experiment) [IsProbabilityMeasure e.shift]
    (hmass : e.law Set.univ ≤ 1) (hncp : 0 < e.ncp) {K T κc q ε : ℝ} (hK : 3 ≤ K)
    (hTK : T ≤ K ^ 2) (hKT : K ≤ T) (hτ0 : 0 < e.τ) (hτT : e.τ ≤ Real.exp (-(2 * T)))
    (hε0 : 0 ≤ ε) (hε : ε ≤ boxScale K ^ (-100 : ℝ)) (hinc : IncidentHyp e κc q ε T)
    (hF : e.fsup T ≤ K ^ 2)
    (hF4 : ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K)
    (h50 : 50 ≤ Real.log (boxScale K)) (hK8 : K ^ 8 ≤ boxScale K)
    (hKh : 50 * Real.log (boxScale K) ≤ K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) {a₀ : ℕ}
    (ha₀ : 3 * K ≤ a₀) {b : ℝ → ℝ} (hb : (a₀ : ℝ) + 2 * Real.log (boxScale K) ^ 3 ≤ b 0) :
    0 ≤ ∫ s in (0 : ℝ)..t₀, e.energy s ∧ ∫ s in (0 : ℝ)..t₀, e.energy s ≤ K ^ 4 ∧
    0 ≤ ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ∧
    ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ≤
      boxScale K ^ (-100 : ℝ) * ∫ s in (0 : ℝ)..t₀, e.energy s ∧
    e.initB (fun v => 1 / Real.log (boxScale K) / 2 *
      Real.exp (-(1 / Real.log (boxScale K) * |v|))) b ≤ 2 * boxScale K ^ (-50 : ℝ) ∧
    Real.exp (-K) ≤ boxScale K ^ (-50 : ℝ) := by
  set h := Real.log (boxScale K)
  have hBpos : 0 < boxScale K := Real.exp_pos _
  have hB : boxScale K = Real.exp h := (Real.exp_log hBpos).symm
  have hrp : boxScale K ^ (-50 : ℝ) = Real.exp (-(50 * h)) := by
    rw [Real.rpow_def_of_pos hBpos]; congr 1; ring
  have hT0 : 0 ≤ T := by linarith
  have hτ1 : e.τ < 1 := hτT.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  obtain ⟨hD0, hDle, hE0, hEle⟩ := si_energy e hmass hncp hτ0 hτ1 hε0 hinc hF ht₀ ht₀T
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have heK : Real.exp (-K) ≤ boxScale K ^ (-50 : ℝ) := by
    rw [hrp, Real.exp_le_exp]; linarith
  refine ⟨hD0, hDle.trans (by nlinarith), hE0, hEle.trans (mul_le_mul_of_nonneg_right hε hD0),
    ?_, heK⟩
  have hh0 : 0 < h := by linarith
  have hβ2 : 1 / h ≤ 2 := by rw [div_le_iff₀ hh0]; linarith
  have hI := ssi_initB_le e hncp hτ0.le hτ1.le hmass (β := 1 / h) (γ := 2 * h ^ 3)
    (by positivity) hβ2 hb
  have hE0' := ssi_energy0_le e hmass hncp hτ0 hτ1 hT0 hF
  have hex : Real.exp (-(1 / h * (2 * h ^ 3))) = Real.exp (-(2 * h ^ 2)) := by
    congr 1; field_simp
  rw [hex] at hI
  have h1 : Real.exp (-(2 * h ^ 2)) * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ w, transEnergy (e.initial w) ∂e.law) ≤ boxScale K ^ (-50 : ℝ) := by
    calc _ ≤ Real.exp (-(2 * h ^ 2)) * K ^ 2 :=
          mul_le_mul_of_nonneg_left hE0' (Real.exp_pos _).le
      _ ≤ Real.exp (-(2 * h ^ 2)) * Real.exp h := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← hB]; refine le_trans ?_ hK8
          exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ boxScale K ^ (-50 : ℝ) := by
          rw [← Real.exp_add, hrp, Real.exp_le_exp]; nlinarith
  have h2 : (((2 : ℝ) ^ a₀) ^ 2)⁻¹ * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ w, fourthEnergy (e.initial w) ∂e.law) ≤ boxScale K ^ (-50 : ℝ) := by
    have hp := ssi_two_pow ha₀
    have hp0 : 0 < ((2 : ℝ) ^ a₀) ^ 2 := by positivity
    calc _ ≤ (((2 : ℝ) ^ a₀) ^ 2)⁻¹ * Real.exp K :=
          mul_le_mul_of_nonneg_left hF4 (inv_nonneg.2 hp0.le)
      _ ≤ (Real.exp (2 * K))⁻¹ * Real.exp K :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _) hp) (Real.exp_pos _).le
      _ = Real.exp (-K) := by rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
      _ ≤ _ := heK
  convert hI.trans (add_le_add h1 h2) using 1
  ring

/-- `ψ(v) = (β/2) e^{−β|v|}` is a profile with `β`-Lipschitz logarithm for `0 < β ≤ 2`. -/
private theorem ssi_logLip {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) :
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
private theorem ssi_lip_add {b : ℝ → ℝ} {ν : ℝ} (hb : LipschitzWith ν.toNNReal b) (z : ℝ) :
    LipschitzWith ν.toNNReal fun s => b s + z :=
  LipschitzWith.of_dist_le_mul fun x y => by
    have := hb.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at this
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
    exact this

/-- The error of (43.11) at the step data:
`C ℓ (𝓑₀ + ξ𝒟 + √(𝒟ℰ) + √(ξ𝒟)) ≤ 15 C h K⁴ e^{−25h}`. -/
private theorem ssi_err_arith {h K CE ℓ D E I ξ : ℝ} (h50 : 50 ≤ h) (hK : 1 ≤ K)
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
`c₁P ≤ c₀(1 + c₁)`, `c₀(1 + c₁)K⁸ ≤ e^h` and `η = e^{−5h}/(2(c₁K + 1))`. -/
private theorem ssi_Z_arith {h K c₀ c₁ Z P : ℝ} (h50 : 50 ≤ h) (hK : 1 ≤ K) (hc₁ : 0 < c₁)
    (hZ : Z ≤ c₁ * K) (hP0 : 0 ≤ P) (hP : c₁ * P ≤ c₀ * (1 + c₁))
    (hK8 : c₀ * (1 + c₁) * K ^ 8 ≤ Real.exp h) :
    Z * (P * h * K ^ 4 * Real.exp (-(25 * h)) +
      Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) ≤ Real.exp (-(5 * h)) := by
  have hK0 : 0 < K := by linarith
  have hu0 := Real.exp_pos (-(25 * h))
  have hv0 := Real.exp_pos (-(5 * h))
  have hck : 0 < c₁ * K + 1 := by positivity
  have hE0 : 0 ≤ P * h * K ^ 4 * Real.exp (-(25 * h)) +
      Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)) := by
    have : 0 ≤ h := by linarith
    positivity
  have h1 : c₁ * P * K ^ 5 ≤ Real.exp h := by
    have hK58 : K ^ 5 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
    calc c₁ * P * K ^ 5 ≤ c₀ * (1 + c₁) * K ^ 5 :=
          mul_le_mul_of_nonneg_right hP (by positivity)
      _ ≤ c₀ * (1 + c₁) * K ^ 8 :=
          mul_le_mul_of_nonneg_left hK58 ((mul_nonneg hc₁.le hP0).trans hP)
      _ ≤ _ := hK8
  have h2 : h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have h3 : c₁ * P * K ^ 5 * h * Real.exp (-(25 * h)) ≤ Real.exp (-(5 * h)) / 2 := by
    have hh0 : 0 ≤ h := by linarith
    calc c₁ * P * K ^ 5 * h * Real.exp (-(25 * h))
        ≤ Real.exp h * Real.exp h * Real.exp (-(25 * h)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 hh0 (Real.exp_pos _).le) hu0.le
      _ = Real.exp (-(23 * h)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(5 * h)) / 2 := by
          rw [le_div_iff₀ two_pos, show -(5 * h) = -(23 * h) + 18 * h by ring, Real.exp_add]
          have : 2 ≤ Real.exp (18 * h) := by
            have := Real.add_one_le_exp (18 * h); linarith
          nlinarith [Real.exp_pos (-(23 * h))]
  have h4 : c₁ * K * (Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) ≤ Real.exp (-(5 * h)) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_pos hc₁ hK0]
  calc Z * (P * h * K ^ 4 * Real.exp (-(25 * h)) +
        Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)))
      ≤ c₁ * K * (P * h * K ^ 4 * Real.exp (-(25 * h)) +
        Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) := mul_le_mul_of_nonneg_right hZ hE0
    _ = c₁ * P * K ^ 5 * h * Real.exp (-(25 * h)) +
        c₁ * K * (Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) := by ring
    _ ≤ _ := by linarith

/-- The error of Lemma 45.4 at stage `k ≥ a₀ ≥ 3K` (`active_aperture`):
`e^{−c D} + V⁻¹ E‖Q_k − P_k ∗ d(0)‖₁ + (𝓑^{−50} + ε + e^{−T}) V⁻¹ ∫_0^T E d ≤
(4 + C) K⁴ e^{−50h}`, by Lemma 42.6 (`sphere_initial`) at time zero. -/
private theorem ssi_rest (e : Experiment) [IsProbabilityMeasure e.shift]
    (hmass : e.law Set.univ ≤ 1) (hncp : 0 < e.ncp) {K T κc q ε : ℝ} (hK : 3 ≤ K)
    (hTK : T ≤ K ^ 2) (hKT : K ≤ T) (hτ0 : 0 < e.τ) (hτT : e.τ ≤ Real.exp (-(2 * T)))
    (hε0 : 0 ≤ ε) (hε : ε ≤ boxScale K ^ (-100 : ℝ)) (hinc : IncidentHyp e κc q ε T)
    (hF : e.fsup T ≤ K ^ 2)
    (hF4 : ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K)
    (h50 : 50 ≤ Real.log (boxScale K)) (hKh : 100 * Real.log (boxScale K) ≤ K) {a₀ k : ℕ}
    (ha₀ : 3 * K ≤ a₀) (hk : a₀ ≤ k) {Csi : ℝ} (hCsi : 0 < Csi)
    (hSI : ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
          ∑ j, kerP e.N k x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law ≤
        Csi / ((2 : ℝ) ^ k * (e.N : ℝ) ^ 2) *
          Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
            ∫ w, transEnergy (e.initial w) ∂e.law))
    {cD : ℝ} (hcD : 50 * Real.log (boxScale K) ≤ cD) :
    Real.exp (-cD) + (∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
          ∑ j, kerP e.N k x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law) +
      (boxScale K ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ *
        (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) ≤
      (4 + Csi) * K ^ 4 * Real.exp (-(50 * Real.log (boxScale K))) := by
  set h := Real.log (boxScale K)
  have hBpos : 0 < boxScale K := Real.exp_pos _
  have hrp : ∀ y, boxScale K ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hh0 : 0 < h := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hτ1 : e.τ < 1 := hτT.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have hK1 : 1 ≤ K := by linarith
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
  have hE0 := ssi_energy0_le e hmass hncp hτ0 hτ1 hT0 hF
  have hsq : Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
      ∫ w, transEnergy (e.initial w) ∂e.law) ≤ (e.N : ℝ) ^ 2 * (K * Real.exp (K / 2)) := by
    have e1 : (∫ w, fourthEnergy (e.initial w) ∂e.law) * ∫ w, transEnergy (e.initial w) ∂e.law =
        ((e.N : ℝ) ^ 2) ^ 2 * ((((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law) *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law)) := by
      have : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      field_simp
    have e2 : (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law) *
        (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law) ≤
        (K * Real.exp (K / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      have : ((2 : ℕ) : ℝ) * (K / 2) = K := by push_cast; ring
      rw [this, mul_comm (K ^ 2)]
      exact mul_le_mul hF4 hE0 (by positivity) (Real.exp_pos _).le
    rw [e1]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left e2 (by positivity))).trans ?_
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hpk : Real.exp K ≤ (2 : ℝ) ^ k := by
    have h2 := ssi_two_pow ha₀
    have : Real.exp K ≤ (2 : ℝ) ^ a₀ := by
      have hs := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity), show 2 * K = K + K by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le] at hs
    exact this.trans (pow_le_pow_right₀ (by norm_num) hk)
  have t2 : ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
      ∑ j, kerP e.N k x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law ≤ Csi * K * u := by
    refine hSI.trans ?_
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    calc Csi / ((2 : ℝ) ^ k * (e.N : ℝ) ^ 2) * Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
          ∫ w, transEnergy (e.initial w) ∂e.law)
        ≤ Csi / ((2 : ℝ) ^ k * (e.N : ℝ) ^ 2) * ((e.N : ℝ) ^ 2 * (K * Real.exp (K / 2))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Csi * K * (Real.exp (K / 2) / 2 ^ k) := by
          have : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
          field_simp
      _ ≤ Csi * K * (Real.exp (K / 2) / Real.exp K) := by
          gcongr
      _ = Csi * K * Real.exp (-(K / 2)) := by
          rw [← Real.exp_sub]; congr 2; ring
      _ ≤ Csi * K * u := by
          gcongr; exact Real.exp_le_exp.2 (by linarith)
  -- the energy integral
  have hEn : ((e.N : ℝ) ^ 2)⁻¹ *
      (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) =
      ∫ s in (0 : ℝ)..T, e.energy s := by
    rw [← intervalIntegral.integral_const_mul]; rfl
  obtain ⟨hD0, hD, -, -⟩ := si_energy e hmass hncp hτ0 hτ1 hε0 hinc hF hT0 le_rfl
  have hDK : ∫ s in (0 : ℝ)..T, e.energy s ≤ K ^ 4 := hD.trans (by nlinarith)
  have hc3 : boxScale K ^ (-50 : ℝ) + ε + Real.exp (-T) ≤ 3 * u := by
    have a1 : boxScale K ^ (-50 : ℝ) = u := by rw [hrp]; congr 1; ring
    have a2 : ε ≤ u := hε.trans (by rw [hrp]; exact Real.exp_le_exp.2 (by linarith))
    have a3 : Real.exp (-T) ≤ u := Real.exp_le_exp.2 (by linarith)
    linarith
  have t3 : (boxScale K ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ *
      (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) ≤
      3 * u * K ^ 4 := by
    rw [mul_assoc, hEn]
    exact mul_le_mul hc3 hDK hD0 (by positivity)
  have : Csi * K * u ≤ Csi * K ^ 4 * u := by
    have : K ≤ K ^ 4 := le_self_pow₀ hK1 (by norm_num)
    gcongr
  nlinarith

/-- The closing arithmetic of (45.29) [eq:FL21]: with `n_S ≤ m + 1 ≤ 2(1 + log N)`,
`m + 1 ≤ 2K²` and `c₀K⁸ ≤ e^h`, the offset integral of the stage sum is at most
`(10 C c⁻² + 1)(Z(1 + log N) ε_H + Z e^{−5h})`. -/
private theorem ssi_crowd_arith {Z ca Cd Csi K h εH lN : ℝ} {m nS : ℕ} (hZ0 : 0 ≤ Z)
    (hca0 : 0 < ca) (hCd : 0 < Cd) (hCsi : 0 < Csi) (hK1 : 1 ≤ K) (h50 : 50 ≤ h)
    (hεH : 0 ≤ εH) (hlN : (m : ℝ) + 1 ≤ 2 * (1 + lN)) (hmK : (m : ℝ) + 1 ≤ 2 * K ^ 2)
    (hnS : nS ≤ m + 1) (hK8 : (20 * Cd * (4 + Csi) / ca ^ 2 + 1) * K ^ 8 ≤ Real.exp h) :
    Z * (5 / ca ^ 2 * (nS * (Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) +
      ca ^ 2 * Real.exp (-(5 * h)) / (20 * K ^ 2)))) ≤
    (2 * (5 / ca ^ 2) * Cd + 1) * (Z * (1 + lN) * εH + Z * Real.exp (-(5 * h))) := by
  have hK0 : 0 < K := by linarith
  have hnS' : (nS : ℝ) ≤ m + 1 := by exact_mod_cast hnS
  have hn0 : (0 : ℝ) ≤ nS := Nat.cast_nonneg _
  set u := Real.exp (-(50 * h))
  set v := Real.exp (-(5 * h))
  have hu0 : 0 < u := Real.exp_pos _
  have hv0 : 0 < v := Real.exp_pos _
  have hc : 0 < 5 / ca ^ 2 := by positivity
  -- the excess part
  have p1 : 5 / ca ^ 2 * (nS * (Cd * εH)) ≤ 2 * (5 / ca ^ 2) * Cd * ((1 + lN) * εH) := by
    have : (nS : ℝ) ≤ 2 * (1 + lN) := hnS'.trans hlN
    have hCε : 0 ≤ Cd * εH := mul_nonneg hCd.le hεH
    calc 5 / ca ^ 2 * (nS * (Cd * εH)) ≤ 5 / ca ^ 2 * (2 * (1 + lN) * (Cd * εH)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hCε) hc.le
      _ = _ := by ring
  -- the error part
  have hK2 : 0 < K ^ 2 := by positivity
  have p2 : 5 / ca ^ 2 * (nS * (Cd * (4 + Csi) * K ^ 4 * u + ca ^ 2 * v / (20 * K ^ 2))) ≤ v := by
    have hW0 : 0 ≤ Cd * (4 + Csi) * K ^ 4 * u + ca ^ 2 * v / (20 * K ^ 2) := by positivity
    have hn2 : (nS : ℝ) ≤ 2 * K ^ 2 := hnS'.trans hmK
    have q1 : 5 / ca ^ 2 * (2 * K ^ 2 * (ca ^ 2 * v / (20 * K ^ 2))) = v / 2 := by
      field_simp; ring
    have q2 : 5 / ca ^ 2 * (2 * K ^ 2 * (Cd * (4 + Csi) * K ^ 4 * u)) ≤ v / 2 := by
      have hK68 : K ^ 6 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
      have r1 : 5 / ca ^ 2 * (2 * K ^ 2 * (Cd * (4 + Csi) * K ^ 4 * u)) =
          (20 * Cd * (4 + Csi) / ca ^ 2) * K ^ 6 * u / 2 := by ring
      have r2 : (20 * Cd * (4 + Csi) / ca ^ 2) * K ^ 6 ≤ Real.exp h := by
        have : 0 ≤ 20 * Cd * (4 + Csi) / ca ^ 2 := by positivity
        calc (20 * Cd * (4 + Csi) / ca ^ 2) * K ^ 6 ≤ (20 * Cd * (4 + Csi) / ca ^ 2 + 1) * K ^ 8 :=
              mul_le_mul (by linarith) hK68 (by positivity) (by positivity)
          _ ≤ _ := hK8
      have r3 : Real.exp h * u ≤ v := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      rw [r1]
      have := mul_le_mul_of_nonneg_right r2 hu0.le
      linarith
    calc 5 / ca ^ 2 * (nS * (Cd * (4 + Csi) * K ^ 4 * u + ca ^ 2 * v / (20 * K ^ 2)))
        ≤ 5 / ca ^ 2 * (2 * K ^ 2 * (Cd * (4 + Csi) * K ^ 4 * u + ca ^ 2 * v / (20 * K ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn2 hW0) hc.le
      _ = 5 / ca ^ 2 * (2 * K ^ 2 * (Cd * (4 + Csi) * K ^ 4 * u)) +
          5 / ca ^ 2 * (2 * K ^ 2 * (ca ^ 2 * v / (20 * K ^ 2))) := by ring
      _ ≤ v / 2 + v / 2 := add_le_add q2 q1.le
      _ = v := by ring
  have hsplit : 5 / ca ^ 2 * (nS * (Cd * εH + Cd * (4 + Csi) * K ^ 4 * u +
      ca ^ 2 * v / (20 * K ^ 2))) = 5 / ca ^ 2 * (nS * (Cd * εH)) +
      5 / ca ^ 2 * (nS * (Cd * (4 + Csi) * K ^ 4 * u + ca ^ 2 * v / (20 * K ^ 2))) := by ring
  rw [hsplit]
  have hlN0 : 0 ≤ (1 + lN) * εH := by
    have : (0 : ℝ) ≤ m + 1 := by positivity
    exact mul_nonneg (by linarith) hεH
  calc Z * (5 / ca ^ 2 * (nS * (Cd * εH)) +
        5 / ca ^ 2 * (nS * (Cd * (4 + Csi) * K ^ 4 * u + ca ^ 2 * v / (20 * K ^ 2))))
      ≤ Z * (2 * (5 / ca ^ 2) * Cd * ((1 + lN) * εH) + v) :=
        mul_le_mul_of_nonneg_left (add_le_add p1 p2) hZ0
    _ ≤ (2 * (5 / ca ^ 2) * Cd + 1) * (Z * (1 + lN) * εH + Z * v) := by
        have : 0 ≤ Z * ((1 + lN) * εH) := mul_nonneg hZ0 hlN0
        have : 0 ≤ Z * v := mul_nonneg hZ0 hv0.le
        have : 0 ≤ 2 * (5 / ca ^ 2) * Cd := by positivity
        nlinarith

/-- `√(xy) ≤ (λx + y/λ)/2` for `x, y ≥ 0` and `λ > 0`. -/
private theorem ssi_amgm {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 < l) :
    Real.sqrt (x * y) ≤ (l * x + y / l) / 2 := by
  have h0 : 0 ≤ (l * x + y / l) / 2 := by positivity
  have e1 : x * y = (l * x) * (y / l) := by field_simp
  have h1 : x * y ≤ ((l * x + y / l) / 2) ^ 2 := by
    rw [e1]; nlinarith [sq_nonneg (l * x - y / l)]
  calc Real.sqrt (x * y) ≤ Real.sqrt (((l * x + y / l) / 2) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq h0

/-- The error of (43.22) [eq:FF2] at the step data:
`𝓑₀ + (Δ + e^{−T})𝒟 + √(𝒟ℰ) + ϑ^{−2}√(Δ𝒟) ≤ 8K⁴e^{−8h}` for `ϑ⁻¹ ≤ e^h`. -/
private theorem ssi_err8 {h K I Δ eT D E ϑi : ℝ} (h50 : 50 ≤ h) (hK : 1 ≤ K)
    (hI : I ≤ 2 * Real.exp (h * -50)) (hΔ : Δ ≤ 2 * Real.exp (-(20 * h)))
    (heT : eT ≤ Real.exp (h * -50)) (hD0 : 0 ≤ D) (hD : D ≤ K ^ 4)
    (hE : E ≤ Real.exp (h * -100) * D) (hϑ0 : 0 ≤ ϑi) (hϑ : ϑi ≤ Real.exp h) :
    I + (Δ + eT) * D + Real.sqrt (D * E) + ϑi ^ 2 * Real.sqrt (Δ * D) ≤
      8 * K ^ 4 * Real.exp (-(8 * h)) := by
  set v := Real.exp (-(8 * h)) with hv
  have hv0 : 0 < v := Real.exp_pos _
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hK2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have h50v : Real.exp (h * -50) ≤ v := Real.exp_le_exp.2 (by linarith)
  have h20v : Real.exp (-(20 * h)) ≤ v := Real.exp_le_exp.2 (by linarith)
  have s1 : I ≤ 2 * v * K ^ 4 := by nlinarith
  have s2 : (Δ + eT) * D ≤ 3 * v * K ^ 4 := by
    have : Δ + eT ≤ 3 * v := by linarith
    calc (Δ + eT) * D ≤ 3 * v * D := mul_le_mul_of_nonneg_right this hD0
      _ ≤ 3 * v * K ^ 4 := mul_le_mul_of_nonneg_left hD (by positivity)
  have s3 : Real.sqrt (D * E) ≤ v * K ^ 4 := by
    have e100 : Real.exp (h * -100) = Real.exp (h * -50) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have : D * E ≤ (Real.exp (h * -50) * D) ^ 2 := by
      calc D * E ≤ D * (Real.exp (h * -100) * D) := mul_le_mul_of_nonneg_left hE hD0
        _ = (Real.exp (h * -50) * D) ^ 2 := by rw [e100]; ring
    refine (Real.sqrt_le_sqrt this).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    exact mul_le_mul h50v hD hD0 hv0.le
  have s4 : ϑi ^ 2 * Real.sqrt (Δ * D) ≤ 2 * v * K ^ 4 := by
    set w := Real.exp (-(10 * h))
    have hw0 : 0 < w := Real.exp_pos _
    have hw2 : Real.exp (-(20 * h)) = w ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hΔD : Δ * D ≤ (2 * w * K ^ 2) ^ 2 := by
      calc Δ * D ≤ 2 * Real.exp (-(20 * h)) * D := mul_le_mul_of_nonneg_right hΔ hD0
        _ ≤ 2 * Real.exp (-(20 * h)) * K ^ 4 :=
            mul_le_mul_of_nonneg_left hD (by positivity)
        _ ≤ (2 * w * K ^ 2) ^ 2 := by rw [hw2]; nlinarith [sq_nonneg (w * K ^ 2)]
    have hs : Real.sqrt (Δ * D) ≤ 2 * w * K ^ 2 :=
      (Real.sqrt_le_sqrt hΔD).trans (by rw [Real.sqrt_sq (by positivity)])
    have hϑ2 : ϑi ^ 2 ≤ Real.exp h ^ 2 := pow_le_pow_left₀ hϑ0 hϑ 2
    have hew : Real.exp h ^ 2 * w = v := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc ϑi ^ 2 * Real.sqrt (Δ * D) ≤ Real.exp h ^ 2 * (2 * w * K ^ 2) :=
          mul_le_mul hϑ2 hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * v * K ^ 2 := by rw [← hew]; ring
      _ ≤ 2 * v * K ^ 4 := mul_le_mul_of_nonneg_left hK2 (by positivity)
  linarith

/-- `Z (P · 8K⁴e^{−8h} + C η) ≤ e^{−5h}` for `Z ≤ c₁K`, `(16c₁P + 1)K⁸ ≤ e^h` and
`η = e^{−5h}/(2C(c₁K + 1))`. -/
private theorem ssi_Z_arith2 {h K c₁ P Z C : ℝ} (h50 : 50 ≤ h) (hK : 1 ≤ K) (hc₁ : 0 < c₁)
    (hZ : Z ≤ c₁ * K) (hP0 : 0 ≤ P) (hC : 0 < C)
    (hK8 : (16 * c₁ * P + 1) * K ^ 8 ≤ Real.exp h) :
    Z * (P * (8 * K ^ 4 * Real.exp (-(8 * h))) +
      C * (Real.exp (-(5 * h)) / (2 * C * (c₁ * K + 1)))) ≤ Real.exp (-(5 * h)) := by
  have hK0 : 0 < K := by linarith
  have hck : 0 < c₁ * K + 1 := by positivity
  have hv0 := Real.exp_pos (-(8 * h))
  have hu0 := Real.exp_pos (-(5 * h))
  have eC : C * (Real.exp (-(5 * h)) / (2 * C * (c₁ * K + 1))) =
      Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)) := by field_simp
  rw [eC]
  have hE0 : 0 ≤ P * (8 * K ^ 4 * Real.exp (-(8 * h))) +
      Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)) := by positivity
  have h1 : 16 * c₁ * P * K ^ 5 ≤ Real.exp h := by
    have hK58 : K ^ 5 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
    have : 0 ≤ 16 * c₁ * P := by positivity
    calc 16 * c₁ * P * K ^ 5 ≤ (16 * c₁ * P + 1) * K ^ 8 :=
          mul_le_mul (by linarith) hK58 (by positivity) (by positivity)
      _ ≤ _ := hK8
  have h3 : c₁ * K * (P * (8 * K ^ 4 * Real.exp (-(8 * h)))) ≤ Real.exp (-(5 * h)) / 2 := by
    have e1 : c₁ * K * (P * (8 * K ^ 4 * Real.exp (-(8 * h)))) =
        (16 * c₁ * P * K ^ 5) * Real.exp (-(8 * h)) / 2 := by ring
    rw [e1]
    have e2 : Real.exp h * Real.exp (-(8 * h)) ≤ Real.exp (-(5 * h)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have := mul_le_mul_of_nonneg_right h1 hv0.le
    linarith
  have h4 : c₁ * K * (Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) ≤ Real.exp (-(5 * h)) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_pos hc₁ hK0]
  calc Z * (P * (8 * K ^ 4 * Real.exp (-(8 * h))) + Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)))
      ≤ c₁ * K * (P * (8 * K ^ 4 * Real.exp (-(8 * h))) +
        Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) := mul_le_mul_of_nonneg_right hZ hE0
    _ = c₁ * K * (P * (8 * K ^ 4 * Real.exp (-(8 * h)))) +
        c₁ * K * (Real.exp (-(5 * h)) / (2 * (c₁ * K + 1))) := by ring
    _ ≤ _ := by linarith

end SsiBounds

/-! ### The loss bound (44.3) -/

section SsiLoss

/-- (44.3) [eq:FS3] at the step data, by Lemma 43.4 ((43.11)) at every offset: the bracket of
the clipped loss is at most `C_H 𝓕 + 𝓑^{−5}`. -/
private theorem ssi_loss {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CH c₀ : ℝ, 0 < CH ∧ 0 < c₀ ∧ ∀ c₁ : ℝ, 0 < c₁ → ∀ K : ℝ, 3 ≤ K →
    50 ≤ Real.log (boxScale K) → c₀ * (1 + c₁) * K ^ 8 ≤ boxScale K →
    50 * Real.log (boxScale K) ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
        (e.withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K →
    ∀ a₀ : ℕ, 3 * K ≤ a₀ → ∀ m : ℕ, (2 : ℝ) ^ m ≤ e.N →
    ∀ (C₀ L : ℝ) (g : ℝ × ℝ → ℝ), TorusDensity e.N C₀ L g →
    ∀ D Z : ℝ, 0 ≤ Z → Z ≤ c₁ * K →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      ∃ hν : IsProbabilityMeasure (e.withNcp ncp).shift, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ∀ b₀ : ℝ → ℝ, LipschitzWith (1 / 16 : ℝ).toNNReal b₀ →
      (∀ s z, 0 ≤ z → z ≤ Z → (a₀ : ℝ) + 2 * Real.log (boxScale K) ^ 3 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log (boxScale K) ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set ((e.withNcp ncp).GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × (e.withNcp ncp).GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep (e.withNcp ncp) hν gr 𝒜 jt m (boxScale K) D Z b₀ g
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤
          CH * X.FF + boxScale K ^ (-5 : ℝ) := by
  obtain ⟨CE, hCE, hEL⟩ := entropy_link hχ 15 (by norm_num)
  refine ⟨5 * CE, 15 * CE + 1, by positivity, by positivity, fun c₁ hc₁ K hK h50 hK8 hKh e hχe
    hM hmass T κc q ε hKT hTK hτ0 hτT hε0 hε hinc hF4 a₀ ha₀ m hm C₀ L g hg D Z hZ0 hZ => ?_⟩
  have hBpos : 0 < boxScale K := Real.exp_pos _
  set h := Real.log (boxScale K) with hh
  have hrp : ∀ y, boxScale K ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hB : boxScale K = Real.exp h := (Real.exp_log hBpos).symm
  have hh0 : 0 < h := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hc0 : 1 ≤ (15 * CE + 1) * (1 + c₁) := by nlinarith
  have hK8' : K ^ 8 ≤ boxScale K := le_trans (le_mul_of_one_le_left (by positivity) hc0) hK8
  set η := Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)) with hη
  have hη0 : 0 < η := by positivity
  set A := (boxScale K ^ (-2 : ℝ))⁻¹ with hAdef
  have hA : A = Real.exp (2 * h) := by rw [hAdef, hrp, ← Real.exp_neg]; congr 1; ring
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_exp (by linarith)
  obtain ⟨n₁, hn₁⟩ := hEL e hχe hM hmass T A (1 / 16) (by linarith) hA1 (by norm_num) hτ0 hτT
    η hη0
  refine ⟨max n₁ 1, fun ncp hncp => ?_⟩
  obtain ⟨hν, h₀, hh₀, H⟩ := hn₁ ncp (le_of_max_le_left hncp)
  refine ⟨hν, h₀, hh₀, fun ng gr hgr jt hjt b₀ hb₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X
  have := hν
  have hncp' : 0 < (e.withNcp ncp).ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  obtain ⟨hinc', hF'⟩ := hinc ncp hncp'
  have hτ1 : e.τ < 1 := hτT.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have ht₀ : 0 ≤ clockTime gr jt := si_time_nonneg gr jt
  have ht₀T : clockTime gr jt ≤ T := hgr.2 ▸ si_time_mono gr hjt
  have hβ0 : 0 < 1 / h := by positivity
  have hl2 := Real.log_two_gt_d9
  have hβ8 : 1 / h ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hh0]; nlinarith
  have hβ2 : 1 / h ≤ Real.log 2 / 2 := by linarith
  have hψ := ssi_logLip hβ0 (by linarith [Real.log_two_lt_d9] : 1 / h ≤ 2)
  have hsp := isSpreadKernel_gKer hm hg
  set ψ : ℝ → ℝ := fun v => 1 / h / 2 * Real.exp (-(1 / h * |v|)) with hψdef
  set G : ℝ × ℝ → Site (e.withNcp ncp).N → ℝ := fun y i =>
    gKer (e.withNcp ncp).N (m + 1) g y (siteEmb i) with hGdef
  set FL : Matrix (Site (e.withNcp ncp).N) (Site (e.withNcp ncp).N) ℂ →
      (Site (e.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    lossPmax A S fun i k => G i * profU ψ b
      ‖siteVec (e.withNcp ncp).N i - siteVec (e.withNcp ncp).N k‖ with hFL
  set FW : Matrix (Site (e.withNcp ncp).N) (Site (e.withNcp ncp).N) ℂ →
      (Site (e.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    wEnergy S fun i k => G i * profU ψ b
      ‖siteVec (e.withNcp ncp).N i - siteVec (e.withNcp ncp).N k‖ with hFW
  obtain ⟨hLb, hLi, -, hLe, -⟩ := ssi_node (e.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m (boxScale K) D
    hZ0 b₀ g FL
    fun s => (ssi_good (e.withNcp ncp) gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).2.1 A hA1
  obtain ⟨hWb, hWi, hWn, hWe, -⟩ := ssi_node (e.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m (boxScale K) D
    hZ0 b₀ g FW
    fun s => (ssi_good (e.withNcp ncp) gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).1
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
      (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
        FL (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1)
        (fun i => gKer (e.withNcp ncp).N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt ≤
      5 * CE * (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
        FW (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1)
        (fun i => gKer (e.withNcp ncp).N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt + Eb := by
    rintro z ⟨hz0, hzZ⟩
    have hbL : ∀ s ∈ Set.Icc 0 (clockTime gr jt), b₀ s + z ≤ Real.logb 2 ((2 : ℝ) ^ m) := by
      intro s _
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      have := (hwin s z hz0 hzZ).2
      have : 0 ≤ h ^ 3 := by positivity
      linarith
    have HE := (H ng gr hgr jt hjt ((2 : ℝ) ^ m) (1 / h) (fun s => b₀ s + z) ψ G
      (one_le_pow₀ (by norm_num)) hm hsp (ssi_lip_add hb₀ z) hbL hβ0 hβ2 hψ 𝒜 h𝒜).2.2
    obtain ⟨hD0, hD4, hE0, hEle, hI, -⟩ := ssi_errs (e.withNcp ncp) hmass hncp' hK hTK hKT hτ0 hτT
      hε0 hε
      hinc' hF' hF4 h50 hK8' hKh ht₀ ht₀T ha₀ (b := fun s => b₀ s + z) (hwin 0 z hz0 hzZ).1
    have hξ := ssi_profTail_le (β := 1 / h) (γ := 3 * h ^ 3) (L₀ := (2 : ℝ) ^ m)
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
    have harith := ssi_err_arith h50 hK1 hCE hℓ0 hℓ hD0 hD4 hEle hI hξ'
    have hsym : (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => wEnergy ((e.withNcp ncp).nodeS ω k)
        (symWeight ψ (fun s => b₀ s + z) G (clockTime gr k) y)) jt =
        (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FW ((e.withNcp ncp).nodeS ω k)
          (fun i => gKer (e.withNcp ncp).N (m + 1) g y (siteEmb i))
          (b₀ (clockTime gr k) + z)) jt :=
      ssi_cInt_congr (e.withNcp ncp) hν gr 𝒜 jt _ _ fun k _ y => by
        filter_upwards [ssi_node_symm (e.withNcp ncp) hν gr hτ0.le hτ1.le k] with ω hω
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
  have hFF0 : 0 ≤ ∫ z in (0 : ℝ)..Z, (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
      FW (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1)
        (fun i => gKer (e.withNcp ncp).N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hWn z
  have hmono := intervalIntegral.integral_mono_on hZ0 hLi
    ((hWi.const_mul (5 * CE)).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hWi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hmono
  have hZE := ssi_Z_arith (c₀ := 15 * CE + 1) (P := 15 * CE) h50 hK1 hc₁ hZ (by positivity)
    (by nlinarith) (hB ▸ hK8)
  rw [hrp]
  have : h * (-5 : ℝ) = -(5 * h) := by ring
  rw [this]
  linarith

end SsiLoss

/-! ### The crowded mass (44.5) -/

section SsiCrowd

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The centre average of the crowded mass (44.5) [eq:FS5] at one node: at most
`V⁻¹ Σ_k 5c⁻² E Σ_r R_n² α_r q_r(R_n)² 1{K D < 𝒩_r(R_n; A, δ')}`, `n = k + G'`, over the
stage indices `k` whose window contains the node. -/
private theorem ssi_crowd_node (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {β b h a A δ δ' Kap D ca : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (hca0 : 0 < ca) (hδ : δ' ≤ δ)
    (hca : ∀ (S : Matrix (Site e.N) (Site e.N) ℂ) j, IsBroad S β b a j →
      ca ≤ rowQR (scatW S) (rowRadius S β b j) j)
    {s : Finset ℕ} {G' : ℕ} (i : ℕ) (J : ℕ → ℕ)
    (hwin : ∀ n : ℤ, |(n : ℝ) - b| ≤ 16 * h ^ 2 → ∃ k ∈ s, ((k + G' : ℕ) : ℤ) = n ∧
      |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2)
    (hJ : ∀ k ∈ s, |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2 → i < J k) :
    e.cAvg hν gr 𝒜 (fun y ω => fsCrowd (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω i else 1)
      (fun j => gKer e.N (m + 1) g y (siteEmb j)) β b h a A δ Kap D) ≤
    ((e.N : ℝ) ^ 2)⁻¹ * ∑ k ∈ s, (if i < J k then 5 / ca ^ 2 else 0) *
      ∫ ω, ∑ r, ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha (e.nodeS ω i) r *
        rowQR (scatW (e.nodeS ω i)) (2 ^ (k + G')) r ^ 2 *
        (if Kap * D < localAp (scatW (e.nodeS ω i)) (2 ^ (k + G')) A δ' r then 1 else 0)
        ∂e.gridLaw hν gr := by
  classical
  have := ssi_grid_fin e hν gr hmass
  set S : e.GridΩ ng → Matrix (Site e.N) (Site e.N) ℂ := fun ω =>
    if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω i else 1 with hS
  have hSm : ∀ a b, Measurable fun ω => S ω a b := si_gS_meas e i
  have hSU : ∀ ω, S ω ∈ unitaryGroup (Site e.N) ℂ := fun ω => (si_gS_unitary e hτ0 hτ1 ω i).1
  set Y : ℕ → Site e.N → Matrix (Site e.N) (Site e.N) ℂ → ℝ := fun k r M =>
    ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha M r * rowQR (scatW M) (2 ^ (k + G')) r ^ 2 *
      (if Kap * D < localAp (scatW M) (2 ^ (k + G')) A δ' r then 1 else 0) with hY
  have hYg := fun k r => ssi_Y_good hSm hSU (k + G') (Kap * D) A δ' r
  set c : ℕ → ℝ := fun k => if i < J k then 5 / ca ^ 2 else 0 with hc
  have hc0 : ∀ k, 0 ≤ c k ∧ c k ≤ 5 / ca ^ 2 := fun k => by
    simp only [hc]; split_ifs
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  have hYi : ∀ k r, Integrable (fun ω => Y k r (S ω)) (e.gridLaw hν gr) := fun k r =>
    Integrable.of_bound (hYg k r).1.aestronglyMeasurable _ (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hYg k r).2 ω).1]; exact ((hYg k r).2 ω).2)
  have hsp := isSpreadKernel_gKer hm hg
  have h1 := ssi_cAvg_spread e hν gr hmass 𝒜 hsp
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
    filter_upwards [ssi_guard e hν gr i] with ω hω
    simp only [hY, hS, hω]
  · have hG0 : ∀ j : Site e.N, 0 ≤ gKer e.N (m + 1) g y (siteEmb j) := fun j =>
      And.left (si_G_bound hg (m + 1) y (siteEmb j))
    refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
    · split_ifs
      · exact mul_nonneg (mul_nonneg (hG0 j) (si_alpha_nonneg _ _)) (ssi_E_nonneg _ hβ.le _ _)
      · exact le_rfl
    refine (ssi_crowd_pt (S := S ω) (b := b) (h := h) (a := a) (A := A) (δ := δ) (δ' := δ')
      (Kap := Kap) (D := D) (s := s) (G' := G') hG0 hβ hβ8 hca0 hδ (hca (S ω))
      (P := fun k => |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2) hwin).trans ?_
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k hk => ?_) (hG0 j)
    by_cases hP : |((k + G' : ℕ) : ℝ) - b| ≤ 16 * h ^ 2
    · rw [ite_eq_left hP]
      have : c k = 5 / ca ^ 2 := by simp only [hc]; exact ite_eq_left (hJ k hk hP)
      rw [this]
    · rw [ite_eq_right hP]
      exact mul_nonneg (hc0 k).1 ((hYg k j).2 ω).1

end SsiCrowd

section SsiCrowdMain

set_option maxHeartbeats 1000000 in
-- The bound of (45.29) [eq:FL21] combines every stage of the window in one proof.
/-- (45.29) [eq:FL21] at the step data, by Lemma 45.4 (`active_aperture`) at every stage
`a₀ ≤ k ≤ m − G'` whose window meets the curve: the crowded mass of (44.5) [eq:FS5] is at most
`C (Z (1 + log N) ε_H + Z 𝓑^{−5})`. -/
private theorem ssi_crowd {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A δ CH : ℝ) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hCH : 0 < CH) :
    ∃ Kap Cc : ℝ, 0 < Kap ∧ 0 < Cc ∧ ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ K₁ : ℝ, ∀ a ca : ℝ, 0 < ca →
    (∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N), 0 < β →
      β ≤ Real.log 2 / 8 → IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j) →
    ∀ Hfin : ℝ, 0 < Hfin → ∃ c₀ r : ℝ, 0 < c₀ ∧ 0 < r ∧ ∀ K : ℝ, K₁ ≤ K → 3 ≤ K →
    3 * G₀ + 50 ≤ Real.log (boxScale K) → c₀ * K ^ 8 ≤ boxScale K →
    50 * Real.log (boxScale K) ≤ r * Real.sqrt K → 100 * Real.log (boxScale K) ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
        (e.withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K →
    ∀ a₀ : ℕ, 3 * K ≤ a₀ → ∀ H : ℝ, Hfin ≤ H → H ≤ CH * K →
    ∀ m : ℕ, m ≤ topIndex T → (2 : ℝ) ^ m ≤ e.N →
    ∀ (C₀ L : ℝ) (g : ℝ × ℝ → ℝ), TorusDensity e.N C₀ L g → ∀ Z : ℝ, 0 ≤ Z →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∀ hν : IsProbabilityMeasure (e.withNcp ncp).shift,
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ T →
      ∀ jt : ℕ, jt ≤ ng → ∀ b₀ : ℝ → ℝ,
      (∀ s z, 0 ≤ s → s ≤ clockTime gr jt → 0 ≤ z → z ≤ Z →
        (a₀ : ℝ) + 2 * Real.log (boxScale K) ^ 3 + s / 16 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log (boxScale K) ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set ((e.withNcp ncp).GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × (e.withNcp ncp).GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep (e.withNcp ncp) hν gr 𝒜 jt m (boxScale K) (Real.sqrt (K * H)) Z b₀ g
        X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A δ Kap
          X.D) ≤
          (2 * (5 / ca ^ 2) * Cc + 1) * (Z * (1 + Real.log e.N) *
            stageExcess (toStageObs (e.withNcp ncp) gr K G₀).excess (topIndex T) T a₀ H +
            Z * boxScale K ^ (-5 : ℝ)) := by
  obtain ⟨Kd, cd, Cd, hKd, hcd, hCd, hAA⟩ := active_aperture hχ A (min δ (1 / 2)) CH hA
    (lt_min hδ (by norm_num)) (min_lt_of_right_lt (by norm_num)) hCH
  obtain ⟨Csi, hCsi, hSI⟩ := sphere_initial
  refine ⟨Kd, Cd, hKd, hCd, fun G₀ hG₀ => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hAA G₀ hG₀
  refine ⟨K₁, fun a ca hca0 hca Hfin hHfin => ⟨20 * Cd * (4 + Csi) / ca ^ 2 + 1,
    cd * Real.sqrt Hfin, by positivity, by positivity, fun K hKK hK h50 hK8 hKr hKh e hχe hM
    hmass T κc q ε hKT hTK hτ0 hτT hε0 hε hinc hF4 a₀ ha₀ H hH1 hH2 m hmT hm C₀ L g hg Z
    hZ0 => ?_⟩⟩
  have hBpos : 0 < boxScale K := Real.exp_pos _
  set h := Real.log (boxScale K) with hh
  have hrp : ∀ y, boxScale K ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hh0 : 0 < h := by linarith
  have h50' : 50 ≤ h := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hT2 : 2 < T := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le hHfin hH1
  have hl2 := Real.log_two_gt_d9
  set G' := ⌈2 * G₀ * Real.logb 2 (boxScale K)⌉₊ with hG'
  have hG'le : (G' : ℝ) ≤ 3 * G₀ * h + 1 := by
    have hlb : Real.logb 2 (boxScale K) = h / Real.log 2 := rfl
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * G₀ * Real.logb 2 (boxScale K) by
      rw [hlb]; have : 0 < Real.log 2 := by linarith
      positivity)).le
    have hGh0 : 0 ≤ G₀ * h := by positivity
    have h2 : 2 * G₀ * Real.logb 2 (boxScale K) ≤ 3 * G₀ * h := by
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
  have ha₀1 : 1 ≤ a₀ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ a₀)
  have hkm : ∀ k ∈ s, a₀ ≤ k ∧ k + G' ≤ m := fun k hk => by
    have := Finset.mem_Icc.1 hk; omega
  have hpow : ∀ k ∈ s, (2 : ℝ) ^ (k + G') ≤ e.N := fun k hk =>
    (pow_le_pow_right₀ (by norm_num) (hkm k hk).2).trans hm
  set η := ca ^ 2 * Real.exp (-(5 * h)) / (20 * K ^ 2) with hη
  have hη0 : 0 < η := by positivity
  have hT0' : 0 ≤ T := by linarith
  have hT0 := hT0'
  have hτ1 : e.τ < 1 := hτT.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have hβ0 : 0 < 1 / h := by positivity
  have hβ8 : 1 / h ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hh0]
    have := mul_le_mul_of_nonneg_left hl2.le hh0.le
    linarith
  have hlN : (m : ℝ) + 1 ≤ 2 * (1 + Real.log e.N) := by
    have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log e.N := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at h1
    have : (m : ℝ) * (1 / 2) ≤ m * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    linarith
  have hmK : (m : ℝ) + 1 ≤ 2 * K ^ 2 := by
    have h1 : (m : ℝ) ≤ T / (3 * Real.log 2) :=
      (Nat.cast_le.2 hmT).trans (Nat.floor_le (by positivity))
    have h2 : T / (3 * Real.log 2) ≤ T := div_le_self hT0' (by linarith)
    nlinarith
  have hK8' : (20 * Cd * (4 + Csi) / ca ^ 2 + 1) * K ^ 8 ≤ Real.exp h := by
    rw [hh, Real.exp_log hBpos]; exact hK8
  have hcD : 50 * h ≤ cd * Real.sqrt (K * H) := by
    have h1 : Real.sqrt (K * Hfin) ≤ Real.sqrt (K * H) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH1 (by linarith))
    rw [Real.sqrt_mul (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hcd.le
    linarith [show cd * Real.sqrt Hfin * Real.sqrt K = cd * (Real.sqrt K * Real.sqrt Hfin) by ring]
  obtain ⟨n₁, hn₁⟩ := ssi_fin_grid (T := T) s
    (Q := fun ncp => IsProbabilityMeasure (e.withNcp ncp).shift)
    (R := fun k ncp hν ng gr => ∀ j ≤ ng,
      (∑ i ∈ Finset.range j, clockStep gr i * ((((e.withNcp ncp).N : ℝ) ^ 2)⁻¹ *
        ∫ ω, (∑ r, ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha ((e.withNcp ncp).nodeS ω i) r *
          rowQR (scatW ((e.withNcp ncp).nodeS ω i)) (2 ^ (k + G')) r ^ 2 *
          if Kd * Real.sqrt (K * H) < localAp (scatW ((e.withNcp ncp).nodeS ω i))
            (2 ^ (k + G')) A (min δ (1 / 2)) r then 1 else 0)
          ∂(e.withNcp ncp).gridLaw hν gr)) ≤
        Cd * ((e.withNcp ncp).retainExcess hν gr (boxScale K) G₀ k j H +
          Real.exp (-(cd * Real.sqrt (K * H))) +
          (∫ w, cNorm1 (e.withNcp ncp).N (fun x => testQ (scatW ((e.withNcp ncp).initial w)) k x -
              ∑ r, kerP (e.withNcp ncp).N k x (siteEmb r) *
                siteEnergy ((e.withNcp ncp).initial w) r) ∂(e.withNcp ncp).law) +
          (boxScale K ^ (-50 : ℝ) + ε + Real.exp (-T)) * (((e.withNcp ncp).N : ℝ) ^ 2)⁻¹ *
            (∫ s in (0 : ℝ)..T, (e.withNcp ncp).mean
              (fun w A y => transEnergy ((e.withNcp ncp).state w A y)) s)) + η)
    fun k hk => hK₁ K hKK e hχe hM hmass T κc q ε
    hT2 hτ0 hτT (fun ncp h => (hinc ncp h).1) (k + G') k (hpow k hk) rfl H hH0 hH2 η hη0
  refine ⟨max n₁ 1, fun ncp hncp hν => ?_⟩
  obtain ⟨h₀, hh₀, HA⟩ := hn₁ ncp (le_of_max_le_left hncp) hν
  refine ⟨h₀, hh₀, fun ng gr hgr jt hjt b₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X
  have := hν
  have hncp' : 0 < (e.withNcp ncp).ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  obtain ⟨hinc', hF'⟩ := hinc ncp hncp'
  have htT : clockTime gr jt ≤ T := hgr.1.2 ▸ si_time_mono gr hjt
  set J : ℕ → ℕ := fun k => gridIdx gr (min T (16 * ((k - a₀ : ℕ) : ℝ))) with hJdef
  have hJ : ∀ k, J k ≤ ng ∧ clockTime gr (J k) = min T (16 * ((k - a₀ : ℕ) : ℝ)) :=
    fun k => ssi_stage_node gr hgr a₀ k
  set x : ℕ → ℕ → ℝ := fun i k => clockStep gr i * ((((e.withNcp ncp).N : ℝ) ^ 2)⁻¹ *
    ∫ ω, (∑ r, ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha ((e.withNcp ncp).nodeS ω i) r *
      rowQR (scatW ((e.withNcp ncp).nodeS ω i)) (2 ^ (k + G')) r ^ 2 *
      if Kd * Real.sqrt (K * H) < localAp (scatW ((e.withNcp ncp).nodeS ω i))
        (2 ^ (k + G')) A (min δ (1 / 2)) r then 1 else 0) ∂(e.withNcp ncp).gridLaw hν gr)
    with hxdef
  have hx0 : ∀ i k, 0 ≤ x i k := fun i k => mul_nonneg (si_step_nonneg gr i)
    (mul_nonneg (by positivity) (integral_nonneg fun ω => Finset.sum_nonneg fun r _ => by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (si_alpha_nonneg _ _))
        (sq_nonneg _)) ?_
      split_ifs <;> norm_num))
  set FC : Matrix (Site (e.withNcp ncp).N) (Site (e.withNcp ncp).N) ℂ →
      (Site (e.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    fsCrowd S G (1 / h) b h a A δ Kd (Real.sqrt (K * H)) with hFC
  obtain ⟨hCb, hCi, -, -, -⟩ := ssi_node (e.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m (boxScale K)
    (Real.sqrt (K * H)) hZ0 b₀ g FC fun s =>
      (ssi_good (e.withNcp ncp) gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).2.2.1 h a A δ Kd
        (Real.sqrt (K * H))
  have hX : X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A δ Kd
      X.D) = X.brk (fun q z => FC (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  rw [hX]
  simp only [X]
  rw [hCb]
  set Γ := 5 / ca ^ 2 * ∑ k ∈ s, ∑ i ∈ Finset.range (J k), x i k with hΓ
  have hz : ∀ z ∈ Set.Icc 0 Z, (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
      FC (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1)
        (fun i => gKer (e.withNcp ncp).N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt ≤ Γ := by
    rintro z ⟨hz0, hzZ⟩
    unfold Experiment.cInt
    have hi : ∀ i ∈ Finset.range jt, clockStep gr i * (e.withNcp ncp).cAvg hν gr 𝒜 (fun y ω =>
        FC (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω i else 1)
          (fun j => gKer (e.withNcp ncp).N (m + 1) g y (siteEmb j))
          (b₀ (clockTime gr i) + z)) ≤
        ∑ k ∈ s, (if i < J k then 5 / ca ^ 2 else 0) * x i k := by
      intro i hi
      have hij : i < jt := Finset.mem_range.1 hi
      have hti0 := si_time_nonneg gr i
      have htij : clockTime gr i < clockTime gr jt := si_time_lt gr hij hjt
      obtain ⟨hw1, hw2⟩ := hwin (clockTime gr i) z hti0 htij.le hz0 hzZ
      obtain ⟨hH1', hH2'⟩ := ssi_hwin (a₀ := a₀) (m := m) (G' := G') hh0.le hGh hw1 hw2 hti0
      have hJi : ∀ k ∈ s, |((k + G' : ℕ) : ℝ) - (b₀ (clockTime gr i) + z)| ≤ 16 * h ^ 2 →
          i < J k := fun k _ hP => by
        obtain ⟨-, hlt⟩ := hH2' k hP
        have hlt' : clockTime gr i < clockTime gr (J k) := by
          rw [(hJ k).2]; exact lt_min (htij.trans_le htT) hlt
        have := si_gridIdx_node gr (hJ k).1 hlt'
        rwa [si_gridIdx_time gr (hJ k).1] at this
      have hnode := ssi_crowd_node (e.withNcp ncp) hν gr hmass hτ0.le hτ1.le 𝒜 hg hm hβ0 hβ8
        hca0 (min_le_left δ (1 / 2)) (A := A) (Kap := Kd) (D := Real.sqrt (K * H))
        (fun S j hb => hca _ S _ _ j hβ0 hβ8 hb) i J hH1' hJi
      refine (mul_le_mul_of_nonneg_left hnode (si_step_nonneg gr i)).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hxdef]
      ring
    calc ∑ i ∈ Finset.range jt, clockStep gr i * (e.withNcp ncp).cAvg hν gr 𝒜 (fun y ω =>
          FC (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω i else 1)
            (fun j => gKer (e.withNcp ncp).N (m + 1) g y (siteEmb j))
            (b₀ (clockTime gr i) + z))
        ≤ ∑ i ∈ Finset.range jt, ∑ k ∈ s, (if i < J k then 5 / ca ^ 2 else 0) * x i k :=
          Finset.sum_le_sum hi
      _ = ∑ k ∈ s, ∑ i ∈ Finset.range jt, (if i < J k then 5 / ca ^ 2 else 0) * x i k :=
          Finset.sum_comm
      _ ≤ ∑ k ∈ s, 5 / ca ^ 2 * ∑ i ∈ Finset.range (J k), x i k := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [ite_mul, zero_mul]
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
            mul_nonneg (by positivity) (hx0 i k)
          exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      _ = Γ := by rw [hΓ, Finset.mul_sum]
  have hint := intervalIntegral.integral_mono_on hZ0 hCi intervalIntegrable_const hz
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  set εH := stageExcess (toStageObs (e.withNcp ncp) gr K G₀).excess (topIndex T) T a₀ H
    with hεH
  have hεH0 : 0 ≤ εH := by
    rw [hεH]; unfold stageExcess; exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hkb : ∀ k ∈ s, ∑ i ∈ Finset.range (J k), x i k ≤
      Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) + η := by
    intro k hk
    have hk1 := (hkm k hk).1
    have hkT : k ≤ topIndex T := by have := (hkm k hk).2; omega
    have hA' := HA k hk ng gr hgr.1 (J k) (hJ k).1
    have hret : (e.withNcp ncp).retainExcess hν gr (boxScale K) G₀ k (J k) H ≤ εH := by
      have := le_stageExcess (Exc := (toStageObs (e.withNcp ncp) gr K G₀).excess)
        (ntop := topIndex T) (T := T) (H := H) hk1 hkT
      have e1 : (toStageObs (e.withNcp ncp) gr K G₀).excess k (min T (16 * ((k - a₀ : ℕ) : ℝ)))
          H = (e.withNcp ncp).retainExcess hν gr (boxScale K) G₀ k (J k) H := by
        simp only [toStageObs, hν, ↓reduceDIte, hJdef]
      rwa [e1] at this
    have hkN : (2 : ℝ) ^ k ≤ (e.withNcp ncp).N :=
      (pow_le_pow_right₀ (by norm_num) (by have := (hkm k hk).2; omega)).trans hm
    have hrest := ssi_rest (e.withNcp ncp) hmass hncp' hK hTK hKT hτ0 hτT hε0 hε hinc' hF' hF4
      h50' hKh ha₀ hk1 hCsi (hSI (e.withNcp ncp) k hkN) hcD
    calc ∑ i ∈ Finset.range (J k), x i k ≤ _ := hA'
      _ ≤ Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) + η := by
        have := mul_le_mul_of_nonneg_left hrest hCd.le
        have := mul_le_mul_of_nonneg_left hret hCd.le
        linarith
  have hΓb : Γ ≤ 5 / ca ^ 2 * (s.card * (Cd * εH + Cd * (4 + Csi) * K ^ 4 *
      Real.exp (-(50 * h)) + η)) := by
    rw [hΓ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum hkb).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hnS : s.card ≤ m + 1 := by rw [hs, Nat.card_Icc]; omega
  have hfin := ssi_crowd_arith hZ0 hca0 hCd hCsi hK1 h50' hεH0 hlN hmK hnS hK8'
  rw [hrp, show h * (-5 : ℝ) = -(5 * h) by ring]
  calc _ ≤ Z * Γ := hint
    _ ≤ Z * (5 / ca ^ 2 * (s.card * (Cd * εH + Cd * (4 + Csi) * K ^ 4 *
        Real.exp (-(50 * h)) + η))) := mul_le_mul_of_nonneg_left hΓb hZ0
    _ ≤ _ := hfin

end SsiCrowdMain

/-! ### The annulus bound (44.4) -/

section SsiAnn

set_option maxHeartbeats 1000000 in
-- The bound of (45.30) [eq:FL20] combines four integrands at every offset in one proof.
/-- (45.30) [eq:FL20] at the step data, by Lemma 43.6 ((43.22) [eq:FF2]) at every offset with
`r_*(s) = 2^{b₀(s) − 40h²}`: the bracket of the annulus integrand of (44.4) [eq:FS4] is at most
`3C/log(1/ϑ) 𝓕 + C√(𝓕⟨𝒵⟩)` plus the crowded mass at `δ = ϑ`, the floor `2A_fε_f K_{ap} D 𝓕`
and `𝓑^{−5}`, with `C = (1 + σ₀⁻¹)³ C_{cw}`. -/
private theorem ssi_ann {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {a ca σ₀ C₀ : ℝ} (hca0 : 0 < ca)
    (hσ₀ : 0 < σ₀) (hσC : σ₀ < C₀) :
    ∃ Ccw : ℝ, 0 < Ccw ∧ ∀ A Af ϑ : ℝ, A ≤ C₀ → 0 ≤ Af → 0 < ϑ → ϑ ≤ Real.exp (-1) →
    (∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N), 0 < β →
      β ≤ Real.log 2 / 8 → IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j) →
    ∀ c₁ : ℝ, 0 < c₁ → ∀ K : ℝ, 3 ≤ K → 50 ≤ Real.log (boxScale K) →
    Real.log ϑ⁻¹ ≤ Real.log (boxScale K) →
    (16 * c₁ * ((1 + σ₀⁻¹) ^ 3 * Ccw) + 1) * K ^ 8 ≤ boxScale K →
    50 * Real.log (boxScale K) ≤ K →
    Af * boxScale K ^ (-2 : ℝ) ≤ 1 / 2 → Af * boxScale K ^ (-2 : ℝ) ≤ ϑ →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
        (e.withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K →
    ∀ a₀ : ℕ, 3 * K ≤ a₀ → ∀ (m : ℕ) (L₀ : ℝ), (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ e.N →
    ∀ Kap D Z : ℝ, 0 ≤ Kap * D → 0 ≤ Z → Z ≤ c₁ * K →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∀ hν : IsProbabilityMeasure (e.withNcp ncp).shift,
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T →
      ∀ jt : ℕ, jt ≤ ng → ∀ b₀ : ℝ → ℝ, LipschitzWith (1 / 16 : ℝ).toNNReal b₀ →
      (∀ s z, 0 ≤ z → z ≤ Z → (a₀ : ℝ) + 2 * Real.log (boxScale K) ^ 3 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log (boxScale K) ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set ((e.withNcp ncp).GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × (e.withNcp ncp).GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep (e.withNcp ncp) hν gr 𝒜 jt m (boxScale K) D Z b₀ (stageG e.N L₀)
        let ann := X.brk fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h
          a σ₀ A Af X.εf
        0 ≤ ann ∧ 0 ≤ X.FF ∧ ann ≤ 3 * ((1 + σ₀⁻¹) ^ 3 * Ccw) / Real.log ϑ⁻¹ * X.FF +
          (1 + σ₀⁻¹) ^ 3 * Ccw * Real.sqrt (X.FF * X.Zavg) +
          X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A ϑ Kap
            X.D) +
          2 * Af * X.εf * Kap * X.D * X.FF + boxScale K ^ (-5 : ℝ) := by
  obtain ⟨Ccw, hCcw, HCW⟩ := clip_weak hχ ca σ₀ C₀ hca0 hσ₀ hσC
  refine ⟨Ccw, hCcw, fun A Af ϑ hAC hAf hϑ hϑe hca c₁ hc₁ K hK h50 hℓh hK8 hKh hAf2 hAfϑ e hχe
    hM hmass T κc q ε hKT hTK hτ0 hτT hε0 hε hinc hF4 a₀ ha₀ m L₀ hmL hLN Kap D Z hKD hZ0 hZ =>
    ?_⟩
  have hC30 : 0 < (1 + σ₀⁻¹) ^ 3 := by positivity
  have hP0 : 0 < (1 + σ₀⁻¹) ^ 3 * Ccw := by positivity
  have hBpos : 0 < boxScale K := Real.exp_pos _
  have hϑi : ϑ⁻¹ ≤ Real.exp (Real.log (boxScale K)) := by
    rw [← Real.exp_log (inv_pos.2 hϑ)]; exact Real.exp_le_exp.2 hℓh
  have hℓ1 : 1 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_log hϑ hϑe; rw [Real.log_exp] at this; linarith
  set h := Real.log (boxScale K) with hh
  set ℓ := Real.log ϑ⁻¹ with hℓ
  have hrp : ∀ y, boxScale K ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hh0 : 0 < h := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hK8' : K ^ 8 ≤ boxScale K := by
    have : 0 ≤ 16 * c₁ * ((1 + σ₀⁻¹) ^ 3 * Ccw) := by positivity
    exact le_trans (le_mul_of_one_le_left (by positivity) (by linarith)) hK8
  set η := Real.exp (-(5 * h)) / (2 * (1 + σ₀⁻¹) ^ 3 * (c₁ * K + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n₁, hn₁⟩ := HCW e hχe hM hmass T (1 / 16) ϑ hT2 (by norm_num) hϑ hϑe hτ0 hτT η hη0
  refine ⟨max n₁ 1, fun ncp hncp hν => ?_⟩
  obtain ⟨_, h₀, hh₀, H⟩ := hn₁ ncp (le_of_max_le_left hncp)
  refine ⟨h₀, hh₀, fun ng gr hgr jt hjt b₀ hb₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X ann
  have := hν
  have hncp' : 0 < (e.withNcp ncp).ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  obtain ⟨hinc', hF'⟩ := hinc ncp hncp'
  have hτ1 : e.τ < 1 := hτT.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have ht₀ : 0 ≤ clockTime gr jt := si_time_nonneg gr jt
  have ht₀T : clockTime gr jt ≤ T := hgr.2 ▸ si_time_mono gr hjt
  have hβ0 : 0 < 1 / h := by positivity
  have hl2 := Real.log_two_gt_d9
  have hβ8 : 1 / h ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hh0]; nlinarith
  have hβ4 : 1 / h ≤ Real.log 2 / 4 := by linarith
  have hψ := ssi_logLip hβ0 (by linarith [Real.log_two_lt_d9] : 1 / h ≤ 2)
  have hL0 : 0 < L₀ := lt_of_lt_of_le (by positivity) hmL
  have hg := stageG_density e.N hL0 hLN
  have hcg : clipG (e.withNcp ncp).N L₀ (Measure.dirac 0) = stageG e.N L₀ := by
    funext y
    unfold clipG
    rw [integral_dirac, sub_zero]
    rfl
  set ψ : ℝ → ℝ := fun v => 1 / h / 2 * Real.exp (-(1 / h * |v|)) with hψdef
  set FA : Matrix (Site (e.withNcp ncp).N) (Site (e.withNcp ncp).N) ℂ →
      (Site (e.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    fsAnnulus S G (1 / h) b h a σ₀ A Af (boxScale K ^ (-2 : ℝ)) with hFA
  set FC : Matrix (Site (e.withNcp ncp).N) (Site (e.withNcp ncp).N) ℂ →
      (Site (e.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    fsCrowd S G (1 / h) b h a A ϑ Kap D with hFC
  set FW : Matrix (Site (e.withNcp ncp).N) (Site (e.withNcp ncp).N) ℂ →
      (Site (e.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    wEnergy S fun i k => G i * profU ψ b
      ‖siteVec (e.withNcp ncp).N i - siteVec (e.withNcp ncp).N k‖ with hFW
  set FK : Matrix (Site (e.withNcp ncp).N) (Site (e.withNcp ncp).N) ℂ →
      (Site (e.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    clipWeak S G (fun j => rowRadius S (1 / h) b j) ψ b ca σ₀ C₀ ϑ with hFK
  have hgood := fun s => ssi_good (e.withNcp ncp) gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8
  obtain ⟨hAb, hAi, hAn, -, hAI⟩ := ssi_node (e.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m
    (boxScale K) D hZ0 b₀ (stageG e.N L₀) FA fun s => (hgood s).2.2.2.1 h a σ₀ A Af _
  obtain ⟨hCb, hCi, -, -, hCI⟩ := ssi_node (e.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m
    (boxScale K) D hZ0 b₀ (stageG e.N L₀) FC fun s => (hgood s).2.2.1 h a A ϑ Kap D
  obtain ⟨hWb, hWi, hWn, hWe, hWI⟩ := ssi_node (e.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m
    (boxScale K) D hZ0 b₀ (stageG e.N L₀) FW fun s => (hgood s).1
  obtain ⟨-, -, -, hKe, hKI⟩ := ssi_node (e.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m
    (boxScale K) D hZ0 b₀ (stageG e.N L₀) FK fun s => (hgood s).2.2.2.2 ca σ₀ C₀ ϑ
  obtain ⟨hZi, hZn, hZle⟩ := ssi_brZ (e.withNcp ncp) hν gr hmass hτ0.le hτ1.le 𝒜 h𝒜 hjt m
    (Bs := boxScale K) hh0 D hZ0 b₀ hg
  have hX1 : ann = X.brk (fun q z => FA (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX2 : X.FF = X.brk (fun q z => FW (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX3 : X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A ϑ
      Kap X.D) = X.brk (fun q z => FC (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX4 : X.εf = boxScale K ^ (-2 : ℝ) := rfl
  have hX5 : X.D = D := rfl
  rw [hX1, hX2, hX3, hX4, hX5]
  simp only [X]
  rw [hAb, hWb, hCb]
  set GG : ℝ × ℝ → Site (e.withNcp ncp).N → ℝ := fun y i =>
    gKer (e.withNcp ncp).N (m + 1) (stageG e.N L₀) y (siteEmb i)
    with hGG
  set annZ : ℝ → ℝ := fun z => (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
    FA (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hannZ
  set crZ : ℝ → ℝ := fun z => (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
    FC (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hcrZ
  set ffZ : ℝ → ℝ := fun z => (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
    FW (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hffZ
  set brZ : ℝ → ℝ := fun z => (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
    clipZ (e.withNcp ncp).N m (stageG e.N L₀) y ((e.withNcp ncp).nodeS ω k) ψ
      (b₀ (clockTime gr k) + z) ((2 : ℝ) ^ (b₀ (clockTime gr k) - 40 * h ^ 2))) jt
    with hbrZ
  set Zv := (moveStep (e.withNcp ncp) hν gr 𝒜 jt m (boxScale K) D Z b₀ (stageG e.N L₀)).Zavg
    with hZv
  set C3 := (1 + σ₀⁻¹) ^ 3 with hC3
  set c := 2 * Af * boxScale K ^ (-2 : ℝ) * Kap * D with hc
  refine ⟨intervalIntegral.integral_nonneg hZ0 fun z _ => hAn z, ?_⟩
  have hFF0 : 0 ≤ ∫ z in (0 : ℝ)..Z, ffZ z :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hWn z
  have hbr0 : 0 ≤ ∫ z in (0 : ℝ)..Z, brZ z :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hZn z
  have hZv0 : 0 ≤ Zv := hbr0.trans hZle
  refine ⟨hFF0, ?_⟩
  have hAf' : 0 ≤ Af * boxScale K ^ (-2 : ℝ) := mul_nonneg hAf (by positivity)
  have hc0 : 0 ≤ c := by
    rw [hc, show 2 * Af * boxScale K ^ (-2 : ℝ) * Kap * D =
      2 * (Af * boxScale K ^ (-2 : ℝ)) * (Kap * D) by ring]
    positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hinv : 1 / h ≤ ℓ⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le hℓ0 hℓh
  have hcoef : ℓ⁻¹ + 1 / h * (1 + 1 / 16) ≤ 3 * ℓ⁻¹ := by
    have : 0 ≤ ℓ⁻¹ := inv_nonneg.2 hℓ0.le
    linarith
  set Eb := C3 * Ccw * (8 * K ^ 4 * Real.exp (-(8 * h))) + C3 * η with hEb
  have hZEb : Z * Eb ≤ Real.exp (-(5 * h)) := by
    have hK8e : (16 * c₁ * (C3 * Ccw) + 1) * K ^ 8 ≤ Real.exp h := by
      rw [hh, Real.exp_log hBpos]; exact hK8
    exact ssi_Z_arith2 h50 hK1 hc₁ hZ hP0.le hC30 hK8e
  have hRad : ∀ z, ∀ (k : ℕ) (y : ℝ × ℝ) (ω : (e.withNcp ncp).GridΩ ng)
      (i : Site (e.withNcp ncp).N),
      0 < rowRadius ((e.withNcp ncp).nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i :=
    fun z k y ω i => by
    obtain ⟨κ, hκ, -⟩ := ssi_logb_R ((e.withNcp ncp).nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i
    rw [hκ]; positivity
  have hϑ0 : 0 ≤ ϑ⁻¹ := inv_nonneg.2 hϑ.le
  have key : ∀ l : ℝ, 0 < l → ∫ z in (0 : ℝ)..Z, annZ z ≤
      ((∫ z in (0 : ℝ)..Z, crZ z) + (c + 3 * (C3 * Ccw) * ℓ⁻¹) * (∫ z in (0 : ℝ)..Z, ffZ z) +
        Real.exp (-(5 * h))) +
      C3 * Ccw * ((l * (∫ z in (0 : ℝ)..Z, ffZ z) + Zv / l) / 2) := by
    intro l hl
    set K1 := c + 3 * (C3 * Ccw) * ℓ⁻¹ + C3 * Ccw * l / 2 with hK1d
    set K2 := C3 * Ccw / (2 * l) with hK2d
    have hK20 : 0 ≤ K2 := by positivity
    have hpt : ∀ z ∈ Set.Icc 0 Z, annZ z ≤ crZ z + K1 * ffZ z + K2 * brZ z + Eb := by
      rintro z ⟨hz0, hzZ⟩
      have s1 : annZ z ≤ crZ z + c * ffZ z + C3 * (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
          FK (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1) (GG y)
            (b₀ (clockTime gr k) + z)) jt := by
        refine ssi_cInt_split (e.withNcp ncp) hν gr hmass 𝒜 h𝒜 jt _ _ _ _ c C3
          (fun k hk => ⟨hAI z ⟨hz0, hzZ⟩ k
          (hk.le.trans hjt), hCI z ⟨hz0, hzZ⟩ k (hk.le.trans hjt), hWI z ⟨hz0, hzZ⟩ k
          (hk.le.trans hjt), hKI z ⟨hz0, hzZ⟩ k (hk.le.trans hjt)⟩) fun k _ y ω => ?_
        have hS := si_gS_unitary (e.withNcp ncp) hτ0.le hτ1.le ω k
        have := ssi_ann_split (S := if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1) hS.2
          (G := GG y) (fun i => (si_G_bound hg (m + 1) y (siteEmb i)).1) (β := 1 / h)
          (b := b₀ (clockTime gr k) + z) (h := h) (a := a) (σ₀ := σ₀) (A := A) (Af := Af)
          (εf := boxScale K ^ (-2 : ℝ)) (ϑ := ϑ) (Kap := Kap) (D := D) (ca := ca) (C₀ := C₀)
          hβ0 hβ8 hσ₀ hAC hAf' hAf2 hAfϑ hKD (fun j hb => hca _ _ _ _ j hβ0 hβ8 hb)
        rw [ssi_E_wEnergy] at this
        exact this
      have s2 := hKe z
      obtain ⟨hD0, hD4, -, hEle, hI, heK⟩ := ssi_errs (e.withNcp ncp) hmass hncp' hK hTK hKT hτ0
        hτT hε0 hε
        hinc' hF' hF4 h50 hK8' hKh ht₀ ht₀T ha₀ (b := fun s => b₀ s + z) (hwin 0 z hz0 hzZ).1
      rw [hrp] at hEle hI heK
      have hΔ := ssi_clipDelta_le (β := 1 / h) (h := h) (z := z) (t₀ := clockTime gr jt) (m := m)
        (c := b₀) hβ0 (by field_simp) (by linarith) hz0 fun s _ => (hwin s z hz0 hzZ).2
      have heT : Real.exp (-T) ≤ Real.exp (h * -50) :=
        (Real.exp_le_exp.2 (by linarith)).trans heK
      have herr := ssi_err8 h50 hK1 hI hΔ heT hD0 hD4 hEle hϑ0 hϑi
      have HC := H ng gr hgr jt hjt m L₀ (Measure.dirac 0) inferInstance hmL hLN (1 / h)
        (fun s => b₀ s + z) ψ (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) hβ0 hβ4 hψ
        (ssi_lip_add hb₀ z) (fun s => by positivity)
        (fun k y ω i => rowRadius ((e.withNcp ncp).nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i)
        (hRad z) 𝒜 h𝒜
      dsimp only at HC
      rw [hcg] at HC
      have s3 : (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FK ((e.withNcp ncp).nodeS ω k) (GG y)
          (b₀ (clockTime gr k) + z)) jt ≤ Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) *
            (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FW ((e.withNcp ncp).nodeS ω k) (GG y)
              (b₀ (clockTime gr k) + z)) jt +
            Real.sqrt ((e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FW ((e.withNcp ncp).nodeS ω k)
              (GG y) (b₀ (clockTime gr k) + z)) jt * brZ z) +
            (e.withNcp ncp).initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                (((e.withNcp ncp).N : ℝ) ^ 2)⁻¹ * (e.withNcp ncp).mean (e.withNcp ncp).feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s)) + η := HC
      have hW' : ffZ z = (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
          FW ((e.withNcp ncp).nodeS ω k) (GG y) (b₀ (clockTime gr k) + z)) jt := hWe z
      rw [← hW'] at s3
      replace s3 : (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FK ((e.withNcp ncp).nodeS ω k)
          (GG y) (b₀ (clockTime gr k) + z)) jt ≤ Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) * ffZ z +
            Real.sqrt (ffZ z * brZ z) + ((e.withNcp ncp).initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                (((e.withNcp ncp).N : ℝ) ^ 2)⁻¹ * (e.withNcp ncp).mean (e.withNcp ncp).feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s))) + η := by
        refine s3.trans_eq ?_
        ring
      have s4 := ssi_amgm (hWn z) (hZn z) hl
      have t2 : Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) * ffZ z + Real.sqrt (ffZ z * brZ z) +
          ((e.withNcp ncp).initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                (((e.withNcp ncp).N : ℝ) ^ 2)⁻¹ * (e.withNcp ncp).mean (e.withNcp ncp).feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, (e.withNcp ncp).energy s))) ≤
          Ccw * (3 * ℓ⁻¹ * ffZ z + (l * ffZ z + brZ z / l) / 2 +
            8 * K ^ 4 * Real.exp (-(8 * h))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hcoef (hWn z)) s4) herr) hCcw.le
      calc annZ z ≤ crZ z + c * ffZ z + C3 * (e.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
            FK (if ∀ x, 0 ≤ ω.1.2 x then (e.withNcp ncp).nodeS ω k else 1) (GG y)
              (b₀ (clockTime gr k) + z)) jt := s1
        _ ≤ crZ z + c * ffZ z + C3 * (Ccw * (3 * ℓ⁻¹ * ffZ z + (l * ffZ z + brZ z / l) / 2 +
            8 * K ^ 4 * Real.exp (-(8 * h))) + η) := by
          rw [s2]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (s3.trans (add_le_add t2 le_rfl))
            hC30.le)
        _ = crZ z + K1 * ffZ z + K2 * brZ z + Eb := by
          rw [hK1d, hK2d, hEb]
          field_simp
          ring
    have hint := intervalIntegral.integral_mono_on hZ0 hAi
      (((hCi.add (hWi.const_mul K1)).add (hZi.const_mul K2)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add ((hCi.add (hWi.const_mul K1)).add (hZi.const_mul K2))
      intervalIntegrable_const, intervalIntegral.integral_add (hCi.add (hWi.const_mul K1))
      (hZi.const_mul K2), intervalIntegral.integral_add hCi (hWi.const_mul K1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc ∫ z in (0 : ℝ)..Z, annZ z
        ≤ (∫ z in (0 : ℝ)..Z, crZ z) + K1 * (∫ z in (0 : ℝ)..Z, ffZ z) +
          K2 * (∫ z in (0 : ℝ)..Z, brZ z) + Z * Eb := hint
      _ ≤ (∫ z in (0 : ℝ)..Z, crZ z) + K1 * (∫ z in (0 : ℝ)..Z, ffZ z) + K2 * Zv +
          Real.exp (-(5 * h)) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hZle hK20)) hZEb
      _ = _ := by
          rw [hK1d, hK2d]
          field_simp
          ring
  have hopt := ssi_opt hP0.le hFF0 hZv0 key
  rw [hrp, show h * (-5 : ℝ) = -(5 * h) by ring]
  refine hopt.trans (le_of_eq ?_)
  ring

end SsiAnn

/-! ### Assembly -/

section SsiMain

/-- The curve `s ↦ a + 2h³ + min(max(s, 0), t)/16 + u` of §45.2.6 is `1/16`-Lipschitz. -/
private theorem ssi_curve_lip (a : ℕ) (h u t : ℝ) :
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

/-- `x ≤ 3P/ℓ F + P S + c + f + E` gives `x ≤ (3P/ℓ + β) F + P S + c + f + E` for `β, F ≥ 0`. -/
private theorem ssi_fin_ann {x P ℓ β F S c f E : ℝ}
    (h : x ≤ 3 * P / ℓ * F + P * S + c + f + E) (hβ : 0 ≤ β) (hF : 0 ≤ F) :
    x ≤ (3 * P / ℓ + 1 * β) * F + P * S + c + f + E := by
  have := mul_nonneg hβ hF
  nlinarith

/-- The largeness facts of §45.2.7 from `q ≤ h = (log K)⁴` and `q h ≤ min(r, 1)√K` with
`q = 3G₀ + 150 + |log ϑ⁻¹| + A_f + A_f/ϑ`. -/
private theorem ssi_K_facts {K G₀ Af ϑ r : ℝ} (hG₀ : 500 ≤ G₀) (hAf : 0 < Af) (hϑ : 0 < ϑ)
    (hK3 : 3 ≤ K)
    (hqK : 3 * G₀ + 150 + |Real.log ϑ⁻¹| + Af + Af / ϑ ≤ Real.log K ^ 4)
    (hrK : (3 * G₀ + 150 + |Real.log ϑ⁻¹| + Af + Af / ϑ) * Real.log K ^ 4 ≤
      min r 1 * Real.sqrt K) :
    50 ≤ Real.log (boxScale K) ∧ 3 * G₀ + 50 ≤ Real.log (boxScale K) ∧
    Real.log ϑ⁻¹ ≤ Real.log (boxScale K) ∧ 100 * Real.log (boxScale K) ≤ K ∧
    50 * Real.log (boxScale K) ≤ K ∧ 50 * Real.log (boxScale K) ≤ r * Real.sqrt K ∧
    Af * boxScale K ^ (-2 : ℝ) ≤ 1 / 2 ∧ Af * boxScale K ^ (-2 : ℝ) ≤ ϑ := by
  rw [← (ssi_Bs K 0).1] at hqK hrK
  set h := Real.log (boxScale K) with hh
  have hK0 : 0 < K := by linarith
  have hsK : Real.sqrt K ≤ K := by
    have := Real.sqrt_le_sqrt (le_mul_of_one_le_left hK0.le (by linarith) : K ≤ K * K)
    rwa [Real.sqrt_mul_self hK0.le] at this
  have hab := le_abs_self (Real.log ϑ⁻¹)
  have hAfϑ0 : 0 ≤ Af / ϑ := by positivity
  have habs := abs_nonneg (Real.log ϑ⁻¹)
  have h50 : 50 ≤ h := by linarith
  have hqh : 100 * h ≤ (3 * G₀ + 150 + |Real.log ϑ⁻¹| + Af + Af / ϑ) * h :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hmr1 : min r 1 * Real.sqrt K ≤ Real.sqrt K :=
    mul_le_of_le_one_left (Real.sqrt_nonneg K) (min_le_right _ _)
  have hmr : min r 1 * Real.sqrt K ≤ r * Real.sqrt K :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg K)
  have hE2 : boxScale K ^ (-2 : ℝ) = (Real.exp (2 * h))⁻¹ := by
    rw [Real.rpow_def_of_pos (show 0 < boxScale K from Real.exp_pos _), ← Real.exp_neg]
    congr 1; ring
  have hexp := Real.add_one_le_exp (2 * h)
  refine ⟨h50, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [hE2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  · rw [hE2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 : Af ≤ h * ϑ := (div_le_iff₀ hϑ).1 (by linarith)
    have := mul_le_mul_of_nonneg_left hexp hϑ.le
    nlinarith

/-- `(x + y + z)K⁸ ≤ B` with `x, y, z ≥ 0` bounds each of `xK⁸, yK⁸, zK⁸`. -/
private theorem ssi_K8 {x y z K B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x + y + z) * K ^ 8 ≤ B) : x * K ^ 8 ≤ B ∧ y * K ^ 8 ≤ B ∧ z * K ^ 8 ≤ B := by
  have hK : 0 ≤ K ^ 8 := by positivity
  refine ⟨le_trans ?_ h, le_trans ?_ h, le_trans ?_ h⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) hK

/-- `Z = U√(KH)` of §45.2.6 satisfies `0 ≤ Z ≤ (U√(2C_pad) + 1)K` for `H ≤ 2C_pad K`. -/
private theorem ssi_Z_facts {K H U Cpad : ℝ} (hK0 : 0 < K) (hU : 0 < U) (hCpad : 0 < Cpad)
    (hH2 : H ≤ 2 * Cpad * K) :
    0 ≤ U * Real.sqrt (K * H) ∧ U * Real.sqrt (K * H) ≤ (U * Real.sqrt (2 * Cpad) + 1) * K := by
  refine ⟨by positivity, ?_⟩
  have h1 : Real.sqrt (K * H) ≤ Real.sqrt (2 * Cpad) * K := by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH2 hK0.le)
    rwa [show K * (2 * Cpad * K) = (2 * Cpad) * (K * K) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 * Cpad by positivity) (K * K),
      Real.sqrt_mul_self hK0.le] at this
  have h2 := mul_le_mul_of_nonneg_left h1 hU.le
  nlinarith

/-- The stage width (45.13) [eq:FA6] is at least `5h³ + W` with `h = (log K)⁴`. -/
private theorem ssi_sw (Cw U K H : ℝ) :
    5 * Real.log (boxScale K) ^ 3 +
      Cw * U * Real.sqrt (K * H) * (1 + max 0 (Real.log (K / H))) ≤ (stageWidth Cw U K H : ℝ) := by
  unfold stageWidth; rw [(ssi_Bs K 0).1]; exact Nat.le_ceil _

/-- The window of §45.2.6 for `b₀ = a + 2h³ + min(max(s, 0), t)/16 + u₀ + Z`: with `u₀ ≤ W − 2Z`
and `a + w + t/16 ≤ m`, `w ≥ 5h³ + W`, every `b₀(s) + z` with `z ∈ [0, Z]` lies in
`[a + 2h³ + min(s, t)/16, m − 3h³]`. -/
private theorem ssi_window {a₀ sw m : ℕ} {h t u₀ Z W : ℝ} (ht : 0 ≤ t) (hu₀ : 0 ≤ u₀)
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

end SsiMain

set_option maxHeartbeats 1000000 in
-- The assembly instantiates the three bounds at common constants in one proof.
/-- §45.2.7 assembled from (44.3) [eq:FS3], (45.29) [eq:FL21] and (45.30) [eq:FL20] at the step
data. -/
private theorem ssi_main {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CH Cβ : ℝ, 0 < CH ∧ 0 < Cβ ∧ ∀ Cpad : ℝ, 0 < Cpad →
    ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ, (∀ a A δ, 0 < Kap a A δ) ∧
    (∀ a σ₀ A, 0 < Csq a σ₀ A) ∧
    ∀ a σ₀ A Af δ ϑ : ℝ, 0 < a → a < 1 → 0 < σ₀ → 1 ≤ A → 0 < Af → 0 < δ → 0 < ϑ →
      ϑ ≤ Real.exp (-1) →
    ∀ Cw U Hfin : ℝ, 0 < Cw → 0 < U → 0 < Hfin → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      1 + Real.log e.N ≤ K ^ 2 → 0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
        (e.withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K →
    ∀ a₀ : ℕ, startIndex K ≤ a₀ → ∀ H : ℝ, Hfin ≤ H → H ≤ 2 * Cpad * K →
    ∀ m : ℕ, m ≤ topIndex T → boxScale K ^ G₀ * 2 ^ m ≤ e.N →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      let Bs := boxScale K
      let h := Real.log Bs
      let D := Real.sqrt (K * H)
      let Z := U * D
      let W := Cw * U * D * (1 + max 0 (Real.log (K / H)))
      let g := stageG e.N (Bs ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ((a₀ + stageWidth Cw U K H : ℕ) : ℝ) + clockTime gr jt / 16 ≤ m →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng), MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      ∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ W - 2 * Z →
        let X := moveStep e' hν gr 𝒜 jt m Bs D Z
          (moveCurve a₀ h (1 / 16) (u₀ + Z) (clockTime gr jt)) g
        let εH := stageExcess (toStageObs e' gr K G₀).excess (topIndex T) T a₀ H
        let crowd := fun δ' : ℝ => X.brk fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta
          (X.b₀ q.1.2 + z) X.h a A δ' (Kap a A δ') X.D
        let ann := X.brk fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h
          a σ₀ A Af X.εf
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤ CH * X.FF + Bs ^ (-5 : ℝ) ∧
        crowd δ ≤ Ccr a A δ * (Z * (1 + Real.log e.N) * εH + Z * Bs ^ (-5 : ℝ)) ∧
        0 ≤ ann ∧
        ann ≤ (Cann a σ₀ A / Real.log ϑ⁻¹ + Cβ * X.beta) * X.FF +
          Csq a σ₀ A * Real.sqrt (X.FF * X.Zavg) + crowd ϑ +
          2 * Af * X.εf * Kap a A ϑ * X.D * X.FF + Bs ^ (-5 : ℝ) := by
  obtain ⟨CH, c₀L, hCH, hc₀L, HL⟩ := ssi_loss hχ
  refine ⟨CH, 1, hCH, one_pos, fun Cpad hCpad G₀ hG₀ => ?_⟩
  have hCP : 0 < 2 * Cpad := by positivity
  obtain ⟨ca, hcadef⟩ : ∃ ca : ℝ → ℝ, ca = fun a => ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 *
      (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16)) := ⟨_, rfl⟩
  have hca0 : ∀ a, 0 < a → 0 < ca a := fun a ha => by rw [hcadef]; positivity
  have hcl : ∀ A σ₀ : ℝ, σ₀ < max A σ₀ + 1 := fun A σ₀ => by linarith [le_max_right A σ₀]
  obtain ⟨Kap, hKapdef⟩ : ∃ Kap : ℝ → ℝ → ℝ → ℝ, Kap = fun _ A δ => if h : 1 ≤ A ∧ 0 < δ then
      Classical.choose (ssi_crowd hχ A δ (2 * Cpad) h.1 h.2 hCP) else 1 := ⟨_, rfl⟩
  obtain ⟨Ccr, hCcrdef⟩ : ∃ Ccr : ℝ → ℝ → ℝ → ℝ, Ccr = fun a A δ =>
      if h : 1 ≤ A ∧ 0 < δ then 2 * (5 / ca a ^ 2) * Classical.choose (Classical.choose_spec
        (ssi_crowd hχ A δ (2 * Cpad) h.1 h.2 hCP)) + 1 else 1 := ⟨_, rfl⟩
  obtain ⟨Csq, hCsqdef⟩ : ∃ Csq : ℝ → ℝ → ℝ → ℝ, Csq = fun a σ₀ A =>
      if h : 0 < a ∧ 0 < σ₀ then (1 + σ₀⁻¹) ^ 3 *
        Classical.choose (ssi_ann hχ (a := a) (hca0 a h.1) h.2 (hcl A σ₀)) else 1 := ⟨_, rfl⟩
  obtain ⟨Cann, hCanndef⟩ : ∃ Cann : ℝ → ℝ → ℝ → ℝ, Cann = fun a σ₀ A => 3 * Csq a σ₀ A :=
    ⟨_, rfl⟩
  refine ⟨Kap, Ccr, Cann, Csq, fun a A δ => ?_, fun a σ₀ A => ?_,
    fun a σ₀ A Af δ ϑ ha ha1 hσ₀ hA hAf hδ hϑ hϑe Cw U Hfin hCw hU hHfin => ?_⟩
  · rw [hKapdef]
    dsimp only
    split_ifs with h
    · exact (Classical.choose_spec (ssi_crowd hχ A δ (2 * Cpad) h.1 h.2 hCP)).choose_spec.1
    · exact one_pos
  · rw [hCsqdef]
    dsimp only
    split_ifs with h
    · have := (Classical.choose_spec (ssi_ann hχ (a := a) (hca0 a h.1) h.2 (hcl A σ₀))).1
      have : 0 < σ₀ := h.2
      positivity
    · exact one_pos
  have hca : ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N),
      0 < β → β ≤ Real.log 2 / 8 → IsBroad S β b a j →
      ca a ≤ rowQR (scatW S) (rowRadius S β b j) j := fun N _ S β b j hβ hβ8 hb => by
    rw [hcadef]; exact (broad_annulus S hβ hβ8 ha ha1 hb).2
  have hKap0 : ∀ A' δ', 0 < Kap a A' δ' := fun A' δ' => by
    rw [hKapdef]
    dsimp only
    split_ifs with h
    · exact (Classical.choose_spec (ssi_crowd hχ A' δ' (2 * Cpad) h.1 h.2 hCP)).choose_spec.1
    · exact one_pos
  have eK : Kap a A δ = Classical.choose (ssi_crowd hχ A δ (2 * Cpad) hA hδ hCP) := by
    rw [hKapdef]; exact dite_eq_left ⟨hA, hδ⟩
  have eC : Ccr a A δ = 2 * (5 / ca a ^ 2) * Classical.choose (Classical.choose_spec
      (ssi_crowd hχ A δ (2 * Cpad) hA hδ hCP)) + 1 := by rw [hCcrdef]; exact dite_eq_left ⟨hA, hδ⟩
  have hspec := Classical.choose_spec (Classical.choose_spec
    (ssi_crowd hχ A δ (2 * Cpad) hA hδ hCP))
  generalize Classical.choose (Classical.choose_spec
    (ssi_crowd hχ A δ (2 * Cpad) hA hδ hCP)) = Cc at hspec eC
  rw [← eK] at hspec
  obtain ⟨-, -, hcr⟩ := hspec
  obtain ⟨K₁, hK₁⟩ := hcr G₀ hG₀
  obtain ⟨c₀C, rC, hc₀C, hrC, HC⟩ := hK₁ a (ca a) (hca0 a ha) hca Hfin hHfin
  have eS : Csq a σ₀ A = (1 + σ₀⁻¹) ^ 3 *
      Classical.choose (ssi_ann hχ (a := a) (hca0 a ha) hσ₀ (hcl A σ₀)) := by
    rw [hCsqdef]; exact dite_eq_left ⟨ha, hσ₀⟩
  have eA : Cann a σ₀ A = 3 * Csq a σ₀ A := by rw [hCanndef]
  obtain ⟨hCcw0, HA⟩ := Classical.choose_spec (ssi_ann hχ (a := a) (hca0 a ha) hσ₀ (hcl A σ₀))
  generalize Classical.choose (ssi_ann hχ (a := a) (hca0 a ha) hσ₀ (hcl A σ₀)) = Ccw
    at hCcw0 HA eS
  have HA' := HA A Af ϑ (by linarith [le_max_left A σ₀]) hAf.le hϑ hϑe hca
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = U * Real.sqrt (2 * Cpad) + 1 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hcA : 0 ≤ 16 * c₁ * ((1 + σ₀⁻¹) ^ 3 * Ccw) + 1 := by positivity
  obtain ⟨Kl, hKl⟩ := ssi_large (c₀L * (1 + c₁) + c₀C + (16 * c₁ * ((1 + σ₀⁻¹) ^ 3 * Ccw) + 1))
    (3 * G₀ + 150 + |Real.log ϑ⁻¹| + Af + Af / ϑ) (min rC 1) (by positivity)
    (lt_min hrC one_pos)
  refine ⟨max Kl K₁, fun K hK e hχe hM hmass T κc q ε hKT hTK _ hτ0 hτT _ hε0 hε hinc hF4 a₀
    ha₀ H hH1 hH2 m hmT hmN => ?_⟩
  obtain ⟨hK3, hqK, hcK, hrK⟩ := hKl K (le_of_max_le_left hK)
  obtain ⟨h50, h3G, hℓh, h100, h50K, hrCK, hAf2, hAfϑ⟩ :=
    ssi_K_facts hG₀ hAf hϑ hK3 hqK hrK
  obtain ⟨hK8L, hK8C, hK8A⟩ := ssi_K8 (by positivity) hc₀C.le hcA hcK
  have hK0 : 0 < K := by linarith
  have ha₀3 : 3 * K ≤ a₀ := (Nat.le_ceil (3 * K)).trans (by exact_mod_cast ha₀)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = boxScale K ^ G₀ * 2 ^ m := ⟨_, rfl⟩
  rw [← hL₀] at hmN
  have hmL : (2 : ℝ) ^ m ≤ L₀ := by
    rw [hL₀]
    exact le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (Real.one_le_exp (by positivity)) (by linarith))
  have hm : (2 : ℝ) ^ m ≤ e.N := hmL.trans hmN
  have hg := stageG_density e.N (lt_of_lt_of_le (by positivity) hmL) hmN
  obtain ⟨hZ0, hZK⟩ := ssi_Z_facts hK0 hU hCpad hH2
  rw [← hc₁] at hZK
  have hKD : 0 ≤ Kap a A ϑ * Real.sqrt (K * H) := mul_nonneg (hKap0 A ϑ).le (Real.sqrt_nonneg _)
  obtain ⟨nL, HLn⟩ := HL c₁ hc₁0 K hK3 h50 hK8L h50K e hχe hM hmass T κc q ε hKT hTK hτ0 hτT
    hε0 hε hinc hF4 a₀ ha₀3 m hm 64 L₀ (stageG e.N L₀) hg (Real.sqrt (K * H))
    (U * Real.sqrt (K * H)) hZ0 hZK
  obtain ⟨nC, HCn⟩ := HC K (le_of_max_le_right hK) hK3 h3G hK8C hrCK h100 e hχe hM hmass T κc q
    ε hKT hTK hτ0 hτT hε0 hε hinc hF4 a₀ ha₀3 H hH1 hH2 m hmT hm 64 L₀ (stageG e.N L₀) hg
    (U * Real.sqrt (K * H)) hZ0
  obtain ⟨nA, HAn⟩ := HA' c₁ hc₁0 K hK3 h50 hℓh hK8A h50K hAf2 hAfϑ e hχe hM hmass T κc q ε hKT
    hTK hτ0 hτT hε0 hε hinc hF4 a₀ ha₀3 m L₀ hmL hmN (Kap a A ϑ) (Real.sqrt (K * H))
    (U * Real.sqrt (K * H)) hKD hZ0 hZK
  refine ⟨max nL (max nC nA), fun ncp hncp => ?_⟩
  obtain ⟨hν, h₁, hh₁, HL2⟩ := HLn ncp (le_of_max_le_left hncp)
  obtain ⟨h₂, hh₂, HC2⟩ := HCn ncp ((le_max_left _ _).trans (le_of_max_le_right hncp)) hν
  obtain ⟨h₃, hh₃, HA2⟩ := HAn ncp ((le_max_right _ _).trans (le_of_max_le_right hncp)) hν
  intro e' Bs h D Z W g
  refine ⟨hν, min h₁ (min h₂ h₃), lt_min hh₁ (lt_min hh₂ hh₃),
    fun ng gr hgr jt hjt hwin 𝒜 h𝒜 u₀ hu₀ hu₀W => ?_⟩
  obtain ⟨hwL, hwC⟩ := ssi_window (si_time_nonneg gr jt) hu₀ hZ0 hu₀W
    (ssi_sw Cw U K H) hwin
  have hlip := ssi_curve_lip a₀ (Real.log (boxScale K)) (u₀ + U * Real.sqrt (K * H))
    (clockTime gr jt)
  have L := HL2 ng gr (gridFits_mono hgr.1 (min_le_left _ _)) jt hjt _ hlip hwL 𝒜 h𝒜
  have Cr := HC2 ng gr ⟨gridFits_mono hgr.1 ((min_le_right _ _).trans (min_le_left _ _)), hgr.2⟩
    jt hjt _ hwC 𝒜 h𝒜
  have An := HA2 ng gr (gridFits_mono hgr.1 ((min_le_right _ _).trans (min_le_right _ _))) jt hjt _
    hlip hwL 𝒜 h𝒜
  have hβ : (0 : ℝ) ≤ 1 / Real.log (boxScale K) := div_nonneg zero_le_one (by linarith)
  subst hL₀
  intro X εH crowd ann
  refine ⟨L, ?_, An.1, ?_⟩
  · rw [eC]; exact Cr
  · rw [eA, eS]
    exact ssi_fin_ann An.2.2 hβ An.2.1

/-- §45.2.7 at the step data of every offset in the window and every jointly measurable
event: (44.3) [eq:FS3] up to `𝓑^{−5}`; the crowded mass of (44.5) [eq:FS5] by (45.29) [eq:FL21];
the annulus integrand of (44.4) [eq:FS4] by `C_{a,σ₀,A}/log(1/ϑ)`, `β`, `√(𝓕[𝒱])` of (45.30)
[eq:FL20], the crowded mass at `δ = ϑ` and the floor; the copy error at `𝓑^{−12}` inside. -/
theorem spatial_inputs {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CH Cβ : ℝ, 0 < CH ∧ 0 < Cβ ∧ ∀ Cpad : ℝ, 0 < Cpad →
    ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ, (∀ a A δ, 0 < Kap a A δ) ∧
    (∀ a σ₀ A, 0 < Csq a σ₀ A) ∧
    ∀ a σ₀ A Af δ ϑ : ℝ, 0 < a → a < 1 → 0 < σ₀ → 1 ≤ A → 0 < Af → 0 < δ → 0 < ϑ →
      ϑ ≤ Real.exp (-1) →
    ∀ Cw U Hfin : ℝ, 0 < Cw → 0 < U → 0 < Hfin → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      1 + Real.log e.N ≤ K ^ 2 → 0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
        (e.withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K →
    ∀ a₀ : ℕ, startIndex K ≤ a₀ → ∀ H : ℝ, Hfin ≤ H → H ≤ 2 * Cpad * K →
    ∀ m : ℕ, m ≤ topIndex T → boxScale K ^ G₀ * 2 ^ m ≤ e.N →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      let Bs := boxScale K
      let h := Real.log Bs
      let D := Real.sqrt (K * H)
      let Z := U * D
      let W := Cw * U * D * (1 + max 0 (Real.log (K / H)))
      let g := stageG e.N (Bs ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ((a₀ + stageWidth Cw U K H : ℕ) : ℝ) + clockTime gr jt / 16 ≤ m →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng), MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      ∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ W - 2 * Z →
        let X := moveStep e' hν gr 𝒜 jt m Bs D Z
          (moveCurve a₀ h (1 / 16) (u₀ + Z) (clockTime gr jt)) g
        let εH := stageExcess (toStageObs e' gr K G₀).excess (topIndex T) T a₀ H
        let crowd := fun δ' : ℝ => X.brk fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta
          (X.b₀ q.1.2 + z) X.h a A δ' (Kap a A δ') X.D
        let ann := X.brk fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h
          a σ₀ A Af X.εf
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤ CH * X.FF + Bs ^ (-5 : ℝ) ∧
        crowd δ ≤ Ccr a A δ * (Z * (1 + Real.log e.N) * εH + Z * Bs ^ (-5 : ℝ)) ∧
        0 ≤ ann ∧
        ann ≤ (Cann a σ₀ A / Real.log ϑ⁻¹ + Cβ * X.beta) * X.FF +
          Csq a σ₀ A * Real.sqrt (X.FF * X.Zavg) + crowd ϑ +
          2 * Af * X.εf * Kap a A ϑ * X.D * X.FF + Bs ^ (-5 : ℝ) :=
  ssi_main hχ

/-! ### Statements with `n₀` before the cell choice (S7) -/

section SsiPrime

open ComplexConjugate

/-! #### The finite maximum -/

/-- Copy counts and meshes for finitely many indices, with the copy-count threshold fixed before
the cell choice `cc'` and one probability proof; the premise `P cc'` is read after the maximum. -/
private theorem ssi_fin_grid' {β : Type*} {P : β → Prop} {Q : β → ℕ → Prop} {T : ℝ}
    (s : Finset ℕ) {R : ℕ → (c : β) → (n : ℕ) → Q c n → (ng : ℕ) → GridNodes ng → Prop}
    (h : ∀ k ∈ s, ∃ n₀ : ℕ, ∀ c, P c → ∀ n, n₀ ≤ n → ∃ hq : Q c n, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → R k c n hq ng gr) :
    ∃ n₀ : ℕ, ∀ c, P c → ∀ n, n₀ ≤ n → ∀ hq : Q c n, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ k ∈ s,
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → R k c n hq ng gr := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun c _ n _ _ => ⟨1, one_pos, fun k hk => absurd hk (Finset.notMem_empty k)⟩⟩
  | insert a s ha ih =>
    obtain ⟨n₁, h₁⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨n₂, h₂⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max n₁ n₂, fun c hc n hn hq => ?_⟩
    obtain ⟨g₁, hg₁, H₁⟩ := h₁ c hc n ((le_max_left _ _).trans hn) hq
    obtain ⟨_, g₂, hg₂, H₂⟩ := h₂ c hc n ((le_max_right _ _).trans hn)
    refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun k hk ng gr hgr => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact H₂ ng gr (gridFits_mono hgr (min_le_right _ _))
    · exact H₁ k hk ng gr (gridFits_mono hgr (min_le_left _ _))

/-! ### The loss bound (44.3) -/

/-- (44.3) [eq:FS3] at the step data, by Lemma 43.4 ((43.11)) at every offset, with the
copy-count threshold `n₀` fixed before the cell choice `cc'`; the premises that read the law are
taken at `e.withCell cc'`. -/
private theorem ssi_loss' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CH c₀ : ℝ, 0 < CH ∧ 0 < c₀ ∧ ∀ c₁ : ℝ, 0 < c₁ → ∀ K : ℝ, 3 ≤ K →
    50 ≤ Real.log (boxScale K) → c₀ * (1 + c₁) * K ^ 8 ≤ boxScale K →
    50 * Real.log (boxScale K) ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
    ∀ a₀ : ℕ, 3 * K ≤ a₀ → ∀ m : ℕ, (2 : ℝ) ^ m ≤ e.N →
    ∀ (C₀ L : ℝ) (g : ℝ × ℝ → ℝ), TorusDensity e.N C₀ L g →
    ∀ D Z : ℝ, 0 ≤ Z → Z ≤ c₁ * K →
    ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧ ((e.withCell
        cc').withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy ((e.withCell cc').initial w) ∂(e.withCell cc').law ≤
        Real.exp K →
      ∀ ncp, n₀ ≤ ncp →
      ∃ hν : IsProbabilityMeasure ((e.withCell cc').withNcp ncp).shift, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ∀ b₀ : ℝ → ℝ, LipschitzWith (1 / 16 : ℝ).toNNReal b₀ →
      (∀ s z, 0 ≤ z → z ≤ Z → (a₀ : ℝ) + 2 * Real.log (boxScale K) ^ 3 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log (boxScale K) ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set (((e.withCell cc').withNcp ncp).GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × ((e.withCell cc').withNcp ncp).GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep ((e.withCell cc').withNcp ncp) hν gr 𝒜 jt m (boxScale K) D Z b₀ g
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤
          CH * X.FF + boxScale K ^ (-5 : ℝ) := by
  obtain ⟨CE, hCE, hEL⟩ := entropy_link' hχ 15 (by norm_num)
  refine ⟨5 * CE, 15 * CE + 1, by positivity, by positivity, fun c₁ hc₁ K hK h50 hK8 hKh e hχe
    hM T κc q ε hKT hTK hτ0 hτT hε0 hε a₀ ha₀ m hm C₀ L g hg D Z hZ0 hZ => ?_⟩
  have hBpos : 0 < boxScale K := Real.exp_pos _
  set h := Real.log (boxScale K) with hh
  have hrp : ∀ y, boxScale K ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hB : boxScale K = Real.exp h := (Real.exp_log hBpos).symm
  have hh0 : 0 < h := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hc0 : 1 ≤ (15 * CE + 1) * (1 + c₁) := by nlinarith
  have hK8' : K ^ 8 ≤ boxScale K := le_trans (le_mul_of_one_le_left (by positivity) hc0) hK8
  set η := Real.exp (-(5 * h)) / (2 * (c₁ * K + 1)) with hη
  have hη0 : 0 < η := by positivity
  set A := (boxScale K ^ (-2 : ℝ))⁻¹ with hAdef
  have hA : A = Real.exp (2 * h) := by rw [hAdef, hrp, ← Real.exp_neg]; congr 1; ring
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_exp (by linarith)
  obtain ⟨n₁, hn₁⟩ := hEL e hχe hM T A (1 / 16) (by linarith) hA1 (by norm_num) hτ0 hτT
    η hη0
  refine ⟨max n₁ 1, fun cc' hmass hinc hF4 ncp hncp => ?_⟩
  obtain ⟨hν, h₀, hh₀, H⟩ := hn₁ cc' hmass ncp (le_of_max_le_left hncp)
  set e₁ := e.withCell cc'
  refine ⟨hν, h₀, hh₀, fun ng gr hgr jt hjt b₀ hb₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X
  have := hν
  have hncp' : 0 < (e₁.withNcp ncp).ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  obtain ⟨hinc', hF'⟩ := hinc ncp hncp'
  have hτ1 : e.τ < 1 := hτT.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have ht₀ : 0 ≤ clockTime gr jt := si_time_nonneg gr jt
  have ht₀T : clockTime gr jt ≤ T := hgr.2 ▸ si_time_mono gr hjt
  have hβ0 : 0 < 1 / h := by positivity
  have hl2 := Real.log_two_gt_d9
  have hβ8 : 1 / h ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hh0]; nlinarith
  have hβ2 : 1 / h ≤ Real.log 2 / 2 := by linarith
  have hψ := ssi_logLip hβ0 (by linarith [Real.log_two_lt_d9] : 1 / h ≤ 2)
  have hsp := isSpreadKernel_gKer hm hg
  set ψ : ℝ → ℝ := fun v => 1 / h / 2 * Real.exp (-(1 / h * |v|)) with hψdef
  set G : ℝ × ℝ → Site (e₁.withNcp ncp).N → ℝ := fun y i =>
    gKer (e₁.withNcp ncp).N (m + 1) g y (siteEmb i) with hGdef
  set FL : Matrix (Site (e₁.withNcp ncp).N) (Site (e₁.withNcp ncp).N) ℂ →
      (Site (e₁.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    lossPmax A S fun i k => G i * profU ψ b
      ‖siteVec (e₁.withNcp ncp).N i - siteVec (e₁.withNcp ncp).N k‖ with hFL
  set FW : Matrix (Site (e₁.withNcp ncp).N) (Site (e₁.withNcp ncp).N) ℂ →
      (Site (e₁.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    wEnergy S fun i k => G i * profU ψ b
      ‖siteVec (e₁.withNcp ncp).N i - siteVec (e₁.withNcp ncp).N k‖ with hFW
  obtain ⟨hLb, hLi, -, hLe, -⟩ := ssi_node (e₁.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m (boxScale K) D
    hZ0 b₀ g FL
    fun s => (ssi_good (e₁.withNcp ncp) gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).2.1 A hA1
  obtain ⟨hWb, hWi, hWn, hWe, -⟩ := ssi_node (e₁.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m (boxScale K) D
    hZ0 b₀ g FW
    fun s => (ssi_good (e₁.withNcp ncp) gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).1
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
      (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
        FL (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1)
        (fun i => gKer (e₁.withNcp ncp).N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt ≤
      5 * CE * (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
        FW (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1)
        (fun i => gKer (e₁.withNcp ncp).N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt + Eb := by
    rintro z ⟨hz0, hzZ⟩
    have hbL : ∀ s ∈ Set.Icc 0 (clockTime gr jt), b₀ s + z ≤ Real.logb 2 ((2 : ℝ) ^ m) := by
      intro s _
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      have := (hwin s z hz0 hzZ).2
      have : 0 ≤ h ^ 3 := by positivity
      linarith
    have HE := (H ng gr hgr jt hjt ((2 : ℝ) ^ m) (1 / h) (fun s => b₀ s + z) ψ G
      (one_le_pow₀ (by norm_num)) hm hsp (ssi_lip_add hb₀ z) hbL hβ0 hβ2 hψ 𝒜 h𝒜).2.2
    obtain ⟨hD0, hD4, hE0, hEle, hI, -⟩ := ssi_errs (e₁.withNcp ncp) hmass hncp' hK hTK hKT hτ0 hτT
      hε0 hε
      hinc' hF' hF4 h50 hK8' hKh ht₀ ht₀T ha₀ (b := fun s => b₀ s + z) (hwin 0 z hz0 hzZ).1
    have hξ := ssi_profTail_le (β := 1 / h) (γ := 3 * h ^ 3) (L₀ := (2 : ℝ) ^ m)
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
    have harith := ssi_err_arith h50 hK1 hCE hℓ0 hℓ hD0 hD4 hEle hI hξ'
    have hsym : (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => wEnergy ((e₁.withNcp ncp).nodeS ω k)
        (symWeight ψ (fun s => b₀ s + z) G (clockTime gr k) y)) jt =
        (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FW ((e₁.withNcp ncp).nodeS ω k)
          (fun i => gKer (e₁.withNcp ncp).N (m + 1) g y (siteEmb i))
          (b₀ (clockTime gr k) + z)) jt :=
      ssi_cInt_congr (e₁.withNcp ncp) hν gr 𝒜 jt _ _ fun k _ y => by
        filter_upwards [ssi_node_symm (e₁.withNcp ncp) hν gr hτ0.le hτ1.le k] with ω hω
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
  have hFF0 : 0 ≤ ∫ z in (0 : ℝ)..Z, (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
      FW (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1)
        (fun i => gKer (e₁.withNcp ncp).N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hWn z
  have hmono := intervalIntegral.integral_mono_on hZ0 hLi
    ((hWi.const_mul (5 * CE)).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hWi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hmono
  have hZE := ssi_Z_arith (c₀ := 15 * CE + 1) (P := 15 * CE) h50 hK1 hc₁ hZ (by positivity)
    (by nlinarith) (hB ▸ hK8)
  rw [hrp]
  have : h * (-5 : ℝ) = -(5 * h) := by ring
  rw [this]
  linarith

/-! ### The crowded mass (44.5) -/

set_option maxHeartbeats 1000000 in
-- The bound of (45.29) [eq:FL21] combines every stage of the window in one proof.
/-- (45.29) [eq:FL21] at the step data, by Lemma 45.4 at every stage `a₀ ≤ k ≤ m − G'` whose
window meets the curve, with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
private theorem ssi_crowd' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A δ CH : ℝ) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hCH : 0 < CH) :
    ∃ Kap Cc : ℝ, 0 < Kap ∧ 0 < Cc ∧ ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ K₁ : ℝ, ∀ a ca : ℝ, 0 < ca →
    (∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N), 0 < β →
      β ≤ Real.log 2 / 8 → IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j) →
    ∀ Hfin : ℝ, 0 < Hfin → ∃ c₀ r : ℝ, 0 < c₀ ∧ 0 < r ∧ ∀ K : ℝ, K₁ ≤ K → 3 ≤ K →
    3 * G₀ + 50 ≤ Real.log (boxScale K) → c₀ * K ^ 8 ≤ boxScale K →
    50 * Real.log (boxScale K) ≤ r * Real.sqrt K → 100 * Real.log (boxScale K) ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
    ∀ a₀ : ℕ, 3 * K ≤ a₀ → ∀ H : ℝ, Hfin ≤ H → H ≤ CH * K →
    ∀ m : ℕ, m ≤ topIndex T → (2 : ℝ) ^ m ≤ e.N →
    ∀ (C₀ L : ℝ) (g : ℝ × ℝ → ℝ), TorusDensity e.N C₀ L g → ∀ Z : ℝ, 0 ≤ Z →
    ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧ ((e.withCell
        cc').withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy ((e.withCell cc').initial w) ∂(e.withCell cc').law ≤
        Real.exp K →
      ∀ ncp, n₀ ≤ ncp → ∀ hν : IsProbabilityMeasure ((e.withCell cc').withNcp ncp).shift,
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ T →
      ∀ jt : ℕ, jt ≤ ng → ∀ b₀ : ℝ → ℝ,
      (∀ s z, 0 ≤ s → s ≤ clockTime gr jt → 0 ≤ z → z ≤ Z →
        (a₀ : ℝ) + 2 * Real.log (boxScale K) ^ 3 + s / 16 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log (boxScale K) ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set (((e.withCell cc').withNcp ncp).GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × ((e.withCell cc').withNcp ncp).GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep ((e.withCell cc').withNcp ncp) hν gr 𝒜 jt m (boxScale K) (Real.sqrt (K *
          H)) Z b₀ g
        X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A δ Kap
          X.D) ≤
          (2 * (5 / ca ^ 2) * Cc + 1) * (Z * (1 + Real.log e.N) *
            stageExcess (toStageObs ((e.withCell cc').withNcp ncp) gr K G₀).excess (topIndex T) T
              a₀ H +
            Z * boxScale K ^ (-5 : ℝ)) := by
  obtain ⟨Kd, cd, Cd, hKd, hcd, hCd, hAA⟩ := active_aperture' hχ A (min δ (1 / 2)) CH hA
    (lt_min hδ (by norm_num)) (min_lt_of_right_lt (by norm_num)) hCH
  obtain ⟨Csi, hCsi, hSI⟩ := sphere_initial
  refine ⟨Kd, Cd, hKd, hCd, fun G₀ hG₀ => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hAA G₀ hG₀
  refine ⟨K₁, fun a ca hca0 hca Hfin hHfin => ⟨20 * Cd * (4 + Csi) / ca ^ 2 + 1,
    cd * Real.sqrt Hfin, by positivity, by positivity, fun K hKK hK h50 hK8 hKr hKh e hχe hM
    T κc q ε hKT hTK hτ0 hτT hε0 hε a₀ ha₀ H hH1 hH2 m hmT hm C₀ L g hg Z hZ0 => ?_⟩⟩
  have hBpos : 0 < boxScale K := Real.exp_pos _
  set h := Real.log (boxScale K) with hh
  have hrp : ∀ y, boxScale K ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hh0 : 0 < h := by linarith
  have h50' : 50 ≤ h := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hT2 : 2 < T := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le hHfin hH1
  have hl2 := Real.log_two_gt_d9
  set G' := ⌈2 * G₀ * Real.logb 2 (boxScale K)⌉₊ with hG'
  have hG'le : (G' : ℝ) ≤ 3 * G₀ * h + 1 := by
    have hlb : Real.logb 2 (boxScale K) = h / Real.log 2 := rfl
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * G₀ * Real.logb 2 (boxScale K) by
      rw [hlb]; have : 0 < Real.log 2 := by linarith
      positivity)).le
    have hGh0 : 0 ≤ G₀ * h := by positivity
    have h2 : 2 * G₀ * Real.logb 2 (boxScale K) ≤ 3 * G₀ * h := by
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
  have ha₀1 : 1 ≤ a₀ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ a₀)
  have hkm : ∀ k ∈ s, a₀ ≤ k ∧ k + G' ≤ m := fun k hk => by
    have := Finset.mem_Icc.1 hk; omega
  have hpow : ∀ k ∈ s, (2 : ℝ) ^ (k + G') ≤ e.N := fun k hk =>
    (pow_le_pow_right₀ (by norm_num) (hkm k hk).2).trans hm
  set η := ca ^ 2 * Real.exp (-(5 * h)) / (20 * K ^ 2) with hη
  have hη0 : 0 < η := by positivity
  have hT0' : 0 ≤ T := by linarith
  have hT0 := hT0'
  have hτ1 : e.τ < 1 := hτT.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have hβ0 : 0 < 1 / h := by positivity
  have hβ8 : 1 / h ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hh0]
    have := mul_le_mul_of_nonneg_left hl2.le hh0.le
    linarith
  have hlN : (m : ℝ) + 1 ≤ 2 * (1 + Real.log e.N) := by
    have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log e.N := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at h1
    have : (m : ℝ) * (1 / 2) ≤ m * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    linarith
  have hmK : (m : ℝ) + 1 ≤ 2 * K ^ 2 := by
    have h1 : (m : ℝ) ≤ T / (3 * Real.log 2) :=
      (Nat.cast_le.2 hmT).trans (Nat.floor_le (by positivity))
    have h2 : T / (3 * Real.log 2) ≤ T := div_le_self hT0' (by linarith)
    nlinarith
  have hK8' : (20 * Cd * (4 + Csi) / ca ^ 2 + 1) * K ^ 8 ≤ Real.exp h := by
    rw [hh, Real.exp_log hBpos]; exact hK8
  have hcD : 50 * h ≤ cd * Real.sqrt (K * H) := by
    have h1 : Real.sqrt (K * Hfin) ≤ Real.sqrt (K * H) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH1 (by linarith))
    rw [Real.sqrt_mul (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hcd.le
    linarith [show cd * Real.sqrt Hfin * Real.sqrt K = cd * (Real.sqrt K * Real.sqrt Hfin) by ring]
  obtain ⟨n₁, hn₁⟩ := ssi_fin_grid' (T := T) s
    (P := fun cc' : CellChoice (cellSide e.M) => (e.withCell cc').law Set.univ ≤ 1 ∧
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧
        ((e.withCell cc').withNcp ncp).fsup T ≤ K ^ 2) ∧
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy ((e.withCell cc').initial w) ∂(e.withCell cc').law ≤
        Real.exp K)
    (Q := fun cc' ncp => IsProbabilityMeasure ((e.withCell cc').withNcp ncp).shift)
    (R := fun k cc' ncp hν ng gr => let e' := (e.withCell cc').withNcp ncp
      ∀ j ≤ ng,
      (∑ i ∈ Finset.range j, clockStep gr i * (((e'.N : ℝ) ^ 2)⁻¹ *
        ∫ ω, (∑ r, ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha (e'.nodeS ω i) r *
          rowQR (scatW (e'.nodeS ω i)) (2 ^ (k + G')) r ^ 2 *
          if Kd * Real.sqrt (K * H) < localAp (scatW (e'.nodeS ω i))
            (2 ^ (k + G')) A (min δ (1 / 2)) r then 1 else 0)
          ∂e'.gridLaw hν gr)) ≤
        Cd * (e'.retainExcess hν gr (boxScale K) G₀ k j H +
          Real.exp (-(cd * Real.sqrt (K * H))) +
          (∫ w, cNorm1 e'.N (fun x => testQ (scatW (e'.initial w)) k x -
              ∑ r, kerP e'.N k x (siteEmb r) * siteEnergy (e'.initial w) r) ∂e'.law) +
          (boxScale K ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
            (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s)) + η)
    fun k hk => by
    obtain ⟨n₀, hn₀⟩ := hK₁ K hKK e hχe hM T κc q ε hT2 hτ0 hτT (k + G') k (hpow k hk) rfl H hH0
      hH2 η hη0
    exact ⟨n₀, fun cc' hP => hn₀ cc' hP.1 fun ncp h => (hP.2.1 ncp h).1⟩
  refine ⟨max n₁ 1, fun cc' hmass hinc hF4 ncp hncp hν => ?_⟩
  obtain ⟨h₀, hh₀, HA⟩ := hn₁ cc' ⟨hmass, hinc, hF4⟩ ncp (le_of_max_le_left hncp) hν
  set e₁ := e.withCell cc'
  refine ⟨h₀, hh₀, fun ng gr hgr jt hjt b₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X
  have := hν
  have hncp' : 0 < (e₁.withNcp ncp).ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  obtain ⟨hinc', hF'⟩ := hinc ncp hncp'
  have htT : clockTime gr jt ≤ T := hgr.1.2 ▸ si_time_mono gr hjt
  set J : ℕ → ℕ := fun k => gridIdx gr (min T (16 * ((k - a₀ : ℕ) : ℝ))) with hJdef
  have hJ : ∀ k, J k ≤ ng ∧ clockTime gr (J k) = min T (16 * ((k - a₀ : ℕ) : ℝ)) :=
    fun k => ssi_stage_node gr hgr a₀ k
  set x : ℕ → ℕ → ℝ := fun i k => clockStep gr i * ((((e₁.withNcp ncp).N : ℝ) ^ 2)⁻¹ *
    ∫ ω, (∑ r, ((2 : ℝ) ^ (k + G')) ^ 2 * scatAlpha ((e₁.withNcp ncp).nodeS ω i) r *
      rowQR (scatW ((e₁.withNcp ncp).nodeS ω i)) (2 ^ (k + G')) r ^ 2 *
      if Kd * Real.sqrt (K * H) < localAp (scatW ((e₁.withNcp ncp).nodeS ω i))
        (2 ^ (k + G')) A (min δ (1 / 2)) r then 1 else 0) ∂(e₁.withNcp ncp).gridLaw hν gr)
    with hxdef
  have hx0 : ∀ i k, 0 ≤ x i k := fun i k => mul_nonneg (si_step_nonneg gr i)
    (mul_nonneg (by positivity) (integral_nonneg fun ω => Finset.sum_nonneg fun r _ => by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (si_alpha_nonneg _ _))
        (sq_nonneg _)) ?_
      split_ifs <;> norm_num))
  set FC : Matrix (Site (e₁.withNcp ncp).N) (Site (e₁.withNcp ncp).N) ℂ →
      (Site (e₁.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    fsCrowd S G (1 / h) b h a A δ Kd (Real.sqrt (K * H)) with hFC
  obtain ⟨hCb, hCi, -, -, -⟩ := ssi_node (e₁.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m (boxScale K)
    (Real.sqrt (K * H)) hZ0 b₀ g FC fun s =>
      (ssi_good (e₁.withNcp ncp) gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8).2.2.1 h a A δ Kd
        (Real.sqrt (K * H))
  have hX : X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A δ Kd
      X.D) = X.brk (fun q z => FC (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  rw [hX]
  simp only [X]
  rw [hCb]
  set Γ := 5 / ca ^ 2 * ∑ k ∈ s, ∑ i ∈ Finset.range (J k), x i k with hΓ
  have hz : ∀ z ∈ Set.Icc 0 Z, (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
      FC (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1)
        (fun i => gKer (e₁.withNcp ncp).N (m + 1) g y (siteEmb i))
        (b₀ (clockTime gr k) + z)) jt ≤ Γ := by
    rintro z ⟨hz0, hzZ⟩
    unfold Experiment.cInt
    have hi : ∀ i ∈ Finset.range jt, clockStep gr i * (e₁.withNcp ncp).cAvg hν gr 𝒜 (fun y ω =>
        FC (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω i else 1)
          (fun j => gKer (e₁.withNcp ncp).N (m + 1) g y (siteEmb j))
          (b₀ (clockTime gr i) + z)) ≤
        ∑ k ∈ s, (if i < J k then 5 / ca ^ 2 else 0) * x i k := by
      intro i hi
      have hij : i < jt := Finset.mem_range.1 hi
      have hti0 := si_time_nonneg gr i
      have htij : clockTime gr i < clockTime gr jt := si_time_lt gr hij hjt
      obtain ⟨hw1, hw2⟩ := hwin (clockTime gr i) z hti0 htij.le hz0 hzZ
      obtain ⟨hH1', hH2'⟩ := ssi_hwin (a₀ := a₀) (m := m) (G' := G') hh0.le hGh hw1 hw2 hti0
      have hJi : ∀ k ∈ s, |((k + G' : ℕ) : ℝ) - (b₀ (clockTime gr i) + z)| ≤ 16 * h ^ 2 →
          i < J k := fun k _ hP => by
        obtain ⟨-, hlt⟩ := hH2' k hP
        have hlt' : clockTime gr i < clockTime gr (J k) := by
          rw [(hJ k).2]; exact lt_min (htij.trans_le htT) hlt
        have := si_gridIdx_node gr (hJ k).1 hlt'
        rwa [si_gridIdx_time gr (hJ k).1] at this
      have hnode := ssi_crowd_node (e₁.withNcp ncp) hν gr hmass hτ0.le hτ1.le 𝒜 hg hm hβ0 hβ8
        hca0 (min_le_left δ (1 / 2)) (A := A) (Kap := Kd) (D := Real.sqrt (K * H))
        (fun S j hb => hca _ S _ _ j hβ0 hβ8 hb) i J hH1' hJi
      refine (mul_le_mul_of_nonneg_left hnode (si_step_nonneg gr i)).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hxdef]
      ring
    calc ∑ i ∈ Finset.range jt, clockStep gr i * (e₁.withNcp ncp).cAvg hν gr 𝒜 (fun y ω =>
          FC (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω i else 1)
            (fun j => gKer (e₁.withNcp ncp).N (m + 1) g y (siteEmb j))
            (b₀ (clockTime gr i) + z))
        ≤ ∑ i ∈ Finset.range jt, ∑ k ∈ s, (if i < J k then 5 / ca ^ 2 else 0) * x i k :=
          Finset.sum_le_sum hi
      _ = ∑ k ∈ s, ∑ i ∈ Finset.range jt, (if i < J k then 5 / ca ^ 2 else 0) * x i k :=
          Finset.sum_comm
      _ ≤ ∑ k ∈ s, 5 / ca ^ 2 * ∑ i ∈ Finset.range (J k), x i k := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [ite_mul, zero_mul]
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
            mul_nonneg (by positivity) (hx0 i k)
          exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      _ = Γ := by rw [hΓ, Finset.mul_sum]
  have hint := intervalIntegral.integral_mono_on hZ0 hCi intervalIntegrable_const hz
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  set εH := stageExcess (toStageObs (e₁.withNcp ncp) gr K G₀).excess (topIndex T) T a₀ H
    with hεH
  have hεH0 : 0 ≤ εH := by
    rw [hεH]; unfold stageExcess; exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hkb : ∀ k ∈ s, ∑ i ∈ Finset.range (J k), x i k ≤
      Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) + η := by
    intro k hk
    have hk1 := (hkm k hk).1
    have hkT : k ≤ topIndex T := by have := (hkm k hk).2; omega
    have hA' := HA k hk ng gr hgr.1 (J k) (hJ k).1
    have hret : (e₁.withNcp ncp).retainExcess hν gr (boxScale K) G₀ k (J k) H ≤ εH := by
      have := le_stageExcess (Exc := (toStageObs (e₁.withNcp ncp) gr K G₀).excess)
        (ntop := topIndex T) (T := T) (H := H) hk1 hkT
      have e1 : (toStageObs (e₁.withNcp ncp) gr K G₀).excess k (min T (16 * ((k - a₀ : ℕ) : ℝ)))
          H = (e₁.withNcp ncp).retainExcess hν gr (boxScale K) G₀ k (J k) H := by
        simp only [toStageObs, hν, ↓reduceDIte, hJdef]
      rwa [e1] at this
    have hkN : (2 : ℝ) ^ k ≤ (e₁.withNcp ncp).N :=
      (pow_le_pow_right₀ (by norm_num) (by have := (hkm k hk).2; omega)).trans hm
    have hrest := ssi_rest (e₁.withNcp ncp) hmass hncp' hK hTK hKT hτ0 hτT hε0 hε hinc' hF' hF4
      h50' hKh ha₀ hk1 hCsi (hSI (e₁.withNcp ncp) k hkN) hcD
    calc ∑ i ∈ Finset.range (J k), x i k ≤ _ := hA'
      _ ≤ Cd * εH + Cd * (4 + Csi) * K ^ 4 * Real.exp (-(50 * h)) + η := by
        have := mul_le_mul_of_nonneg_left hrest hCd.le
        have := mul_le_mul_of_nonneg_left hret hCd.le
        linarith
  have hΓb : Γ ≤ 5 / ca ^ 2 * (s.card * (Cd * εH + Cd * (4 + Csi) * K ^ 4 *
      Real.exp (-(50 * h)) + η)) := by
    rw [hΓ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum hkb).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hnS : s.card ≤ m + 1 := by rw [hs, Nat.card_Icc]; omega
  have hfin := ssi_crowd_arith hZ0 hca0 hCd hCsi hK1 h50' hεH0 hlN hmK hnS hK8'
  rw [hrp, show h * (-5 : ℝ) = -(5 * h) by ring]
  calc _ ≤ Z * Γ := hint
    _ ≤ Z * (5 / ca ^ 2 * (s.card * (Cd * εH + Cd * (4 + Csi) * K ^ 4 *
        Real.exp (-(50 * h)) + η))) := mul_le_mul_of_nonneg_left hΓb hZ0
    _ ≤ _ := hfin

/-! ### The annulus bound (44.4) -/

set_option maxHeartbeats 1000000 in
-- The bound of (45.30) [eq:FL20] combines four integrands at every offset in one proof.
/-- (45.30) [eq:FL20] at the step data, by Lemma 43.6 ((43.22) [eq:FF2]) at every offset, with
the copy-count threshold `n₀` fixed before the cell choice `cc'`; the premises that read the law
are taken at `e.withCell cc'`. -/
private theorem ssi_ann' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {a ca σ₀ C₀ : ℝ} (hca0 : 0 < ca)
    (hσ₀ : 0 < σ₀) (hσC : σ₀ < C₀) :
    ∃ Ccw : ℝ, 0 < Ccw ∧ ∀ A Af ϑ : ℝ, A ≤ C₀ → 0 ≤ Af → 0 < ϑ → ϑ ≤ Real.exp (-1) →
    (∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N), 0 < β →
      β ≤ Real.log 2 / 8 → IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j) →
    ∀ c₁ : ℝ, 0 < c₁ → ∀ K : ℝ, 3 ≤ K → 50 ≤ Real.log (boxScale K) →
    Real.log ϑ⁻¹ ≤ Real.log (boxScale K) →
    (16 * c₁ * ((1 + σ₀⁻¹) ^ 3 * Ccw) + 1) * K ^ 8 ≤ boxScale K →
    50 * Real.log (boxScale K) ≤ K →
    Af * boxScale K ^ (-2 : ℝ) ≤ 1 / 2 → Af * boxScale K ^ (-2 : ℝ) ≤ ϑ →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
    ∀ a₀ : ℕ, 3 * K ≤ a₀ → ∀ (m : ℕ) (L₀ : ℝ), (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ e.N →
    ∀ Kap D Z : ℝ, 0 ≤ Kap * D → 0 ≤ Z → Z ≤ c₁ * K →
    ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧ ((e.withCell
        cc').withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy ((e.withCell cc').initial w) ∂(e.withCell cc').law ≤
        Real.exp K →
      ∀ ncp, n₀ ≤ ncp → ∀ hν : IsProbabilityMeasure ((e.withCell cc').withNcp ncp).shift,
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T →
      ∀ jt : ℕ, jt ≤ ng → ∀ b₀ : ℝ → ℝ, LipschitzWith (1 / 16 : ℝ).toNNReal b₀ →
      (∀ s z, 0 ≤ z → z ≤ Z → (a₀ : ℝ) + 2 * Real.log (boxScale K) ^ 3 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log (boxScale K) ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set (((e.withCell cc').withNcp ncp).GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × ((e.withCell cc').withNcp ncp).GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep ((e.withCell cc').withNcp ncp) hν gr 𝒜 jt m (boxScale K) D Z b₀ (stageG
          e.N L₀)
        let ann := X.brk fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h
          a σ₀ A Af X.εf
        0 ≤ ann ∧ 0 ≤ X.FF ∧ ann ≤ 3 * ((1 + σ₀⁻¹) ^ 3 * Ccw) / Real.log ϑ⁻¹ * X.FF +
          (1 + σ₀⁻¹) ^ 3 * Ccw * Real.sqrt (X.FF * X.Zavg) +
          X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A ϑ Kap
            X.D) +
          2 * Af * X.εf * Kap * X.D * X.FF + boxScale K ^ (-5 : ℝ) := by
  obtain ⟨Ccw, hCcw, HCW⟩ := clip_weak' hχ ca σ₀ C₀ hca0 hσ₀ hσC
  refine ⟨Ccw, hCcw, fun A Af ϑ hAC hAf hϑ hϑe hca c₁ hc₁ K hK h50 hℓh hK8 hKh hAf2 hAfϑ e hχe
    hM T κc q ε hKT hTK hτ0 hτT hε0 hε a₀ ha₀ m L₀ hmL hLN Kap D Z hKD hZ0 hZ => ?_⟩
  have hC30 : 0 < (1 + σ₀⁻¹) ^ 3 := by positivity
  have hP0 : 0 < (1 + σ₀⁻¹) ^ 3 * Ccw := by positivity
  have hBpos : 0 < boxScale K := Real.exp_pos _
  have hϑi : ϑ⁻¹ ≤ Real.exp (Real.log (boxScale K)) := by
    rw [← Real.exp_log (inv_pos.2 hϑ)]; exact Real.exp_le_exp.2 hℓh
  have hℓ1 : 1 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_log hϑ hϑe; rw [Real.log_exp] at this; linarith
  set h := Real.log (boxScale K) with hh
  set ℓ := Real.log ϑ⁻¹ with hℓ
  have hrp : ∀ y, boxScale K ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hh0 : 0 < h := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hK8' : K ^ 8 ≤ boxScale K := by
    have : 0 ≤ 16 * c₁ * ((1 + σ₀⁻¹) ^ 3 * Ccw) := by positivity
    exact le_trans (le_mul_of_one_le_left (by positivity) (by linarith)) hK8
  set η := Real.exp (-(5 * h)) / (2 * (1 + σ₀⁻¹) ^ 3 * (c₁ * K + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n₁, hn₁⟩ := HCW e hχe hM T (1 / 16) ϑ hT2 (by norm_num) hϑ hϑe hτ0 hτT η hη0
  refine ⟨max n₁ 1, fun cc' hmass hinc hF4 ncp hncp hν => ?_⟩
  obtain ⟨_, h₀, hh₀, H⟩ := hn₁ cc' hmass ncp (le_of_max_le_left hncp)
  set e₁ := e.withCell cc'
  refine ⟨h₀, hh₀, fun ng gr hgr jt hjt b₀ hb₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X ann
  have := hν
  have hncp' : 0 < (e₁.withNcp ncp).ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  obtain ⟨hinc', hF'⟩ := hinc ncp hncp'
  have hτ1 : e.τ < 1 := hτT.trans_lt (by rw [Real.exp_lt_one_iff]; linarith)
  have ht₀ : 0 ≤ clockTime gr jt := si_time_nonneg gr jt
  have ht₀T : clockTime gr jt ≤ T := hgr.2 ▸ si_time_mono gr hjt
  have hβ0 : 0 < 1 / h := by positivity
  have hl2 := Real.log_two_gt_d9
  have hβ8 : 1 / h ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hh0]; nlinarith
  have hβ4 : 1 / h ≤ Real.log 2 / 4 := by linarith
  have hψ := ssi_logLip hβ0 (by linarith [Real.log_two_lt_d9] : 1 / h ≤ 2)
  have hL0 : 0 < L₀ := lt_of_lt_of_le (by positivity) hmL
  have hg := stageG_density e.N hL0 hLN
  have hcg : clipG (e₁.withNcp ncp).N L₀ (Measure.dirac 0) = stageG e.N L₀ := by
    funext y
    unfold clipG
    rw [integral_dirac, sub_zero]
    rfl
  set ψ : ℝ → ℝ := fun v => 1 / h / 2 * Real.exp (-(1 / h * |v|)) with hψdef
  set FA : Matrix (Site (e₁.withNcp ncp).N) (Site (e₁.withNcp ncp).N) ℂ →
      (Site (e₁.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    fsAnnulus S G (1 / h) b h a σ₀ A Af (boxScale K ^ (-2 : ℝ)) with hFA
  set FC : Matrix (Site (e₁.withNcp ncp).N) (Site (e₁.withNcp ncp).N) ℂ →
      (Site (e₁.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    fsCrowd S G (1 / h) b h a A ϑ Kap D with hFC
  set FW : Matrix (Site (e₁.withNcp ncp).N) (Site (e₁.withNcp ncp).N) ℂ →
      (Site (e₁.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    wEnergy S fun i k => G i * profU ψ b
      ‖siteVec (e₁.withNcp ncp).N i - siteVec (e₁.withNcp ncp).N k‖ with hFW
  set FK : Matrix (Site (e₁.withNcp ncp).N) (Site (e₁.withNcp ncp).N) ℂ →
      (Site (e₁.withNcp ncp).N → ℝ) → ℝ → ℝ := fun S G b =>
    clipWeak S G (fun j => rowRadius S (1 / h) b j) ψ b ca σ₀ C₀ ϑ with hFK
  have hgood := fun s => ssi_good (e₁.withNcp ncp) gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8
  obtain ⟨hAb, hAi, hAn, -, hAI⟩ := ssi_node (e₁.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m
    (boxScale K) D hZ0 b₀ (stageG e.N L₀) FA fun s => (hgood s).2.2.2.1 h a σ₀ A Af _
  obtain ⟨hCb, hCi, -, -, hCI⟩ := ssi_node (e₁.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m
    (boxScale K) D hZ0 b₀ (stageG e.N L₀) FC fun s => (hgood s).2.2.1 h a A ϑ Kap D
  obtain ⟨hWb, hWi, hWn, hWe, hWI⟩ := ssi_node (e₁.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m
    (boxScale K) D hZ0 b₀ (stageG e.N L₀) FW fun s => (hgood s).1
  obtain ⟨-, -, -, hKe, hKI⟩ := ssi_node (e₁.withNcp ncp) hν gr hmass 𝒜 h𝒜 hjt m
    (boxScale K) D hZ0 b₀ (stageG e.N L₀) FK fun s => (hgood s).2.2.2.2 ca σ₀ C₀ ϑ
  obtain ⟨hZi, hZn, hZle⟩ := ssi_brZ (e₁.withNcp ncp) hν gr hmass hτ0.le hτ1.le 𝒜 h𝒜 hjt m
    (Bs := boxScale K) hh0 D hZ0 b₀ hg
  have hX1 : ann = X.brk (fun q z => FA (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX2 : X.FF = X.brk (fun q z => FW (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX3 : X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A ϑ
      Kap X.D) = X.brk (fun q z => FC (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX4 : X.εf = boxScale K ^ (-2 : ℝ) := rfl
  have hX5 : X.D = D := rfl
  rw [hX1, hX2, hX3, hX4, hX5]
  simp only [X]
  rw [hAb, hWb, hCb]
  set GG : ℝ × ℝ → Site (e₁.withNcp ncp).N → ℝ := fun y i =>
    gKer (e₁.withNcp ncp).N (m + 1) (stageG e.N L₀) y (siteEmb i)
    with hGG
  set annZ : ℝ → ℝ := fun z => (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
    FA (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hannZ
  set crZ : ℝ → ℝ := fun z => (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
    FC (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hcrZ
  set ffZ : ℝ → ℝ := fun z => (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
    FW (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hffZ
  set brZ : ℝ → ℝ := fun z => (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
    clipZ (e₁.withNcp ncp).N m (stageG e.N L₀) y ((e₁.withNcp ncp).nodeS ω k) ψ
      (b₀ (clockTime gr k) + z) ((2 : ℝ) ^ (b₀ (clockTime gr k) - 40 * h ^ 2))) jt
    with hbrZ
  set Zv := (moveStep (e₁.withNcp ncp) hν gr 𝒜 jt m (boxScale K) D Z b₀ (stageG e.N L₀)).Zavg
    with hZv
  set C3 := (1 + σ₀⁻¹) ^ 3 with hC3
  set c := 2 * Af * boxScale K ^ (-2 : ℝ) * Kap * D with hc
  refine ⟨intervalIntegral.integral_nonneg hZ0 fun z _ => hAn z, ?_⟩
  have hFF0 : 0 ≤ ∫ z in (0 : ℝ)..Z, ffZ z :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hWn z
  have hbr0 : 0 ≤ ∫ z in (0 : ℝ)..Z, brZ z :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hZn z
  have hZv0 : 0 ≤ Zv := hbr0.trans hZle
  refine ⟨hFF0, ?_⟩
  have hAf' : 0 ≤ Af * boxScale K ^ (-2 : ℝ) := mul_nonneg hAf (by positivity)
  have hc0 : 0 ≤ c := by
    rw [hc, show 2 * Af * boxScale K ^ (-2 : ℝ) * Kap * D =
      2 * (Af * boxScale K ^ (-2 : ℝ)) * (Kap * D) by ring]
    positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hinv : 1 / h ≤ ℓ⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le hℓ0 hℓh
  have hcoef : ℓ⁻¹ + 1 / h * (1 + 1 / 16) ≤ 3 * ℓ⁻¹ := by
    have : 0 ≤ ℓ⁻¹ := inv_nonneg.2 hℓ0.le
    linarith
  set Eb := C3 * Ccw * (8 * K ^ 4 * Real.exp (-(8 * h))) + C3 * η with hEb
  have hZEb : Z * Eb ≤ Real.exp (-(5 * h)) := by
    have hK8e : (16 * c₁ * (C3 * Ccw) + 1) * K ^ 8 ≤ Real.exp h := by
      rw [hh, Real.exp_log hBpos]; exact hK8
    exact ssi_Z_arith2 h50 hK1 hc₁ hZ hP0.le hC30 hK8e
  have hRad : ∀ z, ∀ (k : ℕ) (y : ℝ × ℝ) (ω : (e₁.withNcp ncp).GridΩ ng)
      (i : Site (e₁.withNcp ncp).N),
      0 < rowRadius ((e₁.withNcp ncp).nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i :=
    fun z k y ω i => by
    obtain ⟨κ, hκ, -⟩ := ssi_logb_R ((e₁.withNcp ncp).nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i
    rw [hκ]; positivity
  have hϑ0 : 0 ≤ ϑ⁻¹ := inv_nonneg.2 hϑ.le
  have key : ∀ l : ℝ, 0 < l → ∫ z in (0 : ℝ)..Z, annZ z ≤
      ((∫ z in (0 : ℝ)..Z, crZ z) + (c + 3 * (C3 * Ccw) * ℓ⁻¹) * (∫ z in (0 : ℝ)..Z, ffZ z) +
        Real.exp (-(5 * h))) +
      C3 * Ccw * ((l * (∫ z in (0 : ℝ)..Z, ffZ z) + Zv / l) / 2) := by
    intro l hl
    set K1 := c + 3 * (C3 * Ccw) * ℓ⁻¹ + C3 * Ccw * l / 2 with hK1d
    set K2 := C3 * Ccw / (2 * l) with hK2d
    have hK20 : 0 ≤ K2 := by positivity
    have hpt : ∀ z ∈ Set.Icc 0 Z, annZ z ≤ crZ z + K1 * ffZ z + K2 * brZ z + Eb := by
      rintro z ⟨hz0, hzZ⟩
      have s1 : annZ z ≤ crZ z + c * ffZ z + C3 * (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
          FK (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1) (GG y)
            (b₀ (clockTime gr k) + z)) jt := by
        refine ssi_cInt_split (e₁.withNcp ncp) hν gr hmass 𝒜 h𝒜 jt _ _ _ _ c C3
          (fun k hk => ⟨hAI z ⟨hz0, hzZ⟩ k
          (hk.le.trans hjt), hCI z ⟨hz0, hzZ⟩ k (hk.le.trans hjt), hWI z ⟨hz0, hzZ⟩ k
          (hk.le.trans hjt), hKI z ⟨hz0, hzZ⟩ k (hk.le.trans hjt)⟩) fun k _ y ω => ?_
        have hS := si_gS_unitary (e₁.withNcp ncp) hτ0.le hτ1.le ω k
        have := ssi_ann_split (S := if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1) hS.2
          (G := GG y) (fun i => (si_G_bound hg (m + 1) y (siteEmb i)).1) (β := 1 / h)
          (b := b₀ (clockTime gr k) + z) (h := h) (a := a) (σ₀ := σ₀) (A := A) (Af := Af)
          (εf := boxScale K ^ (-2 : ℝ)) (ϑ := ϑ) (Kap := Kap) (D := D) (ca := ca) (C₀ := C₀)
          hβ0 hβ8 hσ₀ hAC hAf' hAf2 hAfϑ hKD (fun j hb => hca _ _ _ _ j hβ0 hβ8 hb)
        rw [ssi_E_wEnergy] at this
        exact this
      have s2 := hKe z
      obtain ⟨hD0, hD4, -, hEle, hI, heK⟩ := ssi_errs (e₁.withNcp ncp) hmass hncp' hK hTK hKT hτ0
        hτT hε0 hε
        hinc' hF' hF4 h50 hK8' hKh ht₀ ht₀T ha₀ (b := fun s => b₀ s + z) (hwin 0 z hz0 hzZ).1
      rw [hrp] at hEle hI heK
      have hΔ := ssi_clipDelta_le (β := 1 / h) (h := h) (z := z) (t₀ := clockTime gr jt) (m := m)
        (c := b₀) hβ0 (by field_simp) (by linarith) hz0 fun s _ => (hwin s z hz0 hzZ).2
      have heT : Real.exp (-T) ≤ Real.exp (h * -50) :=
        (Real.exp_le_exp.2 (by linarith)).trans heK
      have herr := ssi_err8 h50 hK1 hI hΔ heT hD0 hD4 hEle hϑ0 hϑi
      have HC := H ng gr hgr jt hjt m L₀ (Measure.dirac 0) inferInstance hmL hLN (1 / h)
        (fun s => b₀ s + z) ψ (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) hβ0 hβ4 hψ
        (ssi_lip_add hb₀ z) (fun s => by positivity)
        (fun k y ω i => rowRadius ((e₁.withNcp ncp).nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i)
        (hRad z) 𝒜 h𝒜
      dsimp only at HC
      rw [hcg] at HC
      have s3 : (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FK ((e₁.withNcp ncp).nodeS ω k) (GG y)
          (b₀ (clockTime gr k) + z)) jt ≤ Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) *
            (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FW ((e₁.withNcp ncp).nodeS ω k) (GG y)
              (b₀ (clockTime gr k) + z)) jt +
            Real.sqrt ((e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FW ((e₁.withNcp ncp).nodeS ω k)
              (GG y) (b₀ (clockTime gr k) + z)) jt * brZ z) +
            (e₁.withNcp ncp).initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                (((e₁.withNcp ncp).N : ℝ) ^ 2)⁻¹ * (e₁.withNcp ncp).mean (e₁.withNcp ncp).feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s)) + η := HC
      have hW' : ffZ z = (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
          FW ((e₁.withNcp ncp).nodeS ω k) (GG y) (b₀ (clockTime gr k) + z)) jt := hWe z
      rw [← hW'] at s3
      replace s3 : (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω => FK ((e₁.withNcp ncp).nodeS ω k)
          (GG y) (b₀ (clockTime gr k) + z)) jt ≤ Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) * ffZ z +
            Real.sqrt (ffZ z * brZ z) + ((e₁.withNcp ncp).initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                (((e₁.withNcp ncp).N : ℝ) ^ 2)⁻¹ * (e₁.withNcp ncp).mean (e₁.withNcp ncp).feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s))) + η := by
        refine s3.trans_eq ?_
        ring
      have s4 := ssi_amgm (hWn z) (hZn z) hl
      have t2 : Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) * ffZ z + Real.sqrt (ffZ z * brZ z) +
          ((e₁.withNcp ncp).initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                (((e₁.withNcp ncp).N : ℝ) ^ 2)⁻¹ * (e₁.withNcp ncp).mean (e₁.withNcp ncp).feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, (e₁.withNcp ncp).energy s))) ≤
          Ccw * (3 * ℓ⁻¹ * ffZ z + (l * ffZ z + brZ z / l) / 2 +
            8 * K ^ 4 * Real.exp (-(8 * h))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hcoef (hWn z)) s4) herr) hCcw.le
      calc annZ z ≤ crZ z + c * ffZ z + C3 * (e₁.withNcp ncp).cInt hν gr 𝒜 (fun k y ω =>
            FK (if ∀ x, 0 ≤ ω.1.2 x then (e₁.withNcp ncp).nodeS ω k else 1) (GG y)
              (b₀ (clockTime gr k) + z)) jt := s1
        _ ≤ crZ z + c * ffZ z + C3 * (Ccw * (3 * ℓ⁻¹ * ffZ z + (l * ffZ z + brZ z / l) / 2 +
            8 * K ^ 4 * Real.exp (-(8 * h))) + η) := by
          rw [s2]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (s3.trans (add_le_add t2 le_rfl))
            hC30.le)
        _ = crZ z + K1 * ffZ z + K2 * brZ z + Eb := by
          rw [hK1d, hK2d, hEb]
          field_simp
          ring
    have hint := intervalIntegral.integral_mono_on hZ0 hAi
      (((hCi.add (hWi.const_mul K1)).add (hZi.const_mul K2)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add ((hCi.add (hWi.const_mul K1)).add (hZi.const_mul K2))
      intervalIntegrable_const, intervalIntegral.integral_add (hCi.add (hWi.const_mul K1))
      (hZi.const_mul K2), intervalIntegral.integral_add hCi (hWi.const_mul K1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc ∫ z in (0 : ℝ)..Z, annZ z
        ≤ (∫ z in (0 : ℝ)..Z, crZ z) + K1 * (∫ z in (0 : ℝ)..Z, ffZ z) +
          K2 * (∫ z in (0 : ℝ)..Z, brZ z) + Z * Eb := hint
      _ ≤ (∫ z in (0 : ℝ)..Z, crZ z) + K1 * (∫ z in (0 : ℝ)..Z, ffZ z) + K2 * Zv +
          Real.exp (-(5 * h)) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hZle hK20)) hZEb
      _ = _ := by
          rw [hK1d, hK2d]
          field_simp
          ring
  have hopt := ssi_opt hP0.le hFF0 hZv0 key
  rw [hrp, show h * (-5 : ℝ) = -(5 * h) by ring]
  refine hopt.trans (le_of_eq ?_)
  ring

/-! ### Assembly -/

set_option maxHeartbeats 1000000 in
-- The assembly instantiates the three bounds at common constants in one proof.
/-- §45.2.7 assembled from (44.3) [eq:FS3], (45.29) [eq:FL21] and (45.30) [eq:FL20] at the step
data, with the copy-count threshold `n₀` fixed before the cell choice `cc'`. -/
private theorem ssi_main' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CH Cβ : ℝ, 0 < CH ∧ 0 < Cβ ∧ ∀ Cpad : ℝ, 0 < Cpad →
    ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ, (∀ a A δ, 0 < Kap a A δ) ∧
    (∀ a σ₀ A, 0 < Csq a σ₀ A) ∧
    ∀ a σ₀ A Af δ ϑ : ℝ, 0 < a → a < 1 → 0 < σ₀ → 1 ≤ A → 0 < Af → 0 < δ → 0 < ϑ →
      ϑ ≤ Real.exp (-1) →
    ∀ Cw U Hfin : ℝ, 0 < Cw → 0 < U → 0 < Hfin → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      1 + Real.log e.N ≤ K ^ 2 → 0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
    ∀ a₀ : ℕ, startIndex K ≤ a₀ → ∀ H : ℝ, Hfin ≤ H → H ≤ 2 * Cpad * K →
    ∀ m : ℕ, m ≤ topIndex T → boxScale K ^ G₀ * 2 ^ m ≤ e.N →
    ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧ ((e.withCell
        cc').withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy ((e.withCell cc').initial w) ∂(e.withCell cc').law ≤
        Real.exp K →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      let Bs := boxScale K
      let h := Real.log Bs
      let D := Real.sqrt (K * H)
      let Z := U * D
      let W := Cw * U * D * (1 + max 0 (Real.log (K / H)))
      let g := stageG e.N (Bs ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ((a₀ + stageWidth Cw U K H : ℕ) : ℝ) + clockTime gr jt / 16 ≤ m →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng), MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      ∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ W - 2 * Z →
        let X := moveStep e' hν gr 𝒜 jt m Bs D Z
          (moveCurve a₀ h (1 / 16) (u₀ + Z) (clockTime gr jt)) g
        let εH := stageExcess (toStageObs e' gr K G₀).excess (topIndex T) T a₀ H
        let crowd := fun δ' : ℝ => X.brk fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta
          (X.b₀ q.1.2 + z) X.h a A δ' (Kap a A δ') X.D
        let ann := X.brk fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h
          a σ₀ A Af X.εf
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤ CH * X.FF + Bs ^ (-5 : ℝ) ∧
        crowd δ ≤ Ccr a A δ * (Z * (1 + Real.log e.N) * εH + Z * Bs ^ (-5 : ℝ)) ∧
        0 ≤ ann ∧
        ann ≤ (Cann a σ₀ A / Real.log ϑ⁻¹ + Cβ * X.beta) * X.FF +
          Csq a σ₀ A * Real.sqrt (X.FF * X.Zavg) + crowd ϑ +
          2 * Af * X.εf * Kap a A ϑ * X.D * X.FF + Bs ^ (-5 : ℝ) := by
  obtain ⟨CH, c₀L, hCH, hc₀L, HL⟩ := ssi_loss' hχ
  refine ⟨CH, 1, hCH, one_pos, fun Cpad hCpad G₀ hG₀ => ?_⟩
  have hCP : 0 < 2 * Cpad := by positivity
  obtain ⟨ca, hcadef⟩ : ∃ ca : ℝ → ℝ, ca = fun a => ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 *
      (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16)) := ⟨_, rfl⟩
  have hca0 : ∀ a, 0 < a → 0 < ca a := fun a ha => by rw [hcadef]; positivity
  have hcl : ∀ A σ₀ : ℝ, σ₀ < max A σ₀ + 1 := fun A σ₀ => by linarith [le_max_right A σ₀]
  obtain ⟨Kap, hKapdef⟩ : ∃ Kap : ℝ → ℝ → ℝ → ℝ, Kap = fun _ A δ => if h : 1 ≤ A ∧ 0 < δ then
      Classical.choose (ssi_crowd' hχ A δ (2 * Cpad) h.1 h.2 hCP) else 1 := ⟨_, rfl⟩
  obtain ⟨Ccr, hCcrdef⟩ : ∃ Ccr : ℝ → ℝ → ℝ → ℝ, Ccr = fun a A δ =>
      if h : 1 ≤ A ∧ 0 < δ then 2 * (5 / ca a ^ 2) * Classical.choose (Classical.choose_spec
        (ssi_crowd' hχ A δ (2 * Cpad) h.1 h.2 hCP)) + 1 else 1 := ⟨_, rfl⟩
  obtain ⟨Csq, hCsqdef⟩ : ∃ Csq : ℝ → ℝ → ℝ → ℝ, Csq = fun a σ₀ A =>
      if h : 0 < a ∧ 0 < σ₀ then (1 + σ₀⁻¹) ^ 3 *
        Classical.choose (ssi_ann' hχ (a := a) (hca0 a h.1) h.2 (hcl A σ₀)) else 1 := ⟨_, rfl⟩
  obtain ⟨Cann, hCanndef⟩ : ∃ Cann : ℝ → ℝ → ℝ → ℝ, Cann = fun a σ₀ A => 3 * Csq a σ₀ A :=
    ⟨_, rfl⟩
  refine ⟨Kap, Ccr, Cann, Csq, fun a A δ => ?_, fun a σ₀ A => ?_,
    fun a σ₀ A Af δ ϑ ha ha1 hσ₀ hA hAf hδ hϑ hϑe Cw U Hfin hCw hU hHfin => ?_⟩
  · rw [hKapdef]
    dsimp only
    split_ifs with h
    · exact (Classical.choose_spec (ssi_crowd' hχ A δ (2 * Cpad) h.1 h.2 hCP)).choose_spec.1
    · exact one_pos
  · rw [hCsqdef]
    dsimp only
    split_ifs with h
    · have := (Classical.choose_spec (ssi_ann' hχ (a := a) (hca0 a h.1) h.2 (hcl A σ₀))).1
      have : 0 < σ₀ := h.2
      positivity
    · exact one_pos
  have hca : ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N),
      0 < β → β ≤ Real.log 2 / 8 → IsBroad S β b a j →
      ca a ≤ rowQR (scatW S) (rowRadius S β b j) j := fun N _ S β b j hβ hβ8 hb => by
    rw [hcadef]; exact (broad_annulus S hβ hβ8 ha ha1 hb).2
  have hKap0 : ∀ A' δ', 0 < Kap a A' δ' := fun A' δ' => by
    rw [hKapdef]
    dsimp only
    split_ifs with h
    · exact (Classical.choose_spec (ssi_crowd' hχ A' δ' (2 * Cpad) h.1 h.2 hCP)).choose_spec.1
    · exact one_pos
  have eK : Kap a A δ = Classical.choose (ssi_crowd' hχ A δ (2 * Cpad) hA hδ hCP) := by
    rw [hKapdef]; exact dite_eq_left ⟨hA, hδ⟩
  have eC : Ccr a A δ = 2 * (5 / ca a ^ 2) * Classical.choose (Classical.choose_spec
      (ssi_crowd' hχ A δ (2 * Cpad) hA hδ hCP)) + 1 := by rw [hCcrdef]; exact dite_eq_left ⟨hA, hδ⟩
  have hspec := Classical.choose_spec (Classical.choose_spec
    (ssi_crowd' hχ A δ (2 * Cpad) hA hδ hCP))
  generalize Classical.choose (Classical.choose_spec
    (ssi_crowd' hχ A δ (2 * Cpad) hA hδ hCP)) = Cc at hspec eC
  rw [← eK] at hspec
  obtain ⟨-, -, hcr⟩ := hspec
  obtain ⟨K₁, hK₁⟩ := hcr G₀ hG₀
  obtain ⟨c₀C, rC, hc₀C, hrC, HC⟩ := hK₁ a (ca a) (hca0 a ha) hca Hfin hHfin
  have eS : Csq a σ₀ A = (1 + σ₀⁻¹) ^ 3 *
      Classical.choose (ssi_ann' hχ (a := a) (hca0 a ha) hσ₀ (hcl A σ₀)) := by
    rw [hCsqdef]; exact dite_eq_left ⟨ha, hσ₀⟩
  have eA : Cann a σ₀ A = 3 * Csq a σ₀ A := by rw [hCanndef]
  obtain ⟨hCcw0, HA⟩ := Classical.choose_spec (ssi_ann' hχ (a := a) (hca0 a ha) hσ₀ (hcl A σ₀))
  generalize Classical.choose (ssi_ann' hχ (a := a) (hca0 a ha) hσ₀ (hcl A σ₀)) = Ccw
    at hCcw0 HA eS
  have HA' := HA A Af ϑ (by linarith [le_max_left A σ₀]) hAf.le hϑ hϑe hca
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = U * Real.sqrt (2 * Cpad) + 1 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hcA : 0 ≤ 16 * c₁ * ((1 + σ₀⁻¹) ^ 3 * Ccw) + 1 := by positivity
  obtain ⟨Kl, hKl⟩ := ssi_large (c₀L * (1 + c₁) + c₀C + (16 * c₁ * ((1 + σ₀⁻¹) ^ 3 * Ccw) + 1))
    (3 * G₀ + 150 + |Real.log ϑ⁻¹| + Af + Af / ϑ) (min rC 1) (by positivity)
    (lt_min hrC one_pos)
  refine ⟨max Kl K₁, fun K hK e hχe hM T κc q ε hKT hTK _ hτ0 hτT _ hε0 hε a₀
    ha₀ H hH1 hH2 m hmT hmN => ?_⟩
  obtain ⟨hK3, hqK, hcK, hrK⟩ := hKl K (le_of_max_le_left hK)
  obtain ⟨h50, h3G, hℓh, h100, h50K, hrCK, hAf2, hAfϑ⟩ :=
    ssi_K_facts hG₀ hAf hϑ hK3 hqK hrK
  obtain ⟨hK8L, hK8C, hK8A⟩ := ssi_K8 (by positivity) hc₀C.le hcA hcK
  have hK0 : 0 < K := by linarith
  have ha₀3 : 3 * K ≤ a₀ := (Nat.le_ceil (3 * K)).trans (by exact_mod_cast ha₀)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = boxScale K ^ G₀ * 2 ^ m := ⟨_, rfl⟩
  rw [← hL₀] at hmN
  have hmL : (2 : ℝ) ^ m ≤ L₀ := by
    rw [hL₀]
    exact le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (Real.one_le_exp (by positivity)) (by linarith))
  have hm : (2 : ℝ) ^ m ≤ e.N := hmL.trans hmN
  have hg := stageG_density e.N (lt_of_lt_of_le (by positivity) hmL) hmN
  obtain ⟨hZ0, hZK⟩ := ssi_Z_facts hK0 hU hCpad hH2
  rw [← hc₁] at hZK
  have hKD : 0 ≤ Kap a A ϑ * Real.sqrt (K * H) := mul_nonneg (hKap0 A ϑ).le (Real.sqrt_nonneg _)
  obtain ⟨nL, HLn⟩ := HL c₁ hc₁0 K hK3 h50 hK8L h50K e hχe hM T κc q ε hKT hTK hτ0 hτT
    hε0 hε a₀ ha₀3 m hm 64 L₀ (stageG e.N L₀) hg (Real.sqrt (K * H))
    (U * Real.sqrt (K * H)) hZ0 hZK
  obtain ⟨nC, HCn⟩ := HC K (le_of_max_le_right hK) hK3 h3G hK8C hrCK h100 e hχe hM T κc q
    ε hKT hTK hτ0 hτT hε0 hε a₀ ha₀3 H hH1 hH2 m hmT hm 64 L₀ (stageG e.N L₀) hg
    (U * Real.sqrt (K * H)) hZ0
  obtain ⟨nA, HAn⟩ := HA' c₁ hc₁0 K hK3 h50 hℓh hK8A h50K hAf2 hAfϑ e hχe hM T κc q ε hKT
    hTK hτ0 hτT hε0 hε a₀ ha₀3 m L₀ hmL hmN (Kap a A ϑ) (Real.sqrt (K * H))
    (U * Real.sqrt (K * H)) hKD hZ0 hZK
  refine ⟨max nL (max nC nA), fun cc' hmass hinc hF4 ncp hncp => ?_⟩
  obtain ⟨hν, h₁, hh₁, HL2⟩ := HLn cc' hmass hinc hF4 ncp (le_of_max_le_left hncp)
  obtain ⟨h₂, hh₂, HC2⟩ := HCn cc' hmass hinc hF4 ncp
    ((le_max_left _ _).trans (le_of_max_le_right hncp)) hν
  obtain ⟨h₃, hh₃, HA2⟩ := HAn cc' hmass hinc hF4 ncp
    ((le_max_right _ _).trans (le_of_max_le_right hncp)) hν
  intro e' Bs h D Z W g
  refine ⟨hν, min h₁ (min h₂ h₃), lt_min hh₁ (lt_min hh₂ hh₃),
    fun ng gr hgr jt hjt hwin 𝒜 h𝒜 u₀ hu₀ hu₀W => ?_⟩
  obtain ⟨hwL, hwC⟩ := ssi_window (si_time_nonneg gr jt) hu₀ hZ0 hu₀W
    (ssi_sw Cw U K H) hwin
  have hlip := ssi_curve_lip a₀ (Real.log (boxScale K)) (u₀ + U * Real.sqrt (K * H))
    (clockTime gr jt)
  have L := HL2 ng gr (gridFits_mono hgr.1 (min_le_left _ _)) jt hjt _ hlip hwL 𝒜 h𝒜
  have Cr := HC2 ng gr ⟨gridFits_mono hgr.1 ((min_le_right _ _).trans (min_le_left _ _)), hgr.2⟩
    jt hjt _ hwC 𝒜 h𝒜
  have An := HA2 ng gr (gridFits_mono hgr.1 ((min_le_right _ _).trans (min_le_right _ _))) jt hjt _
    hlip hwL 𝒜 h𝒜
  have hβ : (0 : ℝ) ≤ 1 / Real.log (boxScale K) := div_nonneg zero_le_one (by linarith)
  subst hL₀
  intro X εH crowd ann
  refine ⟨L, ?_, An.1, ?_⟩
  · rw [eC]; exact Cr
  · rw [eA, eS]
    exact ssi_fin_ann An.2.2 hβ An.2.1

/-- `spatial_inputs` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem spatial_inputs' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ CH Cβ : ℝ, 0 < CH ∧ 0 < Cβ ∧ ∀ Cpad : ℝ, 0 < Cpad →
    ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ, (∀ a A δ, 0 < Kap a A δ) ∧
    (∀ a σ₀ A, 0 < Csq a σ₀ A) ∧
    ∀ a σ₀ A Af δ ϑ : ℝ, 0 < a → a < 1 → 0 < σ₀ → 1 ≤ A → 0 < Af → 0 < δ → 0 < ϑ →
      ϑ ≤ Real.exp (-1) →
    ∀ Cw U Hfin : ℝ, 0 < Cw → 0 < U → 0 < Hfin → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      1 + Real.log e.N ≤ K ^ 2 → 0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
    ∀ a₀ : ℕ, startIndex K ≤ a₀ → ∀ H : ℝ, Hfin ≤ H → H ≤ 2 * Cpad * K →
    ∀ m : ℕ, m ≤ topIndex T → boxScale K ^ G₀ * 2 ^ m ≤ e.N →
    ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧ ((e.withCell
        cc').withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy ((e.withCell cc').initial w) ∂(e.withCell cc').law ≤
        Real.exp K →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      let Bs := boxScale K
      let h := Real.log Bs
      let D := Real.sqrt (K * H)
      let Z := U * D
      let W := Cw * U * D * (1 + max 0 (Real.log (K / H)))
      let g := stageG e.N (Bs ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ((a₀ + stageWidth Cw U K H : ℕ) : ℝ) + clockTime gr jt / 16 ≤ m →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng), MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      ∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ W - 2 * Z →
        let X := moveStep e' hν gr 𝒜 jt m Bs D Z
          (moveCurve a₀ h (1 / 16) (u₀ + Z) (clockTime gr jt)) g
        let εH := stageExcess (toStageObs e' gr K G₀).excess (topIndex T) T a₀ H
        let crowd := fun δ' : ℝ => X.brk fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta
          (X.b₀ q.1.2 + z) X.h a A δ' (Kap a A δ') X.D
        let ann := X.brk fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h
          a σ₀ A Af X.εf
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤ CH * X.FF + Bs ^ (-5 : ℝ) ∧
        crowd δ ≤ Ccr a A δ * (Z * (1 + Real.log e.N) * εH + Z * Bs ^ (-5 : ℝ)) ∧
        0 ≤ ann ∧
        ann ≤ (Cann a σ₀ A / Real.log ϑ⁻¹ + Cβ * X.beta) * X.FF +
          Csq a σ₀ A * Real.sqrt (X.FF * X.Zavg) + crowd ϑ +
          2 * Af * X.εf * Kap a A ϑ * X.D * X.FF + Bs ^ (-5 : ℝ) :=
  ssi_main' hχ

end SsiPrime

end Anderson2D.Variation
