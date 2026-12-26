module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.ClipWeak
public import AndersonEdge.Removal.Recursion
public import AndersonEdge.Removal.SpatialRows
public import Anderson2D.Profiles.SpatialStepInputs

/-!
# The inputs of the spatial lower bound

The annulus of §56.3 and the joint statement of the three inputs.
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
private theorem sai_S_node (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m : ℕ) (Bs D Z : ℝ)
    (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (ω : e.GridΩ ng) {k : ℕ} (hk : k ≤ ng) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (ω, clockTime gr k) =
      (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) := by
  change (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω (gridIdx gr (clockTime gr k)) else 1) = _
  rw [si_gridIdx_time gr hk]

/-- The guarded node state is the node state almost surely. -/
private theorem sai_guard [e.IsRegular] (k : ℕ) :
    ∀ᵐ ω ∂e.gridLaw hν gr,
      (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) =
        e.nodeS ω k := by
  filter_upwards [spatialInputs_guard_ae e hν gr] with ω hω
  simp only [hω, implies_true, ite_true]

/-- Grid integrals over the first `j` nodes agree when the integrands agree almost surely at
those nodes. -/
private theorem sai_cInt_congr (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    (H H' : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ)
    (h : ∀ k < j, ∀ y, ∀ᵐ ω ∂e.gridLaw hν gr, H k y ω = H' k y ω) :
    e.cInt hν gr 𝒜 H j = e.cInt hν gr 𝒜 H' j := by
  unfold Removal.cInt
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [spatialInputs_cAvg_congr e hν gr 𝒜 (H k) (H' k) (h k (Finset.mem_range.1 hk))]

/-- The bracket of the step data as the offset integral of the grid integral, for integrands
measurable and bounded on every time slice. -/
private theorem sai_brk [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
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
private theorem sai_cInt_nonneg (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    (H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ) (h : ∀ k < j, ∀ y ω, 0 ≤ H k y ω) :
    0 ≤ e.cInt hν gr 𝒜 H j := by
  unfold Removal.cInt Removal.cAvg
  refine Finset.sum_nonneg fun k hk => mul_nonneg (si_step_nonneg gr k)
    (mul_nonneg (by positivity) (integral_nonneg fun y => integral_nonneg fun ω => ?_))
  exact Set.indicator_nonneg (fun ω _ => h k (Finset.mem_range.1 hk) y ω) ω

/-- The bracket of an integrand `F(S, G, b₀(s) + z)` of the step data as the offset integral
of the grid integrals at the guarded node states, which agree with those at the node states. -/
private theorem sai_node [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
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
  obtain ⟨h1, h2, h3⟩ := sai_brk e hν gr 𝒜 h𝒜 jt m Bs D hZ b₀ g
    (fun q z => F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1)
      ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).G q.2) (b₀ q.1.2 + z)) hΦ
  have hc : ∀ z, e.cInt hν gr 𝒜 (fun k y ω =>
      F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (ω, clockTime gr k))
        ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).G y) (b₀ (clockTime gr k) + z)) jt =
      e.cInt hν gr 𝒜 (fun k y ω =>
        F (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1)
          (fun i => gKer e.N (m + 1) g y (siteEmb i)) (b₀ (clockTime gr k) + z)) jt :=
    fun z => sai_cInt_congr e hν gr 𝒜 jt _ _ fun k hk y => ae_of_all _ fun ω => by
      rw [sai_S_node e hν gr 𝒜 jt m Bs D Z b₀ g ω (hk.le.trans hjt)]; rfl
  refine ⟨h1.trans (intervalIntegral.integral_congr fun z _ => hc z), h2.congr fun z _ => hc z,
    fun z => sai_cInt_nonneg e hν gr 𝒜 jt _ fun k hk y ω => ?_,
    fun z => sai_cInt_congr e hν gr 𝒜 jt _ _ fun k _ y => ?_, fun z hz k hk => ?_⟩
  · have := ((hF (clockTime gr k)).2.choose_spec ((ω, y), z)).1
    rwa [si_gridIdx_time gr (hk.le.trans hjt)] at this
  · filter_upwards [sai_guard e hν gr k] with ω hω
    rw [hω]
  · refine ((h3 (clockTime gr k)).1 z hz).congr (ae_of_all _ fun p => ?_)
    change F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, clockTime gr k)) _ _ = _
    rw [sai_S_node e hν gr 𝒜 jt m Bs D Z b₀ g p.1 hk]; rfl

/-- The energy, the crowded mass, the annulus mass and the weak-link sum of (55.3) [eq:C13] on a
time slice of the step data are measurable and bounded. -/
private theorem sai_good [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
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
    (∀ h a A δ Kap D, Good (fun p => fsCrowd (S p) (G p) β (b₀ s + p.2) h a A δ Kap D)) ∧
    (∀ h a σ₀ A Af εf, Good (fun p => fsAnnulus (S p) (G p) β (b₀ s + p.2) h a σ₀ A Af εf)) ∧
    (∀ c cl C₀ ϑ, Good (fun p => clipWeak (S p) (G p)
      (fun j => rowRadius (S p) β (b₀ s + p.2) j) ψ (b₀ s + p.2) c cl C₀ ϑ)) := by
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
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A grid integral of `H ≤ H₁ + c H₂ + d H₃` with integrable slices is at most the same
combination of grid integrals. -/
private theorem sai_cInt_split [e.IsRegular] (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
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
  unfold Removal.cInt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  obtain ⟨i0, i1, i2, i3⟩ := hI k hk'
  have l1 := (spatialInputs_cAvg_lin e hν gr 𝒜 h𝒜 (H k)
    (fun y ω => H₁ k y ω + c * H₂ k y ω + d * H₃ k y ω) i0
    ((i1.add (i2.const_mul c)).add (i3.const_mul d))).2 (hle k hk')
  have l2 := (spatialInputs_cAvg_lin e hν gr 𝒜 h𝒜 (fun y ω => H₁ k y ω + c * H₂ k y ω)
    (fun y ω => d * H₃ k y ω) (i1.add (i2.const_mul c)) (i3.const_mul d)).1
  have l3 := (spatialInputs_cAvg_lin e hν gr 𝒜 h𝒜 (H₁ k) (fun y ω => c * H₂ k y ω) i1
    (i2.const_mul c)).1
  rw [l2, l3, spatialInputs_cAvg_smul, spatialInputs_cAvg_smul] at l1
  calc clockStep gr k * e.cAvg hν gr 𝒜 (H k)
      ≤ clockStep gr k * (e.cAvg hν gr 𝒜 (H₁ k) + c * e.cAvg hν gr 𝒜 (H₂ k) +
        d * e.cAvg hν gr 𝒜 (H₃ k)) := mul_le_mul_of_nonneg_left l1 (si_step_nonneg gr k)
    _ = _ := by ring

end Step

/-! ### Row facts -/

section Rows

variable {N : ℕ} [NeZero N]

/-- `Q(r) ≥ 0`. -/
private theorem sai_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  (si_Q_bd hβ b r).1

/-- `W_{ji} ≤ 2 h_{ji} α_j α_i` when `h_{ji} ≤ 1/2`, for a symmetric matrix. -/
private theorem sai_W_le_h {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S) {j i : Site N}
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
private theorem sai_exp_abs (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos h]; linarith [Real.exp_pos x]

/-- `Q(R) ≤ (1 + σ₀⁻¹)³ Q(r)` for `σ₀ R ≤ r`, `R > 0`, `0 < β ≤ log 2/8`. -/
private theorem sai_Q_ratio {β b R r σ₀ : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8)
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
          refine mul_le_mul_of_nonneg_left ((sai_exp_abs _).trans (le_of_eq ?_))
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

/-- `E_i ≥ 0`. -/
private theorem sai_E_nonneg (S : Matrix (Site N) (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ)
    (i : Site N) : 0 ≤ fsE S β b i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (si_P_nonneg S i k) (sai_Q_nonneg hβ b _)

/-- The annulus integrand of §56.3 [sub:decay-3] split: crowded rows by the crowded
mass at `δ = ϑ`, targets with `q_i(R_j) ≥ ϑ` on the other rows by the floor `2A_fε_f K_{ap} D`,
and the remaining targets by the weak-link sum of (55.3) [eq:C13] at the annulus
`[σ₀R_j, C₀R_j]`, with `Q(R_j) ≤ (1 + σ₀⁻¹)³ Q(r_{ji})` there. -/
private theorem sai_ann_split {S : Matrix (Site N) (Site N) ℂ} (hT : Sᵀ = S)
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
  have hEj := sai_E_nonneg S hβ0 b j
  have hclip0 : ∀ i, 0 ≤ (if ca ≤ rowQR (scatW S) R j ∧ σ₀ * R ≤ ‖siteVec N i - siteVec N j‖ ∧
      ‖siteVec N i - siteVec N j‖ ≤ C₀ * R ∧ rowQR (scatW S) R i ≤ ϑ ∧
      wH (scatW S) i j ≤ ϑ then G j * scatW S j i *
        profU (fun v => β / 2 * Real.exp (-(β * |v|))) b ‖siteVec N i - siteVec N j‖ else 0) := by
    intro i
    split_ifs
    · rw [si_profU]
      exact mul_nonneg (mul_nonneg (hG j) (si_W_nonneg S j i)) (sai_Q_nonneg hβ0 b _)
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
  have hGQ : 0 ≤ G j * fsQ β b R := mul_nonneg (hG j) (sai_Q_nonneg hβ0 b R)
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
          refine (sai_W_le_h hT (hi.1.2.2.trans hAf2)).trans ?_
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
      have hq := sai_Q_ratio (b := b) hβ hβ8 hR0 hσ₀ hi.1.1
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
private theorem sai_logb_R (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (i : Site N) :
    ∃ κ : ℤ, rowRadius S β b i = (2 : ℝ) ^ κ ∧ Real.logb 2 (rowRadius S β b i) = κ := by
  refine ⟨sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b i}, rfl, ?_⟩
  unfold rowRadius
  rw [← Real.rpow_intCast, Real.logb_rpow two_pos (by norm_num)]

/-- `Σ_j G_j α_j E_j = Σ_{jk} W_{jk} G_j Q(r_{jk})`: the integrand of `𝓕` of §56.2 [sub:decay-2]. -/
private theorem sai_E_wEnergy (S : Matrix (Site N) (Site N) ℂ) (G : Site N → ℝ) (β b : ℝ) :
    ∑ j, G j * scatAlpha S j * fsE S β b j = wEnergy S fun i k =>
      G i * profU (fun v => β / 2 * Real.exp (-(β * |v|))) b ‖siteVec N i - siteVec N k‖ := by
  unfold wEnergy fsE
  simp only [si_profU]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [si_W_eq]; ring

end Rows

/-! ### The profile and the initial term -/

section Prof

/-- The bound `Δ ≤ 2e^{−20h}` of §56.3 [sub:decay-3] for the curve `b = c + z`,
`r_*(s) = 2^{c(s) − 40h²}`, `β h = 1`, when `c + z + 3h³ ≤ m` on `[0, t₀]`. -/
private theorem sai_clipDelta_le {β h z t₀ : ℝ} {m : ℕ} {c : ℝ → ℝ} (hβ : 0 < β)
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
private theorem sai_profU_le {β γ B : ℝ} {a₀ : ℕ} (hβ : 0 < β) (hβ2 : β ≤ 2)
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
private theorem sai_pi_dirac (m : ℕ) :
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
private theorem sai_clockMix_zero (m : ℕ) (ν : Fin m → Measure ℝ)
    (F : Finset (Fin m) → (Fin m → ℝ) → ℝ) : clockMix ν F 0 = F ∅ 0 := by
  unfold clockMix
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · have hw : clockWeight m 0 ∅ = 1 := by simp [clockWeight]
    have hl : stateLaw ν ∅ = Measure.dirac (fun _ : Fin m => (0 : ℝ)) := by
      unfold stateLaw
      simp only [Finset.notMem_empty, ite_false]
      exact sai_pi_dirac m
    rw [hw, hl, one_mul, integral_dirac]
    rfl
  · intro A _ hA
    have hc : A.card ≠ 0 := Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hA)
    have : clockWeight m 0 A = 0 := by simp [clockWeight, zero_pow hc]
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- With no closed copy and no shift the aggregate state is `S(0)`. -/
private theorem sai_state_empty (e : Removal) (hncp : 0 < e.ncp) (w : e.Ω) :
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
private theorem sai_energy_zero (e : Removal) (hncp : 0 < e.ncp) :
    e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
  unfold Removal.energy Removal.mean
  simp only [sai_clockMix_zero, sai_state_empty e hncp]

/-- The initial entries are measurable and the initial state is a.s. a symmetric unitary. -/
private theorem sai_initial (e : Removal) [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) :
    (∀ i k, Measurable fun w : e.Ω => e.initial w i k) ∧
    ∀ᵐ w ∂e.law, e.initial w ∈ unitaryGroup (Site e.N) ℂ ∧ (e.initial w)ᵀ = e.initial w := by
  refine ⟨fun i k => ?_, ?_⟩
  · have h := (e.state_measurable ∅ i k).comp (measurable_id.prodMk
      (measurable_const : Measurable fun _ : e.Ω => (0 : Fin e.m → ℝ)))
    simpa only [Function.comp_def, sai_state_empty e hncp, id] using h
  · filter_upwards [e.str_nonneg] with w hw
    rw [← sai_state_empty e hncp]
    exact e.state_unitary hτ0 hτ1 hw ∅ 0

/-- The initial energy and fourth moment are integrable. -/
private theorem sai_initial_int (e : Removal) [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) :
    Integrable (fun w => transEnergy (e.initial w)) e.law ∧
    Integrable (fun w => fourthEnergy (e.initial w)) e.law := by
  obtain ⟨hm, hu⟩ := sai_initial e hncp hτ0 hτ1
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
private theorem sai_initB_le (e : Removal) [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) {β γ : ℝ} {a₀ : ℕ} (hβ : 0 < β)
    (hβ2 : β ≤ 2) {b : ℝ → ℝ} (hb : (a₀ : ℝ) + γ ≤ b 0) :
    e.initB (fun v => β / 2 * Real.exp (-(β * |v|))) b ≤
      Real.exp (-(β * γ)) * (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law) +
        (((2 : ℝ) ^ a₀) ^ 2)⁻¹ *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law) := by
  obtain ⟨hd, hF⟩ := sai_initial_int e hncp hτ0 hτ1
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
    have := mul_le_mul_of_nonneg_left (sai_profU_le hβ hβ2 hb ‖siteVec e.N i - siteVec e.N k‖)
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
private theorem sai_energy0_le (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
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
  rw [← sai_energy_zero e hncp]
  exact (le_csSup hbdd (Set.mem_image_of_mem _ ⟨le_rfl, hT⟩)).trans hF

end Prof

/-! ### The tagged centroid term -/

section Centroid

/-- `0 ≤ Z_j ≤ 4c²α_j` when every `|X_l| ≤ c`. -/
private theorem sai_rowZ_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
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

/-- The weighted tagged centroid `Z'_{ψ,≥}` of §55.2 [sub:entropy-2] is measurable and bounded in a
parameter on which the matrix, the centre, the offset curve and `r_*` depend measurably. -/
private theorem sai_clipZ_good {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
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
        ((sai_rowZ_le (S p) (hX x) j).imp_right fun h2 =>
          h2.trans (mul_le_mul_of_nonneg_left (si_alpha_le (hU p) j) (by positivity)))
    rw [abs_of_nonneg hb.1]
    exact hb.2

variable (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The tagged centroid term of (55.3) [eq:C13] at the step data: for `r_*(s) =
2^{b₀(s) − 40h²}` its offset integral over `[0, Z]` is at most the average of the tagged
variation `𝒱` of §56.2 [sub:decay-2]. -/
private theorem sai_brZ [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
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
  have hfin := spatialInputs_grid_fin e hν gr
  have hbox := si_box_fin e.N
  have hSm : ∀ s i k, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
      (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, s) i k :=
    fun s i k => (spatialInputs_gS_meas e (n := ng) (gridIdx gr s) i k).comp measurable_fst
  have hSU : ∀ s (p : e.GridΩ ng × (ℝ × ℝ)),
      (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1, s) ∈ unitaryGroup (Site e.N) ℂ :=
    fun s p => (spatialInputs_gS_unitary e hτ0 hτ1 p.1 (gridIdx gr s)).1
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
    obtain ⟨hm, B, hB⟩ := sai_clipZ_good hg m (α := (e.GridΩ ng × (ℝ × ℝ)) × ℝ)
      (S := fun p => (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1.1, s))
      (fun i k => (hSm s i k).comp measurable_fst)
      (fun p => hSU s p.1) (y := fun p => p.1.2) (measurable_snd.comp measurable_fst)
      (bs := fun p => b₀ s + p.2) (rs := fun _ => (2 : ℝ) ^ (b₀ s - 40 * Real.log Bs ^ 2))
      (measurable_const.add measurable_snd) measurable_const hβ
    exact ⟨hm, B, fun p z _ => hB (p, z)⟩
  obtain ⟨h1, h2, h3⟩ := sai_brk e hν gr 𝒜 h𝒜 jt m Bs D hZ b₀ g Φ hΦ
  have hc : ∀ z, e.cInt hν gr 𝒜 (fun k y ω => Φ ((ω, clockTime gr k), y) z) jt =
      e.cInt hν gr 𝒜 (fun k y ω => clipZ e.N m g y (e.nodeS ω k) ψ
        (b₀ (clockTime gr k) + z) ((2 : ℝ) ^ (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2))) jt :=
    fun z => sai_cInt_congr e hν gr 𝒜 jt _ _ fun k hk y => by
      filter_upwards [sai_guard e hν gr k] with ω hω
      change clipZ e.N m g y (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω (gridIdx gr (clockTime gr k))
        else 1) ψ _ _ = _
      rw [si_gridIdx_time gr (hk.le.trans hjt), hω]
  refine ⟨h2.congr fun z _ => hc z, fun z => ?_, ?_⟩
  · rw [← hc z]
    exact sai_cInt_nonneg e hν gr 𝒜 jt _ fun k _ y ω => hclip0 _ _ _ _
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
  rw [hZa, spatialInputs_avg_eq e hν gr 𝒜 h𝒜 jt m Bs D Z b₀ g V hVi]
  change (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).avg (fun q => ∫ z in (0 : ℝ)..Z, Φ q z) ≤ _
  refine le_of_eq_of_le (spatialInputs_avg_eq e hν gr 𝒜 h𝒜 jt m Bs D Z b₀ g
    (fun q => ∫ z in (0 : ℝ)..Z, Φ q z) fun i => (h3 (clockTime gr i)).2) ?_
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (si_step_nonneg gr i)
  refine (spatialInputs_cAvg_lin e hν gr 𝒜 h𝒜 _ _ (h3 (clockTime gr i)).2 (hVi i)).2 fun y ω => ?_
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

end Centroid

/-! ### Elementary facts -/

section Elem

/-- If `x ≤ y + c(λa + b/λ)/2` for every `λ > 0`, then `x ≤ y + c√(ab)`. -/
private theorem sai_opt {x y c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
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

/-- `√(xy) ≤ (λx + y/λ)/2` for `x, y ≥ 0` and `λ > 0`. -/
private theorem sai_amgm {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 < l) :
    Real.sqrt (x * y) ≤ (l * x + y / l) / 2 := by
  have h0 : 0 ≤ (l * x + y / l) / 2 := by positivity
  have e1 : x * y = (l * x) * (y / l) := by field_simp
  have h1 : x * y ≤ ((l * x + y / l) / 2) ^ 2 := by
    rw [e1]; nlinarith [sq_nonneg (l * x - y / l)]
  calc Real.sqrt (x * y) ≤ Real.sqrt (((l * x + y / l) / 2) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq h0

/-- `e^{(a_f + 1)K} ≤ 2^{a₀}` for `a₀ ≥ C_s K` and `C_s log 2 > a_f + 1`. -/
private theorem sai_two_pow {K af Cs : ℝ} {a₀ : ℕ} (hK : 0 ≤ K) (haf : af + 1 < Cs * Real.log 2)
    (ha₀ : Cs * K ≤ a₀) : Real.exp ((af + 1) * K) ≤ (2 : ℝ) ^ a₀ := by
  have h2 : (2 : ℝ) ^ a₀ = Real.exp (a₀ * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
  rw [h2, Real.exp_le_exp]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc (af + 1) * K ≤ Cs * Real.log 2 * K := mul_le_mul_of_nonneg_right haf.le hK
    _ = Cs * K * Real.log 2 := by ring
    _ ≤ a₀ * Real.log 2 := mul_le_mul_of_nonneg_right ha₀ hl.le

/-- The size conditions on `K` for `K⁴ ≤ ℬ` and `log ℬ ≤ (log K)⁴`: for large `K`, `3 ≤ K`,
`q ≤ log ℬ` and `100 log ℬ ≤ K`. -/
private theorem sai_large (q : ℝ) :
    ∃ K₀ : ℝ, ∀ K ℬ : ℝ, K₀ ≤ K → K ^ 4 ≤ ℬ → Real.log ℬ ≤ Real.log K ^ 4 →
      3 ≤ K ∧ q ≤ Real.log ℬ ∧ 100 * Real.log ℬ ≤ K := by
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
  refine ⟨?_, by linarith, by linarith⟩
  have := Real.add_one_le_exp L
  rw [hKe] at this; linarith

/-- The largeness facts of §56.3 [sub:decay-3] from `q ≤ log ℬ` with
`q = 50 + |log ϑ⁻¹| + A_f + A_f/ϑ + 16UP`: the floor `A_f ℬ^{−2}` is at most `1/2` and `ϑ`, and
`16 U P K⁵ ≤ ℬ³`. -/
private theorem sai_facts {K ℬ Af ϑ UP : ℝ} (hAf : 0 < Af) (hϑ : 0 < ϑ) (hUP : 0 ≤ UP)
    (hK3 : 3 ≤ K) (h4 : K ^ 4 ≤ ℬ)
    (hq : 50 + |Real.log ϑ⁻¹| + Af + Af / ϑ + 16 * UP ≤ Real.log ℬ)
    (hK : 100 * Real.log ℬ ≤ K) :
    50 ≤ Real.log ℬ ∧ Real.log ϑ⁻¹ ≤ Real.log ℬ ∧ Af * ℬ ^ (-2 : ℝ) ≤ 1 / 2 ∧
    Af * ℬ ^ (-2 : ℝ) ≤ ϑ ∧ 16 * UP * K ^ 5 ≤ ℬ ^ 3 := by
  have hK0 : 0 < K := by linarith
  have hBpos : 0 < ℬ := (by positivity : 0 < K ^ 4).trans_le h4
  set h := Real.log ℬ with hh
  have hab := le_abs_self (Real.log ϑ⁻¹)
  have habs := abs_nonneg (Real.log ϑ⁻¹)
  have hAfϑ0 : 0 ≤ Af / ϑ := by positivity
  have h50 : 50 ≤ h := by linarith
  have hE2 : ℬ ^ (-2 : ℝ) = (Real.exp (2 * h))⁻¹ := by
    rw [Real.rpow_def_of_pos hBpos, ← Real.exp_neg]
    congr 1; ring
  have hexp := Real.add_one_le_exp (2 * h)
  refine ⟨h50, by linarith, ?_, ?_, ?_⟩
  · rw [hE2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  · rw [hE2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 : Af ≤ h * ϑ := (div_le_iff₀ hϑ).1 (by linarith)
    have := mul_le_mul_of_nonneg_left hexp hϑ.le
    nlinarith
  · have h1 : 16 * UP ≤ K := by linarith
    calc 16 * UP * K ^ 5 ≤ K * K ^ 5 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K ^ 6 := by ring
      _ ≤ K ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = (K ^ 4) ^ 3 := by ring
      _ ≤ ℬ ^ 3 := pow_le_pow_left₀ (by positivity) h4 3

end Elem

/-! ### The error terms -/

section Bounds

/-- The error terms of §55.2 [sub:entropy-2] at the step data: `0 ≤ 𝒟 ≤ K⁴`,
`0 ≤ ℰ ≤ ℬ^{−100} 𝒟` and `𝓑₀ ≤ 2ℬ^{−50}`. -/
private theorem sai_errs (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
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
  have hI := sai_initB_le e hncp hτ0.le hτ1.le (β := 1 / h) (γ := 2 * h ^ 3)
    (by positivity) hβ2 hb
  have hE0' := sai_energy0_le e hncp hτ0 hτ1 hT0 hst.fsup_le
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
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le (sai_two_pow hK0.le hsc.first ha₀) 2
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
private theorem sai_logLip {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) :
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
private theorem sai_lip_add {b : ℝ → ℝ} {ν : ℝ} (hb : LipschitzWith ν.toNNReal b) (z : ℝ) :
    LipschitzWith ν.toNNReal fun s => b s + z :=
  LipschitzWith.of_dist_le_mul fun x y => by
    have := hb.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at this
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
    exact this

/-- The error of (55.3) [eq:C13] at the step data:
`𝓑₀ + (Δ + e^{−T})𝒟 + √(𝒟ℰ) + ϑ^{−2}√(Δ𝒟) ≤ 8K⁴e^{−8h}` for `ϑ⁻¹ ≤ e^h`. -/
private theorem sai_err8 {h K I Δ eT D E ϑi : ℝ} (h50 : 50 ≤ h) (hK : 1 ≤ K)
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

/-- `Z (P · 8K⁴e^{−8h} + C η) ≤ e^{−5h}` for `Z ≤ c₁K`, `16c₁PK⁵ ≤ e^{3h}` and
`η = e^{−5h}/(2C(c₁K + 1))`. -/
private theorem sai_Z_arith {h K c₁ P Z C : ℝ} (hK : 1 ≤ K) (hc₁ : 0 < c₁)
    (hZ : Z ≤ c₁ * K) (hP0 : 0 ≤ P) (hC : 0 < C)
    (h1 : 16 * c₁ * P * K ^ 5 ≤ Real.exp (3 * h)) :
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
  have h3 : c₁ * K * (P * (8 * K ^ 4 * Real.exp (-(8 * h)))) ≤ Real.exp (-(5 * h)) / 2 := by
    have e1 : c₁ * K * (P * (8 * K ^ 4 * Real.exp (-(8 * h)))) =
        (16 * c₁ * P * K ^ 5) * Real.exp (-(8 * h)) / 2 := by ring
    rw [e1]
    have e2 : Real.exp (3 * h) * Real.exp (-(8 * h)) ≤ Real.exp (-(5 * h)) := by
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

end Bounds

/-! ### The annulus -/

section Annulus

/-- The annulus paragraph of §56.3 [sub:decay-3] at the step data, by (55.3) [eq:C13] at every
offset with `r_*(s) = 2^{b₀(s) − 40h²}`: the bracket of the annulus mass is at most
`(3P/log ϑ⁻¹) 𝓕 + P √(𝓕 𝒱)`, the crowded mass at `ϑ`, the floor and `ℬ^{−5}`, with the copy-count
threshold fixed before the experiment. -/
private theorem sai_ann {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {a ca σ₀ C₀ : ℝ} (hca0 : 0 < ca)
    (hσ₀ : 0 < σ₀) (hσC : σ₀ < C₀) :
    ∃ P : ℝ, 0 < P ∧ ∀ A Af ϑ : ℝ, A ≤ C₀ → 0 ≤ Af → 0 < ϑ → ϑ ≤ Real.exp (-1) →
    (∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N), 0 < β →
      β ≤ Real.log 2 / 8 → IsBroad S β b a j → ca ≤ rowQR (scatW S) (rowRadius S β b j) j) →
    ∀ c₁ : ℝ, 0 < c₁ → ∀ K ℬ : ℝ, 3 ≤ K → 50 ≤ Real.log ℬ → Real.log ϑ⁻¹ ≤ Real.log ℬ →
    16 * c₁ * P * K ^ 5 ≤ ℬ ^ 3 → 100 * Real.log ℬ ≤ K →
    Af * ℬ ^ (-2 : ℝ) ≤ 1 / 2 → Af * ℬ ^ (-2 : ℝ) ≤ ϑ →
    ∀ (af Cs T τ : ℝ) (N : ℕ) [NeZero N] (sig Astar : ℝ), 0 < sig → 0 < Astar →
    Scales K ℬ af Cs T τ N → ∀ a₀ : ℕ, Cs * K ≤ a₀ →
    ∀ (m : ℕ) (L₀ : ℝ), (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ N →
    ∀ κc q ε Kap D Z : ℝ, 0 ≤ Kap * D → 0 ≤ Z → Z ≤ c₁ * K →
    ∃ n₀ : ℕ, ∀ e : Removal, e.IsRegular → e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar →
      e.τ = τ → n₀ ≤ e.ncp → StageHyp e K ℬ af T κc q ε →
      ∀ hν : IsProbabilityMeasure e.shift, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ∀ b₀ : ℝ → ℝ, LipschitzWith (1 / 16 : ℝ).toNNReal b₀ →
      (∀ s z, 0 ≤ z → z ≤ Z → (a₀ : ℝ) + 2 * Real.log ℬ ^ 3 ≤ b₀ s + z ∧
        b₀ s + z + 3 * Real.log ℬ ^ 3 ≤ m) →
      ∀ 𝒜 : ℝ × ℝ → Set (e.GridΩ ng),
        MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let X := moveStep e hν gr 𝒜 jt m ℬ D Z b₀ (stageG e.N L₀)
        let ann := X.brk fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h
          a σ₀ A Af X.εf
        0 ≤ ann ∧ 0 ≤ X.FF ∧ ann ≤ 3 * P / Real.log ϑ⁻¹ * X.FF +
          P * Real.sqrt (X.FF * X.Zavg) +
          X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A ϑ Kap
            X.D) +
          2 * Af * X.εf * Kap * X.D * X.FF + ℬ ^ (-5 : ℝ) := by
  obtain ⟨Ccw, hCcw, HCW⟩ := clip_weak hχ ca σ₀ C₀ hca0 hσ₀ hσC
  have hC30 : 0 < (1 + σ₀⁻¹) ^ 3 := by positivity
  have hP0 : 0 < (1 + σ₀⁻¹) ^ 3 * Ccw := by positivity
  refine ⟨(1 + σ₀⁻¹) ^ 3 * Ccw, hP0, fun A Af ϑ hAC hAf hϑ hϑe hca c₁ hc₁ K ℬ hK h50 hℓh hK5
    hKh hAf2 hAfϑ af Cs T τ N _ sig Astar hsig hAstar hsc a₀ ha₀ m L₀ hmL hLN κc q ε Kap D Z hKD
    hZ0 hZ => ?_⟩
  have hK1 : 1 ≤ K := by linarith
  have hBpos : 0 < ℬ := (by positivity : 0 < K ^ 4).trans_le hsc.box_ge
  have hKT := hsc.time_ge
  have hϑi : ϑ⁻¹ ≤ Real.exp (Real.log ℬ) := by
    rw [← Real.exp_log (inv_pos.2 hϑ)]; exact Real.exp_le_exp.2 hℓh
  have hℓ1 : 1 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_log hϑ hϑe; rw [Real.log_exp] at this; linarith
  set h := Real.log ℬ with hh
  set ℓ := Real.log ϑ⁻¹ with hℓ
  have hrp : ∀ y, ℬ ^ y = Real.exp (h * y) := fun y => Real.rpow_def_of_pos hBpos y
  have hh0 : 0 < h := by linarith
  set η := Real.exp (-(5 * h)) / (2 * (1 + σ₀⁻¹) ^ 3 * (c₁ * K + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n₁, hn₁⟩ := HCW N sig Astar τ hsig hAstar T (1 / 16) ϑ (by linarith) (by norm_num) hϑ hϑe
    hsc.tau_pos hsc.tau_le η hη0
  refine ⟨max n₁ 1, fun e hreg hχe hNe hsige hAe hτe hncp hst hν => ?_⟩
  obtain ⟨_, h₀, hh₀, H⟩ := hn₁ e hreg hχe hNe hsige hAe hτe (le_of_max_le_left hncp)
  subst hNe hsige hAe hτe
  have := hreg
  refine ⟨h₀, hh₀, fun ng gr hgr jt hjt b₀ hb₀ hwin 𝒜 h𝒜 => ?_⟩
  intro X ann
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
  have hβ4 : 1 / h ≤ Real.log 2 / 4 := by linarith
  have hψ := sai_logLip hβ0 (by linarith [Real.log_two_lt_d9] : 1 / h ≤ 2)
  have hL0 : 0 < L₀ := lt_of_lt_of_le (by positivity) hmL
  have hg := stageG_density e.N hL0 hLN
  have hcg : clipG e.N L₀ (Measure.dirac 0) = stageG e.N L₀ := by
    funext y
    unfold clipG
    rw [integral_dirac, sub_zero]
  set ψ : ℝ → ℝ := fun v => 1 / h / 2 * Real.exp (-(1 / h * |v|)) with hψdef
  set FA : Matrix (Site e.N) (Site e.N) ℂ →
      (Site e.N → ℝ) → ℝ → ℝ := fun S G b =>
    fsAnnulus S G (1 / h) b h a σ₀ A Af (ℬ ^ (-2 : ℝ)) with hFA
  set FC : Matrix (Site e.N) (Site e.N) ℂ →
      (Site e.N → ℝ) → ℝ → ℝ := fun S G b =>
    fsCrowd S G (1 / h) b h a A ϑ Kap D with hFC
  set FW : Matrix (Site e.N) (Site e.N) ℂ →
      (Site e.N → ℝ) → ℝ → ℝ := fun S G b =>
    wEnergy S fun i k => G i * profU ψ b
      ‖siteVec e.N i - siteVec e.N k‖ with hFW
  set FK : Matrix (Site e.N) (Site e.N) ℂ →
      (Site e.N → ℝ) → ℝ → ℝ := fun S G b =>
    clipWeak S G (fun j => rowRadius S (1 / h) b j) ψ b ca σ₀ C₀ ϑ with hFK
  have hgood := fun s => sai_good e gr hτ0.le hτ1.le hg m b₀ s hβ0 hβ8
  obtain ⟨hAb, hAi, hAn, -, hAI⟩ := sai_node e hν gr 𝒜 h𝒜 hjt m
    (ℬ) D hZ0 b₀ (stageG e.N L₀) FA fun s => (hgood s).2.2.1 h a σ₀ A Af _
  obtain ⟨hCb, hCi, -, -, hCI⟩ := sai_node e hν gr 𝒜 h𝒜 hjt m
    (ℬ) D hZ0 b₀ (stageG e.N L₀) FC fun s => (hgood s).2.1 h a A ϑ Kap D
  obtain ⟨hWb, hWi, hWn, hWe, hWI⟩ := sai_node e hν gr 𝒜 h𝒜 hjt m
    (ℬ) D hZ0 b₀ (stageG e.N L₀) FW fun s => (hgood s).1
  obtain ⟨-, -, -, hKe, hKI⟩ := sai_node e hν gr 𝒜 h𝒜 hjt m
    (ℬ) D hZ0 b₀ (stageG e.N L₀) FK fun s => (hgood s).2.2.2 ca σ₀ C₀ ϑ
  obtain ⟨hZi, hZn, hZle⟩ := sai_brZ e hν gr hτ0.le hτ1.le 𝒜 h𝒜 hjt m
    (Bs := ℬ) hh0 D hZ0 b₀ hg
  have hX1 : ann = X.brk (fun q z => FA (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX2 : X.FF = X.brk (fun q z => FW (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX3 : X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A ϑ
      Kap X.D) = X.brk (fun q z => FC (X.S q.1) (X.G q.2) (b₀ q.1.2 + z)) := rfl
  have hX4 : X.εf = ℬ ^ (-2 : ℝ) := rfl
  have hX5 : X.D = D := rfl
  rw [hX1, hX2, hX3, hX4, hX5]
  simp only [X]
  rw [hAb, hWb, hCb]
  set GG : ℝ × ℝ → Site e.N → ℝ := fun y i =>
    gKer e.N (m + 1) (stageG e.N L₀) y (siteEmb i)
    with hGG
  set annZ : ℝ → ℝ := fun z => e.cInt hν gr 𝒜 (fun k y ω =>
    FA (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hannZ
  set crZ : ℝ → ℝ := fun z => e.cInt hν gr 𝒜 (fun k y ω =>
    FC (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hcrZ
  set ffZ : ℝ → ℝ := fun z => e.cInt hν gr 𝒜 (fun k y ω =>
    FW (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1) (GG y)
      (b₀ (clockTime gr k) + z)) jt
    with hffZ
  set brZ : ℝ → ℝ := fun z => e.cInt hν gr 𝒜 (fun k y ω =>
    clipZ e.N m (stageG e.N L₀) y (e.nodeS ω k) ψ
      (b₀ (clockTime gr k) + z) ((2 : ℝ) ^ (b₀ (clockTime gr k) - 40 * h ^ 2))) jt
    with hbrZ
  set Zv := (moveStep e hν gr 𝒜 jt m (ℬ) D Z b₀ (stageG e.N L₀)).Zavg
    with hZv
  set C3 := (1 + σ₀⁻¹) ^ 3 with hC3
  set c := 2 * Af * ℬ ^ (-2 : ℝ) * Kap * D with hc
  refine ⟨intervalIntegral.integral_nonneg hZ0 fun z _ => hAn z, ?_⟩
  have hFF0 : 0 ≤ ∫ z in (0 : ℝ)..Z, ffZ z :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hWn z
  have hbr0 : 0 ≤ ∫ z in (0 : ℝ)..Z, brZ z :=
    intervalIntegral.integral_nonneg hZ0 fun z _ => hZn z
  have hZv0 : 0 ≤ Zv := hbr0.trans hZle
  refine ⟨hFF0, ?_⟩
  have hAf' : 0 ≤ Af * ℬ ^ (-2 : ℝ) := mul_nonneg hAf (by positivity)
  have hc0 : 0 ≤ c := by
    rw [hc, show 2 * Af * ℬ ^ (-2 : ℝ) * Kap * D =
      2 * (Af * ℬ ^ (-2 : ℝ)) * (Kap * D) by ring]
    positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hinv : 1 / h ≤ ℓ⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le hℓ0 hℓh
  have hcoef : ℓ⁻¹ + 1 / h * (1 + 1 / 16) ≤ 3 * ℓ⁻¹ := by
    have : 0 ≤ ℓ⁻¹ := inv_nonneg.2 hℓ0.le
    linarith
  set Eb := C3 * Ccw * (8 * K ^ 4 * Real.exp (-(8 * h))) + C3 * η with hEb
  have hZEb : Z * Eb ≤ Real.exp (-(5 * h)) := by
    have hB3 : ℬ ^ 3 = Real.exp (3 * h) := by
      rw [← Real.exp_log hBpos, ← Real.exp_natCast_mul]; norm_num [hh]
    exact sai_Z_arith hK1 hc₁ hZ hP0.le hC30 (hB3 ▸ hK5)
  have hRad : ∀ z, ∀ (k : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng)
      (i : Site e.N),
      0 < rowRadius (e.nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i :=
    fun z k y ω i => by
    obtain ⟨κ, hκ, -⟩ := sai_logb_R (e.nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i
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
      have s1 : annZ z ≤ crZ z + c * ffZ z + C3 * e.cInt hν gr 𝒜 (fun k y ω =>
          FK (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1) (GG y)
            (b₀ (clockTime gr k) + z)) jt := by
        refine sai_cInt_split e hν gr 𝒜 h𝒜 jt _ _ _ _ c C3
          (fun k hk => ⟨hAI z ⟨hz0, hzZ⟩ k
          (hk.le.trans hjt), hCI z ⟨hz0, hzZ⟩ k (hk.le.trans hjt), hWI z ⟨hz0, hzZ⟩ k
          (hk.le.trans hjt), hKI z ⟨hz0, hzZ⟩ k (hk.le.trans hjt)⟩) fun k _ y ω => ?_
        have hS := spatialInputs_gS_unitary e hτ0.le hτ1.le ω k
        have := sai_ann_split (S := if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1) hS.2
          (G := GG y) (fun i => (si_G_bound hg (m + 1) y (siteEmb i)).1) (β := 1 / h)
          (b := b₀ (clockTime gr k) + z) (h := h) (a := a) (σ₀ := σ₀) (A := A) (Af := Af)
          (εf := ℬ ^ (-2 : ℝ)) (ϑ := ϑ) (Kap := Kap) (D := D) (ca := ca) (C₀ := C₀)
          hβ0 hβ8 hσ₀ hAC hAf' hAf2 hAfϑ hKD (fun j hb => hca _ _ _ _ j hβ0 hβ8 hb)
        rw [sai_E_wEnergy] at this
        exact this
      have s2 := hKe z
      obtain ⟨hD0, hD4, -, hEle, hI⟩ := sai_errs e hncp' hK hsc hst h50 hKh ht₀ ht₀T ha₀
        (b := fun s => b₀ s + z) (hwin 0 z hz0 hzZ).1
      rw [hrp] at hEle hI
      have hΔ := sai_clipDelta_le (β := 1 / h) (h := h) (z := z) (t₀ := clockTime gr jt) (m := m)
        (c := b₀) hβ0 (by field_simp) (by linarith) hz0 fun s _ => (hwin s z hz0 hzZ).2
      have heT : Real.exp (-T) ≤ Real.exp (h * -50) :=
        Real.exp_le_exp.2 (by linarith)
      have herr := sai_err8 h50 hK1 hI hΔ heT hD0 hD4 hEle hϑ0 hϑi
      have HC := H ng gr hgr jt hjt m L₀ (Measure.dirac 0) inferInstance hmL hLN (1 / h)
        (fun s => b₀ s + z) ψ (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) hβ0 hβ4 hψ
        (sai_lip_add hb₀ z) (fun s => by positivity)
        (fun k y ω i => rowRadius (e.nodeS ω k) (1 / h) (b₀ (clockTime gr k) + z) i)
        (hRad z) 𝒜 h𝒜
      dsimp only at HC
      rw [hcg] at HC
      have s3 : e.cInt hν gr 𝒜 (fun k y ω => FK (e.nodeS ω k) (GG y)
          (b₀ (clockTime gr k) + z)) jt ≤ Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) *
            e.cInt hν gr 𝒜 (fun k y ω => FW (e.nodeS ω k) (GG y)
              (b₀ (clockTime gr k) + z)) jt +
            Real.sqrt (e.cInt hν gr 𝒜 (fun k y ω => FW (e.nodeS ω k)
              (GG y) (b₀ (clockTime gr k) + z)) jt * brZ z) +
            e.initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, e.energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, e.energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, e.energy s)) + η := HC
      have hW' : ffZ z = e.cInt hν gr 𝒜 (fun k y ω =>
          FW (e.nodeS ω k) (GG y) (b₀ (clockTime gr k) + z)) jt := hWe z
      rw [← hW'] at s3
      replace s3 : e.cInt hν gr 𝒜 (fun k y ω => FK (e.nodeS ω k)
          (GG y) (b₀ (clockTime gr k) + z)) jt ≤ Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) * ffZ z +
            Real.sqrt (ffZ z * brZ z) + (e.initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, e.energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, e.energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, e.energy s))) + η := by
        refine s3.trans_eq ?_
        ring
      have s4 := sai_amgm (hWn z) (hZn z) hl
      have t2 : Ccw * ((ℓ⁻¹ + 1 / h * (1 + 1 / 16)) * ffZ z + Real.sqrt (ffZ z * brZ z) +
          (e.initB ψ (fun s => b₀ s + z) +
            (clipDelta ψ (fun s => b₀ s + z) (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m)
              (clockTime gr jt) + Real.exp (-T)) *
              (∫ s in (0 : ℝ)..clockTime gr jt, e.energy s) +
            Real.sqrt ((∫ s in (0 : ℝ)..clockTime gr jt, e.energy s) *
              ∫ s in (0 : ℝ)..clockTime gr jt,
                ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s) +
            ϑ⁻¹ ^ 2 * Real.sqrt (clipDelta ψ (fun s => b₀ s + z)
              (fun s => (2 : ℝ) ^ (b₀ s - 40 * h ^ 2)) (2 ^ m) (clockTime gr jt) *
              ∫ s in (0 : ℝ)..clockTime gr jt, e.energy s))) ≤
          Ccw * (3 * ℓ⁻¹ * ffZ z + (l * ffZ z + brZ z / l) / 2 +
            8 * K ^ 4 * Real.exp (-(8 * h))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hcoef (hWn z)) s4) herr) hCcw.le
      calc annZ z ≤ crZ z + c * ffZ z + C3 * e.cInt hν gr 𝒜 (fun k y ω =>
            FK (if ∀ x, 0 ≤ e.str ω.1 x then e.nodeS ω k else 1) (GG y)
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
  have hopt := sai_opt hP0.le hFF0 hZv0 key
  rw [hrp, show h * (-5 : ℝ) = -(5 * h) by ring]
  refine hopt.trans (le_of_eq ?_)
  ring

end Annulus

/-! ### Assembly -/

section Main

/-- The curve `s ↦ a + 2h³ + min(max(s, 0), t)/16 + u` of §56.2 [sub:decay-2] is `1/16`-Lipschitz.
-/
private theorem sai_curve_lip (a : ℕ) (h u t : ℝ) :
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
private theorem sai_window {a₀ sw m : ℕ} {h t u₀ Z W : ℝ} (ht : 0 ≤ t) (hu₀ : 0 ≤ u₀)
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

/-- `x ≤ 3P/ℓ F + P S + c + f + E` gives `x ≤ (3P/ℓ + β) F + P S + c + f + E` for `β, F ≥ 0`. -/
private theorem sai_fin_ann {x P ℓ β F S c f E : ℝ}
    (h : x ≤ 3 * P / ℓ * F + P * S + c + f + E) (hβ : 0 ≤ β) (hF : 0 ≤ F) :
    x ≤ (3 * P / ℓ + 1 * β) * F + P * S + c + f + E := by
  have := mul_nonneg hβ hF
  nlinarith

end Main

/-- The inputs of the spatial lower bound, at a free width `D`. The second conclusion is (56.6)
[eq:C21]: the crowded mass against the excess at an earlier index `a' ≤ a₀` and a higher level
`H' ≥ H`, without the factor `Z`. -/
theorem spatial_inputs {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (af Cs : ℝ) :
    ∃ CH Cβ : ℝ, 0 < CH ∧ 0 < Cβ ∧ ∀ Cpad Cht : ℝ, 0 < Cpad → 0 < Cht →
    ∀ G₀ : ℝ, 500 ≤ G₀ → ∃ Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ, (∀ a A δ, 0 < Kap a A δ) ∧
    (∀ a σ₀ A, 0 < Csq a σ₀ A) ∧
    ∀ a σ₀ A Af δ ϑ : ℝ, 0 < a → a < 1 → 0 < σ₀ → 1 ≤ A → 0 < Af → 0 < δ → 0 < ϑ →
      ϑ ≤ Real.exp (-1) →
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
        let crowd := fun δ' : ℝ => X.brk fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta
          (X.b₀ q.1.2 + z) X.h a A δ' (Kap a A δ') X.D
        let ann := X.brk fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h
          a σ₀ A Af X.εf
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤ CH * X.FF + ℬ ^ (-5 : ℝ) ∧
        crowd δ ≤ Ccr a A δ * (1 + Real.log e.N) * (εH + ℬ ^ (-10 : ℝ)) ∧
        0 ≤ ann ∧
        ann ≤ (Cann a σ₀ A / Real.log ϑ⁻¹ + Cβ * X.beta) * X.FF +
          Csq a σ₀ A * Real.sqrt (X.FF * X.Zavg) + crowd ϑ +
          2 * Af * X.εf * Kap a A ϑ * X.D * X.FF + ℬ ^ (-5 : ℝ) := by
  obtain ⟨CH, hCH, HR⟩ := spatial_rows hχ af Cs
  refine ⟨CH, 1, hCH, one_pos, fun Cpad Cht hCpad hCht G₀ hG₀ => ?_⟩
  obtain ⟨Kap, Ccr, hKap, HR⟩ := HR Cpad Cht hCpad hCht G₀ hG₀
  obtain ⟨ca, hcadef⟩ : ∃ ca : ℝ → ℝ, ca = fun a => ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 *
      (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16)) := ⟨_, rfl⟩
  have hca0 : ∀ a, 0 < a → 0 < ca a := fun a ha => by rw [hcadef]; positivity
  have hP : ∀ a σ₀ A : ℝ, 0 < a ∧ 0 < σ₀ → _ := fun a σ₀ A h =>
    sai_ann hχ (a := a) (hca0 a h.1) h.2 (show σ₀ < max A σ₀ + 1 by linarith [le_max_right A σ₀])
  choose! P hP0 HP using hP
  obtain ⟨Csq, hCsq⟩ : ∃ Csq : ℝ → ℝ → ℝ → ℝ, Csq = fun a σ₀ A =>
    if 0 < a ∧ 0 < σ₀ then P a σ₀ A else 1 := ⟨_, rfl⟩
  obtain ⟨Cann, hCann⟩ : ∃ Cann : ℝ → ℝ → ℝ → ℝ, Cann = fun a σ₀ A => 3 * Csq a σ₀ A :=
    ⟨_, rfl⟩
  refine ⟨Kap, Ccr, Cann, Csq, hKap, fun a σ₀ A => ?_,
    fun a σ₀ A Af δ ϑ ha ha1 hσ₀ hA hAf hδ hϑ hϑe Cw U Hfin hCw hU hHfin => ?_⟩
  · rw [hCsq]
    dsimp only
    split_ifs with h
    · exact hP0 a σ₀ A h
    · exact one_pos
  have haσ : 0 < a ∧ 0 < σ₀ := ⟨ha, hσ₀⟩
  have eS : Csq a σ₀ A = P a σ₀ A := by rw [hCsq]; exact ite_eq_left haσ
  have eA : Cann a σ₀ A = 3 * P a σ₀ A := by rw [hCann, ← eS]
  have hca : ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N),
      0 < β → β ≤ Real.log 2 / 8 → IsBroad S β b a j →
      ca a ≤ rowQR (scatW S) (rowRadius S β b j) j := fun N _ S β b j hβ hβ8 hb => by
    rw [hcadef]; exact (broad_annulus S hβ hβ8 ha ha1 hb).2
  have HA := HP a σ₀ A haσ A Af ϑ (by linarith [le_max_left A σ₀]) hAf.le hϑ hϑe hca U hU
  have hPp := hP0 a σ₀ A haσ
  obtain ⟨K₁, HR⟩ := HR a A δ ha ha1 hA hδ Cw U Hfin hCw hU hHfin
  obtain ⟨Kl, hKl⟩ := sai_large (50 + |Real.log ϑ⁻¹| + Af + Af / ϑ + 16 * (U * P a σ₀ A))
  refine ⟨max Kl K₁, fun K ℬ hK T τ N _ sig Astar hsig hAstar hsc a' a₀ ha' haa H H' D hH1 hHH hH2
    hWd m hmT hmN κc q ε => ?_⟩
  obtain ⟨hK3, hqB, hKh⟩ := hKl K ℬ (le_of_max_le_left hK) hsc.box_ge hsc.box_le
  obtain ⟨h50, hℓh, hAf2, hAfϑ, hK5⟩ :=
    sai_facts hAf hϑ (mul_pos hU hPp).le hK3 hsc.box_ge hqB hKh
  rw [← mul_assoc 16 U] at hK5
  have hH0 : 0 < H' := hHfin.trans_le (hH1.trans hHH)
  have hD0 : 0 < D := pos_of_mul_pos_right (hH0.trans_le hWd.level) hCht.le
  have hZ0 : 0 ≤ U * D := (mul_pos hU hD0).le
  have hB1 : 1 ≤ ℬ := (one_le_pow₀ (by linarith)).trans hsc.box_ge
  have hmL : (2 : ℝ) ^ m ≤ ℬ ^ G₀ * 2 ^ m :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hB1 (by linarith))
  have haK : Cs * K ≤ a₀ := ha'.trans (by exact_mod_cast haa)
  obtain ⟨nR, HRn⟩ := HR K ℬ (le_of_max_le_right hK) T τ N sig Astar hsig hAstar hsc a' a₀ ha' haa
    H H' D hH1 hHH hH2 hWd m hmT hmN κc q ε
  obtain ⟨nA, HAn⟩ := HA K ℬ hK3 h50 hℓh hK5 hKh hAf2 hAfϑ af Cs T τ N sig Astar hsig hAstar hsc a₀
    haK m _ hmL hmN κc q ε (Kap a A ϑ) D (U * D) (mul_pos (hKap a A ϑ) hD0).le hZ0
    (mul_le_mul_of_nonneg_left hWd.le hU.le)
  refine ⟨max nR nA, fun e hreg hχe hNe hsige hAe hτe hncp hst => ?_⟩
  obtain ⟨hν, h₁, hh₁, HR2⟩ := HRn e hreg hχe hNe hsige hAe hτe (le_of_max_le_left hncp) hst
  obtain ⟨h₂, hh₂, HA2⟩ := HAn e hreg hχe hNe hsige hAe hτe (le_of_max_le_right hncp) hst hν
  intro h Z W g
  refine ⟨hν, min h₁ h₂, lt_min hh₁ hh₂, fun ng gr hgr jt hjt hwin 𝒜 h𝒜 u₀ hu₀ hu₀W => ?_⟩
  obtain ⟨hL, hCr⟩ := HR2 ng gr ⟨gridFits_mono hgr.1 (min_le_left _ _), hgr.2⟩ jt hjt hwin 𝒜 h𝒜
    u₀ hu₀ hu₀W
  have hsw : 5 * Real.log ℬ ^ 3 + Cw * U * D * (1 + max 0 (Real.log (K / H))) ≤
      (stageLen ℬ Cw U K H D : ℝ) := Nat.le_ceil _
  have hwL := (sai_window (si_time_nonneg gr jt) hu₀ hZ0 hu₀W hsw hwin).1
  have hlip := sai_curve_lip a₀ (Real.log ℬ) (u₀ + U * D) (clockTime gr jt)
  obtain ⟨hA0, hF0, hAn⟩ := HA2 ng gr (gridFits_mono hgr.1 (min_le_right _ _)) jt hjt _ hlip hwL
    𝒜 h𝒜
  have hβ : (0 : ℝ) ≤ 1 / Real.log ℬ := div_nonneg zero_le_one (by linarith)
  intro X εH crowd ann
  refine ⟨hL, hCr, hA0, ?_⟩
  rw [eA, eS]
  exact sai_fin_ann hAn hβ hF0

end AndersonEdge
