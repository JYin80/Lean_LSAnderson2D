module

public import AndersonEdge.Stage.Process
public import AndersonEdge.Stage.ProcessRoot
public import AndersonEdge.Warm.EdgeDefs
public import AndersonEdge.Warm.CleanMeas
public import Anderson2D.Stage.PropAssemblyProb

/-!
# The clean event on the first nodes of a longer grid (§17.3, §18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The clean run of §17.3 on the grid of the first `k₀` steps is the clean run on the whole grid:
at every node `i ≤ k₀` the time, the potential, the continued root, the state and the sum of
`b(s)` agree. -/
theorem trunc_node (E u γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {k₀ : ℕ}
    (hk : k₀ ≤ n) : ∀ i ≤ k₀,
      gridTime (truncNodes g k₀) i = gridTime g i ∧
      gridX (truncNodes g k₀) γ i (truncSpace k₀ ω) = gridX g γ i ω ∧
      rootPath E γ ρ m (truncNodes g k₀) (truncSpace k₀ ω) i = rootPath E γ ρ m g ω i ∧
      edgeDk E u γ ρ m (truncNodes g k₀) (truncSpace k₀ ω) i = edgeDk E u γ ρ m g ω i ∧
      bSum (truncNodes g k₀) (edgeDk E u γ ρ m (truncNodes g k₀) (truncSpace k₀ ω)) i =
        bSum g (edgeDk E u γ ρ m g ω) i := by
  have hnode : ∀ i ≤ k₀, gridTime (truncNodes g k₀) i = gridTime g i ∧
      gridX (truncNodes g k₀) γ i (truncSpace k₀ ω) = gridX g γ i ω ∧
      rootPath E γ ρ m (truncNodes g k₀) (truncSpace k₀ ω) i = rootPath E γ ρ m g ω i ∧
      edgeDk E u γ ρ m (truncNodes g k₀) (truncSpace k₀ ω) i = edgeDk E u γ ρ m g ω i := by
    intro i hi
    have hi' : i ≤ min k₀ n := le_min hi (hi.trans hk)
    have h1 := trunc_time g k₀ i hi'
    have h2 := trunc_X g k₀ γ ω i hi'
    have h3 := trunc_root E γ ρ m g k₀ ω i hi'
    exact ⟨h1, h2, h3, by rw [edgeDk, edgeDk, h1, h2, h3]⟩
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := hnode i hi
  refine ⟨h1, h2, h3, h4, ?_⟩
  unfold bSum
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < i := Finset.mem_range.1 hr
  obtain ⟨g1, -, -, g4⟩ := hnode r (by omega)
  rw [(hnode (r + 1) (by omega)).1, g1, g4]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- For `i < k₀` the step variance and the draw of the step `i` are the same on the two grids. -/
private theorem trunc_step (γ : ℝ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {k₀ : ℕ}
    (hk : k₀ ≤ n) (i : ℕ) (hi : i < k₀) :
    (truncNodes g k₀).stepVarN γ i = g.stepVarN γ i ∧
      drawAt (truncSpace k₀ ω) i = drawAt ω i := by
  have h1 : i < min k₀ n := lt_min hi (hi.trans_le hk)
  have h2 : i < n := hi.trans_le hk
  constructor
  · rw [GridNodes.stepVarN, GridNodes.stepVarN, dite_eq_left h1, dite_eq_left h2]
    simp only [GridNodes.stepVar, truncNodes, Fin.castLE_mk, Fin.succ_mk,
      Fin.castSucc_mk]
  · rw [drawAt, drawAt, dite_eq_left h1, dite_eq_left h2]
    simp only [truncSpace, Fin.castLE_mk]

/-- The tests of §17.4 on windows of nodes up to `k₀` agree on the two grids: the step variances and
the draws below `k₀`, and the primitive tests of the field, of `Q` and of `𝒫^♮`. -/
theorem trunc_tests (E γ ρ t : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {k₀ : ℕ}
    (hk : k₀ ≤ n) :
    (∀ i < k₀, (truncNodes g k₀).stepVarN γ i = g.stepVarN γ i ∧
      drawAt (truncSpace k₀ ω) i = drawAt ω i) ∧
    ∀ k₁ k₂ : ℕ, k₂ ≤ k₀ → (LatePrimTests E γ ρ t m (truncNodes g k₀) (truncSpace k₀ ω) k₁ k₂ ↔
      LatePrimTests E γ ρ t m g ω k₁ k₂) := by
  have hstep := fun i hi => trunc_step (l := l) (Ωs := Ωs) γ g ω hk i hi
  refine ⟨hstep, fun k₁ k₂ hk₂ => ?_⟩
  have hprim : ∀ F F' : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ, (∀ i < k₀, F i = F' i) →
      gridPrimitive (truncNodes g k₀) γ F (truncSpace k₀ ω) k₁ k₂ =
        gridPrimitive g γ F' ω k₁ k₂ := by
    intro F F' hF
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < k₀ := (Finset.mem_Ico.1 hi).2.trans_le hk₂
    rw [(hstep i hi').1, (hstep i hi').2, hF i hi', (trunc_node E 0 γ ρ m g ω hk i hi'.le).2.1]
  have ht : ∀ i < k₀, gridTime (truncNodes g k₀) i = gridTime g i := fun i hi =>
    (trunc_node E 0 γ ρ m g ω hk i hi.le).1
  have hr : ∀ i < k₀, rootPath E γ ρ m (truncNodes g k₀) (truncSpace k₀ ω) i =
      rootPath E γ ρ m g ω i := fun i hi => (trunc_node E 0 γ ρ m g ω hk i hi.le).2.2.1
  unfold LatePrimTests
  dsimp only
  rw [hprim _ _ fun i hi => by rw [ht i hi, hr i hi],
    hprim _ _ fun i hi => by rw [ht i hi, hr i hi],
    hprim _ _ fun i hi => by rw [ht i hi, hr i hi]]

/-- The start event of the warm stage (§18.3): the clean event of §§17.3–18.2 on the grid of the
first `k₀` steps, as an event of the whole grid. -/
def edgeStart (E u γ 𝔟 cg ρ Ca ϑ aS bS Csp : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n) (k₀ : ℕ)
    (Fam : Set (Site l → ℝ)) : Set (GridSpace (Site l) n Ωs) :=
  truncSpace k₀ ⁻¹' EdgeGood (Ωs := truncΩ Ωs k₀) E u γ 𝔟 cg ρ Ca ϑ aS bS Csp jmax m
    (truncNodes g k₀) Fam

/-- The start event is an event of the past at the node `k₀`, and its probability is that of the
clean event under the law of the first `k₀` steps. -/
theorem edgeStart_law (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (jmax : ℕ) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ : ℕ),
    k₀ ≤ n → gridTime g k₀ = dExp * Real.log 𝔟 →
    ∀ (Ca ϑ aS bS Csp : ℝ) (Fam : Finset (Site l → ℝ)),
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Start : Set (GridSpace (Site l) n Ωs) := edgeStart E u γ 𝔟 c ρ Ca ϑ aS bS Csp jmax m g
      k₀ (Fam : Set (Site l → ℝ))
    MeasurableSet[gridPast k₀] Start ∧ (gridMeasure P).real Start =
      (gridMeasure (Ωs := truncΩ Ωs k₀) fun i => P (Fin.castLE (truncLe k₀ n) i)).real
        (EdgeGood E u γ 𝔟 c ρ Ca ϑ aS bS Csp jmax m (truncNodes g k₀)
          (Fam : Set (Site l → ℝ))) := by
  obtain ⟨u₁, h⟩ := edgeGood_measurable c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  refine ⟨max u₁ 2, fun u γ 𝔟 hu l _ E m hE n Ωs _ P _ g k₀ hk hs Ca ϑ aS bS Csp Fam => ?_⟩
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  have hlast : (truncNodes g k₀).time (Fin.last (min k₀ n)) ≤ Real.log u := by
    have h1 : (truncNodes g k₀).time (Fin.last (min k₀ n)) = dExp * Real.log 𝔟 := by
      rw [← hs, ← trunc_time g k₀ k₀ (le_min le_rfl hk)]
      unfold gridTime
      congr 1
      ext
      simp only [Fin.val_last]
      omega
    have h2 : Real.log 𝔟 ≤ Real.log 2 + Real.log u := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hE.base.2.2.1 hE.base.2.2.2.1
    have h3 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu2
    have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [h1]
    unfold dExp
    linarith
  have hS := h u γ 𝔟 ((le_max_left _ _).trans hu) l E m hE (min k₀ n) (truncΩ Ωs k₀)
    (truncNodes g k₀) hlast Ca ϑ aS bS Csp Fam
  exact ⟨prop_trunc_past k₀ hS, prop_trunc_prob P k₀ hS⟩

/-- The clauses of the clean event at the nodes of the whole grid, on the start event: the
comparison of §17.3 at every node `i ≤ k₀`, the smoothing (17.8) [eq:W8] and the primitive tests on
`[s₀/2, s₀]`, and at `k₀` the widths (17.6) [eq:W6] and the spatial bounds of §18.2. -/
theorem edgeStart_node {E u γ 𝔟 cg ρ Ca ϑ aS bS Csp : ℝ} {jmax : ℕ} {m : ℂ} {g : GridNodes n}
    {k₀ : ℕ} {Fam : Set (Site l → ℝ)} {ω : GridSpace (Site l) n Ωs} (hk : k₀ ≤ n)
    (hω : ω ∈ edgeStart E u γ 𝔟 cg ρ Ca ϑ aS bS Csp jmax m g k₀ Fam) :
    (∀ i ≤ k₀, EdgeCleanAt E u γ 𝔟 ρ Ca m g ω i) ∧
    (∀ i ≤ k₀, dExp * Real.log 𝔟 / 2 ≤ gridTime g i →
      SmoothSplit (edgeDk E u γ ρ m g ω i) Ca (𝔟 ^ (-(dExp / 4000)))) ∧
    (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ k₀ → dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ →
      LatePrimTests E γ ρ (𝔟 ^ (-(dExp / 100))) m g ω k₁ k₂) ∧
    TsWidth (edgeDk E u γ ρ m g ω k₀) u 𝔟 Ca ϑ ∧
    SpatialFirst (edgeDk E u γ ρ m g ω k₀) Fam aS bS (𝔟 ^ dExp) Csp := by
  have hmin : min k₀ n = k₀ := min_eq_left hk
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hω
  have hlast := (trunc_node E u γ ρ m g ω hk (min k₀ n) (min_le_left _ _)).2.2.2.1
  rw [hlast, hmin] at h4 h5
  refine ⟨fun i hi => ?_, fun i hi hs => ?_, fun k₁ k₂ h12 hk₂ hs => ?_, h4, h5⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := trunc_node E u γ ρ m g ω hk i hi
    have h := h1 i (le_min hi (hi.trans hk))
    unfold EdgeCleanAt at h ⊢
    rwa [g5, g1, g2, g3, g4] at h
  · obtain ⟨g1, -, -, g4, -⟩ := trunc_node E u γ ρ m g ω hk i hi
    have h := h2 i (le_min hi (hi.trans hk)) (by rw [g1]; exact hs)
    rwa [g4] at h
  · refine ((trunc_tests E γ ρ _ m g ω hk).2 k₁ k₂ hk₂).1
      (h3 k₁ k₂ h12 (le_min hk₂ (hk₂.trans hk)) ?_)
    rw [(trunc_node E u γ ρ m g ω hk k₁ (h12.trans hk₂)).1]
    exact hs

/-- For every correction, also one that reads later seeds, the state before the first join of the
stages is the clean state at the node `k₀`, and its root is the root of the clean run. -/
theorem edgeStart_pre (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    stagePreE E u γ 𝔟 ρ m g ℰ k ω 0 = edgeDk E u γ ρ m g ω (k 0) ∧
      stagePreRootE E u γ 𝔟 ρ m g ℰ k ω 0 = rootPath E γ ρ m g ω (k 0) := by
  refine ⟨?_, by rw [stagePreRootE]⟩
  rw [stagePreE_zero, edgeDk]

end AndersonEdge
