module

public import AndersonEdge.Sets.CapRatios
public import AndersonEdge.Sets.CapRestart
public import AndersonEdge.Sets.DriftTest
public import AndersonEdge.Stage.EdgeWarm

/-!
# The restricted squares along the warm stage, for both bases (§18.4 [sec:compressions])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-- The bounds of the restricted squares at one state, for both bases `Ξ = u, 𝔟` of
§18.4 [sec:compressions]: `𝒩_S(N_ω)² ≤ C₁ω^{−.08}ρ_Ξ(c(S))^{.14}` for all sets and widths. -/
def SetsAt {l : ℕ} [NeZero l] (d : RespData l) (u 𝔟 C₁ : ℝ) : Prop :=
  ∀ Ξ : ℝ, CapBase u 𝔟 Ξ → TrSets d Ξ C₁

/-- The induction of §18.4 [sec:compressions] over the joins: the start, one stage with its bounds
at the nodes and at the next incoming state, and the restart at the join. -/
theorem setsWarm_induct {l : ℕ} [NeZero l] {D Pre : ℕ → RespData l} {k : ℕ → ℕ} {J : ℕ}
    (Cap : ℝ → RespData l → Prop) (h0 : Cap 0.55 (Pre 0))
    (hr : ∀ j ≤ J, Cap 0.55 (Pre j) → Cap 1 (D (k j)))
    (hs : ∀ j < J, Cap 1 (D (k j)) →
      (∀ i, k j ≤ i → i < k (j + 1) → Cap 2 (D i)) ∧ Cap 0.55 (Pre (j + 1)))
    (hm : ∀ j ≤ J, Cap 1 (D (k j)) → Cap 2 (D (k j))) :
    (∀ j ≤ J, Cap 0.55 (Pre j)) ∧ ∀ i, k 0 ≤ i → i ≤ k J → Cap 2 (D i) := by
  have h1 : ∀ j ≤ J, Cap 0.55 (Pre j) := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih => exact fun hj => (hs j (by omega) (hr j (by omega) (ih (by omega)))).2
  refine ⟨h1, ?_⟩
  have h2 : ∀ J' ≤ J, ∀ i, k 0 ≤ i → i ≤ k J' → Cap 2 (D i) := by
    intro J'
    induction J' with
    | zero =>
      intro _ i hi hi'
      obtain rfl : i = k 0 := le_antisymm hi' hi
      exact hm 0 (Nat.zero_le _) (hr 0 (Nat.zero_le _) h0)
    | succ J' ih =>
      intro hJ i hi hi'
      rcases le_or_gt i (k J') with h | h
      · exact ih (by omega) i hi h
      · rcases hi'.lt_or_eq with h' | h'
        · exact (hs J' (by omega) (hr J' (by omega) (h1 J' (by omega)))).1 i h.le h'
        · subst h'
          exact hm _ hJ (hr _ hJ (h1 _ hJ))
  exact h2 J le_rfl

/-- A history reached with the tests `A ∩ B` is reached with the tests `A` and has passed `B`. -/
theorem setsWarm_reached {Ω : Type*} (S : Set Ω) (A B : ℕ → Set Ω) (j : ℕ) (ω : Ω)
    (h : ω ∈ stageReached S (fun j => A j ∩ B j) j) :
    ω ∈ stageReached S A j ∧ ∀ j' < j, ω ∈ B j' := by
  induction j with
  | zero => exact ⟨h, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := ih h1
    refine ⟨⟨h4, h2⟩, fun j' hj' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
    · exact h5 j' h
    · exact h ▸ h3

/-! ### The states of the process -/

section Process

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A state before a join with positive field has a root and is a positive solution. -/
private theorem setsWarm_preRoot (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (hu : 0 < u) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hy : ∀ x, 0 < (stagePreE E u γ 𝔟 ρ m g ℰ k ω j).y x) :
    (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j).isSome ∧
      RootState (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) := by
  rcases warmRun_pre_state E u γ 𝔟 ρ m g hs hk hγ hu hY h𝔟 ω j with h | h
  · exact ⟨h.1, h.2.1⟩
  · have h1 := hy 0
    simp only [RespData.y, h.2, Pi.zero_apply, Complex.zero_im, lt_irrefl] at h1

/-- A state at a node from the first join on with positive field is a positive solution. -/
private theorem setsWarm_dataRoot (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (hu : 0 < u) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i)
    (hy : ∀ x, 0 < (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).y x) :
    RootState (stageDataE E u γ 𝔟 ρ m g ℰ k ω i) := by
  rcases warmRun_data_state E u γ 𝔟 ρ m g hs hk hγ hu hY h𝔟 ω hi with h | h
  · exact h.2
  · have h1 := hy 0
    simp only [RespData.y, h.2, Pi.zero_apply, Complex.zero_im, lt_irrefl] at h1

/-- At a join with solvable correction equation the state of the process is the continued state of
the jump. -/
private theorem setsWarm_join (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (hu : 0 < u) (hY : 0 < m.im)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hroot : (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j).isSome)
    (hok : JumpOk (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟)) :
    stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j) =
      jumpState (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟) := by
  have hcor : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have h1 := stageData_join E u γ 𝔟 ρ m g (oneCell ℰ) k hk hγ hu hY ω j
    (by rwa [stagePreRoot_eq_E, hcor])
    (by rwa [← stagePreE_oneCell E u γ 𝔟 ρ m g ℰ k hs, hcor])
  rwa [← stageDataE_oneCell E u γ 𝔟 ρ m g ℰ k hs, ← stagePreE_oneCell E u γ 𝔟 ρ m g ℰ k hs,
    hcor] at h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scale `K` of the run of a stage is `u/Y` at every node. -/
private theorem setsWarm_run_m (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) :
    (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).m = u / m.im := by
  simp only [stageRunDataE, baseData]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The width `β = Y²γe^{−s}` of the run of a stage. -/
private theorem setsWarm_run_beta (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) :
    (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  simp only [stageRunDataE, baseData]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The width `β = Y²γe^{−s}` before a join. -/
private theorem setsWarm_pre_beta (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (stagePreE E u γ 𝔟 ρ m g ℰ k ω j).β = m.im ^ 2 * remVar γ (gridTime g (k j)) := by
  simp only [stagePreE, stagePreOfE, baseData]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The width `β = Y²γe^{−s}` at a node from the first join on. -/
private theorem setsWarm_data_beta (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) {k : ℕ → ℕ}
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) :
    (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  simp only [stageDataE, not_lt.2 hi, ite_false, baseData]

end Process

/-- The remaining variance along the clock: `γe^{−s'} = γe^{−s}e^{−(s'−s)}`. -/
private theorem setsWarm_clock (Y γ s s' : ℝ) :
    Y ^ 2 * remVar γ s' = Y ^ 2 * remVar γ s * Real.exp (-(s' - s)) := by
  unfold remVar
  rw [mul_assoc, mul_assoc, ← Real.exp_add]
  ring_nf

/-- The bounds of Proposition 19 [pr:warm] at one state give a positive field, for `𝔟 > 1`. -/
private theorem setsWarm_y_pos {l : ℕ} [NeZero l] {d d₀ : RespData l} {m : ℂ}
    {s u 𝔟 Bs CP C ϑ aS bS : ℝ} {Fam : Set (Site l → ℝ)} {Mo : ℕ} {Cm : ℕ → ℝ} (h𝔟 : 1 < 𝔟)
    (hϑ : 0 < ϑ) (h : TwGood d d₀ m s u 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm) (x : Site l) :
    0 < d.y x := by
  have h1 := (abs_le.1 (h.2.1.1 x)).1
  have h2 : 𝔟 ^ (-ϑ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h𝔟 (by linarith)
  linarith

/-- `Y²γe^{−s} ≤ u^{−1/2}` for `Y ≤ 1/2`, `γu ≤ 1` and `s ≥ 0`. -/
private theorem setsWarm_beta_le {u γ Y s : ℝ} (hu : 1 ≤ u) (hγ : 0 < γ) (hγu : γ * u ≤ 1)
    (hY : 0 < Y) (hY1 : Y ≤ 1 / 2) (hs : 0 ≤ s) : Y ^ 2 * remVar γ s ≤ u ^ (-(1 / 2 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have h1 : remVar γ s ≤ γ := by
    unfold remVar
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by linarith))
  have h2 : γ ≤ u⁻¹ := by rwa [← one_div, le_div_iff₀ hu0]
  have h3 : u⁻¹ ≤ u ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  have h4 : 0 ≤ remVar γ s := by unfold remVar; positivity
  calc Y ^ 2 * remVar γ s ≤ 1 * remVar γ s := by gcongr; nlinarith
    _ ≤ u ^ (-(1 / 2 : ℝ)) := by linarith

/-- Two rates `u^{−D−1}` add up to at most `u^{−D}` for `u ≥ 2`. -/
private theorem setsWarm_rate {u : ℝ} (hu : 2 ≤ u) (D : ℝ) :
    u ^ (-(D + 1)) + u ^ (-(D + 1)) ≤ u ^ (-D) := by
  have hu0 : 0 < u := by linarith
  have h : u ^ (-D) = u ^ (-(D + 1)) * u := by
    rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
  rw [h]
  nlinarith [Real.rpow_pos_of_pos hu0 (-(D + 1))]

/-- Proposition 19 [pr:warm] at the edge with the restricted squares of §18.4 [sec:compressions]:
`EdgeLateStmt` with, on every reached history, the bounds `SetsAt` for both bases at every node and
at both sides of every join. The start event and the tests are common to all the bounds. -/
def EdgeSetsStmt : Prop :=
  ∀ B B₀ Cc : ℝ, 0 < B → 40 < B₀ → ∃ d₀ Bs CP : ℝ, 0 < d₀ ∧ 0 < Bs ∧ 0 < CP ∧
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ Mo : ℕ, ∃ (Cx : ℝ) (Cm Cv : ℕ → ℝ), 0 < Cx ∧
    ∀ DS aρ CF : ℝ, 0 < DS → 19 ≤ aρ → 0 < CF →
    ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
    ∃ ϑ C C₁ Ag u₀ : ℝ, 0 < ϑ ∧ 0 < C₁ ∧
    ∀ u 𝔟 M T d : ℝ, u₀ ≤ u → EdgeParams B d₀ u M T d →
    ∀ (l : ℕ) [NeZero l] (m : ℂ), BasePt Ab B₀ u (edgeVar M T) 𝔟 l (4 - d) m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), (∀ F ∈ Fam, LipOne F) →
    distFam (l := l) ⊆ (Fam : Set (Site l → ℝ)) → (Fam.card : ℝ) ≤ (l : ℝ) ^ CF →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k →
    let γ := edgeVar M T
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∃ Start : Set (GridSpace (Site l) n Ωs), ∀ κc : Type,
    ∃ Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ → Set (GridSpace (Site l) n Ωs),
    TestCausal' Tests ∧ ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j)) →
    (∀ j ω, j ≤ N → CellGeom (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
    WarmConcl P k N Start (Tests c) (u ^ (-DS)) (u ^ (-DS))
      (fun j ω => TwPrefix' (4 - d) u γ 𝔟 ρ Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k
          (Fam : Set (Site l → ℝ)) Mo Cm j ω ∧ LateMixed (4 - d) u γ 𝔟 ρ Cx m g c k j ω ∧
        (∀ i, k 0 ≤ i → i ≤ k j → SetsAt (stageData' (4 - d) u γ 𝔟 ρ m g c k ω i) u 𝔟 C₁) ∧
        ∀ j' ≤ j, SetsAt (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j') u 𝔟 C₁)
      (fun ω => SpatialEnd (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) aS bS 1 C ∧
        ∀ v' : ℕ, v' ≤ Mo → TerminalEnd (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) v' (Cv v'))

/-- The restricted squares of §18.4 [sec:compressions] along the warm stage from Proposition 19
[pr:warm] and the drift of the squares: start, stages and joins for each of the two bases, on the
tests of the warm stage intersected with one drift test per stage. -/
theorem edgeSets_of_warm (hw : EdgeLateStmt) (hd : EdgeDriftStmt) : EdgeSetsStmt := by
  classical
  intro B B₀ Cc hB hB₀
  obtain ⟨d₁, Bs, CP, hd₁, hBs, hCP, hw⟩ := hw B B₀ Cc hB hB₀
  obtain ⟨d₂, Cr, hd₂, hd₂8, hCr, hroot⟩ := edgeFree_root B B₀ hB hB₀
  obtain ⟨r₀, hroot⟩ := Filter.eventually_atTop.1 hroot
  refine ⟨min d₁ d₂, Bs, CP, lt_min hd₁ hd₂, hBs, hCP, fun Ab hAb Mo => ?_⟩
  obtain ⟨Cx, Cm, Cv, hCx, hw⟩ := hw Ab hAb Mo
  refine ⟨Cx, Cm, Cv, hCx, fun DS aρ CF hDS haρ hCF => ?_⟩
  obtain ⟨aS, bS, L₀s, haS, hbS, hb1, hL₀s, hw⟩ := hw (DS + 1) aρ CF (by linarith) haρ hCF
  refine ⟨aS, bS, max L₀s 1, haS, hbS, hb1, lt_max_of_lt_left hL₀s, fun L₀ hL₀ => ?_⟩
  have hL1 : 1 ≤ L₀ := (le_max_right _ _).trans hL₀
  -- the constants, in the order `C_I, C_b`, `C_E`, `H_s`, `H₀, H₁, H₂`, `C₁`
  obtain ⟨ϑ, C, Ag, u₁, hϑ, hw⟩ := hw L₀ ((le_max_left _ _).trans hL₀)
  obtain ⟨CI, Cb, hCI, hCb, hI⟩ := tr_inputs CP B₀ hCP (by linarith)
  obtain ⟨u₂, hI⟩ := hI Ab ϑ hAb hϑ
  obtain ⟨CE, hCE, hT⟩ := hd (1 / 8) (max 1 Cr) CP CI Cb ϑ (by norm_num)
    (lt_max_of_lt_left one_pos) hCP hCI hCb hϑ
  obtain ⟨Ag', u₃, hT⟩ := hT Ab B₀ (DS + 1) aρ L₀ hAb (by linarith) (by linarith) haρ hL1
  obtain ⟨Hs, hHs, hSt⟩ := capStart_caps CP CI Cb ϑ hCP hϑ
  obtain ⟨H₀, H₁, H₂, u₄, hH₀, hH₁, hH₂, hR⟩ :=
    capRatios_stage Ab CP CI Cb CE (2 * L₀) ϑ Hs hAb hCP hCE (by linarith) hϑ
  obtain ⟨u₅, hSt⟩ := hSt Ab H₀ H₁ H₂ hAb hH₀ hH₁ hH₂
  have hH₀1 := hHs.trans hH₀
  have hH₁1 := hHs.trans hH₁
  have hH₂1 := hHs.trans hH₂
  obtain ⟨C₁, u₆, hC₁, hTS⟩ :=
    capStart_sets Ab CP CI Cb ϑ H₀ H₁ H₂ hAb hCP hϑ hH₀1 hH₁1 hH₂1
  obtain ⟨u₇, hRe⟩ := capRestart_join Ab (B₀ + 1) C aS bS Cc C₁ H₀ H₁ H₂ hAb haS hbS hb1 hC₁
    hH₀1 hH₁1 hH₂1
  obtain ⟨u₈, hba⟩ := capStart_base Ab 1 hAb
  refine ⟨ϑ, C, C₁, max (max Ag Ag') 1,
    max (max (max r₀ u₁) (max u₂ u₃)) (max (max u₄ u₅) (max (max u₆ u₇) (max u₈ 2))),
    hϑ, hC₁, ?_⟩
  intro u 𝔟 M T d hu hpar l _ m hbp n Ωs _ P _ g hg Fam hF hdF hcF N k hdiv
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨g0, g1⟩, g2, g3⟩, ⟨g4, g5⟩, ⟨g6, g7⟩, g8, g9⟩ := hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := id hpar
  have hpar₁ : EdgeParams B d₁ u M T d := ⟨p1, p2, p3.trans (min_le_left _ _), p4, p5, p6⟩
  have hpar₂ : EdgeParams B d₂ u M T d := ⟨p1, p2, p3.trans (min_le_right _ _), p4, p5, p6⟩
  have hd8 : d ≤ 1 / 8 := (p3.trans (min_le_right _ _)).trans hd₂8
  obtain ⟨hγ, hγu, h𝔟, h𝔟2, hub, hl, hl63, hlB, hm⟩ := id hbp
  -- the free root
  obtain ⟨m', hm', y1, y2, y3, -⟩ := hroot u g0 M T d hpar₂ l hl hl63 hlB
  obtain rfl : m' = m := freeRoot_unique l (4 - d) (edgeVar M T) hγ hm' hm
  have hY : 0 < m'.im := by linarith
  have hrp : RootPt (1 / 8) (max 1 Cr) u m' := by
    have h1 : 1 ≤ max 1 Cr := le_max_left _ _
    refine ⟨y1, ?_, y3.trans ?_⟩
    · nlinarith
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hn) (by linarith : 0 ≤ Ab)
    linarith
  -- the volume and the mesh
  have hl2 : u ≤ (l : ℝ) ^ 2 := by
    have h1 : u ≤ u ^ 63 := le_self_pow₀ hu1 (by norm_num)
    have h2 : edgeVar M T * (l : ℝ) ^ 2 ≤ 1 * (l : ℝ) ^ 2 := by
      gcongr
      nlinarith
    linarith
  have hl1 : 1 ≤ (l : ℝ) ^ 2 := hu1.trans hl2
  have hmesh : ∀ A' : ℝ, A' ≤ max (max Ag Ag') 1 → g.MeshCond ((l : ℝ) ^ 2) A' := fun A' hA' =>
    le_trans hg (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith))
  have hmesh1 : g.mesh ≤ u⁻¹ := by
    refine (hmesh 1 (le_max_right _ _)).trans ?_
    rw [Real.rpow_neg_one]
    exact inv_anti₀ hu0 hl2
  intro γ ρ
  obtain ⟨Start, hw⟩ := hw u 𝔟 M T d g1 hpar₁ l m' hbp n Ωs P g
    (hmesh Ag ((le_max_left _ _).trans (le_max_left _ _))) Fam hF hdF hcF N k hdiv
  obtain ⟨T', hTT, hTp⟩ := hT u γ 𝔟 g3 l (4 - d) m' (by linarith) (by linarith) hbp hrp n Ωs P g
    (hmesh Ag' ((le_max_right _ _).trans (le_max_left _ _))) N k hdiv
  refine ⟨Start, fun κc => ?_⟩
  obtain ⟨Tests, hTc, hTw⟩ := hw κc
  -- the tests of the warm stage with one drift test per stage
  refine ⟨fun c j => Tests c j ∩ if j < N then T' (stageCorrE' c) j else Set.univ, ?_, ?_⟩
  · intro c c' j ω h
    have h1 := hTc c c' j ω h
    have h2 := testCausal'_of_E (κ := κc) hTT c c' j ω h
    by_cases hj : j < N
    · simp only [hj, ite_true]
      exact and_congr h1 h2
    · simp only [hj, ite_false]
      exact and_congr h1 Iff.rfl
  intro c hΦ hV hA hG
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hTw c hΦ hV hA hG
  obtain ⟨hkm, hkn, hk0, hkN, hkL⟩ := hdiv
  have hs : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
  have hTp := hTp (stageCorrE' c) ⟨hs, fun j => stageCorrE'_measurable k c hΦ hV j⟩
  have hp0 : 0 ≤ u ^ (-(DS + 1)) := Real.rpow_nonneg hu0.le _
  have hrate := setsWarm_rate g9 DS
  refine ⟨by linarith, w2, fun j => (w3 j).inter ?_, fun j hj => ?_, fun j hj ω hω => ?_,
    fun ω hω => w6 ω (setsWarm_reached _ _ _ _ _ hω).1⟩
  · split_ifs with hj
    · exact (hTp j hj).1
    · exact MeasurableSet.univ
  · refine stb_jfb_le hrate
      (stb_jfb_mono ?_ (stb_jfb_union hp0 hp0 (w4 j hj) (hTp j hj).2.1))
    rintro ω ⟨h1, h2⟩
    by_cases h3 : ω ∈ T' (stageCorrE' c) j
    · refine Or.inl ⟨(setsWarm_reached _ _ _ _ _ h1).1, fun h4 => h2 ⟨h4, ?_⟩⟩
      simpa only [hj, ite_true] using h3
    · exact Or.inr h3
  -- the reached histories
  obtain ⟨hω1, hω2⟩ := setsWarm_reached _ _ _ _ _ hω
  obtain ⟨hpre, hlate⟩ := w5 j hj ω hω1
  refine ⟨hpre, hlate, ?_⟩
  obtain ⟨hJ, hD, hP⟩ := hpre
  simp only [stageData', stagePre'] at hJ hD hP hA hG ⊢
  have hωT : ∀ j' < j, ω ∈ T' (stageCorrE' c) j' := fun j' hj' => by
    have hjN : j' < N := by omega
    simpa only [hjN, ite_true] using hω2 j' hj'
  -- the inputs at every node and incoming state
  have hdE : ∀ i, k 0 ≤ i → i ≤ k j →
      TrInputs (stageDataE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω i) u 𝔟 CP CI Cb ϑ :=
    fun i hi hi' => hI u 𝔟 g2 h𝔟 h𝔟2 hub l hlB _ _ _ _ m' _ _ _ C
      (setsWarm_dataRoot (4 - d) u γ 𝔟 ρ m' g hs hkm hγ hu0 hY h𝔟1 ω hi
        (setsWarm_y_pos h𝔟1 hϑ (hD i hi hi'))) (hD i hi hi').1 (hD i hi hi').2.1
      (twBflat_le_twB hu0)
  have hrt : ∀ j' ≤ j,
      (stagePreRootE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j').isSome ∧
      RootState (stagePreE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j') := fun j' hj' =>
    setsWarm_preRoot (4 - d) u γ 𝔟 ρ m' g hs hkm hγ hu0 hY h𝔟1 ω j'
      (setsWarm_y_pos h𝔟1 hϑ (hP j' hj').1)
  have hpE : ∀ j' ≤ j,
      TrInputs (stagePreE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j') u 𝔟 CP CI Cb ϑ :=
    fun j' hj' => hI u 𝔟 g2 h𝔟 h𝔟2 hub l hlB _ _ _ _ m' _ _ _ C (hrt j' hj').2
      (hP j' hj').1.1 (hP j' hj').1.2.1 (twBflat_le_twB hu0)
  -- the clock
  have htm : ∀ a b, a ≤ b → gridTime g a ≤ gridTime g b := fun a b h => stb_time_mono g h
  obtain ⟨vlo, hvlo⟩ : ∃ v, v = driftVlo u γ m'.im := ⟨_, rfl⟩
  have hr0 : ∀ s, 0 < m'.im ^ 2 * remVar γ s := fun s => by unfold remVar; positivity
  have hvlo0 : 0 < vlo := by
    have := hr0 (60 * Real.log u)
    rw [hvlo]; unfold driftVlo; linarith
  have hβup : ∀ s, 0 ≤ s → m'.im ^ 2 * remVar γ s ≤ u ^ (-(1 / 2 : ℝ)) := fun s h =>
    setsWarm_beta_le hu1 hγ hγu hY y2 h
  have hβlo : ∀ i, i ≤ k N → vlo ≤ m'.im ^ 2 * remVar γ (gridTime g i) := fun i hi => by
    have h1 : m'.im ^ 2 * remVar γ (60 * Real.log u) ≤ m'.im ^ 2 * remVar γ (gridTime g i) := by
      have h2 : gridTime g i ≤ 60 * Real.log u := hkN ▸ htm _ _ hi
      unfold remVar
      gcongr
    have h2 := hr0 (60 * Real.log u)
    rw [hvlo]; unfold driftVlo; linarith
  have hkjN : ∀ i, i ≤ k j → i ≤ k N := fun i h => h.trans (hkm.monotone hj)
  -- the tests of the squares for one base, by induction over the joins
  have hmain : ∀ Ξ : ℝ, CapBase u 𝔟 Ξ →
      (∀ i, k 0 ≤ i → i ≤ k j →
        TrSets (stageDataE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω i) Ξ C₁) ∧
      ∀ j' ≤ j, TrSets (stagePreE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j') Ξ C₁ := by
    intro Ξ hΞ
    have hΞ1 : 1 ≤ Ξ := (hba u 𝔟 Ξ g8 h𝔟 h𝔟2 hub hΞ).1
    have hq : ∀ (d' : RespData l) (q q' : ℝ), 0 < d'.β → q ≤ q' →
        TrCaps d' Ξ H₀ H₁ H₂ q vlo → TrCaps d' Ξ H₀ H₁ H₂ q' vlo := fun d' q q' h1 h2 h3 =>
      TrCaps.mono hΞ1 (by linarith) (by linarith) (by linarith) h1 hvlo0 h2 h3
    have hpS : ∀ j' ≤ j,
        TrCaps (stagePreE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j') Ξ H₀ H₁ H₂ 0.55 vlo →
        TrSets (stagePreE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j') Ξ C₁ := by
      intro j' hj' hcap
      have hβ := setsWarm_pre_beta (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j'
      exact hTS u 𝔟 Ξ g6 h𝔟 h𝔟2 hub hΞ l _ (hpE j' hj')
        (by rw [hβ]; exact hβup _ (stb_time_nonneg g _)) vlo hvlo0
        (by rw [hβ]; exact hβlo _ (hkm.monotone (hj'.trans hj)))
        (hq _ _ _ (hpE j' hj').2.1 (by norm_num) hcap)
    have hbig := setsWarm_induct
      (D := stageDataE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω)
      (Pre := stagePreE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω) (k := k) (J := j)
      (fun q d' => TrCaps d' Ξ H₀ H₁ H₂ q vlo)
      (hSt u 𝔟 Ξ g5 h𝔟 h𝔟2 hub hΞ l _ (hpE 0 (Nat.zero_le _)) hJ vlo hvlo0)
      (fun j' hj' hcap => by
        -- the restart at join `j'`
        have hcj : j' ≤ N := hj'.trans hj
        have hsj : dExp * Real.log 𝔟 ≤ gridTime g (k j') :=
          hk0 ▸ htm _ _ (hkm.monotone (Nat.zero_le _))
        have hR2 : capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j')) ≤ 𝔟 ^ dExp := by
          refine max_le (Real.one_le_rpow h𝔟1.le (by norm_num [dExp])) ?_
          exact mul_le_of_le_one_right (Real.rpow_nonneg h𝔟.le _)
            (Real.exp_le_one_iff.2 (by linarith))
        have hA0 : 0 < twA u 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j')) := by
          unfold twA; positivity
        have hEeq : stageCorrE' c j' ω = cellEtot (c.cell j') (c.V j' ω) (c.Φ j' ω) :=
          stageCorrE'_eq_cellEtot c j' ω fun i => ((hA j' ω hcj) i).1.1
        obtain ⟨hok, hc1⟩ := hRe u 𝔟 Ξ g7 h𝔟 h𝔟2 hub hΞ l hl hlB _ (le_max_left _ _) hR2 _ _ _ _
          _ _ (hrt j' hj').2 (hP j' hj').2 hA0 κc (c.cell j') (c.V j' ω) (c.Φ j' ω)
          (hG j' ω hcj) (hA j' ω hcj) (hpS j' hj' hcap) vlo hvlo0 hcap
        rw [← hEeq] at hok hc1
        have hjoin := setsWarm_join (4 - d) u γ 𝔟 ρ m' g hs hkm hγ hu0 hY ω j'
          (hrt j' hj').1 hok
        rw [hjoin]
        exact hc1)
      (fun j' hj' hcap => by
        -- one stage: the drift on the tests and the recovery of the ratios
        have hjN : j' < N := by omega
        have hlt : k j' < k (j' + 1) := hkm (Nat.lt_succ_self _)
        have hk01 : k 0 ≤ k j' := hkm.monotone (Nat.zero_le _)
        have hle : k (j' + 1) ≤ k j := hkm.monotone hj'
        have hrun : ∀ i, k j' ≤ i → i < k (j' + 1) →
            stageRunDataE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j' i =
              stageDataE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω i := fun i h1 h2 =>
          stageRunDataE_eq_data (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k hkm ω j' i h1 h2
        have hrpre := stageRunDataE_eq_pre (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j'
        have hin : ∀ i, k j' ≤ i → i ≤ k (j' + 1) →
            TrInputs (stageRunDataE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j' i) u 𝔟
              CP CI Cb ϑ := by
          intro i h1 h2
          rcases h2.lt_or_eq with h | h
          · rw [hrun i h1 h]; exact hdE i (hk01.trans h1) (h2.trans hle)
          · subst h; rw [hrpre]; exact hpE _ hj'
        have hdr := (hTp j' hjN).2.2 ω (hωT j' hj') hin
        rw [← hvlo] at hdr
        have hlen := hkL j' hjN
        have hra := hR u 𝔟 Ξ g4 h𝔟 h𝔟2 hub hΞ l
          (stageRunDataE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) k ω j') (gridTime g)
          (k j') (k (j' + 1)) vlo hlt.le hvlo0
          (fun i _ _ => ⟨htm _ _ (Nat.le_succ i), (stb_step_le_mesh g i).trans hmesh1⟩)
          hlen.2
          (fun i h1 h2 => ⟨hin i h1 h2, by rw [setsWarm_run_m, setsWarm_run_m], by
            rw [setsWarm_run_beta, setsWarm_run_beta]
            exact setsWarm_clock _ _ _ _, by
            rw [setsWarm_run_beta]
            exact hβup _ (stb_time_nonneg g i)⟩)
          hdr (by rw [hrun _ le_rfl hlt]; exact hcap)
        refine ⟨fun i h1 h2 => ?_, ?_⟩
        · have := hra.1 i h1 h2.le
          rwa [hrun i h1 h2] at this
        · have := hra.2 (k (j' + 1)) hlt.le le_rfl (hL1.trans hlen.1)
          rwa [hrpre] at this)
      (fun j' hj' hcap => hq _ _ _ (hdE _ (hkm.monotone (Nat.zero_le _)) (hkm.monotone hj')).2.1
        (by norm_num) hcap)
    refine ⟨fun i hi hi' => ?_, fun j' hj' => hpS j' hj' (hbig.1 j' hj')⟩
    have hβ := setsWarm_data_beta (4 - d) u γ 𝔟 ρ m' g (stageCorrE' c) ω hi
    exact hTS u 𝔟 Ξ g6 h𝔟 h𝔟2 hub hΞ l _ (hdE i hi hi')
      (by rw [hβ]; exact hβup _ (stb_time_nonneg g _)) vlo hvlo0
      (by rw [hβ]; exact hβlo i (hkjN i hi')) (hbig.2 i hi hi')
  exact ⟨fun i hi hi' Ξ hΞ => (hmain Ξ hΞ).1 i hi hi', fun j' hj' Ξ hΞ => (hmain Ξ hΞ).2 j' hj'⟩

end AndersonEdge
