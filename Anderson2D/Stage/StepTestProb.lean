module

public import Anderson2D.Stage.StepTests
public import Anderson2D.Stage.BaseAnalytic
public import Anderson2D.Stage.BaseAnalyticQ
public import Anderson2D.Stage.BaseExpand

/-!
# The node layer of the scalar and smoothing stage tests

The stopped tests of a stage are causal and their observables are Borel; the tests are measurable
for the past at the end of the stage when the observables are regular in the potential at the
nodes before the stop; at a node where the node condition holds, the base of the next stage
satisfies the hypotheses of Proposition 7 [cl:out].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Causality of the stage tests -/

section Causal

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The last join of a node of stage `j` is `j`. -/
private theorem stp_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- The stop of stage `j` reads the node condition only at the nodes `k_j + r`,
`r < k_{j+1} − k_j`. -/
theorem stepTestProb_stop_congr {OK OK' : ℕ → Prop} (k : ℕ → ℕ) (j : ℕ)
    (h : ∀ r, r < k (j + 1) - k j → (OK (k j + r) ↔ OK' (k j + r))) :
    stageStop OK k j = stageStop OK' k j := by
  classical
  have hP : ∀ r, (r < k (j + 1) - k j ∧ ¬ OK (k j + r)) ↔
      (r < k (j + 1) - k j ∧ ¬ OK' (k j + r)) := fun r =>
    ⟨fun h' => ⟨h'.1, fun h'' => h'.2 ((h r h'.1).2 h'')⟩,
      fun h' => ⟨h'.1, fun h'' => h'.2 ((h r h'.1).1 h'')⟩⟩
  unfold stageStop
  by_cases hex : ∃ r, r < k (j + 1) - k j ∧ ¬ OK (k j + r)
  · have hex' : ∃ r, r < k (j + 1) - k j ∧ ¬ OK' (k j + r) :=
      let ⟨r, hr⟩ := hex; ⟨r, (hP r).1 hr⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hex')]
    refine le_antisymm (Nat.find_min' _ ((hP _).2 (Nat.find_spec hex')))
      (Nat.find_min' _ ((hP _).1 (Nat.find_spec hex)))
  · have hex' : ¬ ∃ r, r < k (j + 1) - k j ∧ ¬ OK' (k j + r) :=
      fun ⟨r, hr⟩ => hex ⟨r, (hP r).2 hr⟩
    rw [dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hex')]

/-- The stop of stage `j` is at most the length `k_{j+1} − k_j` of the stage. -/
theorem stepTestProb_stop_le (OK : ℕ → Prop) (k : ℕ → ℕ) (j : ℕ) :
    stageStop OK k j ≤ k (j + 1) - k j := by
  classical
  unfold stageStop
  split_ifs with hex
  · exact (Nat.find_spec hex).1.le
  · exact le_rfl

/-- Before the stop every node condition of the stage holds. -/
theorem stepTestProb_stop_ok (OK : ℕ → Prop) (k : ℕ → ℕ) (j : ℕ) {r : ℕ}
    (hr : r < stageStop OK k j) : OK (k j + r) := by
  classical
  by_contra hno
  have hK : r < k (j + 1) - k j := hr.trans_le (stepTestProb_stop_le OK k j)
  have hex : ∃ r, r < k (j + 1) - k j ∧ ¬ OK (k j + r) := ⟨r, hK, hno⟩
  have h := Nat.find_min' hex ⟨hK, hno⟩
  unfold stageStop at hr
  rw [dite_eq_left_of_eq_true (eq_true hex)] at hr
  omega

/-- A stop before the end of the stage is at a node where the node condition fails. -/
theorem stepTestProb_stop_fail (OK : ℕ → Prop) (k : ℕ → ℕ) (j : ℕ)
    (hlt : stageStop OK k j < k (j + 1) - k j) : ¬ OK (k j + stageStop OK k j) := by
  classical
  unfold stageStop at hlt ⊢
  split_ifs at hlt ⊢ with hex
  · exact (Nat.find_spec hex).2
  · omega

/-- A node `k_j + r` of the stage is before the stop exactly when the node condition holds at
`k_j, …, k_j + r`. -/
theorem stepTestProb_lt_stop_iff (OK : ℕ → Prop) (k : ℕ → ℕ) (j : ℕ) {r : ℕ}
    (hr : r < k (j + 1) - k j) :
    r < stageStop OK k j ↔ ∀ r' ≤ r, OK (k j + r') := by
  constructor
  · intro h r' hr'
    exact stepTestProb_stop_ok OK k j (lt_of_le_of_lt hr' h)
  · intro h
    by_contra hle
    have hle := not_lt.1 hle
    have hlt : stageStop OK k j < k (j + 1) - k j := lt_of_le_of_lt hle hr
    exact stepTestProb_stop_fail OK k j hlt (h _ hle)

/-- The installed correction at join `j` reads the family only at join `j`. -/
private theorem stp_corrE_congr {Ω κ : Type*} (c c' : StageCorr l Ω κ) (hcell : c.cell = c'.cell)
    (j : ℕ) (ω : Ω) (hV : c.V j ω = c'.V j ω) (hΦ : c.Φ j ω = c'.Φ j ω) :
    stageCorrE c j ω = stageCorrE c' j ω := by
  simp only [stageCorrE, hcell, hV, hΦ]

/-- On stage `j` the base matrix, the root and the process read the correction family only at
joins `≤ j`. -/
theorem stepTestProb_node_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (hcell : c.cell = c'.cell) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    stageBase m.im c ω (j + 1) = stageBase m.im c' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRoot E 𝔪 𝔟 ρ m g c k ω i = stageRoot E 𝔪 𝔟 ρ m g c' k ω i ∧
      stageData E 𝔪 𝔟 ρ m g c k ω i = stageData E 𝔪 𝔟 ρ m g c' k ω i := by
  have hE : ∀ j' ≤ j, stageCorrE c j' ω = stageCorrE c' j' ω := fun j' hj' =>
    stp_corrE_congr c c' hcell j' ω (h j' hj').1 (h j' hj').2
  have hB : ∀ j'' ≤ j + 1, stageBase m.im c ω j'' = stageBase m.im c' ω j'' := by
    intro j'' hj''
    unfold stageBase
    rw [Finset.sum_congr rfl fun j' hj' => hE j' (by have := Finset.mem_range.1 hj'; omega)]
  have hR := (stagePre_causal E 𝔪 𝔟 ρ m g c c' hcell k ω j fun j' hj' => h j' hj'.le).1
  have hP : ∀ ν, stagePost E 𝔪 𝔟 m g c k ω j ν = stagePost E 𝔪 𝔟 m g c' k ω j ν := by
    intro ν
    have hpre : ∀ ν, stagePreOf E 𝔪 m g c k ω j ν = stagePreOf E 𝔪 m g c' k ω j ν := fun ν => by
      simp only [stagePreOf, hB j (Nat.le_succ j)]
    unfold stagePost
    rw [hpre, hE j le_rfl]
  refine ⟨hB (j + 1) le_rfl, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := stp_lastJoin hk hi hi'
  refine ⟨?_, stageData_causal E 𝔪 𝔟 ρ m g c c' hcell k hk ω j i hi hi' h⟩
  simp only [stageRoot, hk0, ↓reduceIte, hlj, hR, hP, hB (j + 1) le_rfl]

/-- The local state of stage `j` at a node of the stage reads the correction family only at joins
`≤ j`. -/
theorem stepTestProb_local_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (hcell : c.cell = c'.cell) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) (i : ℕ) (hi : k j ≤ i)
    (hi' : i < k (j + 1)) :
    stageLocal E 𝔪 𝔟 ρ m g c k ω j i = stageLocal E 𝔪 𝔟 ρ m g c' k ω j i ∧
    (∀ X, stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i = stageObsFn E 𝔪 𝔟 ρ m g c' k ω j X i) := by
  obtain ⟨hB, hN⟩ := stepTestProb_node_causal E 𝔪 𝔟 ρ m g c c' hcell k hk ω j h
  obtain ⟨hR, hD⟩ := hN i hi hi'
  have hL : stageLocal E 𝔪 𝔟 ρ m g c k ω j i = stageLocal E 𝔪 𝔟 ρ m g c' k ω j i := by
    funext Z
    simp only [stageLocal, hB, hR]
  refine ⟨hL, fun X => ?_⟩
  funext Z
  simp only [stageObsFn, hD, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The generic test of a stage reads the node condition and the observables only at the nodes
of the stage. -/
theorem stepTestProb_stageTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) → ∀ X,
      stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i = stageObsFn E 𝔪 𝔟 ρ m g c' k ω j X i) :
    StageTestOK E 𝔪 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j ↔
      StageTestOK E 𝔪 𝔟 ρ m g c' k OK' obs obsχ tol tolχ ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X) ω k₁ k₂ =
        gridPrimitive g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c' k ω j X) ω k₁ k₂ := by
    intro X k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  have hchaos : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j → ∀ a a',
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace)) =
      ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFn E 𝔪 𝔟 ρ m g c' k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFn E 𝔪 𝔟 ρ m g c' k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace) := by
    intro X k₁ k₂ h1 h2 a a'
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  unfold StageTestOK
  simp only [← hτ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun X hX k₁ k₂ hk₁ hk₂ hk₃ => ?_, fun X hX k₁ k₂ hk₁ hk₂ hk₃ a a' => ?_⟩
    · rw [← hprim X k₁ k₂ hk₁ hk₃]
      exact h2 X hX k₁ k₂ hk₁ hk₂ hk₃
    · rw [← hchaos X k₁ k₂ hk₁ hk₃ a a']
      exact h3 X hX k₁ k₂ hk₁ hk₂ hk₃ a a'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun X hX k₁ k₂ hk₁ hk₂ hk₃ => ?_, fun X hX k₁ k₂ hk₁ hk₂ hk₃ a a' => ?_⟩
    · rw [hprim X k₁ k₂ hk₁ hk₃]
      exact h2 X hX k₁ k₂ hk₁ hk₂ hk₃
    · rw [hchaos X k₁ k₂ hk₁ hk₃ a a']
      exact h3 X hX k₁ k₂ hk₁ hk₂ hk₃ a a'

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The inverse test of a stage reads the node condition and `𝒦` only at the nodes of the
stage. -/
theorem stepTestProb_invTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop) (L₀ tol : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) →
      stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs i = stageObsFn E 𝔪 𝔟 ρ m g c' k ω j kObs i) :
    InvTestOK E 𝔪 𝔟 ρ m g c k OK L₀ tol ω j ↔ InvTestOK E 𝔪 𝔟 ρ m g c' k OK' L₀ tol ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs) ω k₁ k₂ =
        gridPrimitive g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c' k ω j kObs) ω k₁ k₂ := by
    intro k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega)]
  unfold InvTestOK
  simp only [← hτ]
  constructor
  · intro h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
    rw [← hprim k₁ k₂ hk₁ hk₃]
    exact h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
  · intro h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
    rw [hprim k₁ k₂ hk₁ hk₃]
    exact h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin

end Causal

/-! ### Borel measurability of the base step and of the stage process -/

/-- Matrices over a σ-compact space form a σ-compact space. -/
private theorem stp_matSigma {m n α : Type*} [Finite m] [Finite n] [TopologicalSpace α]
    [SigmaCompactSpace α] : SigmaCompactSpace (Matrix m n α) :=
  inferInstanceAs (SigmaCompactSpace (m → n → α))

/-- Matrices over a pseudo-metrizable space form a pseudo-metrizable space. -/
private theorem stp_matMetr {m n α : Type*} [Finite m] [Finite n] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix m n α) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → α))

/-- Matrices over a second-countable space form a second-countable space. -/
private theorem stp_matSecond {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [SecondCountableTopology α] : SecondCountableTopology (Matrix m n α) :=
  inferInstanceAs (SecondCountableTopology (m → n → α))

attribute [local instance] stp_matSigma stp_matMetr stp_matSecond

/-- A map that is continuous on each set of a countable cover by compact sets. -/
def stepTestProb_pwc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∃ S : Set (Set X), S.Countable ∧ (∀ K ∈ S, IsCompact K ∧ ContinuousOn f K) ∧
    ∀ x, ∃ K ∈ S, x ∈ K

section PwC

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous map on a σ-compact space is piecewise continuous. -/
private theorem stp_pwc_of_continuous [SigmaCompactSpace X] {f : X → Y} (hf : Continuous f) :
    stepTestProb_pwc f :=
  ⟨Set.range (compactCovering X), Set.countable_range _,
    by rintro _ ⟨n, rfl⟩; exact ⟨isCompact_compactCovering X n, hf.continuousOn⟩,
    fun x => ⟨_, ⟨_, rfl⟩, (exists_mem_compactCovering x).choose_spec⟩⟩

/-- A continuous map after a piecewise continuous map. -/
private theorem stepTestProb_pwc.comp_cont {f : X → Y} {g : Y → Z} (hf : stepTestProb_pwc f)
    (hg : Continuous g) :
    stepTestProb_pwc fun x => g (f x) := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  exact ⟨S, hS, fun K hK' => ⟨(hK K hK').1, hg.comp_continuousOn (hK K hK').2⟩, hc⟩

/-- A piecewise continuous map after a piecewise continuous map. -/
private theorem stepTestProb_pwc.comp [T2Space X] [T2Space Y] {f : X → Y} {g : Y → Z}
    (hf : stepTestProb_pwc f) (hg : stepTestProb_pwc g) : stepTestProb_pwc fun x => g (f x) := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  obtain ⟨T, hT, hL, hd⟩ := hg
  refine ⟨Set.image2 (fun K L => K ∩ f ⁻¹' L) S T, hS.image2 hT _, ?_, fun x => ?_⟩
  · rintro _ ⟨K, hK', L, hL', rfl⟩
    have hcl : IsClosed (K ∩ f ⁻¹' L) :=
      (hK K hK').2.preimage_isClosed_of_isClosed (hK K hK').1.isClosed (hL L hL').1.isClosed
    exact ⟨(hK K hK').1.of_isClosed_subset hcl Set.inter_subset_left,
      (hL L hL').2.comp ((hK K hK').2.mono Set.inter_subset_left) fun x hx => hx.2⟩
  · obtain ⟨K, hK', hx⟩ := hc x
    obtain ⟨L, hL', hy⟩ := hd (f x)
    exact ⟨_, ⟨K, hK', L, hL', rfl⟩, hx, hy⟩

/-- The pair of two piecewise continuous maps. -/
private theorem stepTestProb_pwc.prodMk [T2Space X] {f : X → Y} {g : X → Z}
    (hf : stepTestProb_pwc f)
    (hg : stepTestProb_pwc g) :
    stepTestProb_pwc fun x => (f x, g x) := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  obtain ⟨T, hT, hL, hd⟩ := hg
  refine ⟨Set.image2 (· ∩ ·) S T, hS.image2 hT _, ?_, fun x => ?_⟩
  · rintro _ ⟨K, hK', L, hL', rfl⟩
    exact ⟨(hK K hK').1.inter (hL L hL').1,
      ((hK K hK').2.mono Set.inter_subset_left).prodMk ((hL L hL').2.mono Set.inter_subset_right)⟩
  · obtain ⟨K, hK', hx⟩ := hc x
    obtain ⟨L, hL', hy⟩ := hd x
    exact ⟨_, ⟨K, hK', L, hL', rfl⟩, hx, hy⟩

/-- An open set of a pseudo-metrizable space is a countable union of closed sets. -/
private theorem stp_open_closed [TopologicalSpace.PseudoMetrizableSpace X] {U : Set X}
    (hU : IsOpen U) : ∃ T : Set (Set X), T.Countable ∧ (∀ t ∈ T, IsClosed t) ∧ U = ⋃₀ T := by
  obtain ⟨T, hTo, hT, hUc⟩ := hU.isClosed_compl.isGδ
  refine ⟨compl '' T, hT.image _, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hTo t ht).isClosed_compl
  · rw [← compl_compl U, hUc, Set.compl_sInter]

/-- A map that is continuous on a closed set and on an open set that cover the space. -/
private theorem stp_pwc_of_cover [SigmaCompactSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {f : X → Y} {A B : Set X} (hA : IsClosed A) (hB : IsOpen B) (hAB : ∀ x, x ∈ A ∨ x ∈ B)
    (fA : ContinuousOn f A) (fB : ContinuousOn f B) : stepTestProb_pwc f := by
  obtain ⟨T, hT, hTc, rfl⟩ := stp_open_closed hB
  refine ⟨Set.range (fun n => compactCovering X n ∩ A) ∪
    Set.image2 (fun n t => compactCovering X n ∩ t) Set.univ T,
    (Set.countable_range _).union (Set.countable_univ.image2 hT _), ?_, fun x => ?_⟩
  · rintro _ (⟨n, rfl⟩ | ⟨n, -, t, ht, rfl⟩)
    · exact ⟨(isCompact_compactCovering X n).inter_right hA, fA.mono Set.inter_subset_right⟩
    · exact ⟨(isCompact_compactCovering X n).inter_right (hTc t ht),
        fB.mono (Set.inter_subset_right.trans (Set.subset_sUnion_of_mem ht))⟩
  · obtain ⟨n, hn⟩ := exists_mem_compactCovering x
    rcases hAB x with h | ⟨t, ht, hxt⟩
    · exact ⟨_, Or.inl ⟨n, rfl⟩, hn, h⟩
    · exact ⟨_, Or.inr ⟨n, trivial, t, ht, rfl⟩, hn, hxt⟩

/-- The inverse of a normed field with proper topology is piecewise continuous. -/
private theorem stp_pwc_inv {𝕜 : Type*} [NormedField 𝕜] [ProperSpace 𝕜] :
    stepTestProb_pwc fun z : 𝕜 => z⁻¹ :=
  stp_pwc_of_cover (A := {0}) (B := {0}ᶜ) isClosed_singleton isOpen_compl_singleton
    (fun _ => em _) (Set.subsingleton_singleton.continuousOn _) continuousOn_inv₀

/-- The inverse of a piecewise continuous complex matrix. -/
private theorem stepTestProb_pwc.matInv [T2Space X] {n : Type*} [Fintype n] [DecidableEq n]
    {f : X → Matrix n n ℂ} (hf : stepTestProb_pwc f) : stepTestProb_pwc fun x => (f x)⁻¹ := by
  have h := ((hf.comp_cont (continuous_id.matrix_det)).comp stp_pwc_inv).prodMk
    (hf.comp_cont (continuous_id.matrix_adjugate))
  have h2 := h.comp_cont (g := fun p : ℂ × Matrix n n ℂ => p.1 • p.2)
    (continuous_fst.smul continuous_snd)
  convert h2 using 2 with x
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

/-- A piecewise continuous map is Borel. -/
private theorem stepTestProb_pwc.measurable [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : stepTestProb_pwc f) : Measurable f := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  refine measurable_of_isClosed fun F hF => ?_
  have h : f ⁻¹' F = ⋃ K ∈ S, K ∩ f ⁻¹' F := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨K, hK', hxK⟩ := hc x
      exact ⟨K, hK', hxK, hx⟩
    · rintro ⟨_, _, _, hx⟩
      exact hx
  rw [h]
  exact MeasurableSet.biUnion hS fun K hK' =>
    ((hK K hK').2.preimage_isClosed_of_isClosed (hK K hK').1.isClosed hF).measurableSet

/-- The preimage of an open set intersected with a closed set under a piecewise continuous map
is σ-compact. -/
private theorem stepTestProb_pwc.sigma_preimage [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace X] {f : X → Y} (hf : stepTestProb_pwc f) {U F : Set Y}
    (hU : IsOpen U) (hF : IsClosed F) :
    IsSigmaCompact (f ⁻¹' (U ∩ F)) := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  have hpiece : ∀ K ∈ S, IsSigmaCompact (K ∩ f ⁻¹' (U ∩ F)) := by
    intro K hK'
    obtain ⟨W, hW, hWK⟩ := (continuousOn_iff'.1 (hK K hK').2) U hU
    obtain ⟨T, hT, hTc, rfl⟩ := stp_open_closed hW
    have hcl : IsClosed (K ∩ f ⁻¹' F) :=
      (hK K hK').2.preimage_isClosed_of_isClosed (hK K hK').1.isClosed hF
    have h : K ∩ f ⁻¹' (U ∩ F) = ⋃ t ∈ T, (K ∩ f ⁻¹' F) ∩ t := by
      ext x
      have := congrArg (x ∈ ·) hWK
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sUnion, eq_iff_iff] at this
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxK, hxU, hxF⟩
        obtain ⟨t, ht, hxt⟩ := (this.1 ⟨hxU, hxK⟩).1
        exact ⟨t, ht, ⟨hxK, hxF⟩, hxt⟩
      · rintro ⟨t, ht, ⟨hxK, hxF⟩, hxt⟩
        exact ⟨hxK, (this.2 ⟨⟨t, ht, hxt⟩, hxK⟩).1, hxF⟩
    rw [h]
    exact isSigmaCompact_biUnion hT fun t ht =>
      ((hK K hK').1.of_isClosed_subset (hcl.inter (hTc t ht))
        (Set.inter_subset_left.trans Set.inter_subset_left)).isSigmaCompact
  have h : f ⁻¹' (U ∩ F) = ⋃ K ∈ S, K ∩ f ⁻¹' (U ∩ F) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨K, hK', hxK⟩ := hc x
      exact ⟨K, hK', hxK, hx⟩
    · rintro ⟨_, _, _, hx⟩
      exact hx
  rw [h]
  exact isSigmaCompact_biUnion hS hpiece

/-- A σ-compact set of a Hausdorff space is Borel. -/
private theorem stp_sigma_meas [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- A σ-compact set intersected with a closed set is σ-compact. -/
private theorem stp_sigma_inter_closed {s F : Set X} (hs : IsSigmaCompact s) (hF : IsClosed F) :
    IsSigmaCompact (s ∩ F) := by
  obtain ⟨K, hK, rfl⟩ := hs
  rw [Set.iUnion_inter]
  exact isSigmaCompact_iUnion_of_isCompact _ fun n => (hK n).inter_right hF

/-- A compact set intersected with an open set of a pseudo-metrizable space is σ-compact. -/
private theorem stp_compact_inter_open [TopologicalSpace.PseudoMetrizableSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) : IsSigmaCompact (K ∩ U) := by
  obtain ⟨T, hT, hTc, rfl⟩ := stp_open_closed hU
  rw [Set.sUnion_eq_biUnion, Set.inter_iUnion₂]
  exact isSigmaCompact_biUnion hT fun t ht => (hK.inter_right (hTc t ht)).isSigmaCompact

/-- Selection of the unique solution: for a σ-compact solution set, the set of parameters with
exactly one solution is Borel, and so is the solution (a fixed value elsewhere). -/
private theorem stp_select [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (S : X → Y → Prop) (hS : IsSigmaCompact {y : X × Y | S y.1 y.2}) :
    MeasurableSet {x | ∃! v, S x v} ∧
      ∀ v₀ : Y, Measurable fun x => by
        classical exact if h : ∃! v, S x v then h.exists.choose else v₀ := by
  classical
  have hE : MeasurableSet {x | ∃ v, S x v} := by
    have h : {x | ∃ v, S x v} = Prod.fst '' {y : X × Y | S y.1 y.2} := by
      ext x
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨(x, v), hv, rfl⟩
      · rintro ⟨⟨x', v⟩, hv, rfl⟩
        exact ⟨v, hv⟩
    rw [h]
    exact stp_sigma_meas (hS.image continuous_fst)
  have hD : MeasurableSet {x | ∃ v v', S x v ∧ S x v' ∧ v ≠ v'} := by
    obtain ⟨K, hK, hKS⟩ := hS
    let f₁ : X × Y × Y → X × Y := fun y => (y.1, y.2.1)
    let f₂ : X × Y × Y → X × Y := fun y => (y.1, y.2.2)
    have hf₁ : Continuous f₁ := by fun_prop
    have hf₂ : Continuous f₂ := by fun_prop
    have hA : ∀ a b, IsCompact (f₁ ⁻¹' K a ∩ f₂ ⁻¹' K b) := fun a b =>
      (((hK a).image continuous_fst).prod (((hK a).image continuous_snd).prod
        ((hK b).image continuous_snd))).of_isClosed_subset
        (((hK a).isClosed.preimage hf₁).inter ((hK b).isClosed.preimage hf₂))
        (fun y hy => ⟨⟨_, hy.1, rfl⟩, ⟨_, hy.1, rfl⟩, ⟨_, hy.2, rfl⟩⟩)
    have hne : IsOpen {y : X × Y × Y | y.2.1 ≠ y.2.2} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    have h : {x | ∃ v v', S x v ∧ S x v' ∧ v ≠ v'} =
        Prod.fst '' ⋃ a, ⋃ b, (f₁ ⁻¹' K a ∩ f₂ ⁻¹' K b) ∩ {y | y.2.1 ≠ y.2.2} := by
      have hm : ∀ x v, S x v ↔ ∃ a, (x, v) ∈ K a := fun x v => by
        have := congrArg ((x, v) ∈ ·) hKS
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, eq_iff_iff] at this
        exact this.symm
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, f₁, f₂, Prod.exists]
      constructor
      · rintro ⟨v, v', hv, hv', hvv⟩
        obtain ⟨a, ha⟩ := (hm x v).1 hv
        obtain ⟨b, hb⟩ := (hm x v').1 hv'
        exact ⟨x, v, v', ⟨a, b, ⟨ha, hb⟩, hvv⟩, rfl⟩
      · rintro ⟨x', v, v', ⟨a, b, ⟨ha, hb⟩, hvv⟩, rfl⟩
        exact ⟨v, v', (hm x' v).2 ⟨a, ha⟩, (hm x' v').2 ⟨b, hb⟩, hvv⟩
    rw [h]
    exact stp_sigma_meas ((isSigmaCompact_iUnion _ fun a => isSigmaCompact_iUnion _ fun b =>
      stp_compact_inter_open (hA a b) hne).image continuous_fst)
  have hU : MeasurableSet {x | ∃! v, S x v} := by
    have h : {x | ∃! v, S x v} =
        {x | ∃ v, S x v} \ {x | ∃ v v', S x v ∧ S x v' ∧ v ≠ v'} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨v, hv, huniq⟩
        refine ⟨⟨v, hv⟩, ?_⟩
        rintro ⟨a, b, ha, hb, hne⟩
        exact hne ((huniq a ha).trans (huniq b hb).symm)
      · rintro ⟨⟨v, hv⟩, hno⟩
        refine ⟨v, hv, fun w hw => ?_⟩
        by_contra hne
        exact hno ⟨w, v, hw, hv, hne⟩
    rw [h]
    exact hE.diff hD
  refine ⟨hU, fun v₀ => measurable_of_isClosed fun F hF => ?_⟩
  have hSF := stp_sigma_inter_closed hS (hF.preimage continuous_snd)
  have h : (fun x => if h : ∃! v, S x v then h.exists.choose else v₀) ⁻¹' F =
      ({x | ∃! v, S x v} ∩ Prod.fst '' ({y : X × Y | S y.1 y.2} ∩ Prod.snd ⁻¹' F)) ∪
        ({x | ∃! v, S x v}ᶜ ∩ {_x | v₀ ∈ F}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_compl_iff, Set.mem_image, Prod.exists]
    by_cases hx : ∃! v, S x v
    · rw [dite_eq_left_of_eq_true (eq_true hx)]
      constructor
      · intro hF'
        exact Or.inl ⟨hx, x, _, ⟨hx.exists.choose_spec, hF'⟩, rfl⟩
      · rintro (⟨-, x', w, ⟨hw, hwF⟩, rfl⟩ | ⟨hn, -⟩)
        · rwa [hx.unique hx.exists.choose_spec hw]
        · exact absurd hx hn
    · rw [dite_eq_right_of_eq_false (eq_false hx)]
      constructor
      · intro h0
        exact Or.inr ⟨hx, h0⟩
      · rintro (⟨hu, -⟩ | ⟨-, h0⟩)
        · exact absurd hu hx
        · exact h0
  rw [h]
  exact (hU.inter (stp_sigma_meas (hSF.image continuous_fst))).union
    (hU.compl.inter (MeasurableSet.const _))

end PwC

/-! ### The installed correction -/

section Install

open Filter Topology Polynomial

/-- Polynomials converging pointwise on `ℝ` to `t ↦ (√t)⁻¹` (which is `0` for `t ≤ 0`). -/
private theorem stp_poly_approx : ∃ p : ℕ → ℝ[X], ∀ t : ℝ,
    Tendsto (fun k => (p k).eval t) atTop (𝓝 (Real.sqrt t)⁻¹) := by
  let f : ℕ → ℝ → ℝ := fun k t =>
    (Real.sqrt (max t (1 / ((k : ℝ) + 1))))⁻¹ * min 1 (max 0 (((k : ℝ) + 1) * t))
  have hf : ∀ k, Continuous (f k) := fun k => by
    have hpos : ∀ t, Real.sqrt (max t (1 / ((k : ℝ) + 1))) ≠ 0 := fun t =>
      (Real.sqrt_pos.2 (lt_max_of_lt_right (by positivity))).ne'
    exact ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).inv₀ hpos).mul
      (continuous_const.min (continuous_const.max (continuous_const.mul continuous_id)))
  choose p hp using fun k : ℕ => exists_polynomial_near_of_continuousOn
    (-((k : ℝ) + 1)) ((k : ℝ) + 1) (f k) (hf k).continuousOn (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨p, fun t => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop ⌈|t| + |t|⁻¹⌉₊] with k hk
  have hk' : |t| + |t|⁻¹ ≤ (k : ℝ) + 1 := by
    have h1 := Nat.le_ceil (|t| + |t|⁻¹)
    have h2 : (⌈|t| + |t|⁻¹⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hfk : f k t = (Real.sqrt t)⁻¹ := by
    simp only [f]
    rcases le_or_gt t 0 with ht | ht
    · have hz : max 0 (((k : ℝ) + 1) * t) = 0 :=
        max_eq_left (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity])
      rw [hz, min_eq_right zero_le_one, mul_zero, Real.sqrt_eq_zero'.2 ht, _root_.inv_zero]
    · have h1 : t⁻¹ ≤ (k : ℝ) + 1 := by
        rw [abs_of_pos ht] at hk'
        linarith [inv_pos.2 ht]
      have h2 : 1 / ((k : ℝ) + 1) ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        rw [inv_le_iff_one_le_mul₀' ht] at h1
        linarith
      have h3 : 1 ≤ ((k : ℝ) + 1) * t := by
        rw [div_le_iff₀ (by positivity)] at h2
        linarith
      rw [max_eq_left h2, max_eq_right (by linarith), min_eq_left h3, mul_one]
  have hmem : t ∈ Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
    have := abs_le.1 (show |t| ≤ (k : ℝ) + 1 by linarith [inv_nonneg.2 (abs_nonneg t)])
    exact ⟨this.1, this.2⟩
  rw [Real.dist_eq, ← hfk]
  exact (hp k t hmem).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `V ↦ V^{−1/2}` (the continuous functional calculus of `t ↦ (√t)⁻¹`) is Borel. -/
private theorem stp_cfc_measurable :
    Measurable fun V : Matrix ι ι ℝ => cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
  obtain ⟨p, hp⟩ := stp_poly_approx
  have hH : MeasurableSet {V : Matrix ι ι ℝ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  refine measurable_of_tendsto_metrizable (f := fun k V => cfc (fun t => (p k).eval t) V)
    (fun k => ?_) (tendsto_pi_nhds.2 fun V => ?_)
  · have h : (fun V : Matrix ι ι ℝ => cfc (fun t => (p k).eval t) V) =
        fun V => if V.IsHermitian then aeval V (p k) else 0 := by
      funext V
      split_ifs with hV
      · exact cfc_polynomial (p k) V hV
      · exact cfc_apply_of_not_predicate V hV
    rw [h]
    exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const
  · by_cases hV : V.IsHermitian
    · set U : Matrix ι ι ℝ := (hV.eigenvectorUnitary : Matrix ι ι ℝ) with hU
      have e : ∀ g : ℝ → ℝ, cfc g V = U * diagonal (fun i => g (hV.eigenvalues i)) * star U :=
        fun g => by
          rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
          rfl
      simp only [e]
      have hc : Continuous fun D : ι → ℝ =>
          (hV.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal D * star (hV.eigenvectorUnitary :
            Matrix ι ι ℝ) :=
        (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul
          continuous_const
      exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hp _)
    · have h0 : ∀ g : ℝ → ℝ, cfc g V = 0 := fun g => cfc_apply_of_not_predicate V hV
      simp only [h0]
      exact tendsto_const_nhds

/-- The installation `V^{−1/2}ΦV^{−1/2}` of (15.1) [co:metric] is Borel in `(V, Φ)`. -/
private theorem stp_install_measurable :
    Measurable fun q : Matrix ι ι ℝ × Matrix ι ι ℝ => install q.1 q.2 := by
  have hc : Continuous fun r : Matrix ι ι ℝ × Matrix ι ι ℝ => r.1 * r.2 * r.1 :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst
  have h1 : Measurable fun r : Matrix ι ι ℝ × Matrix ι ι ℝ => r.1 * r.2 * r.1 := by
    exact hc.measurable
  have h2 := h1.comp ((stp_cfc_measurable (ι := ι)).comp measurable_fst |>.prodMk measurable_snd)
  unfold install
  exact h2

end Install

section Steps

/-- One continuation step for a base matrix is Borel in the base, the state and the previous
root: its success and its value (`0` on failure). -/
private theorem stp_baseStep_measurable (E γ ρ : ℝ) :
    Measurable (fun q : (Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ) =>
      (baseStep q.1.1 E γ ρ q.1.2 q.2).isSome) ∧
    Measurable (fun q : (Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ) =>
      (baseStep q.1.1 E γ ρ q.1.2 q.2).getD 0) := by
  classical
  let S : (Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ) → (Site l → ℂ) →
      Prop := fun q ν =>
    IsPositiveRoot (respHam' q.1.1 q.1.2.1) E (remVar γ q.1.2.2) ν ∧ ∀ x, ‖ν x - q.2 x‖ ≤ ρ
  let P : ((Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ)) × (Site l → ℂ) →
      Matrix (Site l) (Site l) ℂ := fun y =>
    fieldPencil (respHam' y.1.1.1 y.1.1.2.1) E (remVar γ y.1.1.2.2) y.2
  have hP : Continuous P := by
    simp only [P, fieldPencil, respHam', remVar]
    fun_prop
  have hF : stepTestProb_pwc fun y => ((P y).det, y.2, (fun x => (P y)⁻¹ x x), y.1.2) :=
    (stp_pwc_of_continuous (hP.matrix_det)).prodMk ((stp_pwc_of_continuous continuous_snd).prodMk
      ((((stp_pwc_of_continuous hP).matInv).comp_cont (continuous_pi fun x =>
        (continuous_apply x).comp (continuous_apply x))).prodMk
        (stp_pwc_of_continuous (continuous_snd.comp continuous_fst))))
  have hσ : IsSigmaCompact {y : ((Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) ×
      (Site l → ℂ)) × (Site l → ℂ) | S y.1 y.2} := by
    have h := hF.sigma_preimage
      (U := {z : ℂ × (Site l → ℂ) × (Site l → ℂ) × (Site l → ℂ) | z.1 ≠ 0} ∩
        ⋂ x, {z | 0 < (z.2.1 x).im})
      (F := {z | z.2.1 = z.2.2.1} ∩ ⋂ x, {z | ‖z.2.1 x - z.2.2.2 x‖ ≤ ρ})
      ((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_iInter_of_finite fun x => isOpen_lt continuous_const
          (Complex.continuous_im.comp ((continuous_apply x).comp
            (continuous_fst.comp continuous_snd)))))
      ((isClosed_eq (continuous_fst.comp continuous_snd)
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
        (isClosed_iInter fun x => isClosed_le
          (((continuous_apply x).comp (continuous_fst.comp continuous_snd)).sub
            ((continuous_apply x).comp (continuous_snd.comp
              (continuous_snd.comp continuous_snd)))).norm continuous_const))
    convert h using 1
    ext y
    simp only [S, P, IsPositiveRoot, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_iInter, isUnit_iff_ne_zero, funext_iff]
    tauto
  obtain ⟨hU, hV⟩ := stp_select S hσ
  have hsome : ∀ q, (baseStep q.1.1 E γ ρ q.1.2 q.2).isSome = decide (∃! ν, S q ν) := by
    intro q
    unfold baseStep
    split_ifs with h
    · exact (decide_eq_true h).symm
    · exact (decide_eq_false h).symm
  have hval : ∀ q, (baseStep q.1.1 E γ ρ q.1.2 q.2).getD 0 =
      if h : ∃! ν, S q ν then h.exists.choose else 0 := by
    intro q
    unfold baseStep
    split_ifs <;> rfl
  refine ⟨?_, ?_⟩
  · simp only [hsome]
    refine measurable_to_bool ?_
    have h : (fun q => decide (∃! ν, S q ν)) ⁻¹' {true} = {q | ∃! ν, S q ν} := by
      ext q
      simp
    rw [h]
    exact hU
  · simp only [hval]
    exact hV 0

/-- The resolvent and the field of the state (11.1) for a base matrix are Borel in the base, the
native diagonal and the root. -/
private theorem stp_baseData_measurable (E γ Y s : ℝ) :
    Measurable (fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) × (Site l → ℂ) =>
      (baseData q.1.1 E γ Y (q.1.2, s) q.2).G) ∧
    Measurable (fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) × (Site l → ℂ) =>
      (baseData q.1.1 E γ Y (q.1.2, s) q.2).ν) := by
  have hP : Continuous fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) × (Site l → ℂ) =>
      fieldPencil (respHam' q.1.1 q.1.2) E (remVar γ s) q.2 := by
    simp only [fieldPencil, respHam']
    fun_prop
  refine ⟨?_, ?_⟩
  · exact (((stp_pwc_of_continuous hP).matInv).comp_cont (continuous_const_smul _)).measurable
  · exact (by fun_prop : Continuous fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) ×
      (Site l → ℂ) => fun x => q.2 x / (Y : ℂ)).measurable

end Steps

/-! ### Measurability of the corrected process -/

section ProcessMeas

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
theorem stp_gridX_measurable (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

variable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
  (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)

/-- The installed correction at join `j` is measurable for the past at `k_j`. -/
private theorem stp_corrE_measurable
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (j : ℕ) :
    Measurable[gridPast (k j)] fun ω => stageCorrE c j ω := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  have hblock : ∀ i, Measurable fun ω => cellBlock c.cell i (c.V j ω i) := fun i =>
    Measurable.of_eval_matrix _ fun x z => by
      simp only [cellBlock, Matrix.of_apply]
      split_ifs
      · exact (hV j i).eval_matrix
      · exact measurable_const
  have hsym : Continuous fun A : Matrix (Site l) (Site l) ℝ => (1 / 2 : ℝ) • (A + Aᵀ) :=
    (continuous_const_smul _).comp (continuous_id.add continuous_id.matrix_transpose)
  unfold stageCorrE
  convert Finset.measurable_sum (Finset.univ.image c.cell) fun i _ =>
    stp_install_measurable.comp ((hblock i).prodMk (hsym.measurable.comp (hΦ j i))) using 1
  funext ω
  simp only [Function.comp_apply]

/-- The base matrix `H₀^{(j')}` for `j' ≤ j + 1` is measurable for the past at `k_j`. -/
private theorem stp_base_measurable (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) {j j' : ℕ} (hj : j' ≤ j + 1) :
    Measurable[gridPast (k j)] fun ω => stageBase m.im c ω j' := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  have hsum : Measurable fun ω => ∑ j'' ∈ Finset.range j', stageCorrE c j'' ω := by
    convert Finset.measurable_sum (Finset.range j') fun j'' hj'' =>
      (stp_corrE_measurable c k hΦ hV j'' |>.mono (gridPast_mono (hk (show j'' ≤ j by
        have := Finset.mem_range.1 hj''; omega))) le_rfl) using 1
  have hc : Continuous fun A : Matrix (Site l) (Site l) ℝ =>
      hopping l + ((m.im⁻¹ : ℝ) : ℂ) • A.map Complex.ofReal :=
    continuous_const.add ((continuous_const_smul _).comp
      (continuous_id.matrix_map Complex.continuous_ofReal))
  exact hc.measurable.comp hsum

end ProcessMeas

/-! ### Derivatives as limits of difference quotients -/

section Limits

open Filter Topology

/-- The directional difference-quotient limit `lim_N (N + 1)(f(z + (N + 1)⁻¹u) − f(z))`. -/
def stepTestProb_dq (f : (Site l → ℝ) → ℂ) (z u : Site l → ℝ) : ℂ :=
  limUnder atTop fun N : ℕ => ((N : ℝ) + 1) • (f (z + ((N : ℝ) + 1)⁻¹ • u) - f z)

/-- The second directional difference-quotient limit: the difference quotient along `u` of the
difference-quotient limit along `v`. -/
def stepTestProb_dq2 (f : (Site l → ℝ) → ℂ) (z u v : Site l → ℝ) : ℂ :=
  limUnder atTop fun N : ℕ =>
    ((N : ℝ) + 1) • (stepTestProb_dq f (z + ((N : ℝ) + 1)⁻¹ • u) v - stepTestProb_dq f z v)

/-- `N + 1 → ∞` in `ℝ`. -/
private theorem stp_succ_tendsto :
    Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- At a point of differentiability the difference-quotient limit is the directional
derivative. -/
theorem stepTestProb_dq_eq {f : (Site l → ℝ) → ℂ} {z : Site l → ℝ}
    (hf : DifferentiableAt ℝ f z) (u : Site l → ℝ) :
    stepTestProb_dq f z u = fderiv ℝ f z u :=
  ((hf.hasFDerivAt.lim_real u).comp stp_succ_tendsto).limUnder_eq

/-- At a point where `f` is `C²` the second difference-quotient limit is the second derivative. -/
theorem stepTestProb_dq2_eq {f : (Site l → ℝ) → ℂ} {z : Site l → ℝ}
    (hf : ContDiffAt ℝ 2 f z) (u v : Site l → ℝ) :
    stepTestProb_dq2 f z u v = iteratedFDeriv ℝ 2 f z ![u, v] := by
  have hev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  have hlim := (hd2.hasFDerivAt.lim_real u).comp stp_succ_tendsto
  have happ := ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp hlim
  have hpts : Tendsto (fun N : ℕ => z + ((N : ℝ) + 1)⁻¹ • u) atTop (𝓝 z) := by
    have h0 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp stp_succ_tendsto
    have := (tendsto_const_nhds (x := z)).add (h0.smul_const u)
    simpa using this
  have hz : stepTestProb_dq f z v = fderiv ℝ f z v :=
    stepTestProb_dq_eq (hf.differentiableAt (by norm_num)) v
  refine (happ.congr' ?_).limUnder_eq
  filter_upwards [hpts.eventually hev] with N hN
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply,
    sub_apply]
  rw [stepTestProb_dq_eq hN v, hz]

end Limits

/-! ### Measurability of the generic stage tests -/

section GenMeas

open Filter Topology

omit [NeZero l] in
/-- The difference-quotient limit along measurable points is measurable when `f` is measurable
along measurable points. -/
theorem stepTestProb_dq_measurable {α : Type*} {mα : MeasurableSpace α}
    {f : α → (Site l → ℝ) → ℂ}
    (hf : ∀ ζ : α → Site l → ℝ, Measurable ζ → Measurable fun ω => f ω (ζ ω))
    {x : α → Site l → ℝ} (hx : Measurable x) (u : Site l → ℝ) :
    Measurable fun ω => stepTestProb_dq (f ω) (x ω) u := by
  have h : ∀ N : ℕ, StronglyMeasurable fun ω =>
      ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω)) := fun N => by
    have h1 := hf (fun ω => x ω + ((N : ℝ) + 1)⁻¹ • u) (hx.add_const _)
    have hm : Measurable fun ω =>
        ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω)) :=
      Measurable.const_smul (h1.sub (hf x hx)) ((N : ℝ) + 1)
    exact hm.stronglyMeasurable
  exact (StronglyMeasurable.limUnder h).measurable

omit [NeZero l] in
/-- The second difference-quotient limit along measurable points is measurable when `f` is
measurable along measurable points. -/
theorem stepTestProb_dq2_measurable {α : Type*} {mα : MeasurableSpace α}
    {f : α → (Site l → ℝ) → ℂ}
    (hf : ∀ ζ : α → Site l → ℝ, Measurable ζ → Measurable fun ω => f ω (ζ ω))
    {x : α → Site l → ℝ} (hx : Measurable x) (u v : Site l → ℝ) :
    Measurable fun ω => stepTestProb_dq2 (f ω) (x ω) u v := by
  have h : ∀ N : ℕ, StronglyMeasurable fun ω => ((N : ℝ) + 1) •
      (stepTestProb_dq (f ω) (x ω + ((N : ℝ) + 1)⁻¹ • u) v - stepTestProb_dq (f ω) (x ω) v) :=
    fun N => by
    have h1 := stepTestProb_dq_measurable hf (x := fun ω => x ω + ((N : ℝ) + 1)⁻¹ • u)
      (hx.add_const _) v
    have hm : Measurable fun ω => ((N : ℝ) + 1) •
        (stepTestProb_dq (f ω) (x ω + ((N : ℝ) + 1)⁻¹ • u) v - stepTestProb_dq (f ω) (x ω) v) :=
      Measurable.const_smul (h1.sub (stepTestProb_dq_measurable hf hx v)) ((N : ℝ) + 1)
    exact hm.stronglyMeasurable
  exact (StronglyMeasurable.limUnder h).measurable

/-- An observable `X(d_i, d)` is Borel in the resolvents and the fields of its two states, at
fixed `𝔪` and `β` of each. -/
def stepTestProb_ObsBorel (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) : Prop :=
  ∀ m₁ β₁ m₂ β₂ : ℝ, Measurable fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) ×
    (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) => X ⟨m₁, β₁, q.1.1, q.1.2⟩ ⟨m₂, β₂, q.2.1, q.2.2⟩

/-- Measurable predicates over the members of a list. -/
private theorem stp_meas_forall_mem {α β : Type*} {mα : MeasurableSpace α} (L : List β)
    {Q : β → α → Prop} (h : ∀ b ∈ L, Measurable (Q b)) :
    Measurable fun a => ∀ b ∈ L, Q b a := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.forall_mem_cons]
    exact (h b List.mem_cons_self).and (ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- `{M : ‖M‖ ≤ t}` in the counting operator norm is closed. -/
private theorem stp_opNormLe_closed (t : ℝ) :
    IsClosed {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} := by
  have e : {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} =
      ⋂ x : Site l → ℂ, {M | ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
    ext M
    simp [OpNormLe]
  rw [e]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  have : Continuous fun M : Matrix (Site l) (Site l) ℂ => M *ᵥ x :=
    Continuous.matrix_mulVec continuous_id continuous_const
  fun_prop

/-- The counting operator norm is Borel. -/
private theorem stp_opNorm_meas : Measurable (opNorm : Matrix (Site l) (Site l) ℂ → ℝ) := by
  refine measurable_of_Iic fun t => ?_
  by_cases ht : 0 ≤ t
  · have e : opNorm ⁻¹' Set.Iic t = {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} := by
      ext M
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      constructor
      · intro h x
        have h0 : 0 ≤ opNorm M := Real.sInf_nonneg fun s hs => hs.1
        refine (opNormLe_opNorm M x).trans (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun a _ => sq_nonneg _))
        exact pow_le_pow_left₀ h0 h 2
      · intro h
        exact csInf_le ⟨0, fun s hs => hs.1⟩ ⟨ht, h⟩
    rw [e]
    exact (stp_opNormLe_closed t).measurableSet
  · have e : opNorm ⁻¹' Set.Iic t = (∅ : Set (Matrix (Site l) (Site l) ℂ)) := by
      ext M
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp ht) (Real.sInf_nonneg fun s hs => hs.1)
    rw [e]
    exact MeasurableSet.empty

/-- `{L : L ≼ A}` and `{L : A ≼ L}` are closed. -/
private theorem stp_loewner_closed (A : Matrix (Site l) (Site l) ℝ) :
    IsClosed {L : Matrix (Site l) (Site l) ℝ | LoewnerLe A L} ∧
      IsClosed {L : Matrix (Site l) (Site l) ℝ | LoewnerLe L A} := by
  have hc : ∀ f : Site l → ℝ, Continuous fun L : Matrix (Site l) (Site l) ℝ => f ⬝ᵥ (L *ᵥ f) :=
    fun f => continuous_const.dotProduct (Continuous.matrix_mulVec continuous_id continuous_const)
  have e1 : {L : Matrix (Site l) (Site l) ℝ | LoewnerLe A L} =
      ⋂ f : Site l → ℝ, {L | f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (L *ᵥ f)} := by
    ext L; simp [LoewnerLe]
  have e2 : {L : Matrix (Site l) (Site l) ℝ | LoewnerLe L A} =
      ⋂ f : Site l → ℝ, {L | f ⬝ᵥ (L *ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f)} := by
    ext L; simp [LoewnerLe]
  rw [e1, e2]
  exact ⟨isClosed_iInter fun f => isClosed_le continuous_const (hc f),
    isClosed_iInter fun f => isClosed_le (hc f) continuous_const⟩

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The draw of step `i` is measurable for the past at every node after `i`. -/
theorem stp_drawAt_meas {i k : ℕ} (hik : i < k) (y : Site l) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => drawAt ω i y := by
  by_cases h : i < n
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω i y) = fun ω => ω.2.1 ⟨i, h⟩ y := by
      funext ω
      simp [drawAt, h]
    rw [e]
    exact (measurable_pi_apply y).comp (Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨i, h⟩ : Fin n) hik le_rfl)))
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω i y) = fun _ => 0 := by
      funext ω
      simp [drawAt, h]
    rw [e]
    exact measurable_const

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale and the width of the stage process are deterministic. -/
private theorem stp_stageData_eta (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) :
    stageData E 𝔪 𝔟 ρ m g c k ω i = ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
      (stageData E 𝔪 𝔟 ρ m g c k ω i).G, (stageData E 𝔪 𝔟 ρ m g c k ω i).ν⟩ := by
  unfold stageData
  split_ifs <;> rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- After the first join the root is `Y` times the field of the process. -/
private theorem stp_root_eq (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hY : m.im ≠ 0)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) :
    (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0 =
      fun x => (m.im : ℂ) * (stageData E 𝔪 𝔟 ρ m g c k ω i).ν x := by
  have h0 : ¬ i < k 0 := not_lt.2 hi
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  funext x
  simp only [stageData, h0, ↓reduceIte, baseData]
  unfold stageRoot
  simp only [h0, ↓reduceIte]
  field_simp

/-- An observable of stage `j` at a node `i ≥ k_j` along a potential measurable for the past at
`i` is measurable for the past at `i`. -/
theorem stepTestProb_obsFn_measurable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) {j i : ℕ}
    (hji : k j ≤ i) {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : stepTestProb_ObsBorel X) {ζ : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hζ : Measurable[gridPast i] ζ) :
    Measurable[gridPast i] fun ω => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i (ζ ω) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  have hH : Measurable fun ω => stageBase m.im c ω (j + 1) :=
    (stp_base_measurable m c k hk hΦ hV (le_refl (j + 1))).mono (gridPast_mono hji) le_rfl
  obtain ⟨-, hDG, hDν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV i
  have hR : Measurable fun ω => (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0 := by
    have e : (fun ω => (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0) =
        fun ω x => (m.im : ℂ) * (stageData E 𝔪 𝔟 ρ m g c k ω i).ν x := by
      funext ω
      exact stp_root_eq E 𝔪 𝔟 ρ m g c k hY ω ((hk (Nat.zero_le j)).trans hji)
    rw [e]
    exact measurable_pi_iff.2 fun x => measurable_const.mul ((measurable_pi_apply x).comp hDν)
  have hin : Measurable fun ω => ((stageBase m.im c ω (j + 1), (ζ ω, gridTime g i)),
      (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0) :=
    (hH.prodMk (hζ.prodMk measurable_const)).prodMk hR
  have hν := (stp_baseStep_measurable (l := l) E (1 / 𝔪) ρ).2.comp hin
  obtain ⟨hLG, hLν⟩ := stp_baseData_measurable (l := l) E (1 / 𝔪) m.im (gridTime g i)
  have hq : Measurable fun ω => ((stageBase m.im c ω (j + 1), ζ ω),
      (baseStep (stageBase m.im c ω (j + 1)) E (1 / 𝔪) ρ
        (ζ ω, gridTime g i) ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0)).getD 0) :=
    (hH.prodMk hζ).prodMk hν
  have hLG' : Measurable fun ω => (stageLocal E 𝔪 𝔟 ρ m g c k ω j i (ζ ω)).G := by
    have h1 := hLG.comp hq
    simp only [Function.comp_def] at h1
    unfold stageLocal
    exact h1
  have hLν' : Measurable fun ω => (stageLocal E 𝔪 𝔟 ρ m g c k ω j i (ζ ω)).ν := by
    have h1 := hLν.comp hq
    simp only [Function.comp_def] at h1
    unfold stageLocal
    exact h1
  have e : (fun ω => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i (ζ ω)) = fun ω =>
      X ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
        (stageData E 𝔪 𝔟 ρ m g c k ω i).G, (stageData E 𝔪 𝔟 ρ m g c k ω i).ν⟩
        ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
          (stageLocal E 𝔪 𝔟 ρ m g c k ω j i (ζ ω)).G,
          (stageLocal E 𝔪 𝔟 ρ m g c k ω j i (ζ ω)).ν⟩ := by
    funext ω
    rw [stageObsFn, stp_stageData_eta]
    rfl
  rw [e]
  exact (hX _ _ _ _).comp ((hDG.prodMk hDν).prodMk (hLG'.prodMk hLν'))

end GenMeas

/-! ### Measurability of the generic tests of a stage -/

section TestMeas

/-- The stop of stage `j` equals `r ≤ k_{j+1} − k_j` iff the node condition holds at
`k_j + r'` for `r' < r` and fails at `k_j + r` when `r < k_{j+1} − k_j`. -/
theorem stepTestProb_stop_eq_iff (OK : ℕ → Prop) (k : ℕ → ℕ) (j : ℕ) {r : ℕ}
    (hr : r ≤ k (j + 1) - k j) :
    stageStop OK k j = r ↔
      (∀ r' < r, OK (k j + r')) ∧ (r < k (j + 1) - k j → ¬ OK (k j + r)) := by
  constructor
  · rintro rfl
    exact ⟨fun r' hr' => stepTestProb_stop_ok OK k j hr', stepTestProb_stop_fail OK k j⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (stageStop OK k j) r with h | h | h
    · exact absurd (h1 _ h) (stepTestProb_stop_fail OK k j (lt_of_lt_of_le h hr))
    · exact h
    · exact absurd (stepTestProb_stop_ok OK k j h)
        (h2 (lt_of_lt_of_le h (stepTestProb_stop_le OK k j)))

/-- An implication with a deterministic premise is measurable when its conclusion is. -/
private theorem stp_meas_imp {α : Type*} {mα : MeasurableSpace α} {p : Prop} {Q : α → Prop}
    (h : p → Measurable Q) : Measurable fun a => p → Q a := by
  by_cases hp : p
  · simpa only [hp, true_implies] using h hp
  · simp only [hp, false_implies]
    exact measurable_const

omit [NeZero l] in
/-- A matrix-valued map is measurable iff its entries are. -/
theorem stp_meas_matrix {α : Type*} {mα : MeasurableSpace α}
    {M : α → Matrix (Site l) (Site l) ℂ} : Measurable M ↔ ∀ a b, Measurable fun x => M x a b :=
  ⟨fun h a b => (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h),
    fun h => measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => h a b⟩

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The generic test of stage `j` is measurable for the past at `k_{j+1}`, when the node
condition at the nodes of the stage is, the observables are Borel, and at the nodes of the stage
before its stop the observables `obs` are differentiable and the observables `obsχ` are `C²` in
the potential at the realized potential. -/
theorem stepTestProb_stageTestOK_measurable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (j : ℕ) (hOK : ∀ i < k (j + 1), MeasurableSet[gridPast (k (j + 1))] {ω | OK ω i})
    (hobs : ∀ X ∈ obs, stepTestProb_ObsBorel X) (hobsχ : ∀ X ∈ obsχ, stepTestProb_ObsBorel X)
    (hd : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω))
    (hd2 : ∀ X ∈ obsχ, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω)) :
    MeasurableSet[gridPast (k (j + 1))]
      {ω | StageTestOK E 𝔪 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j} := by
  have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  have hF : ∀ X, stepTestProb_ObsBorel X → ∀ i, k j ≤ i → ∀ a b : Site l,
      ∀ ζ : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast i] ζ →
      Measurable[gridPast i] fun ω => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i (ζ ω) a b :=
    fun X hX i hi a b ζ hζ =>
      stp_meas_matrix.1
        (stepTestProb_obsFn_measurable E 𝔪 𝔟 ρ m g c k hk.monotone hΦ hV hY hi hX hζ) a b
  have hD : ∀ X, stepTestProb_ObsBorel X → ∀ i, k j ≤ i → i < k (j + 1) → ∀ a b : Site l,
      ∀ u : Site l → ℝ, Measurable[gridPast (k (j + 1))] fun ω =>
        stepTestProb_dq (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
          (gridX g (1 / 𝔪) i ω) u := fun X hX i hi hi' a b u =>
    (stepTestProb_dq_measurable (mα := gridPast i)
      (f := fun ω Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
      (fun ζ hζ => hF X hX i hi a b ζ hζ) (stp_gridX_measurable g (1 / 𝔪) le_rfl) u).mono
      (gridPast_mono hi'.le) le_rfl
  have hD2 : ∀ X, stepTestProb_ObsBorel X → ∀ i, k j ≤ i → i < k (j + 1) → ∀ a b : Site l,
      ∀ u v : Site l → ℝ, Measurable[gridPast (k (j + 1))] fun ω =>
        stepTestProb_dq2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
          (gridX g (1 / 𝔪) i ω) u v := fun X hX i hi hi' a b u v =>
    (stepTestProb_dq2_measurable (mα := gridPast i)
      (f := fun ω Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
      (fun ζ hζ => hF X hX i hi a b ζ hζ) (stp_gridX_measurable g (1 / 𝔪) le_rfl) u v).mono
      (gridPast_mono hi'.le) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
  have hw : ∀ i < k (j + 1), Measurable[gridPast (k (j + 1))]
      fun (ω : GridSpace (Site l) n Ωs) (y : Site l) => ((drawAt ω i y : ℝ) : ℂ) := fun i hi =>
    measurable_pi_iff.2 fun y => Complex.measurable_ofReal.comp
      (stp_drawAt_meas (Ωs := Ωs) hi y)
  let Pr : ℕ → GridSpace (Site l) n Ωs → Prop := fun r ω =>
    (∀ i, k j ≤ i → i < k j + r → i < n → ∀ y,
      |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) ∧
    (∀ X ∈ obs, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ k j + r →
      opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • of fun a b => stepTestProb_dq
          (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b) (gridX g (1 / 𝔪) i ω)
          (Pi.single y 1)) ≤ tol) ∧
    ∀ X ∈ obsχ, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ k j + r → ∀ a a' : Site l,
      ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ ((of fun y y' => stepTestProb_dq2
            (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a') (gridX g (1 / 𝔪) i ω)
            (Pi.single y 1) (Pi.single y' 1)) *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (of fun y y' => stepTestProb_dq2
            (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a') (gridX g (1 / 𝔪) i ω)
            (Pi.single y 1) (Pi.single y' 1)).trace)‖ ≤ tolχ
  have hiff : ∀ ω r, stageStop (OK ω) k j = r →
      (StageTestOK E 𝔪 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j ↔ Pr r ω) := by
    intro ω r hr
    have hP : ∀ X ∈ obs, ∀ k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + r →
        gridPrimitive g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X) ω k₁ k₂ =
          ∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω i y : ℝ) : ℂ) • of fun a b => stepTestProb_dq
              (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b) (gridX g (1 / 𝔪) i ω)
              (Pi.single y 1) := by
      intro X hX k₁ k₂ h1 h2
      unfold gridPrimitive
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      ext a b
      simp only [of_apply]
      exact (stepTestProb_dq_eq (hd X hX ω i (h1.trans hi1) (by omega) a b) _).symm
    have hH : ∀ X ∈ obsχ, ∀ i, k j ≤ i → i < k j + r → ∀ a a' : Site l,
        stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a' =
          of fun y y' => stepTestProb_dq2
            (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a') (gridX g (1 / 𝔪) i ω)
            (Pi.single y 1) (Pi.single y' 1) := by
      intro X hX i h1 h2 a a'
      ext y y'
      simp only [stageHess, of_apply]
      exact (stepTestProb_dq2_eq (hd2 X hX ω i h1 (by omega) a a') _ _).symm
    have hS : ∀ X ∈ obsχ, ∀ k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + r → ∀ a a' : Site l,
        ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
              (stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a' *ᵥ
                fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace) =
        ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ ((of fun y y' => stepTestProb_dq2
              (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a') (gridX g (1 / 𝔪) i ω)
              (Pi.single y 1) (Pi.single y' 1)) *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (of fun y y' => stepTestProb_dq2
              (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a') (gridX g (1 / 𝔪) i ω)
              (Pi.single y 1) (Pi.single y' 1)).trace) := by
      intro X hX k₁ k₂ h1 h2 a a'
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      rw [hH X hX i (h1.trans hi1) (by omega) a a']
    simp only [StageTestOK, Pr, hr]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun X hX k₁ k₂ a1 a2 a3 => ?_, fun X hX k₁ k₂ a1 a2 a3 a a' => ?_⟩
      · rw [← hP X hX k₁ k₂ a1 a3]
        exact h2 X hX k₁ k₂ a1 a2 a3
      · rw [← hS X hX k₁ k₂ a1 a3 a a']
        exact h3 X hX k₁ k₂ a1 a2 a3 a a'
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun X hX k₁ k₂ a1 a2 a3 => ?_, fun X hX k₁ k₂ a1 a2 a3 a a' => ?_⟩
      · rw [hP X hX k₁ k₂ a1 a3]
        exact h2 X hX k₁ k₂ a1 a2 a3
      · rw [hS X hX k₁ k₂ a1 a3 a a']
        exact h3 X hX k₁ k₂ a1 a2 a3 a a'
  have hset : {ω | StageTestOK E 𝔪 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j} =
      ⋃ r ∈ Finset.range (k (j + 1) - k j + 1),
        {ω | stageStop (OK ω) k j = r} ∩ {ω | Pr r ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
      exists_prop]
    constructor
    · intro h
      exact ⟨_, Nat.lt_succ_of_le (stepTestProb_stop_le _ k j), rfl, (hiff ω _ rfl).1 h⟩
    · rintro ⟨r, -, hr, h⟩
      exact (hiff ω r hr).2 h
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun r hr => ?_
  have hrK : r ≤ k (j + 1) - k j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have hrk : k j + r ≤ k (j + 1) := by omega
  refine MeasurableSet.inter ?_ ?_
  · have e : {ω : GridSpace (Site l) n Ωs | stageStop (OK ω) k j = r} =
        {ω | (∀ r' < r, OK ω (k j + r')) ∧ (r < k (j + 1) - k j → ¬ OK ω (k j + r))} := by
      ext ω
      exact stepTestProb_stop_eq_iff (OK ω) k j hrK
    rw [e, measurableSet_setOfPred]
    refine Measurable.and (Measurable.forall fun r' => stp_meas_imp fun h => ?_)
      (stp_meas_imp fun h => ?_)
    · exact measurableSet_setOfPred.1 (hOK _ (by omega))
    · exact (measurableSet_setOfPred.1 (hOK _ (by omega))).not
  · rw [measurableSet_setOfPred]
    refine Measurable.and ?_ (Measurable.and ?_ ?_)
    · refine Measurable.forall fun i => stp_meas_imp fun h1 => stp_meas_imp fun h2 =>
        stp_meas_imp fun _ => Measurable.forall fun y => ?_
      exact measurableSet_setOfPred.1 (measurableSet_le
        (continuous_abs.measurable.comp (stp_drawAt_meas (Ωs := Ωs) (k := k (j + 1)) (by omega) y))
        measurable_const)
    · refine stp_meas_forall_mem obs fun X hX => Measurable.forall fun k₁ =>
        Measurable.forall fun k₂ => stp_meas_imp fun h1 => stp_meas_imp fun _ =>
          stp_meas_imp fun h3 => ?_
      refine measurableSet_setOfPred.1 (measurableSet_le (stp_opNorm_meas.comp ?_)
        measurable_const)
      refine Finset.measurable_sum _ fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      refine stp_meas_matrix.2 fun a b => ?_
      simp only [Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul]
      refine measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_)
      exact ((measurable_pi_apply y).comp (hw i (by omega))).mul
        (hD X (hobs X hX) i (h1.trans hi1) (by omega) a b _)
    · refine stp_meas_forall_mem obsχ fun X hX => Measurable.forall fun k₁ =>
        Measurable.forall fun k₂ => stp_meas_imp fun h1 => stp_meas_imp fun _ =>
          stp_meas_imp fun h3 => Measurable.forall fun a => Measurable.forall fun a' => ?_
      refine measurableSet_setOfPred.1 (measurableSet_le (Measurable.norm ?_) measurable_const)
      refine Finset.measurable_sum _ fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have hM : Measurable[gridPast (k (j + 1))] fun ω => (of fun y y' => stepTestProb_dq2
          (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a') (gridX g (1 / 𝔪) i ω)
          (Pi.single y 1) (Pi.single y' 1) : Matrix (Site l) (Site l) ℂ) :=
        stp_meas_matrix.2 fun y y' =>
          hD2 X (hobsχ X hX) i (h1.trans hi1) (by omega) a a' _ _
      have hc : Continuous fun p : (Site l → ℂ) × Matrix (Site l) (Site l) ℂ =>
          p.1 ⬝ᵥ (p.2 *ᵥ p.1) - p.2.trace :=
        (continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)).sub
          continuous_snd.matrix_trace
      exact measurable_const.mul (hc.measurable.comp ((hw i (by omega)).prodMk hM))

end TestMeas

/-! ### Measurability of the inverse test of a stage -/

section InvMeas

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The primitive `∑_{k₁ ≤ i < k₂} √(Δt_i) ∑_y ζ_{i,y} ∂_y F_i` of `gridPrimitive` with the
directional derivatives replaced by difference-quotient limits. -/
def stepTestProb_dqPrim (g : GridNodes n) (γ : ℝ)
    (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs)
    (k₁ k₂ : ℕ) : Matrix (Site l) (Site l) ℂ :=
  ∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
    ∑ y, ((drawAt ω i y : ℝ) : ℂ) • of fun a b =>
      stepTestProb_dq (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Where the entries of `F_i` are differentiable at the realized potentials, the primitive
equals its difference-quotient form. -/
theorem stepTestProb_dqPrim_eq (g : GridNodes n) (γ : ℝ)
    (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs)
    (k₁ k₂ : ℕ) (hF : ∀ i ∈ Finset.Ico k₁ k₂, ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => F i Z a b) (gridX g γ i ω)) :
    gridPrimitive g γ F ω k₁ k₂ = stepTestProb_dqPrim g γ F ω k₁ k₂ := by
  unfold gridPrimitive stepTestProb_dqPrim
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  ext a b
  simp only [of_apply]
  exact (stepTestProb_dq_eq (hF i hi a b) _).symm

/-- The difference-quotient primitive of the observable `X` of stage `j` on a window of the stage
is measurable for the past at `k_{j+1}`. -/
theorem stepTestProb_dqPrim_measurable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) {j : ℕ}
    {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ} (hX : stepTestProb_ObsBorel X)
    {k₁ k₂ : ℕ} (h1 : k j ≤ k₁) (h2 : k₂ ≤ k (j + 1)) :
    Measurable[gridPast (k (j + 1))] fun ω =>
      stepTestProb_dqPrim g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X) ω k₁ k₂ := by
  unfold stepTestProb_dqPrim
  refine Finset.measurable_sum _ fun i hi => ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
  have hi : k j ≤ i := h1.trans hi1
  have hik : i < k (j + 1) := lt_of_lt_of_le hi2 h2
  refine stp_meas_matrix.2 fun a b => ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_)
  have hw : Measurable[gridPast (k (j + 1))] fun ω : GridSpace (Site l) n Ωs =>
      ((drawAt ω i y : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (stp_drawAt_meas (Ωs := Ωs) hik y)
  have hD := (stepTestProb_dq_measurable (mα := gridPast i)
    (f := fun ω Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
    (fun ζ hζ => stp_meas_matrix.1
      (stepTestProb_obsFn_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV hY hi hX hζ) a b)
    (stp_gridX_measurable g (1 / 𝔪) le_rfl) (Pi.single y 1)).mono
    (gridPast_mono hik.le) le_rfl
  exact hw.mul hD

omit [NeZero l] in
/-- The real part of a matrix-valued measurable map is measurable. -/
private theorem stp_meas_re {α : Type*} {mα : MeasurableSpace α}
    {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) :
    Measurable fun x => (M x).map Complex.re :=
  measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
    Complex.measurable_re.comp (stp_meas_matrix.1 hM a b)

/-- The inverse test of stage `j` is measurable for the past at `k_{j+1}`, when the node
condition at the nodes of the stage is, `𝒦` is Borel, and at the nodes of the stage before its
stop the entries of `𝒦` are differentiable in the potential at the realized potential. -/
theorem stepTestProb_invTestOK_measurable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (L₀ tol : ℝ) (j : ℕ)
    (hOK : ∀ i < k (j + 1), MeasurableSet[gridPast (k (j + 1))] {ω | OK ω i})
    (hK : stepTestProb_ObsBorel (kObs (l := l)))
    (hd : ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs i Z a b)
        (gridX g (1 / 𝔪) i ω)) :
    MeasurableSet[gridPast (k (j + 1))] {ω | InvTestOK E 𝔪 𝔟 ρ m g c k OK L₀ tol ω j} := by
  have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  let d₀ := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let Pr : ℕ → GridSpace (Site l) n Ωs → Prop := fun r ω =>
    ∀ e : ℕ, 1 ≤ e → e ≤ ⌈2 * L₀⌉₊ →
      ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ k j + r →
        (∀ i ∈ Finset.Ico k₁ k₂,
          min (gridTime g (k j) + e) (gridTime g (k (j + 1))) - 1 ≤ gridTime g i ∧
            gridTime g i ≤ min (gridTime g (k j) + e) (gridTime g (k (j + 1)))) →
        LoewnerLe ((stepTestProb_dqPrim g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs) ω
            k₁ k₂).map Complex.re)
          (tol • refU d₀.Lap (d₀.β / d₀.m)
            (min (gridTime g (k j) + e) (gridTime g (k (j + 1))))) ∧
        LoewnerLe (-(tol • refU d₀.Lap (d₀.β / d₀.m)
            (min (gridTime g (k j) + e) (gridTime g (k (j + 1))))))
          ((stepTestProb_dqPrim g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs) ω
            k₁ k₂).map Complex.re)
  have hiff : ∀ ω r, stageStop (OK ω) k j = r →
      (InvTestOK E 𝔪 𝔟 ρ m g c k OK L₀ tol ω j ↔ Pr r ω) := by
    intro ω r hr
    have hP : ∀ k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + r →
        gridPrimitive g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs) ω k₁ k₂ =
          stepTestProb_dqPrim g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs) ω k₁ k₂ :=
      fun k₁ k₂ h1 h2 => stepTestProb_dqPrim_eq _ _ _ ω k₁ k₂ fun i hi a b => by
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
        exact hd ω i (h1.trans hi1) (by omega) a b
    simp only [InvTestOK, Pr, hr]
    refine forall_congr' fun e => imp_congr_right fun _ => imp_congr_right fun _ =>
      forall_congr' fun k₁ => forall_congr' fun k₂ => imp_congr_right fun h1 =>
        imp_congr_right fun _ => imp_congr_right fun h3 => ?_
    rw [hP k₁ k₂ h1 h3]
  have hset : {ω | InvTestOK E 𝔪 𝔟 ρ m g c k OK L₀ tol ω j} =
      ⋃ r ∈ Finset.range (k (j + 1) - k j + 1),
        {ω | stageStop (OK ω) k j = r} ∩ {ω | Pr r ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
      exists_prop]
    constructor
    · intro h
      exact ⟨_, Nat.lt_succ_of_le (stepTestProb_stop_le _ k j), rfl, (hiff ω _ rfl).1 h⟩
    · rintro ⟨r, -, hr, h⟩
      exact (hiff ω r hr).2 h
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun r hr => ?_
  have hrK : r ≤ k (j + 1) - k j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have hrk : k j + r ≤ k (j + 1) := by omega
  refine MeasurableSet.inter ?_ ?_
  · have e : {ω : GridSpace (Site l) n Ωs | stageStop (OK ω) k j = r} =
        {ω | (∀ r' < r, OK ω (k j + r')) ∧ (r < k (j + 1) - k j → ¬ OK ω (k j + r))} := by
      ext ω
      exact stepTestProb_stop_eq_iff (OK ω) k j hrK
    rw [e, measurableSet_setOfPred]
    refine Measurable.and (Measurable.forall fun r' => stp_meas_imp fun h => ?_)
      (stp_meas_imp fun h => ?_)
    · exact measurableSet_setOfPred.1 (hOK _ (by omega))
    · exact (measurableSet_setOfPred.1 (hOK _ (by omega))).not
  · rw [measurableSet_setOfPred]
    refine Measurable.forall fun e => stp_meas_imp fun _ => stp_meas_imp fun _ =>
      Measurable.forall fun k₁ => Measurable.forall fun k₂ => stp_meas_imp fun h1 =>
        stp_meas_imp fun _ => stp_meas_imp fun h3 => stp_meas_imp fun _ => ?_
    have hM := stp_meas_re (stepTestProb_dqPrim_measurable E 𝔪 𝔟 ρ m g c k hk.monotone hΦ hV hY
      (j := j) hK (k₁ := k₁) (k₂ := k₂) h1 (h3.trans hrk))
    refine Measurable.and ?_ ?_
    · exact measurableSet_setOfPred.1
        (hM (stp_loewner_closed _).2.measurableSet)
    · exact measurableSet_setOfPred.1
        (hM (stp_loewner_closed _).1.measurableSet)

end InvMeas

/-! ### Borel measurability of the scalar part of (14.2) -/

section OrdMeas

/-- Matrices over a Borel space with countable indices form a Borel space. -/
private theorem stp_matBorel {m n β : Type*} [Countable m] [Countable n] [TopologicalSpace β]
    [MeasurableSpace β] [SecondCountableTopology β] [BorelSpace β] :
    BorelSpace (Matrix m n β) :=
  inferInstanceAs (BorelSpace (m → n → β))

attribute [local instance] stp_matBorel

variable {α : Type*} {mα : MeasurableSpace α}

omit [NeZero l] in
/-- A real matrix-valued map is measurable iff its entries are. -/
private theorem stp_meas_matrixR {M : α → Matrix (Site l) (Site l) ℝ} :
    Measurable M ↔ ∀ a b, Measurable fun x => M x a b :=
  ⟨fun h a b => (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h),
    fun h => measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => h a b⟩

/-- Products of measurable complex matrices are measurable. -/
theorem stp_mmul {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun x => A x * B x :=
  (continuous_fst.matrix_mul continuous_snd).measurable.comp (hA.prodMk hB)

/-- Sums of measurable complex matrices are measurable. -/
private theorem stp_madd {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun x => A x + B x :=
  (continuous_fst.add continuous_snd).measurable.comp (hA.prodMk hB)

/-- Differences of measurable complex matrices are measurable. -/
private theorem stp_msub {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun x => A x - B x :=
  (continuous_fst.sub continuous_snd).measurable.comp (hA.prodMk hB)

/-- Diagonal matrices of measurable vectors are measurable. -/
private theorem stp_mdiag {v : α → Site l → ℂ} (hv : Measurable v) :
    Measurable fun x => diagonal (v x) :=
  (continuous_id.matrix_diagonal).measurable.comp hv

/-- Matrix-vector products of measurable data are measurable. -/
private theorem stp_mulVec {A : α → Matrix (Site l) (Site l) ℂ} {v : α → Site l → ℂ}
    (hA : Measurable A) (hv : Measurable v) : Measurable fun x => A x *ᵥ v x :=
  (continuous_fst.matrix_mulVec continuous_snd).measurable.comp (hA.prodMk hv)

/-- Inverses of measurable complex matrices are measurable. -/
private theorem stp_minv {A : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) :
    Measurable fun x => (A x)⁻¹ := by
  have e : (fun x => (A x)⁻¹) = fun x => ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have h1 : Measurable fun x => ((A x).det)⁻¹ :=
    (continuous_id.matrix_det.measurable.comp hA).inv
  have h2 : Measurable fun x => (A x).adjugate :=
    (continuous_id.matrix_adjugate.measurable.comp hA)
  exact (continuous_fst.smul continuous_snd).measurable.comp (h1.prodMk h2)

/-- `{(M, t) : ‖M‖ ≤ t}` in the counting operator norm is closed. -/
private theorem stp_opNormLe_closed₂ :
    IsClosed {p : Matrix (Site l) (Site l) ℂ × ℝ | OpNormLe p.1 p.2} := by
  have e : {p : Matrix (Site l) (Site l) ℂ × ℝ | OpNormLe p.1 p.2} =
      ⋂ x : Site l → ℂ, {p | ∑ a, ‖(p.1 *ᵥ x) a‖ ^ 2 ≤ p.2 ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
    ext p
    simp [OpNormLe]
  rw [e]
  refine isClosed_iInter fun x => isClosed_le ?_ ?_
  · have : Continuous fun p : Matrix (Site l) (Site l) ℂ × ℝ => p.1 *ᵥ x :=
      Continuous.matrix_mulVec continuous_fst continuous_const
    fun_prop
  · fun_prop

/-- `(c, f) ↦ ‖f‖_{L^p(c)}` is continuous for `p > 0`. -/
private theorem stp_fieldNorm_cont {p : ℝ} (hp : 0 < p) :
    Continuous fun q : (Site l → ℝ) × (Site l → ℝ) => fieldNorm p q.1 q.2 := by
  unfold fieldNorm
  have h1 : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const hp.le
  have h2 : Continuous fun t : ℝ => t ^ (1 / p) := Real.continuous_rpow_const (by positivity)
  refine h2.comp (continuous_finsetSum _ fun x _ => ?_)
  exact ((continuous_apply x).comp continuous_fst).mul
    (h1.comp (continuous_abs.comp ((continuous_apply x).comp continuous_snd)))

/-- The smoothing line of (14.2) is a closed condition on the mass and the kernel. -/
private theorem stp_smooth_closed (CP t : ℝ) :
    IsClosed {q : (Site l → ℝ) × Matrix (Site l) (Site l) ℝ | ∀ f : Site l → ℝ,
      fieldNorm 2 q.1 (q.2 *ᵥ f) ≤ CP * fieldNorm 1 q.1 f + t * fieldNorm 2 q.1 f} := by
  rw [show {q : (Site l → ℝ) × Matrix (Site l) (Site l) ℝ | ∀ f : Site l → ℝ,
      fieldNorm 2 q.1 (q.2 *ᵥ f) ≤ CP * fieldNorm 1 q.1 f + t * fieldNorm 2 q.1 f} =
      ⋂ f : Site l → ℝ, {q | fieldNorm 2 q.1 (q.2 *ᵥ f) ≤
        CP * fieldNorm 1 q.1 f + t * fieldNorm 2 q.1 f} by ext; simp]
  refine isClosed_iInter fun f => isClosed_le ?_ ?_
  · exact (stp_fieldNorm_cont (l := l) two_pos).comp
      (continuous_fst.prodMk (continuous_snd.matrix_mulVec continuous_const))
  · exact (continuous_const.mul ((stp_fieldNorm_cont (l := l) one_pos).comp
      (continuous_fst.prodMk continuous_const))).add (continuous_const.mul
      ((stp_fieldNorm_cont (l := l) two_pos).comp (continuous_fst.prodMk continuous_const)))

/-- At a fixed mass scale and width, the scalar part of (14.2) is a Borel condition on the
resolvent and the field. -/
theorem stepTestProb_ordScalar_measurableSet (mm β : ℝ) (d₀ : RespData l) (c₀ s : ℝ) (m : ℂ)
    (𝔟 Λ B CP C Δ : ℝ) :
    MeasurableSet {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      OrdScalar ⟨mm, β, q.1, q.2⟩ d₀ c₀ s m 𝔟 Λ B CP C Δ} := by
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  have hG : Measurable fun q => (d q).G := measurable_fst
  have hν : Measurable fun q => (d q).ν := measurable_snd
  have hGe : ∀ a b, Measurable fun q => (d q).G a b := fun a b => stp_meas_matrix.1 hG a b
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, d]
    exact ((hy a).pow_const 2).const_mul _
  have hC : Measurable fun q => (d q).C := by
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [RespData.C, of_apply, d]
    exact ((((Complex.measurable_ofReal.comp (hy a).sqrt)).const_mul _).mul
      (hGe a b)).mul (Complex.measurable_ofReal.comp (hy b).sqrt)
  have hCe : ∀ a b, Measurable fun q => (d q).C a b := fun a b => stp_meas_matrix.1 hC a b
  have hD : ∀ a b, Measurable fun q => (d q).D a b := fun a b => by
    simp only [RespData.D]
    exact ((hCe a b).norm.pow_const 2).div (((hmass a).const_mul _).mul (hmass b))
  have hT0 : ∀ a b, Measurable fun q => (d q).T0 a b := fun a b => by
    simp only [RespData.T0]
    exact ((hCe a b).norm.pow_const 2).div measurable_const
  have hLap : Measurable fun q => (d q).Lap := by
    refine stp_meas_matrixR.2 fun a b => ?_
    simp only [RespData.Lap, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact (hmass b).sub (hT0 b b)
    · simp only [hab, ↓reduceIte]
      exact measurable_const.sub (hT0 a b)
  have hQd : Measurable fun q => (d q).Qd := by
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [RespData.Qd, of_apply, d]
    exact (((hGe a b).pow_const 2).const_mul _).mul
      (Complex.measurable_ofReal.comp ((hy b).div (hy a)))
  have hS : Measurable fun q => (d q).S := by
    simp only [RespData.S]
    exact stp_minv (stp_msub measurable_const hQd)
  have hZ : ∀ j, Measurable fun q => (d q).Zdir j := fun j => by
    refine measurable_pi_iff.2 fun a => ?_
    simp only [RespData.Zdir]
    by_cases haj : a = j
    · simp only [haj, ↓reduceIte]
      exact Complex.measurable_ofReal.comp
        ((((hmass j).const_mul _).sqrt).const_div _)
    · simp only [haj, ↓reduceIte]
      exact measurable_const
  have hu : ∀ j, Measurable fun q => (d q).u j := fun j => by
    simp only [RespData.u]
    exact (stp_mulVec (stp_mmul hS hQd) (hZ j)).neg
  have hB : Measurable fun q => (d q).B := by
    simp only [RespData.B]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact stp_msub (stp_msub (stp_mmul (stp_mmul (stp_mdiag (hu j)) hC) (stp_mdiag (hu j)))
      (stp_mmul (stp_mmul (stp_mdiag (hZ j)) hC) (stp_mdiag (hu j))))
      (stp_mmul (stp_mmul (stp_mdiag (hu j)) hC) (stp_mdiag (hZ j)))
  have hgd : Measurable fun q => (d q).gd := by
    refine measurable_pi_iff.2 fun a => ?_
    simp only [RespData.gd]
    exact (stp_meas_matrix.1 (stp_mmul (stp_mmul hC hB) hC) a a).div
      (Complex.measurable_ofReal.comp ((hmass a).const_mul _))
  have hVc : Measurable fun q => (d q).Vc := by
    simp only [RespData.Vc, RespData.v]
    exact stp_madd (stp_mdiag (stp_mulVec hS hgd)) hB
  have hJ : Measurable fun q => (d q).J 0 := by
    simp only [RespData.J]
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    simp only [mul_zero, pow_zero, mul_one]
    exact (hmass b).mul ((hD a b).pow_const 2)
  have hAQ : Measurable fun q => analyticQ (d q).G (d q).β := by
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [analyticQ, of_apply, d]
    exact ((hGe a b).pow_const 2).const_mul _
  have hP : Measurable fun q => pKer (d q) := by
    refine stp_meas_matrixR.2 fun a b => ?_
    simp only [pKer, of_apply, RespData.P]
    exact (hmass b).mul (hD a b)
  have hm : Measurable fun q => (d q).mass := measurable_pi_iff.2 hmass
  have hQ1 : Measurable fun q => (d q).Qd *ᵥ fun _ => (1 : ℂ) := stp_mulVec hQd measurable_const
  change MeasurableSet {q | OrdScalar (d q) d₀ c₀ s m 𝔟 Λ B CP C Δ}
  simp only [OrdScalar]
  rw [measurableSet_setOfPred]
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_)))))))
  · refine Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le ?_
      measurable_const)
    exact (((measurable_pi_apply x).comp hν).sub measurable_const).norm
  · exact measurableSet_setOfPred.1 (hLap (stp_loewner_closed _).1.measurableSet)
  · exact measurableSet_setOfPred.1 (hLap (stp_loewner_closed _).2.measurableSet)
  · exact measurableSet_setOfPred.1 (hAQ (stp_opNormLe_closed _).measurableSet)
  · refine Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le ?_
      measurable_const)
    exact ((measurable_pi_apply x).comp hQ1).norm
  · exact measurableSet_setOfPred.1 (measurableSet_le hJ measurable_const)
  · simp only [d]
    exact measurable_const
  · exact measurableSet_setOfPred.1 ((hVc.prodMk
      ((hJ.div measurable_const).sqrt.const_mul _)) stp_opNormLe_closed₂.measurableSet)
  · exact measurableSet_setOfPred.1 ((hm.prodMk hP) (stp_smooth_closed _ _).measurableSet)

end OrdMeas

/-! ### Measurability of the node condition -/

section OrdNode

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The node condition of the stop at node `i` is measurable for the past at `i`. -/
theorem stepTestProb_stageOrd_measurable (E 𝔪 𝔟 ρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i} := by
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV i
  let d₀ := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  have hO := stepTestProb_ordScalar_measurableSet (1 / (1 / 𝔪 * m.im))
    (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟
    (Real.log 𝔪) (capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) CP C
    (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ))
  have e : {ω : GridSpace (Site l) n Ωs | stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i} =
      {ω | (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 𝔟 ρ m g c k ω i).G, (stageData E 𝔪 𝔟 ρ m g c k ω i).ν)) ⁻¹'
          {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
            OrdScalar ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i), q.1, q.2⟩
              d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
              (capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) CP C
              (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ))} := by
    ext ω
    simp only [stageOrd, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    rw [← stp_stageData_eta]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hO)

end OrdNode

/-! ### The observables of the tests are Borel -/

section ObsMeas

variable {α : Type*} {mα : MeasurableSpace α}

/-- Inverses of measurable real matrices are measurable. -/
private theorem stp_minvR {A : α → Matrix (Site l) (Site l) ℝ} (hA : Measurable A) :
    Measurable fun x => (A x)⁻¹ := by
  have e : (fun x => (A x)⁻¹) = fun x => ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have h1 : Measurable fun x => ((A x).det)⁻¹ :=
    (continuous_id.matrix_det.measurable.comp hA).inv
  have h2 : Measurable fun x => (A x).adjugate :=
    (continuous_id.matrix_adjugate.measurable.comp hA)
  exact (continuous_fst.smul continuous_snd).measurable.comp (h1.prodMk h2)

/-- At a fixed mass scale and width, the mass, `C`, `𝓛` and `𝒬` of the state with measurable
resolvent and field are measurable. -/
private theorem stp_resp_meas (mm β : ℝ) {G : α → Matrix (Site l) (Site l) ℂ}
    {ν : α → Site l → ℂ} (hG : Measurable G) (hν : Measurable ν) :
    Measurable (fun x => (⟨mm, β, G x, ν x⟩ : RespData l).mass) ∧
      Measurable (fun x => (⟨mm, β, G x, ν x⟩ : RespData l).C) ∧
      Measurable (fun x => (⟨mm, β, G x, ν x⟩ : RespData l).Lap) ∧
      Measurable (fun x => (⟨mm, β, G x, ν x⟩ : RespData l).Qd) := by
  have hGe : ∀ a b, Measurable fun x => G x a b := fun a b => stp_meas_matrix.1 hG a b
  have hy : ∀ a, Measurable fun x => (ν x a).im := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun x => (⟨mm, β, G x, ν x⟩ : RespData l).mass a := fun a => by
    simp only [RespData.mass, RespData.h, RespData.y]
    exact ((hy a).pow_const 2).const_mul _
  have hC : Measurable fun x => (⟨mm, β, G x, ν x⟩ : RespData l).C := by
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [RespData.C, of_apply, RespData.y]
    exact ((((Complex.measurable_ofReal.comp (hy a).sqrt)).const_mul _).mul
      (hGe a b)).mul (Complex.measurable_ofReal.comp (hy b).sqrt)
  have hT0 : ∀ a b, Measurable fun x => (⟨mm, β, G x, ν x⟩ : RespData l).T0 a b := fun a b => by
    simp only [RespData.T0]
    exact ((stp_meas_matrix.1 hC a b).norm.pow_const 2).div measurable_const
  refine ⟨measurable_pi_iff.2 hmass, hC, ?_, ?_⟩
  · refine stp_meas_matrixR.2 fun a b => ?_
    simp only [RespData.Lap, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact (hmass b).sub (hT0 b b)
    · simp only [hab, ↓reduceIte]
      exact measurable_const.sub (hT0 a b)
  · refine stp_meas_matrix.2 fun a b => ?_
    simp only [RespData.Qd, of_apply, RespData.y]
    exact (((hGe a b).pow_const 2).const_mul _).mul
      (Complex.measurable_ofReal.comp ((hy b).div (hy a)))

/-- An observable reading only the local data, Borel in its resolvent and field at every fixed
mass scale and width, is Borel. -/
theorem stepTestProb_obsBorel_local {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : ∀ mm β : ℝ, Measurable fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      X ⟨mm, β, q.1, q.2⟩) :
    stepTestProb_ObsBorel fun _ d => X d :=
  fun _ _ m₂ β₂ => (hX m₂ β₂).comp measurable_snd

/-- `𝒦 = 𝓛⁻¹` on the complement of constants is Borel. -/
theorem stepTestProb_kObs_borel : stepTestProb_ObsBorel (kObs (l := l)) := by
  refine stepTestProb_obsBorel_local fun mm β => ?_
  obtain ⟨-, -, hL, -⟩ := stp_resp_meas (l := l) mm β measurable_fst measurable_snd
  have h : Measurable fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      offConstInv (⟨mm, β, q.1, q.2⟩ : RespData l).Lap := by
    unfold offConstInv
    exact (continuous_id.sub continuous_const).measurable.comp
      (stp_minvR ((continuous_id.add continuous_const).measurable.comp hL))
  exact (continuous_id.matrix_map Complex.continuous_ofReal).measurable.comp h

/-- The observables `Q` and `𝒫^♮` are Borel. -/
theorem stepTestProb_smObs_borel : ∀ X ∈ smObs (l := l), stepTestProb_ObsBorel X := by
  intro X hX
  simp only [smObs, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl
  · refine stepTestProb_obsBorel_local (X := fun d => analyticQ d.G d.β) fun mm β => ?_
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [analyticQ, of_apply]
    exact ((stp_meas_matrix.1 measurable_fst a b).pow_const 2).const_mul _
  · refine stepTestProb_obsBorel_local (X := pNat) fun mm β => ?_
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [pNat, of_apply]
    exact Complex.measurable_ofReal.comp
      (((stp_meas_matrix.1 measurable_fst a b).norm.pow_const 2).const_mul _)

/-- The observables `ν/y_i`, `Q` and `𝒫^♮` are Borel. -/
theorem stepTestProb_scObs_borel : ∀ X ∈ scObs (l := l), stepTestProb_ObsBorel X := by
  intro X hX
  simp only [scObs, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl
  · intro m₁ β₁ m₂ β₂
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, RespData.y]
      exact ((measurable_pi_apply b).comp (measurable_snd.comp measurable_snd)).div
        (Complex.measurable_ofReal.comp (Complex.measurable_im.comp
          ((measurable_pi_apply b).comp (measurable_snd.comp measurable_fst))))
    · simp only [hab, ↓reduceIte]
      exact measurable_const
  · exact stepTestProb_smObs_borel _ (by simp [smObs])
  · exact stepTestProb_smObs_borel _ (by simp [smObs])

end ObsMeas

/-! ### The node lemma -/

section L2

open scoped Matrix.Norms.L2Operator

local notation "l2n " v:max => ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖

attribute [local instance 2000] rootBranch_matModule

/-- The squared Euclidean norm is the sum of squares. -/
private theorem stp_l2_sq (v : Site l → ℂ) : (l2n v) ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

/-- `‖Av‖ ≤ ‖A‖‖v‖` in the Euclidean norms. -/
private theorem stp_mulVec_le (A : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    l2n (A *ᵥ v) ≤ ‖A‖ * l2n v := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

/-- The Euclidean operator norm bound gives the counting operator bound. -/
private theorem stp_opNormLe_of_norm {A : Matrix (Site l) (Site l) ℂ} {c : ℝ}
    (h : ‖A‖ ≤ c) : OpNormLe A c := by
  intro v
  have h1 : l2n (A *ᵥ v) ≤ c * l2n v :=
    (stp_mulVec_le A v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← stp_l2_sq, ← stp_l2_sq]
  calc (l2n (A *ᵥ v)) ^ 2 ≤ (c * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = c ^ 2 * (l2n v) ^ 2 := by ring

/-- The counting operator bound gives the Euclidean operator norm bound. -/
private theorem stp_norm_of_opNormLe {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : OpNormLe A c) : ‖A‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  have e1 : Matrix.toEuclideanCLM (n := Site l) (𝕜 := ℂ) A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  have e2 : (WithLp.toLp 2 x.ofLp : EuclideanSpace ℂ (Site l)) = x := rfl
  rw [← stp_l2_sq, ← stp_l2_sq, e2] at h1
  rw [e1]
  have h2 : (l2n (A *ᵥ x.ofLp)) ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp h2

/-- If `K G = 1` and `a ‖v‖ ≤ ‖K v‖` for all `v`, then `‖G‖ ≤ 1/a`. -/
private theorem stp_inv_norm {K G : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hKG : K * G = 1) (hlow : ∀ v, a * l2n v ≤ l2n (K *ᵥ v)) : ‖G‖ ≤ 1 / a := by
  refine stp_norm_of_opNormLe (by positivity) fun v => ?_
  have h1 := hlow (G *ᵥ v)
  rw [mulVec_mulVec, hKG, one_mulVec] at h1
  have h2 : l2n (G *ᵥ v) ≤ 1 / a * l2n v := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha]
    linarith
  rw [← stp_l2_sq, ← stp_l2_sq]
  calc (l2n (G *ᵥ v)) ^ 2 ≤ (1 / a * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = (1 / a) ^ 2 * (l2n v) ^ 2 := by ring

/-- A lower bound `a ‖v‖ ≤ ‖M v‖` with `a > 0` makes `M` invertible. -/
private theorem stp_det_of_low {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ v, a * l2n v ≤ l2n (M *ᵥ v)) : IsUnit M.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hlow v
  rw [hv] at h1
  have h2 : l2n v = 0 := by
    have : a * l2n v ≤ 0 := by simpa using h1
    have hn := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
    nlinarith
  apply hv0
  have := (norm_eq_zero.mp h2)
  simpa using congrArg WithLp.ofLp this

/-- The reverse triangle inequality in the Euclidean norm. -/
private theorem stp_l2_sub (a b : Site l → ℂ) : l2n a - l2n b ≤ l2n (a - b) := by
  rw [WithLp.toLp_sub]
  exact norm_sub_norm_le _ _

/-- An operator bound `‖Q‖ ≤ 1/4` makes `I − Q` invertible with `‖(I − Q)⁻¹‖ ≤ 4/3`. -/
theorem stp_invCap {Q : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q (1 / 4)) :
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ (4 / 3) := by
  have hlow : ∀ v, (3 / 4 : ℝ) * l2n v ≤ l2n ((1 - Q) *ᵥ v) := by
    intro v
    have h1 : l2n (Q *ᵥ v) ≤ 1 / 4 * l2n v := by
      have h2 : (l2n (Q *ᵥ v)) ^ 2 ≤ (1 / 4 * l2n v) ^ 2 := by
        rw [stp_l2_sq, mul_pow, stp_l2_sq]
        exact hQ v
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
    have h3 := stp_l2_sub v (Q *ᵥ v)
    rw [sub_mulVec, one_mulVec]
    linarith
  have hdet := stp_det_of_low (by norm_num : (0 : ℝ) < 3 / 4) hlow
  refine ⟨hdet, stp_opNormLe_of_norm ?_⟩
  have := stp_inv_norm (by norm_num : (0 : ℝ) < 3 / 4) (mul_nonsing_inv _ hdet) hlow
  rwa [one_div_div] at this

end L2

/-- The installation of a symmetric matrix is symmetric. -/
private theorem stp_install_symm (V Ψ : Matrix (Site l) (Site l) ℝ) (hΨ : Ψᵀ = Ψ) :
    (install V Ψ)ᵀ = install V Ψ := by
  have hW : (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V)ᵀ = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
    have h : IsSelfAdjoint (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V) := cfc_predicate _ V
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact h.star_eq
  simp only [install, transpose_mul, hW, hΨ, Matrix.mul_assoc]

/-- The installed correction is symmetric. -/
private theorem stp_corrE_symm {Ω κ : Type*} (c : StageCorr l Ω κ) (j : ℕ) (ω : Ω) :
    (stageCorrE c j ω)ᵀ = stageCorrE c j ω := by
  classical
  unfold stageCorrE
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun i _ => stp_install_symm _ _ ?_
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- The base matrices of the stage process are real symmetric. -/
private theorem stp_stageBase_realSym {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω)
    (j : ℕ) : RealSym (stageBase Y c ω j) := by
  have hS : ((∑ j' ∈ Finset.range j, stageCorrE c j' ω)ᵀ) = ∑ j' ∈ Finset.range j,
      stageCorrE c j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => stp_corrE_symm c j' ω
  have hh : RealSym (hopping l) := Probe.realSym_hopping
  refine ⟨?_, fun x z => ?_⟩
  · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBase, hh.2]
/-- A positive solution at the scaled state `baseData H₀ E γ Y p ν` with `Y > 0` comes from a
positive root `ν` of (4.2) for `H₀ + diag Z`. -/
private theorem stp_unscale {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (h : RootState (baseData H0 E γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, H, E', -, hν, hG⟩ := h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hP
  have hGd : (baseData H0 E γ Y p ν).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hunit : IsUnit P.det := by
    by_contra hn
    have hz : (baseData H0 E γ Y p ν).G = 0 := by
      rw [hGd, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
    have hGu : IsUnit (baseData H0 E γ Y p ν).G.det := by
      rw [hG]
      exact Matrix.isUnit_nonsing_inv_det _ hν.1
    rw [hz] at hGu
    simp at hGu
  refine ⟨hunit, fun x => ?_, fun x => ?_⟩
  · have h1 := hν.2.1 x
    rw [← hG, hGd] at h1
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • P⁻¹) x x at h1
    rw [Matrix.smul_apply, smul_eq_mul, div_eq_iff hY0] at h1
    rw [h1]
    push_cast
    field_simp
    rfl
  · have h1 := hν.2.2 x
    change 0 < (ν x / (Y : ℂ)).im at h1
    rw [Complex.div_ofReal_im] at h1
    exact (div_pos_iff_of_pos_right hY).mp h1

omit [NeZero l] in
/-- The analytic matrix is invariant under the scaling `(G, β) ↦ (Y⁻¹G, Y²β)` of the state. -/
private theorem stp_analyticQ_scale {Y : ℝ} (hY : Y ≠ 0) (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) :
    analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp


section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The node lemma: at a node `k_j ≤ i < k_{j+1}` where the node condition of the stop holds,
with `𝔟^{−d/10⁴} ≤ 1/4`, `δ = C Y^{−0.15} + 𝔟^{−ϑ} ≤ 1/2` and `V ≥ |m| + Y + 2/Y`, the
hypotheses of Proposition 7 [cl:out] other than `V ≥ max(l², β_i⁻¹)` hold for the base
`H₀^{(j+1)}` at the state `(Z_i, s_i)` from the realized root `ν_i`, with `C₀ = 4/3`, and the
frozen data of the node is the base data of `ν_i`. -/
theorem stepTestProb_node (E 𝔪 𝔟 ρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hji : k j ≤ i) (hij : i < k (j + 1))
    (hord : stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) :
    RealSym (stageBase m.im c ω (j + 1)) ∧
      IsPositiveRoot (respHam' (stageBase m.im c ω (j + 1)) (gridX g (1 / 𝔪) i ω)) E
        (remVar (1 / 𝔪) (gridTime g i)) ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0) ∧
      InvBound (branchData' (stageBase m.im c ω (j + 1)) (1 / (1 / 𝔪)) E (1 / 𝔪)
        (fun _ => (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0)
        (gridX g (1 / 𝔪) i ω, gridTime g i)) (4 / 3) ∧
      FieldCap (branchData' (stageBase m.im c ω (j + 1)) (1 / (1 / 𝔪)) E (1 / 𝔪)
        (fun _ => (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0)
        (gridX g (1 / 𝔪) i ω, gridTime g i)) V ∧
      stageData E 𝔪 𝔟 ρ m g c k ω i = baseData (stageBase m.im c ω (j + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) i ω, gridTime g i) ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0) := by
  set ν₀ := (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0 with hν₀
  set d := stageData E 𝔪 𝔟 ρ m g c k ω i with hd_def
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hji)
  have hlj := stp_lastJoin hk hji hij
  have hd : d = baseData (stageBase m.im c ω (j + 1)) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ := by
    simp only [hd_def, stageData, hk0, ↓reduceIte, hlj, hν₀]
  obtain ⟨hsome, hO⟩ := hord
  have hRS := stp_stageBase_realSym m.im c ω (j + 1)
  have hroot : IsPositiveRoot (respHam' (stageBase m.im c ω (j + 1)) (gridX g (1 / 𝔪) i ω)) E
      (remVar (1 / 𝔪) (gridTime g i)) ν₀ := by
    have h1 := (stage_rootState E 𝔪 𝔟 ρ m g c k hk h𝔪 hY h𝔟 ω).2 i
      ((hk.monotone (Nat.zero_le j)).trans hji) hsome
    rw [← hd_def, hd] at h1
    exact stp_unscale (p := (gridX g (1 / 𝔪) i ω, gridTime g i)) hY h1
  set P := fieldPencil (respHam' (stageBase m.im c ω (j + 1)) (gridX g (1 / 𝔪) i ω)) E
    (remVar (1 / 𝔪) (gridTime g i)) ν₀ with hP
  have hQd : OpNormLe (analyticQ d.G d.β) (1 / 4) := by
    have h1 := hO.2.2.2.1
    have h0 : 0 ≤ 𝔟 ^ (-(dExp / 10000)) := Real.rpow_nonneg (by linarith) _
    intro v
    refine (h1 v).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _))
    exact pow_le_pow_left₀ h0 hQ 2
  have hQ' : OpNormLe (analyticQ P⁻¹ (remVar (1 / 𝔪) (gridTime g i))) (1 / 4) := by
    have h1 : d.G = ((m.im⁻¹ : ℝ) : ℂ) • P⁻¹ := by rw [hd]; rfl
    have h2 : d.β = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) := by rw [hd]; rfl
    rw [h1, h2, stp_analyticQ_scale hY.ne'] at hQd
    exact hQd
  obtain ⟨hdet, hop⟩ := stp_invCap hQ'
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  have hβ : 0 < remVar (1 / 𝔪) (gridTime g i) := mul_pos hγ (Real.exp_pos _)
  have hinv : InvBound ⟨1 / (1 / 𝔪), remVar (1 / 𝔪) (gridTime g i), P⁻¹, ν₀⟩ (4 / 3) := by
    refine (invBound_iff_opNormLe _ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · simp only [RespData.h]
      positivity
    · intro x
      exact hroot.2.2 x
  have hcap : ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := by
    intro x
    have h1 := hO.1 x
    have hdν : d.ν x = ν₀ x / (m.im : ℂ) := by rw [hd]; rfl
    rw [hdν] at h1
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    have e : ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) := by ring
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h1
    have h2 : ‖ν₀ x - m‖ ≤ m.im / 2 := by nlinarith
    have h3 : ‖ν₀ x‖ ≤ ‖m‖ + m.im / 2 := by
      have := norm_sub_norm_le (ν₀ x) m
      linarith
    have h4 : m.im / 2 ≤ (ν₀ x).im := by
      have := Complex.abs_im_le_norm (ν₀ x - m)
      rw [Complex.sub_im] at this
      have := (abs_le.1 (this.trans h2)).1
      linarith
    have h5 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    linarith
  exact ⟨hRS, hroot, hinv, hcap, hd⟩

/-- Regularity at a node: under the hypotheses of the node lemma, `V ≥ max(l², β_i⁻¹)` and
`0 < ρ ≤ (1000 · 4/3)⁻¹V^{−18}`, every entry of each observable `ν/y_i`, `Q`, `𝒫^♮` of stage `j`
at node `i` is `C²` in the potential at the realized potential `Z_i`. -/
theorem stepTestProb_node_contDiff (E 𝔪 𝔟 ρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n)
    {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (hji : k j ≤ i) (hij : i < k (j + 1))
    (hord : stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V) (hρ : 0 < ρ)
    (hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    ∀ X ∈ scObs (l := l), ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := by
  obtain ⟨hRS, hroot, hinv, hcap, -⟩ := stepTestProb_node E 𝔪 𝔟 ρ CP Bs C ϑ V m g c k ω j i hk
    h𝔪 hY h𝔟 hji hij hord hQ hδ hVm
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch (4 / 3) (by norm_num)
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  obtain ⟨hbranch, hpU, -, hstep, -, hder⟩ := hbr l (stageBase m.im c ω (j + 1)) E (1 / 𝔪) V ρ
    (gridX g (1 / 𝔪) i ω, gridTime g i) ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0) hRS hγ hV hβV
    hroot hinv hcap hρ hρle
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hV18' : 0 ≤ V ^ (-18 : ℝ) := Real.rpow_nonneg hV0.le _
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  set H0 := stageBase m.im c ω (j + 1) with hH0
  set ν₀ := (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ} with hU
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E (1 / 𝔪) ρ q ν₀).getD 0
    with hν
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hst : ∀ q ∈ U, ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2 := fun q hq => (hstep q hq).2
  obtain ⟨h, -⟩ := be_prim (H0 := H0) (E := E) (γ := 1 / 𝔪) (V := V) (ρ := ρ) (Cd := Cd) (A := A)
    (p := p) (ν₀ := ν₀) (ν := ν) (U := U) hRS hγ hV hβV hroot hcap hρV hCd hA hbranch hds
    hst hder
  have hUo : IsOpen U := hbranch.1
  have key : ∀ F : (Site l → ℝ) × ℝ → ℂ, ContDiffOn ℝ 3 F U →
      ContDiffAt ℝ 2 (fun Z => F (Z, gridTime g i)) (gridX g (1 / 𝔪) i ω) := by
    intro F hF
    have h1 : ContDiffAt ℝ 3 F p := hF.contDiffAt (hUo.mem_nhds hpU)
    have h2 : ContDiffAt ℝ 3 (fun Z : Site l → ℝ => (Z, gridTime g i)) (gridX g (1 / 𝔪) i ω) :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (h1.comp (gridX g (1 / 𝔪) i ω) h2).of_le (by norm_num)
  intro X hX a b
  simp only [scObs, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl
  · by_cases hab : a = b
    · subst hab
      have hc : ContDiffOn ℝ 3 (fun q => ν q a / (m.im : ℂ) /
          (((stageData E 𝔪 𝔟 ρ m g c k ω i).y a : ℝ) : ℂ)) U :=
        ((contDiffOn_pi.1 hbranch.2.1 a).div_const _).div_const _
      refine (key _ hc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z => ?_)
      simp only [stageObsFn, diagonal_apply_eq]
      congr 1
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun Z => ?_)
      simp only [stageObsFn, diagonal_apply_ne _ hab]
  · refine (key _ (be_obs_Q h hY a b).2.1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun Z => ?_)
    simp only [stageObsFn, stageLocal]
    rfl
  · refine (key _ (be_obs_pNat h hY a b).2.1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun Z => ?_)
    simp only [stageObsFn, stageLocal]
    rfl

end Node

/-! ### Measurability of the smoothing tests -/

section SmMeas

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Under the hypotheses of the node regularity at every node of stage `j`, the observables
`ν/y_i`, `Q` and `𝒫^♮` of stage `j` are `C²` in the potential at the realized potential at every
node before the stop. -/
theorem stepTestProb_reg (E 𝔪 𝔟 aρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (j : ℕ) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : ∀ i, k j ≤ i → i < k (j + 1) → (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V)
    (hρle : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    ∀ X ∈ scObs (l := l), ∀ ω i, k j ≤ i →
      i < k j + stageStop (stageOrd E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g c k ω) k j →
      ∀ a b : Site l, ContDiffAt ℝ 2
        (fun Z => stageObsFn E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := by
  intro X hX ω i h1 h2 a b
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hρ : 0 < ((l : ℝ) ^ 2) ^ (-aρ) := Real.rpow_pos_of_pos (by positivity) _
  have hlt : i - k j < stageStop (stageOrd E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g c k ω)
      k j := by omega
  have hord := stepTestProb_stop_ok _ k j hlt
  rw [Nat.add_sub_cancel' h1] at hord
  have hij : i < k (j + 1) := by
    have := stepTestProb_stop_le (stageOrd E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g c k ω)
      k j
    have := hk (Nat.lt_add_one j)
    omega
  exact stepTestProb_node_contDiff E 𝔪 𝔟 _ CP Bs C ϑ V m g c k ω j i hk h𝔪 hY h𝔟 h1 hij hord
    hQ hδ hVm hV (hβV i h1 hij) hρ hρle X hX a b

/-- The smoothing tests `𝒯^sm` of stage `j` are measurable for the past at `k_{j+1}`, under the
hypotheses of the node regularity at every node of the stage. -/
theorem stepTestProb_smTests_measurable (E 𝔪 𝔟 aρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n)
    {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (j : ℕ)
    (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV' : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : ∀ i, k j ≤ i → i < k (j + 1) → (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V)
    (hρle : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    MeasurableSet[gridPast (k (j + 1))] (smTests E 𝔪 𝔟 aρ CP Bs C ϑ m g k c j) := by
  have hreg := stepTestProb_reg E 𝔪 𝔟 aρ CP Bs C ϑ V m g c k j hk h𝔪 hY h𝔟 hQ hδ hVm hV hβV
    hρle
  have hsub : ∀ X ∈ smObs (l := l), X ∈ scObs (l := l) := by
    intro X hX
    simp only [smObs, scObs, List.mem_cons, List.not_mem_nil, or_false] at hX ⊢
    tauto
  refine stepTestProb_stageTestOK_measurable E 𝔪 𝔟 _ m g c k hk hΦ hV' hY.ne' _ smObs smObs _ _
    j ?_ stepTestProb_smObs_borel stepTestProb_smObs_borel ?_ ?_
  · intro i hi
    exact (gridPast_mono hi.le) _
      (stepTestProb_stageOrd_measurable E 𝔪 𝔟 _ CP Bs C ϑ m g c k hk.monotone hΦ hV' i)
  · intro X hX ω i h1 h2 a b
    exact (hreg X (hsub X hX) ω i h1 h2 a b).differentiableAt (by norm_num)
  · intro X hX ω i h1 h2 a b
    exact hreg X (hsub X hX) ω i h1 h2 a b

end SmMeas

end Anderson2D.Stage
