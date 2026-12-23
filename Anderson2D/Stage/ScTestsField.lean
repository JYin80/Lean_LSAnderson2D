module

public import Anderson2D.Stage.StepTestsE
public import Anderson2D.Stage.StartProb
public import Anderson2D.Evol.ComparisonStep

/-!
# Scalar stage tests with the scalar field

The scalar stage tests with the martingale primitive of the scalar field `ν` added, their failure
bound, the scalar path piece on `startEvent`, and the scalar step from these pieces
(Proposition 8 [wa:prop]).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The scalar primitive observables of the stage tests with the field `diag ν` added: the
martingale primitive of the scalar field `ν` (Proposition 8 [wa:prop]). -/
def scObs' : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  scObs ++ [fun _ d => diagonal d.ν]

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The scalar stage tests with `scObs'` in the primitive and chaos lists. -/
def scTestsE' (E 𝔪 𝔟 aρ CP Bs C ϑ L₀ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let OK := stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k
  {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k OK scObs' (scObs' ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j ∧
    InvTestOKE E 𝔪 𝔟 ρ m g ℰ k OK L₀ (𝔟 ^ (-(dExp / 100))) ω j}

end Process

/-! ### Causality of the tests of the `ℰ`-process -/

section CausalF

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The last join of a node of stage `j` is `j`. -/
private theorem scf_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem scf_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem scf_post_congr (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν := by
  have hB := scf_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 m g ℰ k ω j ν = stagePreOfE E 𝔪 m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem scf_preRoot_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [scf_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      scf_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the base, the roots and the states of the `ℰ`-process read the corrections at
joins `≤ j` only. -/
private theorem scf_node_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
  have hB := scf_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := scf_preRoot_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν :=
    fun ν => scf_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := scf_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The observables of stage `j` at a node of the stage read the corrections at joins `≤ j`
only. -/
private theorem scf_obs_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) (i : ℕ) (hi : k j ≤ i) (hi' : i < k (j + 1))
    (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :
    stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i := by
  obtain ⟨hB, hN⟩ := scf_node_causal E 𝔪 𝔟 ρ m g ℰ ℰ' k hk ω j h
  obtain ⟨hR, hD⟩ := hN i hi hi'
  have hL : stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageLocalE E 𝔪 𝔟 ρ m g ℰ' k ω j i := by
    funext Z
    simp only [stageLocalE, hB, hR]
  funext Z
  simp only [stageObsFnE, hD, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The ordinary conditions at a node of stage `j` read the corrections at joins `≤ j` only. -/
private theorem scf_ord_causal (E 𝔪 𝔟 ρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) (i : ℕ) (hi : k j ≤ i) (hi' : i < k (j + 1)) :
    stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i ↔ stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ' k ω i := by
  obtain ⟨-, hN⟩ := scf_node_causal E 𝔪 𝔟 ρ m g ℰ ℰ' k hk ω j h
  obtain ⟨hR, hD⟩ := hN i hi hi'
  simp only [stageOrdE, hR, hD]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem scf_stageTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) → ∀ X,
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i) :
    StageTestOKE E 𝔪 𝔟 ρ m g ℰ k OK obs obsχ tol tolχ ω j ↔
      StageTestOKE E 𝔪 𝔟 ρ m g ℰ' k OK' obs obsχ tol tolχ ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X) ω k₁ k₂ =
        gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X) ω k₁ k₂ := by
    intro X k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  have hchaos : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j → ∀ a a',
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace)) =
      ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace) := by
    intro X k₁ k₂ h1 h2 a a'
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  unfold StageTestOKE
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
/-- The invariance test of stage `j` reads the node condition and `𝒦` only at the nodes of the
stage. -/
private theorem scf_invTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop) (L₀ tol : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) →
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j kObs i = stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j kObs i) :
    InvTestOKE E 𝔪 𝔟 ρ m g ℰ k OK L₀ tol ω j ↔ InvTestOKE E 𝔪 𝔟 ρ m g ℰ' k OK' L₀ tol ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j kObs) ω k₁ k₂ =
        gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j kObs) ω k₁ k₂ := by
    intro k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega)]
  unfold InvTestOKE
  simp only [← hτ]
  constructor
  · intro h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
    rw [← hprim k₁ k₂ hk₁ hk₃]
    exact h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
  · intro h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
    rw [hprim k₁ k₂ hk₁ hk₃]
    exact h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The tests `scTestsE'` are causal in the corrections (for a strictly increasing division). -/
private theorem scf_scTests_causal (E 𝔪 𝔟 aρ CP Bs C ϑ L₀ : ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE (fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j) := by
  intro ℰ ℰ' j ω h
  have hOK : ∀ r, r < k (j + 1) - k j →
      (stageOrdE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g ℰ k ω (k j + r) ↔
        stageOrdE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g ℰ' k ω (k j + r)) := fun r hr =>
    scf_ord_causal E 𝔪 𝔟 _ CP Bs C ϑ m g ℰ ℰ' k hk ω j h (k j + r) (by omega) (by omega)
  have hF := fun i hi hi' X =>
    scf_obs_causal E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ ℰ' k hk ω j h i hi hi' X
  simp only [scTestsE', Set.mem_ofPred_eq]
  rw [scf_stageTestOK_congr E 𝔪 𝔟 _ m g ℰ ℰ' k hk _ _ _ _ _ _ ω j hOK hF,
    scf_invTestOK_congr E 𝔪 𝔟 _ m g ℰ ℰ' k hk _ _ L₀ _ ω j hOK
      fun i hi hi' => hF i hi hi' _]

/-- The tests `scTestsE'` of the `ℰ`-process for `ℰ = stageCorrE c` are the stage and invariance
tests of the single-partition family `c` with the observables `scObs'`. -/
private theorem scf_eq_E (E 𝔪 𝔟 aρ CP Bs C ϑ L₀ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (j : ℕ) :
    {ω | StageTestOK E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k
        (stageOrd E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g c k) scObs' (scObs' ++ [kObs])
        (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j ∧
      InvTestOK E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k
        (stageOrd E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g c k) L₀ (𝔟 ^ (-(dExp / 100))) ω j} =
      scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k (stageCorrE c) j := by
  simp only [scTestsE', StageTestOK, StageTestOKE, InvTestOK, InvTestOKE, stageObsFn_eq_E,
    stageOrd_eq_E]

end CausalF

/-! ### The field `diag ν` at a node -/

section FieldNode

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The field `diag ν` is Borel in the local data. -/
private theorem scf_field_borel :
    stepTestProb_ObsBorel (fun (_ : RespData l) (d : RespData l) => diagonal d.ν) := by
  refine stepTestProb_obsBorel_local (X := fun d => diagonal d.ν) fun _ _ => ?_
  refine stp_meas_matrix.2 fun a b => ?_
  simp only [diagonal_apply]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]
    exact (measurable_pi_apply b).comp measurable_snd
  · simp only [hab, ↓reduceIte]
    exact measurable_const

/-- The observables `scObs'` are Borel. -/
private theorem scf_obs_borel : ∀ X ∈ scObs' (l := l), stepTestProb_ObsBorel X := by
  intro X hX
  rcases List.mem_append.1 hX with hX | hX
  · exact stepTestProb_scObs_borel X hX
  · rw [List.mem_singleton] at hX
    subst hX
    exact scf_field_borel

/-- At a node where the node condition holds and `C·Y^{−0.15} + 𝔟^{−ϑ} ≤ 1/2`, the imaginary part
`y` of the field of the frozen data lies in `[1/2, 3/2]`. -/
private theorem scf_y (E 𝔪 𝔟 ρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) (hY : 0 < m.im) (hord : stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i)
    (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2) (x : Site l) :
    1 / 2 ≤ (stageData E 𝔪 𝔟 ρ m g c k ω i).y x ∧
      (stageData E 𝔪 𝔟 ρ m g c k ω i).y x ≤ 3 / 2 := by
  set d := stageData E 𝔪 𝔟 ρ m g c k ω i with hd
  have h1 := hord.2.1 x
  have h2 : (m / (m.im : ℂ)).im = 1 := by
    rw [Complex.div_ofReal_im, div_self hY.ne']
  have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
  rw [Complex.sub_im, h2] at h3
  have := abs_le.1 (h3.trans (h1.trans hδ))
  change 1 / 2 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 3 / 2
  constructor <;> linarith [this.1, this.2]

/-- Where the frozen `y` does not vanish, the field `diag ν` is `y_a` times the field `ν/y` in
the entry `(a, b)`. -/
private theorem scf_field_eq (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hy : ∀ a, (stageData E 𝔪 𝔟 ρ m g c k ω i).y a ≠ 0) (a b : Site l) :
    (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j (fun _ d => diagonal d.ν) i Z a b) =
      fun Z => (stageData E 𝔪 𝔟 ρ m g c k ω i).y a • stageObsFn E 𝔪 𝔟 ρ m g c k ω j
        (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i Z a b := by
  funext Z
  simp only [stageObsFn, diagonal_apply]
  split_ifs with hab
  · subst hab
    have hc : (((stageData E 𝔪 𝔟 ρ m g c k ω i).y a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy a
    rw [Complex.real_smul]
    field_simp
  · simp

/-- At a node with `1/2 ≤ y ≤ 3/2`, the bracket `v∑_y‖∂_yF w‖² ≤ t‖w‖²` (and its adjoint form), the
Hessian cap `K` and the `C²` regularity of the field `ν/y` give those of the field `diag ν` with
`4t` and `2K`. -/
private theorem scf_node (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) {t K : ℝ} (ht : 0 ≤ t)
    (hy : ∀ a, 1 / 2 ≤ (stageData E 𝔪 𝔟 ρ m g c k ω i).y a ∧
      (stageData E 𝔪 𝔟 ρ m g c k ω i).y a ≤ 3 / 2)
    (hv : 0 ≤ g.stepVarN (1 / 𝔪) i)
    (hreg : ∀ a b : Site l, ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j
      (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i Z a b) (gridX g (1 / 𝔪) i ω))
    (hbr : ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i * ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
        (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i y *ᵥ w) p‖ ^ 2 ≤
          t * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i * ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
        (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          t * ∑ p, ‖w p‖ ^ 2)
    (hK : ∀ a a' y y' : Site l, ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j
      (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i) (gridX g (1 / 𝔪) i ω)
        a a' y y'‖ ≤ K) :
    (∀ a b : Site l, ContDiffAt ℝ 2
      (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j (fun _ d => diagonal d.ν) i Z a b)
        (gridX g (1 / 𝔪) i ω)) ∧
    (∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i * ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
        (fun _ d => diagonal d.ν) i y *ᵥ w) p‖ ^ 2 ≤ 4 * t * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i * ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
        (fun _ d => diagonal d.ν) i y)ᴴ *ᵥ w) p‖ ^ 2 ≤ 4 * t * ∑ p, ‖w p‖ ^ 2) ∧
    ∀ a a' y y' : Site l, ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j (fun _ d => diagonal d.ν) i)
      (gridX g (1 / 𝔪) i ω) a a' y y'‖ ≤ 2 * K := by
  set d := stageData E 𝔪 𝔟 ρ m g c k ω i with hd
  set v := g.stepVarN (1 / 𝔪) i with hvdef
  have hy0 : ∀ a, d.y a ≠ 0 := fun a => by linarith [(hy a).1]
  have hfe := scf_field_eq E 𝔪 𝔟 ρ m g c k ω j i hy0
  set yc : Site l → ℂ := fun a => ((d.y a : ℝ) : ℂ) with hyc
  have hD : ∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j (fun _ d => diagonal d.ν) i y =
      diagonal yc * stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
        (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i y := by
    intro y
    ext a b
    rw [diagonal_mul]
    simp only [stepTestBound_D, of_apply]
    rw [hfe a b, fderiv_fun_const_smul ((hreg a b).differentiableAt (by norm_num)),
      smul_apply, Complex.real_smul]
  have hsq : ∀ (a : Site l) (z : ℂ), ‖yc a * z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
    intro a z
    rw [hyc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h := hy a
    have h4 : d.y a ^ 2 ≤ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have hstar : star yc = yc := by
    funext a
    simp [hyc, Complex.conj_ofReal]
  refine ⟨fun a b => ?_, fun w => ⟨?_, ?_⟩, fun a a' y y' => ?_⟩
  · rw [hfe a b]
    exact (hreg a b).const_smul _
  · have h := (hbr w).1
    have e : ∀ y p, (stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j (fun _ d => diagonal d.ν) i y *ᵥ w) p =
        yc p * (stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
          (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i y *ᵥ w) p := by
      intro y p
      rw [hD, ← mulVec_mulVec, mulVec_diagonal]
    simp only [e]
    calc v * ∑ y, ∑ p, ‖yc p * (stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
          (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i y *ᵥ w) p‖ ^ 2 ≤
        v * ∑ y, ∑ p, 4 * ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
          (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i y *ᵥ w) p‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun p _ => hsq p _) hv
      _ = 4 * (v * ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
          (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i y *ᵥ w) p‖ ^ 2) := by
          simp only [← Finset.mul_sum]
          ring
      _ ≤ 4 * (t * ∑ p, ‖w p‖ ^ 2) := by linarith
      _ = 4 * t * ∑ p, ‖w p‖ ^ 2 := by ring
  · set w' : Site l → ℂ := fun p => yc p * w p with hw'
    have h := (hbr w').2
    have e : ∀ y, (stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j (fun _ d => diagonal d.ν) i y)ᴴ *ᵥ w =
        (stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j
          (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i y)ᴴ *ᵥ w' := by
      intro y
      rw [hD, conjTranspose_mul, diagonal_conjTranspose, hstar, ← mulVec_mulVec]
      congr 1
      funext p
      rw [mulVec_diagonal]
    simp only [e]
    have hw : ∑ p, ‖w' p‖ ^ 2 ≤ 4 * ∑ p, ‖w p‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hsq p (w p)
    calc _ ≤ t * ∑ p, ‖w' p‖ ^ 2 := h
      _ ≤ t * (4 * ∑ p, ‖w p‖ ^ 2) := mul_le_mul_of_nonneg_left hw ht
      _ = 4 * t * ∑ p, ‖w p‖ ^ 2 := by ring
  · have hc := hK a a' y y'
    have hK0 : 0 ≤ K := (norm_nonneg _).trans hc
    simp only [stageHess, of_apply] at hc ⊢
    rw [hfe a a', iteratedFDeriv_const_smul_apply' (hreg a a'),
      smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [(hy a).1])]
    have h1 := (hy a).2
    have h2 := norm_nonneg (iteratedFDeriv ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j
      (fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) i Z a a')
        (gridX g (1 / 𝔪) i ω) ![Pi.single y 1, Pi.single y' 1])
    nlinarith

end FieldNode

/-- The scalar test piece over an abstract correction sequence, with the tests `scTestsE'`. -/
def ScTestsStmtE' (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∀ CP Bs : ℝ, 0 < CP → 0 < Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ C ϑ : ℝ, 0 < C → 0 < ϑ → ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    TestCausalE (fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j) ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j)) ∧
    (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j)ᶜ (𝔪 ^ (-DS) / 4))

set_option maxHeartbeats 1000000 in
-- the node bounds, both failure bounds and the rates share one context
/-- The failure bound of the scalar tests `scTestsE'` (Proposition 8 [wa:prop]). -/
theorem scTests_probE' (aE cg Cg : ℝ) : ScTestsStmtE' aE cg Cg := by
  intro haE hcg _ CP Bs _ _ B₀ DS Ab aρ hB₀ hDS hAb haρ C ϑ hC hϑ L₀ hL₀
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos hAb0 (by linarith)
  have ha' : 0 < 2 * B₀ + 64 := by linarith
  obtain ⟨Can, hCan0, hCan⟩ := stb_analytic_ex ha
  obtain ⟨CW, hCW0, hW⟩ := loc_facts (4 / 3) (2 * B₀ + 64) (by norm_num) ha'
  have hLoc : stepTestBound_Loc CW (2 * B₀ + 64) := fun L _ H0 E γ Y 𝔟 ν U p hst =>
    (hW L H0 E γ Y 𝔟 ν U p hst).2.2.2.2.2.2.2.2.1
  obtain ⟨Cinv, 𝔪i, hCi, hcl⟩ :=
    cl_inverse' (4 / 3) (2 * B₀ + 64) cg Cg aE (B₀ + 1) (by norm_num) ha' hcg haE
  have hInv : stepTestBound_Inv Cinv 𝔪i (2 * B₀ + 64) cg Cg aE (B₀ + 1) := by
    intro 𝔪 h𝔪 L _ hl4 hlC E hE m hm hgap H0 ν U p hst hp d Kd Nr hy h1 h2 r hr hK
    exact (hcl 𝔪 h𝔪 L hl4 hlC E hE m hm hgap H0 ν U p hst hp hy h1 h2).2 r hr hK
  obtain ⟨Ck, hCk0, hCk⟩ := offConstInv_caps
  set Cθ : ℝ := Can + CW + 3 * Cinv / 2 with hCθdef
  have hCθ0 : 0 < Cθ := by positivity
  have hCθ : Can ≤ Cθ ∧ CW ≤ Cθ ∧ 3 * Cinv ≤ 2 * Cθ := ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨𝔪₁, h𝔪₁, hfr⟩ := stb_frame aE haE B₀ Ab aρ C ϑ hAb haρ hC hϑ
  obtain ⟨𝔪w, -, hwin⟩ := refU_window aE cg Cg 0 haE hcg (by norm_num)
  have hdE : 0 < dExp := by norm_num [dExp]
  have hT : 0 < 2 * L₀ := by linarith
  have hT' : 0 < 2 * (L₀ + 1 / 2) := by linarith
  obtain ⟨𝔪p, h𝔪p, hlog⟩ := stb_log_large (K0 := Real.log (24 * (2 * (L₀ + 1 / 2) + 4)))
    (K1 := 2 * B₀ + 2 + DS) (K2 := 32 * (4 * Cθ) * (L₀ + 1 / 2)) (e := dExp * 32 / 900 / Ab)
    (Real.log_nonneg (by nlinarith)) (by linarith) (by positivity) (by positivity)
  set C12 : ℝ := Nat.factorial 12 * 2 ^ 12 with hC12
  set CK : ℝ := 128 * (Cd + 16) ^ 3 + Ck * 65600 ^ 3 * (Cd + 16) ^ 18 * 8 ^ 4 with hCK
  refine ⟨36 * A + 133 + DS,
    max (max (max 𝔪₁ 𝔪p) (max (24 * C12) (3456 * CK ^ 2))) (max 𝔪i 𝔪w), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪b l _ _ hl32 hlB E hE m hm hgr n Ωs _ P _ g hmesh N k hdiv
  have hA1 : max (max 𝔪₁ 𝔪p) (max (24 * C12) (3456 * CK ^ 2)) ≤ 𝔪 :=
    (le_max_left _ _).trans h𝔪
  have hA2 : max 𝔪i 𝔪w ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1' : 𝔪₁ ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans hA1
  have h𝔪p' : 𝔪p ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans hA1
  have h𝔪D : 24 * C12 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans hA1
  have h𝔪K : 3456 * CK ^ 2 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_right _ _)).trans hA1
  have h𝔪i : 𝔪i ≤ 𝔪 := (le_max_left _ _).trans hA2
  have h𝔪w : 𝔪w ≤ 𝔪 := (le_max_right _ _).trans hA2
  have h𝔪2 : 2048 ≤ 𝔪 := h𝔪₁.trans h𝔪1'
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hsq : ∀ x : ℝ, x ≤ 𝔪 → x ≤ 𝔪 ^ 2 := fun x hx => by nlinarith
  obtain ⟨h𝔟, hb1, hQ, hδ, hVm, hρle, hY8, hYm, hV64, hl2⟩ :=
    hfr 𝔪 𝔟 h𝔪1' h𝔟0 h𝔪b l hl32 hlB E hE m hm
  have hY : 0 < m.im := by linarith
  have hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hV64
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hV𝔪
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  have hgap : FreeGapHyp l 𝔪 E m cg Cg := by
    refine hgr 𝔪 ?_ le_rfl m hm
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one 𝔪
  have hU0 : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m 0) (((l : ℝ) ^ 2) ^ 2 • 1) :=
    (hwin 𝔪 h𝔪w l hl4 E hE m hm hgap 0 le_rfl (by simp)).2
  have hm12 : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔟 ^ (-(dExp / 18)) := by
    have hb2 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    calc 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (2 * (-(dExp / 18))) :=
          Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [dExp])
      _ = (𝔪 ^ (2 : ℝ)) ^ (-(dExp / 18)) := Real.rpow_mul h𝔪0.le _ _
      _ ≤ 𝔟 ^ (-(dExp / 18)) := Real.rpow_le_rpow_of_nonpos h𝔟0 hb2 (by linarith)
  have hst := fun j (hj : j < N) => stb_stage g hdiv hj h𝔟.le h𝔪1 hV64
  have hk := hdiv.1
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨scf_scTests_causal E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k hk, fun ℰ hs hme => ?_⟩
  have hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).Φ j ω i) :=
    fun j _ => hme j
  have hV' : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).V j ω i) :=
    fun _ _ => measurable_const
  have h1c : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hEq := scf_eq_E E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k (oneCell ℰ)
  simp only [h1c] at hEq
  set c := oneCell ℰ with hcdef
  set OK := stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k with hOKdef
  have hnode : ∀ j ω i, k j ≤ i → i < k j + stageStop (OK ω) k j →
      i < k (j + 1) ∧ OK ω i := by
    intro j ω i h1 h2
    have hlt : i - k j < stageStop (OK ω) k j := by omega
    have hord := stepTestProb_stop_ok _ k j hlt
    rw [Nat.add_sub_cancel' h1] at hord
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    exact ⟨by omega, hord⟩
  have hsc := fun j (hj : j < N) ω i (h1 : k j ≤ i) (h2 : i < k j + stageStop (OK ω) k j) =>
    stb_sc_node hCd hA hbr hCan hCan0 hLoc (hCk l) hCk0 hInv hCi hCθ E 𝔪 𝔟 ρ CP Bs C ϑ
      ((l : ℝ) ^ 2) m g c k ω j i hk h𝔪2 hY8 h𝔟 hC.le h1 (hnode j ω i h1 h2).1
      (hnode j ω i h1 h2).2 hQ hδ hVm rfl hV64 (((hst j hj).1 i h1 (hnode j ω i h1 h2).1).2.2)
      hρ hρle
      (stb_node_poly E 𝔪 𝔟 ρ CP Bs C ϑ Ab B₀ m g c k ω j i hk h𝔪2 hY8 hYm h𝔟 h1
        (hnode j ω i h1 h2).1 (hnode j ω i h1 h2).2 hQ hδ hVm
        ((hst j hj).1 i h1 (hnode j ω i h1 h2).1).1 ((hst j hj).1 i h1 (hnode j ω i h1 h2).1).2.1
        hlB h𝔪b (by linarith))
      (scTestBound_node_poly E 𝔪 𝔟 ρ CP Bs C ϑ B₀ m g c k ω j i hk h𝔪2 hY8 hYm h𝔟 h1
        (hnode j ω i h1 h2).1 (hnode j ω i h1 h2).2 hQ hδ hVm
        ((hst j hj).1 i h1 (hnode j ω i h1 h2).1).1 ((hst j hj).1 i h1 (hnode j ω i h1 h2).1).2.1
        hlB (by linarith))
      h𝔪i hl4 hlB hE hm hgap hcg ((hst j hj).1 i h1 (hnode j ω i h1 h2).1).1
      ((hst j hj).1 i h1 (hnode j ω i h1 h2).1).2.1 hU0 hm12
  have hreg := fun j (hj : j < N) => stepTestProb_reg E 𝔪 𝔟 aρ CP Bs C ϑ ((l : ℝ) ^ 2) m g c k j
    hk h𝔪0 hY h𝔟 hQ hδ hVm le_rfl (fun i h1 h2 => ((hst j hj).1 i h1 h2).2.2) hρle
  have hb18 : 0 < 𝔟 ^ (-(dExp / 18)) := Real.rpow_pos_of_pos h𝔟0 _
  have hXf : (fun (d₀ d : RespData l) => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) ∈
      scObs (l := l) := by simp [scObs]
  have hXfχ : (fun (d₀ d : RespData l) => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ)) ∈
      scObs (l := l) ++ [kObs] := List.mem_append_left _ hXf
  have hfld := fun j (hj : j < N) ω i (h1 : k j ≤ i) (h2 : i < k j + stageStop (OK ω) k j) =>
    scf_node E 𝔪 𝔟 ρ m g c k ω j i
      (t := Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i))
      (K := CK * ((l : ℝ) ^ 2) ^ (18 * A + 60))
      (mul_nonneg (by positivity) (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))))
      (scf_y E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i hY (hnode j ω i h1 h2).2 hδ)
      (stb_stepVar g (one_div_pos.2 h𝔪0).le i).1
      (hreg j hj _ hXf ω i h1 h2) ((hsc j hj ω i h1 h2).1 _ hXf)
      (fun a a' y y' => ((hsc j hj ω i h1 h2).2.1 _ hXfχ a a' y y').trans
        (scTestBound_K_le hCd hA hV1))
  have hreg' : ∀ j, j < N → ∀ X ∈ scObs' (l := l) ++ [kObs], ∀ ω i, k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := by
    intro j hj X hX
    rcases List.mem_append.1 hX with hX | hX
    · rcases List.mem_append.1 hX with hX | hX
      · exact hreg j hj X hX
      · rw [List.mem_singleton] at hX
        subst hX
        exact fun ω i h1 h2 => (hfld j hj ω i h1 h2).1
    · rw [List.mem_singleton] at hX
      subst hX
      exact fun ω i h1 h2 => (hsc j hj ω i h1 h2).2.2.1
  have hχ : ∀ X ∈ scObs' (l := l) ++ [kObs], stepTestProb_ObsBorel X := fun X hX => by
    rcases List.mem_append.1 hX with hX | hX
    · exact scf_obs_borel X hX
    · rw [List.mem_singleton] at hX
      subst hX
      exact stepTestProb_kObs_borel
  have hOKm : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    stepTestProb_stageOrd_measurable E 𝔪 𝔟 ρ CP Bs C ϑ m g c k hk.monotone hΦ hV' i
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hOK' : ∀ i < k (j + 1), MeasurableSet[gridPast (k (j + 1))] {ω | OK ω i} :=
      fun i hi => (gridPast_mono hi.le) _ (hOKm i)
    have h1 := stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV' hY.ne' OK scObs'
      (scObs' ++ [kObs]) (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) j hOK'
      scf_obs_borel hχ
      (fun X hX ω i h1 h2 a b => (hreg' j hj X (List.mem_append_left _ hX) ω i h1 h2 a
        b).differentiableAt (by norm_num))
      (hreg' j hj)
    have h2 := stepTestProb_invTestOK_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV' hY.ne' OK L₀
      (𝔟 ^ (-(dExp / 100))) j hOK' stepTestProb_kObs_borel
      (fun ω i h1 h2 a b => ((hsc j hj ω i h1 h2).2.2.1 a b).differentiableAt (by norm_num))
    rw [← hEq j]
    exact h1.inter h2
  · have hθ : 0 < Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := mul_pos hCθ0 (mul_pos two_pos hb18)
    have hθ' : 0 < 4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by positivity
    have htol : 0 < 𝔟 ^ (-(dExp / 100)) := Real.rpow_pos_of_pos h𝔟0 _
    have hF1 := stb_stageFail P E 𝔪 𝔟 ρ m g c k hk hΦ hV' hY.ne' h𝔪0 OK hOKm
      scObs' (scObs' ++ [kObs]) scf_obs_borel hχ
      (tol := 𝔟 ^ (-(dExp / 100))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))
      (θ := 4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18)))) (T := 2 * (L₀ + 1 / 2))
      (K := 2 * CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) (M := 1 / 𝔪 * g.mesh) j
      htol (Real.rpow_pos_of_pos (by positivity) _) hθ' hT' (by linarith [(hst j hj).2])
      (fun i => stb_stepVar_mesh g (one_div_pos.2 h𝔪0).le i)
      (fun X hX ω i h1 h2 a b => (hreg' j hj X (List.mem_append_left _ hX) ω i h1 h2 a
        b).differentiableAt (by norm_num))
      (hreg' j hj)
      (fun X hX ω i h1 h2 w => by
        rcases List.mem_append.1 hX with hX | hX
        · have h := (hsc j hj ω i h1 h2).1 X hX w
          have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i :=
            sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
          have hw : 0 ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
              ∑ p, ‖w p‖ ^ 2 := by positivity
          constructor <;> linarith [h.1, h.2]
        · rw [List.mem_singleton] at hX
          subst hX
          have h := (hfld j hj ω i h1 h2).2.1 w
          constructor
          · exact h.1.trans (le_of_eq (by ring))
          · exact h.2.trans (le_of_eq (by ring)))
      (fun X hX ω i h1 h2 a a' y y' => by
        have hK1 : CK * ((l : ℝ) ^ 2) ^ (18 * A + 60) ≤ 2 * CK * ((l : ℝ) ^ 2) ^ (18 * A + 60) := by
          have : 0 ≤ CK * ((l : ℝ) ^ 2) ^ (18 * A + 60) := by positivity
          linarith
        rcases List.mem_append.1 hX with hX | hX
        · rcases List.mem_append.1 hX with hX | hX
          · exact (((hsc j hj ω i h1 h2).2.1 X (List.mem_append_left _ hX) a a' y y').trans
              (scTestBound_K_le hCd hA hV1)).trans hK1
          · rw [List.mem_singleton] at hX
            subst hX
            exact ((hfld j hj ω i h1 h2).2.2 a a' y y').trans (le_of_eq (by ring))
        · exact (((hsc j hj ω i h1 h2).2.1 X (List.mem_append_right _ hX) a a' y y').trans
            (scTestBound_K_le hCd hA hV1)).trans hK1)
    have hF2 := stb_invFail P E 𝔪 𝔟 ρ m g c k hk hΦ hV' hY.ne' h𝔪0 OK hOKm (L₀ := L₀)
      (tol := 𝔟 ^ (-(dExp / 100))) (θ := Cθ * (2 * 𝔟 ^ (-(dExp / 18)))) (T := 2 * L₀) j htol
      hθ hT (hst j hj).2
      (fun r hr => refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap r hr)
      (fun ω i h1 h2 a b => ((hsc j hj ω i h1 h2).2.2.1 a b).differentiableAt (by norm_num))
      (fun ω i h1 h2 => (hsc j hj ω i h1 h2).2.2.2)
    have hsub : (scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j)ᶜ ⊆
        {ω | StageTestOK E 𝔪 𝔟 ρ m g c k OK scObs' (scObs' ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
          (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}ᶜ ∪
        {ω | InvTestOK E 𝔪 𝔟 ρ m g c k OK L₀ (𝔟 ^ (-(dExp / 100))) ω j}ᶜ := by
      rw [← hEq j]
      intro ω hω
      by_contra h
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hω ⟨h.1, h.2⟩
    have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
      ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
    have hr1 : 0 ≤ (2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
          Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
        ((scObs' (l := l)).length : ℝ) * (2 * Fintype.card (Site l) *
          Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
            (2 * (L₀ + 1 / 2)))))) +
        ((scObs' (l := l) ++ [kObs]).length : ℝ) * (Fintype.card (Site l) ^ 2 *
          (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * Fintype.card (Site l) ^ 2 *
            (2 * CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
              (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) := by
      positivity
    have hr2 : 0 ≤ (⌈2 * L₀⌉₊ : ℝ) * (2 * Fintype.card (Site l) *
        Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
          (2 * L₀))))) := by positivity
    refine stb_jfb_mono hsub (stb_jfb_le ?_ (stb_jfb_union hr1 hr2 hF1 hF2))
    have hlen : ((scObs' (l := l)).length : ℝ) = 4 := by simp [scObs', scObs]
    have hlenχ : ((scObs' (l := l) ++ [kObs]).length : ℝ) = 5 := by simp [scObs', scObs]
    rw [hlen, hlenχ]
    have hD := stb_rate_draw g h𝔪1 (hsq _ h𝔪D) hV𝔪 hmesh (by linarith) hDS.le (k j) (k (j + 1))
    have hbe : 𝔪 ^ (dExp * 32 / 900 / Ab) ≤ 𝔟 ^ (dExp * 32 / 900) := by
      calc 𝔪 ^ (dExp * 32 / 900 / Ab) = (𝔪 ^ (1 / Ab)) ^ (dExp * 32 / 900) := by
            rw [← Real.rpow_mul h𝔪0.le]
            congr 1
            ring
        _ ≤ 𝔟 ^ (dExp * 32 / 900) := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hb1
            (by positivity)
    have hPr := scTestBound_rate_prim (l := l) (Cθ := 4 * Cθ) (L₀ := L₀ + 1 / 2) h𝔪1 h𝔟0
      (by positivity) (by linarith) hl2
      ((hlog 𝔪 h𝔪p').trans (div_le_div_of_nonneg_right hbe (by positivity)))
    have hceil : (⌈2 * (L₀ + 1 / 2)⌉₊ : ℝ) = ⌈2 * L₀⌉₊ + 1 := by
      rw [show 2 * (L₀ + 1 / 2) = 2 * L₀ + 1 by ring, Nat.ceil_add_one (by linarith)]
      push_cast
      ring
    rw [hceil] at hPr
    have hCh := scTestBound_rate_chaos g (CK := 3 * CK) h𝔪1 hDS.le
      (by have := hsq _ h𝔪K; nlinarith) hV𝔪 hmesh
    have hcmp : 5 * (Fintype.card (Site l) ^ 2 *
          (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * Fintype.card (Site l) ^ 2 *
            (2 * CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
              (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) ≤
        4 * (Fintype.card (Site l) ^ 2 *
          (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * Fintype.card (Site l) ^ 2 *
            (3 * CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
              (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) := by
      have e : 4 * (Fintype.card (Site l) ^ 2 *
          (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * Fintype.card (Site l) ^ 2 *
            (3 * CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
              (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) -
          5 * (Fintype.card (Site l) ^ 2 *
          (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * Fintype.card (Site l) ^ 2 *
            (2 * CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
              (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) =
          16 * (Fintype.card (Site l) ^ 2 *
          (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * Fintype.card (Site l) ^ 2 *
            (CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
              (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) := by ring
      have h0 : 0 ≤ 16 * (Fintype.card (Site l) ^ 2 *
          (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * Fintype.card (Site l) ^ 2 *
            (CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
              (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) := by positivity
      linarith
    have hexp : Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
          (2 * L₀)))) ≤
        Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
          (2 * (L₀ + 1 / 2))))) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div]
      refine neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
      have e : 8 * (4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (2 * (L₀ + 1 / 2))) -
          8 * (Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (2 * L₀)) =
          Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (48 * L₀ + 32) := by ring
      have h0 : 0 ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (48 * L₀ + 32) :=
        mul_nonneg hθ.le (by linarith)
      exact sub_nonneg.1 (e ▸ h0)
    have hexp' : (⌈2 * L₀⌉₊ : ℝ) * (2 * Fintype.card (Site l) *
        Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
          (2 * L₀))))) ≤ (⌈2 * L₀⌉₊ : ℝ) * (2 * Fintype.card (Site l) *
        Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
          (2 * (L₀ + 1 / 2)))))) := by gcongr
    have e : ((3 : ℝ) + (⌈2 * L₀⌉₊ + 1)) * (2 * Fintype.card (Site l) *
        Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
          (2 * (L₀ + 1 / 2)))))) =
        4 * (2 * Fintype.card (Site l) *
          Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
            (2 * (L₀ + 1 / 2)))))) +
        (⌈2 * L₀⌉₊ : ℝ) * (2 * Fintype.card (Site l) *
          Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (4 * Cθ * (2 * 𝔟 ^ (-(dExp / 18))) *
            (2 * (L₀ + 1 / 2)))))) := by ring
    rw [e] at hPr
    linarith

/-- The scalar path piece with the tests `scTestsE'`, on the start event `startEvent`. -/
def ScPathStmtE' (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∀ CP Bs : ℝ, 0 < CP → 0 < Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ Ca Cs Bc : ℝ, 0 < Ca → 0 < Cs → 0 < Bc → ∀ jmax : ℕ,
    ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, C₀ ≤ C → 0 < ϑ → ϑ ≤ ϑ₀ →
    ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
    let s₀ := dExp * Real.log 𝔟
    let K := 𝔪 / m.im
    let A := capA K 𝔟 s₀
    let B := capB Bs K 𝔟 s₀
    let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d₀.β / d₀.m
    let ξ := 𝔟 ^ (-bjExp)
    let Ord : RespData l → ℝ → Prop := fun d s =>
      OrdScalar d d₀ c₀ s m 𝔟 (Real.log 𝔪) (B s) CP C Δ
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
    let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j => stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j
    let Join : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω j =>
      JumpOk (Pre ω j) (ℰ j ω) (tStar 𝔟) ∧ JumpActive (Pre ω j) (D ω (k j)) ξ ∧
      ∀ x, wNorm 4 (Pre ω j).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j)) ∧
        wNorm 4 (D ω (k j)).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j))
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N →
      ω ∈ startEvent (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc jmax m g (k 0) →
      (∀ j' ≤ j, ω ∈ scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j') → (∀ j' ≤ j + 1, Join ω j') →
      (∀ i, k 0 ≤ i → i ≤ k (j + 1) →
        (∀ i', k 0 ≤ i' → i' < i → Ord (D ω i') (gridTime g i')) →
        (∀ j', k j' ≤ i → Ord (Pre ω j') (gridTime g (k j'))) →
        ScalarLines (D ω i) d₀ c₀ (gridTime g i) m 𝔟 Δ) ∧
      ∀ j', 1 ≤ j' → j' ≤ j + 1 →
        (∀ i', k 0 ≤ i' → i' < k j' → Ord (D ω i') (gridTime g i')) →
        (∀ j'' < j', Ord (Pre ω j'') (gridTime g (k j''))) →
        ScalarLines (Pre ω j') d₀ c₀ (gridTime g (k j')) m 𝔟 Δ

end Anderson2D.Stage
