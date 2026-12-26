module

public import AndersonEdge.Stage.Process
public import Anderson2D.Stage.StepTestBound
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# The stopped stage tests at the variance `γ`: causality, measurability and failure bound (§18.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

/-! ### The process and its tests as those of the size `γ⁻¹`, with the mass `𝔪/Y` -/

variable {l : ℕ} [NeZero l]

/-- The join condition does not read the mass, and the continued state copies it. -/
private theorem st_mass_jump (a : ℝ) (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) :
    (JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t ↔ JumpOk d ℰ t) ∧
      (jumpState (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t).ν = (jumpState d ℰ t).ν := by
  classical
  have hC : (⟨a, d.β, d.G, d.ν⟩ : RespData l).C = d.C := by
    ext x z
    simp only [RespData.C, RespData.y, Matrix.of_apply]
  have hL : realL (⟨a, d.β, d.G, d.ν⟩ : RespData l) = realL d := by
    unfold realL
    rw [hC]
  have hR : jumpRinv (⟨a, d.β, d.G, d.ν⟩ : RespData l) = jumpRinv d := by
    funext x
    simp only [jumpRinv, RespData.y]
  have hΦ : jumpPhi (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ = jumpPhi d ℰ := by
    simp only [jumpPhi, hR]
  have hW : jumpW (⟨a, d.β, d.G, d.ν⟩ : RespData l) = jumpW d := by
    funext x
    simp only [jumpW, RespData.y]
  have hOk : JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t ↔ JumpOk d ℰ t := by
    simp only [JumpOk, hL, hΦ, hW]
  refine ⟨hOk, ?_⟩
  by_cases h : JumpOk d ℰ t
  · have h' := hOk.2 h
    have hu : h'.exists.choose = h.exists.choose := by
      have hs := h'.exists.choose_spec
      generalize h'.exists.choose = v at hs ⊢
      rw [hL, hΦ, hW] at hs
      exact h.unique hs h.exists.choose_spec
    unfold jumpState
    rw [dite_eq_left h', dite_eq_left h, hu, hL, hΦ, hR]
    simp only [RespData.y]
  · unfold jumpState
    rw [dite_eq_right (mt hOk.1 h), dite_eq_right h]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The corrected root at a join is that of the size `γ⁻¹`. -/
private theorem st_post (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) :
    stagePost E 𝔪 γ 𝔟 m g c k ω j ν = Anderson2D.Stage.stagePost E γ⁻¹ 𝔟 m g c k ω j ν := by
  classical
  unfold stagePost Anderson2D.Stage.stagePost
  refine congrArg (Option.bind ν) (funext fun _ => ?_)
  have e : stagePreOf E 𝔪 γ m g c k ω j ν =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).β,
        (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).G,
        (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).ν⟩ := by
    simp only [stagePreOf, baseData, Anderson2D.Stage.stagePreOf, Anderson2D.Stage.baseData,
      one_div, inv_inv]
  rw [e]
  exact if_congr (st_mass_jump _ _ _ _).1 (by rw [(st_mass_jump _ _ _ _).2]) rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root at a node is that of the size `γ⁻¹`. -/
private theorem st_root (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i =
      Anderson2D.Stage.stageRoot E γ⁻¹ 𝔟 ρ m g c k ω i := by
  have hpre : ∀ j, stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j =
      Anderson2D.Stage.stagePreRoot E γ⁻¹ 𝔟 ρ m g c k ω j := fun j => by
    induction j with
    | zero => simp only [stagePreRoot, Anderson2D.Stage.stagePreRoot, one_div, inv_inv]
    | succ j ih =>
      simp only [stagePreRoot, Anderson2D.Stage.stagePreRoot, ih, st_post, one_div, inv_inv]
  unfold stageRoot Anderson2D.Stage.stageRoot
  simp only [hpre, st_post, one_div, inv_inv]

/-- The observable `X` read at two states with the mass `a`. -/
def stepTest_obs (a : ℝ) (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :
    RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
  fun d₁ d₂ => X ⟨a, d₁.β, d₁.G, d₁.ν⟩ ⟨a, d₂.β, d₂.G, d₂.ν⟩

/-- Fixing the masses keeps an observable Borel. -/
private theorem st_borel (a : ℝ) (obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ))
    (h : ∀ X ∈ obs, stepTestProb_ObsBorel X) :
    ∀ X ∈ obs.map (stepTest_obs a), stepTestProb_ObsBorel X := by
  intro X' hX'
  obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hX'
  exact fun _ β₁ _ β₂ => h X hX a β₁ a β₂

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The observables of stage `j` are those of the size `γ⁻¹`, read with the mass `𝔪/Y`. -/
private theorem st_obsFn (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :
    stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X =
      Anderson2D.Stage.stageObsFn E γ⁻¹ 𝔟 ρ m g c k ω j (stepTest_obs (𝔪 / m.im) X) := by
  funext i Z
  have hD : stageData E 𝔪 γ 𝔟 ρ m g c k ω i =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).β,
        (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).G,
        (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).ν⟩ := by
    unfold stageData Anderson2D.Stage.stageData
    split_ifs
    · simp only [clData, Anderson2D.Evol.clData, one_div, inv_inv]
    · simp only [baseData, Anderson2D.Stage.baseData, st_root, one_div, inv_inv]
  have hL : stageLocal E 𝔪 γ 𝔟 ρ m g c k ω j i Z =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stageLocal E γ⁻¹ 𝔟 ρ m g c k ω j i Z).β,
        (Anderson2D.Stage.stageLocal E γ⁻¹ 𝔟 ρ m g c k ω j i Z).G,
        (Anderson2D.Stage.stageLocal E γ⁻¹ 𝔟 ρ m g c k ω j i Z).ν⟩ := by
    unfold stageLocal Anderson2D.Stage.stageLocal
    simp only [baseData, Anderson2D.Stage.baseData, st_root, one_div, inv_inv]
  simp only [stageObsFn, Anderson2D.Stage.stageObsFn, stepTest_obs]
  rw [hD, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The generic test of stage `j` is that of the size `γ⁻¹`, with the observables read with the
mass `𝔪/Y`. -/
private theorem st_testOK (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    StageTestOK E 𝔪 γ 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j ↔
      Anderson2D.Stage.StageTestOK E γ⁻¹ 𝔟 ρ m g c k OK (obs.map (stepTest_obs (𝔪 / m.im)))
        (obsχ.map (stepTest_obs (𝔪 / m.im))) tol tolχ ω j := by
  have e : 1 / γ⁻¹ = γ := by rw [one_div, inv_inv]
  simp only [StageTestOK, Anderson2D.Stage.StageTestOK, e, List.forall_mem_map, ← st_obsFn]

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- On stage `j` the base matrix, the root and the process read the correction family only at joins
`≤ j`. -/
theorem stepTestProb_node_causal (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (hcell : c.cell = c'.cell) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    stageBase m.im c ω (j + 1) = stageBase m.im c' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i = stageRoot E 𝔪 γ 𝔟 ρ m g c' k ω i ∧
      stageData E 𝔪 γ 𝔟 ρ m g c k ω i = stageData E 𝔪 γ 𝔟 ρ m g c' k ω i := by
  obtain ⟨hB, hN⟩ :=
    Anderson2D.Stage.stepTestProb_node_causal E γ⁻¹ 𝔟 ρ m g c c' hcell k hk ω j h
  refine ⟨hB, fun i hi hi' => ⟨?_, stageData_causal E 𝔪 γ 𝔟 ρ m g c c' hcell k hk ω j i hi hi' h⟩⟩
  rw [st_root, st_root, (hN i hi hi').1]

/-- The local state of stage `j` at a node of the stage reads the correction family only at joins
`≤ j`. -/
theorem stepTestProb_local_causal (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (hcell : c.cell = c'.cell) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) (i : ℕ) (hi : k j ≤ i)
    (hi' : i < k (j + 1)) :
    stageLocal E 𝔪 γ 𝔟 ρ m g c k ω j i = stageLocal E 𝔪 γ 𝔟 ρ m g c' k ω j i ∧
    (∀ X, stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i = stageObsFn E 𝔪 γ 𝔟 ρ m g c' k ω j X i) := by
  obtain ⟨hB, hN⟩ := stepTestProb_node_causal E 𝔪 γ 𝔟 ρ m g c c' hcell k hk ω j h
  obtain ⟨hR, hD⟩ := hN i hi hi'
  have hL : stageLocal E 𝔪 γ 𝔟 ρ m g c k ω j i = stageLocal E 𝔪 γ 𝔟 ρ m g c' k ω j i := by
    funext Z
    simp only [stageLocal, hB, hR]
  refine ⟨hL, fun X => ?_⟩
  funext Z
  simp only [stageObsFn, hD, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The generic test of a stage reads the node condition and the observables only at the nodes of
the stage. -/
theorem stepTestProb_stageTestOK_congr (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) → ∀ X,
      stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i = stageObsFn E 𝔪 γ 𝔟 ρ m g c' k ω j X i) :
    StageTestOK E 𝔪 γ 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j ↔
      StageTestOK E 𝔪 γ 𝔟 ρ m g c' k OK' obs obsχ tol tolχ ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g γ (stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X) ω k₁ k₂ =
        gridPrimitive g γ (stageObsFn E 𝔪 γ 𝔟 ρ m g c' k ω j X) ω k₁ k₂ := by
    intro X k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  have hchaos : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j → ∀ a a',
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i)
          (gridX g γ i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i) (gridX g γ i ω) a a').trace)) =
      ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g c' k ω j X i)
          (gridX g γ i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g c' k ω j X i) (gridX g γ i ω) a a').trace) := by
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

/-- The generic test of stage `j` is measurable for the past at `k_{j+1}`, when the node condition
at the nodes of the stage is, the observables are Borel, and at the nodes of the stage before its
stop the observables `obs` are differentiable and the observables `obsχ` are `C²` in the potential
at the realized potential. -/
theorem stepTestProb_stageTestOK_measurable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (j : ℕ) (hOK : ∀ i < k (j + 1), MeasurableSet[gridPast (k (j + 1))] {ω | OK ω i})
    (hobs : ∀ X ∈ obs, stepTestProb_ObsBorel X) (hobsχ : ∀ X ∈ obsχ, stepTestProb_ObsBorel X)
    (hd : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g γ i ω))
    (hd2 : ∀ X ∈ obsχ, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g γ i ω)) :
    MeasurableSet[gridPast (k (j + 1))]
      {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j} := by
  have e : 1 / γ⁻¹ = γ := by rw [one_div, inv_inv]
  simp only [st_testOK]
  refine Anderson2D.Stage.stepTestProb_stageTestOK_measurable E γ⁻¹ 𝔟 ρ m g c k hk hΦ hV hY OK
    _ _ tol tolχ j hOK (st_borel _ obs hobs) (st_borel _ obsχ hobsχ) ?_ ?_
  · intro X' hX' ω i h1 h2 a b
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hX'
    rw [e, ← st_obsFn]
    exact hd X hX ω i h1 h2 a b
  · intro X' hX' ω i h1 h2 a b
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hX'
    rw [e, ← st_obsFn]
    exact hd2 X hX ω i h1 h2 a b

/-- The derivative coefficient `∂_{Z_y}F` of an observable of stage `j` at node `i`. -/
def stepTestBound_D (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) (i : ℕ) (y : Site l) :
    Matrix (Site l) (Site l) ℂ :=
  of fun a b => fderiv ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i Z a b)
    (gridX g γ i ω) (Pi.single y 1)

/-- The stopped primitive coefficient of an observable of stage `j`. -/
def stepTestBound_B (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (j : ℕ)
    (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) (i : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if k j ≤ i ∧ i < k j + stageStop (OK ω) k j then
    of fun a b => stepTestProb_dq (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i Z a b)
      (gridX g γ i ω) (Pi.single y 1)
  else 0

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
  (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
  (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (j : ℕ)

/-- The stopped primitive coefficient is measurable for the past at its node. -/
theorem stb_B_meas (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0)
    (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i})
    {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ} (hX : stepTestProb_ObsBorel X)
    (i : ℕ) (y : Site l) :
    Measurable[gridPast i] (stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k OK j X i y) := by
  have e : 1 / γ⁻¹ = γ := by rw [one_div, inv_inv]
  have hB : stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k OK j X i y =
      Anderson2D.Stage.stepTestBound_B E γ⁻¹ 𝔟 ρ m g c k OK j (stepTest_obs (𝔪 / m.im) X) i y := by
    funext ω
    simp only [stepTestBound_B, Anderson2D.Stage.stepTestBound_B, st_obsFn, e]
  rw [hB]
  exact Anderson2D.Stage.stb_B_meas E γ⁻¹ 𝔟 ρ m g c k OK j hk hΦ hV hY hOK
    (X := stepTest_obs (𝔪 / m.im) X) (fun _ β₁ _ β₂ => hX (𝔪 / m.im) β₁ (𝔪 / m.im) β₂) i y

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The failure bound of the generic stopped test of stage `j`: the draws, the primitives of the
observables `obs` and the chaos sums of the entries of the observables `obsχ`, under the bracket
`v_i∑_y‖∂_yF w‖² ≤ θΔs_i‖w‖²` of `obs` and the Hessian cap `K` of `obsχ` at the nodes before the
stop, with `T` bounding the length of the stage and `M` the step variances. -/
theorem stb_stageFail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) (hγ : 0 < γ)
        (h𝔪 : 0 < 𝔪)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i})
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ))
    (hobs : ∀ X ∈ obs, stepTestProb_ObsBorel X) (hobsχ : ∀ X ∈ obsχ, stepTestProb_ObsBorel X)
    {tol tolχ θ T K M : ℝ} (j : ℕ) (htol : 0 < tol) (htolχ : 0 < tolχ) (hθ : 0 < θ)
    (hT : 0 < T) (hTj : gridTime g (k (j + 1)) - gridTime g (k j) ≤ T)
    (hM : ∀ i, g.stepVarN γ i ≤ M)
    (hd : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g γ i ω))
    (hd2 : ∀ X ∈ obsχ, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g γ i ω))
    (hbr : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN γ i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 γ 𝔟 ρ m g c k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 γ 𝔟 ρ m g c k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2)
    (hhess : ∀ X ∈ obsχ, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j →
      ∀ a a' y y' : Site l,
        ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j X i) (gridX g γ i ω) a a' y y'‖ ≤ K) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j}ᶜ
      ((2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
          Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) +
        obs.length * (2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * (θ * T)))) +
        obsχ.length * (Fintype.card (Site l) ^ 2 *
          (8 * (M * γ * Fintype.card (Site l) ^ 2 * K ^ 2) / tolχ ^ 2))) := by
  have e : 1 / γ⁻¹ = γ := by rw [one_div, inv_inv]
  have hD : ∀ (ω : GridSpace (Site l) n Ωs) X i y,
      Anderson2D.Stage.stepTestBound_D E γ⁻¹ 𝔟 ρ m g c k ω j (stepTest_obs (𝔪 / m.im) X) i y =
        stepTestBound_D E 𝔪 γ 𝔟 ρ m g c k ω j X i y := fun ω X i y => by
    simp only [stepTestBound_D, Anderson2D.Stage.stepTestBound_D, st_obsFn, e]
  have h := Anderson2D.Stage.stb_stageFail P E γ⁻¹ 𝔟 ρ m g c k hk hΦ hV hY (inv_pos.2 hγ) OK hOK
    (obs.map (stepTest_obs (𝔪 / m.im))) (obsχ.map (stepTest_obs (𝔪 / m.im)))
    (st_borel _ obs hobs) (st_borel _ obsχ hobsχ) (tol := tol) (tolχ := tolχ) (θ := θ) (T := T)
    (K := K) (M := M) j htol htolχ hθ hT hTj (by rw [e]; exact hM)
    (fun X' hX' ω i h1 h2 a b => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hX'
      rw [e, ← st_obsFn]
      exact hd X hX ω i h1 h2 a b)
    (fun X' hX' ω i h1 h2 a b => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hX'
      rw [e, ← st_obsFn]
      exact hd2 X hX ω i h1 h2 a b)
    (fun X' hX' ω i h1 h2 w => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hX'
      simp only [e, hD]
      exact hbr X hX ω i h1 h2 w)
    (fun X' hX' ω i h1 h2 a a' y y' => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hX'
      rw [e, ← st_obsFn]
      exact hhess X hX ω i h1 h2 a a' y y')
  rw [e, List.length_map, List.length_map] at h
  simp only [st_testOK]
  exact h

end

section

variable {l : ℕ} [NeZero l]

/-- The draw rate of a stage is at most `𝔪^{−D_*}/12` when `24·12!·2¹² ≤ 𝔪²`, `γ𝔪 ≤ 1`, `l² ≥ 𝔪`,
`mesh ≤ (l²)^{−A_g}` and `A_g ≥ 1 + D_*`. -/
theorem stb_rate_draw {n : ℕ} (g : GridNodes n) {𝔪 γ DS Ag : ℝ} (hγ : 0 < γ)
    (hγ𝔪 : γ * 𝔪 ≤ 1) (h𝔪 : 1 ≤ 𝔪)
    (hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2) (hV : 𝔪 ≤ (l : ℝ) ^ 2)
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag)) (hAg : 1 + DS ≤ Ag) (hDS : 0 ≤ DS) (a b : ℕ) :
    2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico a (min b n),
        Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 12 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ1 : γ ≤ 1 / 𝔪 := (le_div_iff₀ h𝔪0).2 hγ𝔪
  set V := (l : ℝ) ^ 2 with hVdef
  have hV1 : 1 ≤ V := h𝔪.trans hV
  have hV0 : 0 < V := by linarith
  set C12 := (Nat.factorial 12 * 2 ^ 12 : ℝ) with hC12
  have hC0 : 0 < C12 := by positivity
  have hs := stb_draw_sum g hγ a b
  rw [stb_card]
  have hVA : V * V ^ (-Ag) ≤ 𝔪 ^ (-DS) := by
    calc V * V ^ (-Ag) = V ^ (1 - Ag) := by
          rw [sub_eq_add_neg, Real.rpow_add hV0, Real.rpow_one]
      _ ≤ V ^ (-DS) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      _ ≤ 𝔪 ^ (-DS) := Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith)
  have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
    ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
  calc 2 * V * ∑ i ∈ Finset.Ico a (min b n),
        Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤
      2 * V * (C12 * (γ * g.mesh) * γ) := by gcongr
    _ ≤ 2 * V * (C12 * (1 / 𝔪 * g.mesh) * (1 / 𝔪)) := by gcongr
    _ = 2 * C12 * (1 / 𝔪 ^ 2) * (V * g.mesh) := by ring
    _ ≤ 2 * C12 * (1 / 𝔪 ^ 2) * (V * V ^ (-Ag)) := by gcongr
    _ ≤ 2 * C12 * (1 / 𝔪 ^ 2) * 𝔪 ^ (-DS) := by gcongr
    _ ≤ 𝔪 ^ (-DS) / 12 := by
        have h1 : 2 * C12 * (1 / 𝔪 ^ 2) ≤ 1 / 12 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
        nlinarith

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

omit [NeZero l] in
/-- In a stage `j < N` of a division of `[d log 𝔟, 60 log 𝔪]` (`𝔟 ≥ 1`), the node times lie in
`[0, 60 log 𝔪]`, the stage has length at most `2L₀` and `(γe^{−s_i})⁻¹ ≤ 𝔪^{60}/γ ≤ l²` when
`𝔪 ≥ 1`, `𝔪^{63} ≤ γl²`. -/
theorem stb_stage (g : GridNodes n) {L₀ 𝔪 γ 𝔟 : ℝ} {N : ℕ} {k : ℕ → ℕ}
    (hdiv : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k) {j : ℕ} (hj : j < N)
    (h𝔟 : 1 ≤ 𝔟) (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ) (hV : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) :
    (∀ i, k j ≤ i → i < k (j + 1) → 0 ≤ gridTime g i ∧ gridTime g i ≤ 60 * Real.log 𝔪 ∧
      (remVar γ (gridTime g i))⁻¹ ≤ (l : ℝ) ^ 2) ∧
    gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀ := by
  obtain ⟨hk, -, h0, hN, hlen⟩ := hdiv
  have h𝔪0 : 0 < 𝔪 := by linarith
  refine ⟨fun i h1 h2 => ?_, (hlen j hj).2⟩
  have hs0 : 0 ≤ gridTime g i := by
    have := stb_time_mono g ((hk.monotone (Nat.zero_le j)).trans h1)
    rw [h0] at this
    have : 0 ≤ dExp * Real.log 𝔟 :=
      mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟)
    linarith
  have hs : gridTime g i ≤ 60 * Real.log 𝔪 := by
    have := stb_time_mono g (h2.le.trans (hk.monotone (Nat.succ_le_of_lt hj)))
    rw [hN] at this
    exact this
  refine ⟨hs0, hs, ?_⟩
  have he : Real.exp (gridTime g i) ≤ 𝔪 ^ 60 := by
    calc Real.exp (gridTime g i) ≤ Real.exp (60 * Real.log 𝔪) := Real.exp_le_exp.2 hs
      _ = 𝔪 ^ 60 := by
          rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity)]
  have e : (remVar γ (gridTime g i))⁻¹ = Real.exp (gridTime g i) / γ := by
    simp only [remVar, Real.exp_neg]
    field_simp
  rw [e, div_le_iff₀ hγ, mul_comm]
  exact he.trans ((pow_le_pow_right₀ h𝔪 (by norm_num)).trans hV)

end

end AndersonEdge
