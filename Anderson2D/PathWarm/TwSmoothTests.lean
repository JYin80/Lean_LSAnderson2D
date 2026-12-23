module

public import Anderson2D.PathWarm.TwSmoothNode
public import Anderson2D.Stage.StepTestBound
public import Anderson2D.Stage.StepBundle

/-!
# The tests of the smoothing line at the transition

§20 [tw:sec], the last estimate of (20.2) [tw:bounds]. The tests of `Q` and `𝒫^♮` on every stage
of the `ℰ`-process, stopped at the first node where `TwSmoothNode_OK` fails: the draws, the
primitives at `𝔟^{−d/100}` and the second-order sums at `l^{−8}`. They are causal in the
corrections, measurable for the past at the end of their stage and fail with conditional
probability at most `𝔪^{−D_*}/64`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.Fourier

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-! ### The tests -/

/-- The tests of stage `j` for the smoothing line of (20.2) [tw:bounds]: up to the first node of
the stage where `TwSmoothNode_OK` fails, the draws are bounded, the primitives of `Q` and `𝒫^♮`
are at most `𝔟^{−d/100}` and their second-order sums at most `l^{−8}`. -/
def TwSmoothTests_set (E 𝔪 𝔟 aρ CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOKE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k
    (TwSmoothNode_OK E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Cv Δ B m g ℰ k) smObs smObs
    (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

/-! ### Causality -/

/-- The last join of a node of stage `j` is `j`. -/
private theorem TwSmoothTests_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem TwSmoothTests_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem TwSmoothTests_post_congr (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν := by
  have hB := TwSmoothTests_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 m g ℰ k ω j ν = stagePreOfE E 𝔪 m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem TwSmoothTests_preRoot_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [TwSmoothTests_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      TwSmoothTests_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the base, the roots and the states of the `ℰ`-process read the corrections at
joins `≤ j` only. -/
private theorem TwSmoothTests_node_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
  have hB := TwSmoothTests_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := TwSmoothTests_preRoot_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν :=
    fun ν => TwSmoothTests_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := TwSmoothTests_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem TwSmoothTests_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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
/-- The tests of the smoothing line are causal: those of stage `j` read the corrections at joins
`≤ j` only. -/
theorem TwSmoothTests_causal (E 𝔪 𝔟 aρ CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      TwSmoothTests_set E 𝔪 𝔟 aρ CP Cv Δ B m g k ℰ j := by
  intro ℰ ℰ' j ω h
  obtain ⟨hB, hN⟩ := TwSmoothTests_node_causal E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ ℰ' k hk ω j h
  refine TwSmoothTests_congr E 𝔪 𝔟 _ m g ℰ ℰ' k hk _ _ _ _ _ _ ω j (fun r hr => ?_)
    fun i hi hi' X => ?_
  · obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
    simp only [TwSmoothNode_OK, hR, hD]
  · obtain ⟨hR, hD⟩ := hN i hi hi'
    have hL : stageLocalE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j i =
        stageLocalE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ' k ω j i := by
      funext Z
      simp only [stageLocalE, hB, hR]
    funext Z
    simp only [stageObsFnE, hD, hL]

/-! ### Measurability of the node condition -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale and the width of the state at a node do not depend on the sample. -/
private theorem TwSmoothTests_data_eta (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i =
      ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).G, (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν⟩ := by
  by_cases hi : i < k 0
  · simp only [stageDataE, hi, ↓reduceIte]
    rfl
  · simp only [stageDataE, hi, ↓reduceIte]
    rfl

/-- The node condition is measurable for the past at the node, for symmetric adapted
corrections. -/
theorem TwSmoothTests_OK_measurable (E 𝔪 𝔟 ρ CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (hk : Monotone k)
    (hℰ : CorrAdapted k ℰ) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i} := by
  obtain ⟨hs, hme⟩ := hℰ
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV i
  let d₀ := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  have hO := stepTestProb_ordScalar_measurableSet (l := l) (1 / (1 / 𝔪 * m.im))
    (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟
    (Real.log 𝔪) (B (gridTime g i)) CP Cv Δ
  have e : {ω : GridSpace (Site l) n Ωs | TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i} =
      {ω | (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).G,
          (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).ν)) ⁻¹'
          {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
            OrdScalar ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i), q.1, q.2⟩
              d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪) (B (gridTime g i)) CP Cv Δ} := by
    ext ω
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
      have h : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h]
    have hD := stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i
    have hc := TwSmoothTests_data_eta E 𝔪 𝔟 ρ m g ℰ k ω i
    simp only [TwSmoothNode_OK, TwSmoothNode_Ord, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, hR, ← hD, d₀]
    rw [← hc]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hO)

/-! ### The observables at a node -/

/-- For real symmetric corrections, the base Hamiltonian of the `ℰ`-process is real symmetric. -/
private theorem TwSmoothTests_realSym {Ω : Type*} (Y : ℝ)
    (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ) (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : Ω) (r : ℕ) :
    RealSym (stageBaseE Y ℰ ω r) := by
  have hS : ((∑ j' ∈ Finset.range r, ℰ j' ω)ᵀ) = ∑ j' ∈ Finset.range r, ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hh : RealSym (hopping l) := Probe.realSym_hopping
  refine ⟨?_, fun x z => ?_⟩
  · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBaseE, hh.2]

/-- At a node of stage `j` where the node condition holds, with `d log 𝔟 ≤ s ≤ 60Λ` and
`V = K_c l²`: the observables `Q`, `𝒫^♮` of the stage have the bracket
`v_i∑_y‖∂_yF w‖² ≤ θΔs_i‖w‖²` and its adjoint form with `θ = 2C𝔟^{−d/18}` (Proposition 7
[cl:out] and `J₀/𝔪 ≤ 𝔟^{−d/12}` of (14.2) [wa:ordinary]), their entries are `C²` in the
potential and their Hessians have entries at most `128T³`, `T = (C_d + 16)V^{A+2}`. -/
private theorem TwSmoothTests_node {Cd A Can E 𝔪 𝔟 ρ CP Cv c C Δ Ab B₀ : ℝ} {B : ℝ → ℝ}
    {m : ℂ} (hCd : 0 < Cd) (hA : 0 ≤ A) (hbr : stepTestBound_Branch Cd A)
    (hCan : stepTestBound_Analytic Can (Ab * (2 * B₀ + 64))) (hCan0 : 0 < Can)
    (h : TwSmoothNode_Env l E 𝔪 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (j i : ℕ) (hji : k j ≤ i) (hij : i < k (j + 1))
    (hslo : dExp * Real.log 𝔟 ≤ gridTime g i) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwSmoothNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hord : TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i) :
    ∀ X ∈ smObs (l := l),
      (∀ w : Site l → ℂ,
        g.stepVarN (1 / 𝔪) i *
            ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2 ∧
        g.stepVarN (1 / 𝔪) i *
            ∑ y, ∑ p,
              ‖((stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2) ∧
      ∀ a b : Site l,
        ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
          (gridX g (1 / 𝔪) i ω) ∧
        ∀ y y' : Site l,
          ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i)
            (gridX g (1 / 𝔪) i ω) a b y y'‖ ≤
            128 * ((Cd + 16) * (TwSmoothNode_K c * (l : ℝ) ^ 2) ^ (A + 2)) ^ 3 := by
  obtain ⟨-, -, hβV, hroot, hinv, hcap, -, hRS, hQ4, hy, hε, hε0, hPS, -, -⟩ :=
    TwSmoothNode_node h g ℰ k ω hs hk j i hji hij hslo ht hρ hρV hord
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hK := TwSmoothNode_one_le_K h.hc
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  set V : ℝ := TwSmoothNode_K c * (l : ℝ) ^ 2 with hV
  have hlV : (l : ℝ) ^ 2 ≤ V := le_mul_of_one_le_left (sq_nonneg _) hK
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hlV
  have hV0 : 0 < V := by linarith
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i with hd
  have hH : RealSym H0 := TwSmoothTests_realSym m.im ℰ hs ω (j + 1)
  -- the continuation branch of the node
  have H := hbr l H0 E (1 / 𝔪) V ρ p ν₀ hH hγ hlV hβV hroot hinv hcap hρ hρV
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set U := stepTestBound_U V ρ p with hU
  have hbranch : IsBranch' H0 E (1 / 𝔪) ν U := H.1
  have hpU : p ∈ U := H.2.1
  have hνp : ν p = ν₀ := H.2.2.1
  have hstep : ∀ q ∈ U, ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2 := fun q hq => (H.2.2.2.1 q hq).2
  have hder : ∀ q ∈ U, ∀ r ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ r ν q‖ ≤ Cd * V ^ A ∧
      ∀ a b : Site l, ‖iteratedFDeriv ℝ r
        (fun q' => (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) ν q').G a b) q‖ ≤ Cd * V ^ A :=
    H.2.2.2.2.2
  have hUo : IsOpen U := hbranch.1
  -- the primitive caps of the branch
  have hρ1 : ρ ≤ 1 / 1000 := by
    have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρV
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hρinv : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρV
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hP := (be_prim (H0 := H0) (E := E) (γ := 1 / 𝔪) (V := V) (ρ := ρ) (p := p) (ν₀ := ν₀)
    (ν := ν) (U := U) (Cd := Cd) (A := A) hH hγ hlV hβV hroot hcap hρinv hCd hA hbranch hds hstep
    hder).1
  -- the state of the branch
  have hm0 : 0 < d.m := hRS.2.1
  have hh : 0 < d.h := div_pos hRS.1 hm0
  have hy0 : ∀ x, 0 < d.y x := fun x => by
    have h1 := abs_le.1 (hy x)
    linarith [h1.1, h.hΔ]
  have hinvd : InvBound d (4 / 3) :=
    (invBound_iff_opNormLe d (4 / 3) hh hy0).mpr (stp_invCap hQ4)
  have hbd : baseBranch H0 E (1 / 𝔪) m.im ν p = d := by
    change baseData H0 E (1 / 𝔪) m.im p (ν p) = baseData H0 E (1 / 𝔪) m.im p ν₀
    rw [hνp]
  have hst : BranchState' H0 E (1 / 𝔪) m.im (Ab * (2 * B₀ + 64)) (4 / 3) 𝔟 ν U p := by
    refine ⟨hH, hγ, hY, h.h𝔟, hbranch, hpU, ?_, ?_⟩
    · rw [hbd]; exact hinvd
    · rw [hbd]; exact hPS
  -- the size `ε = J₀/𝔪` of the node
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hdE : 0 < dExp := by norm_num [dExp]
  have hθ : (d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m ≤ 2 * 𝔟 ^ (-(dExp / 18)) := by
    have h1 : (d.J 0 / d.m) ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 18)) := by
      calc (d.J 0 / d.m) ^ (2 / 3 : ℝ) ≤ (𝔟 ^ (-(dExp / 12))) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hε0 hε (by norm_num)
        _ = 𝔟 ^ (-(dExp / 18)) := by
            rw [← Real.rpow_mul h𝔟0.le]
            congr 1
            ring
    have h2 : 𝔟 ^ (-(dExp / 12)) ≤ 𝔟 ^ (-(dExp / 18)) :=
      Real.rpow_le_rpow_of_exponent_le h.h𝔟.le (by linarith)
    linarith
  have hCθ : Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) ≤
      Can * (2 * 𝔟 ^ (-(dExp / 18))) := mul_le_mul_of_nonneg_left hθ hCan0.le
  have hCθ0 : 0 ≤ Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) :=
    mul_nonneg hCan0.le (add_nonneg (Real.rpow_nonneg hε0 _) hε0)
  have hβ : 0 < remVar (1 / 𝔪) (gridTime g i) := mul_pos hγ (Real.exp_pos _)
  have hv := (stb_stepVar g hγ.le i).2
  have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  intro X hX
  obtain ⟨O, hO, rfl⟩ : ∃ O : RespData l → Matrix (Site l) (Site l) ℂ,
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) ∧ X = fun _ d => O d := by
    simp only [smObs, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  -- the observable along the branch
  set Xq : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun q => O (baseBranch H0 E (1 / 𝔪) m.im ν q) with hXqdef
  have hfun : ∀ Z, stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => O d) i Z =
      Xq (Z, p.2) := by
    intro Z
    rw [stageObsFn_eq_E, hcorr]
    exact stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij O Z
  have hcapX : ∀ a b : Site l, branchStep_cap U (fun q => Xq q a b)
      (128 * ((Cd + 16) * V ^ (A + 2)) ^ 3) := by
    intro a b
    have hT0 : 0 ≤ ((Cd + 16) * V ^ (A + 2)) ^ 3 := by positivity
    rcases hO with hO | hO
    · have h1 := be_obs_Q hP hY a b
      have e : (fun q => Xq q a b) = fun q => analyticQ (baseData H0 E (1 / 𝔪) m.im q (ν q)).G
          (baseData H0 E (1 / 𝔪) m.im q (ν q)).β a b :=
        funext fun q => by simp only [hXqdef, hO, baseBranch]
      rw [e]
      exact ⟨by positivity, h1.2.1, fun q hq r hr => (h1.2.2 q hq r hr).trans (by linarith)⟩
    · have h1 := be_obs_pNat hP hY a b
      have e : (fun q => Xq q a b) = fun q => pNat (baseData H0 E (1 / 𝔪) m.im q (ν q)) a b :=
        funext fun q => by simp only [hXqdef, hO, baseBranch]
      rw [e]
      exact h1
  have hXq : (Xq = fun p' => analyticQ (baseBranch H0 E (1 / 𝔪) m.im ν p').G
        (baseBranch H0 E (1 / 𝔪) m.im ν p').β) ∨
      Xq = fun p' => pNat (baseBranch H0 E (1 / 𝔪) m.im ν p') := by
    rcases hO with hO | hO
    · exact Or.inl (funext fun q => congrFun hO _)
    · exact Or.inr (funext fun q => congrFun hO _)
  have hAn := hCan l H0 E (1 / 𝔪) m.im 𝔟 ν U p hst Xq hXq
  rw [hbd] at hAn
  have hentry : ∀ a b : Site l,
      (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => O d) i Z a b) =
        fun Z => Xq (Z, p.2) a b := fun a b => funext fun Z => by rw [hfun Z]
  have hnoise : ∀ y, noiseM (1 / 𝔪) Xq p y =
      ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) •
        stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => O d) i y := by
    intro y
    ext a b
    simp only [noiseM, noiseCoef, stepTestBound_D, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hentry a b]
  refine ⟨fun w => ⟨?_, ?_⟩, fun a b => ⟨?_, fun y y' => ?_⟩⟩
  · refine (stb_br _ hβ hv hΔs hCθ0 ?_ w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCθ hΔs) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simp only [← hnoise]
    exact hAn.2.1
  · refine (stb_br' _ hβ hv hΔs hCθ0 ?_ w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCθ hΔs) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simp only [← hnoise]
    exact hAn.2.2
  · rw [hentry a b]
    have hGp : ContDiffAt ℝ 3 (fun q => Xq q a b) p :=
      (hcapX a b).2.1.contDiffAt (hUo.mem_nhds hpU)
    exact (hGp.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).comp p.1
      (contDiffAt_id.prodMk contDiffAt_const)
  · simp only [stageHess, of_apply, hentry a b]
    exact (stb_quad_le hUo (hcapX a b).2.1 hpU y y').trans ((hcapX a b).2.2 p hpU 2 (by norm_num))

/-! ### The test piece -/

/-- The test piece of the smoothing line at the transition: there are `A_g⁰` and `𝔪₀` such that,
for `A_g ≥ A_g⁰` and `𝔪 ≥ 𝔪₀`, in every transition frame the tests are causal in the
corrections and, for every correction sequence with `CorrHyp`, measurable for the past at the
end of their stage and failing with probability at most `𝔪^{−D_*}/64` given the past at its
start. -/
theorem TwSmoothTests_steps (κ c C Ab ϑ B₀ DS aρ L₀ : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ) (hB₀ : 0 ≤ B₀) (hDS : 0 ≤ DS) (haρ : 19 ≤ aρ) (hL₀ : 0 < L₀) :
    ∃ Ag₀ 𝔪₀ : ℝ, ∀ Ag 𝔪 𝔟 : ℝ, Ag₀ ≤ Ag → 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    TwFrame κ c C Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    ∀ (CP Cv Cc : ℝ) (B : ℝ → ℝ),
      StepTestsE (l := l) 𝔪 DS P k N (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
        (TwSmoothTests_set E 𝔪 𝔟 aρ CP Cv (𝔟 ^ (-ϑ)) B m g k) := by
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos hAb0 (by linarith)
  obtain ⟨Cd, A, hCd, hA, hbranch⟩ := stb_branch_ex
  obtain ⟨Can, hCan0, hCan⟩ := stb_analytic_ex ha
  obtain ⟨𝔪₁, henv⟩ := TwSmoothNode_env κ c C Ab ϑ hc hC hAb hϑ
  have hK1 := TwSmoothNode_one_le_K hc
  set Kc : ℝ := TwSmoothNode_K c with hKc
  have hKc0 : 0 < Kc := lt_of_lt_of_le one_pos hK1
  set Cd' : ℝ := (Cd + 16) * Kc ^ (A + 2) - 16 with hCd'def
  have hCd' : 0 < Cd' := by
    have h1 : 1 ≤ Kc ^ (A + 2) := Real.one_le_rpow hK1 (by linarith)
    have h2 := le_mul_of_one_le_right (show 0 ≤ Cd + 16 by linarith) h1
    rw [hCd'def]
    linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨𝔪p, -, hlog⟩ := stb_log_large (K0 := Real.log 48) (K1 := 2 * B₀ + 2 + (DS + 1))
    (K2 := 32 * Can * L₀) (e := dExp * 32 / 900 / Ab) (Real.log_nonneg (by norm_num))
    (by linarith) (by positivity) (by positivity)
  set C12 : ℝ := Nat.factorial 12 * 2 ^ 12 with hC12def
  set W : ℝ := 16 * 128 ^ 2 * (Cd' + 16) ^ 6 with hWdef
  refine ⟨6 * A + 26 + DS, max (max 𝔪₁ 𝔪p)
    (max (max (24 * C12) (12 * W)) (max 16 (8000 / 3 * Kc ^ 18 + 1))),
    fun Ag 𝔪 𝔟 hAg h𝔪 l _ E m n Ωs _ P _ g N k hf CP Cv Cc B => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h𝔪e, h𝔪p⟩, ⟨hC12, hW⟩, h16, hK18⟩ := h𝔪
  have h := henv B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h𝔪e hf
  obtain ⟨h𝔟0, -, -, -, -, -, -, -, -, hmesh, hdiv⟩ := hf
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hk : StrictMono k := hdiv.1
  have hl2 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (pow_nonneg h𝔪0.le 32) h.hl 2
    rwa [← pow_mul] at this
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hL1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪L
  have hL0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hL1
  have hK18' : 8000 / 3 * Kc ^ 18 < (l : ℝ) ^ 2 := by linarith
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  obtain ⟨hρ0, hρV⟩ := TwSmoothNode_rho (l := l) hc haρ hK18'
  refine ⟨TwSmoothTests_causal E 𝔪 𝔟 aρ CP Cv _ B m g k hk, fun ℰ hℰ => ?_⟩
  have hadapt : CorrAdapted k ℰ := hℰ.1
  have hs := hadapt.1
  have hme := hadapt.2
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV' : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  set OK := TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv (𝔟 ^ (-ϑ)) B m g ℰ k with hOKdef
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    TwSmoothTests_OK_measurable E 𝔪 𝔟 ρ CP Cv _ B m g ℰ k hk.monotone hadapt i
  -- the set of the tests as the tests of the one-cell family
  have hset : ∀ j, TwSmoothTests_set E 𝔪 𝔟 aρ CP Cv (𝔟 ^ (-ϑ)) B m g k ℰ j =
      {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k OK smObs smObs (𝔟 ^ (-(dExp / 100)))
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j} := fun j => by
    ext ω
    simp only [TwSmoothTests_set, ← hρdef, ← hOKdef, Set.mem_ofPred_eq, StageTestOK,
      StageTestOKE, stageObsFn_eq_E, hcorr]
  -- the facts at the nodes before the stop
  have hpt : ∀ j < N, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → i < k (j + 1) ∧ OK ω i ∧
        dExp * Real.log 𝔟 ≤ gridTime g i ∧ gridTime g i ≤ 60 * Real.log 𝔪 := by
    intro j hj ω i hji hib
    have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
    have hτ := stepTestProb_stop_le (OK ω) k j
    have hij : i < k (j + 1) := by omega
    have hok : OK ω i := by
      have h1 := stepTestProb_stop_ok (OK ω) k j (r := i - k j) (by omega)
      rwa [show k j + (i - k j) = i by omega] at h1
    obtain ⟨htimes, -⟩ := stb_stage (l := l) g hdiv hj h.h𝔟.le h𝔪1 hl2
    obtain ⟨-, ht1, -⟩ := htimes i hji hij
    have hs0 : dExp * Real.log 𝔟 ≤ gridTime g i := by
      have h2 := stb_time_mono g ((hk.monotone (Nat.zero_le j)).trans hji)
      rwa [hdiv.2.2.1] at h2
    exact ⟨hij, hok, hs0, ht1⟩
  have hnode : ∀ j < N, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ X ∈ smObs (l := l),
      (∀ w : Site l → ℂ,
        g.stepVarN (1 / 𝔪) i *
            ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2 ∧
        g.stepVarN (1 / 𝔪) i *
            ∑ y, ∑ p,
              ‖((stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2) ∧
      ∀ a b : Site l,
        ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
          (gridX g (1 / 𝔪) i ω) ∧
        ∀ y y' : Site l,
          ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i)
            (gridX g (1 / 𝔪) i ω) a b y y'‖ ≤
            128 * ((Cd + 16) * (Kc * (l : ℝ) ^ 2) ^ (A + 2)) ^ 3 := by
    intro j hj ω i hji hib
    obtain ⟨hij, hok, hs0, ht1⟩ := hpt j hj ω i hji hib
    exact TwSmoothTests_node hCd hA hbranch hCan hCan0 h g ℰ k ω hs hk j i hji hij hs0 ht1 hρ0
      hρV hok
  have hd2 : ∀ j < N, ∀ X ∈ smObs (l := l), ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := fun j hj X hX ω i hji hib a b =>
    ((hnode j hj ω i hji hib X hX).2 a b).1
  have hd : ∀ j < N, ∀ X ∈ smObs (l := l), ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := fun j hj X hX ω i hji hib a b =>
    (hd2 j hj X hX ω i hji hib a b).differentiableAt (by norm_num)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hset j]
    exact stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK
      smObs smObs _ _ j (fun i hi => gridPast_mono (ι := Site l) (Ωs := Ωs) hi.le _ (hOK i))
      stepTestProb_smObs_borel stepTestProb_smObs_borel (hd j hj) (hd2 j hj)
  -- the failure bound
  rw [hset j]
  obtain ⟨-, hT⟩ := stb_stage (l := l) g hdiv hj h.h𝔟.le h𝔪1 hl2
  have hθ0 : 0 < Can * (2 * 𝔟 ^ (-(dExp / 18))) :=
    mul_pos hCan0 (mul_pos two_pos (Real.rpow_pos_of_pos h𝔟0 _))
  have hfail := stb_stageFail (l := l) P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' h𝔪0 OK hOK
    smObs smObs stepTestProb_smObs_borel stepTestProb_smObs_borel
    (tol := 𝔟 ^ (-(dExp / 100))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))
    (θ := Can * (2 * 𝔟 ^ (-(dExp / 18)))) (T := 2 * L₀)
    (K := 128 * ((Cd + 16) * (Kc * (l : ℝ) ^ 2) ^ (A + 2)) ^ 3) (M := 1 / 𝔪 * g.mesh) j
    (Real.rpow_pos_of_pos h𝔟0 _) (Real.rpow_pos_of_pos hL0 _) hθ0 (by linarith) hT
    (fun i => stb_stepVar_mesh g hγ.le i) (hd j hj) (hd2 j hj)
    (fun X hX ω i hji hib w => (hnode j hj ω i hji hib X hX).1 w)
    (fun X hX ω i hji hib a a' y y' => ((hnode j hj ω i hji hib X hX).2 a a').2 y y')
  refine stb_jfb_le ?_ hfail
  -- the three rates at `D_* + 1`
  have hmesh' : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(6 * A + 26 + DS)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have h𝔪sq : ∀ x : ℝ, x ≤ 𝔪 → x ≤ 𝔪 ^ 2 := fun x hx =>
    hx.trans (le_self_pow₀ h𝔪1 two_ne_zero)
  have hrate : 𝔪 ^ (-(DS + 1)) / 12 ≤ 𝔪 ^ (-DS) / 192 := by
    have h1 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (192 : ℝ) ≤ 𝔪 * 12 by linarith)
      (Real.rpow_nonneg h𝔪0.le (-DS))
    linarith
  have hdraw := stb_rate_draw (l := l) g h𝔪1 (DS := DS + 1) (Ag := 6 * A + 26 + DS)
    (h𝔪sq _ hC12) h𝔪L hmesh' (by linarith) (by linarith) (k j) (k (j + 1))
  have hLB : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) h.hlB 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    congr 1
    push_cast
    ring
  have hbe : 𝔪 ^ (dExp * 32 / 900 / Ab) ≤ 𝔟 ^ (dExp * 32 / 900) := by
    have hroot𝔟 : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
      have h1 := Real.rpow_le_rpow h𝔪0.le h.h𝔪𝔟 (show 0 ≤ 1 / Ab by positivity)
      rwa [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel hAb0.ne', Real.rpow_one] at h1
    calc 𝔪 ^ (dExp * 32 / 900 / Ab) = (𝔪 ^ (1 / Ab)) ^ (dExp * 32 / 900) := by
          rw [← Real.rpow_mul h𝔪0.le]
          congr 1
          ring
      _ ≤ 𝔟 ^ (dExp * 32 / 900) := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hroot𝔟
          (by positivity)
  have hprim := stb_rate_prim (l := l) (DS := DS + 1) h𝔪1 h𝔟0 hCan0 hL₀ hLB
    ((hlog 𝔪 h𝔪p).trans (div_le_div_of_nonneg_right hbe (by positivity)))
  have hchaos := stb_rate_chaos (l := l) g h𝔪1 (DS := DS + 1) (Cd := Cd') (A := A) hCd'
    (by linarith) (h𝔪sq _ hW) h𝔪L
    (hmesh'.trans_eq (by rw [show 6 * A + 26 + DS = 6 * A + 25 + (DS + 1) by ring]))
  have hcap : (Cd' + 16) * ((l : ℝ) ^ 2) ^ (A + 2) =
      (Cd + 16) * (Kc * (l : ℝ) ^ 2) ^ (A + 2) := by
    rw [hCd'def, Real.mul_rpow hKc0.le hL0.le]
    ring
  rw [hcap] at hchaos
  have hlen : (((smObs (l := l)).length : ℕ) : ℝ) = 2 := by
    rw [show (smObs (l := l)).length = 2 from rfl]
    norm_num
  rw [hlen]
  have hfin : 𝔪 ^ (-DS) / 192 + 𝔪 ^ (-DS) / 192 + 𝔪 ^ (-DS) / 192 = 𝔪 ^ (-DS) / 64 := by ring
  rw [← hfin]
  exact add_le_add (add_le_add (hdraw.trans hrate) (hprim.trans hrate)) (hchaos.trans hrate)

end Anderson2D.PathWarm
