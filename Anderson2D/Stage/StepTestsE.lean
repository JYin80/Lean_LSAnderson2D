module

public import Anderson2D.Stage.ProcessE

/-!
# Step tests and primed steps over per-join corrections

The scalar and smooth test pieces for an abstract correction sequence, and the scalar, smooth
and row steps over per-join cell families reduced to the abstract test and path pieces.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### Causality of the tests of the `ℰ`-process -/

section CausalE

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The last join of a node of stage `j` is `j`. -/
private theorem ste_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem ste_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem ste_post_congr (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν := by
  have hB := ste_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 m g ℰ k ω j ν = stagePreOfE E 𝔪 m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem ste_preRoot_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [ste_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      ste_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the base, the roots and the states of the `ℰ`-process read the corrections at
joins `≤ j` only. -/
private theorem ste_node_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
  have hB := ste_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := ste_preRoot_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν :=
    fun ν => ste_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := ste_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The observables of stage `j` at a node of the stage read the corrections at joins `≤ j`
only. -/
private theorem ste_obs_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) (i : ℕ) (hi : k j ≤ i) (hi' : i < k (j + 1))
    (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :
    stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i := by
  obtain ⟨hB, hN⟩ := ste_node_causal E 𝔪 𝔟 ρ m g ℰ ℰ' k hk ω j h
  obtain ⟨hR, hD⟩ := hN i hi hi'
  have hL : stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageLocalE E 𝔪 𝔟 ρ m g ℰ' k ω j i := by
    funext Z
    simp only [stageLocalE, hB, hR]
  funext Z
  simp only [stageObsFnE, hD, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The ordinary conditions at a node of stage `j` read the corrections at joins `≤ j` only. -/
private theorem ste_ord_causal (E 𝔪 𝔟 ρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) (i : ℕ) (hi : k j ≤ i) (hi' : i < k (j + 1)) :
    stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i ↔ stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ' k ω i := by
  obtain ⟨-, hN⟩ := ste_node_causal E 𝔪 𝔟 ρ m g ℰ ℰ' k hk ω j h
  obtain ⟨hR, hD⟩ := hN i hi hi'
  simp only [stageOrdE, hR, hD]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem ste_stageTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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
/-- The smoothing-step tests of the `ℰ`-process are causal in the corrections (for a strictly
increasing division). -/
private theorem ste_smTests_causal (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE (fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k ℰ j) := by
  intro ℰ ℰ' j ω h
  have hOK : ∀ r, r < k (j + 1) - k j →
      (stageOrdE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g ℰ k ω (k j + r) ↔
        stageOrdE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g ℰ' k ω (k j + r)) := fun r hr =>
    ste_ord_causal E 𝔪 𝔟 _ CP Bs C ϑ m g ℰ ℰ' k hk ω j h (k j + r) (by omega) (by omega)
  have hF := fun i hi hi' X =>
    ste_obs_causal E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ ℰ' k hk ω j h i hi hi' X
  simp only [smTestsE, Set.mem_ofPred_eq]
  rw [ste_stageTestOK_congr E 𝔪 𝔟 _ m g ℰ ℰ' k hk _ _ _ _ _ _ ω j hOK hF]

/-- For a symmetric `ℰ`, the smoothing-step tests of the `ℰ`-process are those of the one-cell
family. -/
private theorem ste_smTestsE_oneCell (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (j : ℕ) :
    smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k ℰ j = smTests E 𝔪 𝔟 aρ CP Bs C ϑ m g k (oneCell ℰ) j := by
  have h : stageCorrE (oneCell ℰ) = ℰ := funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  rw [smTests_eq_E, h]

end CausalE

/-- The smooth test piece holds for every symmetric adapted correction sequence. -/
theorem smTests_probE (aE cg Cg : ℝ) : SmTestsStmtE aE cg Cg := by
  intro haE _ _ CP Bs _ _ B₀ DS Ab aρ hB₀ hDS hAb haρ C ϑ hC hϑ L₀ hL₀
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos hAb0 (by linarith)
  obtain ⟨Can, hCan0, hCan⟩ := stb_analytic_ex ha
  obtain ⟨𝔪₁, h𝔪₁, hfr⟩ := stb_frame aE haE B₀ Ab aρ C ϑ hAb haρ hC hϑ
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨𝔪p, h𝔪p, hlog⟩ := stb_log_large (K0 := Real.log 48) (K1 := 2 * B₀ + 2 + DS)
    (K2 := 32 * Can * L₀) (e := dExp * 32 / 900 / Ab) (Real.log_nonneg (by norm_num))
    (by linarith) (by positivity) (by positivity)
  set C12 : ℝ := Nat.factorial 12 * 2 ^ 12 with hC12
  set W : ℝ := 16 * 128 ^ 2 * (Cd + 16) ^ 6 with hW
  refine ⟨6 * A + 25 + DS, max (max 𝔪₁ 𝔪p) (max (24 * C12) (12 * W)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 _ h𝔪b l _ _ hl32 hlB E hE m hm _ n Ωs _ P _ g hmesh N k hdiv
  have h𝔪1' : 𝔪₁ ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪
  have h𝔪2 : 2048 ≤ 𝔪 := h𝔪₁.trans h𝔪1'
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hsq : ∀ x : ℝ, x ≤ 𝔪 → x ≤ 𝔪 ^ 2 := fun x hx => by nlinarith
  obtain ⟨h𝔟, hb1, hQ, hδ, hVm, hρle, hY8, hYm, hV64, hl2⟩ :=
    hfr 𝔪 𝔟 h𝔪1' h𝔟0 h𝔪b l hl32 hlB E hE m hm
  have hY : 0 < m.im := by linarith
  have hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hV64
  have hst := fun j (hj : j < N) => stb_stage g hdiv hj h𝔟.le h𝔪1 hV64
  refine ⟨ste_smTests_causal E 𝔪 𝔟 aρ CP Bs C ϑ m g k hdiv.1, fun ℰ hs hme => ?_⟩
  have hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).Φ j ω i) :=
    fun j _ => hme j
  have hV' : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).V j ω i) :=
    fun _ _ => measurable_const
  simp only [ste_smTestsE_oneCell E 𝔪 𝔟 aρ CP Bs C ϑ m g k ℰ hs]
  set c := oneCell ℰ with hcdef
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact stepTestProb_smTests_measurable E 𝔪 𝔟 aρ CP Bs C ϑ ((l : ℝ) ^ 2) m g c k j hdiv.1 hΦ
      hV' h𝔪0 hY h𝔟 hQ hδ hVm le_rfl (fun i h1 h2 => ((hst j hj).1 i h1 h2).2.2) hρle
  · have hF := stb_sm_fail hCd hA hbr hCan hCan0 E 𝔪 𝔟 aρ CP Bs C ϑ (2 * L₀) m g P c k j hdiv.1
      hΦ hV' h𝔪0 hY h𝔟 hQ hδ hVm (fun i h1 h2 => ((hst j hj).1 i h1 h2).2.2) hρle
      (fun ω i h1 h2 hord => stb_node_poly E 𝔪 𝔟 _ CP Bs C ϑ Ab B₀ m g c k ω j i hdiv.1 h𝔪2 hY8
        hYm h𝔟 h1 h2 hord hQ hδ hVm ((hst j hj).1 i h1 h2).1 ((hst j hj).1 i h1 h2).2.1 hlB
        h𝔪b (by linarith))
      (by linarith) (hst j hj).2
    refine stb_jfb_le ?_ hF
    have hD := stb_rate_draw g h𝔪1
      (hsq _ (((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪)) hV𝔪 hmesh
      (by linarith) hDS.le (k j) (k (j + 1))
    have hbe : 𝔪 ^ (dExp * 32 / 900 / Ab) ≤ 𝔟 ^ (dExp * 32 / 900) := by
      calc 𝔪 ^ (dExp * 32 / 900 / Ab) = (𝔪 ^ (1 / Ab)) ^ (dExp * 32 / 900) := by
            rw [← Real.rpow_mul h𝔪0.le]
            congr 1
            ring
        _ ≤ 𝔟 ^ (dExp * 32 / 900) := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hb1
            (by positivity)
    have hPr := stb_rate_prim (l := l) h𝔪1 h𝔟0 hCan0 (by linarith) hl2
      ((hlog 𝔪 (((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪)).trans
        (div_le_div_of_nonneg_right hbe (by positivity)))
    have hCh := stb_rate_chaos g h𝔪1 hCd hDS.le
      (hsq _ (((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪)) hV𝔪 hmesh
    linarith

end Anderson2D.Stage
