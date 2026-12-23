module

public import Anderson2D.Stage.StepTestsE
public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.BaseColumn
public import Anderson2D.Stage.RowCoeff

/-!
# The row tests of a stage

The normalized row family of the stage tests, `diag(𝒬^j1)` and `‖Y_x‖⁴_{4,c}/B(s)`, holds with
the conditional failure bound for every symmetric adapted correction sequence.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Causality of the row tests -/

section Causal

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The last join of a node of stage `j` is `j`. -/
private theorem rwt_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem rwt_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem rwt_post_congr (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν := by
  have hB := rwt_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 m g ℰ k ω j ν = stagePreOfE E 𝔪 m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem rwt_preRoot_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [rwt_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      rwt_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the roots and the states of the `ℰ`-process read the corrections at joins `≤ j`
only. -/
private theorem rwt_node_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
  have hB := rwt_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := rwt_preRoot_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν :=
    fun ν => rwt_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := rwt_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The observables of stage `j` at a node of the stage read the corrections at joins `≤ j`
only. -/
private theorem rwt_obs_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) (i : ℕ) (hi : k j ≤ i) (hi' : i < k (j + 1))
    (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :
    stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i := by
  obtain ⟨hB, hN⟩ := rwt_node_causal E 𝔪 𝔟 ρ m g ℰ ℰ' k hk ω j h
  obtain ⟨hR, hD⟩ := hN i hi hi'
  have hL : stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageLocalE E 𝔪 𝔟 ρ m g ℰ' k ω j i := by
    funext Z
    simp only [stageLocalE, hB, hR]
  funext Z
  simp only [stageObsFnE, hD, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem rwt_stageTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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
/-- The row tests of the `ℰ`-process are causal in the corrections (for a strictly increasing
division). -/
private theorem rwt_causal (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (jstar : ℕ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE (fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      rowTestsE E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k ℰ j) := by
  intro ℰ ℰ' j ω h
  have hOK : ∀ r, r < k (j + 1) - k j →
      (stageOrdE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g ℰ k ω (k j + r) ↔
        stageOrdE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g ℰ' k ω (k j + r)) := by
    intro r hr
    obtain ⟨-, hN⟩ := rwt_node_causal E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ ℰ' k hk ω j h
    obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
    simp only [stageOrdE, hR, hD]
  have hF := fun i hi hi' X =>
    rwt_obs_causal E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ ℰ' k hk ω j h i hi hi' X
  simp only [rowTestsE, Set.mem_ofPred_eq]
  exact rwt_stageTestOK_congr E 𝔪 𝔟 _ m g ℰ ℰ' k hk _ _ _ _ _ _ ω j hOK hF

end Causal

/-! ### Caps of the derivatives of order `0` to `3` -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem rwt_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `1` keeps the cap. -/
private theorem rwt_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  have hL1 : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hL v
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  have h := mul_le_mul hL1 (hfb q hq j hj) (norm_nonneg _) zero_le_one
  rwa [one_mul] at h

/-- The cap of a sum. -/
private theorem rwt_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a finite sum. -/
private theorem rwt_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := rwt_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem rwt_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv (𝕜 := ℝ) i t
  rw [show (fun t : ℝ => t⁻¹) = Inv.inv from rfl, h]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
    rw [e]
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  have hz0 : 0 ≤ t ^ (-1 - i : ℤ) := (zpow_pos ht0 _).le
  calc (i.factorial : ℝ) * t ^ (-1 - i : ℤ) ≤ 6 * δ⁻¹ ^ 4 :=
        mul_le_mul hf hz hz0 (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem rwt_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  have hK0 : 0 ≤ 36 * T ^ 3 * δ⁻¹ ^ 4 := by positivity
  refine ⟨hK0, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => rwt_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 := by positivity
  calc (j.factorial : ℝ) * (6 * δ⁻¹ ^ 4) * T ^ j ≤ 6 * (6 * δ⁻¹ ^ 4) * T ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)
    _ = 36 * T ^ 3 * δ⁻¹ ^ 4 := by ring

end Caps

/-! ### Caps of the row observables along a base branch -/

section Obs

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The imaginary part of the field is capped by `T`. -/
private theorem rwt_cap_im (h : BaseExpand_Prim H0 E γ ν U V T) (x : Site l) :
    branchStep_cap U (fun q => (ν q x).im) T :=
  rwt_cap_clm h.isOpen (h.cap_nu x) Complex.imCLM fun z => by
    rw [Complex.imCLM_apply, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm z

/-- The real part of an entry of the resolvent is capped by `T`. -/
private theorem rwt_cap_Gre (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).re) T :=
  rwt_cap_clm h.isOpen (h.cap_G a b) Complex.reCLM fun z => by
    rw [Complex.reCLM_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z

/-- The imaginary part of an entry of the resolvent is capped by `T`. -/
private theorem rwt_cap_Gim (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).im) T :=
  rwt_cap_clm h.isOpen (h.cap_G a b) Complex.imCLM fun z => by
    rw [Complex.imCLM_apply, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm z

/-- The reciprocal of `y_x = Im ν_x` is capped by `576T⁵`. -/
private theorem rwt_cap_rec (h : BaseExpand_Prim H0 E γ ν U V T) (x : Site l) :
    branchStep_cap U (fun q => ((ν q x).im)⁻¹) (576 * T ^ 5) := by
  have hV1 := h.one_le
  have hδ : 0 < (2 * V)⁻¹ := by positivity
  have hδ1 : (2 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have := rwt_cap_inv h.isOpen (rwt_cap_im h x) h.one_le_T hδ hδ1
    (fun q hq => (h.field q hq x).2)
  refine be_cap_mono this ?_
  rw [inv_inv]
  have h4 : (2 * V) ^ 4 ≤ 16 * T ^ 2 := by
    have e : (2 * V) ^ 4 = 16 * (V ^ 2) ^ 2 := by ring
    have : (V ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h.sq_le 2
    rw [e]
    linarith
  calc 36 * T ^ 3 * (2 * V) ^ 4 ≤ 36 * T ^ 3 * (16 * T ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by have := h.one_le_T; positivity)
    _ = 576 * T ^ 5 := by ring

/-- `𝒬` of the base data is `βG∘G` conjugated by `y`. -/
private theorem rwt_Qd_eq {Y : ℝ} (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) :
    (baseData H0 E γ Y q (ν q)).Qd = baseExpand_Q H0 E γ ν q := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  ext a b
  simp only [RespData.Qd, RespData.y, baseData, baseExpand_Q, baseBranch_G, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.div_ofReal_im]
  rw [div_div_div_cancel_right₀ hY.ne', div_eq_mul_inv]
  push_cast
  field_simp

/-- The entries of `𝒬` have caps `2359296T⁹`. -/
private theorem rwt_cap_Qd (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => baseExpand_Q H0 E γ ν q a b) (2359296 * T ^ 9) := by
  have hbeta : branchStep_cap U (fun q => ((remVar γ q.2 : ℝ) : ℂ)) T :=
    rwt_cap_clm h.isOpen h.cap_beta Complex.ofRealCLM fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real]
  have hy := be_cap_mul h.isOpen (rwt_cap_im h b) (rwt_cap_rec h a)
  have hyc : branchStep_cap U (fun q => (((ν q b).im * ((ν q a).im)⁻¹ : ℝ) : ℂ))
      (8 * T * (576 * T ^ 5)) :=
    rwt_cap_clm h.isOpen hy Complex.ofRealCLM fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real]
  have hc := be_cap_mul h.isOpen
    (be_cap_mul h.isOpen hbeta (be_cap_mul h.isOpen (h.cap_G a b) (h.cap_G a b))) hyc
  exact be_cap_mono hc (le_of_eq (by ring))

/-- The entries of `𝒬^j1` have caps `(8NK)^j` when those of `𝒬` have caps `K`. -/
private theorem rwt_cap_Qpow (h : BaseExpand_Prim H0 E γ ν U V T) {K : ℝ}
    (hK : ∀ a b, branchStep_cap U (fun q => baseExpand_Q H0 E γ ν q a b) K) (j : ℕ) (x : Site l) :
    branchStep_cap U (fun q => ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) x)
      ((8 * (Fintype.card (Site l) : ℝ) * K) ^ j) := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    exact be_cap_const (by simp)
  | succ j ih =>
    have e : ∀ q, ((baseExpand_Q H0 E γ ν q) ^ (j + 1) *ᵥ (fun _ => (1 : ℂ))) x =
        ∑ b, baseExpand_Q H0 E γ ν q x b *
          ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) b := by
      intro q
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    have hs := rwt_cap_sum h.isOpen Finset.univ (f := fun b q =>
        baseExpand_Q H0 E γ ν q x b * ((baseExpand_Q H0 E γ ν q) ^ j *ᵥ (fun _ => (1 : ℂ))) b)
      (T := 8 * K * (8 * (Fintype.card (Site l) : ℝ) * K) ^ j)
      (fun b _ => be_cap_mul h.isOpen (hK x b) (ih b))
    refine rwt_cap_congr h.isOpen (be_cap_mono hs (le_of_eq ?_)) fun q _ => (e q).symm
    rw [Finset.card_univ, pow_succ]
    ring

/-- `‖w‖_{4,c}⁴ = ∑ |w|⁴/c` for `c ≥ 0`. -/
private theorem rwt_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (w : Site l → ℂ) :
    wNorm 4 c w ^ 4 = ∑ a, ‖w a‖ ^ 4 / c a := by
  have e : wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, inv_mul_eq_div]
  have hS : 0 ≤ ∑ a, ‖w a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a)
  rw [e, ← Real.rpow_mul_natCast hS]
  norm_num

/-- `|C_ab|² = β²y_ay_b|G_ab|²` for the base data, with `G` the unscaled resolvent. -/
private theorem rwt_C_sq {Y : ℝ} (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ)
    (a b : Site l) (ha : 0 < (w a).im) (hb : 0 < (w b).im) :
    ‖(baseData H0 E γ Y q w).C a b‖ ^ 2 = remVar γ q.2 ^ 2 * (w a).im * (w b).im *
      (((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b).re ^ 2 +
        ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b).im ^ 2) := by
  set G := (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ with hG
  have hya : (w a / (Y : ℂ)).im = (w a).im / Y := Complex.div_ofReal_im _ _
  have hyb : (w b / (Y : ℂ)).im = (w b).im / Y := Complex.div_ofReal_im _ _
  have ha' : 0 ≤ (w a).im / Y := (div_pos ha hY).le
  have hb' : 0 ≤ (w b).im / Y := (div_pos hb hY).le
  have e1 : (baseData H0 E γ Y q w).C a b = ((Y ^ 2 * remVar γ q.2 : ℝ) : ℂ) *
      ((Real.sqrt ((w a / (Y : ℂ)).im) : ℝ) : ℂ) * (((Y⁻¹ : ℝ) : ℂ) * G a b) *
      ((Real.sqrt ((w b / (Y : ℂ)).im) : ℝ) : ℂ) := rfl
  rw [e1, hya, hyb, Complex.sq_norm]
  simp only [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt ha', Real.mul_self_sqrt hb']
  rw [Complex.normSq_apply]
  field_simp

/-- `c_a = γYβy_a²` for the base data. -/
private theorem rwt_mass {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (w : Site l → ℂ) (a : Site l) :
    (baseData H0 E γ Y q w).mass a = γ * Y * remVar γ q.2 * (w a).im ^ 2 := by
  simp only [RespData.mass, RespData.h, RespData.y, baseData, Complex.div_ofReal_im]
  field_simp

/-- At a field with `y > 0` the fourth moment of the column of the base data is
`(γY)⁻¹β y_x⁻²∑_z|G_zx|⁴`. -/
private theorem rwt_w4_eq {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (w : Site l → ℂ) (hw : ∀ x, 0 < (w x).im) (hβ : 0 < remVar γ q.2) (x : Site l) :
    wNorm 4 (baseData H0 E γ Y q w).mass (Stage.colY (baseData H0 E γ Y q w) x) ^ 4 =
      (γ * Y)⁻¹ * remVar γ q.2 * ((w x).im⁻¹) ^ 2 *
        ∑ z, (((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ z x).re ^ 2 +
          ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ z x).im ^ 2) ^ 2 := by
  set d := baseData H0 E γ Y q w with hd
  have hmass : ∀ a, 0 < d.mass a := fun a => by
    rw [rwt_mass hγ hY q w a]
    have := hw a
    positivity
  rw [rwt_w4 (fun a => (hmass a).le), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hmz := rwt_mass (H0 := H0) (E := E) hγ hY q w z
  have hmx : d.m * d.mass x = remVar γ q.2 * (w x).im ^ 2 := by
    rw [rwt_mass hγ hY q w x]
    change 1 / (γ * Y) * _ = _
    field_simp
  have hC := rwt_C_sq (H0 := H0) (E := E) (γ := γ) hY q w z x (hw z) (hw x)
  have hmm : 0 < d.m * d.mass x := by
    rw [hmx]
    have := hw x
    positivity
  have hcol : ‖Stage.colY d x z‖ ^ 4 = (‖d.C z x‖ ^ 2) ^ 2 / (d.m * d.mass x) ^ 2 := by
    simp only [Stage.colY, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [div_pow, show ‖d.C z x‖ ^ 4 = (‖d.C z x‖ ^ 2) ^ 2 by ring,
      show Real.sqrt (d.m * d.mass x) ^ 4 = (d.m * d.mass x) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hmm.le]]
  rw [hcol, hC, hmx, hmz]
  have h1 := hw z
  have h2 := hw x
  have h3 : remVar γ q.2 ≠ 0 := hβ.ne'
  field_simp

/-- The fourth moment `‖Y_x‖⁴_{4,c}` of the base data has caps `3·10¹²T¹⁷`, given
`(γY)⁻¹ ≤ V²` and `l² ≤ V`. -/
private theorem rwt_cap_fourth (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) (hγY : (γ * Y)⁻¹ ≤ V ^ 2) (hN : (Fintype.card (Site l) : ℝ) ≤ V) (a : Site l) :
    branchStep_cap U (fun q => ((wNorm 4 (baseData H0 E γ Y q (ν q)).mass
      (Stage.colY (baseData H0 E γ Y q (ν q)) a) ^ 4 : ℝ) : ℂ)) (3 * 10 ^ 12 * T ^ 17) := by
  have hT1 := h.one_le_T
  have hV1 := h.one_le
  have hVT : V ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans h.sq_le
  have cc : branchStep_cap U (fun _ : (Site l → ℝ) × ℝ => (γ * Y)⁻¹) (V ^ 2) :=
    be_cap_const (by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hγ hY))]; exact hγY)
  have crr := be_cap_mul h.isOpen (rwt_cap_rec h a) (rwt_cap_rec h a)
  have cs : ∀ z, branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q z a).re ^ 2 +
      (baseBranch_G H0 E γ ν q z a).im ^ 2) (8 * T * T + 8 * T * T) := fun z => by
    have := rwt_cap_add h.isOpen (be_cap_mul h.isOpen (rwt_cap_Gre h z a) (rwt_cap_Gre h z a))
      (be_cap_mul h.isOpen (rwt_cap_Gim h z a) (rwt_cap_Gim h z a))
    refine rwt_cap_congr h.isOpen this fun q _ => ?_
    ring
  have css : ∀ z, branchStep_cap U (fun q => ((baseBranch_G H0 E γ ν q z a).re ^ 2 +
      (baseBranch_G H0 E γ ν q z a).im ^ 2) ^ 2) (8 * (8 * T * T + 8 * T * T) *
        (8 * T * T + 8 * T * T)) := fun z => by
    refine rwt_cap_congr h.isOpen (be_cap_mul h.isOpen (cs z) (cs z)) fun q _ => ?_
    ring
  have cS := rwt_cap_sum h.isOpen Finset.univ (fun z _ => css z)
  have hc := be_cap_mul h.isOpen cc (be_cap_mul h.isOpen h.cap_beta (be_cap_mul h.isOpen crr cS))
  have hc' := rwt_cap_clm h.isOpen hc Complex.ofRealCLM fun z => by
    rw [Complex.ofRealCLM_apply, Complex.norm_real]
  refine rwt_cap_congr h.isOpen (be_cap_mono hc' ?_) fun q hq => ?_
  · rw [Finset.card_univ]
    set N : ℝ := (Fintype.card (Site l) : ℝ) with hNdef
    have e : 8 * V ^ 2 * (8 * T * (8 * (8 * (576 * T ^ 5) * (576 * T ^ 5)) *
        (N * (8 * (8 * T * T + 8 * T * T) * (8 * T * T + 8 * T * T))))) =
        2783138807808 * (V ^ 2 * N * T ^ 15) := by ring
    have e2 : V ^ 2 * N * T ^ 15 ≤ T * T * T ^ 15 := by
      have : N ≤ T := hN.trans hVT
      have hV2 := h.sq_le
      gcongr
    have e3 : T * T * T ^ 15 = T ^ 17 := by ring
    rw [e]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ T) 17]
  · have hβ : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
    have hw : ∀ x, 0 < (ν q x).im := fun x => (h.root q hq).2.2 x
    simp only [Complex.ofRealCLM_apply]
    rw [rwt_w4_eq hγ hY q (ν q) hw hβ a]
    congr 1
    simp only [baseBranch_G]
    ring

/-- The base data of a branch and its data at the mass scale `N = (γY)⁻¹` have the same `𝔪`,
masses, response matrix and `𝒬`. -/
private theorem rwt_data {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) :
    (baseData H0 E γ Y q (ν q)).m = (branchData' H0 (1 / (γ * Y)) E γ ν q).m ∧
    (∀ a, (baseData H0 E γ Y q (ν q)).mass a =
      (branchData' H0 (1 / (γ * Y)) E γ ν q).mass a) ∧
    (baseData H0 E γ Y q (ν q)).C = (branchData' H0 (1 / (γ * Y)) E γ ν q).C ∧
    (baseData H0 E γ Y q (ν q)).Qd = (branchData' H0 (1 / (γ * Y)) E γ ν q).Qd := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  refine ⟨rfl, fun a => ?_, ?_, ?_⟩
  · rw [rwt_mass hγ hY]
    simp only [RespData.mass, RespData.h, RespData.y, branchData']
    field_simp
  · ext a b
    have hs : (Real.sqrt Y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hY).ne'
    have hss : (Real.sqrt Y : ℂ) * (Real.sqrt Y : ℂ) = (Y : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hY.le
    simp only [RespData.C, RespData.y, baseData, branchData', Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.div_ofReal_im, Real.sqrt_div' _ hY.le]
    push_cast
    field_simp
    rw [sq (Real.sqrt Y : ℂ), hss]
    ring
  · ext a b
    simp only [RespData.Qd, RespData.y, baseData, branchData', Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.div_ofReal_im]
    rw [div_div_div_cancel_right₀ hY.ne']
    push_cast
    field_simp

/-- `‖Y_x‖⁴_{4,c}` of the base data is the column moment with `q = 2` and `b = 1` of its data at
the mass scale `(γY)⁻¹`. -/
private theorem rwt_w4_colY {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (a : Site l) :
    wNorm 4 (baseData H0 E γ Y q (ν q)).mass (Stage.colY (baseData H0 E γ Y q (ν q)) a) ^ 4 =
      Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν q) 2 (fun _ => 1) a := by
  obtain ⟨hm, hmass, hC, -⟩ := rwt_data (H0 := H0) (E := E) (ν := ν) hγ hY q
  have h0 : ∀ z, 0 ≤ (baseData H0 E γ Y q (ν q)).mass z := fun z => by
    rw [rwt_mass hγ hY]
    have : 0 ≤ remVar γ q.2 := mul_nonneg hγ.le (Real.exp_pos _).le
    positivity
  rw [rwt_w4 h0]
  unfold Warm.colY
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [one_pow, mul_one, show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
    div_eq_inv_mul, hmass z]
  have e : Stage.colY (baseData H0 E γ Y q (ν q)) a z =
      colZ (branchData' H0 (1 / (γ * Y)) E γ ν q) a z := by
    simp only [Stage.colY, colZ, hm, hmass a, hC]
  rw [e]

end Obs

/-! ### The noise of the fourth moment -/

/-- `‖g z‖_{4/3,c} ≤ ‖g‖_{2,c} (∑ |z|⁴/c)^{1/4}` (Hölder with exponents `3/2` and `3`). -/
private theorem rwt_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (g z : Site l → ℂ) :
    wNorm (4 / 3) c (fun a => g a * z a) ≤
      (∑ a, c a * ‖g a‖ ^ 2) ^ (1 / 2 : ℝ) * (∑ a, ‖z a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  set F : Site l → ℝ := fun a => c a ^ (2 / 3 : ℝ) * ‖g a‖ ^ (4 / 3 : ℝ) with hFdef
  set G : Site l → ℝ := fun a => c a ^ (-(1 / 3) : ℝ) * ‖z a‖ ^ (4 / 3 : ℝ) with hGdef
  have hFG : ∀ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖g a * z a‖ ^ (4 / 3 : ℝ) = F a * G a := by
    intro a
    have e : c a ^ (1 - (4 / 3 : ℝ) / 2) = c a ^ (2 / 3 : ℝ) * c a ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add (hc a)]
      norm_num
    simp only [hFdef, hGdef]
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), e]
    ring
  have hF : ∀ a, F a ^ (3 / 2 : ℝ) = c a * ‖g a‖ ^ 2 := fun a => by
    simp only [hFdef]
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hc a).le, ← Real.rpow_mul (norm_nonneg _),
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
      show (4 / 3 : ℝ) * (3 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_one, Real.rpow_natCast]
  have hG : ∀ a, G a ^ (3 : ℝ) = ‖z a‖ ^ 4 / c a := fun a => by
    simp only [hGdef]
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hc a).le, ← Real.rpow_mul (norm_nonneg _),
      show (-(1 / 3) : ℝ) * 3 = -1 by norm_num,
      show (4 / 3 : ℝ) * 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg_one, Real.rpow_natCast,
      inv_mul_eq_div]
  have hF0 : ∀ a, 0 ≤ F a := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hG0 : ∀ a, 0 ≤ G a := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (f := F) (g := G)
    (fun a _ => hF0 a) (fun a _ => hG0 a)
  simp only [hF, hG] at h
  have hS1 : 0 ≤ ∑ a, c a * ‖g a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have hS2 : 0 ≤ ∑ a, ‖z a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  unfold wNorm
  simp only [hFG]
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg (hF0 a) (hG0 a)) h
    (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hS1 _) (Real.rpow_nonneg hS2 _), ← Real.rpow_mul hS1,
    ← Real.rpow_mul hS2]
  norm_num

/-- The noise of `‖Y_x‖⁴_{4,c}/B` at a point of a branch of positive roots with `‖𝒮‖ ≤ C₀`, an
analytic gap and `J₀ ≤ B ≤ N` is at most `K₁²(J₀/N)^{1/3}`: (8.4) [eq-A11-11-429] on the base
`H₀`, with the direction bound (13.8) of the mixed norm of the response matrix. -/
private theorem rwt_fourth_noise (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (N E γ M B q : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
      (x : Site l),
      RealSym H0 → 0 < γ → 0 < N → 1 < M → IsBranch' H0 E γ ν U → p ∈ U →
      InvBound (branchData' H0 N E γ ν p) C₀ → PolySize (branchData' H0 N E γ ν p) M a →
      0 ≤ q → q < 1 → AnalyticGap (analyticQ (branchData' H0 N E γ ν p).G
        (branchData' H0 N E γ ν p).β) q →
      0 < B → (branchData' H0 N E γ ν p).J 0 ≤ B → B ≤ N →
      ∑ y, ‖noiseCoef γ (fun p' =>
          ((Warm.colY (branchData' H0 N E γ ν p') 2 (fun _ => 1) x / B : ℝ) : ℂ)) p y‖ ^ 2 ≤
        K₁ ^ 2 * ((branchData' H0 N E γ ν p).J 0 / N) ^ (1 / 3 : ℝ) := by
  obtain ⟨Cst, hCst, hbc⟩ := base_column C₀ a 2 2 (Or.inr rfl) hC₀ ha
  obtain ⟨Cm, hCm, hmix⟩ := cl_mixed
  obtain ⟨Cw, hCw, hwi⟩ := warm_inverse C₀ a hC₀ ha
  have hC00 : 0 < C₀ := by linarith
  refine ⟨4 * Cm * C₀ + Cst, by positivity, ?_⟩
  intro l _ H0 N E γ M B q ν U p x hRS hγ hN hM hbr hp hIB hPS hq0 hq1 hgap hB hJB hBN
  set d := branchData' H0 N E γ ν p with hd
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hm : 0 < d.m := hN
  have hroot : IsPositiveRoot (respHam' H0 p.1) E d.β d.ν := hbr.2.2 p hp
  have hherm : (respHam' H0 p.1).IsHermitian :=
    hRS.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (p.1 x)))
  have hreal : ∀ x z, (respHam' H0 p.1 x z).im = 0 := by
    intro x z
    rw [respHam', Matrix.add_apply, Complex.add_im, hRS.2, zero_add]
    by_cases hxz : x = z
    · subst hxz
      rw [diagonal_apply_eq, Complex.ofReal_im]
    · rw [diagonal_apply_ne _ hxz, Complex.zero_im]
  have hG : d.G = (fieldPencil (respHam' H0 p.1) E d.β d.ν)⁻¹ := rfl
  obtain ⟨hsym, -, -, -, -, hmk, hmass, -, -, -⟩ :=
    resp_markov hherm hreal d hm hβ hroot hG (q := q) ⟨hq0, hq1⟩ hgap
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hCsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    have := congrFun (congrFun hsym a) b
    rwa [transpose_apply] at this
  have hDsym : ∀ a b, d.D b a = d.D a b := fun a b => by
    simp only [RespData.D, hCsym a b]
    ring
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b => by
    have := hc a
    have := hc b
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hzsq : ∀ y, ‖colZ d x y‖ ^ 2 = d.mass y * d.D x y := by
    intro y
    have hcx := hc x
    have hcy := hc y
    simp only [colZ, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (mul_nonneg hm.le hcx.le), RespData.D, hCsym x y]
    field_simp
  have hcol : Warm.colY d 2 (fun _ => 1) x = ∑ y, d.mass y * d.D x y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcy := hc y
    rw [one_pow, mul_one, show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      pow_mul, hzsq y]
    field_simp
  have hJrow : ∑ y, d.mass y * d.D x y ^ 2 ≤ d.J 0 := by
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    simpa only [RespData.J, mul_zero, pow_zero, mul_one] using h
  have hI : colI d 2 (fun _ => 1) x ≤ ∑ y, d.mass y * d.D x y ^ 2 := by
    have e : colI d 2 (fun _ => 1) x =
        ∑ a, ∑ b, d.mass a * d.mass b * d.D a b * (d.D x a * d.D x b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [one_pow, mul_one, Nat.add_one_sub_one, pow_one, RespData.P]
      rw [hDsym x a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hDsym x b]
      ring
    rw [e]
    calc ∑ a, ∑ b, d.mass a * d.mass b * d.D a b * (d.D x a * d.D x b)
        ≤ ∑ a, ∑ b, d.mass a * d.mass b * d.D a b * ((d.D x a ^ 2 + d.D x b ^ 2) / 2) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have h2 : d.D x a * d.D x b ≤ (d.D x a ^ 2 + d.D x b ^ 2) / 2 := by
            nlinarith [sq_nonneg (d.D x a - d.D x b)]
          have := hc a
          have := hc b
          have := hD0 a b
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ∑ y, d.mass y * d.D x y ^ 2 := by
          have h1 : ∑ a, ∑ b, d.mass a * d.mass b * d.D a b * (d.D x a ^ 2 / 2) =
              ∑ a, d.mass a * d.D x a ^ 2 / 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have e3 : ∑ b, d.mass a * d.mass b * d.D a b * (d.D x a ^ 2 / 2) =
                (d.mass a * d.D x a ^ 2 / 2) * ∑ b, d.mass b * d.D a b := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
            rw [e3, hmk a, mul_one]
          have h2 : ∑ a, ∑ b, d.mass a * d.mass b * d.D a b * (d.D x b ^ 2 / 2) =
              ∑ b, d.mass b * d.D x b ^ 2 / 2 := by
            rw [Finset.sum_comm, ← h1]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [hDsym a b]
            ring
          have h3 : ∑ a, ∑ b, d.mass a * d.mass b * d.D a b * ((d.D x a ^ 2 + d.D x b ^ 2) / 2) =
              (∑ a, ∑ b, d.mass a * d.mass b * d.D a b * (d.D x a ^ 2 / 2)) +
                ∑ a, ∑ b, d.mass a * d.mass b * d.D a b * (d.D x b ^ 2 / 2) := by
            simp only [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [h3, h1, h2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
  have hY0 : 0 ≤ Warm.colY d 2 (fun _ => 1) x := by
    rw [hcol]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hc y).le (sq_nonneg _)
  have hYB : Warm.colY d 2 (fun _ => 1) x ≤ B := hcol ▸ hJrow.trans hJB
  have hKT : Warm.colY d 2 (fun _ => 1) x + colI d 2 (fun _ => 1) x ≤ 2 * B := by
    rw [← hcol] at hI
    linarith
  have hbase := hbc l H0 N E γ M 0 0 ν U p (fun _ _ => 1) (fun _ => 0) (fun _ => B) x hRS hγ hN
    hM hbr hp hIB hPS (hJB.trans hBN) (fun _ => zero_le_one)
    (fun _ => hasDerivAt_const p.2 ((1 : ℝ) ^ (2 * 2))) (fun _ => by simp) hB
    (hasDerivAt_const p.2 B) hKT
  have hn := hbase.2
  rw [← hd] at hn
  set X := Warm.colY d 2 (fun _ => 1) x / B with hXdef
  have hX0 : 0 ≤ X := div_nonneg hY0 hB.le
  have hX1 : X ≤ 1 := (div_le_one hB).2 hYB
  set ε := d.J 0 / d.m with hεdef
  have hJ0 : 0 ≤ d.J 0 :=
    (Finset.sum_nonneg fun y _ => mul_nonneg (hc y).le (sq_nonneg _)).trans hJrow
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hε1 : ε ≤ 1 := (div_le_one hm).2 (hJB.trans hBN)
  obtain ⟨-, hv, -⟩ := hwi l (respHam' H0 p.1) E M d hherm hreal hβ hm hM hroot hG hIB hPS
  have hMix := (hmix l (respHam' H0 p.1) E d hherm hreal hβ hm hroot hG).2
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hD : colD d 2 (fun _ => 1) x B ≤ Cm * C₀ * ε ^ (1 / 6 : ℝ) * X ^ (1 / 4 : ℝ) := by
    have hne : Nonempty {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1} :=
      ⟨⟨Pi.single x 1, by simp [Pi.single_apply]⟩⟩
    have hsup : (⨆ θ : {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1},
        wNorm (2 * ((2 : ℕ) : ℝ)) d.mass (fun y => (((fun _ : Site l => (1 : ℝ)) y : ℝ) : ℂ) *
          (d.C *ᵥ fun z => (∑ j, (θ.val j : ℂ) * d.ξ j z) * colZ d x z) y)) ≤
        Cm * C₀ * ε ^ (1 / 6 : ℝ) * (Warm.colY d 2 (fun _ => 1) x) ^ (1 / 4 : ℝ) := by
      refine ciSup_le fun θ => ?_
      set g : Site l → ℂ := fun z => ∑ j, (θ.val j : ℂ) * d.ξ j z with hg
      have e : (fun y => (((1 : ℝ)) : ℂ) * (d.C *ᵥ fun z => g z * colZ d x z) y) =
          d.C *ᵥ fun z => g z * colZ d x z := by
        funext y
        rw [Complex.ofReal_one, one_mul]
      rw [e, show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num]
      have h1 := hMix (fun z => g z * colZ d x z)
      have h2 := rwt_holder hc g (colZ d x)
      have h3 : (∑ z, d.mass z * ‖g z‖ ^ 2) ^ (1 / 2 : ℝ) ≤ C₀ / Real.sqrt d.m := by
        have h4 := hv θ.val θ.property
        calc (∑ z, d.mass z * ‖g z‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (C₀ ^ 2 / d.m) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun z _ =>
                mul_nonneg (hc z).le (sq_nonneg _)) h4 (by norm_num)
          _ = C₀ / Real.sqrt d.m := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hC00.le]
      have h5 : ∑ z, ‖colZ d x z‖ ^ 4 / d.mass z = Warm.colY d 2 (fun _ => 1) x := by
        unfold Warm.colY
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [one_pow, mul_one, show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
          div_eq_inv_mul]
      rw [h5] at h2
      have hA : 0 ≤ Cm * Real.sqrt d.m * ε ^ (1 / 6 : ℝ) := by
        have := Real.rpow_nonneg hε0 (1 / 6 : ℝ)
        positivity
      refine h1.trans ?_
      calc Cm * Real.sqrt d.m * ε ^ (1 / 6 : ℝ) *
            wNorm (4 / 3) d.mass (fun z => g z * colZ d x z)
          ≤ Cm * Real.sqrt d.m * ε ^ (1 / 6 : ℝ) *
              (C₀ / Real.sqrt d.m * (Warm.colY d 2 (fun _ => 1) x) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3
              (Real.rpow_nonneg hY0 _))) hA
        _ = Cm * C₀ * ε ^ (1 / 6 : ℝ) * (Warm.colY d 2 (fun _ => 1) x) ^ (1 / 4 : ℝ) := by
            field_simp
    unfold colD
    refine (mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hB.le _)).trans (le_of_eq ?_)
    rw [hXdef, Real.div_rpow hY0 hB.le, show (1 / (2 * ((2 : ℕ) : ℝ))) = (1 / 4 : ℝ) by norm_num,
      Real.rpow_neg hB.le]
    ring
  have hsq : Real.sqrt (∑ y, ‖noiseCoef γ (fun p' =>
      ((Warm.colY (branchData' H0 N E γ ν p') 2 (fun _ => 1) x / B : ℝ) : ℂ)) p y‖ ^ 2) ≤
      (4 * Cm * C₀ + Cst) * ε ^ (1 / 6 : ℝ) := by
    refine hn.trans ?_
    have h1 : 2 * ((2 : ℕ) : ℝ) * X ^ (1 - 1 / (2 * ((2 : ℕ) : ℝ))) * colD d 2 (fun _ => 1) x B ≤
        4 * Cm * C₀ * ε ^ (1 / 6 : ℝ) := by
      rw [show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num,
        show (1 - 1 / (4 : ℝ)) = 3 / 4 by norm_num]
      have hXX : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
        rw [← Real.rpow_add_of_nonneg hX0 (by norm_num) (by norm_num),
          show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
      have h2 : 0 ≤ 4 * Cm * C₀ * ε ^ (1 / 6 : ℝ) := by
        have := Real.rpow_nonneg hε0 (1 / 6 : ℝ)
        positivity
      calc 4 * X ^ (3 / 4 : ℝ) * colD d 2 (fun _ => 1) x B
          ≤ 4 * X ^ (3 / 4 : ℝ) * (Cm * C₀ * ε ^ (1 / 6 : ℝ) * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num) (Real.rpow_nonneg hX0 _))
        _ = 4 * Cm * C₀ * ε ^ (1 / 6 : ℝ) * (X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 4 * Cm * C₀ * ε ^ (1 / 6 : ℝ) := by
            rw [hXX]
            exact mul_le_of_le_one_right h2 hX1
    have h3 : Cst * Real.sqrt (d.J 0 / N) ≤ Cst * ε ^ (1 / 6 : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ hCst.le
      change Real.sqrt ε ≤ ε ^ (1 / 6 : ℝ)
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by norm_num) (by norm_num)
    have h4 := add_le_add h1 h3
    refine h4.trans (le_of_eq (by ring))
  have hK0 : 0 ≤ (4 * Cm * C₀ + Cst) * ε ^ (1 / 6 : ℝ) := by
    have := Real.rpow_nonneg hε0 (1 / 6 : ℝ)
    positivity
  refine ((Real.sqrt_le_left hK0).1 hsq).trans (le_of_eq ?_)
  have e : (ε ^ (1 / 6 : ℝ)) ^ 2 = ε ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hε0]
    norm_num
  rw [mul_pow, e]
  rfl

/-! ### Borel row observables -/

/-- The entries of a power of a measurable matrix function are measurable. -/
private theorem rwt_meas_pow {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (hM : ∀ a b, Measurable fun q => M q a b) (t : ℕ) :
    ∀ a b, Measurable fun q => (M q ^ t) a b := by
  induction t with
  | zero =>
    intro a b
    simp only [pow_zero]
    exact measurable_const
  | succ t ih =>
    intro a b
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun c _ => (ih a c).mul (hM c b)

/-- The row observables are Borel. -/
private theorem rwt_obs_borel (𝔪 Bs 𝔟 : ℝ) (m : ℂ) (jstar : ℕ) :
    ∀ X ∈ rowObs' (l := l) 𝔪 Bs 𝔟 m jstar, stepTestProb_ObsBorel X := by
  intro X hX
  simp only [rowObs', List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hX
  rcases hX with ⟨t, -, rfl⟩ | rfl
  all_goals intro m₁ β₁ m₂ β₂
  all_goals
    set α := (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) ×
      (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))
    have hG : ∀ a b, Measurable fun q : α => q.2.1 a b := fun a b =>
      stp_meas_matrix.1 (measurable_fst.comp measurable_snd) a b
    have hy : ∀ a, Measurable fun q : α => (q.2.2 a).im := fun a =>
      Complex.measurable_im.comp ((measurable_pi_apply a).comp
        (measurable_snd.comp measurable_snd))
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [diagonal_apply]
    by_cases hab : a = b
    swap
    · simp only [hab, ↓reduceIte]
      exact measurable_const
    simp only [hab, ↓reduceIte]
  · have hQd : ∀ a b, Measurable fun q : α =>
        (⟨m₂, β₂, q.2.1, q.2.2⟩ : RespData l).Qd a b := fun a b => by
      simp only [RespData.Qd, Matrix.of_apply, RespData.y]
      exact (((hG a b).pow_const 2).const_mul _).mul
        (Complex.measurable_ofReal.comp ((hy b).div (hy a)))
    simp only [mulVec, dotProduct, mul_one]
    exact Finset.measurable_sum _ fun c _ => rwt_meas_pow hQd t b c
  · have hmass : ∀ a, Measurable fun q : α => (⟨m₂, β₂, q.2.1, q.2.2⟩ : RespData l).mass a :=
      fun a => by
      simp only [RespData.mass, RespData.h, RespData.y]
      exact ((hy a).pow_const 2).const_mul _
    have hcol : ∀ x z, Measurable fun q : α =>
        Stage.colY (⟨m₂, β₂, q.2.1, q.2.2⟩ : RespData l) x z := fun x z => by
      simp only [Stage.colY, RespData.C, Matrix.of_apply, RespData.y]
      refine Measurable.div ?_ ?_
      · exact (((Complex.measurable_ofReal.comp (hy z).sqrt).const_mul _).mul (hG z x)).mul
          (Complex.measurable_ofReal.comp (hy x).sqrt)
      · exact Complex.measurable_ofReal.comp ((hmass x).const_mul _).sqrt
    have hw : Measurable fun q : α => wNorm 4 (⟨m₂, β₂, q.2.1, q.2.2⟩ : RespData l).mass
        (Stage.colY (⟨m₂, β₂, q.2.1, q.2.2⟩ : RespData l) b) := by
      unfold wNorm
      refine Measurable.pow_const ?_ _
      exact Finset.measurable_sum _ fun z _ =>
        ((hmass z).pow_const _).mul ((hcol b z).norm.pow_const _)
    exact Complex.measurable_ofReal.comp ((hw.pow_const 4).div_const _)

/-! ### The row observables at a node -/

/-- `‖𝒮‖_{L²(c)}` does not change under a positive multiple of the masses. -/
private theorem rwt_invBound_scale {d d' : RespData l} {C₀ t : ℝ} (ht : 0 < t)
    (hQd : d'.Qd = d.Qd) (hmass : ∀ a, d'.mass a = t * d.mass a) (h : InvBound d C₀) :
    InvBound d' C₀ := by
  have hS : d'.S = d.S := by rw [RespData.S, RespData.S, hQd]
  refine ⟨hQd ▸ h.1, fun f => ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (h.2 f) ht.le
  have e : ∀ w : Site l → ℂ, ∑ a, d'.mass a * ‖w a‖ ^ 2 = t * ∑ a, d.mass a * ‖w a‖ ^ 2 := by
    intro w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hmass a, mul_assoc]
  rw [hS, e, e, show C₀ ^ 2 * (t * ∑ a, d.mass a * ‖f a‖ ^ 2) =
    t * (C₀ ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2) by ring]
  exact h2

/-- The row observables at a node of stage `j` where the node condition holds: each is the
diagonal of a function of the state on the step ball with derivative caps `κT^{10j_*+17}`,
`T = (C_d+16)V^{A+2}`, and the noise of its entries is at most `C_θ𝔟^{−d/36}`. -/
private theorem rwt_node (jstar : ℕ) {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) (Bs Ab B₀ : ℝ) (hBs : 0 < Bs) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) :
    ∃ κ Cθ : ℝ, 0 < κ ∧ 0 < Cθ ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 𝔟 ρ CP C ϑ : ℝ) (m : ℂ) (g : GridNodes n) (ι : Type)
      (c : StageCorr l (GridSpace (Site l) n Ωs) ι) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
      (j i : ℕ), StrictMono k → 2048 ≤ 𝔪 → 1 / 8 ≤ m.im → m.im ≤ 𝔪 → 1 < 𝔟 → k j ≤ i →
      i < k (j + 1) → stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i →
      𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 → C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2 →
      ‖m‖ + m.im + 2 / m.im ≤ (l : ℝ) ^ 2 → 0 ≤ gridTime g i →
      gridTime g i ≤ 60 * Real.log 𝔪 → (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ (l : ℝ) ^ 2 →
      (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → 𝔪 ≤ 𝔟 ^ Ab → 0 < ρ →
      ρ ≤ 1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) →
      ∀ X ∈ rowObs' (l := l) 𝔪 Bs 𝔟 m jstar,
        ∃ (U : Set ((Site l → ℝ) × ℝ)) (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ),
          IsOpen U ∧ (gridX g (1 / 𝔪) i ω, gridTime g i) ∈ U ∧
          (∀ Z, stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z = F (Z, gridTime g i)) ∧
          (∀ a b, branchStep_cap U (fun q => F q a b)
            (κ * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ (10 * jstar + 17))) ∧
          (∀ a b, a ≠ b → ∀ q, F q a b = 0) ∧
          (∀ a, ∑ y, ‖noiseCoef (1 / 𝔪) (fun q => F q a a)
            (gridX g (1 / 𝔪) i ω, gridTime g i) y‖ ^ 2 ≤ Cθ * 𝔟 ^ (-(dExp / 36))) := by
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  obtain ⟨Cj, hCj, hwa⟩ := wa_triangular_coeff'
  obtain ⟨K₁, hK₁, hfn⟩ := rwt_fourth_noise (4 / 3) (Ab * (2 * B₀ + 64)) (by norm_num) ha
  set Cθ : ℝ := (∑ t ∈ Finset.range (jstar + 2), Cj t ^ 2) + K₁ ^ 2 with hCθdef
  set κ : ℝ := 18874368 ^ (jstar + 1) + 8 * (3 * 10 ^ 12) / Bs with hκdef
  have hsum0 : 0 ≤ ∑ t ∈ Finset.range (jstar + 2), Cj t ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hCθ : 0 < Cθ := by positivity
  have hκ : 0 < κ := by positivity
  refine ⟨κ, Cθ, hκ, hCθ, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ CP C ϑ m g ι c k ω j i hk h𝔪 hY8 hYm h𝔟 hji hij hord hQ hδ hVm
    hs0 hs hβV hlB h𝔪b hρ hρle X hX
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hde : 0 < dExp := by norm_num [dExp]
  have hPS0 := stb_node_poly E 𝔪 𝔟 ρ CP Bs C ϑ Ab B₀ m g c k ω j i hk h𝔪 hY8 hYm h𝔟 hji hij
    hord hQ hδ hVm hs0 hs hlB h𝔪b hB₀
  obtain ⟨-, -, hIB0, -, hdat0⟩ := stepTestProb_node E 𝔪 𝔟 ρ CP Bs C ϑ ((l : ℝ) ^ 2) m g c k ω
    j i hk h𝔪0 hY h𝔟 hji hij hord hQ hδ hVm
  obtain ⟨hRS, hbrU, hpU, hdata, hloc, hPrim⟩ := stb_node hCd hA hbr E 𝔪 𝔟 ρ CP Bs C ϑ
    ((l : ℝ) ^ 2) m g c k ω j i hk h𝔪0 hY h𝔟 hji hij hord hQ hδ hVm le_rfl hβV hρ hρle
  set H0 := stageBase m.im c ω (j + 1) with hH0
  set ν₀ := (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0 with hν₀
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hνdef
  set U := stepTestBound_U ((l : ℝ) ^ 2) ρ (gridX g (1 / 𝔪) i ω, gridTime g i) with hUdef
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hpdef
  set V := (l : ℝ) ^ 2 with hVdef
  set T := (Cd + 16) * V ^ (A + 2) with hTdef
  set D : (Site l → ℝ) × ℝ → RespData l := fun q => baseData H0 E (1 / 𝔪) m.im q (ν q) with hDdef
  have hUo : IsOpen U := hPrim.isOpen
  have hT1 : 1 ≤ T := hPrim.one_le_T
  have hV1 : 1 ≤ V := hPrim.one_le
  have hVT : V ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans hPrim.sq_le
  have hdata' : stageData E 𝔪 𝔟 ρ m g c k ω i = D p := hdata
  have hfn' : ∀ (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) Z,
      stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z = X (D p) (D (Z, gridTime g i)) := fun X Z => by
    unfold stageObsFn
    rw [hdata', hloc]
    rfl
  -- the node condition
  obtain ⟨-, hO⟩ := hord
  obtain ⟨hνl, -, -, hQg, -, hJB, hBm, -⟩ := hO
  rw [hdata'] at hνl hQg hJB hBm
  set B := capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) with hBdef
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 hY
  have hBsB : Bs ≤ B := by
    have h1 : 0 ≤ 𝔪 / m.im * 𝔟 ^ (-(dExp / 10)) *
        Real.exp (-(gridTime g i - dExp * Real.log 𝔟) / 4) :=
      mul_nonneg (mul_nonneg hK0.le (Real.rpow_nonneg h𝔟0.le _)) (Real.exp_pos _).le
    have h2 : 0 ≤ capA (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) := by
      unfold capA
      exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hK0.le _)
        (Real.rpow_nonneg h𝔟0.le _)) (Real.exp_pos _).le) (Real.rpow_nonneg h𝔟0.le _)
    have h3 : 0 ≤ 𝔟 ^ (-bjExp) *
        capA (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) ^ 4 :=
      mul_nonneg (Real.rpow_nonneg h𝔟0.le _) (pow_nonneg h2 _)
    rw [hBdef]
    unfold capB
    linarith
  have hB0 : 0 < B := hBs.trans_le hBsB
  have hmD : (D p).m = 𝔪 / m.im := by
    change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
    field_simp
  have h12 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟.le (by linarith)
  have hBN : B ≤ 𝔪 / m.im := by
    refine hBm.trans ?_
    rw [hmD]
    exact mul_le_of_le_one_right hK0.le h12
  set ε := (D p).J 0 / (D p).m with hεdef
  have hJ0 : 0 ≤ (D p).J 0 := by
    have h0 : ∀ x, 0 ≤ (D p).mass x := fun x => by
      change 0 ≤ (baseData H0 E (1 / 𝔪) m.im p (ν p)).mass x
      rw [rwt_mass hγ hY]
      have : 0 ≤ remVar (1 / 𝔪) p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
      positivity
    refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_
    simp only [mul_zero, pow_zero, mul_one]
    exact mul_nonneg (h0 b) (sq_nonneg _)
  have hε0 : 0 ≤ ε := by
    rw [hεdef, hmD]
    exact div_nonneg hJ0 hK0.le
  have hε12 : ε ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [hεdef, hmD, div_le_iff₀ hK0]
    refine (hJB.trans hBm).trans (le_of_eq ?_)
    rw [hmD, mul_comm]
  have hε1 : ε ≤ 1 := hε12.trans h12
  have hy : ∀ x, 1 / 2 ≤ (D p).y x ∧ (D p).y x ≤ 3 / 2 := by
    intro x
    have h1 := (Complex.abs_im_le_norm ((D p).ν x - m / (m.im : ℂ))).trans
      ((hνl x).trans hδ)
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne'] at h1
    obtain ⟨h2, h3⟩ := abs_le.mp h1
    unfold RespData.y
    constructor <;> linarith
  have hQ4 : OpNormLe (analyticQ (D p).G (D p).β) (1 / 4) := fun v =>
    (hQg v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg h𝔟0.le _) hQ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hdiag : ∀ (v : (Site l → ℝ) × ℝ → Site l → ℂ) (a b : Site l), a ≠ b →
      ∀ q, (fun q => diagonal (v q)) q a b = 0 := fun v a b hab q => diagonal_apply_ne _ hab
  have hcapd : ∀ (v : (Site l → ℝ) × ℝ → Site l → ℂ),
      (∀ a, branchStep_cap U (fun q => v q a) (κ * T ^ (10 * jstar + 17))) →
      ∀ a b, branchStep_cap U (fun q => diagonal (v q) a b) (κ * T ^ (10 * jstar + 17)) := by
    intro v hv a b
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq]
      exact hv a
    · simp only [diagonal_apply_ne _ hab]
      exact be_cap_const (by rw [norm_zero]; positivity)
  have h36 : 𝔟 ^ (-(dExp / 18)) ≤ 𝔟 ^ (-(dExp / 36)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟.le (by linarith)
  simp only [rowObs', List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hX
  rcases hX with ⟨t, ht, rfl⟩ | rfl
  · refine ⟨U, fun q => diagonal ((D q).Qd ^ t *ᵥ fun _ => 1), hUo, hpU, fun Z => hfn' _ Z,
      hcapd _ fun a => ?_, hdiag _, fun a => ?_⟩
    · have h1 := rwt_cap_Qpow hPrim (rwt_cap_Qd hPrim) t a
      have h2 : branchStep_cap U (fun q => ((D q).Qd ^ t *ᵥ fun _ => (1 : ℂ)) a)
          ((8 * (Fintype.card (Site l) : ℝ) * (2359296 * T ^ 9)) ^ t) := by
        refine rwt_cap_congr hUo h1 fun q _ => ?_
        rw [hDdef]
        simp only [rwt_Qd_eq hY]
      refine be_cap_mono h2 ?_
      have h3 : 8 * (Fintype.card (Site l) : ℝ) * (2359296 * T ^ 9) ≤ 18874368 * T ^ 10 := by
        rw [stb_card, ← hVdef]
        have : V * T ^ 9 ≤ T * T ^ 9 := mul_le_mul_of_nonneg_right hVT (by positivity)
        nlinarith
      have h4 : (8 * (Fintype.card (Site l) : ℝ) * (2359296 * T ^ 9)) ^ t ≤
          (18874368 * T ^ 10) ^ t := pow_le_pow_left₀ (by positivity) h3 t
      refine h4.trans ?_
      rw [mul_pow, ← pow_mul]
      have h5 : (18874368 : ℝ) ^ t ≤ κ := by
        have h6 : (18874368 : ℝ) ^ t ≤ 18874368 ^ (jstar + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h7 : 0 ≤ 8 * (3 * 10 ^ 12) / Bs := by positivity
        linarith
      exact mul_le_mul h5 (pow_le_pow_right₀ hT1 (by omega)) (by positivity) hκ.le
    · rcases Nat.eq_zero_or_pos t with rfl | ht0
      · have e : (fun q => diagonal ((D q).Qd ^ 0 *ᵥ fun _ => (1 : ℂ)) a a) = fun _ => 1 := by
          funext q
          simp
        rw [e]
        have h0 : ∀ y, noiseCoef (1 / 𝔪) (fun _ => (1 : ℂ)) p y = 0 := fun y => by
          simp [noiseCoef]
        simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        have := Real.rpow_nonneg h𝔟0.le (-(dExp / 36))
        positivity
      · have hw := (hwa l H0 E (1 / 𝔪) m.im ν U p hRS hγ hY hUo hbrU.2.1 hbrU.2.2 hpU hQ4 hy
          hε1 t ht0).2 a
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => by rfl)) (hw.trans ?_)
        have h1 : (ε ^ (1 / 3 : ℝ)) ^ 2 ≤ 𝔟 ^ (-(dExp / 18)) := by
          rw [← Real.rpow_mul_natCast hε0]
          refine (Real.rpow_le_rpow hε0 hε12 (by norm_num)).trans (le_of_eq ?_)
          rw [← Real.rpow_mul h𝔟0.le]
          congr 1
          push_cast
          ring
        rw [mul_pow]
        refine mul_le_mul ?_ (h1.trans h36) (sq_nonneg _) hCθ.le
        have h2 := Finset.single_le_sum (f := fun t => Cj t ^ 2) (fun t _ => sq_nonneg _)
          (Finset.mem_range.2 ht)
        have h3 := sq_nonneg K₁
        rw [hCθdef]
        linarith
  · have hlog : Real.log (m.im ^ 2 / (𝔪 * (D p).β)) = gridTime g i := by
      have e : (D p).β = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) := rfl
      have e2 : m.im ^ 2 / (𝔪 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i))) =
          Real.exp (gridTime g i) := by
        rw [remVar, Real.exp_neg]
        field_simp
      rw [e, e2, Real.log_exp]
    set w4 : (Site l → ℝ) × ℝ → Site l → ℝ := fun q x =>
      wNorm 4 (D q).mass (Stage.colY (D q) x) ^ 4 with hw4
    refine ⟨U, fun q => diagonal fun x => ((w4 q x / B : ℝ) : ℂ), hUo, hpU, fun Z => ?_,
      hcapd _ fun a => ?_, hdiag _, fun a => ?_⟩
    · rw [hfn']
      simp only [hlog, ← hBdef, hw4]
    · have h1 := rwt_cap_fourth hPrim (Y := m.im) hγ hY
        (by
          have e : (1 / 𝔪 * m.im)⁻¹ = 𝔪 / m.im := by field_simp
          rw [e]
          have h2 : 𝔪 / m.im ≤ ‖m‖ + m.im + 2 / m.im ∨ True := Or.inr trivial
          have h3 : 𝔪 ≤ V := by
            have h4 : 𝔪 ≤ 1 / remVar (1 / 𝔪) (gridTime g i) := by
              rw [remVar, one_div, mul_inv, one_div, inv_inv, Real.exp_neg, inv_inv]
              exact le_mul_of_one_le_right h𝔪0.le (Real.one_le_exp hs0)
            rw [one_div] at h4
            exact h4.trans hβV
          have h5 : 𝔪 / m.im ≤ 8 * V := by
            rw [div_le_iff₀ hY]
            nlinarith
          have h6 : 8 ≤ V := by linarith
          calc 𝔪 / m.im ≤ 8 * V := h5
            _ ≤ V * V := mul_le_mul_of_nonneg_right h6 (by linarith)
            _ = V ^ 2 := (sq V).symm)
        (by rw [stb_card, ← hVdef]) a
      have h2 : branchStep_cap U (fun _ : (Site l → ℝ) × ℝ => ((B⁻¹ : ℝ) : ℂ)) (1 / Bs) := by
        refine be_cap_const ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hB0.le), one_div]
        exact inv_anti₀ hBs hBsB
      have h3 := be_cap_mul hUo h2 h1
      have h4 : branchStep_cap U (fun q => ((w4 q a / B : ℝ) : ℂ))
          (8 * (1 / Bs) * (3 * 10 ^ 12 * T ^ 17)) := by
        refine rwt_cap_congr hUo h3 fun q _ => ?_
        rw [hw4, hDdef]
        push_cast
        ring
      refine be_cap_mono h4 ?_
      have h5 : 8 * (3 * 10 ^ 12) / Bs ≤ κ := by
        have : (0 : ℝ) ≤ 18874368 ^ (jstar + 1) := by positivity
        linarith
      calc 8 * (1 / Bs) * (3 * 10 ^ 12 * T ^ 17) = 8 * (3 * 10 ^ 12) / Bs * T ^ 17 := by ring
        _ ≤ κ * T ^ (10 * jstar + 17) :=
            mul_le_mul h5 (pow_le_pow_right₀ hT1 (by omega)) (by positivity) hκ.le
    · set N : ℝ := 1 / (1 / 𝔪 * m.im) with hNdef
      have hN : N = 𝔪 / m.im := by
        rw [hNdef]
        field_simp
      have hN0 : 0 < N := hN ▸ hK0
      set d2 := branchData' H0 N E (1 / 𝔪) ν p with hd2
      obtain ⟨hm2, hmass2, hC2, hQd2⟩ :=
        rwt_data (H0 := H0) (E := E) (ν := ν) hγ hY p
      have hDν : D p = baseData H0 E (1 / 𝔪) m.im p ν₀ := hdata'.symm.trans hdat0
      obtain ⟨-, hmass3, -, hQd3⟩ :=
        rwt_data (H0 := H0) (E := E) (ν := fun _ => ν₀) hγ hY p
      have hIB : InvBound d2 (4 / 3) := by
        refine rwt_invBound_scale hY ?_ ?_ hIB0
        · exact (hQd2.symm.trans (congrArg RespData.Qd hDν)).trans hQd3
        · intro a
          have h1 : d2.mass a = (branchData' H0 N E (1 / 𝔪) (fun _ => ν₀) p).mass a :=
            ((hmass2 a).symm.trans (congrArg (fun d => d.mass a) hDν)).trans (hmass3 a)
          rw [h1]
          simp only [RespData.mass, RespData.h, RespData.y, branchData', hNdef]
          field_simp
      have hJ2 : d2.J 0 = (D p).J 0 := by
        have e1 : d2.m = (D p).m := hm2.symm
        have e2 : d2.mass = (D p).mass := funext fun a => (hmass2 a).symm
        have e3 : d2.C = (D p).C := hC2.symm
        simp only [RespData.J, RespData.D, mul_zero, pow_zero, mul_one, e1, e2, e3]
      have hPS : PolySize d2 𝔟 (Ab * (2 * B₀ + 64)) := by
        rw [hdata'] at hPS0
        obtain ⟨h1, h2, h3, h4⟩ := hPS0
        have e1 : d2.m = (D p).m := hm2.symm
        have e2 : ∀ a, d2.mass a = (D p).mass a := fun a => (hmass2 a).symm
        exact ⟨h1, fun x => by rw [e2]; exact h2 x, e1 ▸ h3, e1 ▸ h4⟩
      have hgap : AnalyticGap (analyticQ d2.G d2.β) (1 / 4) := by
        have e : analyticQ d2.G d2.β = analyticQ (D p).G (D p).β := by
          have hY' : (m.im : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
          ext a b
          simp only [hd2, hDdef, analyticQ, branchData', baseData, Matrix.of_apply,
            Matrix.smul_apply, smul_eq_mul]
          push_cast
          field_simp
        rw [e]
        exact hQ4
      have h := hfn l H0 N E (1 / 𝔪) 𝔟 B (1 / 4) ν U p a hRS hγ hN0 h𝔟 hbrU hpU hIB hPS
        (by norm_num) (by norm_num) hgap hB0 (hJ2 ▸ hJB) (hN ▸ hBN)
      have e : (fun q => diagonal (fun x => ((w4 q x / B : ℝ) : ℂ)) a a) = fun q =>
          ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) a / B : ℝ) : ℂ) := by
        funext q
        rw [diagonal_apply_eq, hw4, hDdef]
        simp only [rwt_w4_colY hγ hY, ← hNdef]
      rw [e]
      refine h.trans ?_
      rw [← hd2, hJ2, hN, ← hmD, ← hεdef]
      have h1 : ε ^ (1 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 36)) := by
        refine (Real.rpow_le_rpow hε0 hε12 (by norm_num)).trans (le_of_eq ?_)
        rw [← Real.rpow_mul h𝔟0.le]
        congr 1
        ring
      refine mul_le_mul ?_ h1 (Real.rpow_nonneg hε0 _) hCθ.le
      rw [hCθdef]
      linarith

/-! ### The rates -/

/-- The primitive rate of the `N_r` row observables:
`N_r·2V·e^{−tol²/(8θ·2L₀)} ≤ 𝔪^{−D_*}/12` when the logarithm is beaten by the power of `𝔟`. -/
private theorem rwt_rate_prim {𝔪 𝔟 DS B₀ Cθ L₀ V Nr : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔟 : 0 < 𝔟)
    (hCθ : 0 < Cθ) (hL : 0 < L₀) (hNr : 0 < Nr) (hV : V ≤ 𝔪 ^ (2 * B₀ + 2))
    (hlog : Real.log (24 * Nr) + (2 * B₀ + 2 + DS) * Real.log 𝔪 ≤
      𝔟 ^ (dExp * 4 / 225) / (16 * Cθ * L₀)) :
    Nr * (2 * V * Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 /
      (8 * (Cθ * 𝔟 ^ (-(dExp / 36)) * (2 * L₀))))) ≤ 𝔪 ^ (-DS) / 12 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  set y := 𝔟 ^ (dExp * 4 / 225) / (16 * Cθ * L₀) with hy
  have e : -(𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (Cθ * 𝔟 ^ (-(dExp / 36)) * (2 * L₀))) = -y := by
    have h1 : (𝔟 ^ (-(dExp / 200))) ^ 2 = 𝔟 ^ (dExp * 4 / 225) * 𝔟 ^ (-(dExp / 36)) := by
      rw [← Real.rpow_mul_natCast h𝔟.le, ← Real.rpow_add h𝔟]
      congr 1
      push_cast
      ring
    have h2 : 𝔟 ^ (-(dExp / 36)) ≠ 0 := (Real.rpow_pos_of_pos h𝔟 _).ne'
    rw [h1, hy]
    field_simp
    ring
  rw [e]
  have h24 : 0 < 24 * Nr := by positivity
  have h1 : Real.exp (-y) ≤ (24 * Nr)⁻¹ * 𝔪 ^ (-(2 * B₀ + 2 + DS)) := by
    have h2 : (24 * Nr)⁻¹ * 𝔪 ^ (-(2 * B₀ + 2 + DS)) =
        Real.exp (-(Real.log (24 * Nr) + (2 * B₀ + 2 + DS) * Real.log 𝔪)) := by
      rw [Real.rpow_def_of_pos h𝔪0, show -(Real.log (24 * Nr) + (2 * B₀ + 2 + DS) * Real.log 𝔪) =
        -Real.log (24 * Nr) + Real.log 𝔪 * (-(2 * B₀ + 2 + DS)) by ring, Real.exp_add,
        Real.exp_neg, Real.exp_log h24]
    rw [h2]
    exact Real.exp_le_exp.2 (neg_le_neg hlog)
  have h3 : 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(2 * B₀ + 2 + DS)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪0]
    congr 1
    ring
  have hP : 0 ≤ 𝔪 ^ (-(2 * B₀ + 2 + DS)) := Real.rpow_nonneg h𝔪0.le _
  calc Nr * (2 * V * Real.exp (-y))
      ≤ Nr * (2 * 𝔪 ^ (2 * B₀ + 2) * ((24 * Nr)⁻¹ * 𝔪 ^ (-(2 * B₀ + 2 + DS)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h1 (Real.exp_pos _).le
          (mul_nonneg zero_le_two (Real.rpow_nonneg h𝔪0.le _))) hNr.le
    _ = (𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(2 * B₀ + 2 + DS))) / 12 := by
        field_simp
        ring
    _ = 𝔪 ^ (-DS) / 12 := by rw [h3]

/-- The chaos rate: `W·(mesh/𝔪²)·V^{12}·V^e ≤ 𝔪^{−D_*}/12` when `12W ≤ 𝔪`, `V ≥ 𝔪`,
`mesh ≤ V^{−A_g}` and `A_g ≥ e + 13 + D_*`. -/
private theorem rwt_rate_chaos {n : ℕ} (g : GridNodes n) {𝔪 DS Ag e V W : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hDS : 0 ≤ DS) (hW : 12 * W ≤ 𝔪) (hV : 𝔪 ≤ V)
    (hmesh : g.mesh ≤ V ^ (-Ag)) (hAg : e + 13 + DS ≤ Ag) :
    W * (g.mesh / 𝔪 ^ 2) * V ^ 12 * V ^ e ≤ 𝔪 ^ (-DS) / 12 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV1 : 1 ≤ V := h𝔪.trans hV
  have hV0 : 0 < V := by linarith
  have h1 : g.mesh * V ^ 12 * V ^ e ≤ V ^ (-DS) := by
    have h2 : V ^ (-Ag) * V ^ 12 * V ^ e = V ^ (-Ag + 12 + e) := by
      rw [← Real.rpow_natCast V 12, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      norm_num
    calc g.mesh * V ^ 12 * V ^ e ≤ V ^ (-Ag) * V ^ 12 * V ^ e := by
          have h3 : 0 ≤ V ^ e := Real.rpow_nonneg hV0.le _
          gcongr
      _ = V ^ (-Ag + 12 + e) := h2
      _ ≤ V ^ (-DS) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have h4 : V ^ (-DS) ≤ 𝔪 ^ (-DS) := Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith)
  have h5 : W / 𝔪 ^ 2 ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hD : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  calc W * (g.mesh / 𝔪 ^ 2) * V ^ 12 * V ^ e = W / 𝔪 ^ 2 * (g.mesh * V ^ 12 * V ^ e) := by ring
    _ ≤ 1 / 12 * 𝔪 ^ (-DS) := by
        refine mul_le_mul h5 (h1.trans h4) ?_ (by norm_num)
        have : 0 ≤ g.mesh :=
          (sub_nonneg.2 (stb_time_mono g (Nat.le_succ 0))).trans (stb_step_le_mesh g 0)
        have h6 : 0 ≤ V ^ e := Real.rpow_nonneg hV0.le _
        positivity
    _ = 𝔪 ^ (-DS) / 12 := by ring

/-! ### The row tests -/

set_option maxHeartbeats 1000000 in
-- the node data, the three failure bounds and the rates share one context
/-- The row test piece holds for every symmetric adapted correction sequence. -/
theorem rowTests_probE (aE cg Cg : ℝ) : RowTestsStmtE aE cg Cg := by
  intro haE _ _ CP Bs _ hBs B₀ DS Ab aρ hB₀ hDS hAb haρ jstar C ϑ hC hϑ L₀ hL₀
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have hB00 : 0 ≤ B₀ := by linarith
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨κ, Cθ, hκ, hCθ, hnode⟩ := rwt_node jstar hCd hA hbr Bs Ab B₀ hBs hAb hB00
  obtain ⟨𝔪₁, h𝔪₁, hfr⟩ := stb_frame aE haE B₀ Ab aρ C ϑ hAb haρ hC hϑ
  have hdE : 0 < dExp := by norm_num [dExp]
  set Nr : ℝ := jstar + 3 with hNr
  have hNr0 : 0 < Nr := by positivity
  have hNr1 : 1 ≤ 24 * Nr := by
    have : (0 : ℝ) ≤ jstar := Nat.cast_nonneg _
    linarith
  obtain ⟨𝔪p, h𝔪p, hlog⟩ := stb_log_large (K0 := Real.log (24 * Nr))
    (K1 := 2 * B₀ + 2 + DS) (K2 := 16 * Cθ * L₀) (e := dExp * 4 / 225 / Ab)
    (Real.log_nonneg hNr1) (by linarith) (by positivity) (by positivity)
  set Mx : ℕ := 10 * jstar + 17 with hMx
  set W : ℝ := 8 * Nr * κ ^ 2 * (Cd + 16) ^ (2 * Mx) with hW
  set C12 : ℝ := Nat.factorial 12 * 2 ^ 12 with hC12
  refine ⟨2 * (A + 2) * Mx + 13 + DS, max (max 𝔪₁ 𝔪p) (max (24 * C12) (12 * W)), ?_⟩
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
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hρ : 0 < ((l : ℝ) ^ 2) ^ (-aρ) := Real.rpow_pos_of_pos (by positivity) _
  have hst := fun j (hj : j < N) => stb_stage g hdiv hj h𝔟.le h𝔪1 hV64
  refine ⟨rwt_causal E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k hdiv.1, fun ℰ hs hme => ?_⟩
  have hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).Φ j ω i) :=
    fun j _ => hme j
  have hV' : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).V j ω i) :=
    fun _ _ => measurable_const
  have hE1 : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hT : ∀ j, rowTestsE E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k ℰ j =
      rowTests' E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k (oneCell ℰ) j := fun j => by
    rw [rowTests_eq_E, hE1]
  simp only [hT]
  set c := oneCell ℰ with hcdef
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  set OK := stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k with hOKdef
  set obs := rowObs' (l := l) 𝔪 Bs 𝔟 m jstar with hobsdef
  set K : ℝ := κ * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ Mx with hKdef
  have hobs : ∀ X ∈ obs, stepTestProb_ObsBorel X := rwt_obs_borel 𝔪 Bs 𝔟 m jstar
  have hOKm : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    stepTestProb_stageOrd_measurable E 𝔪 𝔟 ρ CP Bs C ϑ m g c k hdiv.1.monotone hΦ hV' i
  have hnd : ∀ j < N, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ X ∈ obs,
      ∃ (U : Set ((Site l → ℝ) × ℝ)) (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ),
        IsOpen U ∧ (gridX g (1 / 𝔪) i ω, gridTime g i) ∈ U ∧
        (∀ Z, stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z = F (Z, gridTime g i)) ∧
        (∀ a b, branchStep_cap U (fun q => F q a b) K) ∧
        (∀ a b, a ≠ b → ∀ q, F q a b = 0) ∧
        (∀ a, ∑ y, ‖noiseCoef (1 / 𝔪) (fun q => F q a a)
          (gridX g (1 / 𝔪) i ω, gridTime g i) y‖ ^ 2 ≤ Cθ * 𝔟 ^ (-(dExp / 36))) := by
    intro j hj ω i h1 h2 X hX
    have hlt : i - k j < stageStop (OK ω) k j := by omega
    have hord := stepTestProb_stop_ok (OK ω) k j hlt
    rw [Nat.add_sub_cancel' h1] at hord
    have hij : i < k (j + 1) := by
      have := stepTestProb_stop_le (OK ω) k j
      have := hdiv.1 (Nat.lt_add_one j)
      omega
    obtain ⟨hs0, hs60, hβV⟩ := (hst j hj).1 i h1 hij
    exact hnode l n Ωs E 𝔪 𝔟 ρ CP C ϑ m g Unit c k ω j i hdiv.1 h𝔪2 hY8 hYm h𝔟 h1 hij hord hQ
      hδ hVm hs0 hs60 hβV hlB h𝔪b hρ hρle X hX
  have hd : ∀ j < N, ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j →
      ∀ a b : Site l, DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) ∧ ContDiffAt ℝ 2
          (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b) (gridX g (1 / 𝔪) i ω) := by
    intro j hj X hX ω i h1 h2 a b
    obtain ⟨U, F, hUo, hpU, hF, hcap, -, -⟩ := hnd j hj ω i h1 h2 X hX
    have h3 : ContDiffAt ℝ 3 (fun q => F q a b) (gridX g (1 / 𝔪) i ω, gridTime g i) :=
      (hcap a b).2.1.contDiffAt (hUo.mem_nhds hpU)
    have h4 : ContDiffAt ℝ 3 (fun Z : Site l → ℝ => (Z, gridTime g i)) (gridX g (1 / 𝔪) i ω) :=
      contDiffAt_id.prodMk contDiffAt_const
    have h5 : ContDiffAt ℝ 3 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := by
      have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b) =
          (fun q => F q a b) ∘ fun Z => (Z, gridTime g i) := by
        funext Z
        rw [hF Z]
        rfl
      rw [e]
      exact h3.comp (gridX g (1 / 𝔪) i ω) h4
    exact ⟨h5.differentiableAt (by norm_num), h5.of_le (by norm_num)⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g c k hdiv.1 hΦ hV' hY.ne' OK obs obs
      _ _ j (fun i hi => gridPast_mono hi.le _ (hOKm i)) hobs hobs
      (fun X hX ω i h1 h2 a b => (hd j hj X hX ω i h1 h2 a b).1)
      (fun X hX ω i h1 h2 a b => (hd j hj X hX ω i h1 h2 a b).2)
  set θ : ℝ := Cθ * 𝔟 ^ (-(dExp / 36)) with hθdef
  have hθ : 0 < θ := mul_pos hCθ (Real.rpow_pos_of_pos h𝔟0 _)
  have hbrk : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
    intro X hX ω i h1 h2 w
    obtain ⟨U, F, -, -, hF, -, hoff, hnoise⟩ := hnd j hj ω i h1 h2 X hX
    set D1 : Site l → Site l → ℂ := fun y a =>
      fderiv ℝ (fun Z => F (Z, gridTime g i) a a) (gridX g (1 / 𝔪) i ω) (Pi.single y 1) with hD1
    have hDd : ∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y = diagonal (D1 y) := by
      intro y
      ext a b
      have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b) =
          fun Z => F (Z, gridTime g i) a b := by
        funext Z
        rw [hF Z]
      simp only [stepTestBound_D, Matrix.of_apply, e]
      by_cases hab : a = b
      · subst hab
        rw [diagonal_apply_eq]
      · rw [diagonal_apply_ne _ hab]
        have e0 : (fun Z => F (Z, gridTime g i) a b) = fun _ => 0 := by
          funext Z
          exact hoff a b hab _
        rw [e0]
        simp
    have hv := (stb_stepVar g (one_div_pos.2 h𝔪0).le i).2
    have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    have hβ0 : 0 ≤ remVar (1 / 𝔪) (gridTime g i) :=
      mul_nonneg (one_div_pos.2 h𝔪0).le (Real.exp_pos _).le
    have hD : ∀ a, remVar (1 / 𝔪) (gridTime g i) * ∑ y, ‖D1 y a‖ ^ 2 ≤ θ := by
      intro a
      refine le_trans (le_of_eq ?_) (hnoise a)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [noiseCoef, hD1]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hβ0]
    refine ⟨?_, ?_⟩
    · simp only [hDd]
      exact stb_diagBracket D1 hv hΔ hD w
    · simp only [hDd, diagonal_conjTranspose]
      refine stb_diagBracket (fun y => star (D1 y)) hv hΔ (fun a => ?_) w
      simp only [Pi.star_apply, norm_star]
      exact hD a
  have hhess : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j →
      ∀ a a' y y' : Site l,
        ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a' y y'‖ ≤
          K := by
    intro X hX ω i h1 h2 a a' y y'
    obtain ⟨U, F, hUo, hpU, hF, hcap, -, -⟩ := hnd j hj ω i h1 h2 X hX
    have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a') =
        fun Z => F (Z, gridTime g i) a a' := by
      funext Z
      rw [hF Z]
    simp only [stageHess, Matrix.of_apply, e]
    exact (stb_quad_le hUo (hcap a a').2.1 hpU y y').trans ((hcap a a').2.2 _ hpU 2 (by norm_num))
  have hF := stb_stageFail P E 𝔪 𝔟 ρ m g c k hdiv.1 hΦ hV' hY.ne' h𝔪0 OK hOKm obs obs hobs
    hobs (tol := 𝔟 ^ (-(dExp / 200))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) (θ := θ)
    (T := 2 * L₀) (K := K) (M := 1 / 𝔪 * g.mesh) j (Real.rpow_pos_of_pos h𝔟0 _)
    (Real.rpow_pos_of_pos (by positivity) _) hθ (by linarith) (hst j hj).2
    (fun i => stb_stepVar_mesh g (one_div_pos.2 h𝔪0).le i)
    (fun X hX ω i h1 h2 a b => (hd j hj X hX ω i h1 h2 a b).1)
    (fun X hX ω i h1 h2 a b => (hd j hj X hX ω i h1 h2 a b).2) hbrk hhess
  refine stb_jfb_le ?_ hF
  have hlen : (obs.length : ℝ) = Nr := by
    rw [hobsdef, hNr]
    simp only [rowObs', List.length_append, List.length_map, List.length_range,
      List.length_singleton]
    push_cast
    ring
  have hdraw := stb_rate_draw g h𝔪1
    (hsq _ (((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪)) hV𝔪 hmesh
    (by
      have : 0 ≤ 2 * (A + 2) * (Mx : ℝ) := by positivity
      linarith) hDS.le (k j) (k (j + 1))
  have hbe : 𝔪 ^ (dExp * 4 / 225 / Ab) ≤ 𝔟 ^ (dExp * 4 / 225) := by
    calc 𝔪 ^ (dExp * 4 / 225 / Ab) = (𝔪 ^ (1 / Ab)) ^ (dExp * 4 / 225) := by
          rw [← Real.rpow_mul h𝔪0.le]
          congr 1
          ring
      _ ≤ 𝔟 ^ (dExp * 4 / 225) := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hb1
          (by positivity)
  have hprim := rwt_rate_prim (V := (l : ℝ) ^ 2) h𝔪1 h𝔟0 hCθ (by linarith : 0 < L₀) hNr0
    (stb_l2_le h𝔪0 hlB)
    ((hlog 𝔪 (((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪)).trans
      (div_le_div_of_nonneg_right hbe (by positivity)))
  have hchaos := rwt_rate_chaos g (e := 2 * (A + 2) * Mx) (V := (l : ℝ) ^ 2) h𝔪1 hDS.le
    (((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪) hV𝔪 hmesh le_rfl
  rw [hlen, stb_card]
  rw [stb_card] at hdraw
  have hχ : ((l : ℝ) ^ 2) ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * ((l : ℝ) ^ 2) ^ 2 * K ^ 2) /
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2) * Nr =
      W * (g.mesh / 𝔪 ^ 2) * ((l : ℝ) ^ 2) ^ 12 *
        ((l : ℝ) ^ 2) ^ (2 * (A + 2) * (Mx : ℝ)) := by
    have hV0 : 0 < (l : ℝ) ^ 2 := by positivity
    have e1 : (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2 = (((l : ℝ) ^ 2) ^ 8)⁻¹ := by
      rw [Real.rpow_neg hV0.le, inv_pow,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    have e2 : ((((l : ℝ) ^ 2) ^ (A + 2)) ^ Mx) ^ 2 =
        ((l : ℝ) ^ 2) ^ (2 * (A + 2) * (Mx : ℝ)) := by
      rw [← Real.rpow_mul_natCast hV0.le, ← Real.rpow_mul_natCast hV0.le]
      congr 1
      push_cast
      ring
    have e3 : K ^ 2 = κ ^ 2 * (Cd + 16) ^ (2 * Mx) *
        ((l : ℝ) ^ 2) ^ (2 * (A + 2) * (Mx : ℝ)) := by
      rw [hKdef, mul_pow, mul_pow, mul_pow, e2, ← pow_mul (Cd + 16), mul_comm Mx 2]
      ring
    rw [e1, e3, hW]
    field_simp
  have hsum : Nr * (((l : ℝ) ^ 2) ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) *
      ((l : ℝ) ^ 2) ^ 2 * K ^ 2) / (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-DS) / 12 := by
    rw [mul_comm Nr, hχ]
    exact hchaos
  have hθe : θ * (2 * L₀) = Cθ * 𝔟 ^ (-(dExp / 36)) * (2 * L₀) := rfl
  rw [hθe]
  linarith

end Anderson2D.Stage
