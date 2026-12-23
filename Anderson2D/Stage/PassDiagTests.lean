module

public import Anderson2D.Stage.PassDiagData

/-!
# The tests of the passive observable along a stage

The stop, the observables and the stage tests of §14.2 of Proposition 8 [wa:prop]: the node
condition of the stop, the observables `log(p_{λ,x} + .01)` at the dyadic shifts `v = 2^e`, and the
tests of their primitives and of their second-order sums over every stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-! ### The stop and the observables -/

/-- The node condition of the stop of §14.2 at the node `i` of the `ℰ`-process: the root exists,
the scalar part of (14.2) [wa:ordinary] holds with `B = 𝔪_c 𝔟^{−d/12}`, and `p_{k,x} ≤ C_p` at
the integer widths. -/
def passDiagTests_stop (E 𝔪 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  (stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).isSome ∧
    passDiagData_OK d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
      (1 / (1 / 𝔪 * m.im) * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i)

/-- The least dyadic exponent `−⌈124 log 𝔪⌉` of the shifts, so that `2^{e₀} ≤ 𝔪^{−62}`. -/
def passDiagTests_low (𝔪 : ℝ) : ℤ := -⌈124 * Real.log 𝔪⌉

/-- The observables `log(p_{λ,x} + .01)` of §14.2 at the shifts `v = 2^e`, `e₀ ≤ e ≤ 0`, read at
the local state. -/
def passDiagTests_list (l : ℕ) [NeZero l] (e₀ : ℤ) :
    List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  (Finset.Icc e₀ 0).toList.map fun e _ d => passDiagCaps_obs ((2 : ℝ) ^ e) d

omit n Ωs in
/-- The number of shifts. -/
theorem passDiagTests_list_length (e₀ : ℤ) : (passDiagTests_list l e₀).length = (1 - e₀).toNat := by
  simp [passDiagTests_list]

omit n Ωs in
/-- Every observable of the list is `passDiagCaps_obs` at a shift `2^e`, `e₀ ≤ e ≤ 0`. -/
theorem passDiagTests_list_mem {e₀ : ℤ} {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : X ∈ passDiagTests_list l e₀) :
    ∃ e : ℤ, e₀ ≤ e ∧ e ≤ 0 ∧ X = fun _ d => passDiagCaps_obs ((2 : ℝ) ^ e) d := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hX
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_toList.1 he)
  exact ⟨e, h1, h2, rfl⟩

omit n Ωs in
/-- The observable at the shift `2^e`, `e₀ ≤ e ≤ 0`, is in the list. -/
theorem passDiagTests_list_mem_of {e₀ e : ℤ} (h1 : e₀ ≤ e) (h2 : e ≤ 0) :
    (fun (_ : RespData l) d => passDiagCaps_obs ((2 : ℝ) ^ e) d) ∈ passDiagTests_list l e₀ :=
  List.mem_map.2 ⟨e, Finset.mem_toList.2 (Finset.mem_Icc.2 ⟨h1, h2⟩), rfl⟩

/-- Inverses of measurable complex matrices are measurable. -/
private theorem pt_minv {α : Type*} {mα : MeasurableSpace α}
    {A : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) : Measurable fun x => (A x)⁻¹ := by
  have e : (fun x => (A x)⁻¹) = fun x => ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have h1 : Measurable fun x => ((A x).det)⁻¹ :=
    (continuous_id.matrix_det.measurable.comp hA).inv
  have h2 : Measurable fun x => (A x).adjugate :=
    (continuous_id.matrix_adjugate.measurable.comp hA)
  exact (continuous_fst.smul continuous_snd).measurable.comp (h1.prodMk h2)

omit n Ωs in
/-- The observables are Borel in the two states. -/
theorem passDiagTests_list_borel (e₀ : ℤ) :
    ∀ X ∈ passDiagTests_list l e₀, stepTestProb_ObsBorel X := by
  intro X hX
  obtain ⟨e, -, -, rfl⟩ := passDiagTests_list_mem hX
  refine stepTestProb_obsBorel_local (X := passDiagCaps_obs ((2 : ℝ) ^ e)) fun mm β => ?_
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  have hG : Measurable fun q => (d q).G := measurable_fst
  have hν : Measurable fun q => (d q).ν := measurable_snd
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hW : ∀ v : ℝ, Measurable fun q => wideG (d q) v := fun v => by
    unfold wideG
    refine pt_minv (stp_meas_matrix.2 fun a b => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (stp_meas_matrix.1 (pt_minv hG) a b).sub (Measurable.const_mul ?_ _)
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq]
      exact Complex.measurable_ofReal.comp (hy a)
    · simp only [diagonal_apply_ne _ hab]
      exact measurable_const
  change Measurable fun q => passDiagCaps_obs ((2 : ℝ) ^ e) (d q)
  refine stp_meas_matrix.2 fun a b => ?_
  simp only [passDiagCaps_obs]
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq]
    have h1 : ∀ v : ℝ, Measurable fun q => (wideG (d q) v a a).im := fun v =>
      Complex.measurable_im.comp (stp_meas_matrix.1 (hW v) a a)
    exact Complex.measurable_ofReal.comp
      ((Real.measurable_log.comp ((h1 _).add ((h1 0).const_mul _))).sub
        (Real.measurable_log.comp (h1 0)))
  · simp only [diagonal_apply_ne _ hab]
    exact measurable_const

/-! ### Causality -/

/-- The last join of a node of stage `j` is `j`. -/
private theorem pt_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem pt_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem pt_post_congr (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν := by
  have hB := pt_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 m g ℰ k ω j ν = stagePreOfE E 𝔪 m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem pt_preRoot_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [pt_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      pt_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the base, the roots and the states of the `ℰ`-process read the corrections at
joins `≤ j` only. -/
private theorem pt_node_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
  have hB := pt_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := pt_preRoot_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν :=
    fun ν => pt_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := pt_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem pt_stageTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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
/-- The stage tests of the passive observable are causal: the tests of stage `j` read the
corrections at joins `≤ j` only. -/
theorem passDiagTests_causal (E 𝔪 𝔟 ρ CP C Δ Cp tol tolχ : ℝ) (m : ℂ) (g : GridNodes n) (e₀ : ℤ)
    (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE fun ℰ j => {ω : GridSpace (Site l) n Ωs | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k
      (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k) (passDiagTests_list l e₀)
      (passDiagTests_list l e₀) tol tolχ ω j} := by
  intro ℰ ℰ' j ω h
  obtain ⟨hB, hN⟩ := pt_node_causal E 𝔪 𝔟 ρ m g ℰ ℰ' k hk ω j h
  refine pt_stageTestOK_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k hk _ _ _ _ tol tolχ ω j (fun r hr => ?_)
    fun i hi hi' X => ?_
  · obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
    simp only [passDiagTests_stop, hR, hD]
  · obtain ⟨hR, hD⟩ := hN i hi hi'
    have hL : stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageLocalE E 𝔪 𝔟 ρ m g ℰ' k ω j i := by
      funext Z
      simp only [stageLocalE, hB, hR]
    funext Z
    simp only [stageObsFnE, hD, hL]

/-! ### Measurability of the stop -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale and the width of the state at a node do not depend on the sample. -/
private theorem pt_data_const (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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

/-- The node condition of the stop is measurable for the past at the node. -/
theorem passDiagTests_stop_measurable (E 𝔪 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : Monotone k) (hℰ : CorrAdapted k ℰ) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i} := by
  obtain ⟨hs, hme⟩ := hℰ
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV i
  let d₀ := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  have hO := passDiagData_OK_measurableSet (l := l) (1 / (1 / 𝔪 * m.im))
    (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
    (1 / (1 / 𝔪 * m.im) * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp
  have e : {ω : GridSpace (Site l) n Ωs | passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i} =
      {ω | (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).G,
          (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).ν)) ⁻¹'
          {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
            passDiagData_OK d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
              (1 / (1 / 𝔪 * m.im) * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp
              ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i), q.1, q.2⟩} := by
    ext ω
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
      have h : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h]
    have hD := stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i
    have hc := pt_data_const E 𝔪 𝔟 ρ m g ℰ k ω i
    simp only [passDiagTests_stop, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hR, ← hD,
      d₀]
    rw [← hc]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hO)

/-! ### The node under the stop -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base of a stage is real symmetric for a symmetric correction sequence. -/
theorem passDiagTests_base_realSym (Y : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : RealSym (stageBaseE Y ℰ ω j) := by
  have hE : ∀ (s : Finset ℕ) (x z : Site l), (∑ j' ∈ s, ℰ j' ω) z x = (∑ j' ∈ s, ℰ j' ω) x z := by
    intro s x z
    rw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have := congrFun (congrFun (hs j' ω) x) z
    simpa only [transpose_apply] using this
  refine ⟨?_, fun x z => ?_⟩
  · unfold stageBaseE
    refine hopping_isHermitian.add (Matrix.IsHermitian.ext fun x z => ?_)
    simp only [Matrix.smul_apply, Matrix.map_apply, star_smul, Complex.star_def,
      Complex.conj_ofReal, hE]
  · unfold stageBaseE
    have h0 : (hopping l x z).im = 0 := by
      simp only [hopping, of_apply]
      split_ifs <;> simp
    rw [Matrix.add_apply, Complex.add_im, h0, zero_add]
    simp

/-- The states of a stage under the stop (§14.2): for large `𝔪`, at a node `k_j ≤ i < k_{j+1}`
where the node condition holds, the root `ν_i` satisfies the hypotheses of the one-step expansion
at the state `(Z_i, s_i)` of the base of stage `j`, with `P = 2C_p` and `η = 𝔟^{−d/12}`, and the
state at `i` is the base data of `ν_i`. -/
theorem passDiagTests_stageNode (c₀ C₀ Ab B₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (E aρ CP C Δ Cp : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → 19 ≤ aρ → Δ ≤ 1 / 4 → 1 ≤ Cp →
    ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → 0 ≤ gridTime g i →
      gridTime g i ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      ∃ ν₀ : Site l → ℂ,
        stageRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν₀ ∧
        PassDiagNode_Pt (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ))
          ((l : ℝ) ^ 2) 𝔟 (Ab * (2 * B₀ + 64)) (2 * Cp) (𝔟 ^ (-(dExp / 12)))
          (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ ∧
        stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i =
          baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
            (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ := by
  have hbig : ∀ M : ℝ, 0 < M → ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → M ≤ 𝔟 := by
    intro M hM
    filter_upwards [eventually_ge_atTop (M ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
    exact (Real.rpow_le_rpow_iff hM.le h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (h𝔪.trans h𝔪𝔟)
  have hdE : 0 < dExp := by norm_num [dExp]
  filter_upwards [passDiagData_nodePt c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀,
    hbig (4 ^ (10000 / dExp)) (by positivity), eventually_ge_atTop (2 : ℝ)] with 𝔪 hnode h𝔟4 h2
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs g E aρ CP C Δ Cp ℰ k hk hs haρ hΔ
    hCp ω j i hji hij hs0 hs1 hstop
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  obtain ⟨hsome, hOrd, hpass⟩ := hstop
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 hsome
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hji)
  have hD : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i =
      baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ := by
    simp only [stageDataE, hk0, ↓reduceIte, pt_lastJoin hk hji hij, hν₀, Option.getD_some]
  have hroot : RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) := by
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
      have h : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h]
    rw [stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i]
    exact (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪0 hY h𝔟1 ω).2 i
      ((hk.monotone (Nat.zero_le j)).trans hji) (by rw [hR]; exact hsome)
  have hroot' := hroot
  rw [hD] at hroot'
  have hpos := passDiagData_posRoot hY _ _ hroot'
  have hline := passDiagNode_line_of_nat _ hroot hpass
  have hη1 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by linarith)
  have hQsmall : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 := by
    have h4 := h𝔟4 𝔟 h𝔟0 h𝔪𝔟
    have h5 := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ dExp / 10000 by positivity)
    rw [← Real.rpow_mul (by norm_num),
      show 10000 / dExp * (dExp / 10000) = 1 by field_simp, Real.rpow_one] at h5
    rw [Real.rpow_neg h𝔟0.le, one_div]
    exact inv_anti₀ (by norm_num) h5
  obtain ⟨hν, -, -, hQ, -, hJ, -, -, -⟩ := hOrd
  have hQ' : OpNormLe (analyticQ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).G
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).β) (1 / 4) := fun x => by
    refine (hQ x).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ (Real.rpow_nonneg h𝔟0.le _) hQsmall 2
  have hdm : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).m = 1 / (1 / 𝔪 * m.im) := by
    rw [hD]
    rfl
  rw [hD] at hν hQ' hJ hline hdm
  refine ⟨ν₀, hν₀, ?_, hD⟩
  refine hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre _ E aρ (2 * Cp) _ (gridTime g i) _ ν₀
    (passDiagTests_base_realSym m.im ℰ hs ω (j + 1)) haρ hs0 hs1 hpos
    (fun x => (hν x).trans hΔ) hQ' ?_ hη1 (by linarith) hline
  rw [hdm, mul_comm]
  exact hJ

end Anderson2D.Stage
