module

public import AndersonEdge.Stage.Process
public import Anderson2D.Stage.RowBarrier
public import Anderson2D.Stage.FixedShiftPath
public import Anderson2D.Stage.SmoothWindow

/-!
# The states of the stage process are positive solutions, and the change of variance (§17.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

/-! ### The process as the library process at the size `γ⁻¹` -/

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The normalized matrix does not read the mass of the state. -/
private theorem processRoot_mass_C (a : ℝ) (d : RespData l) :
    (⟨a, d.β, d.G, d.ν⟩ : RespData l).C = d.C := by
  ext x z
  simp only [RespData.C, RespData.y, Matrix.of_apply]

/-- The matrix `L` does not read the mass of the state. -/
private theorem processRoot_mass_realL (a : ℝ) (d : RespData l) :
    realL (⟨a, d.β, d.G, d.ν⟩ : RespData l) = realL d := by
  unfold realL
  rw [processRoot_mass_C]

/-- The join condition does not read the mass, and the continued state copies it. -/
private theorem processRoot_mass_jump (a : ℝ) (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ)
    (t : ℝ) :
    (JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t ↔ JumpOk d ℰ t) ∧
      jumpState (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t =
        ⟨a, (jumpState d ℰ t).β, (jumpState d ℰ t).G, (jumpState d ℰ t).ν⟩ := by
  classical
  have hR : jumpRinv (⟨a, d.β, d.G, d.ν⟩ : RespData l) = jumpRinv d := by
    funext x
    simp only [jumpRinv, RespData.y]
  have hΦ : jumpPhi (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ = jumpPhi d ℰ := by
    simp only [jumpPhi, hR]
  have hW : jumpW (⟨a, d.β, d.G, d.ν⟩ : RespData l) = jumpW d := by
    funext x
    simp only [jumpW, RespData.y]
  have hOk : JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t ↔ JumpOk d ℰ t := by
    simp only [JumpOk, processRoot_mass_realL, hΦ, hW]
  refine ⟨hOk, ?_⟩
  by_cases h : JumpOk d ℰ t
  · have h' := hOk.2 h
    have hu : h'.exists.choose = h.exists.choose := by
      have hs := h'.exists.choose_spec
      generalize h'.exists.choose = v at hs ⊢
      rw [processRoot_mass_realL, hΦ, hW] at hs
      exact h.unique hs h.exists.choose_spec
    unfold jumpState
    rw [dite_eq_left h', dite_eq_left h, hu, processRoot_mass_realL, hΦ, hR]
    simp only [RespData.y]
  · unfold jumpState
    rw [dite_eq_right (mt hOk.1 h), dite_eq_right h]

/-- The state at a join is that of the library process at size `γ⁻¹`, with the mass `𝔪/Y`. -/
private theorem processRoot_lib_preOf {κ : Type*} (E 𝔪 γ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) :
    stagePreOf E 𝔪 γ m g c k ω j ν =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).β,
        (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).G,
        (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).ν⟩ := by
  simp only [stagePreOf, baseData, Anderson2D.Stage.stagePreOf, Anderson2D.Stage.baseData, one_div,
    inv_inv]

/-- The corrected root at a join is that of the library process at size `γ⁻¹`. -/
private theorem processRoot_lib_post {κ : Type*} (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) :
    stagePost E 𝔪 γ 𝔟 m g c k ω j ν = Anderson2D.Stage.stagePost E γ⁻¹ 𝔟 m g c k ω j ν := by
  classical
  unfold stagePost Anderson2D.Stage.stagePost
  refine congrArg (Option.bind ν) (funext fun _ => ?_)
  rw [processRoot_lib_preOf]
  exact if_congr (processRoot_mass_jump _ _ _ _).1 (by rw [(processRoot_mass_jump _ _ _ _).2]) rfl

/-- The incoming root is that of the library process at size `γ⁻¹`. -/
private theorem processRoot_lib_preRoot {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j =
      Anderson2D.Stage.stagePreRoot E γ⁻¹ 𝔟 ρ m g c k ω j := by
  induction j with
  | zero => simp only [stagePreRoot, Anderson2D.Stage.stagePreRoot, one_div, inv_inv]
  | succ j ih =>
    simp only [stagePreRoot, Anderson2D.Stage.stagePreRoot, ih, processRoot_lib_post, one_div,
      inv_inv]

/-- The root at a node is that of the library process at size `γ⁻¹`. -/
private theorem processRoot_lib_root {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i =
      Anderson2D.Stage.stageRoot E γ⁻¹ 𝔟 ρ m g c k ω i := by
  unfold stageRoot Anderson2D.Stage.stageRoot
  simp only [processRoot_lib_preRoot, processRoot_lib_post, one_div, inv_inv]

/-- The incoming state is that of the library process at size `γ⁻¹`, with the mass `𝔪/Y`. -/
private theorem processRoot_lib_pre {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : stagePre E 𝔪 γ 𝔟 ρ m g c k ω j =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stagePre E γ⁻¹ 𝔟 ρ m g c k ω j).β,
        (Anderson2D.Stage.stagePre E γ⁻¹ 𝔟 ρ m g c k ω j).G,
        (Anderson2D.Stage.stagePre E γ⁻¹ 𝔟 ρ m g c k ω j).ν⟩ := by
  unfold stagePre Anderson2D.Stage.stagePre
  rw [processRoot_lib_preRoot, processRoot_lib_preOf]

/-- The state at a node is that of the library process at size `γ⁻¹`, with the mass `𝔪/Y`. -/
private theorem processRoot_lib_data {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageData E 𝔪 γ 𝔟 ρ m g c k ω i =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).β,
        (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).G,
        (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).ν⟩ := by
  unfold stageData Anderson2D.Stage.stageData
  split_ifs
  · simp only [clData, Anderson2D.Evol.clData, one_div, inv_inv]
  · simp only [baseData, Anderson2D.Stage.baseData, processRoot_lib_root, one_div, inv_inv]

/-- Positivity of the solution depends on the mass of the state only through its sign. -/
private theorem processRoot_mass_rootState (d : RespData l) {a : ℝ} (ha : 0 < a)
    (hd : RootState d) : RootState (⟨a, d.β, d.G, d.ν⟩ : RespData l) := by
  obtain ⟨hβ, -, H, E, hH, hν, hG⟩ := hd
  exact ⟨hβ, ha, H, E, hH, hν, hG⟩

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The corrected process of the warm stage is the positive solution at every successful node: at
the incoming state of a join, and at every node from `k₀` on (after the correction at a join). -/
theorem stage_rootState (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) :
    (∀ j, (stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j).isSome →
      RootState (stagePre E 𝔪 γ 𝔟 ρ m g c k ω j)) ∧
    ∀ i, k 0 ≤ i → (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).isSome →
      RootState (stageData E 𝔪 γ 𝔟 ρ m g c k ω i) := by
  have h := Anderson2D.Stage.stage_rootState E γ⁻¹ 𝔟 ρ m g c k hk (inv_pos.2 hγ) hY h𝔟 ω
  refine ⟨fun j hj => ?_, fun i hi hiS => ?_⟩
  · rw [processRoot_lib_preRoot] at hj
    rw [processRoot_lib_pre]
    exact processRoot_mass_rootState _ (div_pos h𝔪 hY) (h.1 j hj)
  · rw [processRoot_lib_root] at hiS
    rw [processRoot_lib_data]
    exact processRoot_mass_rootState _ (div_pos h𝔪 hY) (h.2 i hi hiS)

end

section

variable {l : ℕ} [NeZero l]

/-- The state before the first join is the clean state at the node `k₀`: no correction has been
installed, so the base is the hopping matrix. -/
theorem stagePreE_zero {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0 =
      clData E 𝔪 γ m.im (gridX g γ (k 0) ω, gridTime g (k 0))
        ((rootPath E γ ρ m g ω (k 0)).getD 0) := by
  have h : stageBaseE m.im ℰ ω 0 = hopping l := by
    simp [stageBaseE]
  have h' : ∀ Z : Site l → ℝ, respHam' (hopping l) Z = respHam Z := fun Z => by
    simp only [respHam', respHam]
  simp only [stagePreE, stagePreOfE, stagePreRootE, h, baseData, clData, h']

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state of the run of stage `r` is a positive solution at every successful node of the stage,
the incoming state of the next join included. -/
theorem rowNode_rootState (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r i : ℕ) (hji : k r ≤ i)
    (hij : i ≤ k (r + 1)) (hsome : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome) :
    RootState (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪 hY h𝔟 ω
  rcases hij.lt_or_eq with hlt | heq
  · rw [stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hji hlt] at hsome
    have hR : stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i =
        stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i := by rw [stageRoot_eq_E, hE]
    have h1 := hrs.2 i ((hk.monotone (Nat.zero_le r)).trans hji) (by rw [hR]; exact hsome)
    rwa [← stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω i,
      ← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hji hlt] at h1
  · subst heq
    rw [stageRunE_eq_pre] at hsome
    have hP : stagePreRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω (r + 1) =
        stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1) := by rw [stagePreRoot_eq_E, hE]
    have h1 := hrs.1 (r + 1) (by rw [hP]; exact hsome)
    rwa [← stagePreE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω (r + 1),
      ← stageRunDataE_eq_pre E 𝔪 γ 𝔟 ρ m g ℰ k ω r] at h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root just after a successful jump is `Y` times the field of the continued state of the
jump. -/
theorem rowNode_post (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ)
    (hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome)
    (hjump : JumpOk (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) :
    stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r) = some (fun x => (m.im : ℂ) *
      (jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hroot
  have e : stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r = stagePreOfE E 𝔪 γ m g ℰ k ω r (some ν) := by
    rw [stagePreE, hν]
  rw [e] at hjump ⊢
  rw [stageRunE, Nat.sub_self, baseRun, hν, stagePostE, Option.bind_some, ite_eq_left hjump]

end

section

variable {l : ℕ} [NeZero l]

/-- The steps of a good draw on a mesh `≤ L^{−4(A₁+a_ρ+40)}`: the step lies in both correction
balls and the Itô remainder is at most `L^{−3}` per unit time. -/
theorem rowNode_steps {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {𝔪 γ L K C₁ A₁ aρ : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁) (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ)
    (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L)
    (hmesh : g.mesh ≤ L ^ (-(4 * (A₁ + aρ + 40)))) :
    ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
          1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
        ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
        C₁ * (K * L) ^ A₁ *
            (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
          L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
  have hγ1 : γ ≤ 1 := by nlinarith
  have e : 1 / γ⁻¹ = γ := by rw [one_div, inv_inv]
  have h := Anderson2D.Stage.rowNode_steps g ω (𝔪 := γ⁻¹) ((one_le_inv₀ hγ).2 hγ1) hL hK hC₁
    hA₁ haρ h1 h2 hmesh
  rw [e] at h
  exact h

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 γ 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- The state just before a join with a root is a positive solution. -/
theorem rowBarrier_preRS (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome) :
    RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪 hY h𝔟 ω
  have hP : stagePreRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r =
      stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r := by
    rw [stagePreRoot_eq_E, hE]
  have h1 := hrs.1 r (by rw [hP]; exact hroot)
  rwa [← stagePreE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω r] at h1

end

/-- A positive field of the state for a base matrix comes from a root: a failed root is replaced
by `0`, whose field vanishes. -/
private theorem processRoot_some {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    {E 𝔪 γ Y : ℝ} {p : (Site l → ℝ) × ℝ} {ν : Option (Site l → ℂ)}
    (h : ∀ x, 0 < (baseData H0 E 𝔪 γ Y p (ν.getD 0)).y x) : ν.isSome := by
  cases ν with
  | some ν => rfl
  | none =>
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 := h x
    have h2 : (baseData H0 E 𝔪 γ Y p ((none : Option (Site l → ℂ)).getD 0)).y x = 0 := by
      simp [baseData, RespData.y]
    rw [h2] at h1
    exact absurd h1 (lt_irrefl _)

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
variable [∀ k, MeasurableSpace (Ωs k)]
variable {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs}

/-- A positive field at the incoming state of a join comes from a root. -/
theorem fixed_pre_root (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hy : ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000) :
    (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome ∧
      RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) := by
  have e : stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r =
      baseData (stageBaseE m.im ℰ ω r) E 𝔪 γ m.im (gridX g γ (k r) ω, gridTime g (k r))
        ((stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).getD 0) := by
    simp only [stagePreE, stagePreOfE]
  have hsome : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome :=
    processRoot_some (H0 := stageBaseE m.im ℰ ω r) (E := E) (𝔪 := 𝔪) (γ := γ) (Y := m.im)
      (p := (gridX g γ (k r) ω, gridTime g (k r))) fun x => by
        have := (abs_le.1 (hy x)).1
        rw [e] at this
        linarith
  exact ⟨hsome, rowBarrier_preRS hs hk hγ h𝔪 hY h𝔟 r hsome⟩

end

/-! ### The change of variance -/

/-- The remaining variance of the size `1/𝔪` at the time `s + log(1/(𝔪γ))` is that of the variance
`γ` at the time `s`. -/
private theorem processRoot_remVar {𝔪 γ : ℝ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (s : ℝ) :
    remVar (1 / 𝔪) (s + Real.log (1 / (𝔪 * γ))) = remVar γ s := by
  unfold remVar
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity)]
  field_simp

/-- One base step reads the variance and the time only through the remaining variance. -/
private theorem processRoot_step_time {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E ρ γ γ' s s' : ℝ) (Z : Site l → ℝ) (ν₀ : Site l → ℂ) (h : remVar γ s = remVar γ' s') :
    baseStep H0 E γ ρ (Z, s) ν₀ = baseStep H0 E γ' ρ (Z, s') ν₀ := by
  classical
  unfold baseStep
  dsimp only
  by_cases hc : ∃! ν : Site l → ℂ, IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν ∧
      ∀ x, ‖ν x - ν₀ x‖ ≤ ρ
  · have hc' : ∃! ν : Site l → ℂ, IsPositiveRoot (respHam' H0 Z) E (remVar γ' s') ν ∧
        ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by rwa [← h]
    rw [dite_eq_left hc, dite_eq_left hc']
    refine congrArg some (hc'.unique ?_ hc'.exists.choose_spec)
    have hs := hc.exists.choose_spec
    generalize hc.exists.choose = v at hs ⊢
    rwa [h] at hs
  · have hc' : ¬ ∃! ν : Site l → ℂ, IsPositiveRoot (respHam' H0 Z) E (remVar γ' s') ν ∧
        ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by rwa [← h]
    rw [dite_eq_right hc, dite_eq_right hc']

section

variable {l : ℕ} [NeZero l]

/-- For `0 < γ ≤ 1/u` the remaining variance `γe^{−s}` is the remaining variance of the size `1/u`
at the later time `s + log(1/(uγ))`, and the shift of time is nonnegative. -/
theorem remVar_shift {𝔪 γ : ℝ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (h : γ * 𝔪 ≤ 1) (s : ℝ) :
    0 ≤ Real.log (1 / (𝔪 * γ)) ∧
      remVar γ s = remVar (1 / 𝔪) (s + Real.log (1 / (𝔪 * γ))) := by
  refine ⟨Real.log_nonneg ?_, (processRoot_remVar h𝔪 hγ s).symm⟩
  rw [one_le_div (mul_pos h𝔪 hγ), mul_comm]
  exact h

/-- The state for a base matrix at the time `s` and the variance `γ` is the state of the variance
`1/u` at the time `s + log(1/(uγ))`, at the same potential and root. -/
theorem baseData_shift {𝔪 γ : ℝ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (H0 : Matrix (Site l) (Site l) ℂ)
    (E Y : ℝ) (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ) :
    baseData H0 E 𝔪 γ Y (Z, s) ν =
      Anderson2D.Stage.baseData H0 E (1 / 𝔪) Y (Z, s + Real.log (1 / (𝔪 * γ))) ν := by
  have hK : 𝔪 / Y = 1 / (1 / 𝔪 * Y) := by rw [one_div_mul_eq_div, one_div_div]
  simp only [baseData, Anderson2D.Stage.baseData, processRoot_remVar h𝔪 hγ, hK]

/-- The step of the root on a base matrix, and the observables along it, are those of the variance
`1/u` at the shifted time: the one-step estimates of the library apply at `s + log(1/(uγ))`. -/
theorem baseStep_shift {𝔪 γ : ℝ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (H0 : Matrix (Site l) (Site l) ℂ)
    (E Y ρ : ℝ) (X : RespData l → Matrix (Site l) (Site l) ℂ) (ν₀ : Site l → ℂ)
    (Z : Site l → ℝ) (s : ℝ) :
    baseStep H0 E γ ρ (Z, s) ν₀ =
        baseStep H0 E (1 / 𝔪) ρ (Z, s + Real.log (1 / (𝔪 * γ))) ν₀ ∧
      X (baseData H0 E 𝔪 γ Y (Z, s) ((baseStep H0 E γ ρ (Z, s) ν₀).getD 0)) =
        baseObsFn H0 E (1 / 𝔪) Y ρ X ν₀ (Z, s + Real.log (1 / (𝔪 * γ))) := by
  have h := processRoot_step_time H0 E ρ γ (1 / 𝔪) s (s + Real.log (1 / (𝔪 * γ))) Z ν₀
    (processRoot_remVar h𝔪 hγ s).symm
  refine ⟨h, ?_⟩
  rw [h, baseData_shift h𝔪 hγ, baseObsFn]

/-- The generator and the noise coefficients at the variance `γ` of a function of the shifted time
are those at the variance `1/u` of the function itself, at the time `s + log(1/(uγ))`. -/
theorem gen_shift {𝔪 γ : ℝ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (F : (Site l → ℝ) × ℝ → ℂ)
    (Z : Site l → ℝ) (s : ℝ) :
    gen γ (fun y => F (y.1, y.2 + Real.log (1 / (𝔪 * γ)))) (Z, s) =
        gen (1 / 𝔪) F (Z, s + Real.log (1 / (𝔪 * γ))) ∧
      ∀ j, noiseCoef γ (fun y => F (y.1, y.2 + Real.log (1 / (𝔪 * γ)))) (Z, s) j =
        noiseCoef (1 / 𝔪) F (Z, s + Real.log (1 / (𝔪 * γ))) j := by
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen, processRoot_remVar h𝔪 hγ,
      deriv_comp_add_const (fun t => F (Z, t)) (Real.log (1 / (𝔪 * γ))) s]
  · simp only [noiseCoef, processRoot_remVar h𝔪 hγ]

/-- The distances and weights of a state depend only on `K = d.m` and `β = d.β`: two states with
equal `K` and equal `β` have the same `h = β/K`, the same scaled distances `ρ` and `r`, the same
distance to a set, and the same exponential weights of `SpatialFirst`. -/
theorem state_scale_eq {d d' : RespData l} (hm : d'.m = d.m) (hβ : d'.β = d.β) :
    d'.h = d.h ∧ (∀ x z, d'.rho x z = d.rho x z) ∧
      (∀ (R : ℝ) (x z : Site l), rDist d' R x z = rDist d R x z) ∧
      (∀ (x : Site l) (I : Finset (Site l)), rhoSet d' x I = rhoSet d x I) ∧
      ∀ (a b R σ : ℝ) (F : Site l → ℝ), expWeight d' a b R σ F = expWeight d a b R σ F := by
  have hh : d'.h = d.h := by simp only [RespData.h, hm, hβ]
  have hr : ∀ x z, d'.rho x z = d.rho x z := fun x z => by simp only [RespData.rho, hh]
  refine ⟨hh, hr, fun R x z => by simp only [rDist, hr], fun x I => ?_,
    fun a b R σ F => by simp only [expWeight, hh]⟩
  rw [rhoSet, rhoSet, funext (hr x)]

end

end AndersonEdge
