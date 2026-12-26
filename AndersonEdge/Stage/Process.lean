module

public import AndersonEdge.Warm.EdgeDefs
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.StepTestsE
public import Anderson2D.Stage.PropAssemblyPath

/-!
# The stage process of the warm stage with the variance separate from the size (§17.3–§18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- The state the state data for the base matrix `H₀`: `K = 𝔪/Y`, `β = Y²γe^{−s}`,
`G = Y⁻¹(H₀ + diag(Z) − E − γe^{−s}diag(ν))⁻¹` and the field `ν/Y`, for the physical root `ν`. -/
def baseData (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : RespData l :=
  ⟨𝔪 / Y, Y ^ 2 * remVar γ p.2,
    ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹,
    fun x => ν x / (Y : ℂ)⟩

/-- The state along a branch `ν` of roots for the base matrix `H₀`. -/
def baseBranch (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) : RespData l :=
  baseData H0 E 𝔪 γ Y p (ν p)

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state at join `j` before its correction, for a given physical root. -/
def stagePreOf {κ : Type*} (E 𝔪 γ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) : RespData l :=
  baseData (stageBase m.im c ω j) E 𝔪 γ m.im (gridX g γ (k j) ω, gridTime g (k j))
    (ν.getD 0)

/-- The physical root after the correction at join `j`: `Y` times the field of `jumpState` in the
`t_*`-ball, or `none` when the incoming root failed or the fixed point is not unique. -/
def stagePost {κ : Type*} (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) : Option (Site l → ℂ) := by
  classical
  exact ν.bind fun _ =>
    if JumpOk (stagePreOf E 𝔪 γ m g c k ω j ν) (stageCorrE c j ω) (tStar 𝔟) then
      some fun x => (m.im : ℂ) *
        (jumpState (stagePreOf E 𝔪 γ m g c k ω j ν) (stageCorrE c j ω) (tStar 𝔟)).ν x
    else none

/-- The physical root arriving at join `j`: the §17.2 [sub:warm-2] root at `k₀`, then the run of
stage `j − 1` from the corrected root at `k_{j−1}` with base `H₀^{(j)}`. -/
def stagePreRoot {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs) :
    ℕ → Option (Site l → ℂ)
  | 0 => rootPath E γ ρ m g ω (k 0)
  | j + 1 => baseRun (stageBase m.im c ω (j + 1)) E γ ρ g ω (k j)
      (stagePost E 𝔪 γ 𝔟 m g c k ω j (stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j)) (k (j + 1) - k j)

/-- The incoming state of the corrected process at join `j` (before its correction). -/
def stagePre {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : RespData l :=
  stagePreOf E 𝔪 γ m g c k ω j (stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j)

/-- The physical root of the corrected process at node `i` (after the correction at a join). -/
def stageRoot {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : Option (Site l → ℂ) :=
  if i < k 0 then rootPath E γ ρ m g ω i else
    baseRun (stageBase m.im c ω (lastJoin k i + 1)) E γ ρ g ω (k (lastJoin k i))
      (stagePost E 𝔪 γ 𝔟 m g c k ω (lastJoin k i) (stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω (lastJoin k i)))
      (i - k (lastJoin k i))

/-- The corrected process of the warm stage at node `i` (after the correction at a join). -/
def stageData {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : RespData l :=
  if i < k 0 then
    clData E 𝔪 γ m.im (gridX g γ i ω, gridTime g i)
      ((rootPath E γ ρ m g ω i).getD 0)
  else
    baseData (stageBase m.im c ω (lastJoin k i + 1)) E 𝔪 γ m.im
      (gridX g γ i ω, gridTime g i) ((stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).getD 0)

/-! ### The data that do not read the mass -/

/-- The normalized matrix does not read the mass of the state. -/
private theorem process_mass_C (a : ℝ) (d : RespData l) :
    (⟨a, d.β, d.G, d.ν⟩ : RespData l).C = d.C := by
  ext x z
  simp only [RespData.C, RespData.y, Matrix.of_apply]

/-- The matrix `L` does not read the mass of the state. -/
private theorem process_mass_realL (a : ℝ) (d : RespData l) :
    realL (⟨a, d.β, d.G, d.ν⟩ : RespData l) = realL d := by
  unfold realL
  rw [process_mass_C]

/-- The join condition does not read the mass, and the continued state copies it. -/
private theorem process_mass_jump (a : ℝ) (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ)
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
    simp only [JumpOk, process_mass_realL, hΦ, hW]
  refine ⟨hOk, ?_⟩
  by_cases h : JumpOk d ℰ t
  · have h' := hOk.2 h
    have hu : h'.exists.choose = h.exists.choose := by
      have hs := h'.exists.choose_spec
      generalize h'.exists.choose = v at hs ⊢
      rw [process_mass_realL, hΦ, hW] at hs
      exact h.unique hs h.exists.choose_spec
    unfold jumpState
    rw [dite_eq_left h', dite_eq_left h, hu, process_mass_realL, hΦ, hR]
    simp only [RespData.y]
  · unfold jumpState
    rw [dite_eq_right (mt hOk.1 h), dite_eq_right h]

/-! ### The process as the library process at the size `γ⁻¹` -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at a join is that of the library process at size `γ⁻¹`, with the mass `𝔪/Y`. -/
private theorem process_lib_preOf {κ : Type*} (E 𝔪 γ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) :
    stagePreOf E 𝔪 γ m g c k ω j ν =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).β,
        (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).G,
        (Anderson2D.Stage.stagePreOf E γ⁻¹ m g c k ω j ν).ν⟩ := by
  simp only [stagePreOf, baseData, Anderson2D.Stage.stagePreOf, Anderson2D.Stage.baseData, one_div,
    inv_inv]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The corrected root at a join is that of the library process at size `γ⁻¹`. -/
private theorem process_lib_post {κ : Type*} (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) :
    stagePost E 𝔪 γ 𝔟 m g c k ω j ν = Anderson2D.Stage.stagePost E γ⁻¹ 𝔟 m g c k ω j ν := by
  classical
  unfold stagePost Anderson2D.Stage.stagePost
  refine congrArg (Option.bind ν) (funext fun _ => ?_)
  rw [process_lib_preOf]
  exact if_congr (process_mass_jump _ _ _ _).1 (by rw [(process_mass_jump _ _ _ _).2]) rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The incoming root is that of the library process at size `γ⁻¹`. -/
private theorem process_lib_preRoot {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j =
      Anderson2D.Stage.stagePreRoot E γ⁻¹ 𝔟 ρ m g c k ω j := by
  induction j with
  | zero => simp only [stagePreRoot, Anderson2D.Stage.stagePreRoot, one_div, inv_inv]
  | succ j ih =>
    simp only [stagePreRoot, Anderson2D.Stage.stagePreRoot, ih, process_lib_post, one_div, inv_inv]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root at a node is that of the library process at size `γ⁻¹`. -/
private theorem process_lib_root {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i =
      Anderson2D.Stage.stageRoot E γ⁻¹ 𝔟 ρ m g c k ω i := by
  unfold stageRoot Anderson2D.Stage.stageRoot
  simp only [process_lib_preRoot, process_lib_post, one_div, inv_inv]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The incoming state is that of the library process at size `γ⁻¹`, with the mass `𝔪/Y`. -/
private theorem process_lib_pre {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : stagePre E 𝔪 γ 𝔟 ρ m g c k ω j =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stagePre E γ⁻¹ 𝔟 ρ m g c k ω j).β,
        (Anderson2D.Stage.stagePre E γ⁻¹ 𝔟 ρ m g c k ω j).G,
        (Anderson2D.Stage.stagePre E γ⁻¹ 𝔟 ρ m g c k ω j).ν⟩ := by
  unfold stagePre Anderson2D.Stage.stagePre
  rw [process_lib_preRoot, process_lib_preOf]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at a node is that of the library process at size `γ⁻¹`, with the mass `𝔪/Y`. -/
private theorem process_lib_data {κ : Type*} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageData E 𝔪 γ 𝔟 ρ m g c k ω i =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).β,
        (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).G,
        (Anderson2D.Stage.stageData E γ⁻¹ 𝔟 ρ m g c k ω i).ν⟩ := by
  unfold stageData Anderson2D.Stage.stageData
  split_ifs
  · simp only [clData, Anderson2D.Evol.clData, one_div, inv_inv]
  · simp only [baseData, Anderson2D.Stage.baseData, process_lib_root, one_div, inv_inv]

/-- On stage `j` the process reads the correction family only at joins `≤ j`. -/
theorem stageData_causal (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (hcell : c.cell = c'.cell) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (hi : k j ≤ i)
    (hi' : i < k (j + 1)) (h : ∀ j' ≤ j, c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    stageData E 𝔪 γ 𝔟 ρ m g c k ω i = stageData E 𝔪 γ 𝔟 ρ m g c' k ω i := by
  rw [process_lib_data, process_lib_data,
    Anderson2D.Stage.stageData_causal E γ⁻¹ 𝔟 ρ m g c c' hcell k hk ω j i hi hi' h]

/-- at a join the corrected state is the continued state of the jump applied to the incoming state,
when the incoming root exists and the fixed point is unique in the `t_*`-ball. -/
theorem stageData_join (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hpre : (stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j).isSome)
    (hok : JumpOk (stagePre E 𝔪 γ 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟)) :
    stageData E 𝔪 γ 𝔟 ρ m g c k ω (k j) =
      jumpState (stagePre E 𝔪 γ 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟) := by
  have hroot : (Anderson2D.Stage.stagePreRoot E γ⁻¹ 𝔟 ρ m g c k ω j).isSome := by
    rwa [process_lib_preRoot] at hpre
  rw [process_lib_pre] at hok ⊢
  have hok' := (process_mass_jump _ _ _ _).1.1 hok
  rw [process_lib_data, (process_mass_jump _ _ _ _).2,
    Anderson2D.Stage.stageData_join E γ⁻¹ 𝔟 ρ m g c k hk (inv_pos.2 hγ) hY ω j hroot hok']

/-- The corrected process at node `i` is measurable for the past at `i`. -/
theorem stageData_measurable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (i : ℕ) :
    Measurable[gridPast i] (fun ω => (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).isSome) ∧
    Measurable[gridPast i] (fun ω => (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).G) ∧
    Measurable[gridPast i] (fun ω => (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).ν) := by
  have h := Anderson2D.Stage.stageData_measurable E γ⁻¹ 𝔟 ρ m g c k hk hΦ hV i
  simp only [process_lib_root, process_lib_data]
  exact h

/-- The state of stage `j` at node `i` as a function of the potential `Z`: the base step of
`H₀^{(j+1)}` at `(Z, s_i)` from the realized root at node `i`. -/
def stageLocal (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (Z : Site l → ℝ) : RespData l :=
  baseData (stageBase m.im c ω (j + 1)) E 𝔪 γ m.im (Z, gridTime g i)
    ((baseStep (stageBase m.im c ω (j + 1)) E γ ρ (Z, gridTime g i)
      ((stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).getD 0)).getD 0)

/-- An observable `X(d_i, d)` of stage `j` at node `i` (frozen data `d_i` of the realized node,
local data `d` at the potential `Z`). -/
def stageObsFn (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) (i : ℕ)
    (Z : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  X (stageData E 𝔪 γ 𝔟 ρ m g c k ω i) (stageLocal E 𝔪 γ 𝔟 ρ m g c k ω j i Z)

/-- The generic test of stage `j` up to its stop: the draw bound at every node, the primitives of
the observables `obs` at tolerance `tol` and the chaos sums of the observables `obsχ` at tolerance
`tolχ`, on every window. -/
def StageTestOK (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  let b := k j + stageStop (OK ω) k j
  let F := stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j
  let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
  (∀ i, k j ≤ i → i < b → i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
  (∀ X ∈ obs, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b →
    opNorm (gridPrimitive g γ (F X) ω k₁ k₂) ≤ tol) ∧
  ∀ X ∈ obsχ, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b → ∀ a a' : Site l,
    ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      (w i ⬝ᵥ (stageHess (F X i) (gridX g γ i ω) a a' *ᵥ w i) -
        (stageHess (F X i) (gridX g γ i ω) a a').trace)‖ ≤ tolχ

/-- The state just before join `j` of the `ℰ`-process, from the root `ν` at the join node. -/
def stagePreOfE (E 𝔪 γ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ)) : RespData l :=
  baseData (stageBaseE m.im ℰ ω j) E 𝔪 γ m.im (gridX g γ (k j) ω, gridTime g (k j))
    (ν.getD 0)

/-- The root just after the jump at join `j` of the `ℰ`-process (`none` once a jump fails). -/
def stagePostE (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ)) : Option (Site l → ℂ) := by
  classical
  exact ν.bind fun _ =>
    if JumpOk (stagePreOfE E 𝔪 γ m g ℰ k ω j ν) (ℰ j ω) (tStar 𝔟) then
      some fun x => (m.im : ℂ) *
        (jumpState (stagePreOfE E 𝔪 γ m g ℰ k ω j ν) (ℰ j ω) (tStar 𝔟)).ν x
    else none

/-- The roots of the `ℰ`-process at the joins: the base flow runs the root from one join to the
next, after the jump. -/
def stagePreRootE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) : ℕ → Option (Site l → ℂ)
  | 0 => rootPath E γ ρ m g ω (k 0)
  | j + 1 => baseRun (stageBaseE m.im ℰ ω (j + 1)) E γ ρ g ω (k j)
      (stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)) (k (j + 1) - k j)

/-- The state of the `ℰ`-process just before join `j`. -/
def stagePreE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : RespData l :=
  stagePreOfE E 𝔪 γ m g ℰ k ω j (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)

/-- The root of the `ℰ`-process at the grid node `i`. -/
def stageRootE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Option (Site l → ℂ) :=
  if i < k 0 then rootPath E γ ρ m g ω i else
    baseRun (stageBaseE m.im ℰ ω (lastJoin k i + 1)) E γ ρ g ω (k (lastJoin k i))
      (stagePostE E 𝔪 γ 𝔟 m g ℰ k ω (lastJoin k i) (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω
          (lastJoin k i)))
      (i - k (lastJoin k i))

/-- The state of the `ℰ`-process at the grid node `i`. -/
def stageDataE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : RespData l :=
  if i < k 0 then
    clData E 𝔪 γ m.im (gridX g γ i ω, gridTime g i)
      ((rootPath E γ ρ m g ω i).getD 0)
  else
    baseData (stageBaseE m.im ℰ ω (lastJoin k i + 1)) E 𝔪 γ m.im
      (gridX g γ i ω, gridTime g i) ((stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).getD 0)

/-! ### The single-partition process as an `ℰ`-process -/

/-- The base matrices of a family are those of its installed corrections. -/
private theorem process_base_E {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) (j : ℕ) :
    stageBase Y c ω j = stageBaseE Y (stageCorrE c) ω j := by
  simp only [stageBase, stageBaseE]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The corrected root at a join is that of the `ℰ`-process. -/
private theorem process_post_E {κ : Type*} (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) :
    stagePost E 𝔪 γ 𝔟 m g c k ω j ν = stagePostE E 𝔪 γ 𝔟 m g (stageCorrE c) k ω j ν := by
  have h : stagePreOf E 𝔪 γ m g c k ω j ν = stagePreOfE E 𝔪 γ m g (stageCorrE c) k ω j ν := by
    simp only [stagePreOf, stagePreOfE, process_base_E]
  classical
  unfold stagePost stagePostE
  refine congrArg (Option.bind ν) (funext fun _ => ?_)
  exact if_congr (by rw [h]) (by rw [h]) rfl

/-- The single-partition process is the `ℰ`-process for `ℰ = stageCorrE c`: the roots at the joins.
-/
theorem stagePreRoot_eq_E (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j =
      stagePreRootE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k ω j := by
  induction j with
  | zero => simp only [stagePreRoot, stagePreRootE]
  | succ j ih =>
    simp only [stagePreRoot, stagePreRootE, ih, process_post_E, process_base_E]

/-- The single-partition process is the `ℰ`-process for `ℰ = stageCorrE c`: the roots at the grid
nodes. -/
theorem stageRoot_eq_E (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k ω i := by
  unfold stageRoot stageRootE
  simp only [stagePreRoot_eq_E, process_post_E, process_base_E]

/-- The single-partition process is the `ℰ`-process for `ℰ = stageCorrE c`: the states at the grid
nodes. -/
theorem stageData_eq_E (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageData E 𝔪 γ 𝔟 ρ m g c k ω i = stageDataE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k ω i := by
  unfold stageData stageDataE
  simp only [stageRoot_eq_E, process_base_E]

/-- The local state of stage `j` at the grid node `i` and the spatial point `Z`: one base step from
the root at `i`, with the base of stage `j`. -/
def stageLocalE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (Z : Site l → ℝ) : RespData l :=
  baseData (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 γ m.im (Z, gridTime g i)
    ((baseStep (stageBaseE m.im ℰ ω (j + 1)) E γ ρ (Z, gridTime g i)
      ((stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).getD 0)).getD 0)

/-- The observable `X` of stage `j` at the grid node `i` and the point `Z`, read at the state at
`i` and the local state. -/
def stageObsFnE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ)
    (i : ℕ) (Z : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  X (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (stageLocalE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i Z)

/-- The stage tests of stage `j` of the `ℰ`-process up to its stop: bounded draws, the primitives
of the observables in `obs` of size at most `tol`, and the second-order sums of those in `obsχ` of
size at most `tolχ`. -/
def StageTestOKE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  let b := k j + stageStop (OK ω) k j
  let F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j
  let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
  (∀ i, k j ≤ i → i < b → i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
  (∀ X ∈ obs, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b →
    opNorm (gridPrimitive g γ (F X) ω k₁ k₂) ≤ tol) ∧
  ∀ X ∈ obsχ, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b → ∀ a a' : Site l,
    ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      (w i ⬝ᵥ (stageHess (F X i) (gridX g γ i ω) a a' *ᵥ w i) -
        (stageHess (F X i) (gridX g γ i ω) a a').trace)‖ ≤ tolχ

/-- The observables of the single-partition process are those of the `ℰ`-process for
`ℰ = stageCorrE c`. -/
theorem stageObsFn_eq_E (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) :
    stageObsFn E 𝔪 γ 𝔟 ρ m g c k = stageObsFnE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k := by
  funext ω j X i Z
  simp only [stageObsFn, stageObsFnE, stageLocal, stageLocalE, stageData_eq_E, stageRoot_eq_E,
    process_base_E]

/-- For a symmetric `ℰ`, the `ℰ`-process is the process of the one-cell family: the states at the
grid nodes. -/
theorem stageDataE_oneCell (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i := by
  have h : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  rw [stageData_eq_E, h]

/-- For a symmetric `ℰ`, the `ℰ`-process is the process of the one-cell family: the states before
the joins. -/
theorem stagePreE_oneCell (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j = stagePre E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j := by
  have h : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  unfold stagePre stagePreE stagePreOf stagePreOfE
  simp only [stagePreRoot_eq_E, process_base_E, h]

/-- The bundle (i)–(iv) at the incoming states of the ℰ-process. -/
def CorrHyp (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) (N : ℕ) (CJ Cc : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) : Prop :=
  CorrAdapted k ℰ ∧ CorrNormLe (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k) ℰ 𝔟 CJ N ∧
    CorrRange (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k) ℰ Cc N

/-- The run of stage `j` of the `ℰ`-process: the base flow of stage `j` from the root after the
jump at `k_j`, read at the grid node `i ≥ k_j`. -/
def stageRunE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) : Option (Site l → ℂ) :=
  baseRun (stageBaseE m.im ℰ ω (j + 1)) E γ ρ g ω (k j)
    (stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)) (i - k j)

/-- The state of the run of stage `j` at the grid node `i`. -/
def stageRunDataE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) : RespData l :=
  baseData (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 γ m.im (gridX g γ i ω, gridTime g i)
    ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).getD 0)

/-- One node of the run: the root at `i + 1` is the base step from the root at `i`. -/
theorem stageRunE_succ (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i) :
    stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j (i + 1) =
      (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).bind
        (baseStep (stageBaseE m.im ℰ ω (j + 1)) E γ ρ
          (gridX g γ (i + 1) ω, gridTime g (i + 1))) := by
  have h : i + 1 - k j = (i - k j) + 1 := by omega
  have h' : k j + (i - k j) + 1 = i + 1 := by omega
  simp only [stageRunE, h, baseRun, h']

/-- The last join of a node of stage `j` is `j`. -/
private theorem process_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- Inside stage `j` the run is the root of the `ℰ`-process. -/
theorem stageRunE_eq_root (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i)
    (h₂ : i < k (j + 1)) :
    stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i := by
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans h₁)
  simp only [stageRootE, hk0, ↓reduceIte, process_lastJoin hk h₁ h₂, stageRunE]

/-- At the next join the run is the root before the jump. -/
theorem stageRunE_eq_pre (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j (k (j + 1)) = stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (j + 1) := by
  simp only [stageRunE, stagePreRootE]

/-- Inside stage `j` the state of the run is the state of the `ℰ`-process. -/
theorem stageRunDataE_eq_data (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i)
    (h₂ : i < k (j + 1)) :
    stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i := by
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans h₁)
  simp only [stageRunDataE, stageDataE, hk0, ↓reduceIte, process_lastJoin hk h₁ h₂,
    stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω j i h₁ h₂]

/-- At the next join the state of the run is the state before the jump. -/
theorem stageRunDataE_eq_pre (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j (k (j + 1)) = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (j + 1) := by
  simp only [stageRunDataE, stageRunE_eq_pre, stagePreE, stagePreOfE]

/-- One base step reads the variance and the time only through the remaining variance. -/
private theorem process_step_time (H0 : Matrix (Site l) (Site l) ℂ) (E ρ γ γ' s s' : ℝ)
    (Z : Site l → ℝ) (ν₀ : Site l → ℂ) (h : remVar γ s = remVar γ' s') :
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

/-- Inside stage `j` a local observable of the stage tests is the base observable along the step
from the root of the run, at the variance `1/u` and the shifted time. -/
theorem stageObsFnE_eq_run (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i)
    (h₂ : i < k (j + 1)) (X : RespData l → Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ)
    (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) :
    stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j (fun _ d' => X d') i Z =
      baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ X
        ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).getD 0)
        (Z, gridTime g i + Real.log (1 / (𝔪 * γ))) := by
  have hv : remVar (1 / 𝔪) (gridTime g i + Real.log (1 / (𝔪 * γ))) =
      remVar γ (gridTime g i) := by
    unfold remVar
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity)]
    field_simp
  have hm : 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im := by rw [one_div_mul_eq_div, one_div_div]
  simp only [stageObsFnE, stageLocalE, baseObsFn, Anderson2D.Stage.baseData, baseData,
    process_step_time _ E ρ (1 / 𝔪) γ _ (gridTime g i) Z _ hv, hv, hm,
    stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω j i h₁ h₂]

end

section

variable {l : ℕ} [NeZero l]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The incoming state at join `j` is the positive solution: on a successful incoming root, `β > 0`
and `C⁻¹ = L − i` (the base `H₀^{(j)}` has real entries and the root has `Im ν > 0`), the
hypothesis of `jump_rest` at the join. -/
theorem stagePre_root (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hγ : 0 < γ) (hY : 0 < m.im) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hpre : (stagePreRoot E 𝔪 γ 𝔟 ρ m g c k ω j).isSome) :
    0 < (stagePre E 𝔪 γ 𝔟 ρ m g c k ω j).β ∧
    (stagePre E 𝔪 γ 𝔟 ρ m g c k ω j).C⁻¹ =
      (realL (stagePre E 𝔪 γ 𝔟 ρ m g c k ω j)).map Complex.ofReal -
        Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
  have h := Anderson2D.Stage.stagePre_root E γ⁻¹ 𝔟 ρ m g c k hk (inv_pos.2 hγ) hY ω j
    (by rwa [process_lib_preRoot] at hpre)
  rw [process_lib_pre, process_mass_C, process_mass_realL]
  exact h

end

end AndersonEdge
