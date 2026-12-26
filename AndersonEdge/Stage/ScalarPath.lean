module

public import AndersonEdge.Stage.ScalarTests
public import AndersonEdge.Stage.StageStart
public import Anderson2D.PathWarm.TwScalarPath

/-!
# The path of the scalar lines of the warm stage (§17.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

/-- The drift sum `∑_i Δs_i 𝓛X` of an observable along the run of stage `r` up to the node `e`, with
the generator at the variance `1/𝔪` and the time `s + log(1/(𝔪γ))` of the same state. -/
def scalarField_drift {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r e : ℕ) (X : RespData l → Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : ℂ :=
  ∑ i ∈ Finset.Ico (k r) e, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
    genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ X
      ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
      (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) a b

/-- The second-order sum `∑_i (v_i/2)(w_i·H_iw_i − tr H_i)` of an observable along the run of stage
`r` up to the node `e`. -/
def scalarField_chaos {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r e : ℕ) (X : RespData l → Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : ℂ :=
  ∑ i ∈ Finset.Ico (k r) e, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
    ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
        (fun _ d => X d) i) (gridX g γ i ω) a b *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
      (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i)
        (gridX g γ i ω) a b).trace)

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The scalar part of `Ordinary` at the state `d` and the time `s`, with the cap
`K𝔟^{−dExp/12}` of `J₀`, and `p_{k,x} ≤ C_p` at the integer widths. -/
abbrev Tw_ScalarOK (E 𝔪 γ 𝔟 CP C Δ Cp : ℝ) (m : ℂ) (d : RespData l) (s : ℝ) : Prop :=
  passDiagData_OK (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m)
    ((clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E 𝔪 γ m.im ((0 : Site l → ℝ), 0) fun _ => m).m) s m 𝔟 (Real.log 𝔪)
    (𝔪 / m.im * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp d

/-- The premises of the scalar path of §17.3 up to the join `j + 1` at one point: the stages, the
root of the start, the scalar tests of the stages `≤ j`, the joins `≤ j + 1` of §18.2, and the
bounds of a grid step with a good draw. -/
structure Tw_ScalarRun (E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (N j : ℕ) : Prop where
  /-- `C_p ≥ 1`. -/
  hCp : 1 ≤ Cp
  /-- The corrections are symmetric. -/
  hs : ∀ j ω, (ℰ j ω).IsSymm
  /-- The stage starts increase. -/
  hk : StrictMono k
  /-- The stage `j` exists. -/
  hj : j < N
  /-- The last stage ends on the grid. -/
  hkN : k N ≤ n
  /-- The last stage ends at `60 log 𝔪`. -/
  hsw : gridTime g (k N) = 60 * Real.log 𝔪
  /-- `L₀ ≥ 1`. -/
  hL₀ : 1 ≤ L₀
  /-- The stage lengths lie in `[L₀, 2L₀]`. -/
  hlen : ∀ r < N, L₀ ≤ gridTime g (k (r + 1)) - gridTime g (k r) ∧
    gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀
  /-- The root of the clean run at the first stage start. -/
  hroot0 : (rootPath E γ ρ m g ω (k 0)).isSome
  /-- The scalar tests of the stages `≤ j`. -/
  htests : ∀ r ≤ j, ω ∈ twScalarTests_family E 𝔪 γ 𝔟 ρ CP C Δ Cp L₀ m g k ℰ r
  /-- The joins `≤ j + 1` are solved. -/
  hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)
  /-- The active bounds of the joins `≤ j + 1`. -/
  hact : ∀ r ≤ j + 1, JumpActive' (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
    (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (𝔟 ^ (-bjExp))
  /-- The bounds of a step with a good draw. -/
  hstep : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
          (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ ∧
      C₁ * V ^ A₁ * (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)

/-- The node `i'` of stage `s ≤ j + 1` (the first node for `s = j + 1`), with the scalar part of
`Ordinary` and the passive bound at the nodes before `i'` and at the incoming states of
the joins `≤ s`. -/
structure Tw_ScalarAt (E 𝔪 γ 𝔟 ρ Δ CP C Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j s i' : ℕ) : Prop where
  /-- The stage index. -/
  hsj : s ≤ j + 1
  /-- The node is in the stage. -/
  hlo : k s ≤ i'
  /-- The node is in the stage or its end. -/
  hhi : i' ≤ k (s + 1)
  /-- For `s = j + 1` only the first node. -/
  hlast : s = j + 1 → i' = k s
  /-- The scalar part at the earlier nodes. -/
  hOrd : ∀ i, k 0 ≤ i → i < i' →
    Tw_ScalarOK E 𝔪 γ 𝔟 CP C Δ Cp m (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)
  /-- The scalar part at the incoming states. -/
  hOrdP : ∀ r ≤ s, Tw_ScalarOK E 𝔪 γ 𝔟 CP C Δ Cp m (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
    (gridTime g (k r))

/-- The part `[k_r, e]` of stage `r ≤ j` lies in the window and before the stopping index. -/
structure Tw_ScalarSeg (E 𝔪 γ 𝔟 ρ Δ CP C Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j r e : ℕ) : Prop where
  /-- The stage index. -/
  hrj : r ≤ j
  /-- The part starts at the stage start. -/
  hre : k r ≤ e
  /-- The part ends in the stage. -/
  her : e ≤ k (r + 1)
  /-- The part ends on the grid. -/
  hen : e ≤ n
  /-- The times lie in the window. -/
  htime : ∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪
  /-- The node condition before the end. -/
  hord : ∀ i, k r ≤ i → i < e → passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i
  /-- The stop lies beyond the end. -/
  hstop : e - k r ≤ stageStop (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω) k r

/-- A shorter part of a stage. -/
theorem Tw_ScalarSeg.cut {E 𝔪 γ 𝔟 ρ Δ CP C Cp : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {j r e e' : ℕ}
    (S : Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e) (h1 : k r ≤ e') (h2 : e' ≤ e) :
    Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e' :=
  ⟨S.hrj, h1, h2.trans S.her, h2.trans S.hen, fun i hi => S.htime i (hi.trans h2),
    fun i hi hie => S.hord i hi (by omega), (Nat.sub_le_sub_right h2 _).trans S.hstop⟩

end

section

variable {l : ℕ} [NeZero l]

/-- The steps of a good draw on a mesh `≤ L^{−4(A₁+a_ρ+40)}`: the step lies in both
correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
theorem tw_scalar_steps {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {γ L K C₁ A₁ aρ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1)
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
          L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) :=
  rowNode_steps g ω (𝔪 := 1) le_rfl hγ (by simpa using hγ1) hL hK hC₁ hA₁ haρ h1 h2 hmesh

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The data of a node of stage `r` under the stop (§17.3), on the step ball of radius given by
`l²`: the continuation branch and its caps, both at the variance `1/𝔪` and the time `s +
log(1/(𝔪γ))` of the same state, the positive solution and the sizes of `Q`, `y`, `J₀/K`, the gap of
the Laplacian, and `U_s/2 ≼ 𝒦 ≼ 2U_s`. -/
theorem tw_scalar_bundle {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp : ℝ} {m : ℂ}
    (h : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m) (hCp : 1 ≤ Cp) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i) :
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
    let ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀
    let U := stepTestBound_U ((l : ℝ) ^ 2) ρ p
    let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
    let Kd := offConstInv d.Lap
    BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p ∧
      Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p = d ∧
      (∀ q ∈ U, baseStep H0 E (1 / 𝔪) ρ q ν₀ = some (ν q)) ∧
      (∃ T, BaseExpand_Prim H0 E (1 / 𝔪) ν U ((l : ℝ) ^ 2) T) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) ∧ d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧
      0 ≤ d.J 0 / d.m ∧ IsUnit (d.Lap + constProj).det ∧
      (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome ∧
      InvBound (branchData' H0 𝔪 E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) ∧
      FieldCap (branchData' H0 𝔪 E (1 / 𝔪) (fun _ => ν₀) p) ((l : ℝ) ^ 2) ∧
      IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (d.Lap *ᵥ f)) ∧
      LoewnerLe 0 Kd ∧ LoewnerLe ((1 / 2 : ℝ) • stepTestBound_Uref E 𝔪 γ m (gridTime g i)) Kd ∧
      LoewnerLe Kd ((2 : ℝ) • stepTestBound_Uref E 𝔪 γ m (gridTime g i)) := by
  intro H0 ν₀ p ν U d Kd
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, h15, h16, h17⟩ :=
    tw_scalar_node hCd hA hbr h hCp g ℰ k ω hs hk r i hji hij ht hord
  exact ⟨h3, h4, h5, ⟨_, h6⟩, h7, h8, fun x => ⟨by linarith [(h9 x).1], by linarith [(h9 x).2]⟩,
    h10, h11, h13, h1, by simpa only [one_div_one_div] using h2.inv,
    by simpa only [one_div_one_div] using h2.cap, h2.root, h12, h15, h16, h17⟩

/-- On the scalar path every run of a stage up to the stage of the node `i'` succeeds up to `i'`,
and the stopping index of each of these stages lies beyond `i'`. -/
theorem tw_scalar_path {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ C₁ A₁ : ℝ} {m : ℂ}
    (h : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m) {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j s i' : ℕ}
    (R : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
    (P : Tw_ScalarAt E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j s i') :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (r ≤ j → Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r (min (k (r + 1)) i')) := by
  obtain ⟨hCp, hs, hk, hjN, hkN, hsw, -, -, hstart, hts, hjump, -, hstep⟩ := R
  obtain ⟨hsj, hlo, hhi, hlast, hOrd, -⟩ := P
  have hdraw := fun r hr => (hts r hr).1.1
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hi'j : i' ≤ k (j + 1) := by
    rcases hsj.lt_or_eq with h' | h'
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h', h']
  have hi'N : i' ≤ k N := hi'j.trans (hk.monotone (by omega))
  have htime : ∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    hsw ▸ stb_time_mono g (hi.trans hi'N)
  suffices H : ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤
        stageStop (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω) k r from
    ⟨hi'N.trans hkN, htime, fun r hr => ⟨(H r hr).1, fun hrj => ⟨hrj,
      le_min (hk.monotone (Nat.le_succ r)) ((hk.monotone hr).trans hlo), min_le_left _ _,
      (min_le_right _ _).trans (hi'N.trans hkN), fun i hi => htime i (hi.trans (min_le_right _ _)),
      (H r hr).2.1, (H r hr).2.2⟩⟩⟩
  -- one stage from the success at its first node
  have hstage : ∀ r ≤ s, (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).isSome →
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤
        stageStop (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω) k r := by
    intro r hr h0
    have hkr : k r ≤ i' := (hk.monotone hr).trans hlo
    have hkr1 : k r < k (r + 1) := hk (Nat.lt_add_one r)
    have hOK : ∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome →
        passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i := by
      intro i hi hlt hsome
      refine ⟨?_, hOrd i ((hk.monotone (Nat.zero_le r)).trans hi) (by omega)⟩
      rwa [← stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hi (by omega)]
    have key : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        ∀ i₁, k r ≤ i₁ → i₁ ≤ i → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₁).isSome := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _ i₁ h1 h2
        rw [le_antisymm h2 h1]
        exact h0
      | succ i hi ih =>
        intro hle i₁ h1 h2
        have ih' := ih (by omega)
        rcases h2.lt_or_eq with h2 | h2
        · exact ih' i₁ h1 (by omega)
        subst h2
        have hir : i < k (r + 1) := by omega
        have hii : i < i' := by omega
        have hrj : r ≤ j := by
          by_contra hrj
          have hrs : r = s := by omega
          have := hlast (by omega)
          rw [← hrs] at this
          omega
        have hord : ∀ i₂, k r ≤ i₂ → i₂ ≤ i →
            passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i₂ :=
          fun i₂ h3 h4 => hOK i₂ h3 (by omega) (ih' i₂ h3 h4)
        have hstop : i + 1 - k r ≤
            stageStop (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω) k r :=
          tw_scalar_le_stop (by omega) fun r' hr' => hord (k r + r') (by omega) (by omega)
        have hin : i < n := by omega
        have hd := hdraw r hrj i hi (by omega) hin
        have hb := tw_scalar_bundle h hCp g ℰ k ω hs hk r i hi hir (htime i hii.le)
            (hord i hi le_rfl)
        obtain ⟨-, -, hbs, -⟩ := hb
        have hmem : (gridX g γ (i + 1) ω, gridTime g (i + 1) + Real.log (1 / (𝔪 * γ))) ∈
            stepTestBound_U ((l : ℝ) ^ 2) ρ
              (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) := by
          change ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
            |(gridTime g (i + 1) + Real.log (1 / (𝔪 * γ))) -
              (gridTime g i + Real.log (1 / (𝔪 * γ)))| < _
          rw [add_sub_add_right_eq_sub,
            abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
          refine (hstep i hin hd).1.trans_le ?_
          have hl1 : (0 : ℝ) < (l : ℝ) ^ 2 := by
            have : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
            positivity
          have := h.hρ
          have := Real.rpow_le_rpow_of_nonpos hl1 h.hlV (show (-18 : ℝ) ≤ 0 by norm_num)
          gcongr
        have h5 := hbs _ hmem
        obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 (ih' i hi le_rfl)
        rw [hν₀, Option.getD_some] at h5
        rw [stageRunE_succ E 𝔪 γ 𝔟 ρ m g ℰ k ω r i hi, hν₀, Option.bind_some,
          (baseStep_shift h𝔪0 h.hγ _ E m.im ρ (fun d => diagonal d.ν) ν₀ _ _).1, h5]
        rfl
    have hsome : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome :=
      fun i hi hle => key i hi hle i hi le_rfl
    refine ⟨hsome, fun i hi hlt => hOK i hi hlt (hsome i hi hlt.le), ?_⟩
    refine tw_scalar_le_stop (by omega) fun r' hr' => ?_
    exact hOK (k r + r') (by omega) (by omega) (hsome _ (by omega) (by omega))
  -- the success at the first node of each stage
  have hfirst : ∀ r ≤ s, (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).isSome := hstart
      rw [rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω 0 hroot (hjump 0 (by omega))]
      rfl
    | succ r ih =>
      intro hr
      have h1 := (hstage r (by omega) (ih (by omega))).1
      have h2 : k (r + 1) ≤ i' := (hk.monotone hr).trans hlo
      have hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact h1 _ (hk.monotone (Nat.le_succ r)) (le_min le_rfl h2)
      rw [rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1) hroot (hjump (r + 1) (by omega))]
      rfl
  exact fun r hr => hstage r hr (hfirst r hr)

/-- The draws before the stopping index obey the bound of the tests. -/
theorem tw_scalar_draw {E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
    (R : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
    (S : Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e) (i : ℕ) (hi : k r ≤ i) (hie : i < e) :
    ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)) :=
  (R.htests r S.hrj).1.1 i hi (by have := S.hstop; omega) (by have := S.hen; omega)

end

section

variable {l : ℕ} [NeZero l]

/-- Telescoping along the run of stage `r` from its first node: the change of a tracked observable
is the drift plus the primitive plus the second-order sum of the stage, up to `l^{−6}` times the
elapsed time. -/
def Tw_ScalarTele (C₁ A₁ : ℝ) : Prop :=
  ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
    {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
    (_ : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
    (_ : Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e),
    ∀ X ∈ baseObs (l := l) 0, ∀ a b : Site l,
      ‖X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e) a b -
          X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) a b -
          scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b -
          gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω (k r) e
            a b -
          scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b‖ ≤
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g e - gridTime g (k r))

/-- The telescoping holds for some constants `C₁ ≥ 1`, `A₁ ≥ 0` of the step bounds. -/
theorem tw_scalar_tele : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ Tw_ScalarTele C₁ A₁ := by
  obtain ⟨Cd, A, -, -, hbr⟩ := Anderson2D.Stage.baseStep_branch (4 / 3) (by norm_num)
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := Anderson2D.Stage.baseStep_expand (4 / 3) (by norm_num) 0
  refine ⟨C₁, A₁, hC₁, hA₁, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ m h g ℰ k ω N j r e R S X hX a b
  have hdr := tw_scalar_draw R S
  obtain ⟨-, hre, her, hen, htime, hord, -⟩ := S
  have hs := R.hs
  have hk := R.hk
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hγ : 0 < γ := h.hγ
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hY : 0 < m.im := h.hY0
  set c : ℝ := Real.log (1 / (𝔪 * γ)) with hc
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  have hH : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (r + 1)
  set ν : ℕ → Site l → ℂ := fun i => (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0 with hν
  set p : ℕ → (Site l → ℝ) × ℝ := fun i => (gridX g γ i ω, gridTime g i + c) with hp
  set F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) with hF
  set w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ) with hw
  have hdata : ∀ i, stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i =
      Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im (p i) (ν i) := fun i =>
    baseData_shift h𝔪0 hγ H0 E m.im (gridX g γ i ω) (gridTime g i) (ν i)
  -- the summand of the primitive at node `i`
  let P : ℕ → Matrix (Site l) (Site l) ℂ := fun i =>
    ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • ∑ y, ((drawAt ω i y : ℝ) : ℂ) •
      of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)
  -- the error of the expansion at node `i`
  let T : ℕ → ℂ := fun i =>
    X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) a b -
      X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) a b -
      ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
        genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X (ν i)) (p i) a b -
      P i a b -
      ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
          (stageHess (F i) (gridX g γ i ω) a b).trace)
  have hnodeT : ∀ i ∈ Finset.Ico (k r) e, ‖T i‖ ≤
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have hin : i < n := by omega
    have hik : i < k (r + 1) := by omega
    have ht := htime i hi2.le
    have hsi : gridTime g i ≤ gridTime g (i + 1) := stb_time_mono g (Nat.le_succ i)
    have hshift := fun t : ℝ => (remVar_shift h𝔪0 hγ h.hγ𝔪 t).2
    have hβV : (remVar (1 / 𝔪) (p i).2)⁻¹ ≤ V := by
      change (remVar (1 / 𝔪) (gridTime g i + c))⁻¹ ≤ V
      rw [← hshift]
      exact (h.hgap _ (stb_time_nonneg g i) ht).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsome, hinv, hcap, hroot, hlap, -⟩ :=
      tw_scalar_bundle h R.hCp g ℰ k ω hs hk r i hi1 hik ht (hord i hi1 hi2)
    have hinv' : InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν i) (p i))
        (4 / 3) := by
      rw [one_div_one_div]
      exact hinv
    have hcap' : FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν i) (p i)) V := by
      rw [one_div_one_div]
      exact fun x => (hcap x).trans h.hlV
    have hlap' : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im (p i) (ν i)).Lap *ᵥ f) := by
      intro f
      rw [← hdata i]
      exact hlap f
    have hd := hdr i hi1 hi2
    have hball : ‖(p (i + 1)).1 - (p i).1‖ + ((p (i + 1)).2 - (p i).2) <
        1 / C₁ * V ^ (-A₁) * ρ := by
      change ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
        ((gridTime g (i + 1) + c) - (gridTime g i + c)) < _
      rw [add_sub_add_right_eq_sub]
      exact (R.hstep i hin hd).2.1
    have hsi' : (p i).2 ≤ (p (i + 1)).2 := by
      change gridTime g i + c ≤ gridTime g (i + 1) + c
      linarith
    set Fb := baseObsFn H0 E (1 / 𝔪) m.im ρ X (ν i) with hFb
    have e : ‖Fb (p (i + 1)) a b - Fb (p i) a b -
        (((p (i + 1)).2 - (p i).2 : ℝ) : ℂ) * genM (1 / 𝔪) Fb (p i) a b -
        (∑ y, (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ) * comparisonStep_lin Fb (p i) y a b) -
        ((1 / 2 : ℂ) * ((fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb (p i) a b *ᵥ fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ))) -
          (((remVar (1 / 𝔪) (p i).2 - remVar (1 / 𝔪) (p (i + 1)).2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb (p i) a b).trace)‖ ≤
        C₁ * V ^ A₁ * (‖(p (i + 1)).1 - (p i).1‖ ^ 3 + ((p (i + 1)).2 - (p i).2) ^ (3 / 2 : ℝ)) :=
      hexp l H0 E (1 / 𝔪) m.im V ρ (p i) (p (i + 1)) (ν i) hH hγ' hY h.hVγ h.hγV h.hVY h.hYV
        h.hlV hβV hroot hinv' hcap' hlap' h.hρ h.hρV hsi' hball X hX a b
    -- the step from the root at its own point returns the root
    have hown : (baseStep H0 E (1 / 𝔪) ρ (p i) (ν i)).getD 0 = ν i :=
      (hbr l H0 E (1 / 𝔪) V ρ (p i) (ν i) hH hγ' h.hlV hβV hroot hinv' hcap' h.hρ h.hρV).2.2.1
    have hrun : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = some (ν i) := by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      simp only [ν, hv, Option.getD_some]
    have hFp : Fb (p i) = X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) := by
      rw [hdata i]
      simp only [hFb, baseObsFn, hown]
    have hFp' : Fb (p (i + 1)) = X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) := by
      have h1 : ν (i + 1) = (baseStep H0 E (1 / 𝔪) ρ (p (i + 1)) (ν i)).getD 0 := by
        change (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)).getD 0 = _
        rw [stageRunE_succ E 𝔪 γ 𝔟 ρ m g ℰ k ω r i hi1, hrun, Option.bind_some,
          (baseStep_shift h𝔪0 hγ _ E m.im ρ X (ν i) _ _).1]
      rw [hdata (i + 1), h1]
      simp only [hFb, baseObsFn]
    have hfun : (fun Z => Fb (Z, (p i).2)) = F i := by
      funext Z
      exact (stageObsFnE_eq_run E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hi1 hik X Z h𝔪0 hγ).symm
    -- the linear term is the summand of the primitive
    have hdZ : ∀ y, ((p (i + 1)).1 y - (p i).1 y : ℝ) =
        Real.sqrt (g.stepVarN γ i) * drawAt ω i y :=
      fun y => congrFun (gridX_succ_sub g γ i hin ω) y
    have hfab : (fun Z => F i Z a b) = fun Z => Fb (Z, (p i).2) a b := by
      rw [← hfun]
    have hlin : (∑ y, (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ) * comparisonStep_lin Fb (p i) y a b) =
        P i a b := by
      simp only [P, Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hl : comparisonStep_lin Fb (p i) y a b =
          fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1) := by
        rw [hfab]
        rfl
      rw [hl, hdZ y]
      push_cast
      ring
    -- the quadratic term is the summand of the second-order sum
    have hv : g.stepVarN γ i = remVar (1 / 𝔪) (p i).2 - remVar (1 / 𝔪) (p (i + 1)).2 := by
      change _ = remVar (1 / 𝔪) (gridTime g i + c) - remVar (1 / 𝔪) (gridTime g (i + 1) + c)
      rw [← hshift, ← hshift]
      have e1 : (⟨i, hin⟩ : Fin n).castSucc = ⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩ :=
        Fin.ext (by simp [Nat.min_eq_left hin.le])
      have e2 : (⟨i, hin⟩ : Fin n).succ =
          ⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right (i + 1) n)⟩ :=
        Fin.ext (by simp [Nat.min_eq_left (Nat.succ_le_of_lt hin)])
      simp only [GridNodes.stepVarN, hin, ↓reduceDIte, GridNodes.stepVar, gridTime, e1, e2]
    have hv0 : 0 ≤ g.stepVarN γ i := (stb_stepVar_pos g hγ hin).le
    have hHq : stageHess (F i) (gridX g γ i ω) a b = comparisonStep_quad Fb (p i) a b := by
      rw [← hfun]
      rfl
    have hdZv : (fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ)) =
        ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • w i := by
      funext y
      rw [hdZ y, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    have hsq : ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) * ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) =
        ((g.stepVarN γ i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    have hquad : (1 / 2 : ℂ) * ((fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb (p i) a b *ᵥ fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ))) -
          (((remVar (1 / 𝔪) (p i).2 - remVar (1 / 𝔪) (p (i + 1)).2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb (p i) a b).trace =
        ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
            (stageHess (F i) (gridX g γ i ω) a b).trace) := by
      rw [hdZv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hHq, ← hv,
        smul_eq_mul, smul_eq_mul]
      push_cast
      linear_combination (1 / 2 : ℂ) *
        (w i ⬝ᵥ (comparisonStep_quad Fb (p i) a b *ᵥ w i)) * hsq
    have hdt : (p (i + 1)).2 - (p i).2 = gridTime g (i + 1) - gridTime g i :=
      add_sub_add_right_eq_sub _ _ _
    have hT : T i = Fb (p (i + 1)) a b - Fb (p i) a b -
        (((p (i + 1)).2 - (p i).2 : ℝ) : ℂ) * genM (1 / 𝔪) Fb (p i) a b -
        (∑ y, (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ) * comparisonStep_lin Fb (p i) y a b) -
        ((1 / 2 : ℂ) * ((fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb (p i) a b *ᵥ fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ))) -
          (((remVar (1 / 𝔪) (p i).2 - remVar (1 / 𝔪) (p (i + 1)).2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb (p i) a b).trace) := by
      rw [hFp, hFp', hlin, hquad, hdt]
    rw [hT]
    refine e.trans ?_
    rw [hdt]
    exact (R.hstep i hin hd).2.2
  have htel : (∑ i ∈ Finset.Ico (k r) e,
        X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) a b) -
      (∑ i ∈ Finset.Ico (k r) e, X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) a b) =
      X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e) a b -
        X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) a b := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_Ico_sub (fun i => X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) a b) hre
  have hgp : gridPrimitive g γ F ω (k r) e a b = ∑ i ∈ Finset.Ico (k r) e, P i a b := by
    unfold gridPrimitive
    rw [Matrix.sum_apply]
  have hsum : X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e) a b -
      X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) a b -
      scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b -
      gridPrimitive g γ F ω (k r) e a b -
      scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b = ∑ i ∈ Finset.Ico (k r) e, T i := by
    have hdrift : scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b =
        ∑ i ∈ Finset.Ico (k r) e, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
          genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X (ν i)) (p i) a b := rfl
    have hchaos : scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b =
        ∑ i ∈ Finset.Ico (k r) e, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
            (stageHess (F i) (gridX g γ i ω) a b).trace) := rfl
    simp only [T, Finset.sum_sub_distrib]
    rw [htel, hgp, hdrift, hchaos]
  rw [hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hnodeT).trans_eq ?_)
  rw [← Finset.mul_sum, stb_tele (fun i => gridTime g i) hre]

/-- The drift of a diagonal entry of `ν` at a node of a stage is at most
`(3/2)C(1 + log l)𝔟^{−dExp/24}`. -/
private theorem scalarPath_node_field : ∃ Cord : ℝ, 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp : ℝ} {m : ℂ}
      (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m) (_ : 1 ≤ Cp) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r i : ℕ, k r ≤ i → i < k (r + 1) → gridTime g i ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i → ∀ x : Site l,
      ‖genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal d.ν) ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) x x‖ ≤
        3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) := by
  obtain ⟨Cord, hCord, Hord⟩ := ord_basic
  refine ⟨Cord, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp m h hCp g ℰ k ω hs hk r i hji hij ht hord x
  have hY0 : 0 < m.im := h.hY0
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  obtain ⟨hst, hbd, -, -, hRSd, hQ, hy, hε, -⟩ :=
    tw_scalar_bundle h hCp g ℰ k ω hs hk r i hji hij ht hord
  have hv := (Hord l _ hRSd hQ (1 / 2) le_rfl (fun x => by
    constructor <;> linarith [(hy x).1, (hy x).2])).1 x
  have hco := (baseBranch_coeff hst x x).2
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
  have hfun : (fun q => baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀ q x x) =
      fun q => ν q x / (m.im : ℂ) := by
    funext q
    simp only [baseObsFn, Anderson2D.Stage.baseData, diagonal_apply_eq, hν, stepTestBound_nu]
  obtain ⟨-, -, -, -, hbr, hpU, -, -⟩ := hst
  have h2 : ContDiffAt ℝ 2 (fun Z => ν (Z, p.2) x) p.1 := by
    have h3 : ContDiffAt ℝ 3 ν p := hbr.2.1.contDiffAt (hbr.1.mem_nhds hpU)
    have h4 : ContDiffAt ℝ 3 (fun Z => ν (Z, p.2)) p.1 :=
      h3.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    exact (contDiffAt_pi.1 h4 x).of_le (by norm_num)
  have hgen : gen (1 / 𝔪) (fun q => ν q x / (m.im : ℂ)) p =
      gen (1 / 𝔪) (fun q => ν q x) p / (m.im : ℂ) := by
    have h5 : (fun Z => ν (Z, p.2) x / (m.im : ℂ)) =
        fun Z => ((m.im : ℂ))⁻¹ • ν (Z, p.2) x := by
      funext Z
      rw [smul_eq_mul, div_eq_inv_mul]
    have h6 : iteratedFDeriv ℝ 2 (fun Z => ((m.im : ℂ))⁻¹ • ν (Z, p.2) x) p.1 =
        ((m.im : ℂ))⁻¹ • iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 :=
      iteratedFDeriv_const_smul_apply' h2
    unfold gen
    rw [deriv_div_const, h5, h6]
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hyx : d.y x = (ν p x).im / m.im := by
    change (d.ν x).im = _
    have h6 : d.ν x = ν p x / (m.im : ℂ) := by
      rw [← hbd]
      rfl
    rw [h6, Complex.div_ofReal_im]
  have hval : genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀) p x x =
      (d.y x : ℂ) * d.v x := by
    change gen (1 / 𝔪) (fun q => baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀ q x x) p
      = _
    rw [hfun, hgen, hco, hbd, hyx]
    push_cast
    ring
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hyb : |d.y x| ≤ 3 / 2 := by
    have := hy x
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩
  have hsq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
    refine (Real.sqrt_le_sqrt hε).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
    ring_nf
  have hlog : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  exact mul_le_mul hyb (hv.trans (mul_le_mul_of_nonneg_left hsq
    (mul_nonneg hCord.le (by linarith)))) (norm_nonneg _) (by norm_num)

/-- The telescoping of a diagonal entry of `ν` along a stage:
`‖Δν_x‖ ≤ ((3/2)C(1 + log l)𝔟^{−dExp/24} + l^{−6})Δs + 𝔟^{−dExp/100} + l^{−8}`. -/
private theorem scalarPath_field_stage {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) :
    ∃ Cord : ℝ, 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ : ℝ} {m : ℂ}
      (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
      (_ : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
      (_ : Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e) (x : Site l),
      ‖(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e).ν x -
          (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν x‖ ≤
        (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) *
            (gridTime g e - gridTime g (k r)) +
          (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) := by
  obtain ⟨Cord, hCord, hnode⟩ := scalarPath_node_field
  refine ⟨Cord, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ m h g ℰ k ω N j r e R S x
  have htest := (R.htests r S.hrj).1
  have htele' := htele l h R S
  obtain ⟨-, hre, her, hen, htime, hord, hstop⟩ := S
  have hXmem : (fun d : RespData l => diagonal d.ν) ∈ baseObs (l := l) 0 := Or.inl rfl
  have htel := htele' _ hXmem x x
  have hprim := htest.2.1 (fun _ d => diagonal d.ν)
    (by simp [twScalarTests_obs]) (k r) e le_rfl hre (by omega)
  have hchaos : ‖scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x‖ ≤
      ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) :=
    htest.2.2 (fun _ d => diagonal d.ν)
      (by simp [twScalarTests_obs]) (k r) e le_rfl hre (by omega) x x
  have hprim' : ‖gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal d.ν)) ω (k r) e x x‖ ≤ 𝔟 ^ (-(dExp / 100)) :=
    (tw_scalar_entry_le_opNorm _ x x).trans hprim
  have hdrift : ‖scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x‖ ≤
      3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) *
        (gridTime g e - gridTime g (k r)) := by
    unfold scalarField_drift
    refine (norm_sum_le _ _).trans ?_
    rw [← stb_tele (fun i => gridTime g i) hre, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have h0i : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0i,
      mul_comm (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))))]
    refine mul_le_mul_of_nonneg_left ?_ h0i
    exact hnode l h R.hCp g ℰ k ω R.hs R.hk r i hi1 (by omega) (htime i (by omega))
        (hord i hi1 hi2) x
  simp only [diagonal_apply_eq] at htel
  have htri : ∀ z a b c : ℂ, ‖z‖ ≤ ‖z - a - b - c‖ + ‖a‖ + ‖b‖ + ‖c‖ := by
    intro z a b c
    have e : z = (z - a - b - c) + a + b + c := by ring
    calc ‖z‖ = ‖(z - a - b - c) + a + b + c‖ := by rw [← e]
      _ ≤ _ := norm_add₄_le
  refine (htri _ (scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x)
    (gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal d.ν)) ω (k r) e x x)
    (scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x)).trans ?_
  rw [add_mul]
  linarith

/-- Induction over the stages of the prefix: the start bound, then a jump and a stage step for
every stage. -/
private theorem scalarPath_induct (s : ℕ) (A B P : ℕ → ℂ) (τ σ : ℕ → ℝ) (c : ℂ) {δ₀ J a b : ℝ}
    (hP0 : ‖P 0 - c‖ ≤ δ₀) (hP : ∀ r < s, P (r + 1) = B r ∧ σ r = τ (r + 1))
    (hj : ∀ r ≤ s, ‖A r - P r‖ ≤ J) (hst : ∀ r ≤ s, ‖B r - A r‖ ≤ a * (σ r - τ r) + b) :
    ∀ r ≤ s, ‖B r - c‖ ≤ δ₀ + a * (σ r - τ 0) + (J + b) * (r + 1) := by
  have htri : ∀ z u v w : ℂ, ‖z - w‖ ≤ ‖z - u‖ + ‖u - v‖ + ‖v - w‖ := by
    intro z u v w
    have e : z - w = (z - u) + (u - v) + (v - w) := by ring
    rw [e]
    exact norm_add₃_le
  intro r
  induction r with
  | zero =>
    intro hr
    have h1 := hj 0 hr
    have h2 := hst 0 hr
    have h4 := htri (B 0) (A 0) (P 0) c
    push_cast
    linarith
  | succ r ih =>
    intro hr
    have h0 := ih (by omega)
    obtain ⟨e1, e2⟩ := hP r (by omega)
    have h1 := hj (r + 1) hr
    have h2 := hst (r + 1) hr
    have h4 := htri (B (r + 1)) (A (r + 1)) (P (r + 1)) c
    have h5 : ‖P (r + 1) - c‖ ≤ δ₀ + a * (τ (r + 1) - τ 0) + (J + b) * (r + 1) := by
      rw [e1, ← e2]
      exact h0
    push_cast
    nlinarith

/-- The field line along the path: `‖ν − m/Y‖_∞ ≤ δ₀ + ε` at the state of stage `s` at the node
`i'`, where `δ₀` bounds the start and `ε` the drift over the window and the jumps and tests of its
stages. -/
theorem tw_scalar_field_path {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) :
    ∃ Cord : ℝ, 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ δ₀ ε : ℝ} {m : ℂ}
      (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j s i' : ℕ}
      (_ : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
      (_ : Tw_ScalarAt E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j s i'),
      (∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ δ₀) →
      𝔟 ≤ (l : ℝ) ^ 2 →
      (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) *
          (60 * Real.log 𝔪) +
        (3 / 2 * tStar 𝔟 + (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))) *
          (60 * Real.log 𝔪 + 1) ≤ ε →
      ∀ x, ‖(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').ν x - m / (m.im : ℂ)‖ ≤ δ₀ + ε := by
  obtain ⟨Cord, hCord, hstage⟩ := scalarPath_field_stage htele
  refine ⟨Cord, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ δ₀ ε m h g ℰ k ω N j s i' R P hfield0 h𝔟L
    hsmall x
  obtain ⟨hi'n, htime, hpath⟩ := tw_scalar_path h R P
  have hNT := tw_scalar_stages g k R.hL₀ R.hlen N le_rfl
  rw [R.hsw] at hNT
  have hNT' : (N : ℝ) ≤ 60 * Real.log 𝔪 := by linarith [stb_time_nonneg g (k 0)]
  have hs := R.hs
  have hk := R.hk
  have hj := R.hj
  have hjump := R.hjump
  obtain ⟨hsj, hlo, hhi, hlast, -, hOrdP⟩ := P
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have hY0 : 0 < m.im := h.hY0
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := lt_trans (by linarith) (lt_of_lt_of_le h𝔟1 h𝔟L)
  set β : ℝ := 𝔟 ^ (-(dExp / 100)) with hβ
  obtain ⟨-, -, htS0, -⟩ := tw_scalar_beta h𝔟1 h𝔟L
  have hβ0 : 0 ≤ β := Real.rpow_nonneg (by linarith) _
  set aF : ℝ := 3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ)) with haF
  set bF : ℝ := β + L ^ (-(4 : ℝ)) with hbF
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have haF0 : 0 ≤ aF := by
    have h1 : 0 ≤ 𝔟 ^ (-(dExp / 24)) := Real.rpow_nonneg (by linarith) _
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hCord.le (by linarith)) h1)) (Real.rpow_nonneg hL0.le _)
  have hbF0 : 0 ≤ 3 / 2 * tStar 𝔟 + bF :=
    add_nonneg (mul_nonneg (by norm_num) htS0) (add_nonneg hβ0 (Real.rpow_nonneg hL0.le _))
  have hker : ∀ r ≤ s, k r ≤ min (k (r + 1)) i' := fun r hr =>
    le_min (hk.monotone (Nat.le_succ r)) ((hk.monotone hr).trans hlo)
  have hjumpb : ∀ r ≤ s, ‖(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν x -
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).ν x‖ ≤ 3 / 2 * tStar 𝔟 := by
    intro r hr
    have hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome := by
      cases r with
      | zero => exact R.hroot0
      | succ r =>
        rw [← stageRunE_eq_pre]
        exact (hpath r (by omega)).1 _ (hk.monotone (Nat.le_succ r))
          (le_min le_rfl ((hk.monotone hr).trans hlo))
    have hpost := rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω r hroot (hjump r (by omega))
    have e1 : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν x =
        (jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x := by
      simp only [stageRunDataE, hpost, Option.getD_some, AndersonEdge.baseData]
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hY0.ne')]
    rw [e1]
    refine (tw_scalar_jump_nu _ _ (hjump r (by omega)) x).trans ?_
    have hy := abs_le.1 ((tw_scalar_y hY0 (hOrdP r hr).1.1 x).trans h.hΔ)
    have hyb : |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x| ≤ 3 / 2 :=
      abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact mul_le_mul_of_nonneg_right hyb htS0
  have hst' : ∀ r ≤ s,
      ‖(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')).ν x -
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν x‖ ≤
      aF * (gridTime g (min (k (r + 1)) i') - gridTime g (k r)) + bF := by
    intro r hr
    rcases (hker r hr).eq_or_lt with h0 | h0
    · rw [← h0, sub_self, norm_zero, sub_self, mul_zero, zero_add]
      exact add_nonneg hβ0 (Real.rpow_nonneg hL0.le _)
    have hrj : r ≤ j := by
      by_contra hc
      have hrs : r = s := by omega
      have h1 := hlast (by omega)
      rw [← hrs] at h1
      have h2 := min_le_right (k (r + 1)) i'
      omega
    exact hstage l h R ((hpath r hr).2 hrj) x
  have hind := scalarPath_induct s
    (fun r => (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν x)
    (fun r => (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')).ν x)
    (fun r => (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).ν x)
    (fun r => gridTime g (k r)) (fun r => gridTime g (min (k (r + 1)) i'))
    (m / (m.im : ℂ)) (hfield0 x)
    (fun r hr => by
      have e : min (k (r + 1)) i' = k (r + 1) :=
        min_eq_left ((hk.monotone hr).trans hlo)
      rw [e]
      exact ⟨by rw [stageRunDataE_eq_pre], rfl⟩)
    hjumpb hst' s le_rfl
  have hes : min (k (s + 1)) i' = i' := min_eq_right hhi
  rw [hes] at hind
  have hsN : (s : ℝ) + 1 ≤ 60 * Real.log 𝔪 + 1 := by
    have : (s : ℝ) ≤ N := by exact_mod_cast le_trans hsj hj
    linarith
  have h1 : aF * (gridTime g i' - gridTime g (k 0)) ≤ aF * (60 * Real.log 𝔪) :=
    mul_le_mul_of_nonneg_left (by
      linarith [htime i' le_rfl, stb_time_nonneg g (k 0)]) haF0
  have h2 := mul_le_mul_of_nonneg_left hsN hbF0
  linarith

end

end AndersonEdge
