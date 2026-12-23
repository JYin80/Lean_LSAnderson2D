module

public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Evol.LateSmoothSteps

/-!
# The stage step of the `ℰ`-process in window form

Along the run of a stage of the `ℰ`-process, the change of `Q` or `𝒫^♮` over one node is
`Δs(−X + X²)` plus the summands of the primitive and of the second-order sum of the stage tests,
up to the third-order remainder of the base step and the drift error `ΔsC(1 + log l)√ε`; in the
form of the step hypothesis of the flow comparison on a window. The one-cell transfers of the
roots and of the smoothing tests.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- For a symmetric `ℰ`, the `ℰ`-process is the process of the one-cell family: the roots at
the grid nodes. -/
theorem stageRootE_oneCell (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i := by
  have h : stageCorrE (oneCell ℰ) = ℰ := funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  rw [stageRoot_eq_E, h]

/-- The martingale part of the node `i` of stage `j` for the observable `O`: the summand of the
primitive and the summand of the second-order sum of the stage tests. -/
def smStepN (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ)
    (i : ℕ) : Matrix (Site l) (Site l) ℂ :=
  let γ := 1 / 𝔪
  let F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j (fun _ d => O d)
  let w : Site l → ℂ := fun y => ((drawAt ω i y : ℝ) : ℂ)
  gridPrimitive g γ F ω i (i + 1) +
    of fun a b => ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      (w ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w) -
        (stageHess (F i) (gridX g γ i ω) a b).trace)

/-- The martingale parts over `k₁ ≤ i < k₂` are the primitive and the second-order sum of the
stage tests. -/
theorem smStepN_sum (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ)
    (k₁ k₂ : ℕ) :
    let γ := 1 / 𝔪
    let F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j (fun _ d => O d)
    let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
    ∑ i ∈ Finset.Ico k₁ k₂, smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i =
      gridPrimitive g γ F ω k₁ k₂ +
        of fun a b => ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
            (stageHess (F i) (gridX g γ i ω) a b).trace) := by
  simp only [smStepN, Finset.sum_add_distrib]
  congr 1
  · unfold gridPrimitive
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  · ext a b
    simp [Matrix.sum_apply]

/-- At a node of stage `j`, the martingale part is the primitive and the second-order summand of
the observable along the run. -/
private theorem ss_smStepN_eq (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i)
    (h₂ : i < k (j + 1)) (O : RespData l → Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    let γ := 1 / 𝔪
    let F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun i Z =>
      baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E γ m.im ρ O
        ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0) (Z, gridTime g i)
    let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
    smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i a b =
      gridPrimitive g γ F ω i (i + 1) a b +
        ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
            (stageHess (F i) (gridX g γ i ω) a b).trace) := by
  intro γ F w
  have hF : stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j (fun _ d' => O d') i = F i :=
    funext fun Z => stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω j i h₁ h₂ O Z
  simp only [smStepN, gridPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton, hF,
    Matrix.add_apply, of_apply]
  rfl

end Node

section Window

open scoped Matrix.Norms.L2Operator

/-- For real symmetric corrections, the base Hamiltonian of the `ℰ`-process is real symmetric. -/
private theorem ss_realSym {Ω : Type*} (Y : ℝ) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : Ω) (j : ℕ) : RealSym (stageBaseE Y ℰ ω j) := by
  have hS : ((∑ j' ∈ Finset.range j, ℰ j' ω)ᵀ) = ∑ j' ∈ Finset.range j, ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hh : RealSym (hopping l) := Probe.realSym_hopping
  refine ⟨?_, fun x z => ?_⟩
  · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBaseE, hh.2]

/-- The drift of `Q` or `𝒫^♮` along the base branch at a node of stage `j` is `−X + X²` up to
`C₂(1 + log l)√ε`, `ε = J₀/m`, from the analytic bound (13.12) [cl:analytic] and the bound on
`‖v‖_∞` of (14.2) [wa:ordinary]. -/
private theorem ss_drift (a : ℝ) (ha : 0 < a) : ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 ρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ),
    (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → k j ≤ i → i < k (j + 1) →
    0 < 𝔪 → 0 < m.im → 1 < 𝔟 → (l : ℝ) ^ 2 ≤ V → 0 < ρ →
    ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2 → 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 →
    (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (j + 1)
    let ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0
    let p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i)
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).isSome →
    (remVar γ (gridTime g i))⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i →
    PolySize (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) 𝔟 a →
    ‖genM γ (baseObsFn H0 E γ m.im ρ O ν₀) p -
        (-O (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i) +
          O (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i) * O (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i))‖ ≤
      C₂ * (1 + Real.log l) * Real.sqrt ((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).J 0 /
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).m) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  obtain ⟨Can, hCan0, hCan⟩ := cl_analytic' (4 / 3) a (by norm_num) ha
  obtain ⟨Cb, hCb0, hCb⟩ := ord_basic
  refine ⟨Can * (Cb + 2), by positivity, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ CP Bs C ϑ V m g ℰ k ω j i O hs hk hji hij h𝔪 hY h𝔟 hlV hρ hρle hδ hQ hO
    γ H0 ν₀ p hsome hβV hroot hinv hcap hord hPS
  have hγ : 0 < γ := one_div_pos.2 h𝔪
  have hH : RealSym H0 := ss_realSym m.im ℰ hs ω (j + 1)
  obtain ⟨hbranch, hpU, hνp, -⟩ := hbr l H0 E γ V ρ p ν₀ hH hγ hlV hβV hroot hinv hcap hρ hρle
  -- the state of the run at the node
  have hd : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij
  have hRS : RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i) := by
    have hsome' : (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).isSome := by
      rw [← stageRootE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i,
        ← stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij]
      exact hsome
    have h := (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω).2 i
      ((hk.monotone (Nat.zero_le j)).trans hji) hsome'
    rwa [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i, ← hd] at h
  obtain ⟨-, hordS⟩ := hord
  obtain ⟨hν1, -, -, hQ1, -, hJB, hBm, -, -⟩ := hordS
  rw [← hd] at hν1 hQ1 hJB hBm hPS
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i with hdd
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have hm0 : 0 < d.m := hRS.2.1
  have hh : 0 < d.h := div_pos hRS.1 hm0
  have hy2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hyb : ∀ x, 1 - (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)) ≤ d.y x ∧
      d.y x ≤ 1 + (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)) := fun x => by
    have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
    rw [Complex.sub_im, hy2] at h3
    have h4 := abs_le.1 (h3.trans (hν1 x))
    change _ ≤ (d.ν x).im ∧ (d.ν x).im ≤ _
    constructor <;> linarith [h4.1, h4.2]
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [(hyb x).1]
  have hQd : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    stb_op_mono (Real.rpow_nonneg (by linarith) _) hQ hQ1
  have hinvd : InvBound d (4 / 3) :=
    (invBound_iff_opNormLe d (4 / 3) hh hy0).mpr (stp_invCap hQd)
  -- the base data along the branch at the node is the state of the run
  have hbd : baseBranch H0 E γ m.im ν p = d := by
    change baseData H0 E γ m.im p (ν p) = baseData H0 E γ m.im p ν₀
    rw [hνp]
  have hst : BranchState' H0 E γ m.im a (4 / 3) 𝔟 ν
      {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ} p := by
    refine ⟨hH, hγ, hY, h𝔟, hbranch, hpU, ?_, ?_⟩
    · rw [hbd]
      exact hinvd
    · rw [hbd]
      exact hPS
  have hXq : (fun q => O (baseBranch H0 E γ m.im ν q)) =
        (fun p' => analyticQ (baseBranch H0 E γ m.im ν p').G
          (baseBranch H0 E γ m.im ν p').β) ∨
      (fun q => O (baseBranch H0 E γ m.im ν q)) = fun p' => pNat (baseBranch H0 E γ m.im ν p') := by
    rcases hO with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have hAn := (hCan l H0 E γ m.im 𝔟 ν _ p hst _ hXq).1
  rw [hbd] at hAn
  have hgen : baseObsFn H0 E γ m.im ρ O ν₀ = fun q => O (baseBranch H0 E γ m.im ν q) := rfl
  -- the size `ε = J₀/m` of the state
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (hPS.2.1 x).1
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hm0.le
  have hdE : 0 < dExp := by norm_num [dExp]
  have hε1 : d.J 0 / d.m ≤ 1 := by
    rw [div_le_iff₀ hm0, one_mul]
    refine (hJB.trans hBm).trans ?_
    have : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h𝔟.le
        (by linarith [div_nonneg hdE.le (by norm_num : (0 : ℝ) ≤ 12)])
    nlinarith
  have hs0 : 0 ≤ Real.sqrt (d.J 0 / d.m) := Real.sqrt_nonneg _
  have hεs : d.J 0 / d.m ≤ Real.sqrt (d.J 0 / d.m) :=
    (Real.le_sqrt hε0 hε0).2 (by nlinarith)
  have hL0 : 0 ≤ Real.log l :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hv := (hCb l d hRS hQd _ hδ hyb).1
  have hsup : supNorm d.v ≤ Cb * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) :=
    Real.iSup_le hv (by positivity)
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hn := lateSmoothSteps_norm_le
    (mul_nonneg hCan0.le (add_nonneg (add_nonneg hsv hs0) hε0)) hAn
  refine hn.trans ?_
  have hk0 : 0 ≤ Can * (Real.log l * Real.sqrt (d.J 0 / d.m)) :=
    mul_nonneg hCan0.le (mul_nonneg hL0 hs0)
  have h1 : Can * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) ≤
      Can * (Cb * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) + Real.sqrt (d.J 0 / d.m) +
        Real.sqrt (d.J 0 / d.m)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCan0.le
  refine h1.trans ?_
  nlinarith [hk0]

/-- The stage step in window form (§14.1, the smoothing paragraph): on nodes `r ≤ i < r + K` of
stage `j` where the node premises of the telescoping, the ordinary condition and the size bound
hold, the step of `O ∈ {Q, 𝒫^♮}` along the run is `Δs(−X + X²)` plus the martingale part, up to
`V·C₁V^{A₁}(‖ΔZ‖³ + Δs^{3/2}) + ΔsC₂(1 + log l)√ε`, `ε = J₀/m`. -/
theorem smStep_window : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ a : ℝ, 0 < a →
    ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 ρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (j r K : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ),
    (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → k j ≤ r → r + K ≤ k (j + 1) → r + K ≤ n →
    0 < 𝔪 → 0 < m.im → 1 < 𝔟 → V⁻¹ ≤ 1 / 𝔪 → 1 / 𝔪 ≤ V → V⁻¹ ≤ m.im → m.im ≤ V →
    (l : ℝ) ^ 2 ≤ V → 0 < ρ → ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2 → 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 →
    (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (j + 1)
    let ν : ℕ → Site l → ℂ := fun i => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0
    let p : ℕ → (Site l → ℝ) × ℝ := fun i => (gridX g γ i ω, gridTime g i)
    (∀ i ∈ Finset.Ico r (r + K), (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).isSome ∧
      (remVar γ (gridTime g i))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' H0 (p i).1) E (remVar γ (p i).2) (ν i) ∧
      InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν i) (p i)) (4 / 3) ∧
      FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν i) (p i)) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData H0 E γ m.im (p i) (ν i)).Lap *ᵥ f)) ∧
      gridTime g i ≤ gridTime g (i + 1) ∧
      ‖(p (i + 1)).1 - (p i).1‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / C₁ * V ^ (-A₁) * ρ) →
    (∀ i ∈ Finset.Ico r (r + K), stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i ∧
      PolySize (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) 𝔟 a) →
    let X : ℕ → Matrix (Site l) (Site l) ℂ := fun i => O (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i)
    let S : ℕ → Matrix (Site l) (Site l) ℂ := fun i =>
      ∑ i' ∈ Finset.Ico (k j) i, smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i'
    let s : ℕ → ℝ := fun i => gridTime g i
    let ε : ℕ → ℝ := fun i =>
      (Fintype.card (Site l) : ℝ) * (C₁ * V ^ A₁ *
          (‖(p (r + i + 1)).1 - (p (r + i)).1‖ ^ 3 + (s (r + i + 1) - s (r + i)) ^ (3 / 2 : ℝ))) +
        (s (r + i + 1) - s (r + i)) * (C₂ * (1 + Real.log l) *
          Real.sqrt ((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j (r + i)).J 0 /
            (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j (r + i)).m))
    ∀ i < K, ‖X (r + i + 1) - X (r + i) - ((s (r + i + 1) - s (r + i) : ℝ) : ℂ) •
        (-X (r + i) + X (r + i) * X (r + i)) - (S (r + i + 1) - S (r + i))‖ ≤ ε i := by
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := stageRun_tele (4 / 3) (by norm_num) 0
  refine ⟨C₁, A₁, hC₁, hA₁, fun a ha => ?_⟩
  obtain ⟨C₂, hC₂, hdr⟩ := ss_drift a ha
  refine ⟨C₂, hC₂, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ CP Bs C ϑ V m g ℰ k ω j r K O hs hk hkr hrK hKn h𝔪 hY h𝔟 hVγ hγV hVY hYV
    hlV hρ hρle hδ hQ hO γ H0 ν p hnode hord X S s ε i hi
  have hmem : r + i ∈ Finset.Ico r (r + K) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
  have hjk : k j ≤ r + i := by omega
  have hjk' : r + i < k (j + 1) := by omega
  obtain ⟨hsome, hβV, hroot, hinv, hcap, hgap, hsi, hball⟩ := hnode (r + i) hmem
  obtain ⟨hordI, hpoly⟩ := hord (r + i) hmem
  have hOb : O ∈ baseObs (l := l) 0 := by
    rcases hO with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have ht := htele l E 𝔪 𝔟 ρ V m g ℰ k ω j (r + i) (r + i + 1) hs hjk (Nat.le_succ _) (by omega)
    h𝔪 hY hVγ hγV hVY hYV hlV hρ hρle
    (fun i' hi' => by
      obtain rfl : i' = r + i := by
        have := Finset.mem_Ico.1 hi'
        omega
      exact hnode (r + i) hmem) O hOb
  have hD := hdr l E 𝔪 𝔟 ρ CP Bs C ϑ V m g ℰ k ω j (r + i) O hs hk hjk hjk' h𝔪 hY h𝔟 hlV hρ hρle
    hδ hQ hO hsome hβV hroot hinv hcap hordI hpoly
  have hΔ0 : 0 ≤ gridTime g (r + i + 1) - gridTime g (r + i) := sub_nonneg.2 hsi
  have hV0 : 0 ≤ V := (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 2).trans hlV
  -- the change of the observable over the node, without drift and martingale part
  let Tm : Matrix (Site l) (Site l) ℂ := X (r + i + 1) - X (r + i) -
    ((gridTime g (r + i + 1) - gridTime g (r + i) : ℝ) : ℂ) •
      genM γ (baseObsFn H0 E γ m.im ρ O (ν (r + i))) (p (r + i)) -
    smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O (r + i)
  let Dm : Matrix (Site l) (Site l) ℂ :=
    genM γ (baseObsFn H0 E γ m.im ρ O (ν (r + i))) (p (r + i)) -
      (-X (r + i) + X (r + i) * X (r + i))
  have hS : S (r + i + 1) - S (r + i) = smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O (r + i) := by
    simp only [S, Finset.sum_Ico_succ_top hjk, add_sub_cancel_left]
  have hM : X (r + i + 1) - X (r + i) - ((s (r + i + 1) - s (r + i) : ℝ) : ℂ) •
        (-X (r + i) + X (r + i) * X (r + i)) - (S (r + i + 1) - S (r + i)) =
      Tm + ((gridTime g (r + i + 1) - gridTime g (r + i) : ℝ) : ℂ) • Dm := by
    rw [hS]
    simp only [Tm, Dm]
    module
  have hTa : ∀ a b, ‖Tm a b‖ ≤ C₁ * V ^ A₁ *
      (‖(p (r + i + 1)).1 - (p (r + i)).1‖ ^ 3 +
        (gridTime g (r + i + 1) - gridTime g (r + i)) ^ (3 / 2 : ℝ)) := by
    intro a b
    have h1 := ht a b
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
    have h2 := ss_smStepN_eq E 𝔪 𝔟 ρ m g ℰ k hk ω j (r + i) hjk hjk' O a b
    convert h1 using 2
    simp only [Tm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h2]
    ring
  have hK0 : 0 ≤ C₁ * V ^ A₁ * (‖(p (r + i + 1)).1 - (p (r + i)).1‖ ^ 3 +
      (gridTime g (r + i + 1) - gridTime g (r + i)) ^ (3 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hV0 _))
      (add_nonneg (by positivity) (Real.rpow_nonneg hΔ0 _))
  have hTm := lateSmoothSteps_norm_le_entries hK0 hTa
  rw [hM]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hTm ?_).trans le_rfl
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΔ0]
  exact mul_le_mul_of_nonneg_left hD hΔ0

end Window

end Anderson2D.Stage
