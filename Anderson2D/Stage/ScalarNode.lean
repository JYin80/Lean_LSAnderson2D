module

public import Anderson2D.Stage.ProcessE
public import Anderson2D.Stage.BaseExpand

/-!
# Node success and telescoping along a stage of the `ℰ`-process

The run of stage `j` of the `ℰ`-process from the root after the jump at `k_j`, its bridges to
the states of the process, the success of one base step at a node, and the telescoping of a
tracked observable over a stretch of the run: drift, primitive, second-order sum and remainder.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The last join of a node of stage `j` is `j`. -/
private theorem sn_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- For real symmetric corrections, the base Hamiltonian of the `ℰ`-process is real symmetric. -/
private theorem sn_realSym {Ω : Type*} (Y : ℝ) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ)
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

/-- The run of stage `j` of the `ℰ`-process: the base flow of stage `j` from the root after the
jump at `k_j`, read at the grid node `i ≥ k_j`. -/
def stageRunE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) : Option (Site l → ℂ) :=
  baseRun (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ g ω (k j)
    (stagePostE E 𝔪 𝔟 m g ℰ k ω j (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j)) (i - k j)

/-- The state of the run of stage `j` at the grid node `i`. -/
def stageRunDataE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) : RespData l :=
  baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i)
    ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0)

/-- One node of the run: the root at `i + 1` is the base step from the root at `i`. -/
theorem stageRunE_succ (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i) :
    stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j (i + 1) =
      (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).bind
        (baseStep (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1))) := by
  have h : i + 1 - k j = (i - k j) + 1 := by omega
  have h' : k j + (i - k j) + 1 = i + 1 := by omega
  simp only [stageRunE, h, baseRun, h']

/-- Inside stage `j` the run is the root of the `ℰ`-process. -/
theorem stageRunE_eq_root (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i)
    (h₂ : i < k (j + 1)) :
    stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans h₁)
  simp only [stageRootE, hk0, ↓reduceIte, sn_lastJoin hk h₁ h₂, stageRunE]

/-- At the next join the run is the root before the jump. -/
theorem stageRunE_eq_pre (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j (k (j + 1)) = stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (j + 1) := by
  rfl

/-- Inside stage `j` the state of the run is the state of the `ℰ`-process. -/
theorem stageRunDataE_eq_data (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i)
    (h₂ : i < k (j + 1)) :
    stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i := by
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans h₁)
  simp only [stageRunDataE, stageDataE, hk0, ↓reduceIte, sn_lastJoin hk h₁ h₂,
    stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω j i h₁ h₂]

/-- At the next join the state of the run is the state before the jump. -/
theorem stageRunDataE_eq_pre (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j (k (j + 1)) = stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (j + 1) := by
  simp only [stageRunDataE, stageRunE_eq_pre, stagePreE, stagePreOfE]

/-- Inside stage `j` a local observable of the stage tests is the base observable along the step
from the root of the run. -/
theorem stageObsFnE_eq_run (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h₁ : k j ≤ i)
    (h₂ : i < k (j + 1)) (X : RespData l → Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) :
    stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j (fun _ d' => X d') i Z =
      baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ X
        ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0) (Z, gridTime g i) := by
  simp only [stageObsFnE, stageLocalE, baseObsFn, stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω j i h₁ h₂]

end Run

/-- Telescoping along the run of stage `j`: over the nodes `k₁ ≤ i < k₂`, the change of a tracked
observable is the drift plus the primitive plus the second-order sum of the stage tests, up to
the third-order remainders of the base step. -/
theorem stageRun_tele (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (J : ℕ) : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 ρ V : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (j k₁ k₂ : ℕ),
    (∀ j ω, (ℰ j ω).IsSymm) → k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n →
    0 < 𝔪 → 0 < m.im → V⁻¹ ≤ 1 / 𝔪 → 1 / 𝔪 ≤ V → V⁻¹ ≤ m.im → m.im ≤ V →
    (l : ℝ) ^ 2 ≤ V → 0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) →
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (j + 1)
    let ν : ℕ → Site l → ℂ := fun i => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0
    let p : ℕ → (Site l → ℝ) × ℝ := fun i => (gridX g γ i ω, gridTime g i)
    (∀ i ∈ Finset.Ico k₁ k₂, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).isSome ∧
      (remVar γ (gridTime g i))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' H0 (p i).1) E (remVar γ (p i).2) (ν i) ∧
      InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν i) (p i)) C₀ ∧
      FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν i) (p i)) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData H0 E γ m.im (p i) (ν i)).Lap *ᵥ f)) ∧
      gridTime g i ≤ gridTime g (i + 1) ∧
      ‖(p (i + 1)).1 - (p i).1‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / C₁ * V ^ (-A₁) * ρ) →
    ∀ X ∈ baseObs (l := l) J, ∀ a b : Site l,
      let F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun i Z =>
        baseObsFn H0 E γ m.im ρ X (ν i) (Z, gridTime g i)
      let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
      ‖X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j k₂) a b -
          X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j k₁) a b -
          (∑ i ∈ Finset.Ico k₁ k₂, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
            genM γ (baseObsFn H0 E γ m.im ρ X (ν i)) (p i) a b) -
          gridPrimitive g γ F ω k₁ k₂ a b -
          (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
            (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
              (stageHess (F i) (gridX g γ i ω) a b).trace))‖ ≤
        ∑ i ∈ Finset.Ico k₁ k₂, C₁ * V ^ A₁ *
          (‖(p (i + 1)).1 - (p i).1‖ ^ 3 + (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cd, A, -, -, hbr⟩ := baseStep_branch C₀ hC₀
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := baseStep_expand C₀ hC₀ J
  refine ⟨C₁, A₁, hC₁, hA₁, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ V m g ℰ k ω j k₁ k₂ hs hjk₁ hk₁₂ hk₂n h𝔪 hY hVγ hγV hVY hYV hlV hρ
    hρle γ H0 ν p hnode X hX a b F w
  have hγ : 0 < γ := one_div_pos.2 h𝔪
  have hH : RealSym H0 := sn_realSym m.im ℰ hs ω (j + 1)
  -- the summand of the primitive at node `i`
  let P : ℕ → Matrix (Site l) (Site l) ℂ := fun i =>
    ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • ∑ y, ((drawAt ω i y : ℝ) : ℂ) •
      of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)
  -- the error of the expansion at node `i`
  let T : ℕ → ℂ := fun i =>
    X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j (i + 1)) a b -
      X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i) a b -
      ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
        genM γ (baseObsFn H0 E γ m.im ρ X (ν i)) (p i) a b -
      P i a b -
      ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
          (stageHess (F i) (gridX g γ i ω) a b).trace)
  have htel : (∑ i ∈ Finset.Ico k₁ k₂, X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j (i + 1)) a b) -
      (∑ i ∈ Finset.Ico k₁ k₂, X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i) a b) =
      X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j k₂) a b -
        X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j k₁) a b := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_Ico_sub (fun i => X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i) a b) hk₁₂
  have hgp : gridPrimitive g γ F ω k₁ k₂ a b = ∑ i ∈ Finset.Ico k₁ k₂, P i a b := by
    unfold gridPrimitive
    rw [Matrix.sum_apply]
  have hsum : X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j k₂) a b -
      X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j k₁) a b -
      (∑ i ∈ Finset.Ico k₁ k₂, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
        genM γ (baseObsFn H0 E γ m.im ρ X (ν i)) (p i) a b) -
      gridPrimitive g γ F ω k₁ k₂ a b -
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
          (stageHess (F i) (gridX g γ i ω) a b).trace)) = ∑ i ∈ Finset.Ico k₁ k₂, T i := by
    simp only [T, Finset.sum_sub_distrib]
    rw [htel, hgp]
  have hnodeT : ∀ i ∈ Finset.Ico k₁ k₂, ‖T i‖ ≤ C₁ * V ^ A₁ *
      (‖(p (i + 1)).1 - (p i).1‖ ^ 3 + (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) := by
    intro i hi
    obtain ⟨hsome, hβV, hroot, hinv, hcap, hgap, hsi, hball⟩ := hnode i hi
    have hi' := Finset.mem_Ico.1 hi
    have hin : i < n := by omega
    set Fb := baseObsFn H0 E γ m.im ρ X (ν i) with hFb
    have e : ‖Fb (p (i + 1)) a b - Fb (p i) a b -
        (((p (i + 1)).2 - (p i).2 : ℝ) : ℂ) * genM γ Fb (p i) a b -
        (∑ y, (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ) * comparisonStep_lin Fb (p i) y a b) -
        ((1 / 2 : ℂ) * ((fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb (p i) a b *ᵥ fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ))) -
          (((remVar γ (p i).2 - remVar γ (p (i + 1)).2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb (p i) a b).trace)‖ ≤
        C₁ * V ^ A₁ * (‖(p (i + 1)).1 - (p i).1‖ ^ 3 + ((p (i + 1)).2 - (p i).2) ^ (3 / 2 : ℝ)) :=
      hexp l H0 E γ m.im V ρ (p i) (p (i + 1)) (ν i) hH hγ hY hVγ hγV hVY hYV hlV hβV hroot hinv
        hcap hgap hρ hρle hsi hball X hX a b
    -- the step from the root at its own point returns the root
    have hown : (baseStep H0 E γ ρ (p i) (ν i)).getD 0 = ν i :=
      (hbr l H0 E γ V ρ (p i) (ν i) hH hγ hlV hβV hroot hinv hcap hρ hρle).2.2.1
    have hrun : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i = some (ν i) := by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      simp only [ν, hv, Option.getD_some]
    have hFp : Fb (p i) = X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i) := by
      simp only [hFb, baseObsFn, hown]
      simp only [stageRunDataE, hrun, Option.getD_some]
      rfl
    have hFp' : Fb (p (i + 1)) = X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j (i + 1)) := by
      simp only [hFb, baseObsFn, stageRunDataE,
        stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω j i (hjk₁.trans hi'.1), hrun, Option.bind_some]
      rfl
    -- the linear term is the summand of the primitive
    have hdZ : ∀ y, ((p (i + 1)).1 y - (p i).1 y : ℝ) =
        Real.sqrt (g.stepVarN γ i) * drawAt ω i y :=
      fun y => congrFun (gridX_succ_sub g γ i hin ω) y
    have hlin : (∑ y, (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ) * comparisonStep_lin Fb (p i) y a b) =
        P i a b := by
      simp only [P, Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hl : comparisonStep_lin Fb (p i) y a b =
          fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1) := rfl
      rw [hl, hdZ y]
      push_cast
      ring
    -- the quadratic term is the summand of the second-order sum
    have hv : g.stepVarN γ i = remVar γ (p i).2 - remVar γ (p (i + 1)).2 := by
      have e1 : (⟨i, hin⟩ : Fin n).castSucc = ⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩ :=
        Fin.ext (by simp [Nat.min_eq_left hin.le])
      have e2 : (⟨i, hin⟩ : Fin n).succ =
          ⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right (i + 1) n)⟩ :=
        Fin.ext (by simp [Nat.min_eq_left (Nat.succ_le_of_lt hin)])
      simp only [GridNodes.stepVarN, hin, ↓reduceDIte, GridNodes.stepVar, p, gridTime, e1, e2]
    have hv0 : 0 ≤ g.stepVarN γ i := by
      rw [hv, sub_nonneg]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hsi)) hγ.le
    have hHq : stageHess (F i) (gridX g γ i ω) a b = comparisonStep_quad Fb (p i) a b := rfl
    have hdZv : (fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ)) =
        ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • w i := by
      funext y
      rw [hdZ y, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    have hc : ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) * ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) =
        ((g.stepVarN γ i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    have hquad : (1 / 2 : ℂ) * ((fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb (p i) a b *ᵥ fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ))) -
          (((remVar γ (p i).2 - remVar γ (p (i + 1)).2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb (p i) a b).trace =
        ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w i) -
            (stageHess (F i) (gridX g γ i ω) a b).trace) := by
      rw [hdZv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hHq, ← hv,
        smul_eq_mul, smul_eq_mul]
      push_cast
      linear_combination (1 / 2 : ℂ) *
        (w i ⬝ᵥ (comparisonStep_quad Fb (p i) a b *ᵥ w i)) * hc
    have hT : T i = Fb (p (i + 1)) a b - Fb (p i) a b -
        (((p (i + 1)).2 - (p i).2 : ℝ) : ℂ) * genM γ Fb (p i) a b -
        (∑ y, (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ) * comparisonStep_lin Fb (p i) y a b) -
        ((1 / 2 : ℂ) * ((fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb (p i) a b *ᵥ fun y => (((p (i + 1)).1 y - (p i).1 y : ℝ) : ℂ))) -
          (((remVar γ (p i).2 - remVar γ (p (i + 1)).2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb (p i) a b).trace) := by
      rw [hFp, hFp', hlin, hquad]
    rw [hT]
    exact e
  rw [hsum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hnodeT)


end Anderson2D.Stage
