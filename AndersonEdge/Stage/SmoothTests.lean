module

public import AndersonEdge.Stage.RowNode
public import AndersonEdge.Stage.StepTest
public import Anderson2D.PathWarm.TwSmoothTests

/-!
# The steps and the tests of the smoothing line of the warm stage (§17.4)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

/-- The martingale part of the node `i` of stage `j` for the observable `O`: the summand of the
primitive and the summand of the second-order sum of the stage tests. -/
def smStepN {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ)
    (i : ℕ) : Matrix (Site l) (Site l) ℂ :=
  let F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j (fun _ d => O d)
  let w : Site l → ℂ := fun y => ((drawAt ω i y : ℝ) : ℂ)
  gridPrimitive g γ F ω i (i + 1) +
    of fun a b => ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      (w ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w) -
        (stageHess (F i) (gridX g γ i ω) a b).trace)

/-! ### The branch of a node -/

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The branch of a node at which the node condition holds, at the variance `1/𝔪` and the time
`s + log(1/(𝔪γ))`: the node is a positive root, the base step from it returns it, and the branch
on the step ball has the primitive cap `(C_d + 16)V^{A+2}`. -/
private theorem smoothTests_branch {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv : ℝ} {B : ℝ → ℝ} {m : ℂ}
    (h : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (j i : ℕ) (hji : k j ≤ i) (hij : i < k (j + 1))
    (hslo : dExp * Real.log 𝔟 ≤ gridTime g i) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hord : TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) :
    let V := TwRowNode_K c * (l : ℝ) ^ 2
    let H0 := stageBaseE m.im ℰ ω (j + 1)
    let ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).getD 0
    let p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
    let ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀
    let U := stepTestBound_U V ρ p
    let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i
    RealSym H0 ∧ (remVar (1 / 𝔪) p.2)⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
      InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) ∧
      FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀).Lap *ᵥ f)) ∧
      stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i = some ν₀ ∧
      p ∈ U ∧ IsOpen U ∧ ν p = ν₀ ∧
      BaseExpand_Prim H0 E (1 / 𝔪) ν U V ((Cd + 16) * V ^ (A + 2)) ∧
      BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p ∧
      Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p = d ∧
      Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀ = d ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) ∧
      d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧ 0 ≤ d.J 0 / d.m := by
  intro V H0 ν₀ p ν U d
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hγ := h.hγ
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  obtain ⟨-, -, -, -, -, hlV⟩ := TwRowNode_caps h
  obtain ⟨hst, hbd, -, -, hRSd, hQ, hy, hε, hε0, -⟩ :=
    TwRowNode_bundle h g ℰ k ω hs hk j i hji hij hslo ht hρ hρV hord
  obtain ⟨-, hsome, hβV, hroot, hinv, hcap, hlap, -⟩ :=
    TwRowNode_node h g ℰ k ω hs hk j i hji hij hslo ht hρ hρV hord
  have hRS : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (j + 1)
  have hrv : remVar γ (gridTime g i) = remVar (1 / 𝔪) p.2 :=
    (remVar_shift h𝔪0 hγ h.hγ𝔪 (gridTime g i)).2
  have hβV' : (remVar (1 / 𝔪) p.2)⁻¹ ≤ V := by
    rw [← hrv]
    exact hβV
  have hinv' : InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) := by
    rw [one_div_one_div]
    exact hinv
  have hcap' : FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V := by
    rw [one_div_one_div]
    exact hcap
  have hdd : Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀ = d :=
    (baseData_shift h𝔪0 hγ H0 E m.im (gridX g γ i ω) (gridTime g i) ν₀).symm
  have hrun : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i = some ν₀ := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
    simp only [ν₀, hv, Option.getD_some]
  -- the continuation branch of the node
  have H := hbr l H0 E (1 / 𝔪) V ρ p ν₀ hRS hγ' hlV hβV' hroot hinv' hcap' hρ hρV
  have hbranch : IsBranch' H0 E (1 / 𝔪) ν U := H.1
  have hpU : p ∈ U := H.2.1
  have hνp : ν p = ν₀ := H.2.2.1
  have hstep : ∀ q ∈ U, ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2 := fun q hq => (H.2.2.2.1 q hq).2
  have hder : ∀ q ∈ U, ∀ r ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ r ν q‖ ≤ Cd * V ^ A ∧
      ∀ a b : Site l, ‖iteratedFDeriv ℝ r
        (fun q' => (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) ν q').G a b) q‖ ≤ Cd * V ^ A :=
    H.2.2.2.2.2
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hlV
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hρ1 : ρ ≤ 1 / 1000 := by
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
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hP := (be_prim (H0 := H0) (E := E) (γ := 1 / 𝔪) (V := V) (ρ := ρ) (p := p) (ν₀ := ν₀)
    (ν := ν) (U := U) (Cd := Cd) (A := A) hRS hγ' hlV hβV' hroot hcap' hρinv hCd hA hbranch hds
    hstep hder).1
  refine ⟨hRS, hβV', hroot, hinv', hcap', fun f => ?_, hrun, hpU, hbranch.1, hνp, hP, hst, hbd,
    hdd, hRSd, hQ, hy, hε, hε0⟩
  rw [hdd]
  exact hlap f

/-- The drift of `Q` or `𝒫^♮` along the base branch at a state with `‖Q‖ ≤ 1/4`, `1/2 ≤ y ≤ 3/2`
and `J₀/K ≤ 1` is `−X + X²` up to `C(1 + log l)√(J₀/K)` (§17.3 [sub:warm-3]). -/
private theorem smoothTests_drift (a : ℝ) (ha : 0 < a) : ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
      (O : RespData l → Matrix (Site l) (Site l) ℂ),
    BranchState' H0 E γ Y a (4 / 3) 𝔟 ν U p →
    let d := Anderson2D.Stage.baseBranch H0 E γ Y ν p
    RootState d → OpNormLe (analyticQ d.G d.β) (1 / 4) → (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) →
    d.J 0 / d.m ≤ 1 → 0 ≤ d.J 0 / d.m →
    (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
    opNorm (genM γ (fun q => O (Anderson2D.Stage.baseBranch H0 E γ Y ν q)) p -
        (-O d + O d * O d)) ≤ C₂ * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) := by
  obtain ⟨Can, hCan0, hCan⟩ := stb_analytic_ex ha
  obtain ⟨Cb, hCb0, hCb⟩ := ord_basic
  refine ⟨Can * (Cb + 2), by positivity, ?_⟩
  intro l _ H0 E γ Y 𝔟 ν U p O hst d hRS hQd hy hε1 hε0 hO
  have hyb : ∀ x, 1 - 1 / 2 ≤ d.y x ∧ d.y x ≤ 1 + 1 / 2 := fun x => by
    constructor <;> linarith [(hy x).1, (hy x).2]
  have hXq : (fun q => O (Anderson2D.Stage.baseBranch H0 E γ Y ν q)) =
        (fun p' => analyticQ (Anderson2D.Stage.baseBranch H0 E γ Y ν p').G
          (Anderson2D.Stage.baseBranch H0 E γ Y ν p').β) ∨
      (fun q => O (Anderson2D.Stage.baseBranch H0 E γ Y ν q)) =
        fun p' => pNat (Anderson2D.Stage.baseBranch H0 E γ Y ν p') := by
    rcases hO with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have hn : OpNormLe (genM γ (fun q => O (Anderson2D.Stage.baseBranch H0 E γ Y ν q)) p -
        (-O d + O d * O d))
      (Can * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m)) :=
    (hCan l H0 E γ Y 𝔟 ν U p hst _ hXq).1
  have hs0 : 0 ≤ Real.sqrt (d.J 0 / d.m) := Real.sqrt_nonneg _
  have hεs : d.J 0 / d.m ≤ Real.sqrt (d.J 0 / d.m) :=
    (Real.le_sqrt hε0 hε0).2 (by nlinarith)
  have hL0 : 0 ≤ Real.log l :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hv := (hCb l d hRS hQd (1 / 2) le_rfl hyb).1
  have hsup : supNorm d.v ≤ Cb * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) :=
    Real.iSup_le hv (by positivity)
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hle : opNorm (genM γ (fun q => O (Anderson2D.Stage.baseBranch H0 E γ Y ν q)) p -
        (-O d + O d * O d)) ≤ Can * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) :=
    csInf_le ⟨0, fun t ht => ht.1⟩
      ⟨mul_nonneg hCan0.le (add_nonneg (add_nonneg hsv hs0) hε0), hn⟩
  refine hle.trans ?_
  have hk0 : 0 ≤ Can * (Real.log l * Real.sqrt (d.J 0 / d.m)) :=
    mul_nonneg hCan0.le (mul_nonneg hL0 hs0)
  have h1 : Can * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) ≤
      Can * (Cb * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) + Real.sqrt (d.J 0 / d.m) +
        Real.sqrt (d.J 0 / d.m)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCan0.le
  refine h1.trans ?_
  nlinarith [hk0]

end

section

open scoped Matrix.Norms.L2Operator

/-- The sum of a matrix with entries at most `L^{−3}Δ`, `L = l²`, and of `Δ` times a matrix of
norm at most `d` has norm at most `Δ(L^{−2} + d)`. -/
private theorem smoothTests_sum {l : ℕ} [NeZero l] {T D : Matrix (Site l) (Site l) ℂ} {Δ d : ℝ}
    (hΔ : 0 ≤ Δ) (hT : ∀ a b, ‖T a b‖ ≤ ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * Δ) (hD : opNorm D ≤ d) :
    opNorm (T + (Δ : ℂ) • D) ≤ Δ * (((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + d) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hL0 : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos hl 2
  have hTm := lateSmoothSteps_norm_le_entries (mul_nonneg (Real.rpow_nonneg hL0.le _) hΔ) hT
  rw [typicalImproveSteps_card] at hTm
  rw [lateSmoothSteps_opNorm_eq] at hD ⊢
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΔ]
  have e : (l : ℝ) ^ 2 * (((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * Δ) =
      Δ * ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) := by
    rw [show (-(2 : ℝ)) = 1 + (-(3 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    ring
  rw [e] at hTm
  rw [mul_add]
  exact add_le_add hTm (mul_le_mul_of_nonneg_left hD hΔ)

end

section

variable {l : ℕ} [NeZero l]

/-- One step of `X ∈ {Q, 𝒫^♮}` over a node of stage `j` where the draws are good and the node
condition holds, for `ρ = l^{−2a_ρ}` and a mesh below `L^{−4(A₁+a_ρ+40)}`, `L = l²`: the step is
`Δs(−X + X²)` plus the martingale part, up to `Δs(L^{−2} + C₂(1 + log l)√(𝔟^{−dExp/12}))`. -/
theorem TwSmoothNode_stageStep : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ Ab B₀ : ℝ, 0 < Ab →
    0 ≤ B₀ → ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 γ 𝔟 c C Δ CP Cv aρ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ),
    TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m → 19 ≤ aρ →
    8000 / 3 * TwRowNode_K c ^ 18 < (l : ℝ) ^ 2 →
    2 * C₁ * TwRowNode_K c ^ A₁ < (l : ℝ) ^ 2 →
    g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + aρ + 40))) →
    (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → k j ≤ i → i < k (j + 1) → i < n →
    dExp * Real.log 𝔟 ≤ gridTime g i → gridTime g i ≤ 60 * Real.log 𝔪 →
    (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
    TwRowNode_OK E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Cv Δ B m g ℰ k ω i →
    (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let X : ℕ → Matrix (Site l) (Site l) ℂ := fun i' =>
      O (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i')
    opNorm (X (i + 1) - X i - ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • (-X i + X i * X i) -
        smStepN E 𝔪 γ 𝔟 ρ m g ℰ k ω j O i) ≤
      (gridTime g (i + 1) - gridTime g i) *
        (((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₂ * (1 + Real.log l) * Real.sqrt (𝔟 ^ (-(dExp / 12)))) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := baseStep_expand (4 / 3) (by norm_num) 0
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  refine ⟨C₁, A₁, hC₁, hA₁, fun Ab B₀ _ hB₀ => ?_⟩
  obtain ⟨C₂, hC₂, hdr⟩ := smoothTests_drift (1 * (2 * B₀ + 64)) (by linarith)
  refine ⟨C₂, hC₂, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 c C Δ CP Cv aρ B m g ℰ k ω j i O h haρ hK1 hK2 hmesh hs hk hji hij hin
    hslo ht hdraw hord hO ρ X
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hγ := h.hγ
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hK := TwRowNode_one_le_K h.hc
  have hK0 : 0 < TwRowNode_K c := lt_of_lt_of_le one_pos hK
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hL1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  obtain ⟨hρ0, hρV⟩ := TwRowNode_rho (l := l) h.hc haρ hK1
  have hstep := rowNode_steps g ω h𝔪1 hγ h.hγ𝔪 hL1 hK0 (by linarith : (0 : ℝ) < C₁) hA₁ haρ hK1
    hK2 hmesh i hin hdraw
  obtain ⟨hRS, hβV, hroot, hinv, hcap, hlap, hrun, -, -, hνp, -, hst, hbd, hdd, hRSd, hQ, hy, hε,
    hε0⟩ := smoothTests_branch hCd hA hbr h g ℰ k ω hs hk j i hji hij hslo ht hρ0 hρV hord
  obtain ⟨h𝔪V, -, -, hVY, hYV, hlV⟩ := TwRowNode_caps h
  set V : ℝ := TwRowNode_K c * (l : ℝ) ^ 2 with hVdef
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hVinv : V⁻¹ ≤ 1 / 𝔪 := by
    rw [one_div]
    exact inv_anti₀ h𝔪0 h𝔪V
  have h𝔪inv : 1 / 𝔪 ≤ V := by
    rw [one_div]
    exact (inv_le_one_of_one_le₀ h𝔪1).trans hV1
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).getD 0 with hν₀
  set τ := Real.log (1 / (𝔪 * γ)) with hτ
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + τ) with hp
  set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1) + τ) with hp'
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  have hsi : gridTime g i ≤ gridTime g (i + 1) := stb_time_mono g (Nat.le_succ i)
  have hΔ0 : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 hsi
  have hΔp : p'.2 - p.2 = gridTime g (i + 1) - gridTime g i := add_sub_add_right_eq_sub _ _ _
  have hball : ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ := by
    rw [hΔp]
    exact hstep.2.1
  have hOb : O ∈ baseObs (l := l) 0 := by
    rcases hO with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  set Fb := baseObsFn H0 E (1 / 𝔪) m.im ρ O ν₀ with hFb
  -- the expansion of the base step over the node
  have he : ∀ a b : Site l, ‖Fb p' a b - Fb p a b -
      ((p'.2 - p.2 : ℝ) : ℂ) * genM (1 / 𝔪) Fb p a b -
      (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin Fb p y a b) -
      ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
        (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad Fb p a b).trace)‖ ≤
      C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := fun a b =>
    hexp l H0 E (1 / 𝔪) m.im V ρ p p' ν₀ hRS hγ' hY hVinv h𝔪inv hVY hYV hlV hβV hroot hinv hcap
      hlap hρ0 hρV (add_le_add hsi le_rfl) hball O hOb a b
  have hown : (baseStep H0 E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ := hνp
  have hdd' : Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀ =
      stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i := hdd
  have hFp : Fb p = X i := by
    simp only [hFb, baseObsFn]
    rw [hown, hdd']
  have hrun' : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j (i + 1) =
      baseStep H0 E γ ρ (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν₀ := by
    rw [stageRunE_succ E 𝔪 γ 𝔟 ρ m g ℰ k ω j i hji, hrun, Option.bind_some]
  have hsh := baseStep_shift h𝔪0 hγ H0 E m.im ρ O ν₀ (gridX g γ (i + 1) ω) (gridTime g (i + 1))
  have hFp' : Fb p' = X (i + 1) := by
    simp only [X, stageRunDataE, hrun']
    exact hsh.2.symm
  have hdZ : ∀ y, p'.1 y - p.1 y = Real.sqrt (g.stepVarN γ i) * drawAt ω i y :=
    fun y => congrFun (gridX_succ_sub g γ i hin ω) y
  -- the martingale part is the linear and the quadratic term
  have hF : stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j (fun _ d => O d) i =
      fun Z => Fb (Z, gridTime g i + τ) :=
    funext fun Z => stageObsFnE_eq_run E 𝔪 γ 𝔟 ρ m g ℰ k hk ω j i hji hij O Z h𝔪0 hγ
  have hsm : ∀ a b, smStepN E 𝔪 γ 𝔟 ρ m g ℰ k ω j O i a b =
      (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin Fb p y a b) +
      ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb p a b *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (comparisonStep_quad Fb p a b).trace) := by
    intro a b
    have hH : stageHess (fun Z => Fb (Z, gridTime g i + τ)) (gridX g γ i ω) a b =
        comparisonStep_quad Fb p a b := rfl
    have hL : ∀ y, fderiv ℝ (fun Z => Fb (Z, gridTime g i + τ) a b) (gridX g γ i ω)
        (Pi.single y 1) = comparisonStep_lin Fb p y a b := fun y => rfl
    simp only [smStepN, gridPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton, hF,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul, hH, hL,
      Finset.mul_sum]
    refine (add_left_inj _).2 (Finset.sum_congr rfl fun y _ => ?_)
    rw [hdZ y]
    push_cast
    ring
  have hv : g.stepVarN γ i = remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 := by
    rw [stb_stepVar_eq, (remVar_shift h𝔪0 hγ h.hγ𝔪 (gridTime g i)).2,
      (remVar_shift h𝔪0 hγ h.hγ𝔪 (gridTime g (i + 1))).2]
  have hv0 : 0 ≤ g.stepVarN γ i := (stb_stepVar g hγ.le i).1
  have hc : ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) * ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) =
      ((g.stepVarN γ i : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
  have hquad : ∀ a b : Site l, (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
        (comparisonStep_quad Fb p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
        (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad Fb p a b).trace =
      ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad Fb p a b *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (comparisonStep_quad Fb p a b).trace) := by
    intro a b
    have hdZv : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
        ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • fun y => ((drawAt ω i y : ℝ) : ℂ) := by
      funext y
      rw [hdZ y, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [hdZv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, ← hv, smul_eq_mul,
      smul_eq_mul]
    push_cast
    linear_combination (1 / 2 : ℂ) *
      ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
        (comparisonStep_quad Fb p a b *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ))) * hc
  -- the change of the observable without drift and martingale part
  let Tm : Matrix (Site l) (Site l) ℂ := X (i + 1) - X i -
    ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • genM (1 / 𝔪) Fb p -
    smStepN E 𝔪 γ 𝔟 ρ m g ℰ k ω j O i
  have hTm : ∀ a b, ‖Tm a b‖ ≤
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
    intro a b
    have hab : Tm a b = Fb p' a b - Fb p a b -
        ((p'.2 - p.2 : ℝ) : ℂ) * genM (1 / 𝔪) Fb p a b -
        (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin Fb p y a b) -
        ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quad Fb p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb p a b).trace) := by
      rw [hquad a b, hΔp, hFp, hFp']
      simp only [Tm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsm a b]
      ring
    rw [hab]
    refine (he a b).trans ?_
    rw [hΔp]
    exact hstep.2.2
  -- the drift
  have hD : opNorm (genM (1 / 𝔪) Fb p - (-X i + X i * X i)) ≤
      C₂ * (1 + Real.log l) * Real.sqrt (𝔟 ^ (-(dExp / 12))) := by
    have h1 := hdr l H0 E (1 / 𝔪) m.im 𝔪 ν (stepTestBound_U V ρ p) p O hst
      (by rw [hbd]; exact hRSd) (by rw [hbd]; exact hQ) (by rw [hbd]; exact hy)
      (by
        rw [hbd]
        refine hε.trans (Real.rpow_le_one_of_one_le_of_nonpos h.h𝔟.le ?_)
        have : 0 ≤ dExp / 12 := by norm_num [dExp]
        linarith)
      (by rw [hbd]; exact hε0) hO
    have hfun : (fun q => O (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν q)) = Fb :=
      funext fun q => by
        simp only [hFb, baseObsFn, Anderson2D.Stage.baseBranch, hν, stepTestBound_nu]
    rw [hfun, hbd] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε) ?_
    have : 0 ≤ Real.log l := Real.log_nonneg hl1
    positivity
  have hM : X (i + 1) - X i - ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • (-X i + X i * X i) -
      smStepN E 𝔪 γ 𝔟 ρ m g ℰ k ω j O i =
      Tm + ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
        (genM (1 / 𝔪) Fb p - (-X i + X i * X i)) := by
    simp only [Tm]
    module
  rw [hM]
  exact smoothTests_sum hΔ0 hTm hD

end

/-! ### The corrections enter the stage tests causally -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The tests of stage `j` for the smoothing line of (17.8) [eq:W8]: up to the first node of
the stage where `TwRowNode_OK` fails, the draws are bounded, the primitives of `Q` and `𝒫^♮`
are at most `𝔟^{−dExp/100}` and their second-order sums at most `l^{−8}`. -/
def TwSmoothTests_set (E 𝔪 γ 𝔟 aρ CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOKE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k
    (TwRowNode_OK E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Cv Δ B m g ℰ k) smObs smObs
    (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

/-- The last join of a node of stage `j` is `j`. -/
private theorem smoothTests_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem smoothTests_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem smoothTests_post_congr (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 γ 𝔟 m g ℰ' k ω j ν := by
  have hB := smoothTests_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 γ m g ℰ k ω j ν = stagePreOfE E 𝔪 γ m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem smoothTests_preRoot_congr (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => simp only [stagePreRootE]
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [smoothTests_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      smoothTests_post_congr E 𝔪 γ 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the base, the roots and the states read the corrections at joins `≤ j` only. -/
private theorem smoothTests_node_causal (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i := by
  have hB := smoothTests_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := smoothTests_preRoot_congr E 𝔪 γ 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 γ 𝔟 m g ℰ' k ω j ν :=
    fun ν => smoothTests_post_congr E 𝔪 γ 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := smoothTests_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem smoothTests_testCongr (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) → ∀ X,
      stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X i) :
    StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK obs obsχ tol tolχ ω j ↔
      StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ' k OK' obs obsχ tol tolχ ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X) ω k₁ k₂ =
        gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X) ω k₁ k₂ := by
    intro X k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  have hchaos : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j → ∀ a a',
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X i)
          (gridX g γ i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X i) (gridX g γ i ω) a a').trace)) =
      ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X i)
          (gridX g γ i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X i) (gridX g γ i ω) a a').trace) := by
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

/-- The tests of the smoothing line are causal: those of stage `j` read the corrections at joins
`≤ j` only. -/
theorem TwSmoothTests_causal (E 𝔪 γ 𝔟 aρ CP Cv Δ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      TwSmoothTests_set E 𝔪 γ 𝔟 aρ CP Cv Δ B m g k ℰ j := by
  intro ℰ ℰ' j ω hE
  obtain ⟨hB, hN⟩ :=
    smoothTests_node_causal E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ ℰ' k hk ω j hE
  refine smoothTests_testCongr E 𝔪 γ 𝔟 _ m g ℰ ℰ' k hk _ _ _ _ _ _ ω j
    (fun r hr => ?_) fun i hi hi' X => ?_
  · obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
    simp only [TwRowNode_OK, hR, hD]
  · obtain ⟨hR, hD⟩ := hN i hi hi'
    have hL : stageLocalE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j i =
        stageLocalE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ' k ω j i := by
      funext Z
      simp only [stageLocalE, hB, hR]
    funext Z
    simp only [stageObsFnE, hD, hL]

/-! ### The observables at a node -/

/-- At a node of stage `j` where the node condition holds, with `dExp log 𝔟 ≤ s ≤ 60 log 𝔪` and
`V = K_c l²`: the observables `Q`, `𝒫^♮` of the stage have the bracket
`v_i∑_y‖∂_yF w‖² ≤ θΔs_i‖w‖²` and its adjoint form with `θ = 2C𝔟^{−dExp/18}`, from
`J₀/K ≤ 𝔟^{−dExp/12}` (§17.3 [sub:warm-3]), their entries are `C²` in the potential and their
Hessians have entries at most `128T³`, `T = (C_d + 16)V^{A+2}`. -/
private theorem smoothTests_node {Cd A Can E 𝔪 γ 𝔟 ρ CP Cv c C Δ Ab B₀ : ℝ} {B : ℝ → ℝ}
    {m : ℂ} (hCd : 0 < Cd) (hA : 0 ≤ A) (hbr : stepTestBound_Branch Cd A)
    (hCan : stepTestBound_Analytic Can (1 * (2 * B₀ + 64))) (hCan0 : 0 < Can)
    (h : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (j i : ℕ) (hji : k j ≤ i) (hij : i < k (j + 1))
    (hslo : dExp * Real.log 𝔟 ≤ gridTime g i) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hord : TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) :
    ∀ X ∈ smObs (l := l),
      (∀ w : Site l → ℂ,
        g.stepVarN γ i *
            ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2 ∧
        g.stepVarN γ i *
            ∑ y, ∑ p,
              ‖((stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2) ∧
      ∀ a b : Site l,
        ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
          (gridX g γ i ω) ∧
        ∀ y y' : Site l,
          ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i)
            (gridX g γ i ω) a b y y'‖ ≤
            128 * ((Cd + 16) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (A + 2)) ^ 3 := by
  obtain ⟨-, hβV, -, -, -, -, -, hpU, hUo, -, hP, hst, hbd, -, -, -, -, hε, hε0⟩ :=
    smoothTests_branch hCd hA hbr h g ℰ k ω hs hk j i hji hij hslo ht hρ hρV hord
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hγ := h.hγ
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hK := TwRowNode_one_le_K h.hc
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  set V : ℝ := TwRowNode_K c * (l : ℝ) ^ 2 with hV
  have hV0 : 0 ≤ V := by
    have : 0 ≤ TwRowNode_K c := (lt_of_lt_of_le one_pos hK).le
    positivity
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set U := stepTestBound_U V ρ p with hU
  set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i with hd
  -- the size `ε = J₀/K` of the node
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hdE : 0 < dExp := by norm_num [dExp]
  have hθ : (d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m ≤ 2 * 𝔟 ^ (-(dExp / 18)) := by
    have h1 : (d.J 0 / d.m) ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 18)) := by
      calc (d.J 0 / d.m) ^ (2 / 3 : ℝ) ≤ (𝔟 ^ (-(dExp / 12))) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hε0 hε (by norm_num)
        _ = 𝔟 ^ (-(dExp / 18)) := by
            rw [← Real.rpow_mul h𝔟0.le]
            ring_nf
    have h2 : 𝔟 ^ (-(dExp / 12)) ≤ 𝔟 ^ (-(dExp / 18)) :=
      Real.rpow_le_rpow_of_exponent_le h.h𝔟.le (by linarith)
    linarith
  have hCθ : Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) ≤
      Can * (2 * 𝔟 ^ (-(dExp / 18))) := mul_le_mul_of_nonneg_left hθ hCan0.le
  have hCθ0 : 0 ≤ Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) :=
    mul_nonneg hCan0.le (add_nonneg (Real.rpow_nonneg hε0 _) hε0)
  have hβ : 0 < remVar (1 / 𝔪) p.2 := mul_pos hγ' (Real.exp_pos _)
  have hrv : remVar γ (gridTime g i) = remVar (1 / 𝔪) p.2 :=
    (remVar_shift h𝔪0 hγ h.hγ𝔪 (gridTime g i)).2
  have hv : g.stepVarN γ i ≤ remVar (1 / 𝔪) p.2 * (gridTime g (i + 1) - gridTime g i) := by
    rw [← hrv]
    exact (stb_stepVar g hγ.le i).2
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
    fun q => O (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν q) with hXqdef
  have hfun : ∀ Z, stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => O d) i Z =
      Xq (Z, p.2) := by
    intro Z
    rw [stageObsFn_eq_E, hcorr]
    exact stageObsFnE_eq_run E 𝔪 γ 𝔟 ρ m g ℰ k hk ω j i hji hij O Z h𝔪0 hγ
  have hcapX : ∀ a b : Site l, branchStep_cap U (fun q => Xq q a b)
      (128 * ((Cd + 16) * V ^ (A + 2)) ^ 3) := by
    intro a b
    have hT0 : 0 ≤ ((Cd + 16) * V ^ (A + 2)) ^ 3 :=
      pow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hV0 _)) 3
    rcases hO with hO | hO
    · have h1 := be_obs_Q hP hY a b
      have e : (fun q => Xq q a b) = fun q =>
          analyticQ (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im q (ν q)).G
            (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im q (ν q)).β a b :=
        funext fun q => by simp only [hXqdef, hO, Anderson2D.Stage.baseBranch]
      rw [e]
      exact ⟨by positivity, h1.2.1, fun q hq r hr => (h1.2.2 q hq r hr).trans (by linarith)⟩
    · have h1 := be_obs_pNat hP hY a b
      have e : (fun q => Xq q a b) = fun q =>
          pNat (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im q (ν q)) a b :=
        funext fun q => by simp only [hXqdef, hO, Anderson2D.Stage.baseBranch]
      rw [e]
      exact h1
  have hXq : (Xq = fun p' => analyticQ (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p').G
        (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p').β) ∨
      Xq = fun p' => pNat (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p') := by
    rcases hO with hO | hO
    · exact Or.inl (funext fun q => congrFun hO _)
    · exact Or.inr (funext fun q => congrFun hO _)
  have hAn := hCan l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst Xq hXq
  rw [hbd] at hAn
  have hentry : ∀ a b : Site l,
      (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => O d) i Z a b) =
        fun Z => Xq (Z, p.2) a b := fun a b => funext fun Z => by rw [hfun Z]
  have hnoise : ∀ y, noiseM (1 / 𝔪) Xq p y =
      ((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) •
        stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => O d) i y := by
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

/-- The test piece of the smoothing line: there are `A_g⁰` and `𝔪₀` such that,
for `A_g ≥ A_g⁰` and `𝔪 ≥ 𝔪₀`, in every frame of the warm stage the tests are causal in the
corrections and, for every correction sequence with `CorrHyp`, measurable for the past at the
end of their stage and failing with probability at most `𝔪^{−D_*}/64` given the past at its
start. -/
theorem TwSmoothTests_steps (c C Ab ϑ B₀ DS aρ L₀ : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ) (hB₀ : 0 ≤ B₀) (hDS : 0 ≤ DS) (haρ : 19 ≤ aρ) (hL₀ : 0 < L₀) :
    ∃ Ag₀ 𝔪₀ : ℝ, ∀ Ag 𝔪 γ 𝔟 : ℝ, Ag₀ ≤ Ag → 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    EdgeFrame c C Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    ∀ (CP Cv Cc : ℝ) (B : ℝ → ℝ),
      StepTestsE (l := l) 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
        (TwSmoothTests_set E 𝔪 γ 𝔟 aρ CP Cv (𝔟 ^ (-ϑ)) B m g k) := by
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < 1 * (2 * B₀ + 64) := by linarith
  obtain ⟨Cd, A, hCd, hA, hbranch⟩ := stb_branch_ex
  obtain ⟨Can, hCan0, hCan⟩ := stb_analytic_ex ha
  obtain ⟨𝔪₁, henv⟩ := TwRowNode_env c C Ab ϑ hc hC hAb hϑ
  have hK1 := TwRowNode_one_le_K hc
  set Kc : ℝ := TwRowNode_K c with hKc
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
    fun Ag 𝔪 γ 𝔟 hAg h𝔪 l _ E m n Ωs _ P _ g N k hf CP Cv Cc B => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h𝔪e, h𝔪p⟩, ⟨hC12, hW⟩, h16, hK18⟩ := h𝔪
  have h := henv B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h𝔪e hf
  obtain ⟨-, -, hmesh, hdiv⟩ := hf
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ := h.hγ
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le h𝔪1) h.hγ𝔪
  have hγ𝔪 : γ ≤ 1 / 𝔪 := by
    rw [le_div_iff₀ h𝔪0]
    exact h.hγ𝔪
  have hk : StrictMono k := hdiv.1
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 :=
    (le_self_pow₀ h𝔪1 (by norm_num : 63 ≠ 0)).trans
      (h.hl.trans (mul_le_of_le_one_left (sq_nonneg _) hγ1))
  have hL1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪L
  have hL0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hL1
  have hK18' : 8000 / 3 * Kc ^ 18 < (l : ℝ) ^ 2 := by linarith
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  obtain ⟨hρ0, hρV⟩ := TwRowNode_rho (l := l) hc haρ hK18'
  refine ⟨TwSmoothTests_causal E 𝔪 γ 𝔟 aρ CP Cv _ B m g k hk, fun ℰ hℰ => ?_⟩
  have hadapt : CorrAdapted k ℰ := hℰ.1
  have hs := hadapt.1
  have hme := hadapt.2
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV' : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  set OK := TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv (𝔟 ^ (-ϑ)) B m g ℰ k with hOKdef
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    TwRowTests_OK_measurable E 𝔪 γ 𝔟 ρ CP Cv _ B m g ℰ k hk.monotone hadapt i
  -- the set of the tests as the tests of the one-cell family
  have hset : ∀ j, TwSmoothTests_set E 𝔪 γ 𝔟 aρ CP Cv (𝔟 ^ (-ϑ)) B m g k ℰ j =
      {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k OK smObs smObs (𝔟 ^ (-(dExp / 100)))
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
    obtain ⟨htimes, -⟩ := stb_stage (l := l) g hdiv hj h.h𝔟.le h𝔪1 hγ h.hl
    obtain ⟨-, ht1, -⟩ := htimes i hji hij
    have hs0 : dExp * Real.log 𝔟 ≤ gridTime g i := by
      have h2 := stb_time_mono g ((hk.monotone (Nat.zero_le j)).trans hji)
      rwa [hdiv.2.2.1] at h2
    exact ⟨hij, hok, hs0, ht1⟩
  have hnode : ∀ j < N, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ X ∈ smObs (l := l),
      (∀ w : Site l → ℂ,
        g.stepVarN γ i *
            ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2 ∧
        g.stepVarN γ i *
            ∑ y, ∑ p,
              ‖((stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2) ∧
      ∀ a b : Site l,
        ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
          (gridX g γ i ω) ∧
        ∀ y y' : Site l,
          ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i)
            (gridX g γ i ω) a b y y'‖ ≤
            128 * ((Cd + 16) * (Kc * (l : ℝ) ^ 2) ^ (A + 2)) ^ 3 := by
    intro j hj ω i hji hib
    obtain ⟨hij, hok, hs0, ht1⟩ := hpt j hj ω i hji hib
    exact smoothTests_node hCd hA hbranch hCan hCan0 h g ℰ k ω hs hk j i hji hij hs0 ht1 hρ0
      hρV hok
  have hd2 : ∀ j < N, ∀ X ∈ smObs (l := l), ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) := fun j hj X hX ω i hji hib a b =>
    ((hnode j hj ω i hji hib X hX).2 a b).1
  have hd : ∀ j < N, ∀ X ∈ smObs (l := l), ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) := fun j hj X hX ω i hji hib a b =>
    (hd2 j hj X hX ω i hji hib a b).differentiableAt (by norm_num)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hset j]
    exact stepTestProb_stageTestOK_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK
      smObs smObs _ _ j (fun i hi => gridPast_mono (ι := Site l) (Ωs := Ωs) hi.le _ (hOK i))
      stepTestProb_smObs_borel stepTestProb_smObs_borel (hd j hj) (hd2 j hj)
  -- the failure bound
  rw [hset j]
  obtain ⟨-, hT⟩ := stb_stage (l := l) g hdiv hj h.h𝔟.le h𝔪1 hγ h.hl
  have hθ0 : 0 < Can * (2 * 𝔟 ^ (-(dExp / 18))) :=
    mul_pos hCan0 (mul_pos two_pos (Real.rpow_pos_of_pos h𝔟0 _))
  have hfail := stb_stageFail (l := l) P E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' hγ h𝔪0 OK
    hOK smObs smObs stepTestProb_smObs_borel stepTestProb_smObs_borel
    (tol := 𝔟 ^ (-(dExp / 100))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))
    (θ := Can * (2 * 𝔟 ^ (-(dExp / 18)))) (T := 2 * L₀)
    (K := 128 * ((Cd + 16) * (Kc * (l : ℝ) ^ 2) ^ (A + 2)) ^ 3) (M := γ * g.mesh) j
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
  have hdraw := stb_rate_draw (l := l) g (γ := γ) hγ h.hγ𝔪 h𝔪1 (DS := DS + 1)
    (Ag := 6 * A + 26 + DS) (h𝔪sq _ hC12) h𝔪L hmesh' (by linarith) (by linarith) (k j) (k (j + 1))
  have hLB : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) h.hlB 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    push_cast
    ring_nf
  have hbe : 𝔪 ^ (dExp * 32 / 900 / Ab) ≤ 𝔟 ^ (dExp * 32 / 900) := by
    have hroot𝔟 : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
      have h1 := Real.rpow_le_rpow h𝔪0.le h.h𝔪𝔟 (show 0 ≤ 1 / Ab by positivity)
      rwa [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel hAb0.ne', Real.rpow_one] at h1
    calc 𝔪 ^ (dExp * 32 / 900 / Ab) = (𝔪 ^ (1 / Ab)) ^ (dExp * 32 / 900) := by
          rw [← Real.rpow_mul h𝔪0.le]
          ring_nf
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
  -- the chaos term at the variance `γ ≤ 1/𝔪`
  have hmesh0 : 0 ≤ g.mesh :=
    nonneg_of_mul_nonneg_right
      ((stb_stepVar g hγ.le 0).1.trans (stb_stepVar_mesh g hγ.le 0)) hγ
  have hmono : γ * g.mesh * γ ≤ 1 / 𝔪 * g.mesh * (1 / 𝔪) := by
    have h𝔪i : (0 : ℝ) ≤ 1 / 𝔪 := (one_div_pos.2 h𝔪0).le
    exact mul_le_mul (mul_le_mul_of_nonneg_right hγ𝔪 hmesh0) hγ𝔪 hγ.le
      (mul_nonneg h𝔪i hmesh0)
  have hchaosγ : 2 * ((Fintype.card (Site l) : ℝ) ^ 2 *
        (8 * (γ * g.mesh * γ * (Fintype.card (Site l) : ℝ) ^ 2 *
            (128 * ((Cd + 16) * (Kc * (l : ℝ) ^ 2) ^ (A + 2)) ^ 3) ^ 2) /
          (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-(DS + 1)) / 12 :=
    le_trans (by gcongr) hchaos
  have hfin : 𝔪 ^ (-DS) / 192 + 𝔪 ^ (-DS) / 192 + 𝔪 ^ (-DS) / 192 = 𝔪 ^ (-DS) / 64 := by ring
  rw [← hfin]
  exact add_le_add (add_le_add (hdraw.trans hrate) (hprim.trans hrate)) (hchaosγ.trans hrate)

end

end AndersonEdge
