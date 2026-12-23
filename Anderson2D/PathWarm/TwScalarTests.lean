module

public import Anderson2D.PathWarm.TwScalarNode

/-!
# The scalar tests at the transition

The tests of the field `diag ν`, of `Q` and of the normalized inverse (13.14) [cl:primitive] at the
transition frame of §20, stopped at the first node at which the scalar part of (14.2) [wa:ordinary]
or the passive bound fails, and their conditional failure probability.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage Anderson2D.Warm

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The observables of the scalar primitives at the transition: the field `diag ν` and `Q`. -/
def twScalarTests_obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  [fun _ d => diagonal d.ν, fun _ d => analyticQ d.G d.β]

/-- The scalar tests of stage `j`: the draws, the primitives of `diag ν` and `Q` at tolerance
`𝔟^{−d/100}`, the second-order sums of `diag ν`, `Q`, `𝒦` at tolerance `l^{−8}`, and the normalized
inverse test (13.14) [cl:primitive], all stopped by the node condition. -/
def twScalarTests_family (E 𝔪 𝔟 ρ CP C Δ Cp L₀ : ℝ) (m : ℂ) {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k)
      twScalarTests_obs (twScalarTests_obs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j ∧
    InvTestOKE E 𝔪 𝔟 ρ m g ℰ k (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k) L₀
      (𝔟 ^ (-(dExp / 100))) ω j}

/-- The conclusion of the inverse rule (13.13) [cl:inverse] and of the bracket of (13.14)
[cl:primitive] at one size, with the constant `D`. -/
def twScalarTests_Inv (l : ℕ) [NeZero l] (D a E 𝔪 : ℝ) (m : ℂ) : Prop :=
  ∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
    BranchState' H0 E (1 / 𝔪) m.im a (4 / 3) 𝔪 ν U p → 0 ≤ p.2 →
    let d := baseBranch H0 E (1 / 𝔪) m.im ν p
    let ε := d.J 0 / d.m
    let Kd := offConstInv d.Lap
    let Nr : Site l → Matrix (Site l) (Site l) ℝ := fun j =>
      (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
    LoewnerLe ((1 / 2 : ℝ) • stepTestBound_Uref E 𝔪 m p.2) Kd →
    LoewnerLe Kd ((2 : ℝ) • stepTestBound_Uref E 𝔪 m p.2) →
    LoewnerLe (∑ j, Nr j * stepTestBound_Uref E 𝔪 m p.2 * Nr j)
        ((D * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • d.Lap) ∧
      ∀ r : ℝ, p.2 ≤ r →
        LoewnerLe (Kd * offConstInv (stepTestBound_Uref E 𝔪 m r) * Kd) ((2 : ℝ) • Kd) →
        LoewnerLe (∑ j, (Kd * Nr j * Kd) * offConstInv (stepTestBound_Uref E 𝔪 m r) *
            (Kd * Nr j * Kd))
          ((D * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • stepTestBound_Uref E 𝔪 m r)

/-- The size of the noise at a node: `ε^{2/3} + ε ≤ 2𝔟^{−d/18}` from `0 ≤ ε ≤ 𝔟^{−d/12}`. -/
theorem tw_scalar_eps {ε 𝔟 : ℝ} (h𝔟 : 1 < 𝔟) (h0 : 0 ≤ ε) (h1 : ε ≤ 𝔟 ^ (-(dExp / 12))) :
    ε ^ (2 / 3 : ℝ) + ε ≤ 2 * 𝔟 ^ (-(dExp / 18)) := by
  have hdE : 0 < dExp := by norm_num [dExp]
  have h2 : ε ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 18)) := by
    calc ε ^ (2 / 3 : ℝ) ≤ (𝔟 ^ (-(dExp / 12))) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow h0 h1 (by norm_num)
      _ = 𝔟 ^ (-(dExp / 18)) := by
          rw [← Real.rpow_mul (by linarith)]
          congr 1
          ring
  have h3 : 𝔟 ^ (-(dExp / 12)) ≤ 𝔟 ^ (-(dExp / 18)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟.le (by linarith)
  linarith

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

set_option maxHeartbeats 1000000 in
-- the field, the normalized inverse and their caps share the node context
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- At a node before the stop, for the one-cell family of a symmetric `ℰ`: `diag ν` and `Q` have the
bracket `v_i∑_y‖∂_yF w‖² ≤ θΔs_i‖w‖²` and its adjoint form, `θ = 2C_θ𝔟^{−d/18}`; `diag ν`, `Q`, `𝒦`
are `C²` in the potential with Hessian entries at most `K = 128T³ + C_kV⁶K₁³(8V³)⁴`,
`K₁ = 65600V²T⁶`, `T = (C_d + 16)V^{A+2}`, `V = l²`; and `∂_y𝒦 = R_y` is real symmetric, kills
constants and has the normalized bracket of (13.14) [cl:primitive]. -/
private theorem twst_node {Cd A Can CW Ck D Cθ : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) (hCan0 : 0 < Can)
    {E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp : ℝ} {m : ℂ} (h : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m)
    (hCan : stepTestBound_Analytic Can (1 * (2 * B₀ + 64)))
    (hCW : stepTestBound_Loc CW (1 * (2 * B₀ + 64)))
    (hCk : BaseExpand_Kcap l Ck) (hCk0 : 0 < Ck)
    (hInv : twScalarTests_Inv l D (1 * (2 * B₀ + 64)) E 𝔪 m) (hD : 0 < D)
    (hCθ : Can ≤ Cθ ∧ 4 * CW ≤ Cθ ∧ 3 * D ≤ 2 * Cθ)
    (hCp : 1 ≤ Cp) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (j i : ℕ) (hji : k j ≤ i) (hij : i < k (j + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i) :
    (∀ X ∈ twScalarTests_obs (l := l), ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2) ∧
    (∀ X ∈ twScalarTests_obs (l := l) ++ [kObs], ∀ a a' : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a a')
        (gridX g (1 / 𝔪) i ω) ∧
      ∀ y y' : Site l, ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' y y'‖ ≤
        128 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 3 + Ck * ((l : ℝ) ^ 2) ^ 6 *
          (65600 * ((l : ℝ) ^ 2) ^ 2 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 6) ^ 3 *
          (8 * ((l : ℝ) ^ 2) ^ 3) ^ 4) ∧
    ∃ R : Site l → Matrix (Site l) (Site l) ℝ,
      (∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j kObs i y =
        (R y).map Complex.ofReal) ∧
      (∀ y, (R y)ᵀ = R y) ∧ (∀ y, R y * constProj = 0) ∧
      ∀ r, gridTime g i ≤ r → r ≤ gridTime g i + 1 → ∀ S W : Matrix (Site l) (Site l) ℝ,
        Sᵀ = S → Wᵀ = W → S * S = stepTestBound_Uref E 𝔪 m r → S * W = offConst →
        W * W = offConstInv (stepTestBound_Uref E 𝔪 m r) →
        LoewnerLe (g.stepVarN (1 / 𝔪) i • ∑ y, (W * R y * W) * (W * R y * W))
          ((Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i)) •
            offConst) := by
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hY := h.hY0
  have hs0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨-, hPt, hst, hbd, -, hP, hRSd, -, hy, hε1, hε0, -, hdetp, hent4, hK0, hKlo, hKhi⟩ :=
    tw_scalar_node hCd hA hbr h hCp g ℰ k ω hs hk j i hji hij ht hord
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hRE := stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij
  have hdE : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set U := stepTestBound_U ((l : ℝ) ^ 2) ρ p with hU
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i with hd
  set V₀ : ℝ := (l : ℝ) ^ 2 with hV₀
  set T := (Cd + 16) * V₀ ^ (A + 2) with hT
  have hobs : ∀ X Z, stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z =
      X d (baseBranch H0 E (1 / 𝔪) m.im ν (Z, p.2)) := by
    intro X Z
    rw [stageObsFn_eq_E, hcorr, stageObsFnE, ← hdE]
    unfold stageLocalE
    rw [← hRE]
    rfl
  have hRS : RealSym H0 := hPt.realSym
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hbranch : IsBranch' H0 E (1 / 𝔪) ν U := hst.2.2.2.2.1
  have hpU : p ∈ U := hst.2.2.2.2.2.1
  have hT1 := hP.one_le_T
  have hV1 := hP.one_le
  have hVT : V₀ ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans hP.sq_le
  have hy2 : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := fun x => by
    constructor <;> linarith [(hy x).1, (hy x).2]
  have hb18 : 0 ≤ 𝔟 ^ (-(dExp / 18)) := Real.rpow_nonneg h𝔟0.le _
  have hθ := tw_scalar_eps h.h𝔟 hε0 hε1
  have hε2 : d.J 0 / d.m ≤ 2 * 𝔟 ^ (-(dExp / 18)) := by
    have := Real.rpow_nonneg hε0 (2 / 3 : ℝ)
    linarith
  have hCθ0 : 0 ≤ Cθ := by linarith [hCθ.1]
  have hθ0 : 0 ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by positivity
  have hβ : 0 < remVar (1 / 𝔪) (gridTime g i) := mul_pos hγ (Real.exp_pos _)
  have hsq : 0 < Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) := Real.sqrt_pos.2 hβ
  have hsqc : ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hsq.ne'
  have hv := stb_stepVar g hγ.le i
  have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hUo : IsOpen U := hbranch.1
  have hw0 : ∀ w : Site l → ℂ, 0 ≤ ∑ p, ‖w p‖ ^ 2 := fun w =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHbig : 0 ≤ Ck * V₀ ^ 6 * (65600 * V₀ ^ 2 * T ^ 6) ^ 3 * (8 * V₀ ^ 3) ^ 4 := by
    have : 0 ≤ V₀ := by linarith
    positivity
  have hYV : m.im ≤ V₀ := h.hYm.trans ((le_self_pow₀ h𝔪1 (by norm_num)).trans h.hl64)
  have hγY : 1 / 𝔪 * m.im ≤ V₀ ^ 2 := by
    have h1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; linarith
    nlinarith
  -- a function of the state with caps is `C²` at the node with a bounded Hessian
  have hreg : ∀ (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) (a b : Site l)
      (G : (Site l → ℝ) × ℝ → ℂ) (W : Set ((Site l → ℝ) × ℝ)) (K : ℝ), IsOpen W → p ∈ W →
      ContDiffOn ℝ 3 G W → ‖iteratedFDeriv ℝ 2 G p‖ ≤ K →
      (∀ Z, X d (baseBranch H0 E (1 / 𝔪) m.im ν (Z, p.2)) a b = G (Z, p.2)) →
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b) p.1 ∧
        ∀ y y' : Site l, ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i) p.1 a b y y'‖ ≤
          K := by
    intro X a b G W K hWo hpW hG hK hX
    have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b) =
        fun Z => G (Z, p.2) := funext fun Z => by rw [hobs X Z, hX Z]
    refine ⟨?_, fun y y' => ?_⟩
    · rw [e]
      exact ((hG.contDiffAt (hWo.mem_nhds hpW)).comp (f := fun Z => (Z, p.2)) p.1
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
    · simp only [stageHess, of_apply, e]
      exact (stb_quad_le hWo hG hpW y y').trans hK
  -- the field
  set Xf : RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
    fun _ d => diagonal d.ν with hXf
  have hYc : (m.im : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hfield : ∀ a b Z, Xf d (baseBranch H0 E (1 / 𝔪) m.im ν (Z, p.2)) a b =
      if a = b then ν (Z, p.2) a * ((m.im⁻¹ : ℝ) : ℂ) else 0 := by
    intro a b Z
    simp only [hXf, diagonal_apply]
    split_ifs with hab
    · change ν (Z, p.2) a / (m.im : ℂ) = _
      push_cast
      rw [div_eq_mul_inv]
    · rfl
  have hDf : ∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j Xf i y =
      diagonal fun a => ((d.y a : ℝ) : ℂ) * (baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
        ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) := by
    intro y
    ext a b
    simp only [stepTestBound_D, of_apply]
    have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j Xf i Z a b) =
        fun Z => if a = b then ν (Z, p.2) a * ((m.im⁻¹ : ℝ) : ℂ) else 0 :=
      funext fun Z => by rw [hobs Xf Z, hfield a b Z]
    rw [e]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, diagonal_apply_eq]
      have hdiff : DifferentiableAt ℝ (fun Z => ν (Z, p.2) a) p.1 := by
        have h1 : DifferentiableAt ℝ (fun q => ν q a) p :=
          ((hP.cap_nu a).2.1.contDiffAt (hP.isOpen.mem_nhds hpU)).differentiableAt
            (by norm_num)
        exact h1.comp (f := fun Z => (Z, p.2)) p.1
          (differentiableAt_id.prodMk (differentiableAt_const _))
      rw [fderiv_mul_const hdiff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hco := (baseBranch_coeff hst y a).1
      simp only [noiseCoef] at hco
      have hD' : fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single y 1) =
          (((ν p a).im : ℝ) : ℂ) * (baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
            ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) := by
        rw [eq_div_iff hsqc, mul_comm]
        exact hco
      have hyd : d.y a = (ν p a).im / m.im := by
        rw [← hbd]
        change (ν p a / (m.im : ℂ)).im = _
        rw [Complex.div_ofReal_im]
      rw [hD', hyd]
      push_cast
      field_simp
    · simp [hab]
  -- the normalized inverse at the node
  obtain ⟨hLT, hLP⟩ := stb_lap (Y := m.im) hRS hγ hY hbranch hpU
  rw [← hbd] at hdetp hent4 hK0 hKlo hKhi
  obtain ⟨W, hWo, hpW, hWU, -, hKc⟩ := stb_K_node hP hγ hY hγY hpU hCk stb_card hdetp hent4
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hdetp
  have hnoiseK := fun y => stb_K_noise (F := fun q => (baseBranch H0 E (1 / 𝔪) m.im ν q).Lap)
    hγ hWo hpW (fun a b => ((be_cap_lap hP hγ hY hγY a b).2.1.mono hWU).of_le (by norm_num))
    (fun q hq => (stb_lap hRS hγ hY hbranch (hWU hq)).1)
    (fun q hq => (stb_lap hRS hγ hY hbranch (hWU hq)).2) hdetp y
  set Kd := offConstInv (baseBranch H0 E (1 / 𝔪) m.im ν p).Lap with hKd
  set Nr : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
    (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p y).map Complex.re with hNr
  set R : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
    (-(Real.sqrt (remVar (1 / 𝔪) (gridTime g i)))⁻¹) • (Kd * Nr y * Kd) with hR
  have hDK : ∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j kObs i y =
      (R y).map Complex.ofReal := by
    intro y
    have h1 : noiseM (1 / 𝔪) (fun q => (offConstInv (baseBranch H0 E (1 / 𝔪) m.im ν q).Lap).map
        fun x => (x : ℂ)) p y = ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) •
          stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j kObs i y := by
      ext a b
      simp only [noiseM, noiseCoef, stepTestBound_D, of_apply, Matrix.smul_apply, smul_eq_mul, hobs]
      rfl
    have h2 := (hnoiseK y).1
    rw [h1] at h2
    exact smul_right_injective _ hsqc h2
  refine ⟨?_, ?_, R, hDK, fun y => ?_, fun y => ?_, ?_⟩
  · -- the brackets of `diag ν` and `Q`
    intro X hX w
    simp only [twScalarTests_obs, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · change g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j Xf i y *ᵥ w) p‖ ^ 2 ≤ _ ∧
        g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j Xf i y)ᴴ *ᵥ w) p‖ ^ 2 ≤ _
      simp only [hDf, diagonal_conjTranspose]
      have hrow := hCW l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst
      have hK : 4 * (CW * (d.J 0 / d.m)) ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by
        rw [← mul_assoc]
        exact mul_le_mul hCθ.2.1 hε2 hε0 hCθ0
      have hDn : ∀ (D : Site l → Site l → ℂ), (∀ y a, ‖D y a‖ ^ 2 =
          d.y a ^ 2 * (‖(baseBranch H0 E (1 / 𝔪) m.im ν p).u y a‖ ^ 2 /
            remVar (1 / 𝔪) (gridTime g i))) →
          ∀ a, remVar (1 / 𝔪) (gridTime g i) * ∑ y, ‖D y a‖ ^ 2 ≤ 4 * (CW * (d.J 0 / d.m)) := by
        intro D hDn a
        have h1 := hrow a
        rw [hbd] at h1
        simp only [hDn]
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_left_comm, mul_div_cancel₀ _ hβ.ne']
        have h4 : d.y a ^ 2 ≤ 4 := by nlinarith [(hy2 a).1, (hy2 a).2]
        rw [hbd]
        exact mul_le_mul h4 h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      have hn1 : ∀ y a, ‖((d.y a : ℝ) : ℂ) * (baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
          ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ)‖ ^ 2 =
          d.y a ^ 2 * (‖(baseBranch H0 E (1 / 𝔪) m.im ν p).u y a‖ ^ 2 /
            remVar (1 / 𝔪) (gridTime g i)) := by
        intro y a
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsq.le,
          div_pow, Real.sq_sqrt hβ.le, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc]
      refine ⟨(stb_diagBracket _ hv.2 hΔs (hDn _ hn1) w).trans ?_,
        (stb_diagBracket _ hv.2 hΔs (hDn _ fun y a => (by
          rw [Pi.star_apply, norm_star, hn1])) w).trans ?_⟩ <;>
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hΔs) (hw0 w)
    · have hAn := hCan l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst _ (Or.inl rfl)
      rw [hbd] at hAn
      have hnoise : ∀ y, noiseM (1 / 𝔪) (fun p' => analyticQ
          (baseBranch H0 E (1 / 𝔪) m.im ν p').G (baseBranch H0 E (1 / 𝔪) m.im ν p').β) p y =
          ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) •
            stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
              (fun _ d => analyticQ d.G d.β) i y := by
        intro y
        ext a b
        simp only [noiseM, noiseCoef, stepTestBound_D, of_apply, Matrix.smul_apply, smul_eq_mul,
          hobs]
        rfl
      have hCθ' : Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) ≤
          Cθ * (2 * 𝔟 ^ (-(dExp / 18))) :=
        mul_le_mul hCθ.1 hθ (add_nonneg (Real.rpow_nonneg hε0 _) hε0) hCθ0
      have hCθ1 : 0 ≤ Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) :=
        mul_nonneg hCan0.le (add_nonneg (Real.rpow_nonneg hε0 _) hε0)
      refine ⟨(stb_br _ hβ hv.2 hΔs hCθ1 ?_ w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCθ' hΔs) (hw0 w)),
        (stb_br' _ hβ hv.2 hΔs hCθ1 ?_ w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCθ' hΔs) (hw0 w))⟩
      · simp only [← hnoise]
        exact hAn.2.1
      · simp only [← hnoise]
        exact hAn.2.2
  · -- the regularity and the Hessians
    intro X hX a a'
    have hT3 : 0 ≤ 128 * T ^ 3 := by positivity
    simp only [twScalarTests_obs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · have hYi : ‖((m.im⁻¹ : ℝ) : ℂ)‖ ≤ 3 * V₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hY)]
        have h1 := (hP.field p hpU a).2
        have h2 : (ν p a).im = m.im * d.y a := by
          rw [← hbd]
          change _ = m.im * (ν p a / (m.im : ℂ)).im
          rw [Complex.div_ofReal_im]
          field_simp
        rw [h2] at h1
        rw [inv_le_comm₀ hY (by positivity)]
        have h3 : (2 * V₀)⁻¹ = 1 / 2 * V₀⁻¹ := by rw [mul_inv]; norm_num
        have h6 : (3 * V₀)⁻¹ = 1 / 3 * V₀⁻¹ := by rw [mul_inv]; norm_num
        have h4 := (hy a).2
        have h5 : 0 < V₀⁻¹ := by positivity
        rw [h3] at h1
        rw [h6]
        nlinarith
      have hcap : branchStep_cap U (fun q => if a = a' then ν q a * ((m.im⁻¹ : ℝ) : ℂ) else 0)
          (24 * V₀ * T) := by
        by_cases hab : a = a'
        · simp only [hab, ite_true]
          exact be_cap_mono (be_cap_mul hP.isOpen (hP.cap_nu a') (be_cap_const (U := U) hYi))
            (le_of_eq (by ring))
        · simp only [hab, ite_false]
          exact be_cap_const (by rw [norm_zero]; positivity)
      refine hreg Xf a a' _ U _ hUo hpU hcap.2.1 ((hcap.2.2 p hpU 2 (by norm_num)).trans ?_)
        (hfield a a')
      have h1 : V₀ * T ≤ T * T := mul_le_mul_of_nonneg_right hVT (by linarith)
      have h2 : T * T ≤ T ^ 3 := by nlinarith
      linarith
    · have h1 := be_obs_Q hP hY a a'
      refine hreg _ a a' _ U _ hUo hpU h1.2.1 ((h1.2.2 p hpU 2 (by norm_num)).trans ?_)
        fun Z => rfl
      have : 0 ≤ T ^ 3 := by positivity
      linarith
    · refine hreg _ a a' _ W _ hWo hpW (hKc a a').1 (((hKc a a').2 p hpW 2 (by simp)).trans ?_)
        fun Z => rfl
      linarith
  · simp only [hR, transpose_smul]
    congr 1
    exact (hnoiseK y).2.1
  · simp only [hR, Matrix.smul_mul]
    have h1 : Kd * Nr y * Kd * constProj = 0 := (hnoiseK y).2.2
    rw [h1, smul_zero]
  · -- the normalized bracket of `𝒦`
    intro r hr1 hr2 S W' hST hWT hSS hSW hWW
    have hr0 : 0 ≤ r := hs0.trans hr1
    have hfr := refU_facts 𝔪 h𝔪0 l E m cg Cg h.hcg h.hm h.hfree r hr0
    have hcomp := (refU_comparable 𝔪 h𝔪0 l E m cg Cg h.hcg h.hm h.hfree hs0 hr1 hr2).1
    have hK2r : LoewnerLe Kd ((2 : ℝ) • stepTestBound_Uref E 𝔪 m r) := fun f => by
      have h1 := hKhi f
      have h2 := hcomp f
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have hsand := loewner_sandwich (by norm_num) hKT hfr.1 hK0 hKP hfr.2.2.1 hfr.2.2.2 hK2r
    have hyb : ∀ x, 1 / 2 ≤ (baseBranch H0 E (1 / 𝔪) m.im ν p).y x ∧
        (baseBranch H0 E (1 / 𝔪) m.im ν p).y x ≤ 2 := by
      rw [hbd]; exact hy2
    have hI := hInv H0 ν U p hst hs0
    dsimp only at hI
    have hM := (hI hyb hKlo hKhi).2 r hr1 hsand
    have hm12 : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔟 ^ (-(dExp / 18)) := by
      calc 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (2 * (-(dExp / 18))) :=
            Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [dExp])
        _ = (𝔪 ^ (2 : ℝ)) ^ (-(dExp / 18)) := Real.rpow_mul h𝔪0.le _ _
        _ ≤ 𝔟 ^ (-(dExp / 18)) := Real.rpow_le_rpow_of_nonpos h𝔟0
            (by rw [Real.rpow_two]; exact h.h𝔟𝔪) (by norm_num [dExp])
    have hc : D * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))) ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by
      calc D * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))) ≤
          D * (3 * 𝔟 ^ (-(dExp / 18))) := mul_le_mul_of_nonneg_left (by linarith) hD.le
        _ = (3 * D) * 𝔟 ^ (-(dExp / 18)) := by ring
        _ ≤ (2 * Cθ) * 𝔟 ^ (-(dExp / 18)) := mul_le_mul_of_nonneg_right hCθ.2.2 hb18
        _ = Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by ring
    rw [← hbd] at hc
    exact stb_K_bracket (Kd := Kd) (Nr := Nr) (Ur := stepTestBound_Uref E 𝔪 m r) hβ hST hWT hSS
      hSW hWW hM hv.1 hv.2 hc hθ0

/-! ### The tests as a step unit -/

/-- For `ℰ = stageCorrE c` the scalar tests are the tests of the one-partition family `c`. -/
private theorem twst_eq {κ : Type} (E 𝔪 𝔟 ρ CP C Δ Cp L₀ : ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (j : ℕ) :
    twScalarTests_family E 𝔪 𝔟 ρ CP C Δ Cp L₀ m g k (stageCorrE c) j =
      {ω | StageTestOK E 𝔪 𝔟 ρ m g c k
        (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g (stageCorrE c) k)
        twScalarTests_obs (twScalarTests_obs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j ∧
      InvTestOK E 𝔪 𝔟 ρ m g c k (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g (stageCorrE c) k) L₀
        (𝔟 ^ (-(dExp / 100))) ω j} := by
  simp only [twScalarTests_family, StageTestOK, StageTestOKE, InvTestOK, InvTestOKE,
    stageObsFn_eq_E]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scalar tests of stage `j` for the symmetrized corrections read the corrections at joins
`≤ j` only. -/
private theorem twst_causal (E 𝔪 𝔟 ρ CP C Δ Cp L₀ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (hk : StrictMono k) :
    TestCausalE fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      twScalarTests_family E 𝔪 𝔟 ρ CP C Δ Cp L₀ m g k (stageCorrE (oneCell ℰ)) j := by
  intro ℰ ℰ' j ω h
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have hc : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
      (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' =>
    ⟨rfl, funext fun _ => h j' hj'⟩
  obtain ⟨-, hN⟩ := stepTestProb_node_causal E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl k hk ω j hc
  have hF := fun i hi hi' => (stepTestProb_local_causal E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl k
    hk ω j hc i hi hi').2
  have hOK : ∀ r, r < k (j + 1) - k j →
      (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g (stageCorrE (oneCell ℰ)) k ω (k j + r) ↔
        passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g (stageCorrE (oneCell ℰ')) k ω (k j + r)) := by
    intro r hr
    obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
    simp only [passDiagTests_stop, ← stageRoot_eq_E, ← stageData_eq_E, hR, hD]
  simp only [twst_eq, Set.mem_ofPred_eq]
  rw [stepTestProb_stageTestOK_congr E 𝔪 𝔟 ρ m g _ _ k hk _ _ _ _ _ _ ω j hOK hF,
    stepTestProb_invTestOK_congr E 𝔪 𝔟 ρ m g _ _ k hk _ _ L₀ _ ω j hOK
      fun i hi hi' => hF i hi hi' _]

end Node

private theorem twst_borel : ∀ X ∈ twScalarTests_obs (l := l) ++ [kObs],
    stepTestProb_ObsBorel X := by
  intro X hX
  simp only [twScalarTests_obs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl
  · refine stepTestProb_obsBorel_local (X := fun d => diagonal d.ν) fun _ _ => ?_
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact (measurable_pi_apply b).comp measurable_snd
    · simp only [hab, ↓reduceIte]
      exact measurable_const
  · exact stepTestProb_scObs_borel _ (by simp [scObs])
  · exact stepTestProb_kObs_borel

set_option maxHeartbeats 1000000 in
-- the node bounds, both failure bounds and the rates share one context
/-- The scalar tests at a transition frame: causal in the corrections, measurable for the past at
the end of the stage, and failing with conditional probability at most `𝔪^{−D_*}/64`. -/
theorem twScalarTests_prob (κ c C Ab B₀ DS aρ ϑ Cp L₀ : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hDS : 0 ≤ DS) (haρ : 19 ≤ aρ) (hϑ : 0 < ϑ) (hCp : 1 ≤ Cp)
    (hL₀ : 0 < L₀) :
    ∃ Ag₀ 𝔪₀ : ℝ, ∀ (Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
      Ag₀ ≤ Ag → 𝔪₀ ≤ 𝔪 → TwFrame κ c C Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k → ∀ CP C' Cc : ℝ,
      StepTestsE (l := l) 𝔪 DS P k N (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
        fun ℰ j => twScalarTests_family E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C' (𝔟 ^ (-ϑ)) Cp L₀ m g k
          (stageCorrE (oneCell ℰ)) j := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < 1 * (2 * B₀ + 64) := by linarith
  obtain ⟨Can, hCan0, hCan⟩ := stb_analytic_ex ha
  obtain ⟨CW, hCW0, hW⟩ := loc_facts (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num) ha
  have hLoc : stepTestBound_Loc CW (1 * (2 * B₀ + 64)) := fun L _ H0 E γ Y 𝔟 ν U p hst =>
    (hW L H0 E γ Y 𝔟 ν U p hst).2.2.2.2.2.2.2.2.1
  obtain ⟨D, 𝔪i, hD, hcl⟩ :=
    tw_scalar_inverse (4 / 3) (1 * (2 * B₀ + 64)) c C c C (B₀ + 1) (by norm_num) ha hc hC hc
  obtain ⟨Ck, hCk0, hCk⟩ := offConstInv_caps
  obtain ⟨𝔪e, henv⟩ := tw_scalar_env κ c C Ab B₀ aρ ϑ hc hC hAb hB₀ haρ hϑ
  set Cθ : ℝ := Can + 4 * CW + 3 * D / 2 with hCθdef
  have hCθ0 : 0 < Cθ := by positivity
  have hCθ : Can ≤ Cθ ∧ 4 * CW ≤ Cθ ∧ 3 * D ≤ 2 * Cθ := ⟨by linarith, by linarith, by linarith⟩
  have hdE : 0 < dExp := by norm_num [dExp]
  have hT : 0 < 2 * L₀ := by linarith
  have hDS1 : 0 ≤ DS + 1 := by linarith
  obtain ⟨𝔪p, h𝔪p, hlog⟩ := stb_log_large (K0 := Real.log (24 * (2 * L₀ + 4)))
    (K1 := 2 * B₀ + 2 + (DS + 1)) (K2 := 32 * Cθ * L₀) (e := dExp * 32 / 900 / Ab)
    (Real.log_nonneg (by nlinarith)) (by linarith) (by positivity) (by positivity)
  set C12 : ℝ := Nat.factorial 12 * 2 ^ 12 with hC12
  set CK : ℝ := 128 * (Cd + 16) ^ 3 + Ck * 65600 ^ 3 * (Cd + 16) ^ 18 * 8 ^ 4 with hCK
  have hCK0 : 0 < CK := by positivity
  refine ⟨36 * A + 133 + (DS + 1),
    max (max (max 𝔪e 𝔪p) (max (24 * C12) (384 * CK ^ 2))) 𝔪i, ?_⟩
  intro Ag 𝔪 𝔟 l _ E m n Ωs _ P _ g N k hAg h𝔪 hfr CP C' Cc
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h𝔪e, h𝔪p'⟩, h𝔪D, h𝔪K⟩, h𝔪i⟩ := h𝔪
  obtain ⟨⟨cg, Cg, h⟩, hb1, hYlo, hYhi, hsy⟩ := henv L₀ Ag 𝔪 𝔟 l E m n g N k h𝔪e hfr
  obtain ⟨h𝔟0, -, h𝔪b, -, -, hlB, -, hm, -, hmesh', hdiv⟩ := hfr
  have h𝔪2 := h.h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY := h.hY0
  have hsq : ∀ x : ℝ, x ≤ 𝔪 → x ≤ 𝔪 ^ 2 := fun x hx => by nlinarith
  have hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans h.hl64
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hV𝔪
  have hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(36 * A + 133 + (DS + 1))) :=
    le_trans hmesh' (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hInv : twScalarTests_Inv l D (1 * (2 * B₀ + 64)) E 𝔪 m := fun H0 ν U p hst hp =>
    hcl 𝔪 h𝔪i l hlB E m hm hYlo hYhi hsy H0 ν U p hst hp
  have hst := fun j (hj : j < N) => stb_stage g hdiv hj h.h𝔟.le h𝔪1 h.hl64
  have hk := hdiv.1
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  refine ⟨twst_causal E 𝔪 𝔟 ρ CP C' (𝔟 ^ (-ϑ)) Cp L₀ m g k hk, fun ℰ hℰ => ?_⟩
  have hs := hℰ.1.1
  have hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).Φ j ω i) :=
    fun j _ => hℰ.1.2 j
  have hV' : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).V j ω i) :=
    fun _ _ => measurable_const
  have h1c : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hEq := twst_eq E 𝔪 𝔟 ρ CP C' (𝔟 ^ (-ϑ)) Cp L₀ m g k (oneCell ℰ)
  simp only [h1c] at hEq ⊢
  set OK := passDiagTests_stop E 𝔪 𝔟 ρ CP C' (𝔟 ^ (-ϑ)) Cp m g ℰ k with hOKdef
  have hsc : ∀ j < N, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → _ :=
    fun j hj ω i h1 h2 => by
      have hlt : i - k j < stageStop (OK ω) k j := by omega
      have hord := stepTestProb_stop_ok _ k j hlt
      rw [Nat.add_sub_cancel' h1] at hord
      have := stepTestProb_stop_le (OK ω) k j
      have := hk (Nat.lt_add_one j)
      have hij : i < k (j + 1) := by omega
      exact twst_node hCd hA hbr hCan0 h hCan hLoc (hCk l) hCk0 hInv hD hCθ hCp g ℰ k ω hs hk j i
        h1 hij ((hst j hj).1 i h1 hij).2.1 hord
  have hreg : ∀ j, j < N → ∀ X ∈ twScalarTests_obs (l := l) ++ [kObs], ∀ ω i, k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := fun j hj X hX ω i h1 h2 a b =>
    ((hsc j hj ω i h1 h2).2.1 X hX a b).1
  have hdiff : ∀ j, j < N → ∀ X ∈ twScalarTests_obs (l := l) ++ [kObs], ∀ ω i, k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := fun j hj X hX ω i h1 h2 a b =>
    (hreg j hj X hX ω i h1 h2 a b).differentiableAt (by norm_num)
  have hKmem : kObs ∈ twScalarTests_obs (l := l) ++ [kObs] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hOKm : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    passDiagTests_stop_measurable E 𝔪 𝔟 ρ CP C' _ Cp m g ℰ k hk.monotone hℰ.1 i
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hOK' : ∀ i < k (j + 1), MeasurableSet[gridPast (k (j + 1))] {ω | OK ω i} :=
      fun i hi => (gridPast_mono hi.le) _ (hOKm i)
    have h1 := stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK
      twScalarTests_obs (twScalarTests_obs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) j hOK'
      (fun X hX => twst_borel X (List.mem_append_left _ hX)) twst_borel
      (fun X hX => hdiff j hj X (List.mem_append_left _ hX)) (hreg j hj)
    have h2 := stepTestProb_invTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK L₀
      (𝔟 ^ (-(dExp / 100))) j hOK' stepTestProb_kObs_borel (hdiff j hj _ hKmem)
    rw [hEq j]
    exact h1.inter h2
  · have hb18 : 0 < 𝔟 ^ (-(dExp / 18)) := Real.rpow_pos_of_pos h𝔟0 _
    have hθ : 0 < Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := mul_pos hCθ0 (mul_pos two_pos hb18)
    have htol : 0 < 𝔟 ^ (-(dExp / 100)) := Real.rpow_pos_of_pos h𝔟0 _
    have hF1 := stb_stageFail P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' h𝔪0 OK hOKm
      twScalarTests_obs (twScalarTests_obs ++ [kObs])
      (fun X hX => twst_borel X (List.mem_append_left _ hX)) twst_borel
      (tol := 𝔟 ^ (-(dExp / 100))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))
      (θ := Cθ * (2 * 𝔟 ^ (-(dExp / 18)))) (T := 2 * L₀)
      (K := CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) (M := 1 / 𝔪 * g.mesh) j
      htol (Real.rpow_pos_of_pos (by linarith) _) hθ hT (hst j hj).2
      (fun i => stb_stepVar_mesh g (one_div_pos.2 h𝔪0).le i)
      (fun X hX => hdiff j hj X (List.mem_append_left _ hX)) (hreg j hj)
      (fun X hX ω i h1 h2 w => (hsc j hj ω i h1 h2).1 X hX w)
      (fun X hX ω i h1 h2 a a' y y' => (((hsc j hj ω i h1 h2).2.1 X hX a a').2 y y').trans
        (scTestBound_K_le hCd hA hV1))
    have hF2 := stb_invFail P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' h𝔪0 OK hOKm (L₀ := L₀)
      (tol := 𝔟 ^ (-(dExp / 100))) (θ := Cθ * (2 * 𝔟 ^ (-(dExp / 18)))) (T := 2 * L₀) j htol
      hθ hT (hst j hj).2
      (fun r hr => refU_facts 𝔪 h𝔪0 l E m cg Cg h.hcg hm h.hfree r hr)
      (hdiff j hj _ hKmem) (fun ω i h1 h2 => (hsc j hj ω i h1 h2).2.2)
    have hsub : (twScalarTests_family E 𝔪 𝔟 ρ CP C' (𝔟 ^ (-ϑ)) Cp L₀ m g k ℰ j)ᶜ ⊆
        {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k OK twScalarTests_obs
          (twScalarTests_obs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
          (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}ᶜ ∪
        {ω | InvTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k OK L₀ (𝔟 ^ (-(dExp / 100))) ω j}ᶜ := by
      rw [hEq j]
      intro ω hω
      by_contra h
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hω ⟨h.1, h.2⟩
    have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
      ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
    refine stb_jfb_mono hsub (stb_jfb_le ?_ (stb_jfb_union (by positivity) (by positivity) hF1 hF2))
    have hlen : ((twScalarTests_obs (l := l)).length : ℝ) = 2 := by simp [twScalarTests_obs]
    have hlenχ : ((twScalarTests_obs (l := l) ++ [kObs]).length : ℝ) = 3 := by
      simp [twScalarTests_obs]
    rw [hlen, hlenχ]
    have hDr := stb_rate_draw g h𝔪1 (hsq _ h𝔪D) hV𝔪 hmesh (by linarith) hDS1 (k j) (k (j + 1))
    have hbe : 𝔪 ^ (dExp * 32 / 900 / Ab) ≤ 𝔟 ^ (dExp * 32 / 900) := by
      calc 𝔪 ^ (dExp * 32 / 900 / Ab) = (𝔪 ^ (1 / Ab)) ^ (dExp * 32 / 900) := by
            rw [← Real.rpow_mul h𝔪0.le]
            congr 1
            ring
        _ ≤ 𝔟 ^ (dExp * 32 / 900) := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hb1
            (by positivity)
    have hPr := scTestBound_rate_prim (l := l) (Cθ := Cθ) (L₀ := L₀) (DS := DS + 1) h𝔪1 h𝔟0
      hCθ0 hL₀ (stb_l2_le h𝔪0 hlB)
      ((hlog 𝔪 h𝔪p').trans (div_le_div_of_nonneg_right hbe (by positivity)))
    have hCh := scTestBound_rate_chaos g (CK := CK) h𝔪1 hDS1 (hsq _ h𝔪K) hV𝔪 hmesh
    have hfin : 𝔪 ^ (-(DS + 1)) / 4 ≤ 𝔪 ^ (-DS) / 64 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one]
      have h1 : 𝔪⁻¹ ≤ 1 / 16 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
      nlinarith
    refine le_trans ?_ hfin
    set X₁ := 2 * (Fintype.card (Site l) : ℝ) * Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 /
      (8 * (Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (2 * L₀)))) with hX₁
    set X₂ := (Fintype.card (Site l) : ℝ) ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) *
      Fintype.card (Site l) ^ 2 * (CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2) with hX₂
    have hX₁0 : 0 ≤ X₁ := by positivity
    have hX₂0 : 0 ≤ X₂ := by positivity
    have e : ((3 : ℝ) + ⌈2 * L₀⌉₊) * X₁ = 2 * X₁ + ⌈2 * L₀⌉₊ * X₁ + X₁ := by ring
    rw [e] at hPr
    linarith

end Anderson2D.PathWarm
