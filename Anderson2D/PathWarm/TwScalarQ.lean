module

public import Anderson2D.PathWarm.TwScalarForm

/-!
# The analytic line at the transition

The damped equation (13.12) [cl:analytic] for `Q` along the stages of the transition frame of §20
and its jumps at the joins give `‖Q‖ ≤ 𝔟^{−d/10⁴}` of (14.2) [wa:ordinary].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage Anderson2D.Warm

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The damped recursion of the analytic line (13.12) [cl:analytic] along a stage: from
`u_{i+1} ≤ (1 − Δ_i)u_i + Δ_iM` with `Δ_i = t_{i+1} − t_i ∈ [0, 1]`,
`u_e ≤ M + e^{−(t_e − t_a)} max(u_a − M, 0)`. -/
private theorem twsq_damp (u t : ℕ → ℝ) (M : ℝ) (a e : ℕ)
    (h : ∀ i, a ≤ i → i < e → 0 ≤ t (i + 1) - t i ∧ t (i + 1) - t i ≤ 1 ∧
      u (i + 1) ≤ (1 - (t (i + 1) - t i)) * u i + (t (i + 1) - t i) * M) :
    ∀ e', a ≤ e' → e' ≤ e → u e' ≤ M + Real.exp (-(t e' - t a)) * max (u a - M) 0 := by
  intro e' he'
  induction e', he' using Nat.le_induction with
  | base =>
    intro _
    rw [sub_self, neg_zero, Real.exp_zero, one_mul]
    linarith [le_max_left (u a - M) 0]
  | succ e' he ih =>
    intro hle
    have ih := ih (by omega)
    obtain ⟨h0, h1, h2⟩ := h e' he (by omega)
    set Δ := t (e' + 1) - t e' with hΔ
    have hE0 : 0 ≤ Real.exp (-(t e' - t a)) * max (u a - M) 0 :=
      mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have hv : max (u e' - M) 0 ≤ Real.exp (-(t e' - t a)) * max (u a - M) 0 :=
      max_le (by linarith) hE0
    have hd : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
    have h3 : (1 - Δ) * (u e' - M) ≤ (1 - Δ) * max (u e' - M) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h4 : (1 - Δ) * max (u e' - M) 0 ≤
        Real.exp (-Δ) * (Real.exp (-(t e' - t a)) * max (u a - M) 0) :=
      mul_le_mul hd hv (le_max_right _ _) (Real.exp_pos _).le
    have e2 : Real.exp (-(t (e' + 1) - t a)) =
        Real.exp (-Δ) * Real.exp (-(t e' - t a)) := by
      rw [← Real.exp_add]
      congr 1
      rw [hΔ]
      ring
    rw [e2, mul_assoc]
    nlinarith

open scoped Matrix.Norms.L2Operator

/-- The analytic line along a stage, by (13.12) [cl:analytic] and the tests of `Q`:
`‖Q_e‖ ≤ e^{−(s_e − s_{k_r})}‖Q_{k_r}‖ + x² + R + 2N`, where `x = 𝔟^{−d/10⁴}`, `R` bounds the drift
error of (13.12) and `N = 𝔟^{−d/100} + l²(l^{−6}(s_e − s_{k_r}) + l^{−8})` the noise. -/
private theorem twsq_stage {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ Cord CQ : ℝ, 0 < Cord ∧ 0 < CQ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ Δ cg Cg V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
      (_ : Tw_ScalarRun E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
      (_ : Tw_ScalarSeg E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e),
      ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).G
          (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).β‖ ≤
        Real.exp (-(gridTime g e - gridTime g (k r))) *
          ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).G
            (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).β‖ +
        ((𝔟 ^ (-(dExp / 10000))) ^ 2 +
          CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) +
          2 * (𝔟 ^ (-(dExp / 100)) + (l : ℝ) ^ 2 * (((l : ℝ) ^ 2) ^ (-(3 : ℝ)) *
            (gridTime g e - gridTime g (k r)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))))) := by
  obtain ⟨Cord, hCord, Hord⟩ := ord_basic
  obtain ⟨CQ, hCQ, HQ⟩ := cl_analytic' (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num) (by linarith)
  refine ⟨Cord, CQ, hCord, hCQ, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ Δ cg Cg V CP C Cp L₀ m h g ℰ k ω N j r e R S
  have htest := (R.htests r S.hrj).1
  have htele' := fun e' h1 h2 => htele l h R (S.cut (e' := e') h1 h2)
  have hstepL := tw_scalar_step_le h R S
  obtain ⟨-, hre, her, hen, htime, hord, hstop⟩ := S
  have hs := R.hs
  have hk := R.hk
  set κ : ℝ := ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) with hκdef
  set τ : ℝ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with hτdef
  set β : ℝ := 𝔟 ^ (-(dExp / 100)) with hβdef
  have hκ : 0 ≤ κ := Real.rpow_nonneg (sq_nonneg _) _
  have hτ : 0 ≤ τ := Real.rpow_nonneg (sq_nonneg _) _
  have hβ : 0 ≤ β := Real.rpow_nonneg (by linarith [h.h𝔟]) _
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  set a := k r with ha
  set x : ℝ := 𝔟 ^ (-(dExp / 10000)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg h𝔟0.le _
  set T : ℝ := gridTime g e - gridTime g a with hT
  set Xq : RespData l → Matrix (Site l) (Site l) ℂ := fun d => analyticQ d.G d.β with hXq
  set Qf : ℕ → Matrix (Site l) (Site l) ℂ :=
    fun i => Xq (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) with hQf
  set Δt : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hΔt
  set Gm : ℕ → Matrix (Site l) (Site l) ℂ := fun i =>
    genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ Xq
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) with hGm
  set Wv : ℕ → Matrix (Site l) (Site l) ℂ :=
    fun e' => Qf a + ∑ i ∈ Finset.Ico a e', ((Δt i : ℝ) : ℂ) • Gm i with hWv
  set Nv : ℕ → Matrix (Site l) (Site l) ℂ := fun e' => Qf e' - Wv e' with hNv
  set Rb : ℝ := CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) with hRb
  set Ns : ℝ := β + (l : ℝ) ^ 2 * (κ * T + τ) with hNs
  have hT0 : 0 ≤ T := sub_nonneg.2 (stb_time_mono g hre)
  have hlog : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have hRb0 : 0 ≤ Rb := mul_nonneg hCQ.le (mul_nonneg (by nlinarith)
    (Real.rpow_nonneg h𝔟0.le _))
  have hNs0 : 0 ≤ Ns := add_nonneg hβ (mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg hκ hT0) hτ))
  have hXmem : Xq ∈ baseObs (l := l) 0 := Or.inr (Or.inl rfl)
  -- the noise of the stage
  have hWa : Wv a = Qf a := by simp [hWv]
  have hWent : ∀ e' a' b', Wv e' a' b' =
      Qf a a' b' + scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b' := by
    intro e' a' b'
    simp only [hWv, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      scalarField_drift]
    rfl
  have hN : ∀ e', a ≤ e' → e' ≤ e → ‖Nv e'‖ ≤ Ns := by
    intro e' h1 h2
    have htel := htele' e' h1 h2 Xq hXmem
    have hprim := htest.2.1 (fun _ d => analyticQ d.G d.β) (by simp [twScalarTests_obs]) a e'
        le_rfl h1 (by omega)
    set P := gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
      (fun _ d => Xq d)) ω a e' with hP
    have hPn : ‖P‖ ≤ β := by
      rw [← lateSmoothSteps_opNorm_eq]
      exact hprim
    have hTe : κ * (gridTime g e' - gridTime g a) ≤ κ * T :=
      mul_le_mul_of_nonneg_left (by linarith [stb_time_mono g h2]) hκ
    have hent : ∀ a' b', ‖(Nv e' - P) a' b'‖ ≤ κ * T + τ := by
      intro a' b'
      have hchaos : ‖scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b'‖ ≤ τ :=
        htest.2.2 (fun _ d => analyticQ d.G d.β) (by simp [twScalarTests_obs]) a e' le_rfl h1
          (by omega) a' b'
      have e1 : (Nv e' - P) a' b' = (Xq (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e') a' b' -
          Xq (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r a) a' b' -
          scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b' - P a' b' -
          scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b') +
          scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b' := by
        simp only [hNv, Matrix.sub_apply, hWent]
        ring
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add ((htel a' b').trans hTe) hchaos)
    have hcard := lateSmoothSteps_norm_le_entries (by positivity) hent
    rw [stb_card] at hcard
    calc ‖Nv e'‖ = ‖P + (Nv e' - P)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P‖ + ‖Nv e' - P‖ := norm_add_le _ _
      _ ≤ Ns := by rw [hNs]; linarith
  -- the drift at a node
  have hnode : ∀ i, a ≤ i → i < e → ‖Qf i‖ ≤ x ∧ ‖Gm i + Qf i‖ ≤ Rb + x ^ 2 := by
    intro i hi hie
    have hi1 : i < k (r + 1) := lt_of_lt_of_le hie her
    obtain ⟨hst, hbd, -, -, hRSd, hQ14, hy, hε, hε0, -⟩ :=
      tw_scalar_bundle h R.hCp g ℰ k ω hs hk r i hi hi1 (htime i hie.le) (hord i hi hie)
    have hQx : ‖Qf i‖ ≤ x := by
      have h1 := (hord i hi hie).2.1.2.2.2.1
      rw [← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi hi1] at h1
      exact lateSmoothSteps_norm_le hx0 h1
    have hv := (Hord l _ hRSd hQ14 (1 / 2) le_rfl (fun x => by
      constructor <;> linarith [(hy x).1, (hy x).2])).1
    have hG := (HQ l _ E (1 / 𝔪) m.im 𝔪 _ _ _ hst _ (Or.inl rfl)).1
    rw [hbd] at hG
    set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
    have hsq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
      refine (Real.sqrt_le_sqrt hε).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
      ring_nf
    have hε24 : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 24)) :=
      hε.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp]))
    have hsup : supNorm d.v ≤ Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24)) := by
      refine ciSup_le fun z => (hv z).trans ?_
      exact mul_le_mul_of_nonneg_left hsq (by nlinarith)
    have hR : CQ * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) ≤ Rb := by
      rw [hRb]
      refine mul_le_mul_of_nonneg_left ?_ hCQ.le
      nlinarith
    have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun z => norm_nonneg _
    have hGn : ‖Gm i - (-Qf i + Qf i * Qf i)‖ ≤ Rb :=
      (lateSmoothSteps_norm_le (mul_nonneg hCQ.le (by positivity)) hG).trans hR
    refine ⟨hQx, ?_⟩
    have e1 : Gm i + Qf i = (Gm i - (-Qf i + Qf i * Qf i)) + Qf i * Qf i := by abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add hGn ?_)
    refine (norm_mul_le _ _).trans ?_
    rw [sq]
    exact mul_le_mul hQx hQx (norm_nonneg _) hx0
  -- the damped recursion
  have hstep1 : ∀ i, a ≤ i → i < e → 0 ≤ Δt i ∧ Δt i ≤ 1 := fun i hi hie =>
    ⟨sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)), (hstepL i hi hie).trans
      (inv_le_one_of_one_le₀ (by linarith [(tw_scalar_sizes h).2.2.1]))⟩
  have hrec : ∀ i, a ≤ i → i < e → 0 ≤ gridTime g (i + 1) - gridTime g i ∧
      gridTime g (i + 1) - gridTime g i ≤ 1 ∧
      ‖Wv (i + 1)‖ ≤ (1 - (gridTime g (i + 1) - gridTime g i)) * ‖Wv i‖ +
        (gridTime g (i + 1) - gridTime g i) * (Rb + x ^ 2 + Ns) := by
    intro i hi hie
    obtain ⟨h0, h1⟩ := hstep1 i hi hie
    refine ⟨h0, h1, ?_⟩
    change ‖Wv (i + 1)‖ ≤ (1 - Δt i) * ‖Wv i‖ + Δt i * (Rb + x ^ 2 + Ns)
    obtain ⟨-, hF⟩ := hnode i hi hie
    have hNi := hN i hi hie.le
    have e1 : Wv (i + 1) = ((1 - Δt i : ℝ) : ℂ) • Wv i +
        ((Δt i : ℝ) : ℂ) • ((Gm i + Qf i) - Nv i) := by
      have e2 : Wv (i + 1) = Wv i + ((Δt i : ℝ) : ℂ) • Gm i := by
        simp only [hWv]
        rw [Finset.sum_Ico_succ_top hi, add_assoc]
      rw [e2, hNv]
      simp only [smul_sub, smul_add, sub_smul, one_smul, Complex.ofReal_sub, Complex.ofReal_one]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg h0]
    have h3 : ‖Gm i + Qf i - Nv i‖ ≤ Rb + x ^ 2 + Ns :=
      (norm_sub_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  have hD := twsq_damp (fun i => ‖Wv i‖) (fun i => gridTime g i) (Rb + x ^ 2 + Ns) a e hrec e
    hre le_rfl
  simp only [hWa] at hD
  have hM0 : 0 ≤ Rb + x ^ 2 + Ns := by positivity
  have hmax : max (‖Qf a‖ - (Rb + x ^ 2 + Ns)) 0 ≤ ‖Qf a‖ :=
    max_le (by linarith) (norm_nonneg _)
  have hD' := mul_le_mul_of_nonneg_left hmax (Real.exp_pos (-(gridTime g e - gridTime g a))).le
  have hNe := hN e hre le_rfl
  change ‖Qf e‖ ≤ Real.exp (-T) * ‖Qf a‖ + (x ^ 2 + Rb + 2 * Ns)
  calc ‖Qf e‖ = ‖Wv e + Nv e‖ := by rw [hNv, add_sub_cancel]
    _ ≤ ‖Wv e‖ + ‖Nv e‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The analytic line along the path: `‖Q‖ ≤ x = 𝔟^{−d/10⁴}` at the state of stage `s` at the node
`i'`, from `‖Q‖ ≤ x/32` at the start and the errors `≤ ε = 𝔟^{−d/200}` of a stage. -/
theorem tw_scalar_Q_path {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ Cord CQ : ℝ, 0 < Cord ∧ 0 < CQ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ Δ cg Cg V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
      (_ : Tw_ScalarRun E 𝔪 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j),
      let L : ℝ := (l : ℝ) ^ 2
      let x := 𝔟 ^ (-(dExp / 10000))
      let ε := 𝔟 ^ (-(dExp / 200))
      ‖analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).G (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).β‖ ≤ x / 32 →
      CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) +
        2 * (𝔟 ^ (-(dExp / 100)) + L * (L ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) + L ^ (-(4 : ℝ)))) ≤ ε →
      64 * ε ≤ x → x ≤ 1 / 32 →
    ∀ s i', Tw_ScalarAt E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j s i' →
      ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').G
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').β‖ ≤ x := by
  obtain ⟨Cord, CQ, hCord, hCQ, hstage⟩ := twsq_stage htele B₀ hB₀
  refine ⟨Cord, CQ, hCord, hCQ, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ Δ cg Cg V CP C Cp L₀ m h g ℰ k ω N j R L x ε hstart hE hεx hx32 s i' P
  have h𝔟1 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hx0 : 0 ≤ x := Real.rpow_nonneg h𝔟0.le _
  have hxx : x ^ 2 ≤ x / 32 := by nlinarith
  have hξ : 𝔟 ^ (-bjExp) ≤ ε :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, dExp])
  have hk := R.hk
  -- the error of a part of a stage
  have hst : ∀ r e, Tw_ScalarSeg E 𝔪 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e →
      ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).G
          (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).β‖ ≤
        Real.exp (-(gridTime g e - gridTime g (k r))) *
          ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).G
            (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).β‖ + (x / 32 + x / 64) := by
    intro r e S
    have h1 := hstage l h R S
    have hT : gridTime g e - gridTime g (k r) ≤ 60 * Real.log 𝔪 := by
      linarith [S.htime e le_rfl, stb_time_nonneg g (k r)]
    have h2 : L * (L ^ (-(3 : ℝ)) * (gridTime g e - gridTime g (k r)) + L ^ (-(4 : ℝ))) ≤
        L * (L ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) + L ^ (-(4 : ℝ))) := by
      have : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg (sq_nonneg _) _
      have : 0 ≤ L := sq_nonneg _
      gcongr
    linarith
  obtain ⟨hi'n, htime, hpath⟩ := tw_scalar_path h R P
  obtain ⟨hsj, hlo, hhi, hlast, hOrd, -⟩ := P
  -- the incoming state of the stage
  have hpre : ‖analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).G
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).β‖ ≤ 27 / 64 * x := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0]; linarith
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have S := (hpath r (by omega)).2 (by omega)
    rw [min_eq_left hlo] at S
    have h1 := hst r _ S
    rw [stageRunDataE_eq_pre] at h1
    have hQr := lateSmoothSteps_norm_le hx0 (hOrd (k r) (hk.monotone (Nat.zero_le r))
      ((hk (Nat.lt_succ_self r)).trans_le hlo)).1.2.2.2.1
    rw [← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl
      (hk (Nat.lt_succ_self r))] at hQr
    have hlen := R.hL₀.trans (R.hlen r (by have := R.hj; omega)).1
    have hexp : Real.exp (-(gridTime g (k (r + 1)) - gridTime g (k r))) ≤ 0.3678794412 :=
      (Real.exp_le_exp.2 (by linarith)).trans Real.exp_neg_one_lt_d9.le
    have h5 := mul_le_mul hexp hQr (norm_nonneg _) (by norm_num)
    linarith
  -- the jump at the join
  have hq : ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s)).G
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s)).β‖ ≤ 28 / 64 * x := by
    obtain ⟨⟨⟨t₁, t₂, ht, ht2, hG, hQ⟩, -⟩, -⟩ := R.hact s hsj
    rw [← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω s (k s) le_rfl
      (hk (Nat.lt_succ_self s))] at hG hQ
    have h1 := (norm_nonneg _).trans (hG 0 0)
    have h2 := lateSmoothSteps_norm_le ht2 hQ
    have h3 := norm_le_norm_add_norm_sub' (analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s)).G
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s)).β) (analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).G
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).β)
    linarith
  rcases hlo.eq_or_lt with heq | hlt
  · rw [← heq]; linarith
  have S := (hpath s le_rfl).2 (by
    by_contra hc
    have := hlast (by omega)
    omega)
  rw [min_eq_right hhi] at S
  have h1 := hst s i' S
  have hexp : Real.exp (-(gridTime g i' - gridTime g (k s))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [stb_time_mono g hlo])
  have h5 := mul_le_mul hexp hq (norm_nonneg _) zero_le_one
  linarith

end Anderson2D.PathWarm
