module

public import Anderson2D.Stage.FixedShiftScale
public import Anderson2D.Stage.PassDiagCompare

/-!
# The fixed shifts across a join and inside a stage

§14.3 of Proposition 8 [wa:prop], (14.8) [wa:fixed]: the levels of the ratios, the change at a join
and the bound at every node of a stage while the stopped bundle holds.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### The levels -/

/-- The level `T = A²/√(Kβ_s)` of the fixed-shift ratio one at a stage start at time `s`, with
`K = 𝔪/Y` and `β_s = Y²γe^{−s}`. -/
def fixed_Tl (𝔪 : ℝ) (m : ℂ) (A s : ℝ) : ℝ :=
  A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar (1 / 𝔪) s))

/-- `√(Kβ_s) = √Y·e^{−s/2}`. -/
theorem fixed_kb {𝔪 Y : ℝ} (h𝔪 : 0 < 𝔪) (hY : 0 < Y) (s : ℝ) :
    Real.sqrt (𝔪 / Y * (Y ^ 2 * remVar (1 / 𝔪) s)) = Real.sqrt Y * Real.exp (-s / 2) := by
  have h1 : 𝔪 / Y * (Y ^ 2 * remVar (1 / 𝔪) s) = Y * Real.exp (-s / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    simp only [remVar]
    push_cast
    rw [show (2 : ℝ) * (-s / 2) = -s by ring]
    field_simp
  rw [h1, Real.sqrt_mul hY.le, Real.sqrt_sq (Real.exp_pos _).le]

/-- The levels of a stage start satisfy the size conditions of the stage argument. -/
theorem fixed_levels {K₀ 𝔪 𝔟 Θ A As s : ℝ} {m : ℂ} (h : fixed_Size K₀ 𝔪 𝔟 Θ) (hK₀ : 16 ≤ K₀)
    (hY : 0 < m.im) (hYΘ : m.im ≤ Θ) (hs : 0 ≤ s) (hA : 𝔟 ^ aExp ≤ A) (hAs : A ≤ As)
    (hM : As ^ 4 ≤ 16 * (𝔪 / m.im) * 𝔟 ^ (-(dExp / 250))) :
    1 ≤ Θ * fixed_Tl 𝔪 m A s ∧
    Θ ^ 1000 * (m.im ^ 2 * remVar (1 / 𝔪) s * fixed_Tl 𝔪 m A s ^ 2) ≤ 1 ∧
    Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar (1 / 𝔪) s / (𝔪 / m.im)) ≤
      fixed_Tl 𝔪 m A s * (m.im ^ 2 * remVar (1 / 𝔪) s) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h2]
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [h.h2])))).trans h.log
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ0 : 0 < Θ := by linarith
  have hΘA : Θ ^ 4000 ≤ A := h.pos.trans hA
  have hA1 : 1 ≤ A := (one_le_pow₀ hΘ1).trans hΘA
  have hA0 : 0 < A := by linarith
  set β := m.im ^ 2 * remVar (1 / 𝔪) s with hβd
  have hβ : 0 < β := mul_pos (pow_pos hY 2) (mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _))
  set K := 𝔪 / m.im with hKd
  have hK : 0 < K := div_pos h𝔪0 hY
  have hsq : 0 < Real.sqrt (K * β) := Real.sqrt_pos.2 (mul_pos hK hβ)
  have hsq2 : Real.sqrt (K * β) ^ 2 = K * β := Real.sq_sqrt (mul_pos hK hβ).le
  have hT : fixed_Tl 𝔪 m A s = A ^ 2 / Real.sqrt (K * β) := rfl
  rw [hT]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc', le_div_iff₀ hsq, one_mul, hKd, hβd, fixed_kb h𝔪0 hY]
    calc Real.sqrt m.im * Real.exp (-s / 2) ≤ Real.sqrt (Θ ^ 2) * 1 := by
          refine mul_le_mul (Real.sqrt_le_sqrt (hYΘ.trans (le_self_pow₀ hΘ1 two_ne_zero)))
            (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le (Real.sqrt_nonneg _)
      _ = Θ * 1 := by rw [Real.sqrt_sq hΘ0.le]
      _ ≤ Θ * A ^ 2 := by gcongr; exact one_le_pow₀ hA1
  · rw [div_pow, hsq2]
    have h1 : β * ((A ^ 2) ^ 2 / (K * β)) = A ^ 4 / K := by field_simp
    have h2 : A ^ 4 ≤ 16 * K * (Θ ^ 2000)⁻¹ := by
      refine (pow_le_pow_left₀ hA0.le hAs 4).trans (hM.trans ?_)
      have := h.neg (dExp / 250) (by norm_num [dExp])
      gcongr
    rw [h1]
    calc Θ ^ 1000 * (A ^ 4 / K) ≤ Θ ^ 1000 * (16 * K * (Θ ^ 2000)⁻¹ / K) := by gcongr
      _ = 16 * Θ ^ 1000 / Θ ^ 2000 := by field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          calc 16 * Θ ^ 1000 ≤ Θ * Θ ^ 1000 := by gcongr; linarith
            _ = Θ ^ 1001 := by ring
            _ ≤ Θ ^ 2000 := pow_le_pow_right₀ hΘ1 (by norm_num)
  · have h1 : A ^ 2 / Real.sqrt (K * β) * β = A ^ 2 * Real.sqrt (β / K) := by
      rw [Real.sqrt_mul hK.le, Real.sqrt_div hβ.le]
      have h2 := Real.sqrt_pos.2 hK
      have h3 := Real.sqrt_pos.2 hβ
      have h4 := Real.mul_self_sqrt hβ.le
      field_simp
      nlinarith
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc Θ ^ 1000 ≤ Θ ^ 4000 := pow_le_pow_right₀ hΘ1 (by norm_num)
      _ ≤ A := hΘA
      _ ≤ A ^ 2 := le_self_pow₀ hA1 two_ne_zero

/-- The change of the level between two times: the damping of `√β` beats the decay of `A²`. -/
theorem fixed_level_decay {𝔪 A A' s s' : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (hA : 0 < A)
    (hss : s ≤ s') (hAA : A ≤ Real.exp ((s' - s) / 100) * A') :
    fixed_Tl 𝔪 m A s ≤ Real.exp (-(12 / 25) * (s' - s)) * fixed_Tl 𝔪 m A' s' ∧
    Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar (1 / 𝔪) s')) * fixed_Tl 𝔪 m A s ≤ A' ^ 2 := by
  have hA' : 0 < A' := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ((s' - s) / 100)).le (not_lt.1 hc)
    linarith
  have hsY := Real.sqrt_pos.2 hY
  have h2 : A ^ 2 ≤ Real.exp ((s' - s) / 50) * A' ^ 2 := by
    calc A ^ 2 ≤ (Real.exp ((s' - s) / 100) * A') ^ 2 := pow_le_pow_left₀ hA.le hAA 2
      _ = Real.exp ((s' - s) / 50) * A' ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have key : Real.sqrt m.im * Real.exp (-s' / 2) *
      (A ^ 2 / (Real.sqrt m.im * Real.exp (-s / 2))) ≤
      Real.exp (-(12 / 25) * (s' - s)) * A' ^ 2 := by
    have e : Real.exp (-s' / 2) = Real.exp (-(1 / 2) * (s' - s)) * Real.exp (-s / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(12 / 25) * (s' - s)) =
        Real.exp (-(1 / 2) * (s' - s)) * Real.exp ((s' - s) / 50) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.exp_pos (-s / 2)
    calc _ = Real.exp (-(1 / 2) * (s' - s)) * A ^ 2 := by rw [e]; field_simp
      _ ≤ Real.exp (-(1 / 2) * (s' - s)) * (Real.exp ((s' - s) / 50) * A' ^ 2) := by gcongr
      _ = _ := by rw [e2]; ring
  have h3 := Real.exp_pos (-s' / 2)
  simp only [fixed_Tl]
  rw [fixed_kb h𝔪 hY, fixed_kb h𝔪 hY]
  refine ⟨?_, key.trans ?_⟩
  · rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    exact key
  · refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
    nlinarith

/-! ### The nodes -/

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The bounds read from the stopped bundle at one state. -/
def fixed_Ln (m : ℂ) (Θ Cp CP : ℝ) (d : RespData l) : Prop :=
  (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 2000) ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
    PassiveDiagLine d Cp ∧ d.J 0 / d.m ≤ (Θ ^ 2000)⁻¹ ∧
    OpNormLe d.Vc (Θ * Real.sqrt (d.J 0 / d.m)) ∧
    ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      CP * fieldNorm 1 d.mass f + (Θ ^ 2000)⁻¹ * fieldNorm 2 d.mass f

private theorem fs_ln_y {m : ℂ} (hY : 0 < m.im) {d : RespData l} {η : ℝ}
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ η) (x : Site l) : |d.y x - 1| ≤ η := by
  have h1 := (Complex.abs_im_le_norm _).trans (h x)
  rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne'] at h1
  exact h1

/-- A state with the bounds of the bundle and a root has the bounds of `fixed_Nd`. -/
theorem fixed_ln_nd {m : ℂ} {Θ Cp CP : ℝ} (hY : 0 < m.im) {d : RespData l}
    (h : fixed_Ln m Θ Cp CP d) (hd : RootState d) : fixed_Nd m Θ Cp CP d :=
  ⟨⟨hd, by norm_num, by norm_num, fun x => (fs_ln_y hY h.1 x).trans (by norm_num)⟩,
    ⟨h.2.1, fun x => (h.1 x).trans (by norm_num)⟩, h.2.2⟩

variable [∀ k, MeasurableSpace (Ωs k)]
variable {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs}

private theorem fs_some {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν : Option (Site l → ℂ)} (h : ∀ x, 0 < (baseData H0 E γ Y p (ν.getD 0)).y x) : ν.isSome := by
  cases ν with
  | some ν => rfl
  | none =>
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 := h x
    have h2 : (baseData H0 E γ Y p ((none : Option (Site l → ℂ)).getD 0)).y x = 0 := by
      simp [baseData, RespData.y]
    rw [h2] at h1
    exact absurd h1 (lt_irrefl _)

/-- A positive field at the incoming state of a join comes from a root. -/
theorem fixed_pre_root (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hy : ∀ x, |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000) :
    (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome ∧
      RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) := by
  have hsome : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome :=
    fs_some (H0 := stageBaseE m.im ℰ ω r) (E := E) (γ := 1 / 𝔪) (Y := m.im)
      (p := (gridX g (1 / 𝔪) (k r) ω, gridTime g (k r))) fun x => by
        have := (abs_le.1 (hy x)).1
        change (0 : ℝ) < (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x
        linarith
  refine ⟨hsome, ?_⟩
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hP : stagePreRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r =
      stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r := by rw [stagePreRoot_eq_E, hE]
  have h1 := (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω).1 r (by rw [hP]; exact hsome)
  rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω r] at h1

/-- The ratios at most `θ` against the level `T`, in the form used along a stage. -/
def fixed_Rt (𝔟 vlo vhi θ T : ℝ) (d : RespData l) : Prop :=
  fixed_Mix (fixed_G d 0) (θ * T) ∧
    ∀ v ∈ dyadGrid vlo vhi, fixed_Form (fixed_G d v) (θ * (𝔟 ^ aExp * T))

/-- The facts of the join `r`: the jump is defined and small in the passive and weighted norms. -/
def fixed_Jn (𝔟 A : ℝ) (dp d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) : Prop :=
  JumpOk dp ℰ (tStar 𝔟) ∧ JumpPassive dp d (𝔟 ^ (-bjExp)) A ∧
    ∃ q bS R : ℝ, JumpWeighted' d.mass dp d (𝔟 ^ (-bjExp)) A q bS R

/-- Across a join the root survives and the ratios grow from `1/2` to at most `5/8`. -/
theorem fixed_at_join {K₀ Θ vlo vhi A : ℝ} (hS : fixed_Size K₀ 𝔪 𝔟 Θ) (hK₀ : 10 ^ 4 ≤ K₀)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hY : 0 < m.im) (hvlo : 0 < vlo) (r : ℕ)
    (hy : ∀ x, |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 2000)
    (hJ : fixed_Jn 𝔟 A (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r))
      (ℰ r ω))
    (h : fixed_Rt 𝔟 vlo vhi (1 / 2) (fixed_Tl 𝔪 m A (gridTime g (k r)))
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)) :
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome ∧
    fixed_Near (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) (1 / 1000) ∧
    fixed_Rt 𝔟 vlo vhi (5 / 8) (fixed_Tl 𝔪 m A (gridTime g (k r)))
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [hS.h2]
  have h𝔟0 : 0 < 𝔟 := one_pos.trans hS.h𝔟
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [hS.h2])))).trans hS.log
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ0 : 0 < Θ := by linarith
  have hsmall : (Θ ^ 2000)⁻¹ ≤ 1 / 10 ^ 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((hK₀.trans hK₀Θ).trans (le_self_pow₀ hΘ1 (by norm_num)))
  have ht : tStar 𝔟 ≤ 1 / 10 ^ 4 :=
    (hS.neg (bcExp - 50 * kwExp) (by norm_num [bcExp, kwExp])).trans hsmall
  have ht0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟0.le _
  obtain ⟨hok, hP, q, bS, R', hW⟩ := hJ
  obtain ⟨hsome, hroot⟩ := fixed_pre_root (E := E) (𝔪 := 𝔪) (𝔟 := 𝔟) (ρ := ρ) (m := m) (g := g)
    (ω := ω) hs hk h𝔪0 hY hS.h𝔟 r fun x => (hy x).trans (by norm_num)
  have hpost := rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω r hsome hok
  have hrun : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome := by rw [hpost]; rfl
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hν : ∀ x, (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x =
      (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x := by
    intro x
    simp only [stageRunDataE, hpost, baseData, Option.getD_some]
    field_simp
  have hN' : fixed_Near (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) (1 / 1000) := by
    refine ⟨rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY hS.h𝔟 r (k r) le_rfl
      (hk.monotone (Nat.le_succ r)) hrun, by norm_num, by norm_num, fun x => ?_⟩
    have h1 := (Complex.abs_im_le_norm _).trans
      (rowNode_jump_nu (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) hok x)
    rw [← hν, Complex.sub_im] at h1
    have h2 := abs_le.1 (hy x)
    have h3 : |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := h1.trans (mul_le_mul h3 ht ht0 (by norm_num))
    have h5 := abs_le.1 h4
    change |((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x).im - 1| ≤ _
    change -(1 / 2000) ≤ ((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).ν x).im - 1 ∧
      ((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).ν x).im - 1 ≤ 1 / 2000 at h2
    refine abs_le.2 ⟨by linarith, by linarith⟩
  have hTe : fixed_Tl 𝔪 m A (gridTime g (k r)) = A ^ 2 / Real.sqrt
      ((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).m * (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).β) := by
    have hm : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).m = 𝔪 / m.im := by
      change 1 / (1 / 𝔪 * m.im) = _
      field_simp
    rw [hm]; rfl
  unfold fixed_Rt at h ⊢
  rw [hTe] at h ⊢
  exact ⟨hrun, hN', fixed_join ⟨hroot, by norm_num, by norm_num,
    fun x => (hy x).trans (by norm_num)⟩
    hN' rfl rfl (Real.rpow_nonneg h𝔟0.le _)
    (((hS.neg bjExp (by norm_num [bjExp])).trans hsmall).trans (by norm_num))
    (Real.one_le_rpow hS.h𝔟.le (by norm_num [aExp])) hP hW hvlo h.1 h.2⟩

/-- Inside a stage the ratios stay below `3/4` as long as the bundle holds at the earlier nodes. -/
theorem fixed_in_stage {K₀ L₀ Θ W ϖ tolχ Cp CP vlo vhi A : ℝ} {R : ℕ}
    (hS : fixed_Size K₀ 𝔪 𝔟 Θ) (hK₀ : 10 ^ 4 ≤ K₀)
    (h : fixed_Env 𝔪 𝔟 ρ m g k N l L₀ Θ W ϖ tolχ Cp CP vlo vhi R) (hY : 0 < m.im)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hst : ∀ i < n, fixed_Stp 𝔪 ρ W ϖ g ω i) {r : ℕ} (hr : r < N)
    (hω : ω ∈ fixed_T E 𝔪 𝔟 ρ m g k Θ R tolχ ℰ r)
    (hT : 1 ≤ Θ * fixed_Tl 𝔪 m A (gridTime g (k r)) ∧
      Θ ^ 1000 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) *
        fixed_Tl 𝔪 m A (gridTime g (k r)) ^ 2) ≤ 1 ∧
      Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) / (𝔪 / m.im)) ≤
        fixed_Tl 𝔪 m A (gridTime g (k r)) * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))))
    (hy : ∀ x, |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 2000)
    (hJ : fixed_Jn 𝔟 A (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r))
      (ℰ r ω))
    (h2 : fixed_Rt 𝔟 vlo vhi (1 / 2) (fixed_Tl 𝔪 m A (gridTime g (k r)))
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)) :
    ∀ i, k r < i → i ≤ k (r + 1) →
      (∀ i', k r ≤ i' → i' < i → fixed_Ln m Θ Cp CP (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i')) →
      fixed_Near (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) (1 / 1000) ∧
      fixed_Rt 𝔟 vlo vhi (3 / 4) (fixed_Tl 𝔪 m A (gridTime g (k r)))
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [hS.h2]
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [hS.h2])))).trans hS.log
  have hΘ0 : 0 < Θ := by linarith
  obtain ⟨hrun, hN', h58⟩ := fixed_at_join hS hK₀ hs h.hk hY h.hv.1 r hy hJ h2
  set T := fixed_Tl 𝔪 m A (gridTime g (k r)) with hTd
  have hT0 : 0 ≤ T := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ 𝔟 ^ aExp * T :=
    mul_nonneg (Real.rpow_nonneg (one_pos.trans hS.h𝔟).le _) hT0
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h₁ h₂ hB
    refine fixed_stage h hY hs hst hr hω h₁ h₂ hT.1 hS.pos hT.2.1 hT.2.2 (fun i' h3 h4 => ?_)
      h58.1 h58.2
    have h5 : i' < k (r + 1) := h4.trans_le h₂
    have hln := hB i' h3 h4
    rw [← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k h.hk ω r i' h3 h5] at hln
    have hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i').isSome :=
      fs_some (H0 := stageBaseE m.im ℰ ω (r + 1)) (E := E) (γ := 1 / 𝔪) (Y := m.im)
        (p := (gridX g (1 / 𝔪) i' ω, gridTime g i')) fun x => by
          have := (abs_le.1 (fs_ln_y hY hln.1 x)).1
          change (0 : ℝ) < (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i').y x
          linarith
    have hroot := rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs h.hk h𝔪0 hY hS.h𝔟 r i' h3 h5.le hsome
    refine ⟨hsome, fixed_ln_nd hY hln hroot, fs_ln_y hY hln.1, ?_⟩
    rcases h3.eq_or_lt with h6 | h6
    · rw [← h6]
      exact ⟨fixed_mix_mono h58.1 (by linarith), fun v hv => fixed_form_mono (h58.2 v hv)
        (by linarith)⟩
    · have h7 := (ih i' h4 h6 h5.le fun i'' h8 h9 => hB i'' h8 (h9.trans h4)).2
      exact ⟨fixed_mix_mono h7.1 (by linarith), fun v hv => fixed_form_mono (h7.2 v hv)
        (by linarith)⟩

end Anderson2D.Stage
