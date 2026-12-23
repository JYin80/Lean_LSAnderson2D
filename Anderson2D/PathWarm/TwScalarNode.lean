module

public import Anderson2D.PathWarm.TwLines
public import Anderson2D.PathWarm.TwScalarInverse
public import Anderson2D.Stage.PassDiagTests
public import Anderson2D.Stage.ScalarStep
public import Anderson2D.Stage.ScTestsField

/-!
# The nodes of the scalar lines at the transition

The facts of the transition frame of §20 used at a node of a stage, and the data of a node at which
the scalar part of (14.2) [wa:ordinary] and the passive bound hold with `Δ ≤ 1/4`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage Anderson2D.Warm

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The facts of the frame used at the nodes: sizes, the free root and its gap, the window of the
reference `U_s` of (13.1) [cl:reference], and the node hypotheses at a positive root whose data has
field within `1/4` of `m/Y` and `‖Q‖ ≤ 1/4`. -/
structure Tw_ScalarEnv (l : ℕ) [NeZero l] (E 𝔪 𝔟 ρ Δ cg Cg B₀ V : ℝ) (m : ℂ) : Prop where
  /-- The size `𝔪` is at least `2048`. -/
  h𝔪 : 2048 ≤ 𝔪
  /-- `Y = Im m > 0`. -/
  hY0 : 0 < m.im
  /-- `Y ≤ 𝔪`. -/
  hYm : m.im ≤ 𝔪
  /-- The parameter `𝔟` exceeds one. -/
  h𝔟 : 1 < 𝔟
  /-- `𝔟 ≤ 𝔪²`. -/
  h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ 2
  /-- The analytic radius `𝔟^{−d/10⁴}` is at most `1/4`. -/
  hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4
  /-- `Δ ≥ 0`. -/
  hΔ0 : 0 ≤ Δ
  /-- `Δ ≤ 1/4`. -/
  hΔ : Δ ≤ 1 / 4
  /-- The gap constant of this size is positive. -/
  hcg : 0 < cg
  /-- `m` is the free root of Lemma 2 [fr:root]. -/
  hm : FreeRoot l E (1 / 𝔪) m
  /-- The free gap at this size. -/
  hfree : FreeGapHyp l 𝔪 E m cg Cg
  /-- The exponent of the side bound is nonnegative. -/
  hB₀ : 0 ≤ B₀
  /-- The upper bound of the side `l`. -/
  hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)
  /-- `𝔪^{64} ≤ l²`. -/
  hl64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2
  /-- `V⁻¹ ≤ γ = 1/𝔪`. -/
  hVγ : V⁻¹ ≤ 1 / 𝔪
  /-- `γ ≤ V`. -/
  hγV : 1 / 𝔪 ≤ V
  /-- `V⁻¹ ≤ Y`. -/
  hVY : V⁻¹ ≤ m.im
  /-- `Y ≤ V`. -/
  hYV : m.im ≤ V
  /-- `l² ≤ V`. -/
  hlV : (l : ℝ) ^ 2 ≤ V
  /-- `V ≤ l⁴`. -/
  hVl : V ≤ ((l : ℝ) ^ 2) ^ 2
  /-- The correction radius is positive. -/
  hρ : 0 < ρ
  /-- The correction radius is at most `(3/4000)V^{−18}`. -/
  hρV : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)
  /-- `Π₀ ≼ U₀` for the reference operator of (13.1) [cl:reference]. -/
  hU1 : LoewnerLe offConst (stepTestBound_Uref (l := l) E 𝔪 m 0)
  /-- `U₀ ≼ V`. -/
  hUV : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m 0) (V • 1)
  /-- `c₀⁻¹(e^s − 1) ≤ V` for `0 ≤ s ≤ 60 log 𝔪`. -/
  hcV : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
    (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) ≤ V
  /-- For `0 ≤ s ≤ 60 log 𝔪`, `(γe^{−s})⁻¹ ≤ V` and `𝒦(U_s) ≽ W⁻¹Π₀` with `2W ≤ V`. -/
  hgap : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 → (remVar (1 / 𝔪) s)⁻¹ ≤ V ∧
    ∃ W : ℝ, 0 < W ∧ 2 * W ≤ V ∧
      LoewnerLe (W⁻¹ • offConst) (offConstInv (stepTestBound_Uref (l := l) E 𝔪 m s))
  /-- The node hypotheses at a positive root. -/
  hpt : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (P η s : ℝ) (Z : Site l → ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
    IsPositiveRoot (respHam' H0 Z) E (remVar (1 / 𝔪) s) ν₀ →
    (∀ x, ‖(baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) →
    OpNormLe (analyticQ (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).G
      (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).β) (1 / 4) →
    (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).J 0 ≤
      η * (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).m → η ≤ 1 → 1 ≤ P →
    PassiveDiagLine (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀) P →
    PassDiagNode_Pt H0 E (1 / 𝔪) m.im ρ ((l : ℝ) ^ 2) 𝔪 (1 * (2 * B₀ + 64)) P η (Z, s) ν₀

/-- `c₀ = β₀/m₀ = Y³/𝔪²` for the free reference (13.1) [cl:reference]. -/
theorem tw_scalar_c0 {E 𝔪 : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) :
    (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m = m.im ^ 3 / 𝔪 ^ 2 := by
  simp only [clData, remVar, neg_zero, Real.exp_zero]
  field_simp

/-- At a transition frame the facts `Tw_ScalarEnv` hold for large `𝔪`, with `ρ = l^{−2a_ρ}`,
`Δ = 𝔟^{−ϑ}` and `V = (2/c + 1)l²`. -/
theorem tw_scalar_env (κ c C Ab B₀ aρ ϑ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (haρ : 19 ≤ aρ) (hϑ : 0 < ϑ) :
    ∃ 𝔪₀ : ℝ, ∀ (L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₀ ≤ 𝔪 → TwFrame κ c C Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
      (∃ cg Cg : ℝ, Tw_ScalarEnv l E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) (𝔟 ^ (-ϑ)) cg Cg B₀
        ((2 / c + 1) * (l : ℝ) ^ 2) m) ∧
      𝔪 ^ (1 / Ab) ≤ 𝔟 ∧ c ≤ m.im ∧ m.im ≤ C * (2 + Real.log 𝔪) ∧ FrameSymbol l 𝔪 E m c C := by
  obtain ⟨𝔪r, hroot⟩ := twUnitFrame_root κ c C 0 (fun _ _ _ _ _ _ _ _ => 0) hc hC Ab
  obtain ⟨𝔪s, hsymb⟩ := twUnitFrame_symbol κ c C 0 (fun _ _ _ _ _ _ _ _ => 0) Ab
  obtain ⟨𝔪p, hpt⟩ := eventually_atTop.1
    (passDiagData_nodePt c C 1 B₀ hc hC le_rfl hB₀)
  have hlogC : ∀ᶠ 𝔪 : ℝ in atTop, C * (2 + Real.log 𝔪) ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := 2) (K1 := 1) (K2 := C) (e := 1 / 2) (by norm_num)
      zero_le_one hC (by norm_num)
    filter_upwards [eventually_ge_atTop M] with 𝔪 h
    have h1 := hM 𝔪 h
    rw [le_div_iff₀ hC] at h1
    linarith
  obtain ⟨𝔪l, hlog⟩ := eventually_atTop.1 hlogC
  have hdE : 0 < dExp := by norm_num [dExp]
  set K : ℝ := 2 / c + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 < 2 / c := by positivity
                         linarith
  have hK0 : 0 < K := by linarith
  set M₁ : ℝ := (4 ^ (10000 / dExp)) ^ Ab with hM₁
  set M₂ : ℝ := (4 ^ (1 / ϑ)) ^ Ab with hM₂
  refine ⟨max (max (max 𝔪r 𝔪s) (max 𝔪p 𝔪l)) (max (max M₁ M₂)
    (max 2048 (max (4000 / 3 * K ^ 18) (max (2 / c ^ 3) (1 / c))))), ?_⟩
  intro L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hfr
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨m1, m2⟩, m3, m4⟩, ⟨m5, m6⟩, m7, m8, m9, m10⟩ := h𝔪
  obtain ⟨hYlo, hYhi, hre⟩ := hroot B₀ L₀ Ag 𝔪 𝔟 l E m n g N k m1 hfr
  have hsy := hsymb B₀ L₀ Ag 𝔪 𝔟 l E m n g N k m2 hfr
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, -, hm, hfree, -, -⟩ := hfr
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < m.im := hc.trans_le hYlo
  have hAb0 : 0 < Ab := by linarith
  have hY12 : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := hYhi.trans (hlog 𝔪 m4)
  have hsq12 : (𝔪 ^ (1 / 2 : ℝ)) ^ 2 = 𝔪 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
  have hY2 : m.im ^ 2 ≤ 𝔪 := (pow_le_pow_left₀ hY0.le hY12 2).trans_eq hsq12
  have hYm : m.im ≤ 𝔪 := by nlinarith
  have hY3 : 2 * m.im ^ 3 ≤ 𝔪 ^ 2 := by
    have h1 : m.im ≤ 𝔪 / 2 := by nlinarith
    calc 2 * m.im ^ 3 = 2 * (m.im * m.im ^ 2) := by ring
      _ ≤ 2 * (𝔪 / 2 * 𝔪) := by gcongr
      _ = 𝔪 ^ 2 := by ring
  have hl64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl32 2
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl32
  have hYl : 𝔪 ≤ m.im * l := by
    have h1 : 1 ≤ c * 𝔪 := by rwa [div_le_iff₀ hc, mul_comm] at m10
    have h2 : 𝔪 ^ 2 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
    calc 𝔪 ≤ c * 𝔪 * 𝔪 := le_mul_of_one_le_left h𝔪0.le h1
      _ = c * 𝔪 ^ 2 := by ring
      _ ≤ m.im * l := mul_le_mul hYlo h2 (by positivity) hY0.le
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 := h𝔪64.trans hl64
  have hL0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hbig : ∀ M : ℝ, 0 < M → M ^ Ab ≤ 𝔪 → M ≤ 𝔟 := fun M hM h =>
    (Real.rpow_le_rpow_iff hM.le h𝔟0.le hAb0).1 (h.trans h𝔪𝔟)
  have hsmall : ∀ e : ℝ, 0 < e → 4 ^ (1 / e) ≤ 𝔟 → 𝔟 ^ (-e) ≤ 1 / 4 := fun e he h => by
    have h5 := Real.rpow_le_rpow (by positivity) h he.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel he.ne', Real.rpow_one] at h5
    rw [Real.rpow_neg h𝔟0.le, one_div]
    exact inv_anti₀ (by norm_num) h5
  have h𝔟Q := hbig _ (by positivity) m5
  have h𝔟1 : 1 < 𝔟 := lt_of_lt_of_le (Real.one_lt_rpow (by norm_num) (by positivity)) h𝔟Q
  have h𝔟low : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
    have h1 := Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (show 0 ≤ 1 / Ab by positivity)
    rwa [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel hAb0.ne', Real.rpow_one] at h1
  obtain ⟨hU1, hU0⟩ := tw_scalar_refU h𝔪0 hc hm hsy hY3 hYl
  obtain ⟨cg, Cg, hcg, hgapH⟩ := tsEvent_freeGap hc h𝔪1 hY0 hfree.1
    (hfree.2 𝔪 (TwUnitFrame_cube_root_le h𝔪1) le_rfl m hm).2.1
  set V : ℝ := K * (l : ℝ) ^ 2 with hVdef
  have hlV : (l : ℝ) ^ 2 ≤ V := le_mul_of_one_le_left hL0.le hK1
  have h𝔪V : 𝔪 ≤ V := hl2.trans hlV
  have hV0 : 0 < V := lt_of_lt_of_le h𝔪0 h𝔪V
  have hKl : K ≤ (l : ℝ) ^ 2 := by
    have h1 : K ≤ K ^ 18 := le_self_pow₀ hK1 (by norm_num)
    nlinarith [pow_pos hK0 18]
  have hUV : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m 0) (V • 1) := fun f => by
    refine (hU0 f).trans ?_
    rw [tw_scalar_smul_form, tw_scalar_smul_form, one_mulVec]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => mul_self_nonneg _)
    have : V = 2 * ((l : ℝ) ^ 2 / c) + (l : ℝ) ^ 2 := by rw [hVdef, hK]; ring
    have : 0 ≤ (l : ℝ) ^ 2 / c := by positivity
    linarith
  have hexp : ∀ s : ℝ, s ≤ 60 * Real.log 𝔪 → Real.exp s ≤ 𝔪 ^ 60 := fun s hs => by
    refine (Real.exp_le_exp.2 hs).trans (le_of_eq ?_)
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hc0 : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      0 ≤ (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) ∧
      (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) ≤ (l : ℝ) ^ 2 / 2 := fun s hs0 hs => by
    have he := Real.one_le_exp hs0
    refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
    have h1 : (m.im ^ 3 / 𝔪 ^ 2)⁻¹ ≤ 𝔪 ^ 3 / 2 := by
      rw [inv_div]
      calc 𝔪 ^ 2 / m.im ^ 3 ≤ 𝔪 ^ 2 / c ^ 3 := by gcongr
        _ = 𝔪 ^ 2 * (2 / c ^ 3) / 2 := by ring
        _ ≤ 𝔪 ^ 2 * 𝔪 / 2 := by gcongr
        _ = 𝔪 ^ 3 / 2 := by ring
    calc (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) ≤ 𝔪 ^ 3 / 2 * 𝔪 ^ 60 :=
          mul_le_mul h1 (by linarith [hexp s hs]) (by linarith) (by positivity)
      _ = 𝔪 ^ 63 / 2 := by ring
      _ ≤ 𝔪 ^ 64 / 2 := by gcongr; norm_num
      _ ≤ _ := by linarith
  have hβ : ∀ s : ℝ, s ≤ 60 * Real.log 𝔪 → (remVar (1 / 𝔪) s)⁻¹ ≤ V := fun s hs => by
    have e : (remVar (1 / 𝔪) s)⁻¹ = 𝔪 * Real.exp s := by
      rw [remVar, mul_inv, Real.exp_neg, inv_inv, one_div, inv_inv]
    rw [e]
    calc 𝔪 * Real.exp s ≤ 𝔪 * 𝔪 ^ 60 := mul_le_mul_of_nonneg_left (hexp s hs) h𝔪0.le
      _ = 𝔪 ^ 61 := by ring
      _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
      _ ≤ V := hl64.trans hlV
  have hL1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := h𝔪1.trans hl2
  have hρV : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := by
    have h1 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ ((l : ℝ) ^ 2) ^ (-19 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : ((l : ℝ) ^ 2) ^ (-19 : ℝ) = ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ((l : ℝ) ^ 2)⁻¹ := by
      rw [show (-19 : ℝ) = -18 + (-1) by norm_num, Real.rpow_add hL0, Real.rpow_neg_one]
    have h3 : V ^ (-18 : ℝ) = (K ^ 18)⁻¹ * ((l : ℝ) ^ 2) ^ (-18 : ℝ) := by
      rw [hVdef, Real.mul_rpow hK0.le hL0.le, Real.rpow_neg hK0.le]
      norm_num
    have h4 : ((l : ℝ) ^ 2)⁻¹ ≤ 3 / 4000 * (K ^ 18)⁻¹ := by
      have h6 := inv_anti₀ (by positivity) (m8.trans hl2)
      rw [mul_inv] at h6
      norm_num at h6 ⊢
      exact h6
    refine h1.trans ?_
    rw [h2, h3]
    calc ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ((l : ℝ) ^ 2)⁻¹ ≤
        ((l : ℝ) ^ 2) ^ (-18 : ℝ) * (3 / 4000 * (K ^ 18)⁻¹) :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hL0.le _)
      _ = _ := by ring
  refine ⟨⟨cg, Cg, ?_⟩, h𝔟low, hYlo, hYhi, hsy⟩
  refine
    { h𝔪 := m7, hY0 := hY0, hYm := hYm, h𝔟 := h𝔟1, h𝔟𝔪 := by nlinarith
      hQ := hsmall _ (by positivity) (by rw [one_div_div]; exact h𝔟Q)
      hΔ0 := Real.rpow_nonneg h𝔟0.le _
      hΔ := hsmall ϑ hϑ (hbig _ (by positivity) m6)
      hcg := hcg, hm := hm, hfree := hgapH, hB₀ := hB₀, hlB := hlB, hl64 := hl64
      hVγ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le h𝔪0 h𝔪V
      hγV := le_trans (by rw [div_le_one h𝔪0]; exact h𝔪1) (h𝔪1.trans h𝔪V)
      hVY := by
        rw [inv_le_comm₀ hV0 hY0, inv_eq_one_div]
        exact ((one_div_le_one_div_of_le hc hYlo).trans m10).trans h𝔪V
      hYV := hYm.trans h𝔪V, hlV := hlV
      hVl := by rw [hVdef, sq ((l : ℝ) ^ 2)]; exact mul_le_mul_of_nonneg_right hKl hL0.le
      hρ := Real.rpow_pos_of_pos hL0 _, hρV := hρV, hU1 := hU1, hUV := hUV
      hcV := fun s hs0 hs => ((hc0 s hs0 hs).2.trans (by linarith)).trans hlV
      hgap := fun s hs0 hs => ?_
      hpt := fun H0 P η s Z ν₀ hH hs0 hs hr hν hQ hJ hη hP hpass =>
        hpt 𝔪 m3 𝔪 h𝔪0 (by linarith) (by rw [Real.rpow_one]) l hl32 hlB m hYlo hYhi hre H0 E aρ P
          η s Z ν₀ hH haρ hs0 hs hr hν hQ hJ hη hP hpass }
  refine ⟨hβ s hs, (l : ℝ) ^ 2 / c + (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1), ?_, ?_, ?_⟩
  · have := (hc0 s hs0 hs).1
    positivity
  · have h1 := (hc0 s hs0 hs).2
    have : V = 2 * ((l : ℝ) ^ 2 / c) + (l : ℝ) ^ 2 := by rw [hVdef, hK]; ring
    linarith
  · have h4 := refL_gap (l := l) 𝔪 E m cg Cg ((l : ℝ) ^ 2 / c) s h𝔪0 hY0 hcg hm hgapH
      (by positivity) hs0 hU0
    rw [← tw_scalar_c0 (l := l) (E := E) h𝔪0 hY0]
    exact h4

/-! ### A node of a stage under the stop -/

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The facts of a node of stage `r` at which the root exists, the scalar part of (14.2)
[wa:ordinary] holds with `Δ ≤ 1/4` and `p_{k,x} ≤ C_p`: the node hypotheses with `V = l²`, the
continuation branch with its caps, the positive solution, `‖Q‖ ≤ 1/4`, `|y − 1| ≤ 1/4`,
`J₀/𝔪 ≤ 𝔟^{−d/12}`, the gap of the Laplacian and `U_s/2 ≼ 𝒦 ≼ 2U_s`. -/
theorem tw_scalar_node {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A) (hbr : stepTestBound_Branch Cd A)
    {E 𝔪 𝔟 ρ Δ cg Cg B₀ V CP C Cp : ℝ} {m : ℂ} (h : Tw_ScalarEnv l E 𝔪 𝔟 ρ Δ cg Cg B₀ V m)
    (hCp : 1 ≤ Cp) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i) :
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i)
    let ν := stepTestBound_nu H0 E γ ρ ν₀
    let U := stepTestBound_U ((l : ℝ) ^ 2) ρ p
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i
    let Kd := offConstInv d.Lap
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧
    PassDiagNode_Pt H0 E γ m.im ρ ((l : ℝ) ^ 2) 𝔪 (1 * (2 * B₀ + 64)) (2 * Cp)
      (𝔟 ^ (-(dExp / 12))) p ν₀ ∧
    BranchState' H0 E γ m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p ∧
      baseBranch H0 E γ m.im ν p = d ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q)) ∧
      BaseExpand_Prim H0 E γ ν U ((l : ℝ) ^ 2) ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) ∧ d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧
      0 ≤ d.J 0 / d.m ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ f ⬝ᵥ (d.Lap *ᵥ f)) ∧
      IsUnit (d.Lap + constProj).det ∧
      (∀ a b, |(d.Lap + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤
        4 * ((l : ℝ) ^ 2) ^ 2) ∧
      LoewnerLe 0 Kd ∧ LoewnerLe ((1 / 2 : ℝ) • stepTestBound_Uref E 𝔪 m (gridTime g i)) Kd ∧
      LoewnerLe Kd ((2 : ℝ) • stepTestBound_Uref E 𝔪 m (gridTime g i)) := by
  intro γ H0 ν₀ p ν U d Kd
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hY := h.hY0
  have hγ : 0 < γ := one_div_pos.2 h𝔪0
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨hsome, hOrd, hpass⟩ := hord
  have hRE : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hsome' : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome := by rw [hRE]; exact hsome
  have hdE : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hRSd : RootState d := by
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
      have h1 : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h1]
    rw [hdE, stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i]
    exact (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪0 hY h.h𝔟 ω).2 i
      ((hk.monotone (Nat.zero_le r)).trans hji) (by rw [hR]; exact hsome)
  rw [← hdE] at hOrd hpass
  have hdE' : 0 < dExp := by norm_num [dExp]
  have hRS : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (r + 1)
  have hpos := passDiagData_posRoot (H0 := H0) hY p ν₀ hRSd
  have hline := passDiagNode_line_of_nat _ hRSd hpass
  have hη1 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h.h𝔟.le (by linarith)
  obtain ⟨hν, hlo, hhi, hQ, -, hJ, -, -, -⟩ := hOrd
  have hQ' : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    stb_op_mono (Real.rpow_nonneg h𝔟0.le _) h.hQ hQ
  have hdm : d.m = 1 / (1 / 𝔪 * m.im) := rfl
  have hJ' : d.J 0 ≤ 𝔟 ^ (-(dExp / 12)) * d.m := by rw [hdm, mul_comm]; exact hJ
  have hPt := h.hpt H0 (2 * Cp) (𝔟 ^ (-(dExp / 12))) (gridTime g i) (gridX g γ i ω) ν₀ hRS ht0 ht
    hpos (fun x => (hν x).trans h.hΔ) hQ' hJ' hη1 (by linarith) hline
  have hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4 := fun x => by
    have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
    rw [Complex.sub_im, h2] at h3
    have := abs_le.1 (h3.trans ((hν x).trans h.hΔ))
    change 3 / 4 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 5 / 4
    constructor <;> linarith [this.1, this.2]
  have hm0 : 0 < d.m := hRSd.2.1
  -- the branch
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  obtain ⟨hbranch, hpU, hνp, hstep, -, hder⟩ := hbr l H0 E γ ((l : ℝ) ^ 2) ρ p ν₀ hRS hγ le_rfl
    hPt.beta_le hpos hPt.inv hPt.cap h.hρ hPt.ρ_le
  have hV18 : ((l : ℝ) ^ 2) ^ (-18 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hρ1 : ρ ≤ 1 / 1000 := hPt.ρ_le.trans (by linarith)
  have hρV : ρ ≤ ((l : ℝ) ^ 2)⁻¹ := by
    have h1 : ((l : ℝ) ^ 2) ^ (-18 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : 0 ≤ ((l : ℝ) ^ 2) ^ (-18 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith [hPt.ρ_le]
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ ≤
          1 / (1000 * (4 / 3)) * 1 * 1 := by
            have := h.hρ
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ := hq
    linarith
  have hP := (be_prim (H0 := H0) (E := E) (γ := γ) (V := (l : ℝ) ^ 2) (ρ := ρ) (p := p)
    (ν₀ := ν₀) (ν := ν) (U := U) (Cd := Cd) (A := A) hRS hγ le_rfl hPt.beta_le hpos hPt.cap hρV
    hCd hA hbranch hds (fun q hq => (hstep q hq).2) hder).1
  have hbd : baseBranch H0 E γ m.im ν p = d := by
    change baseData H0 E γ m.im p (ν p) = baseData H0 E γ m.im p ν₀
    rw [show ν p = ν₀ from hνp]
  have hyp : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  have hh : 0 < d.h := div_pos hRSd.1 hRSd.2.1
  have hinvd : InvBound d (4 / 3) := (invBound_iff_opNormLe d (4 / 3) hh hyp).mpr (stp_invCap hQ')
  have hst : BranchState' H0 E γ m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p :=
    ⟨hRS, hγ, hY, by linarith [h.h𝔪], hbranch, hpU, by rw [hbd]; exact hinvd,
      by rw [hbd]; exact hPt.size⟩
  have hJ0 : 0 ≤ d.J 0 := by
    have hmass := (field_markov d hRSd).2.2.2.2.1
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  -- the Laplacian and its inverse
  have hfs := refU_facts 𝔪 h𝔪0 l E m cg Cg h.hcg h.hm h.hfree (gridTime g i) ht0
  have hf0 := refU_facts 𝔪 h𝔪0 l E m cg Cg h.hcg h.hm h.hfree 0 le_rfl
  have hUs : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g i))
      ((2 * ((l : ℝ) ^ 2) ^ 2) • offConst) := by
    refine stb_refU_le hf0.1 hf0.2.2.1 (fun f => (h.hUV f).trans ?_) ?_
    · rw [tw_scalar_smul_form, tw_scalar_smul_form, one_mulVec]
      exact mul_le_mul_of_nonneg_right h.hVl (Finset.sum_nonneg fun x _ => mul_self_nonneg _)
    · have h1 := (h.hcV _ ht0 ht).trans h.hVl
      rwa [← tw_scalar_c0 (l := l) (E := E) h𝔪0 hY] at h1
  obtain ⟨hLT, hLP⟩ : d.Lapᵀ = d.Lap ∧ d.Lap * constProj = 0 := by
    rw [← hbd]; exact stb_lap (Y := m.im) hRS hγ hY hbranch hpU
  obtain ⟨-, hdetp, hentp, hK0, hKlo, hKhi⟩ := stb_Kd hfs.1 hfs.2.1 hfs.2.2.1 hfs.2.2.2 hLT hLP
    h.hΔ0 (by linarith [h.hΔ]) (t := 2 * ((l : ℝ) ^ 2) ^ 2) (by nlinarith) hUs hlo hhi
  refine ⟨hsome', hPt, hst, hbd, fun q hq => (hstep q hq).1, hP, hRSd, hQ', hy, ?_,
    div_nonneg hJ0 hm0.le, fun f => ?_, hdetp, fun a b => (hentp a b).trans (le_of_eq (by ring)),
    hK0, hKlo, hKhi⟩
  · rw [div_le_iff₀ hm0]; exact hJ'
  · obtain ⟨-, W, hW0, hW2, hgapW⟩ := h.hgap _ ht0 ht
    have h1 := hgapW f
    have h2 := hlo f
    have h3 := (stb_off_form f).1
    rw [tw_scalar_smul_form] at h1 h2
    have hV0 : 0 < V := by linarith
    have h4 : V⁻¹ ≤ 1 / 2 * W⁻¹ := by
      rw [show 1 / 2 * W⁻¹ = (2 * W)⁻¹ by rw [mul_inv]; norm_num]
      exact inv_anti₀ (by positivity) hW2
    have h5 : 0 ≤ W⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) := by positivity
    calc V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤ 1 / 2 * W⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) :=
          mul_le_mul_of_nonneg_right h4 h3
      _ = 1 / 2 * (W⁻¹ * (f ⬝ᵥ (offConst *ᵥ f))) := by ring
      _ ≤ (1 - Δ) * (W⁻¹ * (f ⬝ᵥ (offConst *ᵥ f))) :=
          mul_le_mul_of_nonneg_right (by linarith [h.hΔ]) h5
      _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (by linarith [h.hΔ])).trans h2

end Node

end Anderson2D.PathWarm
