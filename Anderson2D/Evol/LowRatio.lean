module

public import Anderson2D.Evol.LateBarrier
public import Anderson2D.Evol.ComparisonClaim
public import Anderson2D.Evol.Fixed
public import Anderson2D.Evol.LowDecay
public import Anderson2D.Evol.LowImprove
public import Anderson2D.Evol.LowStop
public import Anderson2D.Evol.LowBarrierMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The low ratio, §13.8

The arithmetic that closes the chain of the low ratio, and the statement that the low ratio
supplies to §13.9: the barriers (13.34) to (13.39) with the envelope (13.4) up to `s₁ = 3 log Y`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The arithmetic of the closing of §13.8: for `log 𝔪 ≤ C_Y Y` and `𝔪` large, the error `Δ`
of the barrier phase is at most `δ_c`, and the factor `4` of the union bound is absorbed. -/
theorem low_harith (δc CY DS : ℝ) (hδc : 0 < δc) (hCY : 1 ≤ CY) (hDS : 0 < DS) :
    ∃ 𝔪a : ℝ, ∀ 𝔪 : ℝ, 𝔪a ≤ 𝔪 → ∀ Y : ℝ, Real.log 𝔪 ≤ CY * Y →
      Y ^ (-(0.45 : ℝ)) + Real.sqrt ((Y ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) ≤
          δc ∧
        4 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
  have hCY0 : 0 < CY := by linarith
  set ε : ℝ := min (δc / 2) (δc ^ 2 / (8 * CY)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ δc / 2 := min_le_left _ _
  have hε2 : CY * ε ≤ δc ^ 2 / 8 := by
    have h : ε ≤ δc ^ 2 / (8 * CY) := min_le_right _ _
    calc CY * ε ≤ CY * (δc ^ 2 / (8 * CY)) := mul_le_mul_of_nonneg_left h hCY0.le
      _ = δc ^ 2 / 8 := by field_simp
  set κ : ℝ := δc ^ 2 / 48 with hκ
  have hκ0 : 0 < κ := by positivity
  set Y₀ : ℝ := max 1 (ε ^ (-(10 / 3 : ℝ))) with hY₀
  have hY₀1 : 1 ≤ Y₀ := le_max_left _ _
  have hY₀0 : 0 < Y₀ := by linarith
  have hY₀ε : Y₀ ^ (-(3 / 10 : ℝ)) ≤ ε := by
    have h1 : ε ^ (-(10 / 3 : ℝ)) ≤ Y₀ := le_max_right _ _
    have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε0 _) h1
      (by norm_num : -(3 / 10 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hε0.le] at h2
    have h3 : -(10 / 3 : ℝ) * -(3 / 10 : ℝ) = 1 := by norm_num
    rwa [h3, Real.rpow_one] at h2
  refine ⟨max (max 4 (Real.exp (CY * Y₀))) (κ ^ (-(6 : ℝ))), ?_⟩
  intro 𝔪 h𝔪 Y hY
  have h𝔪4 : 4 ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪e : Real.exp (CY * Y₀) ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪κ : κ ^ (-(6 : ℝ)) ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hΛY₀ : CY * Y₀ ≤ Real.log 𝔪 := by
    have := Real.log_le_log (Real.exp_pos _) h𝔪e
    rwa [Real.log_exp] at this
  have hYY₀ : Y₀ ≤ Y := by
    by_contra h
    have h := not_le.mp h
    nlinarith
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := hY₀1.trans hYY₀
  -- `Y^(-3/10) ≤ ε`
  have hY3 : Y ^ (-(3 / 10 : ℝ)) ≤ ε :=
    (Real.rpow_le_rpow_of_nonpos hY₀0 hYY₀ (by norm_num)).trans hY₀ε
  refine ⟨?_, ?_⟩
  · have hd : Y ^ (-(0.45 : ℝ)) ≤ ε :=
      (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans hY3
    -- the first part of the radicand
    have hb : Y ^ (-(1.3 : ℝ)) * Real.log 𝔪 ≤ δc ^ 2 / 8 := by
      have e : Y ^ (-(1.3 : ℝ)) * Y = Y ^ (-(3 / 10 : ℝ)) := by
        have h : (-(3 / 10 : ℝ)) = (-(1.3 : ℝ)) + 1 := by norm_num
        rw [h, Real.rpow_add hY0, Real.rpow_one]
      calc Y ^ (-(1.3 : ℝ)) * Real.log 𝔪 ≤ Y ^ (-(1.3 : ℝ)) * (CY * Y) :=
            mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg hY0.le _)
        _ = CY * (Y ^ (-(1.3 : ℝ)) * Y) := by ring
        _ = CY * Y ^ (-(3 / 10 : ℝ)) := by rw [e]
        _ ≤ CY * ε := mul_le_mul_of_nonneg_left hY3 hCY0.le
        _ ≤ δc ^ 2 / 8 := hε2
    -- the second part
    have hm : 𝔪 ^ (-(1 / 3 : ℝ)) * Real.log 𝔪 ≤ δc ^ 2 / 8 := by
      have hlog := Real.log_le_rpow_div h𝔪0.le (by norm_num : (0 : ℝ) < 1 / 6)
      have e : 𝔪 ^ (-(1 / 3 : ℝ)) * 𝔪 ^ (1 / 6 : ℝ) = 𝔪 ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add h𝔪0]
        norm_num
      have hk : 𝔪 ^ (-(1 / 6 : ℝ)) ≤ κ := by
        have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hκ0 _) h𝔪κ
          (by norm_num : -(1 / 6 : ℝ) ≤ 0)
        rw [← Real.rpow_mul hκ0.le] at h2
        have h3 : -(6 : ℝ) * -(1 / 6 : ℝ) = 1 := by norm_num
        rwa [h3, Real.rpow_one] at h2
      calc 𝔪 ^ (-(1 / 3 : ℝ)) * Real.log 𝔪
          ≤ 𝔪 ^ (-(1 / 3 : ℝ)) * (𝔪 ^ (1 / 6 : ℝ) / (1 / 6)) :=
            mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg h𝔪0.le _)
        _ = 6 * (𝔪 ^ (-(1 / 3 : ℝ)) * 𝔪 ^ (1 / 6 : ℝ)) := by ring
        _ = 6 * 𝔪 ^ (-(1 / 6 : ℝ)) := by rw [e]
        _ ≤ 6 * κ := by linarith
        _ = δc ^ 2 / 8 := by rw [hκ]; ring
    have hrad : (Y ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪 ≤ (δc / 2) ^ 2 := by
      rw [add_mul]
      nlinarith
    have hsq : Real.sqrt ((Y ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) ≤ δc / 2 :=
      (Real.sqrt_le_left (by positivity)).2 hrad
    linarith
  · have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + -1 by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    have h1 : 4 * 𝔪⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h𝔪0]
      exact h𝔪4
    have hp : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
    calc 4 * 𝔪 ^ (-(DS + 1)) = (4 * 𝔪⁻¹) * 𝔪 ^ (-DS) := by rw [e]; ring
      _ ≤ 1 * 𝔪 ^ (-DS) := mul_le_mul_of_nonneg_right h1 hp
      _ = 𝔪 ^ (-DS) := one_mul _


/-- In the window the free root has `Y > 0`, `η = Y/𝔪` and `log 𝔪 ≤ C_Y Y` with `C_Y ≥ 1`. -/
private theorem lowRatio_Y_large (aE : ℝ) (haE : 0 < aE) : ∃ CY 𝔪₁ : ℝ, 1 ≤ CY ∧
    ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    0 < m.im ∧ ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im ∧
      Real.log 𝔪 ≤ CY * m.im := by
  obtain ⟨C, hC, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪₀, h𝔪₀⟩ := hW 1 one_pos
  refine ⟨C + 1, max 𝔪₀ 1, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hz, -, -, hlog⟩ := h𝔪₀ 𝔪 (le_trans (le_max_left _ _) h𝔪) l hl E hE m hm
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
  rw [hzim] at hz hlog
  have hY : 0 < m.im := pos_of_mul_pos_right hz (by positivity)
  refine ⟨hY, hzim, ?_⟩
  have hl1 : Real.log (1 / 𝔪 * m.im) = Real.log m.im - Real.log 𝔪 := by
    rw [Real.log_mul (by positivity) hY.ne', one_div, Real.log_inv]
    ring
  have habs : Real.log 𝔪 - Real.log m.im ≤ |Real.log (1 / 𝔪 * m.im)| := by
    rw [hl1, abs_sub_comm]
    exact le_abs_self _
  have hlY : Real.log m.im ≤ m.im - 1 := Real.log_le_sub_one_of_pos hY
  nlinarith

/-- `‖f‖_{p,μ} ≥ 0` for `η ≥ 0`. -/
private theorem lowRatio_muNorm_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site l → ℂ) :
    0 ≤ muNorm l η p f := by
  unfold muNorm
  exact Real.rpow_nonneg (mul_nonneg hη (Finset.sum_nonneg fun x _ =>
    Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The column tests (13.18) [cl:three] are monotone in the levels. -/
private theorem lowRatio_colTests_mono {z : ℂ} {G : Matrix (Site l) (Site l) ℂ} {a b c a' b' c' : ℝ}
    (h : ColTests l z G a b c) (hz : 0 ≤ z.im) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    ColTests l z G a' b' c' :=
  ⟨fun x => (h.1 x).trans ha, fun o x => (h.2.1 o x).trans hb, fun o x f =>
    (h.2.2 o x f).trans (mul_le_mul_of_nonneg_right hc (lowRatio_muNorm_nonneg hz _ _))⟩

/-- `k_{T₀} ≤ n`. -/
private theorem lowRatio_nodeT0_le {n : ℕ} (g : GridNodes n) (T₀ : ℝ) : nodeT0 g T₀ ≤ n := by
  classical
  unfold nodeT0
  refine Finset.sup_le fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  simp only [id]
  omega

/-- Node times are nonnegative. -/
private theorem lowRatio_gridTime_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- Node times are at most the last node time. -/
private theorem lowRatio_gridTime_le {n : ℕ} (g : GridNodes n) (k : ℕ) :
    gridTime g k ≤ g.time (Fin.last n) := by
  unfold gridTime
  exact g.strictMono.monotone (Fin.le_last _)

/-- A node `k ≤ n` with `s_k ≤ log T` is at most `k_T`. -/
private theorem lowRatio_le_nodeT0 {n : ℕ} (g : GridNodes n) {T : ℝ} {k : ℕ} (hk : k ≤ n)
    (hs : gridTime g k ≤ Real.log T) : k ≤ nodeT0 g T := by
  classical
  unfold nodeT0
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hs⟩)

/-- The three barriers of (13.34) [cl:barriers] are nonnegative. -/
private theorem lowRatio_bar_nonneg {T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (hT : 0 ≤ T) :
    0 ≤ barL T₀ T ∧ 0 ≤ barH T₀ T ∧ 0 ≤ barU T₀ T := by
  have h := div_nonneg hT hT₀
  exact ⟨mul_nonneg (Real.rpow_nonneg hT₀ _) (Real.rpow_nonneg h _),
    mul_nonneg (Real.rpow_nonneg hT₀ _) (Real.rpow_nonneg h _),
    mul_nonneg (Real.rpow_nonneg hT₀ _) (Real.rpow_nonneg h _)⟩

/-- `a R ≼ b R` for `R ≽ 0` and `a ≤ b`. -/
private theorem lowRatio_loewner_smul {R : Matrix (Site l) (Site l) ℝ} (hR : LoewnerLe 0 R)
    {a b : ℝ} (hab : a ≤ b) : LoewnerLe (a • R) (b • R) := by
  intro f
  have h := hR f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hab h

/-- The quadratic form order is transitive. -/
private theorem lowRatio_loewner_trans {A B C : Matrix (Site l) (Site l) ℝ} (h₁ : LoewnerLe A B)
    (h₂ : LoewnerLe B C) : LoewnerLe A C :=
  fun f => (h₁ f).trans (h₂ f)

/-- A set outside four sets of probability at most `ε` each has probability at most `4ε`. -/
private theorem lowRatio_union4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A S₁ S₂ S₃ S₄ : Set Ω) (ε : ℝ)
    (h : ∀ ω, ω ∉ S₁ → ω ∉ S₂ → ω ∉ S₃ → ω ∉ S₄ → ω ∉ A) (h₁ : μ.real S₁ ≤ ε)
    (h₂ : μ.real S₂ ≤ ε) (h₃ : μ.real S₃ ≤ ε) (h₄ : μ.real S₄ ≤ ε) : μ.real A ≤ 4 * ε := by
  have hsub : A ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    exact h ω hn.1.1.1 hn.1.1.2 hn.1.2 hn.2 hω
  have u1 := measureReal_union_le (μ := μ) (S₁ ∪ S₂ ∪ S₃) S₄
  have u2 := measureReal_union_le (μ := μ) (S₁ ∪ S₂) S₃
  have u3 := measureReal_union_le (μ := μ) S₁ S₂
  have hm := measureReal_mono (μ := μ) hsub
  linarith

/-- The statement of §13.8 that the low ratio supplies to §13.9: the barriers (13.34) to
(13.39) with (13.4) up to `s₁ = 3 log Y`. -/
theorem cl_lowRatio (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    LowRatioOut aE cg Cg := by
  obtain ⟨Ca, hCa, hcomp⟩ := cl_comparison aE cg Cg haE hcg hCg
  obtain ⟨Ce, hCe, henv⟩ := low_envelope aE cg Cg haE hcg hCg
  refine ⟨Ca, Ce, hCa, hCe, ?_⟩
  intro CL DS CT aρ hCL hDS hCT hCT7 haρ
  have hD1 : 0 < DS + 1 := by linarith
  obtain ⟨Csc, δc, Agc, 𝔪c, hCsc, hδc, hC⟩ := hcomp CL (DS + 1) CT aρ hCL hD1 hCT hCT7 haρ
  obtain ⟨Cf, δf, Agf, hCf, hδf, hF⟩ :=
    cl_fixed aE cg Cg haE hcg hCg CL (DS + 1) CT aρ hCL hD1 hCT hCT7 haρ
  obtain ⟨L₁, hL₁1, hCfL⟩ : ∃ L₁ : ℝ, 1 ≤ L₁ ∧ Cf ≤ L₁ :=
    ⟨max 1 (2 * Cf), le_max_left _ _, le_trans (by linarith) (le_max_right _ _)⟩
  obtain ⟨Cb, 𝔪e, hCb, hEnv⟩ := henv CL CT aρ L₁ hCL hCT7 haρ hL₁1
  obtain ⟨δi, Agi, hδi, hI⟩ :=
    low_improve aE cg Cg haE hcg hCg CL (DS + 1) CT aρ L₁ hCL hD1 hCT hCT7 haρ hL₁1
  obtain ⟨δb, Agb, hδb, hB⟩ := cl_barriers aE cg Cg haE hcg hCg CL (DS + 1) CT aρ L₁ Ca Csc
    hCL hD1 hCT hCT7 haρ hL₁1 hCa hCsc
  obtain ⟨δ, hδ0, hδf', hδi', hδb', hδ65⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δf ∧ δ ≤ δi ∧ δ ≤ δb ∧
      δ ≤ 0.65 :=
    ⟨min (min δf δi) (min δb 0.65), lt_min (lt_min hδf hδi) (lt_min hδb (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨𝔪f, hF'⟩ := hF δ hδ0 hδf'
  obtain ⟨𝔪i, hI'⟩ := hI δ hδ0 hδi'
  obtain ⟨𝔪b, hB'⟩ := hB δ hδ0 hδb'
  obtain ⟨𝔪s, hS⟩ := lowStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  obtain ⟨CY, 𝔪y, hCY, hYl⟩ := lowRatio_Y_large aE haE
  obtain ⟨𝔪a, hA⟩ := low_harith δc CY DS hδc hCY hDS
  refine ⟨max Csc Cb, max (max Agc Agf) (max Agi Agb),
    max (max (max 𝔪c 𝔪f) (max 𝔪i 𝔪b)) (max (max 𝔪s 𝔪y) (max 𝔪a (max 𝔪e 1))),
    lt_of_lt_of_le hCsc (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hlow n Ωs _ P _ g hT hmesh Y ρ dM bM Δ
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪f : 𝔪f ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪i : 𝔪i ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪a : 𝔪a ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hY0, hzim, hlogY⟩ := hYl 𝔪 h𝔪y l hl E hE m hm
  obtain ⟨hΔc, h4⟩ := hA 𝔪 h𝔪a m.im hlogY
  have hzim0 : 0 ≤ ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im := by
    rw [hzim]
    positivity
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 𝔪 ^ 4 := one_le_pow₀ h𝔪1
    nlinarith
  have hmesh' : ∀ A : ℝ, A ≤ max (max Agc Agf) (max Agi Agb) → g.MeshCond ((l : ℝ) ^ 2) A :=
    fun A hA' => le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hdM0 : 0 ≤ dM := Real.rpow_nonneg hY0.le _
  have hbM0 : 0 ≤ bM := Real.rpow_nonneg hY0.le _
  have hΔ0 : 0 ≤ Δ := add_nonneg hdM0 (Real.sqrt_nonneg _)
  have hνb0 : (0 : ℝ) ≤ m.im ^ (0.8 : ℝ) := Real.rpow_nonneg hY0.le _
  have hZb0 : (0 : ℝ) ≤ m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6 :=
    mul_nonneg (Real.rpow_nonneg hY0.le _) (by positivity)
  have hT₀0 : (0 : ℝ) ≤ m.im ^ δ := Real.rpow_nonneg hY0.le _
  set T₀ : ℝ := m.im ^ δ with hT₀
  set τ₂ : GridSpace (Site l) n Ωs → ℕ := secondStop E 𝔪 cg ρ m g L₁ T₀ with hτ₂
  -- the stop `τ₂` and its prefix
  obtain ⟨-, hτstop⟩ := hS 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT L₁ T₀ (m.im ^ (3 : ℝ))
    (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) dM bM
  have hpre : ∀ ω : GridSpace (Site l) n Ωs, τ₂ ω ≤ nodeT0 g (m.im ^ (3 : ℝ)) ∧
      (∀ j : ℕ, j < τ₂ ω → lowTests E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (0.8 : ℝ))
        (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω j) ∧
      (∀ k : ℕ, k ≤ min (τ₂ ω) n →
        (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ dM ∧
          (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ bM) := fun ω => by
    obtain ⟨p1, p2, p3⟩ := lowStop_prefix E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (3 : ℝ))
      (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) dM bM ω
    exact ⟨p1, p2, p3 hdM0 hbM0⟩
  -- the four events
  have hE1 := hF' 𝔪 h𝔪f l hl hlC E hE m hm hgap hlow n Ωs P g hT (hmesh' Agf (by
    exact (le_max_right _ _).trans (le_max_left _ _)))
  have hE2 := hC 𝔪 h𝔪c l hl hlC E hE m hm hgap dM bM hdM0 hbM0 hΔc n Ωs P g hT
    (hmesh' Agc ((le_max_left _ _).trans (le_max_left _ _))) τ₂ hτstop (fun ω => (hpre ω).2.2)
  have hτn : IsStopIdx (ι := Site l) 0 (fun _ : GridSpace (Site l) n Ωs => n) :=
    fun j => MeasurableSet.const (n ≤ j)
  have hE3 := hI' 𝔪 h𝔪i l hl hlC E hE m hm hgap hlow n Ωs P g hT
    (hmesh' Agi ((le_max_left _ _).trans (le_max_right _ _))) _ hτn
  have hE4 := hB' 𝔪 h𝔪b l hl hlC E hE m hm hgap hlow n Ωs P g hT
    (hmesh' Agb ((le_max_right _ _).trans (le_max_right _ _))) _ hτn
  refine (lowRatio_union4 (gridMeasure P) _ _ _ _ _ _ ?_ hE1 hE2 hE3 hE4).trans h4
  intro ω h1 h2 h3 h4' hA'
  apply hA'
  have hF1 : ∀ k ≤ nodeT0 g T₀, comparisonStep_good E 𝔪 cg ρ m g ω k ∧
      ColTests l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) (typData E 𝔪 ρ m g ω k).G Cf Cf Cf :=
    not_not.mp h1
  have hC2 : ∀ k : ℕ, k ≤ min (τ₂ ω) n → LowClause E 𝔪 ρ Ca Csc Δ m g ω k := by
    intro k hk
    have hn := fun h => h2 ⟨k, hk, h⟩
    simp only [imp_false, not_or, not_lt, not_not] at hn
    obtain ⟨hn1, hn2, hn3, hn4⟩ := hn
    have hs : (rootPath E (1 / 𝔪) ρ m g ω k).isSome = true := by
      revert hn1
      cases rootPath E (1 / 𝔪) ρ m g ω k <;> simp
    exact ⟨hs, hn2, hn3.1, hn3.2, hn4.1, hn4.2⟩
  have hI3 : ∀ k : ℕ, k ≤ min (min n (τ₂ ω)) n → lowImproved E 𝔪 cg ρ m g ω k :=
    fun k hk => not_not.mp fun h => h3 ⟨k, hk, h⟩
  have hcol0 : ColTests l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m)
      (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G L₁ L₁ L₁ :=
    lowRatio_colTests_mono (hF1 _ le_rfl).2 hzim0 hCfL hCfL hCfL
  have hB4 : ∀ k : ℕ, k ≤ min (min n (τ₂ ω)) n → Real.log T₀ < gridTime g k →
      ColTests l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) (typData E 𝔪 ρ m g ω k).G
        (0.9 * barL T₀ (Real.exp (gridTime g k))) (0.9 * barH T₀ (Real.exp (gridTime g k)))
        (0.9 * barU T₀ (Real.exp (gridTime g k))) :=
    fun k hk hs => not_not.mp fun hnc => h4' ⟨hcol0, fun j hj => hC2 j (le_trans hj
      (le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _))), k, hk, hs, hnc⟩
  have htest : ∀ k : ℕ, k ≤ min (τ₂ ω) n → lowTests E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (0.8 : ℝ))
      (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω k := by
    intro k hk
    have hk' : k ≤ min (min n (τ₂ ω)) n := by omega
    obtain ⟨hg, hν, hZ, -, -⟩ := hI3 k hk'
    refine ⟨⟨hg, ?_⟩, hν.trans (half_le_self hνb0), fun i => (hZ i).trans (half_le_self hZb0)⟩
    by_cases hs : gridTime g k ≤ Real.log T₀
    · simp only [lowBar, hs, ite_true]
      exact lowRatio_colTests_mono (hF1 k (lowRatio_le_nodeT0 g (hk.trans (min_le_right _ _)) hs)).2
        hzim0 hCfL hCfL hCfL
    · simp only [lowBar, hs, ite_false]
      obtain ⟨b1, b2, b3⟩ := lowRatio_bar_nonneg (T := Real.exp (gridTime g k)) hT₀0
        (Real.exp_pos _).le
      exact lowRatio_colTests_mono (hB4 k hk' (lt_of_not_ge hs)) hzim0 (by linarith)
        (by linarith) (by linarith)
  have hτeq : τ₂ ω = nodeT0 g (m.im ^ (3 : ℝ)) := by
    by_contra hne
    have hlt : τ₂ ω < nodeT0 g (m.im ^ (3 : ℝ)) := lt_of_le_of_ne (hpre ω).1 hne
    have hτn' : τ₂ ω ≤ n := hlt.le.trans (lowRatio_nodeT0_le g _)
    rcases lowStop_cases E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (3 : ℝ)) (m.im ^ (0.8 : ℝ))
        (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) dM bM hdM0 hbM0 ω hlt with hc | hc
    · exact hc (htest _ (le_min le_rfl hτn'))
    · obtain ⟨-, -, -, hi1, hi2⟩ := hI3 (τ₂ ω) (by omega)
      exact hc ⟨hi1.trans (half_le_self hdM0), hi2.trans (half_le_self hbM0)⟩
  intro k hk hs
  have hs3 : gridTime g k ≤ Real.log (m.im ^ (3 : ℝ)) := by
    rw [Real.log_rpow hY0]
    exact hs
  have hk2 : k ≤ min (τ₂ ω) n :=
    le_min (hτeq ▸ lowRatio_le_nodeT0 g hk hs3) hk
  have hsCT : gridTime g k ≤ CT * Real.log 𝔪 := (lowRatio_gridTime_le g k).trans hT
  obtain ⟨hsome, herr, hU, hinv, hL1, hL2⟩ := hC2 k hk2
  obtain ⟨hi1, hi2⟩ := (hpre ω).2.2 k hk2
  obtain ⟨hε, hb⟩ := hEnv 𝔪 h𝔪e l hl hlC E hE m hm hgap hlow n Ωs g ω δ k hδ0.le hδ65 hsCT hs
    (htest k hk2)
  have hR := low_refL_nonneg h𝔪0 hcg hm hgap (lowRatio_gridTime_nonneg g k)
  have hCs : Csc * Δ ≤ max Csc Cb * Δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ0
  refine ⟨hsome, herr.trans hCs, hU, hinv,
    lowRatio_loewner_trans (lowRatio_loewner_smul hR (by linarith)) hL1,
    lowRatio_loewner_trans hL2 (lowRatio_loewner_smul hR (by linarith)), hi1, hi2, hε,
    hb.trans ?_⟩
  gcongr
  exact le_max_right _ _

end Anderson2D.Evol
