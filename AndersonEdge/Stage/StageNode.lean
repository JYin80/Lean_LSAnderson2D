module

public import AndersonEdge.Stage.StepTest
public import AndersonEdge.Stage.ProcessRoot
public import Anderson2D.Stage.PassDiagPath
public import Anderson2D.Stage.ConjActiveProb
public import Anderson2D.Stage.ConjPassiveCol
public import Anderson2D.PathWarm.TsClean

/-!
# One step of the process from a node under the stop, at the variance `γ` (§18.1)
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

/-! ### The size bounds of the frame -/

/-- A polylogarithm is below a power: `a (C₀(2 + log 𝔪))³ ≤ 𝔪` for large `𝔪`. -/
private theorem stageNode_polylog (a C₀ : ℝ) (ha : 0 < a) (hC₀ : 0 < C₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, a * (C₀ * (2 + Real.log 𝔪)) ^ 3 ≤ 𝔪 := by
  have h1 : ∀ᶠ 𝔪 : ℝ in atTop, (a * (14 * C₀) ^ 3) ^ (4 / 3 : ℝ) ≤ 𝔪 := eventually_ge_atTop _
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with 𝔪 h2 h3
  have h0 : 0 < 𝔪 := by linarith
  have hlog : Real.log 𝔪 ≤ 12 * 𝔪 ^ (1 / 12 : ℝ) := by
    have := Real.log_le_rpow_div h0.le (show (0 : ℝ) < 1 / 12 by norm_num)
    linarith
  have h12 : 1 ≤ 𝔪 ^ (1 / 12 : ℝ) := Real.one_le_rpow h3 (by norm_num)
  have hl0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h3
  have hb : C₀ * (2 + Real.log 𝔪) ≤ 14 * C₀ * 𝔪 ^ (1 / 12 : ℝ) := by
    have : 2 + Real.log 𝔪 ≤ 14 * 𝔪 ^ (1 / 12 : ℝ) := by linarith
    nlinarith
  have hc : (C₀ * (2 + Real.log 𝔪)) ^ 3 ≤ (14 * C₀) ^ 3 * 𝔪 ^ (1 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hb 3).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (𝔪 ^ (1 / 12 : ℝ)), ← Real.rpow_mul h0.le]
    norm_num
  have hd : a * (14 * C₀) ^ 3 ≤ 𝔪 ^ (3 / 4 : ℝ) := by
    have h4 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h4
    norm_num at h4 ⊢
    exact h4
  calc a * (C₀ * (2 + Real.log 𝔪)) ^ 3 ≤ a * ((14 * C₀) ^ 3 * 𝔪 ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hc ha.le
    _ = a * (14 * C₀) ^ 3 * 𝔪 ^ (1 / 4 : ℝ) := by ring
    _ ≤ 𝔪 ^ (3 / 4 : ℝ) * 𝔪 ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg h0.le _)
    _ = 𝔪 := by
        rw [← Real.rpow_add h0]
        norm_num

/-- The sizes of the root of the frame: for large `𝔪`, `‖𝔪_c‖ + Y + 2/Y ≤ 𝔪`,
`2Y^{-3} ≤ 𝔪` and `2Y³ ≤ 𝔪`. -/
private theorem stageNode_sizes (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ m : ℂ, c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) →
      |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
      ‖m‖ + m.im + 2 / m.im ≤ 𝔪 ∧ 2 * (1 / m.im) ^ 3 ≤ 𝔪 ∧ 2 * m.im ^ 3 ≤ 𝔪 := by
  have hlog : ∀ᶠ 𝔪 : ℝ in atTop,
      100 * (1 + 1 / c₀) ^ 3 * ((1 + C₀) * (2 + Real.log 𝔪)) ^ 3 ≤ 𝔪 :=
    stageNode_polylog _ _ (by positivity) (by positivity)
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with 𝔪 hL h1 m hYlo hYhi hre
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hl0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h1
  set W : ℝ := (1 + C₀) * (2 + Real.log 𝔪) with hW
  have hW2 : 2 ≤ W := by
    have : 1 * 2 ≤ (1 + C₀) * (2 + Real.log 𝔪) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hCW : C₀ * (2 + Real.log 𝔪) ≤ W :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hYW : m.im ≤ W := hYhi.trans hCW
  have hreW : |m.re| ≤ W := hre.trans hCW
  have hW3 : W ≤ W ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hW31 : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ (by linarith)
  set b : ℝ := 1 + 1 / c₀ with hb
  have hc1 : 0 ≤ 1 / c₀ := by positivity
  have hb1 : 1 ≤ b := by linarith
  have hb3 : b ≤ b ^ 3 := le_self_pow₀ hb1 (by norm_num)
  have hb31 : (1 : ℝ) ≤ b ^ 3 := one_le_pow₀ hb1
  have hinvY : 1 / m.im ≤ b := by
    have := one_div_le_one_div_of_le hc₀ hYlo
    linarith
  have hKW : ∀ t : ℝ, t ≤ 100 * b ^ 3 * W ^ 3 → t ≤ 𝔪 := fun t ht => ht.trans hL
  have hnm : ‖m‖ ≤ 2 * W := by
    refine (Complex.norm_le_abs_re_add_abs_im m).trans ?_
    rw [abs_of_pos hY]
    linarith
  have hbW : b ^ 3 ≤ b ^ 3 * W ^ 3 := le_mul_of_one_le_right (by positivity) hW31
  have hWb : W ^ 3 ≤ b ^ 3 * W ^ 3 := le_mul_of_one_le_left (by positivity) hb31
  refine ⟨hKW _ ?_, hKW _ ?_, hKW _ ?_⟩
  · have h2 : 2 / m.im ≤ 2 * b ^ 3 := by
      rw [show 2 / m.im = 2 * (1 / m.im) by ring]
      linarith [hinvY.trans hb3]
    linarith
  · have h2 : (1 / m.im) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by positivity) hinvY 3
    linarith
  · have h2 : m.im ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hY.le hYW 3
    linarith

/-- The polynomial size of the base data of a node at the variance `γ`, with `y ∈ [3/4, 5/4]`,
`M = 𝔟`. -/
private theorem stageNode_size {𝔪 γ 𝔟 Y Ab B₀ s : ℝ} (d : RespData l) (h𝔪 : 2 ≤ 𝔪)
    (hY : 0 < Y) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (h𝔟 : 0 < 𝔟) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (hB₀ : 0 ≤ B₀)
    (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hY1 : Y ≤ 𝔪)
    (hY2 : 2 * (1 / Y) ^ 3 ≤ 𝔪) (hY3 : 2 * Y ^ 3 ≤ 𝔪) (hY4 : 1 / Y ≤ 𝔪) (hs0 : 0 ≤ s)
    (hs : s ≤ 60 * Real.log 𝔪) (hm : d.m = 𝔪 / Y)
    (hmass : ∀ x, d.mass x = Y ^ 3 * γ * Real.exp (-s) / 𝔪 * d.y x ^ 2)
    (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) : PolySize d 𝔟 (Ab * (2 * B₀ + 64)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set a := Ab * (2 * B₀ + 64) with ha
  have hpow : 𝔪 ^ (2 * B₀ + 64) ≤ 𝔟 ^ a := by
    rw [ha, Real.rpow_mul h𝔟.le]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith)
  have hpow64 : 𝔪 ^ (64 : ℕ) ≤ 𝔟 ^ a := by
    refine le_trans ?_ hpow
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  have h𝔟a : 0 < 𝔟 ^ a := Real.rpow_pos_of_pos h𝔟 _
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have h𝔟a1 : 1 ≤ 𝔟 ^ a := (one_le_pow₀ h𝔪1).trans hpow64
  have hexp : Real.exp s ≤ 𝔪 ^ 60 := by
    refine (Real.exp_le_exp.2 hs).trans (le_of_eq ?_)
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hl2 : (l : ℝ) ^ 2 ≤ 𝔟 ^ a := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_trans ?_ hpow)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · rw [stb_card]
    exact hl2
  · have hy1 : d.y x ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ (by linarith [(hy x).1]) (hy x).2 2
      exact this.trans (by norm_num)
    have hy2 : 1 / 2 ≤ d.y x ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (hy x).1 2
      exact le_trans (by norm_num) this
    have hy0 : 0 < d.y x ^ 2 := by linarith
    have hmpos : 0 < d.mass x := by
      rw [hmass x]
      positivity
    constructor
    · rw [Real.rpow_neg h𝔟.le]
      refine inv_le_of_inv_le₀ hmpos (le_trans ?_ hl2)
      have e : (d.mass x)⁻¹ = 𝔪 * Real.exp s * γ⁻¹ * (1 / Y) ^ 3 * (1 / d.y x ^ 2) := by
        rw [hmass x, Real.exp_neg]
        have := (Real.exp_pos s).ne'
        have : d.y x ≠ 0 := fun h => by simp [h] at hy0
        field_simp
      have h2 : 1 / d.y x ^ 2 ≤ 2 := by
        rw [div_le_iff₀ hy0]
        linarith
      rw [e]
      calc 𝔪 * Real.exp s * γ⁻¹ * (1 / Y) ^ 3 * (1 / d.y x ^ 2)
          ≤ 𝔪 * 𝔪 ^ 60 * γ⁻¹ * (1 / Y) ^ 3 * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp h𝔪0.le) (by positivity)) (by positivity)) h2
              (by positivity) (by positivity)
        _ = 2 * (1 / Y) ^ 3 * (𝔪 ^ 61 * γ⁻¹) := by ring
        _ ≤ 𝔪 * (𝔪 ^ 61 * γ⁻¹) := mul_le_mul_of_nonneg_right hY2 (by positivity)
        _ = 𝔪 ^ 62 / γ := by ring
        _ ≤ (l : ℝ) ^ 2 := by
            rw [div_le_iff₀ hγ, mul_comm]
            exact (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl
    · refine le_trans ?_ (h𝔪64.trans hpow64)
      have h1 : Y ^ 3 * γ * Real.exp (-s) / 𝔪 ≤ Y ^ 3 := by
        rw [div_le_iff₀ h𝔪0, mul_assoc]
        have h2 : Real.exp (-s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        have h3 : γ * Real.exp (-s) ≤ 1 := (mul_le_of_le_one_right hγ.le h2).trans hγ1
        exact mul_le_mul_of_nonneg_left (h3.trans h𝔪1) (by positivity)
      rw [hmass x]
      refine (mul_le_mul h1 hy1 (sq_nonneg _) (by positivity)).trans ?_
      linarith
  · rw [Real.rpow_neg h𝔟.le, hm]
    refine le_trans (inv_le_one_of_one_le₀ h𝔟a1) ?_
    rw [one_le_div hY]
    exact hY1
  · rw [hm, show 𝔪 / Y = 𝔪 * (1 / Y) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left hY4 h𝔪0.le) (le_trans ?_ hpow64)
    rw [← sq]
    exact pow_le_pow_right₀ h𝔪1 (by norm_num)

/-- The field of a node whose data is within `1/4` of the frozen root `𝔪_c/Y`: `y ∈ [3/4, 5/4]`,
`Im ν₀ = Y y` and `‖ν₀‖ ≤ ‖𝔪_c‖ + Y/4`. -/
private theorem stageNode_field (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) {Y : ℝ}
    (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (m : ℂ) (hm : m.im = Y)
    (hν : ∀ x, ‖(baseData H0 E 𝔪 γ Y p ν₀).ν x - m / (Y : ℂ)‖ ≤ 1 / 4) (x : Site l) :
    (3 / 4 ≤ (baseData H0 E 𝔪 γ Y p ν₀).y x ∧ (baseData H0 E 𝔪 γ Y p ν₀).y x ≤ 5 / 4) ∧
      (ν₀ x).im = Y * (baseData H0 E 𝔪 γ Y p ν₀).y x ∧ ‖ν₀ x‖ ≤ ‖m‖ + Y / 4 := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set d := baseData H0 E 𝔪 γ Y p ν₀ with hd
  have hνeq : ν₀ x = (Y : ℂ) * d.ν x := by
    change ν₀ x = (Y : ℂ) * (ν₀ x / (Y : ℂ))
    rw [mul_div_cancel₀ _ hY0]
  have him1 : (m / (Y : ℂ)).im = 1 := by
    rw [Complex.div_ofReal_im, hm, div_self hY.ne']
  have h1 := (Complex.abs_im_le_norm (d.ν x - m / (Y : ℂ))).trans (hν x)
  rw [Complex.sub_im, him1, abs_le] at h1
  refine ⟨?_, ?_, ?_⟩
  · unfold RespData.y
    constructor <;> linarith [h1.1, h1.2]
  · rw [hνeq, Complex.im_ofReal_mul]
    rfl
  · have h2 : ‖d.ν x‖ ≤ ‖m‖ / Y + 1 / 4 := by
      have h3 := norm_le_norm_add_norm_sub' (d.ν x) (m / (Y : ℂ))
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le] at h3
      linarith [hν x]
    rw [hνeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
    refine (mul_le_mul_of_nonneg_left h2 hY.le).trans (le_of_eq ?_)
    field_simp

/-- The resolvent of the state along a branch. -/
private theorem stageNode_branch_G (H0 : Matrix (Site l) (Site l) ℂ) (N E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    (branchData' H0 N E γ ν p).G =
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (ν p))⁻¹ := rfl

/-- The variance of the state along a branch. -/
private theorem stageNode_branch_beta (H0 : Matrix (Site l) (Site l) ℂ) (N E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    (branchData' H0 N E γ ν p).β = remVar γ p.2 := rfl

/-- The hypotheses of the one-step expansion of §18.1 [sub:closure-1] at a node from the frame
bounds: for large `𝔪`, at a positive root of a real symmetric base with `|ν_x − 𝔪_c/Y| ≤ 1/4` and
`‖𝒬‖ ≤ 1/4` in the data, a small `J₀/𝔪 ≤ η` and `p_{ω,x} ≤ P`, with `V = l²` and `M = 𝔟`. Here
`𝔪_c` is the complex root `m` of the frame and `Y = Im 𝔪_c`. -/
theorem passDiagData_nodePt (c₀ C₀ Ab B₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^
        Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E aρ P η s : ℝ) (Z : Site l → ℝ) (ν₀ : Site l → ℂ),
      RealSym H0 → 19 ≤ aρ → 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν₀ →
      (∀ x, ‖(baseData H0 E 𝔪 γ m.im (Z, s) ν₀).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) →
      OpNormLe (analyticQ (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).G
        (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).β) (1 / 4) →
      (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).J 0 ≤
        η * (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).m → η ≤ 1 → 1 ≤ P →
      PassiveDiagLine (baseData H0 E 𝔪 γ m.im (Z, s) ν₀) P →
      PassDiagNode_Pt H0 E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) 𝔟
        (Ab * (2 * B₀ + 64)) P η (Z, s + Real.log (1 / (𝔪 * γ))) ν₀ := by
  filter_upwards [stageNode_sizes c₀ C₀ hc₀ hC₀, eventually_ge_atTop (2 : ℝ)] with 𝔪 hS h2
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre H0 E aρ P η s Z ν₀ hH haρ hs0 hs
    hr hν hQ hJ hη hP hpass
  obtain ⟨hsm, hY2, hY3⟩ := hS m hYlo hYhi hre
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ1 : γ ≤ 1 := by nlinarith
  have h1m : 0 < 1 / 𝔪 := by positivity
  have hY1 : m.im ≤ 𝔪 := by
    have : 0 ≤ 2 / m.im := by positivity
    linarith [norm_nonneg m]
  have hY4 : 1 / m.im ≤ 𝔪 := by
    have h1 : 1 / m.im ≤ 2 / m.im := div_le_div_of_nonneg_right (by norm_num) hY.le
    linarith [norm_nonneg m]
  have hfield := stageNode_field H0 E 𝔪 γ hY (Z, s) ν₀ m rfl hν
  have hdm : (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).m = 𝔪 / m.im := rfl
  have hmass : ∀ x, (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).mass x =
      m.im ^ 3 * γ * Real.exp (-s) / 𝔪 * (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).y x ^ 2 := fun x => by
    have hβ : (baseData H0 E 𝔪 γ m.im (Z, s) ν₀).β = m.im ^ 2 * (γ * Real.exp (-s)) := rfl
    rw [RespData.mass, RespData.h, hβ, hdm]
    field_simp
  have hsize : PolySize (baseData H0 E 𝔪 γ m.im (Z, s) ν₀) 𝔟 (Ab * (2 * B₀ + 64)) :=
    stageNode_size _ h2 hY hγ hγ1 h𝔟0 h𝔪𝔟 hB₀ hl63 hlB hY1 hY2 hY3 hY4 hs0 hs hdm hmass
      fun x => (hfield x).1
  have hrv : remVar γ s = remVar (1 / 𝔪) (s + Real.log (1 / (𝔪 * γ))) :=
    (remVar_shift h𝔪0 hγ hγ𝔪 s).2
  rw [baseData_shift h𝔪0 hγ] at hQ hJ hpass hsize
  have hl2 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hl63 h𝔪0.le
      _ = (γ * 𝔪) * (l : ℝ) ^ 2 := by ring
      _ ≤ (l : ℝ) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hγ𝔪
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have h1334 : (1000 * (4 / 3) : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (2 : ℝ) ^ 64 ≤ 𝔪 ^ 64 := pow_le_pow_left₀ (by norm_num) h2 64
    refine le_trans ?_ (this.trans hl2)
    norm_num
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := le_trans (by norm_num) h1334
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  have hνpos : ∀ x, 0 < (ν₀ x).im := fun x => hr.2.2 x
  refine
    { realSym := hH
      γ_pos := h1m
      Y_pos := hY
      one_lt := h𝔟1
      side_le := le_rfl
      beta_le := ?_
      root := hrv ▸ hr
      inv := ?_
      cap := ?_
      ρ_pos := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hV1) _
      ρ_le := ?_
      size := hsize
      small := hJ
      η_le := hη
      one_le := hP
      passive := hpass }
  · change (remVar (1 / 𝔪) (s + Real.log (1 / (𝔪 * γ))))⁻¹ ≤ (l : ℝ) ^ 2
    rw [← hrv, remVar, mul_inv, Real.exp_neg, inv_inv, inv_mul_le_iff₀ hγ]
    have hexp : Real.exp s ≤ 𝔪 ^ 60 := by
      refine (Real.exp_le_exp.2 hs).trans (le_of_eq ?_)
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
    exact hexp.trans ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl63)
  · have hb0 : 0 < remVar (1 / 𝔪) (s + Real.log (1 / (𝔪 * γ))) := mul_pos h1m (Real.exp_pos _)
    have hh : 0 < (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀)
        (Z, s + Real.log (1 / (𝔪 * γ)))).h := by
      change 0 < remVar (1 / 𝔪) (s + Real.log (1 / (𝔪 * γ))) / (1 / (1 / 𝔪))
      have : 0 < 1 / (1 / 𝔪) := by positivity
      positivity
    rw [invBound_iff_opNormLe _ _ hh hνpos]
    have e1 := (passDiagCaps_base_eq H0 E (1 / 𝔪) hY (Z, s + Real.log (1 / (𝔪 * γ))) ν₀).2.2.1
    rw [stageNode_branch_G, stageNode_branch_beta] at e1
    rw [stageNode_branch_G, stageNode_branch_beta, ← e1]
    exact stp_invCap hQ
  · intro x
    change ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ (l : ℝ) ^ 2
    obtain ⟨hyx, him, hnorm⟩ := hfield x
    have h1 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [him, div_le_div_iff₀ (mul_pos hY (by linarith [hyx.1])) hY]
      have := mul_le_mul_of_nonneg_left hyx.1 (show (0 : ℝ) ≤ 2 * m.im by positivity)
      nlinarith
    refine le_trans ?_ (h𝔪64.trans hl2)
    linarith
  · have h1 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ ((l : ℝ) ^ 2) ^ (-(18 : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    refine h1.trans ?_
    have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hV1
    rw [Real.rpow_sub hV0, Real.rpow_one, div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _)
    exact one_div_le_one_div_of_le (by norm_num) h1334

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The node condition of the stop of §18.1 [sub:closure-1] at the node `i` of the `ℰ`-process: the
root exists, the scalar part of `Ordinary` holds with `B = K𝔟^{−d/12}`, and `p_{k,x} ≤ C_p` at the
integer widths. -/
def passDiagTests_stop (E 𝔪 γ 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
  (stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).isSome ∧
    passDiagData_OK d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
      (𝔪 / m.im * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i)

/-! ### Causality -/

/-- The last join of a node of stage `j` is `j`. -/
private theorem stageNode_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem stageNode_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem stageNode_post_congr (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 γ 𝔟 m g ℰ' k ω j ν := by
  have hB := stageNode_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 γ m g ℰ k ω j ν = stagePreOfE E 𝔪 γ m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem stageNode_preRoot_congr (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => simp only [stagePreRootE]
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [stageNode_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      stageNode_post_congr E 𝔪 γ 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the base, the roots and the states of the `ℰ`-process read the corrections at
joins `≤ j` only. -/
private theorem stageNode_node_causal (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i := by
  have hB := stageNode_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := stageNode_preRoot_congr E 𝔪 γ 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 γ 𝔟 m g ℰ' k ω j ν :=
    fun ν => stageNode_post_congr E 𝔪 γ 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := stageNode_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem stageNode_stageTestOK_congr (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of the passive observable are causal: the tests of stage `j` read the
corrections at joins `≤ j` only. -/
theorem passDiagTests_causal (E 𝔪 γ 𝔟 ρ CP C Δ Cp tol tolχ : ℝ) (m : ℂ) (g : GridNodes n) (e₀ : ℤ)
    (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE fun ℰ j => {ω : GridSpace (Site l) n Ωs | StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k
      (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k) (passDiagTests_list l e₀)
      (passDiagTests_list l e₀) tol tolχ ω j} := by
  intro ℰ ℰ' j ω h
  obtain ⟨hB, hN⟩ := stageNode_node_causal E 𝔪 γ 𝔟 ρ m g ℰ ℰ' k hk ω j h
  refine stageNode_stageTestOK_congr E 𝔪 γ 𝔟 ρ m g ℰ ℰ' k hk _ _ _ _ tol tolχ ω j
    (fun r hr => ?_) fun i hi hi' X => ?_
  · obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
    simp only [passDiagTests_stop, hR, hD]
  · obtain ⟨hR, hD⟩ := hN i hi hi'
    have hL : stageLocalE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i = stageLocalE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j i := by
      funext Z
      simp only [stageLocalE, hB, hR]
    funext Z
    simp only [stageObsFnE, hD, hL]

/-! ### Measurability of the stop -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale and the width of the state at a node. -/
private theorem stageNode_data_scale (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im ∧
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  unfold stageDataE
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- A state is determined by its mass scale, width, resolvent and field. -/
private theorem stageNode_data_eta (d : RespData l) {a b : ℝ} (hm : d.m = a) (hβ : d.β = b) :
    d = ⟨a, b, d.G, d.ν⟩ := by
  subst hm hβ
  rfl

/-- The node condition of the stop is measurable for the past at the node. -/
theorem passDiagTests_stop_measurable (E 𝔪 γ 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : Monotone k) (hℰ : CorrAdapted k ℰ) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i} := by
  obtain ⟨hs, hme⟩ := hℰ
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV i
  let d₀ := clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)
  have hO := passDiagData_OK_measurableSet (l := l) (𝔪 / m.im)
    (m.im ^ 2 * remVar γ (gridTime g i)) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
    (𝔪 / m.im * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp
  have e : {ω : GridSpace (Site l) n Ωs | passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i} =
      {ω | (stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).G,
          (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).ν)) ⁻¹'
          {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
            passDiagData_OK d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
              (𝔪 / m.im * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp
              ⟨𝔪 / m.im, m.im ^ 2 * remVar γ (gridTime g i), q.1, q.2⟩} := by
    ext ω
    have hR : stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i =
        stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i := by
      have h : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h]
    have hD := stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω i
    have hsc := stageNode_data_scale E 𝔪 γ 𝔟 ρ m g ℰ k ω i
    have hc := stageNode_data_eta _ hsc.1 hsc.2
    simp only [passDiagTests_stop, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hR, ← hD,
      d₀]
    rw [← hc]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hO)

/-- The states of a stage under the stop (§18.1 [sub:closure-1]): for large `𝔪`, at a node
`k_j ≤ i < k_{j+1}` where the node condition holds, the root `ν_i` satisfies the hypotheses of the
one-step expansion at the state `(Z_i, s_i)` of the base of stage `j`, with `P = 2C_p` and
`η = 𝔟^{−d/12}`, and the state at `i` is the base data of `ν_i`. -/
theorem passDiagTests_stageNode (c₀ C₀ Ab B₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^
        Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (E aρ CP C Δ Cp : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → 19 ≤ aρ → Δ ≤ 1 / 4 → 1 ≤ Cp →
    ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → 0 ≤ gridTime g i →
      gridTime g i ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      ∃ ν₀ : Site l → ℂ,
        stageRootE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν₀ ∧
        PassDiagNode_Pt (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
          (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) 𝔟 (Ab * (2 * B₀ + 64)) (2 * Cp)
          (𝔟 ^ (-(dExp / 12))) (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) ν₀ ∧
        stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i =
          baseData (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 γ m.im
            (gridX g γ i ω, gridTime g i) ν₀ := by
  have hbig : ∀ M : ℝ, 0 < M → ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → M ≤ 𝔟 := by
    intro M hM
    filter_upwards [eventually_ge_atTop (M ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
    exact (Real.rpow_le_rpow_iff hM.le h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (h𝔪.trans h𝔪𝔟)
  have hdE : 0 < dExp := by norm_num [dExp]
  filter_upwards [passDiagData_nodePt c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀,
    hbig (4 ^ (10000 / dExp)) (by positivity), eventually_ge_atTop (2 : ℝ)] with 𝔪 hnode h𝔟4 h2
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs g E aρ CP C Δ Cp ℰ k hk hs
    haρ hΔ hCp ω j i hji hij hs0 hs1 hstop
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  obtain ⟨hsome, hOrd, hpass⟩ := hstop
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 hsome
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hji)
  have hD : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i =
      baseData (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 γ m.im (gridX g γ i ω, gridTime g i) ν₀ := by
    simp only [stageDataE, hk0, ↓reduceIte, stageNode_lastJoin hk hji hij, hν₀, Option.getD_some]
  have hroot : RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) := by
    have hR : stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i =
        stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i := by
      have h : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h]
    rw [stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω i]
    exact (stage_rootState E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪0 hY h𝔟1 ω).2 i
      ((hk.monotone (Nat.zero_le j)).trans hji) (by rw [hR]; exact hsome)
  have hroot' := hroot
  rw [hD, baseData_shift h𝔪0 hγ] at hroot'
  have hpos := passDiagData_posRoot hY _ _ hroot'
  change IsPositiveRoot (respHam' (stageBaseE m.im ℰ ω (j + 1)) (gridX g γ i ω)) E
    (remVar (1 / 𝔪) (gridTime g i + Real.log (1 / (𝔪 * γ)))) ν₀ at hpos
  rw [← (remVar_shift h𝔪0 hγ hγ𝔪 (gridTime g i)).2] at hpos
  have hline := passDiagNode_line_of_nat _ hroot hpass
  have hη1 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by linarith)
  have hQsmall : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 := by
    have h4 := h𝔟4 𝔟 h𝔟0 h𝔪𝔟
    have h5 := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ dExp / 10000 by positivity)
    rw [← Real.rpow_mul (by norm_num),
      show 10000 / dExp * (dExp / 10000) = 1 by field_simp, Real.rpow_one] at h5
    rw [Real.rpow_neg h𝔟0.le, one_div]
    exact inv_anti₀ (by norm_num) h5
  obtain ⟨hν, -, -, hQ, -, hJ, -, -, -⟩ := hOrd
  have hQ' : OpNormLe (analyticQ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).G
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).β) (1 / 4) := fun x => by
    refine (hQ x).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ (Real.rpow_nonneg h𝔟0.le _) hQsmall 2
  have hdm : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im :=
    (stageNode_data_scale E 𝔪 γ 𝔟 ρ m g ℰ k ω i).1
  rw [hD] at hν hQ' hJ hline hdm
  refine ⟨ν₀, hν₀, ?_, hD⟩
  refine hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre _ E aρ (2 * Cp) _
    (gridTime g i) _ ν₀ (passDiagTests_base_realSym m.im ℰ hs ω (j + 1)) haρ hs0 hs1 hpos
    (fun x => (hν x).trans hΔ) hQ' ?_ hη1 (by linarith) hline
  rw [hdm, mul_comm]
  exact hJ

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state after a successful step from a node of stage `J` is the state at the next node of the
stage, and at the last node of the stage it is the state just before join `J + 1`. -/
theorem passDiagPath_next (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) {J i : ℕ} (hi : k J ≤ i)
    (hi' : i < k (J + 1)) {ν ν' : Site l → ℂ} (hν : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = some ν)
    (hstep : baseStep (stageBaseE m.im ℰ ω (J + 1)) E γ ρ
      (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν = some ν') :
    (i + 1 < k (J + 1) → stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (i + 1) =
        baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
          (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν') ∧
      (i + 1 = k (J + 1) → stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (J + 1) =
        baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
          (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν') := by
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le J)).trans hi)
  have hlj := stageNode_lastJoin hk hi hi'
  set post := stagePostE E 𝔪 γ 𝔟 m g ℰ k ω J (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) with hpost
  have hrun : baseRun (stageBaseE m.im ℰ ω (J + 1)) E γ ρ g ω (k J) post (i - k J + 1) =
      some ν' := by
    have h1 : baseRun (stageBaseE m.im ℰ ω (J + 1)) E γ ρ g ω (k J) post (i - k J) =
        some ν := by
      have := hν
      simp only [stageRootE, hk0, ↓reduceIte, hlj] at this
      exact this
    have e : k J + (i - k J) + 1 = i + 1 := by omega
    simp only [baseRun, h1, Option.bind_some, e]
    exact hstep
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hk0' : ¬ i + 1 < k 0 := by omega
    have hlj' := stageNode_lastJoin hk (show k J ≤ i + 1 by omega) h
    have hR : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (i + 1) = some ν' := by
      have e : i + 1 - k J = i - k J + 1 := by omega
      simp only [stageRootE, hk0', ↓reduceIte, hlj', e]
      exact hrun
    simp only [stageDataE, hk0', ↓reduceIte, hlj', hR, Option.getD_some]
  · have hR : stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (J + 1) = some ν' := by
      have e : k (J + 1) - k J = i - k J + 1 := by omega
      simp only [stagePreRootE, e]
      exact hrun
    unfold stagePreE stagePreOfE
    rw [hR, ← h, Option.getD_some]

/-- One step of `log(p_{λ,x} + .01)` (§18.1 [sub:closure-1]): for large `𝔪` and a fine grid, from a
node `i` of stage `J` under the stop, with a bounded draw, the root continues along the step, the
state after it is a root state with `y ≥ 1/2`, and at every shift `v ∈ [0, 1]` the observable grows
by at most `Δs ((λ−1)/λ (P_v/λ)^{1/2} + error)` plus the martingale and second-order increments of
the draw. -/
theorem passDiagPath_step (c₀ C₀ Ab B₀ Cp aρ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ Cst Ag₀ : ℝ, 0 < Cst ∧ 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 4 * (A₁ + 2) ≤ Ag₀ ∧
      ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (E CP C Δ Ag : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₀ ≤ Ag →
      g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), k J ≤ i → i < k (J + 1) → i < n →
      0 ≤ gridTime g i → gridTime g i ≤ 60 * Real.log 𝔪 →
      gridTime g (i + 1) ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      ∃ ν ν' : Site l → ℂ,
        stageRootE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν ∧
        baseStep (stageBaseE m.im ℰ ω (J + 1)) E γ (((l : ℝ) ^ 2) ^ (-aρ))
          (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν = some ν' ∧
        RootState (baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
          (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν') ∧
        (∀ x, 1 / 2 ≤ (baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
          (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν').y x) ∧
        ∀ v Pv : ℝ, 0 ≤ v → v ≤ 1 → Pv ≤ 2 * Cp →
          (∀ z, (passiveN (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i).C
              (wideLam (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) v) z z).re /
            ((stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i).m *
              (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i).mass z) ≤ Pv) →
          ∀ x : Site l,
          (passDiagCaps_obs v (baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
              (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν') x x).re ≤
            (passDiagCaps_obs v (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) x x).re +
            (gridTime g (i + 1) - gridTime g i) *
              ((wideLam (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) v - 1) /
                  wideLam (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) v *
                Real.sqrt (Pv /
                  wideLam (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) v) +
                Cst * passDiagNode_err 𝔟 (2 * Cp) (𝔟 ^ (-(dExp / 12))) +
                2 * C₁ * ((l : ℝ) ^ 2) ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) +
            (((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
              ∑ y, ((drawAt ω i y : ℝ) : ℂ) *
                fderiv ℝ (fun Z => stageObsFnE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
                  (fun _ d => passDiagCaps_obs v d) i Z x x) (gridX g γ i ω)
                  (Pi.single y 1)).re +
            (((g.stepVarN γ i / 2 : ℝ) : ℂ) *
              ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
                  (stageHess (stageObsFnE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
                    (fun _ d => passDiagCaps_obs v d) i) (gridX g γ i ω) x x *ᵥ
                    fun y => ((drawAt ω i y : ℝ) : ℂ)) -
                (stageHess (stageObsFnE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
                  (fun _ d => passDiagCaps_obs v d) i) (gridX g γ i ω) x x).trace)).re := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := passDiagCaps_expand (4 / 3) (by norm_num)
  obtain ⟨Cd, A, hCd, hA, hbranch⟩ := stb_branch_ex
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  obtain ⟨Cst, hCst, hB⟩ := passDiagNode_bounds _ ha
  set A₂ : ℝ := max A₁ 18 with hA₂
  set C₂ : ℝ := max C₁ (1000 * (4 / 3)) with hC₂
  have hA₂1 : A₁ ≤ A₂ := le_max_left _ _
  have hA₂2 : (18 : ℝ) ≤ A₂ := le_max_right _ _
  have hC₂1 : C₁ ≤ C₂ := le_max_left _ _
  have hC₂2 : (1000 * (4 / 3) : ℝ) ≤ C₂ := le_max_right _ _
  have hC₂0 : 0 < C₂ := by linarith
  refine ⟨C₁, A₁, Cst, 4 * (A₂ + aρ + 2), hCst, hC₁, hA₁, by linarith, ?_⟩
  filter_upwards [passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀,
    eventually_ge_atTop (2 * C₂ + 2), eventually_ge_atTop (1 / c₀),
    eventually_ge_atTop (4 / c₀)] with 𝔪 hnode h𝔪C hc₀𝔪 hc₀4
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs g E CP C Δ Ag ℰ k hk hs hΔ
    hAg hmesh ω J i hJi hiJ hin ht0 ht1 ht2 hstop hdraw
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have h𝔪2 : 2 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h1m : 0 < 1 / 𝔪 := by positivity
  have hγ1 : γ ≤ 1 := by nlinarith
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  have hl2 : 𝔪 ^ 64 ≤ V := by
    calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * V) := mul_le_mul_of_nonneg_left hl63 h𝔪0.le
      _ = (γ * 𝔪) * V := by ring
      _ ≤ V := mul_le_of_le_one_left (by rw [hVdef]; exact sq_nonneg _) hγ𝔪
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  set ρ := V ^ (-aρ) with hρdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  obtain ⟨ν, hν, hP, hD⟩ := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs g E aρ
    CP C Δ Cp ℰ k hk hs haρ hΔ hCp ω J i hJi hiJ ht0 ht1 hstop
  set τ : ℝ := Real.log (1 / (𝔪 * γ)) with hτ
  have hrv : ∀ s, remVar γ s = remVar (1 / 𝔪) (s + τ) := fun s => (remVar_shift h𝔪0 hγ hγ𝔪 s).2
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + τ) with hp
  set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1) + τ) with hp'
  -- the size of the step
  set h : ℝ := gridTime g (i + 1) - gridTime g i with hh
  set vn : ℝ := g.stepVarN γ i with hvn
  have hph : p'.2 - p.2 = h := by
    change (gridTime g (i + 1) + τ) - (gridTime g i + τ) = h
    rw [hh]
    ring
  obtain ⟨hh0', hhmesh'⟩ := passDiagPath_time_step g i
  have hh0 : 0 ≤ h := hh0'
  have hhmesh : h ≤ g.mesh := hhmesh'
  have hmesh0 : 0 ≤ g.mesh := hh0.trans hhmesh
  have hvn0 : 0 ≤ vn := (stb_stepVar g hγ.le i).1
  have hvh : vn ≤ h := by
    refine (stb_stepVar g hγ.le i).2.trans (mul_le_of_le_one_left hh0 ?_)
    refine le_trans ?_ hγ1
    unfold remVar
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))
  have hmeshV : g.mesh ≤ V ^ (-(4 * (A₂ + aρ + 2))) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hh1 : h ≤ 1 := hhmesh.trans hmesh1
  have hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * drawAt ω i y :=
    gridX_succ_sub g γ i hin ω
  have hdZn : ‖p'.1 - p.1‖ ≤ vn ^ (5 / 12 : ℝ) := by
    rw [hdZ]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hvn0 _)).2 fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_lt_of_le hvn0 with h0 | h0
    · rw [← h0, Real.sqrt_zero, zero_mul]
      exact Real.rpow_nonneg le_rfl _
    · refine (mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]
      norm_num
  have hdZh : ‖p'.1 - p.1‖ ≤ h ^ (5 / 12 : ℝ) :=
    hdZn.trans (Real.rpow_le_rpow hvn0 hvh (by norm_num))
  have hh512 : h ≤ h ^ (5 / 12 : ℝ) := by
    rcases eq_or_lt_of_le hh0 with h0 | h0
    · rw [← h0]
      exact Real.rpow_nonneg le_rfl _
    · have := Real.rpow_le_rpow_of_exponent_ge h0 hh1 (show (5 / 12 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
  have hsmall : ‖p'.1 - p.1‖ + h < 1 / C₂ * V ^ (-A₂) * ρ := by
    have h1 : h ^ (5 / 12 : ℝ) ≤ V ^ (-(A₂ + aρ + 2)) := by
      refine (Real.rpow_le_rpow hh0 (hhmesh.trans hmeshV) (by norm_num)).trans ?_
      rw [← Real.rpow_mul hV0.le]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      nlinarith
    have h2 : V ^ (-(A₂ + aρ + 2)) = V ^ (-A₂) * ρ * (V ^ 2)⁻¹ := by
      rw [hρdef, show -(A₂ + aρ + 2) = -A₂ + -aρ + -((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_neg hV0.le ((2 : ℕ) : ℝ),
        Real.rpow_natCast]
    have h3 : 2 * (V ^ 2)⁻¹ < 1 / C₂ := by
      have h4 : 2 * C₂ < V ^ 2 := by
        have h5 : 2 * C₂ < V := by linarith
        exact h5.trans_le (le_self_pow₀ hV1 two_ne_zero)
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) hC₂0]
      linarith
    have h6 : 0 < V ^ (-A₂) * ρ := mul_pos (Real.rpow_pos_of_pos hV0 _) hρ0
    calc ‖p'.1 - p.1‖ + h ≤ 2 * V ^ (-(A₂ + aρ + 2)) := by
          linarith [hdZh.trans h1, hh512.trans h1]
      _ = 2 * (V ^ 2)⁻¹ * (V ^ (-A₂) * ρ) := by
          rw [h2]
          ring
      _ < 1 / C₂ * (V ^ (-A₂) * ρ) := mul_lt_mul_of_pos_right h3 h6
      _ = 1 / C₂ * V ^ (-A₂) * ρ := by ring
  have hsmallE : ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ := by
    rw [hph]
    refine lt_of_lt_of_le hsmall (mul_le_mul_of_nonneg_right ?_ hρ0.le)
    exact mul_le_mul (one_div_le_one_div_of_le (by linarith) hC₂1)
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hA₂1))
      (Real.rpow_nonneg hV0.le _) (by positivity)
  have hsmallB : ‖p'.1 - p.1‖ + |p'.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := by
    rw [hph, abs_of_nonneg hh0]
    refine lt_of_lt_of_le hsmall (mul_le_mul_of_nonneg_right ?_ hρ0.le)
    exact mul_le_mul (one_div_le_one_div_of_le (by norm_num) hC₂2)
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hA₂2))
      (Real.rpow_nonneg hV0.le _) (by positivity)
  -- the branch
  obtain ⟨-, hpU, hνp, hstep, -, -⟩ := hbranch l H0 E (1 / 𝔪) V ρ p ν hP.realSym h1m le_rfl
    hP.beta_le hP.root hP.inv hP.cap hρ0 hP.ρ_le
  have hstepp := (hstep p hpU).1
  rw [hνp] at hstepp
  obtain ⟨ν', hstep', hclose⟩ : ∃ ν' : Site l → ℂ,
      baseStep H0 E (1 / 𝔪) ρ p' ν = some ν' ∧ ∀ x, ‖ν' x - ν x‖ ≤ ρ / 2 :=
    ⟨_, hstep p' hsmallB⟩
  have hroot' : IsPositiveRoot (respHam' H0 p'.1) E (remVar (1 / 𝔪) p'.2) ν' := by
    have h1 := hstep'
    unfold baseStep at h1
    split_ifs at h1 with hex
    exact (Option.some.inj h1) ▸ hex.exists.choose_spec.1
  have hRS := passDiagNode_baseRoot hP.realSym h1m hY p' ν' hroot'
  have hyD : ∀ x, 3 / 4 ≤ (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν).y x := by
    intro x
    obtain ⟨-, ⟨hνm, -⟩, -⟩ := hstop
    have h1 := (hνm x).trans hΔ
    rw [hD, baseData_shift h𝔪0 hγ] at h1
    have h2 : ‖(Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν).ν x - m / (m.im : ℂ)‖ ≤
        1 / 4 := h1
    have h3 := (Complex.abs_im_le_norm _).trans h2
    have him1 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    rw [Complex.sub_im, him1, abs_le] at h3
    unfold RespData.y
    linarith [h3.1]
  have hy' : ∀ x, 1 / 2 ≤ (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p' ν').y x := by
    intro x
    have h1 := (Complex.abs_im_le_norm (ν' x - ν x)).trans (hclose x)
    rw [Complex.sub_im, abs_le] at h1
    have h2 := hyD x
    have e1 : (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν).y x = (ν x).im / m.im := by
      change (ν x / (m.im : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have e2 : (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p' ν').y x = (ν' x).im / m.im := by
      change (ν' x / (m.im : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    rw [e1, le_div_iff₀ hY] at h2
    rw [e2, le_div_iff₀ hY]
    have h3 : ρ / 2 ≤ m.im / 4 := by
      have h4 : ρ ≤ c₀ / 2 := by
        have h5 : ρ ≤ V⁻¹ := by
          rw [hρdef, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
        have h6 : V⁻¹ ≤ c₀ / 4 := by
          rw [inv_le_comm₀ hV0 (by positivity), inv_div]
          exact hc₀4.trans h𝔪V
        linarith
      linarith
    linarith [h1.1]
  have hstepγ : baseStep H0 E γ ρ (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν = some ν' := by
    rw [(baseStep_shift h𝔪0 hγ H0 E m.im ρ (passDiagCaps_obs 0) ν (gridX g γ (i + 1) ω)
      (gridTime g (i + 1))).1]
    exact hstep'
  have hRSγ : RootState (baseData H0 E 𝔪 γ m.im
      (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν') := by
    rw [baseData_shift h𝔪0 hγ]
    exact hRS
  have hyγ : ∀ x, 1 / 2 ≤ (baseData H0 E 𝔪 γ m.im
      (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν').y x := by
    intro x
    rw [baseData_shift h𝔪0 hγ]
    exact hy' x
  refine ⟨ν, ν', hν, hstepγ, hRSγ, hyγ, ?_⟩
  intro v Pv hv0 hv1 hPv hPz x
  rw [hD] at hPz ⊢
  simp only [baseData_shift h𝔪0 hγ] at hPz ⊢
  set d := Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν with hd
  have hvV : v / m.im ^ 2 ≤ V := by
    have h2 : 1 / m.im ≤ 𝔪 := (one_div_le_one_div_of_le hc₀ hYlo).trans hc₀𝔪
    have h3 : (1 / m.im) ^ 2 ≤ V := by
      refine (pow_le_pow_left₀ (by positivity) h2 2).trans (le_trans ?_ hl2)
      exact pow_le_pow_right₀ h𝔪1 (by norm_num)
    refine le_trans ?_ h3
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right hv1 (by positivity)
  set F := baseObsFn H0 E (1 / 𝔪) m.im ρ (passDiagCaps_obs v) ν with hF
  have hFn : (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (fun _ d => passDiagCaps_obs v d) i Z) =
      fun Z => F (Z, p.2) := by
    funext Z
    change passDiagCaps_obs v (stageLocalE E 𝔪 γ 𝔟 ρ m g ℰ k ω J i Z) = _
    unfold stageLocalE
    rw [hν, Option.getD_some]
    exact (baseStep_shift h𝔪0 hγ H0 E m.im ρ (passDiagCaps_obs v) ν Z (gridTime g i)).2
  have hFp : F p = passDiagCaps_obs v d := by
    change passDiagCaps_obs v (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p
      ((baseStep H0 E (1 / 𝔪) ρ p ν).getD 0)) = _
    rw [hstepp, Option.getD_some]
  have hFp' : F p' = passDiagCaps_obs v (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p' ν') := by
    change passDiagCaps_obs v (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p'
      ((baseStep H0 E (1 / 𝔪) ρ p' ν).getD 0)) = _
    rw [hstep', Option.getD_some]
  have hE := hexp l H0 E (1 / 𝔪) m.im V ρ v p p' ν hP.realSym h1m hY hv0 hvV le_rfl hP.beta_le
    hP.root hP.inv hP.cap hρ0 hP.ρ_le (show p.2 ≤ p'.2 from sub_nonneg.1 (hph ▸ hh0)) hsmallE x x
  change ‖F p' x x - F p x x - ((p'.2 - p.2 : ℝ) : ℂ) * genM (1 / 𝔪) F p x x -
      (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y x x) -
      ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x x *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
        (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad F p x x).trace)‖ ≤
      C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) at hE
  have hvar : remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 = vn := by
    change remVar (1 / 𝔪) (gridTime g i + τ) - remVar (1 / 𝔪) (gridTime g (i + 1) + τ) = vn
    rw [← hrv, ← hrv]
    exact (stb_stepVar_eq g γ i).symm
  have hdZc : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
      ((Real.sqrt vn : ℝ) : ℂ) • fun y => ((drawAt ω i y : ℝ) : ℂ) := by
    funext y
    have h1 := congrFun hdZ y
    rw [Pi.sub_apply] at h1
    rw [h1]
    push_cast
    rfl
  have hlin : (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y x x) =
      ((Real.sqrt vn : ℝ) : ℂ) * ∑ y, ((drawAt ω i y : ℝ) : ℂ) *
        fderiv ℝ (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J
            (fun _ d => passDiagCaps_obs v d) i Z x x)
          (gridX g γ i ω) (Pi.single y 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 := congrFun hdZc y
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : comparisonStep_lin F p y x x =
        fderiv ℝ (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J
            (fun _ d => passDiagCaps_obs v d) i Z x x)
          (gridX g γ i ω) (Pi.single y 1) := by
      have h3 : (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J
            (fun _ d => passDiagCaps_obs v d) i Z x x) =
          fun Z => F (Z, p.2) x x := funext fun Z => by rw [congrFun hFn Z]
      rw [h3]
      rfl
    rw [h1, h2, mul_assoc]
  have hH : stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (fun _ d => passDiagCaps_obs v d) i)
      (gridX g γ i ω) x x = comparisonStep_quad F p x x := by
    rw [show stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (fun _ d => passDiagCaps_obs v d) i =
      fun Z => F (Z, p.2) from hFn]
    exact stageHess_eq_quad F p x x
  have hquad : (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x x *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
        (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad F p x x).trace =
      ((vn / 2 : ℝ) : ℂ) * ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x x *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
        (comparisonStep_quad F p x x).trace) := by
    rw [hvar, hdZc, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hsq : ((Real.sqrt vn : ℝ) : ℂ) * ((Real.sqrt vn : ℝ) : ℂ) = (vn : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvn0]
    rw [← mul_assoc ((Real.sqrt vn : ℝ) : ℂ), hsq]
    push_cast
    ring
  rw [hlin, hquad, ← hH] at hE
  -- the drift
  have hPv' : ∀ z, (passiveN d.C (wideLam d v) z z).re / (d.m * d.mass z) ≤ Pv := hPz
  have hdrift := (hB l H0 E (1 / 𝔪) m.im ρ V 𝔟 (2 * Cp) (𝔟 ^ (-(dExp / 12))) v Pv p ν hP hv0 hPv
    hPv' x).1
  have hgen : genM (1 / 𝔪) F p x x = gen (1 / 𝔪) (fun q => F q x x) p := rfl
  -- the remainder
  have hrem : C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) ≤
      h * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) := by
    have h14 : 0 ≤ g.mesh ^ (1 / 4 : ℝ) := Real.rpow_nonneg hmesh0 _
    have hpow : ∀ e : ℝ, 5 / 4 ≤ e → h ^ e ≤ h * g.mesh ^ (1 / 4 : ℝ) := by
      intro e he
      rcases eq_or_lt_of_le hh0 with h0 | h0
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · have h1 := Real.rpow_le_rpow_of_exponent_ge h0 hh1 he
        refine h1.trans ?_
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh0 hhmesh (by norm_num)) hh0
    have h1 : ‖p'.1 - p.1‖ ^ 3 ≤ h * g.mesh ^ (1 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hdZh 3).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh0]
      exact hpow _ (by norm_num)
    have h2 : (p'.2 - p.2) ^ (3 / 2 : ℝ) ≤ h * g.mesh ^ (1 / 4 : ℝ) := by
      rw [hph]
      exact hpow _ (by norm_num)
    have h3 : 0 ≤ C₁ * V ^ A₁ := mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _)
    calc C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ))
        ≤ C₁ * V ^ A₁ * (h * g.mesh ^ (1 / 4 : ℝ) + h * g.mesh ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) h3
      _ = h * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) := by ring
  rw [← hFp, ← hFp']
  have hre' := (Complex.re_le_norm _).trans (hE.trans hrem)
  rw [hgen] at hre'
  simp only [Complex.sub_re] at hre'
  have hg : (((p'.2 - p.2 : ℝ) : ℂ) * gen (1 / 𝔪) (fun q => F q x x) p).re =
      h * (gen (1 / 𝔪) (fun q => F q x x) p).re := by
    rw [hph]
    exact Complex.re_ofReal_mul _ _
  rw [hg] at hre'
  have hd' := mul_le_mul_of_nonneg_left hdrift hh0
  change (F p' x x).re ≤ (F p x x).re + h *
    ((wideLam d v - 1) / wideLam d v * Real.sqrt (Pv / wideLam d v) +
      Cst * passDiagNode_err 𝔟 (2 * Cp) (𝔟 ^ (-(dExp / 12))) +
      2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) + _ + _
  linarith

end

section

variable {l : ℕ} [NeZero l]

/-- One step of the native path at every index. -/
private theorem stageNode_gridX_succ {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (k : ℕ)
    (ω : GridSpace (Site l) n Ωs) (y : Site l) : gridX g γ (k + 1) ω y =
      gridX g γ k ω y + Real.sqrt (g.stepVarN γ k) * drawAt ω k y := by
  by_cases hk : k < n
  · have h := congrFun (gridX_succ_sub g γ k hk ω) y
    simp only [Pi.sub_apply] at h
    linarith
  · have e : gridX g γ (k + 1) ω y = gridX g γ k ω y := by
      unfold gridX
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      rw [ite_eq_left (show (j : ℕ) < k + 1 by omega), ite_eq_left (show (j : ℕ) < k by omega)]
    rw [e]
    simp [drawAt, hk]

/-- The size of one step of the grid: with draws at most `v^{−1/12}` and a mesh below a fixed power
of `ℓ²`, the step of the potential and of the time is below the power of `𝔪` that the trace
estimate of §18.2 [inw:12.2] allows. -/
theorem conjActiveProb_step (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ Ag₀ : ℝ, 0 ≤ Ag₀ ∧ ∀ 𝔪 γ : ℝ, 2 ≤ 𝔪 → 0 < γ → γ * 𝔪 ≤ 1 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ≤ (l : ℝ) ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (Ag : ℝ), Ag₀ ≤ Ag →
      g.MeshCond ((l : ℝ) ^ 2) Ag → ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
      (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
        |gridTime g (i + 1) - gridTime g i| ≤ (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ) := by
  refine ⟨12 / 5 * (37 * (2 * B₀ + 62) + 1), by positivity, ?_⟩
  intro 𝔪 γ h𝔪 hγ hγ𝔪 l _ hl n Ωs g Ag hAg hmesh ω i hdraw
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := by nlinarith
  set A := 12 / 5 * (37 * (2 * B₀ + 62) + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have hm0 : 0 ≤ g.mesh := by
    have h1 := stb_step_le_mesh g 0
    have h2 := stb_time_mono g (Nat.zero_le 1)
    linarith
  have hm : g.mesh ≤ 𝔪 ^ (-A) := by
    refine hmesh.trans ?_
    calc ((l : ℝ) ^ 2) ^ (-Ag) ≤ ((l : ℝ) ^ 2) ^ (-A) :=
          Real.rpow_le_rpow_of_exponent_le (h𝔪1.trans hl) (by linarith)
      _ ≤ 𝔪 ^ (-A) := Real.rpow_le_rpow_of_nonpos h𝔪0 hl (by linarith)
  have hm1 : g.mesh ≤ 1 := hm.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by linarith))
  set M := g.mesh ^ (5 / 12 : ℝ) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg hm0 _
  have hv := stb_stepVar g hγ.le i
  have hvm : g.stepVarN γ i ≤ g.mesh :=
    (stb_stepVar_mesh g hγ.le i).trans (mul_le_of_le_one_left hm0 hγ1)
  have h1 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun y => ?_
    rw [Pi.sub_apply, stageNode_gridX_succ, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases hv.1.eq_or_lt with h0 | h0
    · rw [← h0, Real.sqrt_zero, zero_mul]
      exact hM0
    · refine (mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)).trans ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]
      rw [show (1 : ℝ) / 2 + -(1 / 12) = 5 / 12 by norm_num]
      exact Real.rpow_le_rpow h0.le hvm (by norm_num)
  have h2 : |gridTime g (i + 1) - gridTime g i| ≤ M := by
    rw [abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
    refine (stb_step_le_mesh g i).trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge' hm0 hm1 (by norm_num)
        (show (5 / 12 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h3 : M ≤ 𝔪 ^ (-(37 * (2 * B₀ + 62) + 1)) := by
    refine (Real.rpow_le_rpow hm0 hm (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔪0.le]
    congr 1
    rw [hA]
    ring
  have h4 : (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ) = 𝔪 ^ (-(37 * (2 * B₀ + 62) + 1)) * 𝔪 := by
    rw [← Real.rpow_mul h𝔪0.le]
    nth_rewrite 3 [← Real.rpow_one 𝔪]
    rw [← Real.rpow_add h𝔪0]
    congr 1
    ring
  have h5 : 0 ≤ 𝔪 ^ (-(37 * (2 * B₀ + 62) + 1)) := Real.rpow_nonneg h𝔪0.le _
  rw [h4]
  nlinarith

end

end AndersonEdge
