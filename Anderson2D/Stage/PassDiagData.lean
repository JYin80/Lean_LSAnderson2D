module

public import Anderson2D.Stage.PassDiagNode

/-!
# The data of a node from the frame bounds

The hypotheses of the one-step expansion of the passive observable of §14.2 of Proposition 8
[wa:prop] at a node, from the size bounds of the frame and from the scalar conditions (14.2)
[wa:ordinary] at the node, and the measurability of the node condition of the stop.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The root of a base from the root state of its data -/

/-- If the base data (11.1) of a field is a root state, the field is a positive root of the
base. -/
theorem passDiagData_posRoot {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (h : RootState (baseData H0 E γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, H, E', -, hroot, hG⟩ := h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hP
  change ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ = _ at hG
  have hGu : IsUnit (((Y⁻¹ : ℝ) : ℂ) • P⁻¹).det := by
    rw [hG]
    exact isUnit_nonsing_inv_det _ hroot.1
  have hPu : IsUnit P.det := by
    by_contra h0
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h0, smul_zero] at hGu
    exact not_isUnit_zero (M₀ := ℂ) (by simp at hGu)
  refine ⟨hPu, fun x => ?_, fun x => ?_⟩
  · have h1 : ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • P⁻¹) x x := by
      rw [hG]
      exact hroot.2.1 x
    rw [Matrix.smul_apply, smul_eq_mul] at h1
    push_cast at h1
    rw [div_eq_inv_mul] at h1
    exact mul_left_cancel₀ (inv_ne_zero hY0) h1
  · have h1 : 0 < (ν x / (Y : ℂ)).im := hroot.2.2 x
    rw [Complex.div_ofReal_im] at h1
    exact (div_pos_iff_of_pos_right hY).mp h1

/-! ### The size bounds of the frame -/

/-- A polylogarithm is below a power: `a (C₀(2 + log 𝔪))³ ≤ 𝔪` for large `𝔪`. -/
private theorem pd_polylog (a C₀ : ℝ) (ha : 0 < a) (hC₀ : 0 < C₀) :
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
private theorem pd_sizes (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ m : ℂ, c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
      ‖m‖ + m.im + 2 / m.im ≤ 𝔪 ∧ 2 * (1 / m.im) ^ 3 ≤ 𝔪 ∧ 2 * m.im ^ 3 ≤ 𝔪 := by
  have hlog : ∀ᶠ 𝔪 : ℝ in atTop,
      100 * (1 + 1 / c₀) ^ 3 * ((1 + C₀) * (2 + Real.log 𝔪)) ^ 3 ≤ 𝔪 :=
    pd_polylog _ _ (by positivity) (by positivity)
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with 𝔪 hL h1 m hYlo hYhi hre
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hl0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h1
  set W : ℝ := (1 + C₀) * (2 + Real.log 𝔪) with hW
  have hW2 : 2 ≤ W := by
    have : 1 * 2 ≤ (1 + C₀) * (2 + Real.log 𝔪) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hYW : m.im ≤ W := hYhi.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hC₀W : C₀ ≤ W := by
    have h2 : C₀ * 1 ≤ (1 + C₀) * (2 + Real.log 𝔪) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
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
    linarith [hre.trans hC₀W]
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

/-- The polynomial size of the base data of a node whose field is within `1/4` of the frozen
root, `M = 𝔟`. -/
private theorem pd_size {𝔪 𝔟 Y Ab B₀ s : ℝ} (d : RespData l) (h𝔪 : 2 ≤ 𝔪) (hY : 0 < Y)
    (h𝔟 : 0 < 𝔟) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (hB₀ : 0 ≤ B₀)
    (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hY1 : Y ≤ 𝔪) (hY2 : 2 * (1 / Y) ^ 3 ≤ 𝔪)
    (hY3 : 2 * Y ^ 3 ≤ 𝔪) (hY4 : 1 / Y ≤ 𝔪) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪)
    (hm : d.m = 𝔪 / Y) (hmass : ∀ x, d.mass x = Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 * d.y x ^ 2)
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
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by rw [stb_card]
    rw [hc]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_trans ?_ hpow)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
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
      refine inv_le_of_inv_le₀ hmpos (le_trans ?_ hpow64)
      have e : (d.mass x)⁻¹ = (1 / Y) ^ 3 * Real.exp s * 𝔪 ^ 2 * (1 / d.y x ^ 2) := by
        rw [hmass x, Real.exp_neg]
        have := (Real.exp_pos s).ne'
        have := hy0.ne'
        have : d.y x ≠ 0 := fun h => by simp [h] at hy0
        field_simp
      have h2 : 1 / d.y x ^ 2 ≤ 2 := by
        rw [div_le_iff₀ hy0]
        linarith
      rw [e]
      calc (1 / Y) ^ 3 * Real.exp s * 𝔪 ^ 2 * (1 / d.y x ^ 2)
          ≤ (1 / Y) ^ 3 * 𝔪 ^ 60 * 𝔪 ^ 2 * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
              (by positivity)) (by positivity)) h2 (by positivity) (by positivity)
        _ = 2 * (1 / Y) ^ 3 * 𝔪 ^ 62 := by ring
        _ ≤ 𝔪 * 𝔪 ^ 62 := mul_le_mul_of_nonneg_right hY2 (by positivity)
        _ = 𝔪 ^ 63 := by ring
        _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    · refine le_trans ?_ (h𝔪64.trans hpow64)
      have h1 : Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 ≤ Y ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : Real.exp (-s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        have h3 : (1 : ℝ) ≤ 𝔪 ^ 2 := one_le_pow₀ h𝔪1
        exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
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
private theorem pd_field (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) {Y : ℝ} (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (m : ℂ) (hm : m.im = Y)
    (hν : ∀ x, ‖(baseData H0 E γ Y p ν₀).ν x - m / (Y : ℂ)‖ ≤ 1 / 4) (x : Site l) :
    (3 / 4 ≤ (baseData H0 E γ Y p ν₀).y x ∧ (baseData H0 E γ Y p ν₀).y x ≤ 5 / 4) ∧
      (ν₀ x).im = Y * (baseData H0 E γ Y p ν₀).y x ∧ ‖ν₀ x‖ ≤ ‖m‖ + Y / 4 := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set d := baseData H0 E γ Y p ν₀ with hd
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

/-- The hypotheses of the one-step expansion of §14.2 at a node from the frame bounds: for large
`𝔪`, at a positive root of a real symmetric base with `|ν_x − 𝔪_c/Y| ≤ 1/4` and
`‖𝒬‖ ≤ 1/4` in the data, a small `J₀/𝔪 ≤ η` and `p_{ω,x} ≤ P`, with `V = l²` and `M = 𝔟`.
Here `𝔪_c` is the complex root `m` of the frame and `Y = Im 𝔪_c`. -/
theorem passDiagData_nodePt (c₀ C₀ Ab B₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E aρ P η s : ℝ) (Z : Site l → ℝ) (ν₀ : Site l → ℂ),
      RealSym H0 → 19 ≤ aρ → 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      IsPositiveRoot (respHam' H0 Z) E (remVar (1 / 𝔪) s) ν₀ →
      (∀ x, ‖(baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) →
      OpNormLe (analyticQ (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).G
        (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).β) (1 / 4) →
      (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).J 0 ≤
        η * (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀).m → η ≤ 1 → 1 ≤ P →
      PassiveDiagLine (baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀) P →
      PassDiagNode_Pt H0 E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) 𝔟
        (Ab * (2 * B₀ + 64)) P η (Z, s) ν₀ := by
  filter_upwards [pd_sizes c₀ C₀ hc₀ hC₀, eventually_ge_atTop (2 : ℝ)] with 𝔪 hS h2
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre H0 E aρ P η s Z ν₀ hH haρ hs0 hs hr hν hQ
    hJ hη hP hpass
  obtain ⟨hsm, hY2, hY3⟩ := hS m hYlo hYhi hre
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hY1 : m.im ≤ 𝔪 := by
    have : 0 ≤ 2 / m.im := by positivity
    linarith [norm_nonneg m]
  have hY4 : 1 / m.im ≤ 𝔪 := by
    have h1 : 1 / m.im ≤ 2 / m.im := div_le_div_of_nonneg_right (by norm_num) hY.le
    linarith [norm_nonneg m]
  have hfield := pd_field H0 E (1 / 𝔪) hY (Z, s) ν₀ m rfl hν
  set d := baseData H0 E (1 / 𝔪) m.im (Z, s) ν₀ with hd
  have hdm : d.m = 𝔪 / m.im := by
    change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
    field_simp
  have hdh : d.h = m.im ^ 3 * Real.exp (-s) / 𝔪 ^ 2 := by
    have hdβ : d.β = m.im ^ 2 * (1 / 𝔪 * Real.exp (-s)) := rfl
    rw [RespData.h, hdm, hdβ]
    field_simp
  have hmass : ∀ x, d.mass x = m.im ^ 3 * Real.exp (-s) / 𝔪 ^ 2 * d.y x ^ 2 := fun x => by
    rw [RespData.mass, hdh]
  have hsize : PolySize d 𝔟 (Ab * (2 * B₀ + 64)) :=
    pd_size d h2 hY h𝔟0 h𝔪𝔟 hB₀ hlB hY1 hY2 hY3 hY4 hs0 hs hdm hmass fun x => (hfield x).1
  have hl2 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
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
      γ_pos := hγ
      Y_pos := hY
      one_lt := h𝔟1
      side_le := le_rfl
      beta_le := ?_
      root := hr
      inv := ?_
      cap := ?_
      ρ_pos := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hV1) _
      ρ_le := ?_
      size := hsize
      small := hJ
      η_le := hη
      one_le := hP
      passive := hpass }
  · change (remVar (1 / 𝔪) s)⁻¹ ≤ (l : ℝ) ^ 2
    have e : (remVar (1 / 𝔪) s)⁻¹ = 𝔪 * Real.exp s := by
      rw [remVar, Real.exp_neg]
      field_simp
    have hexp : Real.exp s ≤ 𝔪 ^ 60 := by
      refine (Real.exp_le_exp.2 hs).trans (le_of_eq ?_)
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
    rw [e]
    refine le_trans ?_ hl2
    calc 𝔪 * Real.exp s ≤ 𝔪 * 𝔪 ^ 60 := mul_le_mul_of_nonneg_left hexp h𝔪0.le
      _ = 𝔪 ^ 61 := by ring
      _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  · have hb0 : 0 < remVar (1 / 𝔪) s := mul_pos hγ (Real.exp_pos _)
    have hh : 0 < (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) (Z, s)).h := by
      change 0 < remVar (1 / 𝔪) s / (1 / (1 / 𝔪))
      have : 0 < 1 / (1 / 𝔪) := by positivity
      positivity
    rw [invBound_iff_opNormLe _ _ hh hνpos]
    have e1 := (passDiagCaps_base_eq H0 E (1 / 𝔪) hY (Z, s) ν₀).2.2.1
    have e2 : analyticQ (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) (Z, s)).G
        (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) (Z, s)).β =
        analyticQ d.G d.β := e1.symm
    rw [e2]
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

/-! ### The node condition of the stop -/

/-- The node condition of the stop of the passive tests: the scalar part of (14.2)
[wa:ordinary] and `p_{k,x} ≤ C_p` at the integer widths `k ≥ 1`. -/
def passDiagData_OK (d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (𝔟 Λ B CP C Δ Cp : ℝ) (d : RespData l) :
    Prop :=
  OrdScalar d d₀ c₀ s m 𝔟 Λ B CP C Δ ∧
    ∀ k : ℕ, 1 ≤ k → ∀ x, (passiveN d.C k x x).re / (d.m * d.mass x) ≤ Cp

/-- Inverses of measurable complex matrices are measurable. -/
private theorem pd_minv {α : Type*} {mα : MeasurableSpace α}
    {A : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) : Measurable fun x => (A x)⁻¹ := by
  have e : (fun x => (A x)⁻¹) = fun x => ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have h1 : Measurable fun x => ((A x).det)⁻¹ :=
    (continuous_id.matrix_det.measurable.comp hA).inv
  have h2 : Measurable fun x => (A x).adjugate :=
    (continuous_id.matrix_adjugate.measurable.comp hA)
  exact (continuous_fst.smul continuous_snd).measurable.comp (h1.prodMk h2)

/-- At a fixed mass scale and width the node condition is a Borel condition on the resolvent and
the field. -/
theorem passDiagData_OK_measurableSet (mm β : ℝ) (d₀ : RespData l) (c₀ s : ℝ) (m : ℂ)
    (𝔟 Λ B CP C Δ Cp : ℝ) :
    MeasurableSet {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      passDiagData_OK d₀ c₀ s m 𝔟 Λ B CP C Δ Cp ⟨mm, β, q.1, q.2⟩} := by
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  have hG : Measurable fun q => (d q).G := measurable_fst
  have hν : Measurable fun q => (d q).ν := measurable_snd
  have hGe : ∀ a b, Measurable fun q => (d q).G a b := fun a b => stp_meas_matrix.1 hG a b
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, d]
    exact ((hy a).pow_const 2).const_mul _
  have hC : Measurable fun q => (d q).C := by
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [RespData.C, of_apply, d]
    exact ((((Complex.measurable_ofReal.comp (hy a).sqrt)).const_mul _).mul
      (hGe a b)).mul (Complex.measurable_ofReal.comp (hy b).sqrt)
  have hPC : ∀ w : ℝ, Measurable fun q => passiveC (d q).C w := fun w => by
    unfold passiveC
    refine pd_minv (stp_meas_matrix.2 fun a b => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply]
    exact (stp_meas_matrix.1 (pd_minv hC) a b).sub_const _
  have hPN : ∀ (w : ℝ) (x : Site l), Measurable fun q => passiveN (d q).C w x x := fun w x => by
    simp only [passiveN, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    exact ((stp_meas_matrix.1 (hPC w) x x).sub
      (continuous_star.measurable.comp (stp_meas_matrix.1 (hPC w) x x))).const_mul _
  have e : {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) | ∀ k : ℕ, 1 ≤ k → ∀ x,
      (passiveN (d q).C k x x).re / ((d q).m * (d q).mass x) ≤ Cp} =
      ⋂ k : ℕ, ⋂ _ : 1 ≤ k, ⋂ x : Site l,
        {q | (passiveN (d q).C k x x).re / ((d q).m * (d q).mass x) ≤ Cp} := by
    ext q
    simp
  change MeasurableSet
    ({q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) | OrdScalar (d q) d₀ c₀ s m 𝔟 Λ B CP C Δ} ∩
      {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) | ∀ k : ℕ, 1 ≤ k → ∀ x,
        (passiveN (d q).C k x x).re / ((d q).m * (d q).mass x) ≤ Cp})
  refine MeasurableSet.inter
    (stepTestProb_ordScalar_measurableSet mm β d₀ c₀ s m 𝔟 Λ B CP C Δ) ?_
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
  exact (Complex.measurable_re.comp (hPN k x)).div ((hmass x).const_mul _)

end Anderson2D.Stage
