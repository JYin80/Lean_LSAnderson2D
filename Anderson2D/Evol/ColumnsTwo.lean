module

public import Anderson2D.Evol.Columns
public import Anderson2D.Evol.Response
public import Anderson2D.Evol.Reference
public import Anderson2D.Free.Moments

/-!
# Small fourth moments and the physical drift near zero

The small fourth moment (13.20) of the field resolvent under the column test, the barrier
exponent lemma, and the objects and norm bounds of the physical drift (13.21).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Elementary facts used below -/

/-- `(x^{1/4})⁴ = x` for `x ≥ 0`. -/
private theorem ct_quarter_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `x ≤ y^{1/4}` from `x⁴ ≤ y` and `x ≥ 0`. -/
private theorem ct_le_quarter {x y : ℝ} (hx : 0 ≤ x) (hxy : x ^ 4 ≤ y) : x ≤ y ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ y := (pow_nonneg hx 4).trans hxy
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.rpow_nonneg hy _) ?_
  rw [ct_quarter_pow hy]
  exact hxy

/-- `c_b D_ab² = βK|G_ab|⁴/y_a²` for positive `K`, `β`, `y` ((5.10)). -/
private theorem ct_massD (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (a b : Site l) :
    d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 = d.β * d.m * ‖d.G a b‖ ^ 4 / d.y a ^ 2 := by
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
    ring
  rw [RespData.D, mul_zero, pow_zero, mul_one, div_pow, hC]
  simp only [RespData.mass, RespData.h]
  have := (hy a).ne'
  have := (hy b).ne'
  have := hm.ne'
  have := hβ.ne'
  field_simp

/-- The resolvent of the pencil of a real symmetric `H` is symmetric, with or without inverse. -/
private theorem ct_pencil_symm (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) (a b : Site l) :
    (fieldPencil (respHam Z) E β ν)⁻¹ b a = (fieldPencil (respHam Z) E β ν)⁻¹ a b := by
  have hH : (respHam Z)ᵀ = respHam Z := root_transpose_eq (gen_herm Z) (gen_real Z)
  have hP : (fieldPencil (respHam Z) E β ν)ᵀ = fieldPencil (respHam Z) E β ν := by
    rw [fieldPencil, transpose_sub, transpose_sub, transpose_smul, transpose_smul, transpose_one,
      diagonal_transpose, hH]
  have h := congrFun (congrFun (transpose_nonsing_inv (fieldPencil (respHam Z) E β ν)) a) b
  rw [hP, transpose_apply] at h
  exact h

/-- For the data of §13, `c_b D_ab² = K(β̃/ỹ_a²)|G̃_ab|⁴` ((5.10) under (11.1)). -/
private theorem ct_cl_term (E γ Y : ℝ) (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ) (hγ : 0 < γ)
    (hY : 0 < Y) (hy : ∀ a, 0 < (ν a).im) (a b : Site l) :
    (clData E γ Y (Z, s) ν).mass b * (clData E γ Y (Z, s) ν).rho a b ^ (2 * 0) *
        (clData E γ Y (Z, s) ν).D a b ^ 2 =
      (clData E γ Y (Z, s) ν).m * (remVar γ s / (ν a).im ^ 2 *
        ‖(fieldPencil (respHam Z) E (remVar γ s) ν)⁻¹ a b‖ ^ 4) := by
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hyc : ∀ a, (clData E γ Y (Z, s) ν).y a = (ν a).im / Y := fun a => by
    simp only [RespData.y, clData, Complex.div_ofReal_im]
  have hm : 0 < (clData E γ Y (Z, s) ν).m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβc : 0 < (clData E γ Y (Z, s) ν).β := by
    change 0 < Y ^ 2 * remVar γ s
    positivity
  rw [ct_massD _ hm hβc (fun a => by rw [hyc]; exact div_pos (hy a) hY), hyc]
  have hG : ‖(clData E γ Y (Z, s) ν).G a b‖ =
      Y⁻¹ * ‖(fieldPencil (respHam Z) E (remVar γ s) ν)⁻¹ a b‖ := by
    simp only [clData, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hY)]
  rw [hG]
  change Y ^ 2 * remVar γ s * (1 / (γ * Y)) * _ / _ = 1 / (γ * Y) * _
  have := (hy a).ne'
  have := hY.ne'
  have := hγ.ne'
  field_simp

/-- `S = (I − Q)⁻¹` with `Q = βG∘G` in counting coordinates. -/
def physS (d : RespData l) : Matrix (Site l) (Site l) ℂ := (1 - analyticQ d.G d.β)⁻¹

/-- `𝒵₀ = Y⁻¹G̃∘(S² − I)` of (13.21). -/
def physZ0 (d : RespData l) (Y : ℝ) : Matrix (Site l) (Site l) ℂ :=
  ((Y⁻¹ : ℝ) : ℂ) • (d.G ⊙ (physS d * physS d - 1))

/-- `𝒵 = 𝒵₀ + diag(ỹv/Y)` of (13.21). -/
def physZ (d : RespData l) (Y : ℝ) : Matrix (Site l) (Site l) ℂ :=
  physZ0 d Y + diagonal fun a => ((d.y a / Y : ℝ) : ℂ) * d.v a

/-- (13.20), window-free core: if `η∑_j|F_jx|⁴ ≤ K_F Y`, `‖w_x‖_{4,μ} ≤ L_b`
with `L_b⁴ ≤ Y`, `ỹ ≥ Y/2`, `η = γY` and `β̃ = γe^{−s}`, then
`(β̃/ỹ_x²)∑_j|G̃_jx|⁴ ≤ 4(K_F^{1/4} + 1)⁴e^{−s}/Y²`. -/
theorem smallFourth_core (L : ℕ) [NeZero L] (z : ℂ) (Gt : Matrix (Site L) (Site L) ℂ)
    (ν : Site L → ℂ) (γ s Y KF Lb : ℝ) (hγ : 0 < γ) (hY : 0 < Y) (hz : z.im = γ * Y)
    (hfree : ∀ x, z.im * ∑ j, ‖freeKernel L z j x‖ ^ 4 ≤ KF * Y)
    (hL : ∀ x, muNorm L z.im 4 (wCol L z Gt x) ≤ Lb) (hLb : Lb ^ 4 ≤ Y)
    (hy : ∀ x, Y / 2 ≤ (ν x).im) :
    ∀ x, remVar γ s / (ν x).im ^ 2 * ∑ j, ‖Gt j x‖ ^ 4 ≤
      4 * (KF ^ (1 / 4 : ℝ) + 1) ^ 4 * Real.exp (-s) / Y ^ 2   := by
  intro x
  have hη : 0 < z.im := by
    rw [hz]
    exact mul_pos hγ hY
  have hKF : 0 ≤ KF := by
    have h := hfree x
    have h0 : 0 ≤ z.im * ∑ j, ‖freeKernel L z j x‖ ^ 4 := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have hLb0 : 0 ≤ Lb := (Real.rpow_nonneg (by positivity) _).trans (hL x)
  have hab : ∀ j, ‖Gt j x‖ ≤ ‖freeKernel L z j x‖ + ‖wCol L z Gt x j‖ := fun j => by
    have e : Gt j x = freeKernel L z j x + wCol L z Gt x j := by simp [wCol]
    rw [e]
    exact norm_add_le _ _
  have hmink : (∑ j, ‖Gt j x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      (∑ j, ‖freeKernel L z j x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) +
        (∑ j, ‖wCol L z Gt x j‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    refine le_trans ?_ (Real.Lp_add_le_of_nonneg Finset.univ (by norm_num)
      (fun j _ => norm_nonneg (freeKernel L z j x)) (fun j _ => norm_nonneg (wCol L z Gt x j)))
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    exact Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (norm_nonneg _) (hab j) (by norm_num)
  have hη4 : 0 ≤ z.im ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
  have hF : (z.im * ∑ j, ‖freeKernel L z j x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      KF ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow hKF hY.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    simp only [Real.rpow_ofNat]
    exact hfree x
  have hW : (z.im * ∑ j, ‖wCol L z Gt x j‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) :=
    (hL x).trans (ct_le_quarter hLb0 hLb)
  have hT : (z.im * ∑ j, ‖Gt j x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      (KF ^ (1 / 4 : ℝ) + 1) * Y ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hη.le (by positivity)]
    rw [Real.mul_rpow hη.le (by positivity)] at hF hW
    calc z.im ^ (1 / 4 : ℝ) * (∑ j, ‖Gt j x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)
        ≤ z.im ^ (1 / 4 : ℝ) * ((∑ j, ‖freeKernel L z j x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) +
          (∑ j, ‖wCol L z Gt x j‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmink hη4
      _ ≤ KF ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) + Y ^ (1 / 4 : ℝ) := by rw [mul_add]; linarith
      _ = (KF ^ (1 / 4 : ℝ) + 1) * Y ^ (1 / 4 : ℝ) := by ring
  have hS : z.im * ∑ j, ‖Gt j x‖ ^ 4 ≤ (KF ^ (1 / 4 : ℝ) + 1) ^ 4 * Y := by
    have h0 : 0 ≤ z.im * ∑ j, ‖Gt j x‖ ^ (4 : ℝ) := by positivity
    have h4 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hT 4
    rw [ct_quarter_pow h0, mul_pow, ct_quarter_pow hY.le] at h4
    simpa only [Real.rpow_ofNat] using h4
  have h1 : γ * ∑ j, ‖Gt j x‖ ^ 4 ≤ (KF ^ (1 / 4 : ℝ) + 1) ^ 4 := by
    rw [hz] at hS
    refine le_of_mul_le_mul_right ?_ hY
    linarith
  have hyx := hy x
  have hyp : 0 < (ν x).im := by linarith
  have h2 : 1 / (ν x).im ^ 2 ≤ 4 / Y ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc remVar γ s / (ν x).im ^ 2 * ∑ j, ‖Gt j x‖ ^ 4 =
        Real.exp (-s) * (1 / (ν x).im ^ 2) * (γ * ∑ j, ‖Gt j x‖ ^ 4) := by
        rw [remVar]
        ring
    _ ≤ Real.exp (-s) * (4 / Y ^ 2) * (KF ^ (1 / 4 : ℝ) + 1) ^ 4 := by
        gcongr
    _ = 4 * (KF ^ (1 / 4 : ℝ) + 1) ^ 4 * Real.exp (-s) / Y ^ 2 := by ring

/-- (13.20) in the window: under `‖w_x‖_{4,μ} ≤ L_b`, `L_b⁴ ≤ Y` and
`ỹ ≥ Y/2`, `ε_x = (β̃/ỹ_x²)∑_j|G̃_jx|⁴ ≲ a_s/Y²` for every `x`, and `ε = J₀/K ≲ a_s/Y²` for the
data of §13. -/
theorem cl_smallFourth (aE : ℝ) (haE : 0 < aE) : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    ∀ (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ) (Lb : ℝ),
    (∀ x, m.im / 2 ≤ (ν x).im) → Lb ^ 4 ≤ m.im →
    let Gt := (fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹
    (∀ x, muNorm l z.im 4 (wCol l z Gt x) ≤ Lb) →
    (∀ x, remVar (1 / 𝔪) s / (ν x).im ^ 2 * ∑ j, ‖Gt j x‖ ^ 4 ≤
        C * Real.exp (-s) / m.im ^ 2) ∧
      (clData E (1 / 𝔪) m.im (Z, s) ν).J 0 / (clData E (1 / 𝔪) m.im (Z, s) ν).m ≤
        C * Real.exp (-s) / m.im ^ 2 := by
  obtain ⟨CM, 𝔪₁, hCM, hM⟩ := freeKernel_moments aE haE
  refine ⟨4 * (CM ^ (1 / 4 : ℝ) + 1) ^ 4, max 𝔪₁ 1, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z Z s ν Lb hy hLb Gt hL
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hY : 0 < m.im := by
    have h := hm.1
    have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
    rw [e] at h
    exact pos_of_mul_pos_right h hγ.le
  have hzpos : 0 < z.im := by
    rw [hzim]
    positivity
  have hfree : ∀ x, z.im * ∑ j, ‖freeKernel l z j x‖ ^ 4 ≤ CM * m.im := fun x => by
    obtain ⟨-, h4, -, -⟩ := hM 𝔪 (le_trans (le_max_left _ _) h𝔪) l hl E hE m hm x
    have hR : 1 ≤ kernelRatio z := by
      rw [kernelRatio, le_div_iff₀ hzpos]
      linarith [abs_nonneg z.re]
    have hlog : (1 + Real.log (kernelRatio z)) / kernelRatio z ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < kernelRatio z)]
    calc z.im * ∑ j, ‖freeKernel l z j x‖ ^ 4
        ≤ CM * m.im * (1 + Real.log (kernelRatio z)) / kernelRatio z := h4
      _ = CM * m.im * ((1 + Real.log (kernelRatio z)) / kernelRatio z) := by ring
      _ ≤ CM * m.im * 1 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = CM * m.im := mul_one _
  have hper := smallFourth_core l z Gt ν (1 / 𝔪) s m.im CM Lb hγ hY hzim hfree hL hLb hy
  refine ⟨hper, ?_⟩
  have hyν : ∀ x, 0 < (ν x).im := fun x => by linarith [hy x]
  have hdm : 0 < (clData E (1 / 𝔪) m.im (Z, s) ν).m := by
    change 0 < 1 / (1 / 𝔪 * m.im)
    positivity
  rw [div_le_iff₀ hdm, RespData.J]
  refine ciSup_le fun a => ?_
  rw [Finset.sum_congr rfl fun b _ => ct_cl_term E (1 / 𝔪) m.im Z s ν hγ hY hyν a b,
    ← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hdm.le
  rw [← Finset.mul_sum]
  calc remVar (1 / 𝔪) s / (ν a).im ^ 2 *
        ∑ b, ‖(fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹ a b‖ ^ 4
      = remVar (1 / 𝔪) s / (ν a).im ^ 2 * ∑ b, ‖Gt b a‖ ^ 4 := by
        congr 1
        exact Finset.sum_congr rfl fun b _ => by rw [ct_pencil_symm Z E _ ν b a]
    _ ≤ _ := hper a

/-- `L_b(Y^δ, T) ≤ Y^{.12 + .2δ}` for `0 < T ≤ Y³`, `Y ≥ 1`; hence `L_b⁴ ≤ Y` for
`δ ≤ .65`, and `(Y^δ)⁴ ≤ Y` for `δ ≤ 1/4`. -/
theorem barL_P7 (Y δ T : ℝ) (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y ^ (3 : ℝ)) :
    barL (Y ^ δ) T ≤ Y ^ (0.12 + 0.2 * δ) ∧ (δ ≤ 0.65 → barL (Y ^ δ) T ^ 4 ≤ Y) ∧
      (δ ≤ 1 / 4 → (Y ^ δ) ^ 4 ≤ Y) := by
  have hY0 : 0 < Y := by linarith
  have hYd : 0 < Y ^ δ := Real.rpow_pos_of_pos hY0 δ
  have h1 : (Y ^ δ) ^ (0.24 : ℝ) = Y ^ (δ * 0.24) := (Real.rpow_mul hY0.le δ 0.24).symm
  have h2 : T / Y ^ δ ≤ Y ^ ((3 : ℝ) - δ) := by
    rw [Real.rpow_sub hY0]
    exact div_le_div_of_nonneg_right hTY hYd.le
  have h3 : (T / Y ^ δ) ^ (0.04 : ℝ) ≤ Y ^ ((3 - δ) * 0.04) := by
    rw [Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow (div_nonneg hT.le hYd.le) h2 (by norm_num)
  have hmain : barL (Y ^ δ) T ≤ Y ^ (0.12 + 0.2 * δ) := by
    unfold barL
    rw [h1]
    calc Y ^ (δ * 0.24) * (T / Y ^ δ) ^ (0.04 : ℝ)
        ≤ Y ^ (δ * 0.24) * Y ^ ((3 - δ) * 0.04) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (0.12 + 0.2 * δ) := by
          rw [← Real.rpow_add hY0]
          congr 1
          ring
  have hbar0 : 0 ≤ barL (Y ^ δ) T := by
    unfold barL
    exact mul_nonneg (Real.rpow_nonneg hYd.le _) (Real.rpow_nonneg (div_nonneg hT.le hYd.le) _)
  refine ⟨hmain, fun hδ => ?_, fun hδ => ?_⟩
  · calc barL (Y ^ δ) T ^ 4 ≤ (Y ^ (0.12 + 0.2 * δ)) ^ 4 := pow_le_pow_left₀ hbar0 hmain 4
      _ = Y ^ ((0.12 + 0.2 * δ) * 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
          norm_num
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y := Real.rpow_one Y
  · calc (Y ^ δ) ^ 4 = Y ^ (δ * 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
          norm_num
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y := Real.rpow_one Y

/-! ### The drift matrix `B₁` and the norm of `𝒵₀` -/

/-- Ward's identity for the columns of `C` at a positive root: `∑_y |C_yx|² = 𝔪c_x` ((5.11)). -/
private theorem ct_ward_col {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l) :
    ∑ y, ‖d.C y x‖ ^ 2 = d.m * d.mass x := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, -⟩ := hW
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdiag : (d.C x x).im = d.m * d.mass x := by
    have hGa : d.G x x = d.ν x := by
      rw [hG]
      exact (hν.2.1 x).symm
    have hsq : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have hCa : d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν x * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y x * d.y x = d.m * (d.h * d.y x ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have e := congrFun (congrFun hskew x) x
  simp only [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.mul_apply,
    smul_eq_mul] at e
  have hsum : ∑ y, star (d.C y x) * d.C y x = ((∑ y, ‖d.C y x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.star_def, Complex.conj_mul']
  rw [hsum] at e
  have e' := congrArg Complex.im e
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
    Complex.mul_re] at e'
  linarith

/-- `B₁ = diag(y^{−1/2})(G∘(S² − I))diag(y^{−1/2})` with `S = (I − βG∘G)⁻¹`, at data with `y > 0`,
`I − 𝒬` invertible and `G` symmetric ((13.21)). -/
private theorem ct_B_apply (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hdet : IsUnit (1 - d.Qd).det) (hsym : ∀ a b, d.G b a = d.G a b) (a b : Site l) :
    d.B a b * (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y b) : ℂ) =
      d.G a b * (physS d * physS d - 1) a b := by
  have hS1 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hSQ : d.S * d.Qd = d.S - 1 := by
    rw [mul_sub, mul_one] at hS1
    rw [← hS1]
    abel
  have hu : ∀ j, d.u j = d.Zdir j - d.ξ j := fun j => by
    rw [RespData.u, RespData.ξ, hSQ, sub_mulVec, one_mulVec]
    abel
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hconj : (1 - analyticQ d.G d.β) * (diagonal (fun a => (d.y a : ℂ)) * d.S *
      diagonal (fun a => ((d.y a : ℂ))⁻¹)) = 1 := by
    have e : (1 - analyticQ d.G d.β) * diagonal (fun a => (d.y a : ℂ)) =
        diagonal (fun a => (d.y a : ℂ)) * (1 - d.Qd) := by
      ext x z
      rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul]
      simp only [analyticQ, RespData.Qd, of_apply]
      by_cases hxz : x = z
      · subst hxz
        simp only [diagonal_apply_eq, div_self (hy x).ne', Complex.ofReal_one, mul_one]
        ring
      · simp only [diagonal_apply_ne _ hxz, zero_sub, neg_inj]
        push_cast
        field_simp [hyc x]
    calc (1 - analyticQ d.G d.β) * (diagonal (fun a => (d.y a : ℂ)) * d.S *
          diagonal (fun a => ((d.y a : ℂ))⁻¹))
        = diagonal (fun a => (d.y a : ℂ)) * ((1 - d.Qd) * d.S) *
            diagonal (fun a => ((d.y a : ℂ))⁻¹) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc _ (1 - d.Qd)]
      _ = 1 := by
          rw [RespData.S, mul_nonsing_inv _ hdet, Matrix.mul_one, diagonal_mul_diagonal]
          ext x z
          by_cases hxz : x = z
          · subst hxz
            simp [hyc x]
          · simp [diagonal_apply_ne _ hxz, one_apply_ne hxz]
  have hSph : physS d = diagonal (fun a => (d.y a : ℂ)) * d.S *
      diagonal (fun a => ((d.y a : ℂ))⁻¹) := inv_eq_right_inv hconj
  have hSent : ∀ x j, d.S x j = physS d x j * (d.y j : ℂ) / (d.y x : ℂ) := fun x j => by
    rw [hSph, mul_diagonal, diagonal_mul]
    field_simp [hyc x, hyc j]
  have hQsym : (1 - analyticQ d.G d.β)ᵀ = 1 - analyticQ d.G d.β := by
    ext x z
    rw [transpose_apply, Matrix.sub_apply, Matrix.sub_apply]
    simp only [analyticQ, of_apply, hsym x z]
    by_cases hxz : x = z
    · subst hxz
      rfl
    · rw [one_apply_ne hxz, one_apply_ne (Ne.symm hxz)]
  have hSsym : ∀ x z, physS d z x = physS d x z := fun x z => by
    have h := congrFun (congrFun (transpose_nonsing_inv (1 - analyticQ d.G d.β)) x) z
    rw [hQsym, transpose_apply] at h
    exact h
  set r : Site l → ℂ := fun j => ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) with hr
  have hmass : ∀ j, d.m * d.mass j = d.β * d.y j ^ 2 := fun j => by
    simp only [RespData.mass, RespData.h]
    field_simp
  have hr2 : ∀ j, (d.β : ℂ) * (d.y j : ℂ) ^ 2 * r j ^ 2 = 1 := fun j => by
    have hpos : 0 < d.m * d.mass j := by rw [hmass]; have := hy j; positivity
    have h : (1 / Real.sqrt (d.m * d.mass j)) ^ 2 = 1 / (d.β * d.y j ^ 2) := by
      rw [div_pow, Real.sq_sqrt hpos.le, hmass, one_pow]
    have hR : d.β * d.y j ^ 2 * (1 / Real.sqrt (d.m * d.mass j)) ^ 2 = 1 := by
      have := (hy j).ne'
      have := hβ.ne'
      rw [h]
      field_simp
    simp only [hr]
    exact_mod_cast hR
  have hξ : ∀ j x, d.ξ j x = d.S x j * r j := fun j x => by
    simp only [RespData.ξ, RespData.Zdir, mulVec, dotProduct, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hr]
  have hZ : ∀ j x, d.Zdir j x = (1 : Matrix (Site l) (Site l) ℂ) x j * r j := fun j x => by
    simp only [RespData.Zdir, Matrix.one_apply, hr, ite_mul, one_mul, zero_mul]
  have hB : d.B a b = d.C a b * ∑ j, (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) := by
    rw [RespData.B, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, hu j, Pi.sub_apply]
    ring
  have hj : ∀ j, (d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ) *
      (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) =
      physS d a j * physS d j b -
        (1 : Matrix (Site l) (Site l) ℂ) a j * (1 : Matrix (Site l) (Site l) ℂ) j b := fun j => by
    have h1 : (d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ) * (d.Zdir j a * d.Zdir j b) =
        (1 : Matrix (Site l) (Site l) ℂ) a j * (1 : Matrix (Site l) (Site l) ℂ) j b := by
      rw [hZ, hZ]
      by_cases haj : a = j
      · subst haj
        by_cases hba : b = a
        · subst hba
          simp only [one_apply_eq, one_mul, mul_one]
          linear_combination hr2 b
        · simp [one_apply_ne hba, one_apply_ne (Ne.symm hba)]
      · simp [one_apply_ne haj]
    have h2 : (d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ) * (d.ξ j a * d.ξ j b) =
        physS d a j * physS d j b := by
      rw [hξ, hξ, hSent a j, hSent b j, hSsym j b]
      field_simp [hyc a, hyc b]
      linear_combination physS d a j * physS d j b * hr2 j
    rw [mul_sub, h1, h2]
  have hsum : (d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ) *
      ∑ j, (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) = (physS d * physS d - 1) a b := by
    have e1 : (1 : Matrix (Site l) (Site l) ℂ) a b =
        ∑ j, (1 : Matrix (Site l) (Site l) ℂ) a j * (1 : Matrix (Site l) (Site l) ℂ) j b := by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    rw [Finset.mul_sum, Matrix.sub_apply, Matrix.mul_apply, e1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hj j
  have hsq : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [hB]
  simp only [RespData.C, of_apply]
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j, (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) := ⟨_, rfl⟩
  rw [← hT] at hsum ⊢
  linear_combination (d.G a b * d.β * T * (Real.sqrt (d.y b) : ℂ) * (Real.sqrt (d.y b) : ℂ)) *
    hsq a + (d.G a b * d.β * T * (d.y a : ℂ)) * hsq b + d.G a b * hsum

/-- The data of §13 at a root `ν` of (4.2) is a positive root of the pencil of `YH` at energy
`YE`: the hypotheses of (8.1)–(8.2) in the units of (11.1). -/
private theorem ct_cl_root {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    ((Y : ℂ) • respHam p.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam p.1) x z).im = 0) ∧
      0 < (clData E γ Y p ν).β ∧ 0 < (clData E γ Y p ν).m ∧
      IsPositiveRoot ((Y : ℂ) • respHam p.1) (Y * E) (clData E γ Y p ν).β
        (clData E γ Y p ν).ν ∧
      (clData E γ Y p ν).G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E)
        (clData E γ Y p ν).β (clData E γ Y p ν).ν)⁻¹ := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  set A := fieldPencil (respHam p.1) E (remVar γ p.2) ν with hA
  have hP : fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) (clData E γ Y p ν).β
      (clData E γ Y p ν).ν = (Y : ℂ) • A := by
    ext x z
    simp only [hA, fieldPencil, clData, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply, Matrix.one_apply]
    split_ifs
    · push_cast
      field_simp
    · push_cast
      ring
  have hmul : ((Y : ℂ) • A) * (((Y⁻¹ : ℝ) : ℂ) • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hroot.1, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hYc, one_smul]
  have hG : (clData E γ Y p ν).G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E)
      (clData E γ Y p ν).β (clData E γ Y p ν).ν)⁻¹ := by
    rw [hP, inv_eq_right_inv hmul]
    rfl
  refine ⟨(gen_herm p.1).smul (show IsSelfAdjoint (Y : ℂ) from Complex.conj_ofReal Y),
    fun x z => ?_, ?_, ?_, ⟨?_, fun x => ?_, fun x => ?_⟩, hG⟩
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, gen_real p.1 x z, mul_zero]
  · change 0 < Y ^ 2 * remVar γ p.2
    have : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
    positivity
  · change 0 < 1 / (γ * Y)
    positivity
  · rw [hP]
    exact Matrix.isUnit_det_of_right_inverse hmul
  · rw [← hG]
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • A⁻¹) x x
    rw [Matrix.smul_apply, smul_eq_mul, ← hroot.2.1 x]
    push_cast
    rw [div_eq_inv_mul]
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY

/-- The matrix `S` of (13.21) is the same for the data of §13 and for the branch data
(`βG∘G` is invariant under (11.1)). -/
private theorem ct_physS_eq (N E γ Y : ℝ) (hY : 0 < Y) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (p : (Site l → ℝ) × ℝ) : physS (branchCl E γ Y ν p) = physS (branchData N E γ ν p) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hQ : analyticQ (branchCl E γ Y ν p).G (branchCl E γ Y ν p).β =
      analyticQ (branchData N E γ ν p).G (branchData N E γ ν p).β := by
    ext a b
    simp only [analyticQ, branchCl, clData, branchData, of_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [physS, physS, hQ]

/-- `‖x‖_{2,c} = (∑|x|²)^{1/2}`. -/
private theorem ct_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- `‖[√w]B[√w]‖ ≤ 2‖B‖` for weights `0 ≤ w ≤ 2`. -/
private theorem ct_opNorm_scale (B : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw : ∀ a, w a ≤ 2) {t : ℝ} (hB : OpNormLe B t) :
    OpNormLe (of fun a b => B a b * (Real.sqrt (w a) : ℂ) * (Real.sqrt (w b) : ℂ)) (2 * t) := by
  intro f
  set g : Site l → ℂ := fun b => (Real.sqrt (w b) : ℂ) * f b with hg
  have happ : ∀ a, ((of fun a b => B a b * (Real.sqrt (w a) : ℂ) * (Real.sqrt (w b) : ℂ)) *ᵥ f) a =
      (Real.sqrt (w a) : ℂ) * (B *ᵥ g) a := fun a => by
    simp only [mulVec, dotProduct, of_apply, hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∀ a,
      ‖((of fun a b => B a b * (Real.sqrt (w a) : ℂ) * (Real.sqrt (w b) : ℂ)) *ᵥ f) a‖ ^ 2 ≤
        2 * ‖(B *ᵥ g) a‖ ^ 2 := fun a => by
    rw [happ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hw0 a)]
    exact mul_le_mul_of_nonneg_right (hw a) (sq_nonneg _)
  have h2 : ∑ b, ‖g b‖ ^ 2 ≤ 2 * ∑ b, ‖f b‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [hg]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw0 b)]
    exact mul_le_mul_of_nonneg_right (hw b) (sq_nonneg _)
  calc ∑ a, ‖((of fun a b => B a b * (Real.sqrt (w a) : ℂ) * (Real.sqrt (w b) : ℂ)) *ᵥ f) a‖ ^ 2
      ≤ ∑ a, 2 * ‖(B *ᵥ g) a‖ ^ 2 := Finset.sum_le_sum fun a _ => h1 a
    _ = 2 * ∑ a, ‖(B *ᵥ g) a‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 2 * (t ^ 2 * ∑ b, ‖g b‖ ^ 2) := by gcongr; exact hB g
    _ ≤ 2 * (t ^ 2 * (2 * ∑ b, ‖f b‖ ^ 2)) := by gcongr
    _ = (2 * t) ^ 2 * ∑ b, ‖f b‖ ^ 2 := by ring

/-- (13.21), the norm: at a `BranchState` with `ỹ ≤ 2Y`,
`‖𝒵₀‖ ≲ √ε`, `ε = J₀/K` of the data of §13. -/
theorem cl_physical_norm (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
      BranchState E γ Y a C₀ 𝔟 ν U p → (∀ x, (ν p x).im ≤ 2 * Y) →
      OpNormLe (physZ0 (branchData (1 / γ) E γ ν p) Y)
        (C * Real.sqrt ((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m)) := by
  obtain ⟨CW, hCW, hW⟩ := warm_inverse C₀ a hC₀ ha
  refine ⟨2 * CW, by positivity, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst hy2
  obtain ⟨hγ, hY, h𝔟, hbr, hp, hinv, hsize⟩ := hst
  obtain ⟨hH, hHr, hβ, hm, hν, hG⟩ := ct_cl_root (E := E) hγ hY p (ν p) (hbr.2.2 p hp)
  have hwi := (hW l ((Y : ℂ) • respHam p.1) (Y * E) 𝔟 (branchCl E γ Y ν p) hH hHr hβ hm h𝔟 hν
    hG hinv hsize).2.2.2.2.2.2
  have hcol : ∀ x, ∑ y, ‖((1 / 1 : ℝ) : ℂ) * (branchCl E γ Y ν p).C y x‖ ^ 2 ≤
      1 ^ 2 * ((branchCl E γ Y ν p).m * (branchCl E γ Y ν p).mass x) := fun x => by
    rw [div_one, Complex.ofReal_one, one_pow, one_mul]
    simp only [one_mul]
    exact (ct_ward_col hH (branchCl E γ Y ν p) hm hβ hν hG x).le
  have hBop : OpNormLe (branchCl E γ Y ν p).B
      (CW * Real.sqrt ((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m)) := by
    intro f
    have h := hwi (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl one_le_two hcol hcol f
    simp only [Complex.ofReal_one, one_mul, div_one, mul_one, ct_w2] at h
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at h2
    exact h2
  have hyd : ∀ x, 0 < (branchCl E γ Y ν p).y x := hν.2.2
  have hy2' : ∀ x, (branchCl E γ Y ν p).y x ≤ 2 := fun x => by
    change (ν p x / (Y : ℂ)).im ≤ 2
    rw [Complex.div_ofReal_im, div_le_iff₀ hY]
    linarith [hy2 x]
  have hsym : ∀ a b, (branchCl E γ Y ν p).G b a = (branchCl E γ Y ν p).G a b := fun a b => by
    change (clData E γ Y p (ν p)).G b a = (clData E γ Y p (ν p)).G a b
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 a b
  have hZ0 : physZ0 (branchData (1 / γ) E γ ν p) Y = of fun a b =>
      (branchCl E γ Y ν p).B a b * (Real.sqrt ((branchCl E γ Y ν p).y a) : ℂ) *
        (Real.sqrt ((branchCl E γ Y ν p).y b) : ℂ) := by
    ext a b
    rw [Matrix.of_apply, ct_B_apply (branchCl E γ Y ν p) hm hβ hyd hinv.1 hsym a b, physZ0,
      Matrix.smul_apply,
      hadamard_apply, ct_physS_eq (1 / γ) E γ Y hY ν p]
    change _ = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹) a b * _
    rw [Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    rfl
  rw [hZ0, mul_assoc]
  exact ct_opNorm_scale _ _ (fun a => (hyd a).le) hy2' hBop

/-- (13.21), `‖𝒵₀‖ ≲ √a_s/Y` in the window under the hypotheses of (13.20). -/
theorem cl_physical_bound (aE C₀ a : ℝ) (haE : 0 < aE) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    ∀ (𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (Z : Site l → ℝ) (s Lb : ℝ),
    BranchState E (1 / 𝔪) m.im a C₀ 𝔟 ν U (Z, s) →
    (∀ x, m.im / 2 ≤ (ν (Z, s) x).im ∧ (ν (Z, s) x).im ≤ 2 * m.im) → Lb ^ 4 ≤ m.im →
    (∀ x, muNorm l z.im 4 (wCol l z (branchData 𝔪 E (1 / 𝔪) ν (Z, s)).G x) ≤ Lb) →
    OpNormLe (physZ0 (branchData 𝔪 E (1 / 𝔪) ν (Z, s)) m.im)
      (C * Real.sqrt (Real.exp (-s)) / m.im) := by
  obtain ⟨CN, hCN, hN⟩ := cl_physical_norm C₀ a hC₀ ha
  obtain ⟨C2, 𝔪₁, hC2, h2⟩ := cl_smallFourth aE haE
  refine ⟨CN * Real.sqrt C2, 𝔪₁, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z 𝔟 ν U Z s Lb hst hy hLb hL
  have hY : 0 < m.im := hst.2.1
  have hsf := (h2 𝔪 h𝔪 l hl E hE m hm Z s (ν (Z, s)) Lb (fun x => (hy x).1) hLb hL).2
  have hn := hN l E (1 / 𝔪) m.im 𝔟 ν U (Z, s) hst (fun x => (hy x).2)
  have hJ : Real.sqrt ((branchCl E (1 / 𝔪) m.im ν (Z, s)).J 0 /
      (branchCl E (1 / 𝔪) m.im ν (Z, s)).m) ≤
      Real.sqrt C2 * Real.sqrt (Real.exp (-s)) / m.im := by
    calc Real.sqrt ((branchCl E (1 / 𝔪) m.im ν (Z, s)).J 0 /
          (branchCl E (1 / 𝔪) m.im ν (Z, s)).m)
        ≤ Real.sqrt (C2 * Real.exp (-s) / m.im ^ 2) := Real.sqrt_le_sqrt hsf
      _ = Real.sqrt C2 * Real.sqrt (Real.exp (-s)) / m.im := by
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hY.le, Real.sqrt_mul hC2.le]
  have hle : CN * Real.sqrt ((branchCl E (1 / 𝔪) m.im ν (Z, s)).J 0 /
      (branchCl E (1 / 𝔪) m.im ν (Z, s)).m) ≤
      CN * Real.sqrt C2 * Real.sqrt (Real.exp (-s)) / m.im := by
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hJ hCN.le
  intro f
  calc ∑ x, ‖(physZ0 (branchData 𝔪 E (1 / 𝔪) ν (Z, s)) m.im *ᵥ f) x‖ ^ 2
      = ∑ x, ‖(physZ0 (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) ν (Z, s)) m.im *ᵥ f) x‖ ^ 2 := rfl
    _ ≤ (CN * Real.sqrt ((branchCl E (1 / 𝔪) m.im ν (Z, s)).J 0 /
          (branchCl E (1 / 𝔪) m.im ν (Z, s)).m)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := hn f
    _ ≤ (CN * Real.sqrt C2 * Real.sqrt (Real.exp (-s)) / m.im) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
        gcongr

end Anderson2D.Evol
