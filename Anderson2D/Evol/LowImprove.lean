module

public import Anderson2D.Evol.LowDecay
public import Anderson2D.Evol.LowImproveSteps

/-!
# The improvement of the non-column tests of §13.8

In the window and the low ratio, with `T₀ = Y^δ` for small `δ` and the cap `L₁ ≥ 1`, the scalar
and comparison tests of §13.8 hold with room at every node before `τ₂` and a stopping index,
outside a small probability.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The arithmetic of §13.8 -/

/-- The field closes (§13.8): for large `Y` and `0 ≤ w ≤ 1/Y`,
`2Y(2Y^{−.45} + (3/2)Y^{−.3}/16 + 2w) ≤ Y^{.8}/2`. -/
private theorem li_nuArith : ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ w : ℝ, 0 ≤ w →
    w ≤ 1 / Y →
    2 * Y * (2 * Y ^ (-(0.45 : ℝ)) + 3 / 2 * (Y ^ (-0.3 : ℝ) / 16) + 2 * w) ≤
      Y ^ (0.8 : ℝ) / 2 := by
  obtain ⟨Y₀, hY₀, h⟩ := typicalImproveSteps_eventually (show (0.7 : ℝ) < 0.8 by norm_num) 20
  refine ⟨Y₀, hY₀, fun Y hY w hw0 hw => ?_⟩
  have hY1 : 1 ≤ Y := hY₀.trans hY
  have hY0 : 0 < Y := by linarith
  have h1 : Y ^ (-(0.45 : ℝ)) ≤ Y ^ (-0.3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have h2 : w ≤ Y ^ (-0.3 : ℝ) := by
    refine hw.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have h3 : Y * Y ^ (-0.3 : ℝ) = Y ^ (0.7 : ℝ) := by
    rw [← Real.rpow_one_add' hY0.le (by norm_num)]; norm_num
  have h4 := h Y hY
  have h5 : 2 * Y ^ (-(0.45 : ℝ)) + 3 / 2 * (Y ^ (-0.3 : ℝ) / 16) + 2 * w ≤
      5 * Y ^ (-0.3 : ℝ) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * Y)
  have e : 2 * Y * (5 * Y ^ (-0.3 : ℝ)) = 10 * (Y * Y ^ (-0.3 : ℝ)) := by ring
  rw [e, h3] at h6
  linarith

set_option maxHeartbeats 1000000 in
/-- `Z'` closes (§13.8, (13.23) with Grönwall): for large `Y`, with `L = log Y`,
`Z_b = Y^{−1/2}L⁶`, `r = Y^{−1/2}L⁴/16` and `x = Y^{−.2} ≤ 1/3`, if `0 ≤ s ≤ 3L`,
`0 ≤ Z₀ ≤ C_h/Y`, `0 ≤ S ≤ C(√Z_b(Y^{−.45} + 6/Y) + 3/Y²)` and `0 ≤ w ≤ 1/Y`, then
`3r/2 + (Z₀ + 9rs/2 + S + 2w)e^{3xs} ≤ Z_b/2`. -/
private theorem li_zArith (Ch Cn : ℝ) (hCh : 0 ≤ Ch) (hCn : 0 ≤ Cn) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → Y ^ (-(0.2 : ℝ)) ≤ 1 / 3 ∧
    ∀ s Z₀ Sd w : ℝ, 0 ≤ s → s ≤ 3 * Real.log Y → 0 ≤ Z₀ → Z₀ ≤ Ch / Y → 0 ≤ Sd →
    Sd ≤ Cn * (Real.sqrt (Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 6) * (Y ^ (-(0.45 : ℝ)) + 6 / Y) +
      3 / Y ^ 2) → 0 ≤ w → w ≤ 1 / Y →
    3 / 2 * (Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 4 / 16) +
      (Z₀ + 9 / 2 * (Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 4 / 16) * s + Sd + 2 * w) *
        Real.exp (3 * Y ^ (-(0.2 : ℝ)) * s) ≤ Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 6 / 2 := by
  obtain ⟨Y₁, hY₁1, hY₁⟩ := lowImproveSteps_eventually (show (-(0.2 : ℝ)) < 0 by norm_num) 18 1
  obtain ⟨Y₂, -, hY₂⟩ := typicalImproveSteps_eventually (show (-1 : ℝ) < -(1 / 2) by norm_num)
    (32 * Ch + 64)
  obtain ⟨Y₃, -, hY₃⟩ := typicalImproveSteps_eventually
    (show (-(0.7 : ℝ)) < -(1 / 2) by norm_num) (320 * Cn)
  refine ⟨max (max Y₁ Y₂) (max Y₃ (Real.exp 27)),
    le_trans hY₁1 (le_trans (le_max_left _ _) (le_max_left _ _)), fun Y hY => ?_⟩
  have hYY₁ : Y₁ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hYY₂ : Y₂ ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hYY₃ : Y₃ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hYe : Real.exp 27 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  have hY1 : 1 ≤ Y := hY₁1.trans hYY₁
  have hY0 : 0 < Y := by linarith
  have hL27 : 27 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 27) hYe
    rwa [Real.log_exp] at this
  set L := Real.log Y with hL
  have hL0 : 0 ≤ L := by linarith
  have hx := hY₁ Y hYY₁
  rw [Real.rpow_zero, pow_one] at hx
  have hx0 : 0 ≤ Y ^ (-(0.2 : ℝ)) := Real.rpow_nonneg hY0.le _
  have hx3 : Y ^ (-(0.2 : ℝ)) ≤ 1 / 3 := by nlinarith
  refine ⟨hx3, fun s Z₀ Sd w hs0 hs3 hZ0 hZ hSd0 hSd hw0 hw => ?_⟩
  set P := Y ^ (-(1 / 2 : ℝ)) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hY0 _
  have hinvY : 1 / Y = Y ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  -- the Grönwall factor
  have hexp : Real.exp (3 * Y ^ (-(0.2 : ℝ)) * s) ≤ 2 := by
    refine typicalImproveSteps_expHalf ?_
    have h1 : 3 * Y ^ (-(0.2 : ℝ)) * s ≤ 3 * Y ^ (-(0.2 : ℝ)) * (3 * L) :=
      mul_le_mul_of_nonneg_left hs3 (by positivity)
    nlinarith
  -- the five terms
  have hL4 : 0 ≤ P * L ^ 4 := by positivity
  have hL6 : L ^ 6 = L ^ 4 * L ^ 2 := by ring
  have hL5 : L ^ 6 = L ^ 5 * L := by ring
  have hL61 : 1 ≤ L ^ 6 := one_le_pow₀ (by linarith)
  have t1 : 3 / 2 * (P * L ^ 4 / 16) ≤ P * L ^ 6 / 32 := by
    have : 3 * (P * L ^ 4) ≤ (P * L ^ 4) * L ^ 2 := by
      have : (3 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith
    rw [hL6]
    nlinarith
  have hb2 := hY₂ Y hYY₂
  rw [← hP] at hb2
  have hYm : Y ^ (-1 : ℝ) ≥ 0 := Real.rpow_nonneg hY0.le _
  have t2 : Z₀ ≤ P * L ^ 6 / 32 := by
    refine hZ.trans ?_
    rw [div_eq_mul_one_div, hinvY]
    have h1 : 32 * (Ch * Y ^ (-1 : ℝ)) ≤ P := by nlinarith
    have h2 : P ≤ P * L ^ 6 := le_mul_of_one_le_right hP0.le hL61
    linarith
  have t3 : 9 / 2 * (P * L ^ 4 / 16) * s ≤ P * L ^ 6 / 32 := by
    have h1 : 9 / 2 * (P * L ^ 4 / 16) * s ≤ 9 / 2 * (P * L ^ 4 / 16) * (3 * L) :=
      mul_le_mul_of_nonneg_left hs3 (by positivity)
    have h2 : 27 * (P * L ^ 5) ≤ P * L ^ 5 * L := by
      have : 0 ≤ P * L ^ 5 := by positivity
      nlinarith
    rw [hL5]
    have e : 9 / 2 * (P * L ^ 4 / 16) * (3 * L) = 27 / 32 * (P * L ^ 5) := by ring
    nlinarith
  have t4 : 2 * w ≤ P * L ^ 6 / 32 := by
    have h0 : w ≤ Y ^ (-1 : ℝ) := hinvY ▸ hw
    have h1 : 64 * Y ^ (-1 : ℝ) ≤ P := by nlinarith
    have h2 : P ≤ P * L ^ 6 := le_mul_of_one_le_right hP0.le hL61
    linarith
  have t5 : Sd ≤ P * L ^ 6 / 32 := by
    refine hSd.trans ?_
    set a := Y ^ (-(1 / 4 : ℝ)) with ha
    have ha0 : 0 ≤ a := Real.rpow_nonneg hY0.le _
    have ha2 : a ^ 2 = P := by
      rw [ha, hP, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have hsq : Real.sqrt (P * L ^ 6) = a * L ^ 3 := by
      rw [← ha2, show a ^ 2 * L ^ 6 = (a * L ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hsq]
    have e1 : a * Y ^ (-(0.45 : ℝ)) = Y ^ (-(0.7 : ℝ)) := by
      rw [ha, ← Real.rpow_add hY0]; norm_num
    have e2 : a * (6 / Y) ≤ 6 * Y ^ (-(0.7 : ℝ)) := by
      rw [div_eq_mul_one_div, hinvY]
      have : a * Y ^ (-1 : ℝ) = Y ^ (-(1.25 : ℝ)) := by
        rw [ha, ← Real.rpow_add hY0]; norm_num
      have h1 : Y ^ (-(1.25 : ℝ)) ≤ Y ^ (-(0.7 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      rw [show a * (6 * Y ^ (-1 : ℝ)) = 6 * (a * Y ^ (-1 : ℝ)) by ring, this]
      linarith
    have e3 : 3 / Y ^ 2 ≤ 3 * Y ^ (-(0.7 : ℝ)) := by
      have : 3 / Y ^ 2 = 3 * Y ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hY0.le, div_eq_mul_inv]; norm_cast
      rw [this]
      have h1 : Y ^ (-(2 : ℝ)) ≤ Y ^ (-(0.7 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      linarith
    have hL31 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    have hY7 : 0 ≤ Y ^ (-(0.7 : ℝ)) := Real.rpow_nonneg hY0.le _
    have hb3 := hY₃ Y hYY₃
    rw [← hP] at hb3
    have h1 : a * L ^ 3 * (Y ^ (-(0.45 : ℝ)) + 6 / Y) ≤ 7 * Y ^ (-(0.7 : ℝ)) * L ^ 3 := by
      have : a * L ^ 3 * (Y ^ (-(0.45 : ℝ)) + 6 / Y) =
          L ^ 3 * (a * Y ^ (-(0.45 : ℝ)) + a * (6 / Y)) := by ring
      rw [this, e1]
      nlinarith
    have h2 : 3 / Y ^ 2 ≤ 3 * Y ^ (-(0.7 : ℝ)) * L ^ 3 := by nlinarith
    have h3 : Cn * (a * L ^ 3 * (Y ^ (-(0.45 : ℝ)) + 6 / Y) + 3 / Y ^ 2) ≤
        10 * Cn * Y ^ (-(0.7 : ℝ)) * L ^ 3 := by
      have := add_le_add h1 h2
      have := mul_le_mul_of_nonneg_left this hCn
      nlinarith
    have h4 : 10 * Cn * Y ^ (-(0.7 : ℝ)) * L ^ 3 ≤ P * L ^ 3 / 32 := by
      have := mul_le_mul_of_nonneg_right hb3 (by positivity : (0 : ℝ) ≤ L ^ 3)
      nlinarith
    have h5 : P * L ^ 3 ≤ P * L ^ 6 := by
      have : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_left this hP0.le
    linarith
  have hin0 : 0 ≤ Z₀ + 9 / 2 * (P * L ^ 4 / 16) * s + Sd + 2 * w := by positivity
  have hfin := mul_le_mul_of_nonneg_left hexp hin0
  nlinarith

/-- The tail of the martingale parts of `Z'` (§13.8, (13.19)): for large `Y`, with `L = log Y`,
`r = Y^{−1/2}L⁴/16` and `S = C Y^{−1/2}L⁶ Y^{−3/2} K`, if `log 𝔪 ≤ Y/c` and `0 ≤ V ≤ 𝔪^{2C_L}`,
then `2V exp(−r²/(2S)) ≤ 𝔪^{−D}`. -/
private theorem li_zTail {C K CL D c : ℝ} (hC : 0 < C) (hK : 0 < K) (hCL : 0 ≤ CL) (hD : 0 ≤ D)
    (hc : 0 < c) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → Real.log 𝔪 ≤ Y / c →
    ∀ V : ℝ, 0 ≤ V → V ≤ 𝔪 ^ (2 * CL) →
    2 * V * Real.exp (-(Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 4 / 16) ^ 2 /
      (2 * (C * (Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 6) * Y ^ (-(3 / 2 : ℝ)) * K))) ≤
      𝔪 ^ (-D) := by
  obtain ⟨Y₀, hY₀, h⟩ := lowImproveSteps_logTail (K := 512 * (C * K)) (B := 2) (A := 2 * CL)
    (D := D) (by positivity) (by norm_num) (by positivity) hD hc
  refine ⟨max Y₀ 2, le_max_right _ _, fun Y hY 𝔪 h𝔪 hlog V hV0 hV => ?_⟩
  have hY2 : 2 ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < Real.log Y := Real.log_pos (by linarith)
  have hP : (Y ^ (-(1 / 2 : ℝ))) ^ 2 = Y⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_neg_one]; norm_num
  have hQ : Y ^ (-(1 / 2 : ℝ)) * Y ^ (-(3 / 2 : ℝ)) = (Y ^ 2)⁻¹ := by
    rw [← Real.rpow_add hY0, ← Real.rpow_natCast, ← Real.rpow_neg hY0.le]; norm_num
  have e : -(Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 4 / 16) ^ 2 /
      (2 * (C * (Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 6) * Y ^ (-(3 / 2 : ℝ)) * K)) =
      -(Y * Real.log Y ^ 2 / (512 * (C * K))) := by
    have e1 : (Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 4 / 16) ^ 2 =
        Y⁻¹ * Real.log Y ^ 8 / 256 := by
      rw [div_pow, mul_pow, hP]; ring
    have e2 : 2 * (C * (Y ^ (-(1 / 2 : ℝ)) * Real.log Y ^ 6) * Y ^ (-(3 / 2 : ℝ)) * K) =
        2 * C * K * Real.log Y ^ 6 * (Y ^ 2)⁻¹ := by
      rw [← hQ]; ring
    rw [e1, e2]
    field_simp
    ring
  rw [e]
  have h1 := h Y (le_trans (le_max_left _ _) hY) 𝔪 h𝔪 hlog
  have h2 : 2 * V ≤ 2 * 𝔪 ^ (2 * CL) := by linarith
  have h3 := Real.exp_pos (-(Y * Real.log Y ^ 2 / (512 * (C * K))))
  nlinarith

/-- The sup norm is nonnegative. -/
private theorem li_supNorm_nonneg (v : Site l → ℂ) : 0 ≤ supNorm v :=
  le_trans (norm_nonneg _)
    (le_ciSup (f := fun x => ‖v x‖) (Set.finite_range _).bddAbove (Classical.arbitrary _))

/-! ### The pathwise improvement -/

set_option maxHeartbeats 1000000 in
/-- Pathwise improvement of the non-column tests of §13.8: at a node `k ≤ min(σ, n)` of a stop
`σ ≤ τ₂`, with `T₀ = Y^δ`, `0 < δ ≤ .65`, where nodes `0` and `k` are good, with the steps
inside the ball, small cubes of the steps, martingale and chaos sums of `ν̃/Y` stopped at `σ`
below `Y^{−.3}/16`, and those of `Z'` below `Y^{−1/2}(log Y)⁴/16`, the node satisfies
`lowImproved`. -/
private theorem li_pathwise (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ L₁ : ℝ, 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ Cb Ab 𝔪₁ : ℝ, 1 ≤ Cb ∧ 0 ≤ Ab ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    |E| / (E + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * Ab + 6)) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 0.65 →
    ∀ (σ : GridSpace (Site l) n Ωs → ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ),
    σ ω ≤ secondStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g L₁ (m.im ^ δ) ω →
    k ≤ min (σ ω) n →
    comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0 →
    comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k →
    (∀ j : Fin n, ‖gridX g (1 / 𝔪) ((j : ℕ) + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (g.time j.succ - g.time j.castSucc) < 1 / Cb * ((l : ℝ) ^ 2) ^ (-Ab)) →
    ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 <
      ((l : ℝ) ^ 2) ^ (-Ab - 1) / Cb →
    (∀ c : Site l × Bool, |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g σ c j ω y *
        drawAt ω j y| < m.im ^ (-0.3 : ℝ) / 16) →
    (∀ c : Site l × Bool, |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g σ c j ω *ᵥ
        drawAt ω j) -
        (typicalImproveSteps_nuQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g σ c j ω).trace)| <
      m.im ^ (-0.3 : ℝ) / 16) →
    (∀ i, ∀ k' ≤ k, |∑ j ∈ Finset.range k', Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g σ i j ω y *
        drawAt ω j y| < m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16) →
    (∀ i, ∀ k' ≤ k, |∑ j ∈ Finset.range k', g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g σ i j ω *ᵥ
        drawAt ω j) -
        (typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g σ i j ω).trace)| <
      m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16) →
    lowImproved E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k := by
  intro CL CT aρ L₁ hCL hCT haρ hL₁
  obtain ⟨Ce, hCe, henv⟩ := low_envelope aE cg Cg haE hcg hCg
  obtain ⟨_, 𝔪e, -, henv'⟩ := henv CL CT aρ L₁ hCL hCT haρ hL₁
  obtain ⟨Cd, 𝔪d, hCd, hdec⟩ := cl_decay aE cg Cg haE hcg hCg CL CT aρ L₁ hCL hCT haρ hL₁
  obtain ⟨Cn, 𝔪nd, hCn, hnd⟩ := lowImproveSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cb₁, Ab₁, 𝔪n, hCb₁, hAb₁, hnu⟩ :=
    lowImproveSteps_nuPath aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cb₂, Ab₂, 𝔪z, hCb₂, hAb₂, hzp⟩ :=
    lowImproveSteps_zPath aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Ai, 𝔪i, hAi, hints⟩ :=
    lowImproveSteps_intsPath aE cg Cg CL CT aρ Ce Cd haE hcg hCL hCT haρ hCe.le hCd.le
  obtain ⟨Ch, 𝔪h, hCh, hnode0⟩ := typicalImproveSteps_node0 aE haE
  obtain ⟨Yn, -, hYn⟩ := li_nuArith
  obtain ⟨Yz, -, hYz⟩ := li_zArith Ch Cn hCh.le hCn.le
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE (max (max Yn Yz) (L₁ ^ 4))
  refine ⟨max Cb₁ Cb₂, max (max Ab₁ Ab₂) Ai,
    max (max (max 𝔪e 𝔪d) (max 𝔪nd 𝔪n)) (max (max 𝔪z 𝔪i) (max 𝔪h 𝔪y)),
    le_trans hCb₁ (le_max_left _ _), le_trans hAb₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hlow n Ωs _ g hT hmesh δ hδ hδ65 σ ω k hστ hk hgood0
    hgoodk hball hcube hnm hnc hzm hzc
  have hL : max (max 𝔪e 𝔪d) (max 𝔪nd 𝔪n) ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have hR : max (max 𝔪z 𝔪i) (max 𝔪h 𝔪y) ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h𝔪nd : 𝔪nd ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have h𝔪z : 𝔪z ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have h𝔪i : 𝔪i ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have h𝔪h : 𝔪h ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have h𝔪2 : 2 ≤ 𝔪 := h𝔪y2.trans h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, hYlog, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hYYn : Yn ≤ m.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYY
  have hYYz : Yz ≤ m.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYY
  have hL4Y : L₁ ^ 4 ≤ m.im := le_trans (le_max_right _ _) hYY
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hY𝔪 : m.im ≤ 𝔪 := hYlog.trans ((Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith))
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ 𝔪 ^ 4 := by
      have : (1 : ℝ) ≤ 𝔪 ^ 3 := one_le_pow₀ (by linarith)
      nlinarith [pow_succ 𝔪 3]
    have h2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    linarith
  have hVinv : ((l : ℝ) ^ 2)⁻¹ ≤ 1 / m.im := by
    rw [one_div]; exact inv_anti₀ hY0 (hY𝔪.trans h𝔪V)
  have hVinv0 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
  have hm1 : g.mesh ≤ 1 := hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by
    have : 0 ≤ max (max Ab₁ Ab₂) Ai := le_trans hAb₁ (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith))
  have hAb₁' : Ab₁ ≤ max (max Ab₁ Ab₂) Ai := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAb₂' : Ab₂ ≤ max (max Ab₁ Ab₂) Ai := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAi' : Ai ≤ max (max Ab₁ Ab₂) Ai := le_max_right _ _
  have hCb0 : ∀ {C : ℝ}, 1 ≤ C → (0 : ℝ) < C := fun h => by linarith
  have hT₀1 : 1 ≤ m.im ^ δ := Real.one_le_rpow hY1 hδ.le
  -- the prefix of `τ₂`
  obtain ⟨hτN, htests, hintsP⟩ := lowStop_prefix E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g L₁
    (m.im ^ δ) (m.im ^ (3 : ℝ)) (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6)
    (m.im ^ (-(0.45 : ℝ))) (m.im ^ (-(1.3 : ℝ))) ω
  have hkτ₂ : k ≤ lowStop E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g L₁ (m.im ^ δ) (m.im ^ (3 : ℝ))
      (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ)))
      (m.im ^ (-(1.3 : ℝ))) ω := le_trans (le_trans hk (min_le_left _ _)) hστ
  have hkn : k ≤ n := le_trans hk (min_le_right _ _)
  have hints_k : (comparisonInts E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).1 ≤
      m.im ^ (-(0.45 : ℝ)) :=
    (hintsP (by positivity) (by positivity) k (le_min hkτ₂ hkn)).1
  have hs3 : ∀ j ≤ k, gridTime g j ≤ 3 * Real.log m.im := fun j hj =>
    lowImproveSteps_nodeY3 g hY1 (le_trans hj (le_trans hkτ₂ hτN))
  have hsT : ∀ j, gridTime g j ≤ CT * Real.log 𝔪 := fun j =>
    (typicalImproveSteps_time g j).2.1.trans hT
  have htj : ∀ j < k, lowTests E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g L₁ (m.im ^ δ)
      (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω j :=
    fun j hj => htests j (lt_of_lt_of_le hj hkτ₂)
  have h0 := (hnode0 𝔪 h𝔪h l hl E hE m hm (((l : ℝ) ^ 2) ^ (-aρ)) (by positivity) g ω
    hgood0.1)
  -- the two sums of (13.7)
  have hI := hints 𝔪 h𝔪i l hl hlC E hE m hm hgap n Ωs g hT
    (typicalImproveSteps_meshMono hV1 hAi' hmesh) _ rfl ω k hgoodk (fun j hj =>
      ⟨(htj j hj).1.1, (henv' 𝔪 h𝔪e l hl hlC E hE m hm hgap hlow n Ωs g ω δ j hδ.le hδ65
        (hsT j) (hs3 j hj.le) (htj j hj)).1,
        hdec 𝔪 h𝔪d l hl hlC E hE m hm hgap hlow n Ωs g ω (m.im ^ δ) j hT₀1 (hsT j) (htj j hj)⟩)
  -- the field
  have hν := (hnu 𝔪 h𝔪n l hl hlC E hE m hm hgap n Ωs g hT
    (typicalImproveSteps_meshMono hV1 hAb₁' hmesh) σ ω k (m.im ^ (-(0.45 : ℝ)))
    (m.im ^ (-0.3 : ℝ) / 16) hk (fun j hj => (htj j hj).1.1) hints_k h0.1
    (fun j => typicalImproveSteps_ballMono hV1 (hCb0 hCb₁) (le_max_left _ _) hAb₁' (hball j))
    (typicalImproveSteps_cubeMono hV1 (hCb0 hCb₁) (le_max_left _ _) hAb₁' hcube) hnm hnc).trans
    (hYn m.im hYYn _ hVinv0 hVinv)
  -- `Z'`
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j, D j = Cn * (Real.sqrt (m.im ^ (-(1 / 2 : ℝ)) *
      Real.log m.im ^ 6) * (supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v +
          Real.sqrt (Real.exp (-gridTime g j)) / m.im) + Real.exp (-gridTime g j) / m.im ^ 2) :=
    ⟨_, fun _ => rfl⟩
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    rw [hD]
    have := li_supNorm_nonneg (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v
    positivity
  have hx := (hYz m.im hYYz).1
  have hx0 : 0 ≤ m.im ^ (-(0.2 : ℝ)) := Real.rpow_nonneg hY0.le _
  have hYx : m.im ^ (0.8 : ℝ) = m.im * m.im ^ (-(0.2 : ℝ)) := by
    rw [← Real.rpow_one_add' hY0.le (by norm_num)]; norm_num
  have hZ := hzp 𝔪 h𝔪z l hl hlC E hE m hm hgap n Ωs g hT
    (typicalImproveSteps_meshMono hV1 hAb₂' hmesh) _ rfl σ ω k (m.im ^ (-(0.2 : ℝ)))
    (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16) (Ch / m.im) D hk hx0 hx (by positivity) hD0
    (fun j hj => by
      refine ⟨(htj j hj).1.1, ?_, fun i => ?_⟩
      · rw [← hYx]; exact (htj j hj).2.1
      · rw [hD]
        obtain ⟨hl1, hh1, hu1⟩ := lowImproveSteps_lowBarOne hL₁ hT₀1 (gridTime g j)
        exact (hnd 𝔪 h𝔪nd l hl hlC E hE m hm hgap hlow n Ωs g hT
          (lowBar L₁ (m.im ^ δ) barL (gridTime g j)) (lowBar L₁ (m.im ^ δ) barH (gridTime g j))
          (lowBar L₁ (m.im ^ δ) barU (gridTime g j)) (m.im ^ (0.8 : ℝ))
          (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) hl1 hh1 hu1
          (lowImproveSteps_bar4 hY1 hL4Y hδ65 (hs3 j hj.le)) ω j (htj j hj)).1 i)
    h0.2
    (fun j => typicalImproveSteps_ballMono hV1 (hCb0 hCb₂) (le_max_right _ _) hAb₂' (hball j))
    (typicalImproveSteps_cubeMono hV1 (hCb0 hCb₂) (le_max_right _ _) hAb₂' hcube) hzm hzc
  have hSum0 : 0 ≤ ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * D j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (typicalImproveSteps_time g j).2.2.1 (hD0 j)
  have hSum : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * D j ≤
      Cn * (Real.sqrt (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) *
        (m.im ^ (-(0.45 : ℝ)) + 6 / m.im) + 3 / m.im ^ 2) := by
    set Q := Real.sqrt (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) with hQ
    have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
    have hv : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
        supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v ≤
        m.im ^ (-(0.45 : ℝ)) := by
      refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.sqrt_nonneg
          ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m)))
        (typicalImproveSteps_time g j).2.2.1) ?_
      exact hints_k
    have hs1 := typicalImproveSteps_expSum g hm1 k (fun j => Real.sqrt (Real.exp (-gridTime g j)))
      (c₁ := 1) (c₂ := 0) (c₃ := 0) zero_le_one le_rfl le_rfl (fun j _ => by simp)
    have hs2 := typicalImproveSteps_expSum g hm1 k (fun j => Real.exp (-gridTime g j))
      (c₁ := 0) (c₂ := 1) (c₃ := 0) le_rfl zero_le_one le_rfl (fun j _ => by simp)
    have e : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * D j =
        Cn * Q * (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v) +
        Cn * Q / m.im * (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          Real.sqrt (Real.exp (-gridTime g j))) +
        Cn / m.im ^ 2 * (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-gridTime g j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hD]; ring
    rw [e]
    have hCQ : 0 ≤ Cn * Q := mul_nonneg hCn.le hQ0
    have r1 := mul_le_mul_of_nonneg_left hv hCQ
    have r2 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ Cn * Q / m.im)
    have r3 := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ Cn / m.im ^ 2)
    have e2 : Cn * (Q * (m.im ^ (-(0.45 : ℝ)) + 6 / m.im) + 3 / m.im ^ 2) =
        Cn * Q * m.im ^ (-(0.45 : ℝ)) + Cn * Q / m.im * (6 * 1 + 3 * 0 + 5 * 0) +
          Cn / m.im ^ 2 * (6 * 0 + 3 * 1 + 5 * 0) := by
      field_simp
      ring
    rw [e2]
    linarith
  have hZk := fun i => (hZ i).trans ((hYz m.im hYYz).2 (gridTime g k) (Ch / m.im) _ _
    (typicalImproveSteps_time g k).1 (hs3 k le_rfl) (by positivity) le_rfl hSum0 hSum hVinv0 hVinv)
  exact ⟨hgoodk, hν, hZk, hI.1, hI.2⟩

/-! ### The bad events -/

set_option maxHeartbeats 1000000 in
/-- The improvement of the scalar and comparison tests of §13.8, as in `low_improve`: the claim
after (13.7) up to `τ' = min(τ, τ₂)` at tolerances `Y^{−.45}`, `Y^{−1.3}`, the steps in the
ball, and the site maxima of the martingale and chaos parts of `ν̃` and `Z'`, each outside
probability `𝔪^{−D_*−1}`, give `lowImproved` at every node `k ≤ min(τ', n)`. -/
private theorem li_main (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ L₁ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω | ∃ k : ℕ,
      k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        ¬ lowImproved E 𝔪 cg ρ m g ω k} ≤ 𝔪 ^ (-DS) := by
  intro CL DS CT aρ L₁ hCL hDS hCT0 hCT haρ hL₁
  obtain ⟨Ca, -, hcl⟩ := cl_comparison aE cg Cg haE hcg hCg
  obtain ⟨Cs, δcl, Agcl, 𝔪cl, hCs, hδcl, hclc⟩ :=
    hcl CL (DS + 1) CT aρ hCL (by linarith) hCT0 hCT haρ
  obtain ⟨Cb, Ab, 𝔪p, hCb, hAb, hpath⟩ := li_pathwise aE cg Cg haE hcg hCg CL CT aρ L₁ hCL hCT
    haρ hL₁
  obtain ⟨Agb, 𝔪b, -, hballp⟩ := typicalImproveSteps_ballProb Cb Ab DS hCb hAb hDS
  obtain ⟨Ce, hCe, henv⟩ := low_envelope aE cg Cg haE hcg hCg
  obtain ⟨_, 𝔪e, -, henv'⟩ := henv CL CT aρ L₁ hCL hCT haρ hL₁
  obtain ⟨Cn, 𝔪nd, hCn, hnd⟩ := lowImproveSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪nm, hnm⟩ :=
    lowImproveSteps_nuMartProb aE cg Cg CL CT aρ DS Ce haE hcg hCL hCT haρ hDS hCe
  obtain ⟨Anc, 𝔪nc, -, hnc⟩ :=
    typicalImproveSteps_nuChaosProb aE cg Cg CL CT aρ DS haE hcg hCL hCT haρ hDS
  obtain ⟨𝔪zm, hzm⟩ := lowImproveSteps_zMartProb aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Azc, 𝔪zc, -, hzc⟩ :=
    lowImproveSteps_zChaosProb aE cg Cg CL CT aρ DS haE hcg hCL hCT haρ hDS
  obtain ⟨𝔪st, hstop⟩ := lowStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨1 / 100, max (max Agcl (2 * Ab + 6)) (max Agb (max Anc Azc)), by norm_num, ?_⟩
  intro δ hδ hδ1
  set cY : ℝ := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := by
    have := lt_min haE one_pos
    positivity
  set t₀ : ℝ := min δcl (min 1 cg / (8 * Cs)) with ht₀
  have ht₀0 : 0 < t₀ := lt_min hδcl (by have := lt_min one_pos hcg; positivity)
  have hK₁ : 0 < 6 + 5 * L₁ ^ (2 / 3 : ℝ) := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ L₁) (2 / 3 : ℝ)
    linarith
  obtain ⟨Yt, hYt2, hYt⟩ := li_zTail (C := Cn) (K := 6 + 5 * L₁ ^ (2 / 3 : ℝ)) (CL := CL)
    (D := DS + 1) hCn hK₁ (by linarith) (by linarith) hcY0
  obtain ⟨Y₁, -, hY₁⟩ := typicalImproveSteps_eventually (show (-(0.45 : ℝ)) < 0 by norm_num)
    (2 / t₀)
  obtain ⟨Y₂, -, hY₂⟩ := typicalImproveSteps_eventually (show (-0.3 : ℝ) < 0 by norm_num)
    (8 / (t₀ ^ 2 * cY))
  obtain ⟨M₁, -, hM₁⟩ := typicalImproveSteps_eventuallyLog
    (show (-(1 / 3) : ℝ) < -(1 / 6) by norm_num) 1
  obtain ⟨M₂, -, hM₂⟩ := typicalImproveSteps_eventually (show (-(1 / 6) : ℝ) < 0 by norm_num)
    (8 / t₀ ^ 2)
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE
    (max (max Y₁ Y₂) (max Yt (max (L₁ ^ 4) (Real.exp 1))))
  refine ⟨max (max (max 𝔪cl 𝔪p) (max 𝔪b 𝔪nm)) (max (max 𝔪nc 𝔪zm)
    (max (max 𝔪zc 𝔪st) (max (max M₁ M₂) (max 𝔪y (max 7 (max 𝔪e 𝔪nd)))))), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ τ hτ
  have hA : max (max 𝔪cl 𝔪p) (max 𝔪b 𝔪nm) ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have hB : max (max 𝔪nc 𝔪zm) (max (max 𝔪zc 𝔪st) (max (max M₁ M₂)
      (max 𝔪y (max 7 (max 𝔪e 𝔪nd))))) ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪cl : 𝔪cl ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have h𝔪p : 𝔪p ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have h𝔪nm : 𝔪nm ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
  have h𝔪nc : 𝔪nc ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  have h𝔪zm : 𝔪zm ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB
  have hB' : max (max 𝔪zc 𝔪st) (max (max M₁ M₂) (max 𝔪y (max 7 (max 𝔪e 𝔪nd)))) ≤ 𝔪 :=
    le_trans (le_max_right _ _) hB
  have h𝔪zc : 𝔪zc ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB'
  have h𝔪st : 𝔪st ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB'
  have hB'' : max (max M₁ M₂) (max 𝔪y (max 7 (max 𝔪e 𝔪nd))) ≤ 𝔪 :=
    le_trans (le_max_right _ _) hB'
  have hM₁𝔪 : M₁ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB''
  have hM₂𝔪 : M₂ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB''
  have hB''' : max 𝔪y (max 7 (max 𝔪e 𝔪nd)) ≤ 𝔪 := le_trans (le_max_right _ _) hB''
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_max_left _ _) hB'''
  have h𝔪7 : 7 ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB'''
  have h𝔪e : 𝔪e ≤ 𝔪 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB'''
  have h𝔪nd : 𝔪nd ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB'''
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, hYm, hlogY, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hYY₁ : Y₁ ≤ m.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYY
  have hYY₂ : Y₂ ≤ m.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYY
  have hYYt : Yt ≤ m.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hYY
  have hL4Y : L₁ ^ 4 ≤ m.im := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hYY
  have hYe : Real.exp 1 ≤ m.im := le_trans (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))) hYY
  have hlog1 : 1 ≤ Real.log m.im := by
    have := Real.log_le_log (Real.exp_pos 1) hYe
    rwa [Real.log_exp] at this
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hY𝔪 : m.im ≤ 𝔪 := hYm.trans ((Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith))
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ 𝔪 ^ 4 := by
      have : (1 : ℝ) ≤ 𝔪 ^ 3 := one_le_pow₀ (by linarith)
      nlinarith [pow_succ 𝔪 3]
    have h2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    linarith
  have hmesh' : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(max (max Agcl (2 * Ab + 6)) (max Agb (max Anc Azc))))
    := hmesh
  have hmono : ∀ a, a ≤ max (max Agcl (2 * Ab + 6)) (max Agb (max Anc Azc)) →
      g.mesh ≤ ((l : ℝ) ^ 2) ^ (-a) := fun a ha =>
    hmesh'.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hm1 : g.mesh ≤ 1 :=
    (hmono (2 * Ab + 6) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hδ65 : δ ≤ 0.65 := by linarith
  -- the stop `τ' = min(τ, τ₂)`
  have hτ₂ : IsStopIdx (ι := Site l) 0
      (fun ω => secondStop (Ωs := Ωs) E 𝔪 cg ρ m g L₁ T₀ ω) :=
    (hstop 𝔪 h𝔪st l hl hlC E hE m hm hgap n Ωs g hT L₁ T₀ (m.im ^ (3 : ℝ)) (m.im ^ (0.8 : ℝ))
      (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ)))
      (m.im ^ (-(1.3 : ℝ)))).2
  have hτ' : IsStopIdx (ι := Site l) 0
      (fun ω => min (τ ω) (secondStop (Ωs := Ωs) E 𝔪 cg ρ m g L₁ T₀ ω)) := by
    intro j
    have e : {ω : GridSpace (Site l) n Ωs | min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω) ≤ j} =
        {ω | τ ω ≤ j} ∪ {ω | secondStop E 𝔪 cg ρ m g L₁ T₀ ω ≤ j} := by
      ext ω
      simp [min_le_iff]
    rw [e]
    exact (hτ j).union (hτ₂ j)
  have hpre := fun ω : GridSpace (Site l) n Ωs => lowStop_prefix (Ωs := Ωs) E 𝔪 cg ρ m g L₁ T₀
    (m.im ^ (3 : ℝ))
    (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ)))
    (m.im ^ (-(1.3 : ℝ))) ω
  have hints : ∀ ω, ∀ k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n,
      (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ m.im ^ (-(0.45 : ℝ)) ∧
        (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ m.im ^ (-(1.3 : ℝ)) :=
    fun ω k hk => (hpre ω).2.2 (by positivity) (by positivity) k
      (hk.trans (min_le_min (min_le_right _ _) le_rfl))
  have hnodes : ∀ ω j, j < min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω) →
      lowTests E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (0.8 : ℝ))
        (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω j ∧
      gridTime g j ≤ 3 * Real.log m.im := fun ω j hj =>
    ⟨(hpre ω).2.1 j (lt_of_lt_of_le hj (min_le_right _ _)),
      lowImproveSteps_nodeY3 g hY1 (le_trans (lt_of_lt_of_le hj (min_le_right _ _)).le
        (hpre ω).1)⟩
  have hsT : ∀ j, gridTime g j ≤ CT * Real.log 𝔪 := fun j =>
    (typicalImproveSteps_time g j).2.1.trans hT
  -- the tolerance of the claim after (13.7)
  have hΔ : m.im ^ (-(0.45 : ℝ)) + Real.sqrt ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) *
      Real.log 𝔪) ≤ t₀ := by
    have h1 := hY₁ m.im hYY₁
    rw [Real.rpow_zero] at h1
    have h1' : m.im ^ (-(0.45 : ℝ)) ≤ t₀ / 2 := by
      rw [div_mul_eq_mul_div, div_le_one ht₀0] at h1
      linarith
    have h2 := hY₂ m.im hYY₂
    rw [Real.rpow_zero] at h2
    have hl0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
    have h2' : m.im ^ (-(1.3 : ℝ)) * Real.log 𝔪 ≤ t₀ ^ 2 / 8 := by
      have e : m.im ^ (-(1.3 : ℝ)) * m.im = m.im ^ (-0.3 : ℝ) := by
        rw [← Real.rpow_add_one hY0.ne']; norm_num
      have h3 : m.im ^ (-(1.3 : ℝ)) * Real.log 𝔪 ≤ m.im ^ (-(1.3 : ℝ)) * (m.im / cY) :=
        mul_le_mul_of_nonneg_left hlogY (Real.rpow_nonneg hY0.le _)
      have h4 : m.im ^ (-(1.3 : ℝ)) * (m.im / cY) = m.im ^ (-0.3 : ℝ) / cY := by
        rw [← e]; ring
      have h5 : m.im ^ (-0.3 : ℝ) / cY ≤ t₀ ^ 2 / 8 := by
        rw [div_le_div_iff₀ hcY0 (by norm_num)]
        have h7 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ t₀ ^ 2 * cY)
        have h6 : 8 / (t₀ ^ 2 * cY) * m.im ^ (-0.3 : ℝ) * (t₀ ^ 2 * cY) =
            8 * m.im ^ (-0.3 : ℝ) := by
          field_simp
        nlinarith
      linarith
    have h3' : 𝔪 ^ (-(1 / 3 : ℝ)) * Real.log 𝔪 ≤ t₀ ^ 2 / 8 := by
      have h4 := hM₁ 𝔪 hM₁𝔪
      have h5 := hM₂ 𝔪 hM₂𝔪
      rw [Real.rpow_zero] at h5
      have h6 : 𝔪 ^ (-(1 / 6 : ℝ)) ≤ t₀ ^ 2 / 8 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h5
        linarith
      linarith
    have h7 : (m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪 ≤ (t₀ / 2) ^ 2 := by
      nlinarith
    have h8 : Real.sqrt ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) ≤ t₀ / 2 := by
      rw [show t₀ / 2 = Real.sqrt ((t₀ / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt h7
    linarith
  have hΔcl : m.im ^ (-(0.45 : ℝ)) + Real.sqrt ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) *
      Real.log 𝔪) ≤ δcl := hΔ.trans (min_le_left _ _)
  have hCsΔ : Cs * (m.im ^ (-(0.45 : ℝ)) + Real.sqrt ((m.im ^ (-(1.3 : ℝ)) +
      𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)) ≤ min 1 cg / 8 := by
    have h1 := hΔ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hΔ0 : 0 < Cs * (m.im ^ (-(0.45 : ℝ)) + Real.sqrt ((m.im ^ (-(1.3 : ℝ)) +
      𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)) := by
    have := Real.sqrt_nonneg ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)
    have := Real.rpow_pos_of_pos hY0 (-(0.45 : ℝ))
    positivity
  -- the bad events
  have hB1 := hclc 𝔪 h𝔪cl l hl hlC E hE m hm hgap (m.im ^ (-(0.45 : ℝ))) (m.im ^ (-(1.3 : ℝ)))
    (by positivity) (by positivity) hΔcl n Ωs P g hT
    (hmono Agcl (le_trans (le_max_left _ _) (le_max_left _ _)))
    (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) hτ' hints
  obtain ⟨hB2, hB3⟩ := hballp 𝔪 h𝔪b l hl n Ωs P g
    (hmono Agb (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hB4 := hnm 𝔪 h𝔪nm l hl hlC E hE m hm hgap n Ωs P g hT hm1 ρ rfl
    (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) hτ' (fun ω j hj =>
      ⟨((hnodes ω j hj).1).1.1, (henv' 𝔪 h𝔪e l hl hlC E hE m hm hgap hlow n Ωs g ω δ j hδ.le
        hδ65 (hsT j) (hnodes ω j hj).2 (hnodes ω j hj).1).1⟩)
  have hB5 := hnc 𝔪 h𝔪nc l hl hlC E hE m hm hgap n Ωs P g hT
    (hmono Anc (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)))
    ρ rfl T₀ (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) hτ'
  -- the bracket of `Z'`
  obtain ⟨bb, hbb⟩ : ∃ bb : ℕ → ℝ, ∀ j, bb j = Cn * (m.im ^ (-(1 / 2 : ℝ)) *
      Real.log m.im ^ 6 * m.im ^ (-(3 / 2 : ℝ)) * lowBar L₁ T₀ barL (gridTime g j) ^ (2 / 3 : ℝ) *
        Real.exp (-(2 / 3 * gridTime g j))) := ⟨_, fun _ => rfl⟩
  have hZb0 : 0 ≤ m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6 * m.im ^ (-(3 / 2 : ℝ)) := by
    positivity
  have hbb0 : ∀ j, 0 ≤ bb j := fun j => by
    rw [hbb]
    have := (lowImproveSteps_lowBarOne hL₁ hT₀1 (gridTime g j)).1
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ lowBar L₁ T₀ barL (gridTime g j))
      (2 / 3 : ℝ)
    positivity
  have hbbS : ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) * bb j ≤
      Cn * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) * m.im ^ (-(3 / 2 : ℝ)) *
        (6 + 5 * L₁ ^ (2 / 3 : ℝ)) := by
    have hs := typicalImproveSteps_expSum g hm1 n bb
      (c₁ := Cn * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6 * m.im ^ (-(3 / 2 : ℝ))))
      (c₂ := 0)
      (c₃ := Cn * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6 * m.im ^ (-(3 / 2 : ℝ))) *
        L₁ ^ (2 / 3 : ℝ)) (by positivity) le_rfl (by positivity) (by
        intro j _
        rw [hbb]
        have h1 := lowImproveSteps_legBar (by linarith : (0 : ℝ) ≤ L₁) hT₀1 (gridTime g j)
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCn.le hZb0)
        have e : Cn * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6 * m.im ^ (-(3 / 2 : ℝ)) *
            lowBar L₁ T₀ barL (gridTime g j) ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * gridTime g j)))
            = Cn * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6 * m.im ^ (-(3 / 2 : ℝ))) *
              (lowBar L₁ T₀ barL (gridTime g j) ^ (2 / 3 : ℝ) *
                Real.exp (-(2 / 3 * gridTime g j))) := by ring
        rw [e]
        refine h2.trans (le_of_eq ?_)
        ring)
    refine hs.trans (le_of_eq ?_)
    ring
  have hS0 : 0 < Cn * (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) * m.im ^ (-(3 / 2 : ℝ)) *
      (6 + 5 * L₁ ^ (2 / 3 : ℝ)) := by
    have : 0 < Real.log m.im := by linarith
    positivity
  have hB6' := hzm 𝔪 h𝔪zm l hl hlC E hE m hm hgap n Ωs P g hT ρ rfl
    (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) hτ' bb _
    (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16) hS0 (by positivity) hbb0
    (fun ω j hj i => by
      rw [hbb]
      obtain ⟨hl1, hh1, hu1⟩ := lowImproveSteps_lowBarOne hL₁ hT₀1 (gridTime g j)
      exact (hnd 𝔪 h𝔪nd l hl hlC E hE m hm hgap hlow n Ωs g hT
        (lowBar L₁ T₀ barL (gridTime g j)) (lowBar L₁ T₀ barH (gridTime g j))
        (lowBar L₁ T₀ barU (gridTime g j)) (m.im ^ (0.8 : ℝ))
        (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) hl1 hh1 hu1
        (lowImproveSteps_bar4 hY1 hL4Y hδ65 (hnodes ω j hj).2) ω j (hnodes ω j hj).1).2 i)
    hbbS
  have hB6 := hB6'.trans (hYt m.im hYYt 𝔪 (by linarith) hlogY ((l : ℝ) ^ 2) (by positivity)
    (typicalImproveSteps_Vle h𝔪0.le hlC))
  have hr2 : 1 / (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16) ^ 2 ≤ 256 * (l : ℝ) ^ 2 := by
    have hP : (m.im ^ (-(1 / 2 : ℝ))) ^ 2 = m.im⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_neg_one]; norm_num
    have hL8 : 1 ≤ Real.log m.im ^ 8 := one_le_pow₀ hlog1
    have e : 1 / (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16) ^ 2 =
        256 * m.im / Real.log m.im ^ 8 := by
      rw [div_pow, mul_pow, hP]
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have : 256 * m.im ≤ 256 * (l : ℝ) ^ 2 := by linarith
    nlinarith
  have hB7 := hzc 𝔪 h𝔪zc l hl hlC E hE m hm hgap n Ωs P g hT
    (hmono Azc (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))
    ρ rfl (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) hτ'
    (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16) (by positivity) hr2
  set S1 := {ω : GridSpace (Site l) n Ωs | ∃ k ≤ min (min (τ ω)
      (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n,
    let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    let s := gridTime g k
    let Q := analyticQ d.G d.β
    (rootPath E (1 / 𝔪) ρ m g ω k).isNone ∨
      Cs * (m.im ^ (-(0.45 : ℝ)) + Real.sqrt ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) *
        Real.log 𝔪)) < supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
        opNorm (Q - refQ (analyticQ (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
          (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) s) ∨
      ¬ (IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca) ∨
      ¬ (LoewnerLe ((1 - Cs * (m.im ^ (-(0.45 : ℝ)) + Real.sqrt ((m.im ^ (-(1.3 : ℝ)) +
          𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪))) •
          refL (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
            ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
              (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) s) d.Lap ∧
        LoewnerLe d.Lap ((1 + Cs * (m.im ^ (-(0.45 : ℝ)) + Real.sqrt ((m.im ^ (-(1.3 : ℝ)) +
          𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪))) •
          refL (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
            ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
              (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) s))} with hS1
  have hB1' : (gridMeasure P).real S1 ≤ 𝔪 ^ (-(DS + 1)) := hB1
  set S2 := {ω : GridSpace (Site l) n Ωs | ∃ k : Fin n,
    1 / Cb * ((l : ℝ) ^ 2) ^ (-Ab) ≤ ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
      (g.time k.succ - g.time k.castSucc)} with hS2
  set S3 := {ω : GridSpace (Site l) n Ωs | ((l : ℝ) ^ 2) ^ (-Ab - 1) / Cb ≤
    ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3} with hS3
  set S4 := {ω : GridSpace (Site l) n Ωs | ∃ c : Site l × Bool, ∃ k ≤ n,
    m.im ^ (-0.3 : ℝ) / 16 ≤ |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) c j ω y * drawAt ω j y|}
    with hS4
  set S5 := {ω : GridSpace (Site l) n Ωs | ∃ c : Site l × Bool, ∃ k ≤ n,
    m.im ^ (-0.3 : ℝ) / 16 ≤ |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) c j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) c j ω).trace)|} with hS5
  set S6 := {ω : GridSpace (Site l) n Ωs | ∃ i : Site l, ∃ k ≤ n,
    m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16 ≤
      |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
        ∑ y, typicalImproveSteps_zLinS E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) i j ω y * drawAt ω j y|}
    with hS6
  set S7 := {ω : GridSpace (Site l) n Ωs | ∃ i : Site l, ∃ k ≤ n,
    m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 4 / 16 ≤
      |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
        (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) i j ω *ᵥ drawAt ω j) -
          (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g
            (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) i j ω).trace)|} with hS7
  -- the pathwise inclusion
  have hsub : {ω | ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
      ¬ lowImproved E 𝔪 cg ρ m g ω k} ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 := by
    intro ω hω
    obtain ⟨k, hk, hbad⟩ := hω
    by_contra hout
    simp only [Set.mem_union, not_or] at hout
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hout
    have hgood : ∀ k' ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n,
        comparisonStep_good E 𝔪 cg ρ m g ω k' := by
      intro k' hk'
      by_contra hng
      apply h1
      refine ⟨k', hk', ?_⟩
      by_contra hc
      simp only [not_or, not_lt, not_not] at hc
      obtain ⟨hc1, hc2, -, hc4⟩ := hc
      have hsome : (rootPath E (1 / 𝔪) ρ m g ω k').isSome = true := by
        cases hr : rootPath E (1 / 𝔪) ρ m g ω k' with
        | none =>
          rw [hr] at hc1
          exact absurd rfl hc1
        | some _ => rfl
      exact hng (typicalImproveSteps_good E 𝔪 cg ρ m g ω k' hΔ0 hCsΔ hsome hc2 hc4.1 hc4.2)
    apply hbad
    refine hpath 𝔪 h𝔪p l hl hlC E hE m hm hgap hlow n Ωs g hT
      (hmono (2 * Ab + 6) (le_trans (le_max_right _ _) (le_max_left _ _))) δ hδ hδ65
      (fun ω => min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) ω k (min_le_right _ _) hk
      (hgood 0 (Nat.zero_le _)) (hgood k hk) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j
      by_contra hj
      exact h2 ⟨j, not_lt.mp hj⟩
    · by_contra hj
      exact h3 (not_lt.mp hj)
    · intro c
      by_contra hj
      exact h4 ⟨c, k, le_trans hk (min_le_right _ _), not_lt.mp hj⟩
    · intro c
      by_contra hj
      exact h5 ⟨c, k, le_trans hk (min_le_right _ _), not_lt.mp hj⟩
    · intro i k' hk'
      by_contra hj
      exact h6 ⟨i, k', le_trans hk' (le_trans hk (min_le_right _ _)), not_lt.mp hj⟩
    · intro i k' hk'
      by_contra hj
      exact h7 ⟨i, k', le_trans hk' (le_trans hk (min_le_right _ _)), not_lt.mp hj⟩
  -- the union bound
  have hunion : (gridMeasure P).real (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7) ≤
      (gridMeasure P).real S1 + (gridMeasure P).real S2 + (gridMeasure P).real S3 +
        (gridMeasure P).real S4 + (gridMeasure P).real S5 + (gridMeasure P).real S6 +
          (gridMeasure P).real S7 := by
    have u6 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) S7
    have u5 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
    have u4 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2 ∪ S3 ∪ S4) S5
    have u3 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2 ∪ S3) S4
    have u2 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2) S3
    have u1 := measureReal_union_le (μ := gridMeasure P) S1 S2
    linarith
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have h7m : 7 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
    have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + (-1) by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    rw [e]
    have h1 : 7 * 𝔪⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h𝔪0]; exact h𝔪7
    have h2 := Real.rpow_pos_of_pos h𝔪0 (-DS)
    nlinarith
  calc (gridMeasure P).real {ω | ∃ k : ℕ,
        k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
          ¬ lowImproved E 𝔪 cg ρ m g ω k}
      ≤ (gridMeasure P).real (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7) := measureReal_mono hsub
    _ ≤ _ := hunion
    _ ≤ 7 * 𝔪 ^ (-(DS + 1)) := by linarith
    _ ≤ 𝔪 ^ (-DS) := h7m

/-! ### The improvement and the barriers -/

/-- The scalar and comparison tests of §13.8 improve: in the window and the low ratio, with
`T₀ = Y^δ` for small `δ` and the cap `L₁ ≥ 1`, for every stopping index `τ`, outside probability
`𝔪^{−D_*}` every node `k ≤ min(τ, τ₂, n)` is good, has `‖ν̃ − m‖_∞ ≤ Y^{.8}/2`,
`Z'_i ≤ Y^{−1/2}(log Y)⁶/2`, and both sums of (13.7) over the nodes `j ≤ k`
within half their tolerances `Y^{−.45}`, `Y^{−1.3}`. -/
theorem low_improve (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ L₁ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω | ∃ k : ℕ,
      k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        ¬ lowImproved E 𝔪 cg ρ m g ω k} ≤ 𝔪 ^ (-DS) :=
  li_main aE cg Cg haE hcg hCg

end Anderson2D.Evol
