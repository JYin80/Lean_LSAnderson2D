module

public import Anderson2D.Stage.Caps
public import Anderson2D.Evol.Reference
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Stage.Defs

/-!
# The transition caps of Proposition 16

The caps (20.1) [tw:caps], the bounds (20.2) [tw:bounds] that `Ordinary` does not contain, and the
two properties of the caps used by the step units at the transition: `CapHyp` and the margins
(20.3) [tw:margin].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- `A(s) = 𝔪^{.23}e^{−(s−s₀)/100} + 𝔟^a` of (20.1) [tw:caps]. -/
def twA (𝔪 𝔟 s₀ s : ℝ) : ℝ := 𝔪 ^ (0.23 : ℝ) * Real.exp (-(s - s₀) / 100) + 𝔟 ^ aExp

/-- `B_♭(s) = B_* + 𝔟^{−b_j}A(s)⁴` of (20.1) [tw:caps]. -/
def twBflat (Bs 𝔪 𝔟 s₀ s : ℝ) : ℝ := Bs + 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s ^ 4

/-- The coarser `B(s) = B_♭(s) + 𝔪^{.93}e^{−(s−s₀)/4}` of §20. -/
def twB (Bs 𝔪 𝔟 s₀ s : ℝ) : ℝ := twBflat Bs 𝔪 𝔟 s₀ s + 𝔪 ^ (0.93 : ℝ) * Real.exp (-(s - s₀) / 4)

/-- The clauses of (20.2) [tw:bounds] that `Ordinary` does not contain: `|y − 1| ≤ Δ`,
`B/K ≤ 𝔪^{−.069}` and `‖C‖_mix + sup_ω ‖N_ω‖_mix ≤ 𝔪^{.461}`. -/
def TwBounds (d : RespData l) (𝔪 B Δ : ℝ) : Prop :=
  (∀ x, |d.y x - 1| ≤ Δ) ∧ B / d.m ≤ 𝔪 ^ (-(0.069 : ℝ)) ∧
    ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ 𝔪 ^ (0.461 : ℝ) ∧ MixLe d.mass d.C t₁ ∧
      ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) t₂

/-! ### Auxiliary estimates -/

/-- A positive real power as an exponential. -/
private theorem tw_rpow {x : ℝ} (hx : 0 < x) (p : ℝ) : x ^ p = Real.exp (p * Real.log x) := by
  rw [Real.rpow_def_of_pos hx, mul_comm]

/-- The exponent `a` of §14 as a quotient of numerals. -/
private theorem tw_aExp : aExp = 1 / 3200000000 := by norm_num [aExp]

/-- The exponent `b_j` of §14 as a quotient of numerals. -/
private theorem tw_bjExp : bjExp = 1 / 320000 := by norm_num [bjExp]

/-- The exponent `d` of §14 as a quotient of numerals. -/
private theorem tw_dExp : dExp = 1 / 10 ^ 10 := by norm_num [dExp]

/-- `(e^x)⁴ = e^{4x}`. -/
private theorem tw_exp_pow4 (x : ℝ) : Real.exp x ^ 4 = Real.exp (4 * x) := by
  rw [← Real.exp_natCast_mul]; norm_num

/-- `x²/4 ≤ e^x` for `x ≥ 0`. -/
private theorem tw_exp_sq {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h2 : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h2]
  nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + x / 2) h1 2]

/-- A linear factor is dominated by `e^{Λ/1000}` for `Λ ≥ 1.2·10⁷ D`. -/
private theorem tw_poly_le_exp {D Λ : ℝ} (hD : 0 ≤ D) (hΛ : 1 ≤ Λ) (h : 12000000 * D ≤ Λ) :
    D * (2 + Λ) ≤ Real.exp (0.001 * Λ) := by
  have h1 := tw_exp_sq (x := 0.001 * Λ) (by linarith)
  have h2 : 12000000 * D * Λ ≤ Λ * Λ := mul_le_mul_of_nonneg_right h (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hΛ hD]

/-- Consequences of the frame `0 < 𝔟 ≤ 2𝔪 ≤ 2𝔟^{A_b}` and `log 𝔪 ≥ 10⁶A_b`. -/
private theorem tw_frame {Ab 𝔪 𝔟 : ℝ} (hAb : 1 ≤ Ab) (h𝔟 : 0 < 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪)
    (hmb : 𝔪 ≤ 𝔟 ^ Ab) (hΛ : 1000000 * Ab ≤ Real.log 𝔪) :
    0 < 𝔪 ∧ 1000000 ≤ Real.log 𝔟 ∧ Real.log 𝔟 ≤ Real.log 𝔪 + 1 ∧ 1 ≤ Real.log 𝔪 := by
  have hm : 0 < 𝔪 := by linarith
  have hML : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log hm hmb
    rwa [Real.log_rpow h𝔟] at this
  have hAb0 : 0 < Ab := by linarith
  refine ⟨hm, ?_, ?_, by nlinarith⟩
  · have h1 : Ab * 1000000 ≤ Ab * Real.log 𝔟 := by nlinarith
    exact le_of_mul_le_mul_left h1 hAb0
  · have := Real.log_le_log h𝔟 h𝔟2
    rw [Real.log_mul (by norm_num) hm.ne'] at this
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `A(s)` of (20.1) [tw:caps] with its powers written as exponentials. -/
private theorem tw_A_eq {𝔪 𝔟 : ℝ} (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (s₀ s : ℝ) :
    twA 𝔪 𝔟 s₀ s = Real.exp (0.23 * Real.log 𝔪 - (s - s₀) / 100) +
      Real.exp (Real.log 𝔟 / 3200000000) := by
  unfold twA
  rw [tw_rpow hm, tw_rpow h𝔟, ← Real.exp_add, tw_aExp]
  congr 2 <;> ring

/-- `A(s) ≥ 0`. -/
private theorem tw_A_nonneg {𝔪 𝔟 : ℝ} (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (s₀ s : ℝ) :
    0 ≤ twA 𝔪 𝔟 s₀ s := by
  rw [tw_A_eq hm h𝔟]; positivity

/-- `A` of (20.1) [tw:caps] is nonincreasing in `s`. -/
private theorem tw_A_anti {𝔪 𝔟 : ℝ} (hm : 0 < 𝔪) (s₀ : ℝ) {s t : ℝ}
    (hst : s ≤ t) : twA 𝔪 𝔟 s₀ t ≤ twA 𝔪 𝔟 s₀ s := by
  unfold twA
  gcongr

/-- Integrated form of `−A'/A ≤ 1/100` for `A` of (20.1) [tw:caps]. -/
private theorem tw_A_rate {𝔪 𝔟 : ℝ} (h𝔟 : 0 < 𝔟) (s₀ : ℝ) {s t : ℝ}
    (hst : s ≤ t) : twA 𝔪 𝔟 s₀ s ≤ Real.exp ((t - s) / 100) * twA 𝔪 𝔟 s₀ t := by
  have h1 : Real.exp (-(s - s₀) / 100) =
      Real.exp ((t - s) / 100) * Real.exp (-(t - s₀) / 100) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 ≤ Real.exp ((t - s) / 100) := Real.one_le_exp (by linarith)
  have hP : 0 ≤ 𝔟 ^ aExp := by positivity
  have h3 : 1 * 𝔟 ^ aExp ≤ Real.exp ((t - s) / 100) * 𝔟 ^ aExp :=
    mul_le_mul_of_nonneg_right h2 hP
  unfold twA
  rw [h1]
  nlinarith [h3]

/-- Integrated form of `−B'/B ≤ 1/4` for `B_♭` of (20.1) [tw:caps]. -/
private theorem tw_Bflat_rate {Bs 𝔪 𝔟 : ℝ} (hBs : 0 ≤ Bs) (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (s₀ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    twBflat Bs 𝔪 𝔟 s₀ s ≤ Real.exp ((t - s) / 4) * twBflat Bs 𝔪 𝔟 s₀ t := by
  have h2 : 1 ≤ Real.exp ((t - s) / 4) := Real.one_le_exp (by linarith)
  have hA := tw_A_rate (𝔪 := 𝔪) h𝔟 s₀ hst
  have hA0 : 0 ≤ twA 𝔪 𝔟 s₀ s := tw_A_nonneg hm h𝔟 s₀ s
  have hA4 : twA 𝔪 𝔟 s₀ s ^ 4 ≤ Real.exp ((t - s) / 4) * twA 𝔪 𝔟 s₀ t ^ 4 := by
    have h5 : twA 𝔪 𝔟 s₀ s ^ 4 ≤ (Real.exp ((t - s) / 100) * twA 𝔪 𝔟 s₀ t) ^ 4 :=
      pow_le_pow_left₀ hA0 hA 4
    have h6 : Real.exp ((t - s) / 100) ^ 4 ≤ Real.exp ((t - s) / 4) := by
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    have h7 : 0 ≤ twA 𝔪 𝔟 s₀ t ^ 4 := by positivity
    calc twA 𝔪 𝔟 s₀ s ^ 4 ≤ (Real.exp ((t - s) / 100) * twA 𝔪 𝔟 s₀ t) ^ 4 := h5
      _ = Real.exp ((t - s) / 100) ^ 4 * twA 𝔪 𝔟 s₀ t ^ 4 := mul_pow _ _ _
      _ ≤ Real.exp ((t - s) / 4) * twA 𝔪 𝔟 s₀ t ^ 4 := mul_le_mul_of_nonneg_right h6 h7
  have hb : 0 ≤ 𝔟 ^ (-bjExp) := by positivity
  have h3 : 1 * Bs ≤ Real.exp ((t - s) / 4) * Bs := mul_le_mul_of_nonneg_right h2 hBs
  have h4 : 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s ^ 4 ≤
      𝔟 ^ (-bjExp) * (Real.exp ((t - s) / 4) * twA 𝔪 𝔟 s₀ t ^ 4) :=
    mul_le_mul_of_nonneg_left hA4 hb
  unfold twBflat
  nlinarith [h3, h4]

/-- `𝔟^a ≤ A(s)`. -/
private theorem tw_A_ge {𝔪 𝔟 : ℝ} (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (s₀ s : ℝ) :
    Real.exp (Real.log 𝔟 / 3200000000) ≤ twA 𝔪 𝔟 s₀ s := by
  rw [tw_A_eq hm h𝔟]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- `A(s) ≤ 2𝔪^{.23}` for `s ≥ s₀`, in the frame `𝔟 ≤ 2𝔪`. -/
private theorem tw_A_le {𝔪 𝔟 s₀ s : ℝ} (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (hΛ : 1 ≤ Real.log 𝔪) (hLM : Real.log 𝔟 ≤ Real.log 𝔪 + 1) (hs : s₀ ≤ s) :
    twA 𝔪 𝔟 s₀ s ≤ 2 * Real.exp (0.23 * Real.log 𝔪) := by
  rw [tw_A_eq hm h𝔟]
  have h1 : Real.exp (0.23 * Real.log 𝔪 - (s - s₀) / 100) ≤ Real.exp (0.23 * Real.log 𝔪) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (Real.log 𝔟 / 3200000000) ≤ Real.exp (0.23 * Real.log 𝔪) :=
    Real.exp_le_exp.2 (by linarith)
  linarith

/-- `A(s)⁴ ≤ 16𝔪^{.92}` for `s ≥ s₀`. -/
private theorem tw_A4_le {𝔪 𝔟 s₀ s : ℝ} (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (hΛ : 1 ≤ Real.log 𝔪) (hLM : Real.log 𝔟 ≤ Real.log 𝔪 + 1) (hs : s₀ ≤ s) :
    twA 𝔪 𝔟 s₀ s ^ 4 ≤ 16 * Real.exp (0.92 * Real.log 𝔪) := by
  have h := pow_le_pow_left₀ (tw_A_nonneg hm h𝔟 s₀ s) (tw_A_le hm h𝔟 hΛ hLM hs) 4
  have e : (2 * Real.exp (0.23 * Real.log 𝔪)) ^ 4 = 16 * Real.exp (0.92 * Real.log 𝔪) := by
    have h4 : (4 : ℝ) * (0.23 * Real.log 𝔪) = 0.92 * Real.log 𝔪 := by ring
    rw [mul_pow, tw_exp_pow4, h4]; norm_num
  rwa [e] at h

/-- `B_♭(s) ≤ B_* + 16𝔪^{.92}` for `s ≥ s₀`, when `𝔟 ≥ 1`. -/
private theorem tw_Bflat_le {Bs 𝔪 𝔟 s₀ s : ℝ} (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (h𝔟1 : 1 ≤ 𝔟)
    (hΛ : 1 ≤ Real.log 𝔪) (hLM : Real.log 𝔟 ≤ Real.log 𝔪 + 1) (hs : s₀ ≤ s) :
    twBflat Bs 𝔪 𝔟 s₀ s ≤ Bs + 16 * Real.exp (0.92 * Real.log 𝔪) := by
  have hbj : 𝔟 ^ (-bjExp) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by rw [tw_bjExp]; norm_num)
  have hA0 : 0 ≤ twA 𝔪 𝔟 s₀ s ^ 4 := by positivity
  have h1 : 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s ^ 4 ≤ 1 * twA 𝔪 𝔟 s₀ s ^ 4 :=
    mul_le_mul_of_nonneg_right hbj hA0
  have h2 := tw_A4_le hm h𝔟 hΛ hLM hs
  unfold twBflat
  linarith

/-- `B_♭ ≤ θA⁴` with `θ = (B_* + 2)𝔟^{−d/20}` for `B_♭` of (20.1) [tw:caps]; needs `𝔟 ≥ 1`. -/
private theorem tw_Bflat_le_theta {Bs 𝔪 𝔟 s₀ s : ℝ} (hBs : 0 < Bs) (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (hL : 0 ≤ Real.log 𝔟) :
    twBflat Bs 𝔪 𝔟 s₀ s ≤ (Bs + 2) * 𝔟 ^ (-(dExp / 20)) * twA 𝔪 𝔟 s₀ s ^ 4 := by
  have hQ : 𝔟 ^ (-(dExp / 20)) = Real.exp (-(Real.log 𝔟 / 200000000000)) := by
    rw [tw_rpow h𝔟, tw_dExp]; congr 1; ring
  have hJ : 𝔟 ^ (-bjExp) = Real.exp (-(Real.log 𝔟 / 320000)) := by
    rw [tw_rpow h𝔟, tw_bjExp]; congr 1; ring
  have hPA := tw_A_ge hm h𝔟 s₀ s
  have hQpos : 0 < Real.exp (-(Real.log 𝔟 / 200000000000)) := Real.exp_pos _
  have hA4 : 0 ≤ twA 𝔪 𝔟 s₀ s ^ 4 := by positivity
  have h1 : 1 ≤ Real.exp (-(Real.log 𝔟 / 200000000000)) * twA 𝔪 𝔟 s₀ s ^ 4 := by
    have : 1 ≤ Real.exp (-(Real.log 𝔟 / 200000000000)) *
        Real.exp (Real.log 𝔟 / 3200000000) ^ 4 := by
      rw [tw_exp_pow4, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    exact this.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hPA 4) hQpos.le)
  have h3 : Real.exp (-(Real.log 𝔟 / 320000)) * twA 𝔪 𝔟 s₀ s ^ 4 ≤
      Real.exp (-(Real.log 𝔟 / 200000000000)) * twA 𝔪 𝔟 s₀ s ^ 4 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hA4
  have h0 : 0 ≤ Real.exp (-(Real.log 𝔟 / 200000000000)) * twA 𝔪 𝔟 s₀ s ^ 4 := by positivity
  unfold twBflat
  rw [hQ, hJ]
  nlinarith [mul_le_mul_of_nonneg_left h1 hBs.le]

/-- `B_♭ ≤ K𝔟^{−d/12}` with `K = 𝔪/Y`, from `(B_* + 16)C(2 + log 𝔪) ≤ 𝔪^{.001}`. -/
private theorem tw_Bflat_le_K {Bs C 𝔪 𝔟 Y s₀ s : ℝ} (hBs : 0 < Bs) (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (h𝔟1 : 1 ≤ 𝔟) (hY : 0 < Y) (hYC : Y ≤ C * (2 + Real.log 𝔪))
    (hΛ : 1 ≤ Real.log 𝔪) (hLM : Real.log 𝔟 ≤ Real.log 𝔪 + 1) (hs : s₀ ≤ s)
    (hD : (Bs + 16) * (C * (2 + Real.log 𝔪)) ≤ Real.exp (0.001 * Real.log 𝔪)) :
    twBflat Bs 𝔪 𝔟 s₀ s ≤ 𝔪 / Y * 𝔟 ^ (-(dExp / 12)) := by
  have hQ : 𝔟 ^ (-(dExp / 12)) = Real.exp (-(Real.log 𝔟 / 120000000000)) := by
    rw [tw_rpow h𝔟, tw_dExp]; congr 1; ring
  have h1 : 1 ≤ Real.exp (0.92 * Real.log 𝔪) := Real.one_le_exp (by linarith)
  have hB : twBflat Bs 𝔪 𝔟 s₀ s ≤ (Bs + 16) * Real.exp (0.92 * Real.log 𝔪) := by
    have := tw_Bflat_le (Bs := Bs) hm h𝔟 h𝔟1 hΛ hLM hs
    nlinarith [mul_le_mul_of_nonneg_left h1 hBs.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ hY]
  have hC : 0 ≤ C * (2 + Real.log 𝔪) := le_trans hY.le hYC
  calc twBflat Bs 𝔪 𝔟 s₀ s * Y
      ≤ (Bs + 16) * Real.exp (0.92 * Real.log 𝔪) * (C * (2 + Real.log 𝔪)) :=
        mul_le_mul hB hYC hY.le (by positivity)
    _ = Real.exp (0.92 * Real.log 𝔪) * ((Bs + 16) * (C * (2 + Real.log 𝔪))) := by ring
    _ ≤ Real.exp (0.92 * Real.log 𝔪) * Real.exp (0.001 * Real.log 𝔪) :=
        mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
    _ = Real.exp (0.921 * Real.log 𝔪) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log 𝔪) * Real.exp (-(Real.log 𝔟 / 120000000000)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    _ = 𝔪 * 𝔟 ^ (-(dExp / 12)) := by rw [Real.exp_log hm, hQ]

/-- `16 ≤ e³`. -/
private theorem tw_sixteen_le : (16 : ℝ) ≤ Real.exp 3 := by
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h]
  calc (16 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3

/-- For `s ≥ 30 log 𝔪` and `s₀ = d log 𝔟`: `B_♭ ≤ B_* + 1` and `A ≤ 2𝔟^a`, when `log 𝔟 ≥ 10⁶`
and `log 𝔟 ≤ log 𝔪 + 1`. -/
private theorem tw_late {Bs 𝔪 𝔟 s : ℝ} (hm : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (hℓ : 1000000 ≤ Real.log 𝔟) (hLM : Real.log 𝔟 ≤ Real.log 𝔪 + 1)
    (hs : 30 * Real.log 𝔪 ≤ s) :
    twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s ≤ Bs + 1 ∧
      twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ≤ 2 * 𝔟 ^ aExp := by
  have ht : 23 * Real.log 𝔪 ≤ s - dExp * Real.log 𝔟 := by rw [tw_dExp]; linarith
  have hPe : 𝔟 ^ aExp = Real.exp (Real.log 𝔟 / 3200000000) := by
    rw [tw_rpow h𝔟, tw_aExp]; congr 1; ring
  have hX : Real.exp (0.23 * Real.log 𝔪 - (s - dExp * Real.log 𝔟) / 100) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  have hP1 : 1 ≤ Real.exp (Real.log 𝔟 / 3200000000) := Real.one_le_exp (by linarith)
  have hAe := tw_A_eq hm h𝔟 (dExp * Real.log 𝔟) s
  have hA2 : twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ≤ 2 * Real.exp (Real.log 𝔟 / 3200000000) := by
    rw [hAe]; linarith
  have hA0 := tw_A_nonneg hm h𝔟 (dExp * Real.log 𝔟) s
  refine ⟨?_, by rw [hPe]; exact hA2⟩
  have hJ : 𝔟 ^ (-bjExp) = Real.exp (-(Real.log 𝔟 / 320000)) := by
    rw [tw_rpow h𝔟, tw_bjExp]; congr 1; ring
  have hy : Real.exp 3 * Real.exp (-(Real.log 𝔟 / 320000) + 4 * Real.log 𝔟 / 3200000000) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
  have hy1 : 16 * Real.exp (-(Real.log 𝔟 / 320000) + 4 * Real.log 𝔟 / 3200000000) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right tw_sixteen_le (Real.exp_pos _).le) hy
  have hT : 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ^ 4 ≤
      16 * Real.exp (-(Real.log 𝔟 / 320000) + 4 * Real.log 𝔟 / 3200000000) := by
    have h5 : twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ^ 4 ≤
        (2 * Real.exp (Real.log 𝔟 / 3200000000)) ^ 4 := pow_le_pow_left₀ hA0 hA2 4
    have h6 : (2 * Real.exp (Real.log 𝔟 / 3200000000)) ^ 4 =
        16 * Real.exp (4 * Real.log 𝔟 / 3200000000) := by
      rw [mul_pow, tw_exp_pow4]; norm_num; ring
    rw [h6] at h5
    have := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-(Real.log 𝔟 / 320000))).le
    rw [hJ]
    calc _ ≤ _ := this
      _ = _ := by rw [Real.exp_add]; ring
  unfold twBflat
  linarith

/-- The caps (20.1) [tw:caps] have the properties `CapHyp`, from explicit largeness conditions
on `log 𝔪`: `log 𝔪 ≥ 10⁶A_b` and `2C(B_* + 17)(2 + log 𝔪) ≤ 𝔪^{.001}`. -/
private theorem tw_capHyp_core {c C Ab Bs 𝔪 𝔟 Y : ℝ} (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hBs : 0 < Bs) (h𝔟 : 0 < 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪) (hmb : 𝔪 ≤ 𝔟 ^ Ab) (hcY : c ≤ Y)
    (hYC : Y ≤ C * (2 + Real.log 𝔪)) (hΛ : 1000000 * Ab ≤ Real.log 𝔪)
    (hD : 2 * (C * (Bs + 17)) * (2 + Real.log 𝔪) ≤ Real.exp (0.001 * Real.log 𝔪)) :
    CapHyp (twA 𝔪 𝔟 (dExp * Real.log 𝔟)) (twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟)) (𝔪 / Y) 𝔟
      (dExp * Real.log 𝔟) (Real.log 𝔪) ((Bs + 2) * 𝔟 ^ (-(dExp / 20))) (Bs + 1) 2 := by
  obtain ⟨hm, hℓ, hLM, hΛ1⟩ := tw_frame hAb h𝔟 h𝔟2 hmb hΛ
  have hY : 0 < Y := lt_of_lt_of_le hc hcY
  have h𝔟1 : 1 ≤ 𝔟 := (Real.log_nonneg_iff h𝔟).1 (by linarith)
  have hD16 : (Bs + 16) * (C * (2 + Real.log 𝔪)) ≤ Real.exp (0.001 * Real.log 𝔪) := by
    have : 0 ≤ C * (2 + Real.log 𝔪) * (Bs + 18) := by positivity
    nlinarith
  refine ⟨fun s t hs hst => ⟨tw_A_anti hm _ hst, tw_A_rate (𝔪 := 𝔪) h𝔟 _ hst,
    tw_Bflat_rate hBs.le hm h𝔟 _ hst⟩, fun s hs => ⟨?_, ?_, ?_, ?_⟩, fun s hs => ?_⟩
  · unfold twA
    exact le_add_of_nonneg_left (by positivity)
  · unfold twBflat
    have : 0 ≤ Bs := hBs.le
    linarith
  · exact tw_Bflat_le_theta hBs hm h𝔟 (by linarith)
  · exact tw_Bflat_le_K hBs hm h𝔟 h𝔟1 hY hYC hΛ1 hLM hs hD16
  · exact tw_late hm h𝔟 hℓ hLM hs

/-- The margins (20.3) [tw:margin] beyond `CapHyp`, from the same largeness conditions. -/
private theorem tw_margin_core {c C Ab Bs 𝔪 𝔟 Y : ℝ} (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hBs : 0 < Bs) (h𝔟 : 0 < 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪) (hmb : 𝔪 ≤ 𝔟 ^ Ab) (hcY : c ≤ Y)
    (hYC : Y ≤ C * (2 + Real.log 𝔪)) (hΛ : 1000000 * Ab ≤ Real.log 𝔪)
    (hD : 2 * (C * (Bs + 17)) * (2 + Real.log 𝔪) ≤ Real.exp (0.001 * Real.log 𝔪)) :
    (∀ s : ℝ, dExp * Real.log 𝔟 ≤ s →
      twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s ≤ twB Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s ∧
      twB Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s / (𝔪 / Y) ≤ 𝔪 ^ (-(0.069 : ℝ))) ∧
    𝔪 ^ (0.46 : ℝ) ≤ twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 2 ∧
    𝔟 ^ (0.0033 : ℝ) ≤
      𝔪 ^ (-(0.9 : ℝ)) * twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) := by
  obtain ⟨hm, hℓ, hLM, hΛ1⟩ := tw_frame hAb h𝔟 h𝔟2 hmb hΛ
  have hY : 0 < Y := lt_of_lt_of_le hc hcY
  have h𝔟1 : 1 ≤ 𝔟 := (Real.log_nonneg_iff h𝔟).1 (by linarith)
  have hD17 : (Bs + 17) * (C * (2 + Real.log 𝔪)) ≤ Real.exp (0.001 * Real.log 𝔪) := by
    have : 0 ≤ C * (2 + Real.log 𝔪) * (Bs + 17) := by positivity
    nlinarith
  refine ⟨fun s hs => ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold twB
    have : 0 ≤ 𝔪 ^ (0.93 : ℝ) * Real.exp (-(s - dExp * Real.log 𝔟) / 4) := by positivity
    linarith
  · have hKpos : 0 < 𝔪 / Y := div_pos hm hY
    rw [div_le_iff₀ hKpos, ← mul_div_assoc, le_div_iff₀ hY]
    have hBf := tw_Bflat_le (Bs := Bs) hm h𝔟 h𝔟1 hΛ1 hLM hs
    have h93 : 𝔪 ^ (0.93 : ℝ) = Real.exp (0.93 * Real.log 𝔪) := tw_rpow hm _
    have hX : 𝔪 ^ (-(0.069 : ℝ)) * 𝔪 = Real.exp (0.931 * Real.log 𝔪) := by
      rw [tw_rpow hm, ← Real.exp_log hm, ← Real.exp_add]
      congr 1
      rw [Real.log_exp]; ring
    have he1 : Real.exp (-(s - dExp * Real.log 𝔟) / 4) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have he2 : Real.exp (0.92 * Real.log 𝔪) ≤ Real.exp (0.93 * Real.log 𝔪) :=
      Real.exp_le_exp.2 (by linarith)
    have he3 : 1 ≤ Real.exp (0.92 * Real.log 𝔪) := Real.one_le_exp (by linarith)
    have hE : 0 < Real.exp (0.93 * Real.log 𝔪) := Real.exp_pos _
    have hB : twB Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s ≤ (Bs + 17) * Real.exp (0.93 * Real.log 𝔪) := by
      unfold twB
      rw [h93]
      have h1 : Real.exp (0.93 * Real.log 𝔪) * Real.exp (-(s - dExp * Real.log 𝔟) / 4) ≤
          Real.exp (0.93 * Real.log 𝔪) * 1 := mul_le_mul_of_nonneg_left he1 hE.le
      nlinarith [mul_le_mul_of_nonneg_left (he3.trans he2) hBs.le]
    have hC0 : 0 ≤ C * (2 + Real.log 𝔪) := le_trans hY.le hYC
    have hB0 : 0 ≤ twB Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s := by
      unfold twB twBflat
      have : 0 ≤ 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ^ 4 := by positivity
      have : 0 ≤ 𝔪 ^ (0.93 : ℝ) * Real.exp (-(s - dExp * Real.log 𝔟) / 4) := by positivity
      linarith
    calc twB Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s * Y
        ≤ (Bs + 17) * Real.exp (0.93 * Real.log 𝔪) * (C * (2 + Real.log 𝔪)) :=
          mul_le_mul hB hYC hY.le (by positivity)
      _ = Real.exp (0.93 * Real.log 𝔪) * ((Bs + 17) * (C * (2 + Real.log 𝔪))) := by ring
      _ ≤ Real.exp (0.93 * Real.log 𝔪) * Real.exp (0.001 * Real.log 𝔪) :=
          mul_le_mul_of_nonneg_left hD17 hE.le
      _ = 𝔪 ^ (-(0.069 : ℝ)) * 𝔪 := by rw [hX, ← Real.exp_add]; congr 1; ring
  · have hA := tw_A_ge hm h𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)
    have hAe := tw_A_eq hm h𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)
    have h1 : Real.exp (0.23 * Real.log 𝔪) ≤ twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) := by
      rw [hAe, sub_self, zero_div, sub_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    have h2 : 𝔪 ^ (0.46 : ℝ) = Real.exp (0.23 * Real.log 𝔪) ^ 2 := by
      rw [tw_rpow hm, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h2]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  · have h1 : Real.exp (0.23 * Real.log 𝔪) ≤
        twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) := by
      rw [tw_A_eq hm h𝔟, sub_self, zero_div, sub_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    have h4 : Real.exp (0.92 * Real.log 𝔪) ≤
        twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 4 := by
      rw [show (0.92 : ℝ) * Real.log 𝔪 = 4 * (0.23 * Real.log 𝔪) by ring, ← tw_exp_pow4]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h1 4
    have hJ : 𝔟 ^ (-bjExp) = Real.exp (-(Real.log 𝔟 / 320000)) := by
      rw [tw_rpow h𝔟, tw_bjExp]; congr 1; ring
    have hBf : Real.exp (-(Real.log 𝔟 / 320000)) * Real.exp (0.92 * Real.log 𝔪) ≤
        twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) := by
      unfold twBflat
      rw [hJ]
      have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(Real.log 𝔟 / 320000))).le
      linarith
    have hX : Real.exp (0.0033 * Real.log 𝔟) ≤
        𝔪 ^ (-(0.9 : ℝ)) * (Real.exp (-(Real.log 𝔟 / 320000)) * Real.exp (0.92 * Real.log 𝔪)) := by
      rw [tw_rpow hm, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [tw_rpow h𝔟]
    exact hX.trans (mul_le_mul_of_nonneg_left hBf (by positivity))

/-- The caps (20.1) [tw:caps] have the properties `CapHyp` of the step units with
`s₀ = d log 𝔟`, `K = 𝔪/Y`, `θ = (B_* + 2)𝔟^{−d/20}`, `C_B = B_* + 1`, `C_A = 2`, for
`c ≤ Y ≤ C(2 + log 𝔪)` and all large `𝔪`. -/
theorem tw_capHyp (c C Ab Bs : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab) (hBs : 0 < Bs) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 Y : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    c ≤ Y → Y ≤ C * (2 + Real.log 𝔪) →
    CapHyp (twA 𝔪 𝔟 (dExp * Real.log 𝔟)) (twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟)) (𝔪 / Y) 𝔟
      (dExp * Real.log 𝔟) (Real.log 𝔪) ((Bs + 2) * 𝔟 ^ (-(dExp / 20))) (Bs + 1) 2 := by
  have hD0 : 0 ≤ 2 * (C * (Bs + 17)) := by positivity
  refine ⟨Real.exp (1000000 * Ab + 12000000 * (2 * (C * (Bs + 17))) + 1), ?_⟩
  intro 𝔪 𝔟 Y h𝔪 h𝔟 h𝔟2 hmb hcY hYC
  have hm : 0 < 𝔪 := by linarith
  have hL := (Real.le_log_iff_exp_le hm).2 h𝔪
  exact tw_capHyp_core hc hC hAb hBs h𝔟 h𝔟2 hmb hcY hYC (by linarith)
    (tw_poly_le_exp hD0 (by nlinarith) (by linarith))

/-- (20.3) [tw:margin] beyond `CapHyp`: `B_♭ ≤ B` and `B/K ≤ 𝔪^{−.069}` from `s₀` on, and at
`s₀` the incoming margins `A(s₀)² ≥ 𝔪^{.46}` and `𝔟^{.0033} ≤ 𝔪^{−.9}B_♭(s₀)`. -/
theorem tw_margin (c C Ab Bs : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab) (hBs : 0 < Bs) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 Y : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    c ≤ Y → Y ≤ C * (2 + Real.log 𝔪) →
    (∀ s : ℝ, dExp * Real.log 𝔟 ≤ s →
      twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s ≤ twB Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s ∧
      twB Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s / (𝔪 / Y) ≤ 𝔪 ^ (-(0.069 : ℝ))) ∧
    𝔪 ^ (0.46 : ℝ) ≤ twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 2 ∧
    𝔟 ^ (0.0033 : ℝ) ≤
      𝔪 ^ (-(0.9 : ℝ)) * twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) := by
  have hD0 : 0 ≤ 2 * (C * (Bs + 17)) := by positivity
  refine ⟨Real.exp (1000000 * Ab + 12000000 * (2 * (C * (Bs + 17))) + 1), ?_⟩
  intro 𝔪 𝔟 Y h𝔪 h𝔟 h𝔟2 hmb hcY hYC
  have hm : 0 < 𝔪 := by linarith
  have hL := (Real.le_log_iff_exp_le hm).2 h𝔪
  exact tw_margin_core hc hC hAb hBs h𝔟 h𝔟2 hmb hcY hYC (by linarith)
    (tw_poly_le_exp hD0 (by nlinarith) (by linarith))

end Anderson2D.PathWarm
