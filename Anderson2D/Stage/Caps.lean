module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponents and the caps of Section 14, (14.1)

The small exponents `d, a, b_j, b_f, b_c` of Sections 14 and 15, the caps `A(s)`, `B(s)` and the
length factor `R_s^len` of (14.1), the properties `CapHyp` of the caps that Section 14 and
Proposition 9 use, and the fact that the caps have them for all large `𝔪`.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Stage

/-- `d = d₀ = 10⁻¹⁰` of §14. -/
def dExp : ℝ := 1e-10

/-- `a = 10⁻⁸/32` of §14. -/
def aExp : ℝ := 1e-8 / 32

/-- `b_j = .0001/32` of §14. -/
def bjExp : ℝ := 1e-4 / 32

/-- `b_c = .0002/32` of §15.1; the correction size is `δ = 𝔟^{−b_c}`. -/
def bcExp : ℝ := 2e-4 / 32

/-- `A(s) = K^{1/4}𝔟^{−d/1000}e^{−(s−s₀)/100} + 𝔟^a` of (14.1). -/
def capA (K 𝔟 s₀ s : ℝ) : ℝ :=
  K ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)) * Real.exp (-(s - s₀) / 100) + 𝔟 ^ aExp

/-- `B(s) = B_* + K𝔟^{−d/10}e^{−(s−s₀)/4} + 𝔟^{−b_j}A(s)⁴` of (14.1). -/
def capB (Bs K 𝔟 s₀ s : ℝ) : ℝ :=
  Bs + K * 𝔟 ^ (-(dExp / 10)) * Real.exp (-(s - s₀) / 4) + 𝔟 ^ (-bjExp) * capA K 𝔟 s₀ s ^ 4

/-- `R_s^len = max(1, 𝔟^d e^{−(s−s₀)/4})` of (14.1). -/
def capLen (𝔟 s₀ s : ℝ) : ℝ := max 1 (𝔟 ^ dExp * Real.exp (-(s - s₀) / 4))

/-- The deterministic properties of the allowances `A, B` that §14 and Proposition 9 use:
`A` decreases with `−A'/A ≤ 1/100`, `−B'/B ≤ 1/4` (in integrated form), `A ≥ 𝔟^a`,
`B ≥ 𝔟^{−b_j}A⁴`, `B ≤ θA⁴`, `B/K ≤ 𝔟^{−d/12}`, and `B ≤ C_B`, `A ≤ C_A𝔟^a` for `s ≥ 30Λ`. -/
def CapHyp (A B : ℝ → ℝ) (K 𝔟 s₀ Λ θ CB CA : ℝ) : Prop :=
  (∀ s t, s₀ ≤ s → s ≤ t → A t ≤ A s ∧ A s ≤ Real.exp ((t - s) / 100) * A t ∧
    B s ≤ Real.exp ((t - s) / 4) * B t) ∧
  (∀ s, s₀ ≤ s → 𝔟 ^ aExp ≤ A s ∧ 𝔟 ^ (-bjExp) * A s ^ 4 ≤ B s ∧ B s ≤ θ * A s ^ 4 ∧
    B s ≤ K * 𝔟 ^ (-(dExp / 12))) ∧
  (∀ s, 30 * Λ ≤ s → B s ≤ CB ∧ A s ≤ CA * 𝔟 ^ aExp)

/-! ### Auxiliary estimates -/

/-- The exponent `d` of §14 as a quotient of numerals. -/
private theorem caps_dExp : dExp = 1 / 10 ^ 10 := by norm_num [dExp]

/-- The exponent `a` of §14 as a quotient of numerals. -/
private theorem caps_aExp : aExp = 1 / 3200000000 := by norm_num [aExp]

/-- The exponent `b_j` of §14 as a quotient of numerals. -/
private theorem caps_bjExp : bjExp = 1 / 320000 := by norm_num [bjExp]

/-- `A(s)` of (14.1) [wa:caps] with its powers of `𝔟` and `K` written as exponentials. -/
private theorem caps_capA_eq {K 𝔟 : ℝ} (hK : 0 < K) (h𝔟 : 0 < 𝔟) (s₀ s : ℝ) :
    capA K 𝔟 s₀ s = Real.exp (Real.log K / 4 - Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 100) +
      Real.exp (Real.log 𝔟 / 3200000000) := by
  unfold capA
  rw [Real.rpow_def_of_pos hK, Real.rpow_def_of_pos h𝔟, Real.rpow_def_of_pos h𝔟,
    ← Real.exp_add, ← Real.exp_add, caps_dExp, caps_aExp]
  congr 2 <;> ring

/-- `B(s)` of (14.1) [wa:caps] with its powers of `𝔟` and `K` written as exponentials. -/
private theorem caps_capB_eq {Bs K 𝔟 : ℝ} (hK : 0 < K) (h𝔟 : 0 < 𝔟) (s₀ s : ℝ) :
    capB Bs K 𝔟 s₀ s = Bs + Real.exp (Real.log K - Real.log 𝔟 / 10 ^ 11 - (s - s₀) / 4) +
      Real.exp (-(Real.log 𝔟 / 320000)) * capA K 𝔟 s₀ s ^ 4 := by
  have h1 : K * 𝔟 ^ (-(dExp / 10)) * Real.exp (-(s - s₀) / 4) =
      Real.exp (Real.log K - Real.log 𝔟 / 10 ^ 11 - (s - s₀) / 4) := by
    conv_lhs => rw [← Real.exp_log hK]
    rw [Real.rpow_def_of_pos h𝔟, ← Real.exp_add, ← Real.exp_add, caps_dExp]
    congr 1; ring
  have h2 : 𝔟 ^ (-bjExp) = Real.exp (-(Real.log 𝔟 / 320000)) := by
    rw [Real.rpow_def_of_pos h𝔟, caps_bjExp]
    congr 1; ring
  unfold capB
  rw [h1, h2]

/-- `A` of (14.1) [wa:caps] is nonincreasing in `s`. -/
private theorem caps_capA_anti {K 𝔟 : ℝ} (hK : 0 ≤ K) (h𝔟 : 0 < 𝔟) (s₀ : ℝ) {s t : ℝ}
    (hst : s ≤ t) : capA K 𝔟 s₀ t ≤ capA K 𝔟 s₀ s := by
  unfold capA
  gcongr

/-- Integrated form of `−A'/A ≤ 1/100` for `A` of (14.1) [wa:caps]. -/
private theorem caps_capA_rate {K 𝔟 : ℝ} (h𝔟 : 0 < 𝔟) (s₀ : ℝ) {s t : ℝ}
    (hst : s ≤ t) : capA K 𝔟 s₀ s ≤ Real.exp ((t - s) / 100) * capA K 𝔟 s₀ t := by
  have h1 : Real.exp (-(s - s₀) / 100) =
      Real.exp ((t - s) / 100) * Real.exp (-(t - s₀) / 100) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 ≤ Real.exp ((t - s) / 100) := Real.one_le_exp (by linarith)
  have hP : 0 ≤ 𝔟 ^ aExp := by positivity
  have h3 : 1 * 𝔟 ^ aExp ≤ Real.exp ((t - s) / 100) * 𝔟 ^ aExp :=
    mul_le_mul_of_nonneg_right h2 hP
  unfold capA
  rw [h1]
  nlinarith [h3]

/-- Integrated form of `−B'/B ≤ 1/4` for `B` of (14.1) [wa:caps]. -/
private theorem caps_capB_rate {Bs K 𝔟 : ℝ} (hBs : 0 ≤ Bs) (hK : 0 ≤ K) (h𝔟 : 0 < 𝔟)
    (s₀ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    capB Bs K 𝔟 s₀ s ≤ Real.exp ((t - s) / 4) * capB Bs K 𝔟 s₀ t := by
  have h1 : Real.exp (-(s - s₀) / 4) =
      Real.exp ((t - s) / 4) * Real.exp (-(t - s₀) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 ≤ Real.exp ((t - s) / 4) := Real.one_le_exp (by linarith)
  have hA := caps_capA_rate (K := K) h𝔟 s₀ hst
  have hA0 : 0 ≤ capA K 𝔟 s₀ s := by unfold capA; positivity
  have hA4 : capA K 𝔟 s₀ s ^ 4 ≤ Real.exp ((t - s) / 4) * capA K 𝔟 s₀ t ^ 4 := by
    have h5 : capA K 𝔟 s₀ s ^ 4 ≤ (Real.exp ((t - s) / 100) * capA K 𝔟 s₀ t) ^ 4 :=
      pow_le_pow_left₀ hA0 hA 4
    have h6 : Real.exp ((t - s) / 100) ^ 4 ≤ Real.exp ((t - s) / 4) := by
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    have h7 : 0 ≤ capA K 𝔟 s₀ t ^ 4 := by positivity
    calc capA K 𝔟 s₀ s ^ 4 ≤ (Real.exp ((t - s) / 100) * capA K 𝔟 s₀ t) ^ 4 := h5
      _ = Real.exp ((t - s) / 100) ^ 4 * capA K 𝔟 s₀ t ^ 4 := mul_pow _ _ _
      _ ≤ Real.exp ((t - s) / 4) * capA K 𝔟 s₀ t ^ 4 := mul_le_mul_of_nonneg_right h6 h7
  have hb : 0 ≤ 𝔟 ^ (-bjExp) := by positivity
  have hc : 0 ≤ K * 𝔟 ^ (-(dExp / 10)) := by positivity
  have h3 : 1 * Bs ≤ Real.exp ((t - s) / 4) * Bs := mul_le_mul_of_nonneg_right h2 hBs
  have h4 : 𝔟 ^ (-bjExp) * capA K 𝔟 s₀ s ^ 4 ≤
      𝔟 ^ (-bjExp) * (Real.exp ((t - s) / 4) * capA K 𝔟 s₀ t ^ 4) :=
    mul_le_mul_of_nonneg_left hA4 hb
  unfold capB
  rw [h1]
  nlinarith [h3, h4]

/-- `(x + y)⁴ ≤ 8(x⁴ + y⁴)` for nonnegative `x, y`. -/
private theorem caps_pow4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  nlinarith [mul_nonneg (sq_nonneg (x - y))
    (by positivity : 0 ≤ 7 * x ^ 2 + 10 * x * y + 7 * y ^ 2)]

/-- `B ≤ θA⁴` with `θ = (B_* + 2)𝔟^{−d/20}` for the caps (14.1) [wa:caps]; needs `𝔟 ≥ 1`. -/
private theorem caps_B_le_theta {Bs K 𝔟 s₀ s : ℝ} (hBs : 0 < Bs) (hK : 0 < K) (h𝔟 : 0 < 𝔟)
    (hL : 0 ≤ Real.log 𝔟) (hs : s₀ ≤ s) :
    capB Bs K 𝔟 s₀ s ≤ (Bs + 2) * 𝔟 ^ (-(dExp / 20)) * capA K 𝔟 s₀ s ^ 4 := by
  have hQ : 𝔟 ^ (-(dExp / 20)) = Real.exp (-(Real.log 𝔟 / 200000000000)) := by
    rw [Real.rpow_def_of_pos h𝔟, caps_dExp]; congr 1; ring
  have hX4 : Real.exp (Real.log K / 4 - Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 100) ^ 4 =
      Real.exp (Real.log K - 4 * Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 25) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hP4 : Real.exp (Real.log 𝔟 / 3200000000) ^ 4 = Real.exp (4 * Real.log 𝔟 / 3200000000) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hXnn : 0 ≤ Real.exp (Real.log K / 4 - Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 100) :=
    (Real.exp_pos _).le
  have hPnn : 0 ≤ Real.exp (Real.log 𝔟 / 3200000000) := (Real.exp_pos _).le
  have hAe := caps_capA_eq hK h𝔟 s₀ s
  have hXA : Real.exp (Real.log K / 4 - Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 100) ^ 4 ≤
      capA K 𝔟 s₀ s ^ 4 := by
    rw [hAe]; exact pow_le_pow_left₀ hXnn (le_add_of_nonneg_right hPnn) 4
  have hPA : Real.exp (Real.log 𝔟 / 3200000000) ^ 4 ≤ capA K 𝔟 s₀ s ^ 4 := by
    rw [hAe]; exact pow_le_pow_left₀ hPnn (le_add_of_nonneg_left hXnn) 4
  have hQpos : 0 < Real.exp (-(Real.log 𝔟 / 200000000000)) := Real.exp_pos _
  have h1 : 1 ≤ Real.exp (-(Real.log 𝔟 / 200000000000)) * capA K 𝔟 s₀ s ^ 4 := by
    have : 1 ≤ Real.exp (-(Real.log 𝔟 / 200000000000)) *
        Real.exp (Real.log 𝔟 / 3200000000) ^ 4 := by
      rw [hP4, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    exact this.trans (mul_le_mul_of_nonneg_left hPA hQpos.le)
  have h2 : Real.exp (Real.log K - Real.log 𝔟 / 10 ^ 11 - (s - s₀) / 4) ≤
      Real.exp (-(Real.log 𝔟 / 200000000000)) * capA K 𝔟 s₀ s ^ 4 := by
    have : Real.exp (Real.log K - Real.log 𝔟 / 10 ^ 11 - (s - s₀) / 4) ≤
        Real.exp (-(Real.log 𝔟 / 200000000000)) *
          Real.exp (Real.log K / 4 - Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 100) ^ 4 := by
      rw [hX4, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    exact this.trans (mul_le_mul_of_nonneg_left hXA hQpos.le)
  have h3 : Real.exp (-(Real.log 𝔟 / 320000)) * capA K 𝔟 s₀ s ^ 4 ≤
      Real.exp (-(Real.log 𝔟 / 200000000000)) * capA K 𝔟 s₀ s ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.exp_le_exp.2 (by linarith)
  rw [caps_capB_eq hK h𝔟, hQ]
  nlinarith [mul_le_mul_of_nonneg_left h1 hBs.le]

/-- `B ≤ K𝔟^{−d/12}` for the caps (14.1) [wa:caps], given `K𝔟^{−d/12} ≥ 4(B_* + 8)` and
`log 𝔟 ≥ 10¹³`. -/
private theorem caps_B_le_K {Bs K 𝔟 s₀ s : ℝ} (hBs : 0 < Bs) (hK : 0 < K) (h𝔟 : 0 < 𝔟)
    (hL : 10 ^ 13 ≤ Real.log 𝔟) (hY : 4 * (Bs + 8) ≤ K * 𝔟 ^ (-(dExp / 12))) (hs : s₀ ≤ s) :
    capB Bs K 𝔟 s₀ s ≤ K * 𝔟 ^ (-(dExp / 12)) := by
  have hYe : K * 𝔟 ^ (-(dExp / 12)) = Real.exp (Real.log K - Real.log 𝔟 / 120000000000) := by
    conv_lhs => rw [← Real.exp_log hK]
    rw [Real.rpow_def_of_pos h𝔟, ← Real.exp_add, caps_dExp]; congr 1; ring
  have ht : 0 ≤ s - s₀ := by linarith
  have hX4 : Real.exp (Real.log K / 4 - Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 100) ^ 4 =
      Real.exp (Real.log K - 4 * Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 25) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hP4 : Real.exp (Real.log 𝔟 / 3200000000) ^ 4 = Real.exp (4 * Real.log 𝔟 / 3200000000) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hXnn : 0 ≤ Real.exp (Real.log K / 4 - Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 100) :=
    (Real.exp_pos _).le
  have hPnn : 0 ≤ Real.exp (Real.log 𝔟 / 3200000000) := (Real.exp_pos _).le
  have hA4 : capA K 𝔟 s₀ s ^ 4 ≤ 8 * (Real.exp (Real.log K - 4 * Real.log 𝔟 / 10 ^ 13 -
      (s - s₀) / 25) + Real.exp (4 * Real.log 𝔟 / 3200000000)) := by
    rw [caps_capA_eq hK h𝔟 s₀ s]
    have := caps_pow4 hXnn hPnn
    rwa [hX4, hP4] at this
  have hmid : 4 * Real.exp (Real.log K - Real.log 𝔟 / 10 ^ 11 - (s - s₀) / 4) ≤
      K * 𝔟 ^ (-(dExp / 12)) := by
    have e : K * 𝔟 ^ (-(dExp / 12)) =
        Real.exp (Real.log K - Real.log 𝔟 / 10 ^ 11 - (s - s₀) / 4) *
          Real.exp (Real.log 𝔟 / 600000000000 + (s - s₀) / 4) := by
      rw [hYe, ← Real.exp_add]; congr 1; ring
    have h4 : 4 ≤ Real.exp (Real.log 𝔟 / 600000000000 + (s - s₀) / 4) := by
      have := Real.add_one_le_exp (Real.log 𝔟 / 600000000000 + (s - s₀) / 4)
      linarith
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h4
      (Real.exp_pos (Real.log K - Real.log 𝔟 / 10 ^ 11 - (s - s₀) / 4)).le]
  have hX : 32 * (Real.exp (-(Real.log 𝔟 / 320000)) *
      Real.exp (Real.log K - 4 * Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 25)) ≤
      K * 𝔟 ^ (-(dExp / 12)) := by
    have e : K * 𝔟 ^ (-(dExp / 12)) = Real.exp (-(Real.log 𝔟 / 320000)) *
        Real.exp (Real.log K - 4 * Real.log 𝔟 / 10 ^ 13) *
        Real.exp (Real.log 𝔟 / 320000 + 4 * Real.log 𝔟 / 10 ^ 13 -
          Real.log 𝔟 / 120000000000) := by
      rw [hYe, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h32 : 32 ≤ Real.exp (Real.log 𝔟 / 320000 + 4 * Real.log 𝔟 / 10 ^ 13 -
        Real.log 𝔟 / 120000000000) := by
      have := Real.add_one_le_exp (Real.log 𝔟 / 320000 + 4 * Real.log 𝔟 / 10 ^ 13 -
        Real.log 𝔟 / 120000000000)
      linarith
    have hle : Real.exp (-(Real.log 𝔟 / 320000)) *
        Real.exp (Real.log K - 4 * Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 25) ≤
        Real.exp (-(Real.log 𝔟 / 320000)) * Real.exp (Real.log K - 4 * Real.log 𝔟 / 10 ^ 13) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    have hpos : 0 < Real.exp (-(Real.log 𝔟 / 320000)) *
        Real.exp (Real.log K - 4 * Real.log 𝔟 / 10 ^ 13) := by positivity
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h32 hpos.le]
  have hP : Real.exp (-(Real.log 𝔟 / 320000)) * Real.exp (4 * Real.log 𝔟 / 3200000000) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
  have hT : Real.exp (-(Real.log 𝔟 / 320000)) * capA K 𝔟 s₀ s ^ 4 ≤
      Real.exp (-(Real.log 𝔟 / 320000)) * (8 * (Real.exp (Real.log K -
        4 * Real.log 𝔟 / 10 ^ 13 - (s - s₀) / 25) + Real.exp (4 * Real.log 𝔟 / 3200000000))) :=
    mul_le_mul_of_nonneg_left hA4 (Real.exp_pos _).le
  rw [caps_capB_eq hK h𝔟]
  nlinarith [hT, hP, hX, hmid, hY]

/-- For `s ≥ 30 log 𝔪` and `s₀ = d log 𝔟`: `B ≤ B_* + 1` and `A ≤ 2𝔟^a` for the caps (14.1)
[wa:caps], when `K ≤ 𝔪`, `log 𝔟 ≥ 10¹³` and `log 𝔟 ≤ log 𝔪 + 1`. -/
private theorem caps_late_bounds {Bs K 𝔟 M s : ℝ} (hK : 0 < K) (h𝔟 : 0 < 𝔟)
    (hL : 10 ^ 13 ≤ Real.log 𝔟) (hκ : Real.log K ≤ M)
    (hLM : Real.log 𝔟 ≤ M + 1) (hs : 30 * M ≤ s) :
    capB Bs K 𝔟 (dExp * Real.log 𝔟) s ≤ Bs + 1 ∧
      capA K 𝔟 (dExp * Real.log 𝔟) s ≤ 2 * 𝔟 ^ aExp := by
  have ht : 29 * M ≤ s - dExp * Real.log 𝔟 := by rw [caps_dExp]; linarith
  have hPe : 𝔟 ^ aExp = Real.exp (Real.log 𝔟 / 3200000000) := by
    rw [Real.rpow_def_of_pos h𝔟, caps_aExp]; congr 1; ring
  have hP4 : Real.exp (Real.log 𝔟 / 3200000000) ^ 4 = Real.exp (4 * Real.log 𝔟 / 3200000000) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hX : Real.exp (Real.log K / 4 - Real.log 𝔟 / 10 ^ 13 - (s - dExp * Real.log 𝔟) / 100) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  have hP1 : 1 ≤ Real.exp (Real.log 𝔟 / 3200000000) := Real.one_le_exp (by linarith)
  have hAe := caps_capA_eq hK h𝔟 (dExp * Real.log 𝔟) s
  have hA2 : capA K 𝔟 (dExp * Real.log 𝔟) s ≤ 2 * Real.exp (Real.log 𝔟 / 3200000000) := by
    rw [hAe]; linarith
  have hA0 : 0 ≤ capA K 𝔟 (dExp * Real.log 𝔟) s := by rw [hAe]; positivity
  refine ⟨?_, by rw [hPe]; exact hA2⟩
  have h2e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmid : 2 * Real.exp (Real.log K - Real.log 𝔟 / 10 ^ 11 -
      (s - dExp * Real.log 𝔟) / 4) ≤ 1 := by
    have h1 : Real.exp 1 * Real.exp (Real.log K - Real.log 𝔟 / 10 ^ 11 -
        (s - dExp * Real.log 𝔟) / 4) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2e
      (Real.exp_pos (Real.log K - Real.log 𝔟 / 10 ^ 11 - (s - dExp * Real.log 𝔟) / 4)).le]
  have hy : 32 ≤ Real.exp (-(-(Real.log 𝔟 / 320000) + 4 * Real.log 𝔟 / 3200000000)) := by
    have := Real.add_one_le_exp (-(-(Real.log 𝔟 / 320000) + 4 * Real.log 𝔟 / 3200000000))
    linarith
  have hy1 : 32 * Real.exp (-(Real.log 𝔟 / 320000) + 4 * Real.log 𝔟 / 3200000000) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hy
      (Real.exp_pos (-(Real.log 𝔟 / 320000) + 4 * Real.log 𝔟 / 3200000000)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    exact h1
  have hT : Real.exp (-(Real.log 𝔟 / 320000)) * capA K 𝔟 (dExp * Real.log 𝔟) s ^ 4 ≤
      16 * Real.exp (-(Real.log 𝔟 / 320000) + 4 * Real.log 𝔟 / 3200000000) := by
    have h5 : capA K 𝔟 (dExp * Real.log 𝔟) s ^ 4 ≤
        (2 * Real.exp (Real.log 𝔟 / 3200000000)) ^ 4 := pow_le_pow_left₀ hA0 hA2 4
    have h6 : (2 * Real.exp (Real.log 𝔟 / 3200000000)) ^ 4 =
        16 * Real.exp (4 * Real.log 𝔟 / 3200000000) := by rw [mul_pow, hP4]; norm_num
    rw [h6] at h5
    have := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-(Real.log 𝔟 / 320000))).le
    calc _ ≤ _ := this
      _ = _ := by rw [Real.exp_add]; ring
  rw [caps_capB_eq hK h𝔟]
  nlinarith [hT, hmid, hy1]

/-- The caps (14.1) have the properties `CapHyp` with `s₀ = d log 𝔟`, `Λ = log 𝔪`,
`θ = (B_* + 2)𝔟^{−d/20}`, `C_B = B_* + 1`, `C_A = 2`, for `𝔪^{1/2} ≤ K ≤ 𝔪` and all large `𝔪`. -/
theorem caps_capHyp (Bs Ab : ℝ) (hBs : 0 < Bs) (hAb : 1 ≤ Ab) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 K : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    𝔪 ^ (1 / 2 : ℝ) ≤ K → K ≤ 𝔪 →
    CapHyp (capA K 𝔟 (dExp * Real.log 𝔟)) (capB Bs K 𝔟 (dExp * Real.log 𝔟)) K 𝔟
      (dExp * Real.log 𝔟) (Real.log 𝔪) ((Bs + 2) * 𝔟 ^ (-(dExp / 20))) (Bs + 1) 2 := by
  refine ⟨Real.exp (Ab * 10 ^ 13 + 16 * (Bs + 8)), ?_⟩
  intro 𝔪 𝔟 K h𝔪 h𝔟 h𝔟2 h𝔪𝔟 hK1 hK2
  have h𝔪pos : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪
  have hM : Ab * 10 ^ 13 + 16 * (Bs + 8) ≤ Real.log 𝔪 :=
    (Real.le_log_iff_exp_le h𝔪pos).2 h𝔪
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪pos _) hK1
  have hML : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪pos h𝔪𝔟
    rwa [Real.log_rpow h𝔟] at this
  have hLM : Real.log 𝔟 ≤ Real.log 𝔪 + 1 := by
    have := Real.log_le_log h𝔟 h𝔟2
    rw [Real.log_mul (by norm_num) h𝔪pos.ne'] at this
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hκ1 : Real.log 𝔪 / 2 ≤ Real.log K := by
    have := Real.log_le_log (Real.rpow_pos_of_pos h𝔪pos _) hK1
    rw [Real.log_rpow h𝔪pos] at this
    linarith
  have hκ2 : Real.log K ≤ Real.log 𝔪 := Real.log_le_log hKpos hK2
  have hAb0 : 0 < Ab := by linarith
  have hL : 10 ^ 13 ≤ Real.log 𝔟 := by
    have h1 : Ab * 10 ^ 13 ≤ Ab * Real.log 𝔟 := by nlinarith [hBs]
    exact le_of_mul_le_mul_left h1 hAb0
  have h𝔟1 : 1 ≤ 𝔟 := (Real.log_nonneg_iff h𝔟).1 (by linarith)
  have hY : 4 * (Bs + 8) ≤ K * 𝔟 ^ (-(dExp / 12)) := by
    have hYe : K * 𝔟 ^ (-(dExp / 12)) = Real.exp (Real.log K - Real.log 𝔟 / 120000000000) := by
      conv_lhs => rw [← Real.exp_log hKpos]
      rw [Real.rpow_def_of_pos h𝔟, ← Real.exp_add, caps_dExp]; congr 1; ring
    rw [hYe]
    have := Real.add_one_le_exp (Real.log 𝔪 / 4)
    have h2 : Real.exp (Real.log 𝔪 / 4) ≤ Real.exp (Real.log K - Real.log 𝔟 / 120000000000) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  refine ⟨fun s t hs hst => ⟨caps_capA_anti hKpos.le h𝔟 _ hst, caps_capA_rate h𝔟 _ hst,
    caps_capB_rate hBs.le hKpos.le h𝔟 _ hst⟩, fun s hs => ⟨?_, ?_, ?_, ?_⟩, fun s hs => ?_⟩
  · unfold capA
    exact le_add_of_nonneg_left (by positivity)
  · unfold capB
    have : 0 ≤ Bs + K * 𝔟 ^ (-(dExp / 10)) * Real.exp (-(s - dExp * Real.log 𝔟) / 4) := by
      positivity
    linarith
  · exact caps_B_le_theta hBs hKpos h𝔟 (by linarith) hs
  · exact caps_B_le_K hBs hKpos h𝔟 hL hY hs
  · exact caps_late_bounds hKpos h𝔟 hL hκ2 hLM hs

end Anderson2D.Stage
