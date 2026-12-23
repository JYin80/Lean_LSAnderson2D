module

public import Anderson2D.Variation.Closure
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Link objects and length profiles, §§43–44

The link objects of (43.10) (entropy `ℋ`, loss `𝒫`, energy `d(w)`), the length profiles
`u(r) = r²ψ(log₂ r − b)` of (43.11) with their doubling and the two-leg estimate (43.14), the tail
`ξ` and the clip `Δ` of (43.21), and the profile `Q(r) = r²ψ(r)` of (44.1) with its comparison.
-/

@[expose] public section

open MeasureTheory Matrix Complex Finset
open Anderson2D.Transmission
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

section Links

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `L(q) = log(1 + Aq/(1 + q))` of (43.10). -/
def logL (A q : ℝ) : ℝ := Real.log (1 + A * q / (1 + q))

/-- `a_{ik} = h_{ik} + A^{-1}`, with `h_{ik} = wH (scatW S) i k` of (43.10). -/
def clipA (A : ℝ) (S : Matrix ι ι ℂ) (i k : ι) : ℝ := wH (scatW S) i k + A⁻¹

/-- `d(w) = Σ_{ik} W_{ik} w_{ik}` of (43.10). -/
def wEnergy (S : Matrix ι ι ℂ) (w : ι → ι → ℝ) : ℝ := ∑ i, ∑ k, scatW S i k * w i k

/-- `ℋ(w) = Σ_{ik} W_{ik} w_{ik} L(q_{ik})`, with `q_{ik} = wQ (scatW S) i k` of (43.10). -/
def entropyH (A : ℝ) (S : Matrix ι ι ℂ) (w : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ k, scatW S i k * w i k * logL A (wQ (scatW S) i k)

/-- The loss `𝒫(w)` of (43.10): both logarithmic losses of the draws `i, k` from the
row `j`. -/
def lossP (A : ℝ) (S : Matrix ι ι ℂ) (w : ι → ι → ℝ) : ℝ :=
  ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
    (w i k * Real.posLog (min (clipA A S i j) (clipA A S j k) /
        (clipA A S i k + clipA A S i j * clipA A S j k)) +
      w i j * Real.posLog (clipA A S i j / clipA A S j k))

end Links

/-! ### Length profiles of (43.11) and (43.21) -/

/-- `u(r) = r² ψ(log₂ r − b)` for `r > 0` and `u(0) = 0`, (43.11). -/
def profU (ψ : ℝ → ℝ) (b r : ℝ) : ℝ := if 0 < r then r ^ 2 * ψ (Real.logb 2 r - b) else 0

/-- A strictly positive profile `ψ ≤ 1` whose logarithm is `β`-Lipschitz, §43.2.1. -/
structure IsLogLip (β : ℝ) (ψ : ℝ → ℝ) : Prop where
  /-- `ψ > 0`. -/
  pos : ∀ v, 0 < ψ v
  /-- `ψ ≤ 1`. -/
  le_one : ∀ v, ψ v ≤ 1
  /-- `|log ψ(u) − log ψ(v)| ≤ β|u − v|`. -/
  lip : ∀ u v, |Real.log (ψ u) - Real.log (ψ v)| ≤ β * |u - v|

/-- `ξ = sup {ψ(v) : 0 ≤ s ≤ t₀, v ≥ log₂ L₀ − b(s)}` of (43.11). -/
def profTail (ψ b : ℝ → ℝ) (L₀ t₀ : ℝ) : ℝ :=
  sSup (ψ '' {v | ∃ s ∈ Set.Icc 0 t₀, Real.logb 2 L₀ - b s ≤ v})

/-- `Δ = sup ψ_s(r)(min(1, r/R_m) + min(1, r_*(s)/r))` of (43.21). -/
def clipDelta (ψ b rs : ℝ → ℝ) (Rm t₀ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => ψ (Real.logb 2 p.2 - b p.1) *
    (min 1 (p.2 / Rm) + min 1 (rs p.1 / p.2))) '' (Set.Icc 0 t₀ ×ˢ Set.Ioi 0))

/-! ### Estimates behind the length-profile lemmas -/

section Estimates

/-- `u(r) = r² ψ(log₂ r − b)` also at `r = 0`. -/
private theorem profU_of_nonneg (ψ : ℝ → ℝ) (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    profU ψ b r = r ^ 2 * ψ (Real.logb 2 r - b) := by
  rcases hr.eq_or_lt with h | h
  · simp [profU, ← h]
  · simp [profU, h]

/-- `u ≥ 0` for a positive profile. -/
private theorem profU_nonneg {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b r : ℝ) :
    0 ≤ profU ψ b r := by
  unfold profU
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (hψ.pos _).le
  · exact le_rfl

/-- `ψ(u) ≤ ψ(v) e^{β|u − v|}` for a profile with `β`-Lipschitz logarithm. -/
private theorem isLogLip_le_mul_exp {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (u v : ℝ) :
    ψ u ≤ ψ v * Real.exp (β * |u - v|) := by
  have h := (abs_le.mp (hψ.lip u v)).2
  calc ψ u = Real.exp (Real.log (ψ u)) := (Real.exp_log (hψ.pos u)).symm
    _ ≤ Real.exp (Real.log (ψ v) + β * |u - v|) := Real.exp_le_exp.mpr (by linarith)
    _ = ψ v * Real.exp (β * |u - v|) := by rw [Real.exp_add, Real.exp_log (hψ.pos v)]

/-- The Lipschitz bound in the variables `log r`, `log r'`: with `δ = β/log 2`,
`ψ(log₂ r' − b) ≤ ψ(log₂ r − b) e^{δ|log r' − log r|}`. -/
private theorem profile_ratio {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b r r' : ℝ) :
    ψ (Real.logb 2 r' - b) ≤
      ψ (Real.logb 2 r - b) * Real.exp (β / Real.log 2 * |Real.log r' - Real.log r|) := by
  have h := isLogLip_le_mul_exp hψ (Real.logb 2 r' - b) (Real.logb 2 r - b)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : β * |Real.logb 2 r' - b - (Real.logb 2 r - b)| =
      β / Real.log 2 * |Real.log r' - Real.log r| := by
    rw [show Real.logb 2 r' - b - (Real.logb 2 r - b) =
      (Real.log r' - Real.log r) / Real.log 2 by unfold Real.logb; ring, abs_div, abs_of_pos hl]
    ring
  rwa [e] at h

/-- If `s' ≤ sE` and `s ≤ s'E` with `E ≥ 1` then `|s' − s| ≤ s(E − 1)`. -/
private theorem abs_sub_le_of_ratio {s s' E : ℝ} (hs : 0 ≤ s) (hE : 1 ≤ E) (h1 : s' ≤ s * E)
    (h2 : s ≤ s' * E) : |s' - s| ≤ s * (E - 1) := by
  rw [abs_le]
  refine ⟨?_, by nlinarith⟩
  have hE0 : 0 < E := by linarith
  have h3 : (s - s') * E ≤ s * (E - 1) * E := by
    nlinarith [mul_nonneg hs (sq_nonneg (E - 1))]
  have := le_of_mul_le_mul_right h3 hE0
  linarith

/-- The square-root form of `abs_sub_le_of_ratio` for a ratio bounded by `e^{2t}`. -/
private theorem abs_sqrt_sub_le {a a' t : ℝ} (ha : 0 < a) (ha' : 0 < a') (ht : 0 ≤ t)
    (h1 : a' ≤ a * Real.exp (t + t)) (h2 : a ≤ a' * Real.exp (t + t)) :
    |Real.sqrt a' - Real.sqrt a| ≤ Real.sqrt a * (Real.exp t - 1) := by
  have e : Real.exp (t + t) = Real.exp t ^ 2 := by rw [sq, Real.exp_add]
  rw [e] at h1 h2
  have hE : 0 ≤ Real.exp t := (Real.exp_pos t).le
  have h1' : Real.sqrt a' ≤ Real.sqrt a * Real.exp t := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt ha.le]; exact h1
  have h2' : Real.sqrt a ≤ Real.sqrt a' * Real.exp t := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt ha'.le]; exact h2
  exact abs_sub_le_of_ratio (Real.sqrt_nonneg a) (Real.one_le_exp ht) h1' h2'

/-- `e^t − 1 ≤ t e^t`. -/
private theorem exp_sub_one_le_mul (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h := Real.add_one_le_exp (-t)
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
  nlinarith

/-- `e^{−L}(e^{εL} − 1) ≤ 2ε` for `L ≥ 0` and `0 ≤ ε ≤ 1/2`. -/
private theorem exp_neg_mul_exp_sub_one_le {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 2) : Real.exp (-L) * (Real.exp (ε * L) - 1) ≤ 2 * ε := by
  have h1 := exp_sub_one_le_mul (ε * L)
  have h4 : Real.exp (-L) * Real.exp (ε * L) ≤ Real.exp (-(L / 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h5 : L * Real.exp (-(L / 2)) ≤ 2 := by
    have h := Real.add_one_le_exp (L / 2)
    have h2 : Real.exp (-(L / 2)) * Real.exp (L / 2) = 1 := by rw [← Real.exp_add]; simp
    have h6 := mul_le_mul_of_nonneg_left (show L ≤ 2 * Real.exp (L / 2) by linarith)
      (Real.exp_pos (-(L / 2))).le
    nlinarith
  have hεL : 0 ≤ ε * L := mul_nonneg hε hL
  calc Real.exp (-L) * (Real.exp (ε * L) - 1)
      ≤ Real.exp (-L) * (ε * L * Real.exp (ε * L)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = ε * L * (Real.exp (-L) * Real.exp (ε * L)) := by ring
    _ ≤ ε * L * Real.exp (-(L / 2)) := mul_le_mul_of_nonneg_left h4 hεL
    _ = ε * (L * Real.exp (-(L / 2))) := by ring
    _ ≤ ε * 2 := mul_le_mul_of_nonneg_left h5 hε
    _ = 2 * ε := by ring

/-- `e^{2L}(e^{εL} − 1) ≤ 8ε` for `L ≥ 0` with `e^L ≤ 2` and `0 ≤ ε ≤ 1`. -/
private theorem exp_two_mul_exp_sub_one_le {L ε : ℝ} (hL : 0 ≤ L) (hL2 : Real.exp L ≤ 2)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) : Real.exp (2 * L) * (Real.exp (ε * L) - 1) ≤ 8 * ε := by
  have hL1 : L ≤ 1 := by linarith [Real.add_one_le_exp L]
  have hE : Real.exp (ε * L) ≤ 2 :=
    le_trans (Real.exp_le_exp.mpr (by nlinarith)) hL2
  have h1 := exp_sub_one_le_mul (ε * L)
  have h2 : Real.exp (ε * L) - 1 ≤ 2 * ε := by
    calc Real.exp (ε * L) - 1 ≤ ε * L * Real.exp (ε * L) := h1
      _ ≤ ε * 1 * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL1 hε) hE (Real.exp_pos _).le (by positivity)
      _ = 2 * ε := by ring
  have h3 : Real.exp (2 * L) ≤ 4 := by
    rw [two_mul, Real.exp_add]
    nlinarith [Real.exp_pos L]
  have h4 : 0 ≤ Real.exp (ε * L) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hε hL)]
  calc Real.exp (2 * L) * (Real.exp (ε * L) - 1) ≤ 4 * (2 * ε) :=
        mul_le_mul h3 h2 h4 (by norm_num)
    _ = 8 * ε := by ring

/-- For `0 < r₂ ≤ r₁` and `0 ≤ δ ≤ 1/2`:
`r₂ (e^{(δ/2)|log r₂ − log r₁|} − 1) ≤ δ r₁`. -/
private theorem radial_half {δ r₁ r₂ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hr₂ : 0 < r₂)
    (h21 : r₂ ≤ r₁) :
    r₂ * (Real.exp (δ / 2 * |Real.log r₂ - Real.log r₁|) - 1) ≤ δ * r₁ := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₂ h21
  have hL : 0 ≤ Real.log r₁ - Real.log r₂ := sub_nonneg.mpr (Real.log_le_log hr₂ h21)
  have habs : |Real.log r₂ - Real.log r₁| = Real.log r₁ - Real.log r₂ := by
    rw [abs_sub_comm, abs_of_nonneg hL]
  have hexp : Real.exp (-(Real.log r₁ - Real.log r₂)) = r₂ / r₁ := by
    rw [show -(Real.log r₁ - Real.log r₂) = Real.log r₂ - Real.log r₁ by ring, Real.exp_sub,
      Real.exp_log hr₂, Real.exp_log hr₁]
  have hr₂e : r₂ = r₁ * Real.exp (-(Real.log r₁ - Real.log r₂)) := by
    rw [hexp]; field_simp
  have key := exp_neg_mul_exp_sub_one_le hL (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ 1 / 2)
  rw [habs]
  calc r₂ * (Real.exp (δ / 2 * (Real.log r₁ - Real.log r₂)) - 1)
      = r₁ * Real.exp (-(Real.log r₁ - Real.log r₂)) *
          (Real.exp (δ / 2 * (Real.log r₁ - Real.log r₂)) - 1) := by rw [← hr₂e]
    _ = r₁ * (Real.exp (-(Real.log r₁ - Real.log r₂)) *
          (Real.exp (δ / 2 * (Real.log r₁ - Real.log r₂)) - 1)) := by ring
    _ ≤ r₁ * (2 * (δ / 2)) := mul_le_mul_of_nonneg_left key hr₁.le
    _ = δ * r₁ := by ring

/-- For `0 < r₃ ≤ 2 r₁` and `0 ≤ δ ≤ 1/2`:
`r₃² (e^{δ|log r₃ − log r₁|} − 1) ≤ 8 δ r₁²`. -/
private theorem radial_two {δ r₁ r₃ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hr₁ : 0 < r₁)
    (hr₃ : 0 < r₃) (h31 : r₃ ≤ 2 * r₁) :
    r₃ ^ 2 * (Real.exp (δ * |Real.log r₃ - Real.log r₁|) - 1) ≤ 8 * δ * r₁ ^ 2 := by
  rcases le_total (Real.log r₃) (Real.log r₁) with hle | hle
  · have hL : 0 ≤ Real.log r₁ - Real.log r₃ := sub_nonneg.mpr hle
    have habs : |Real.log r₃ - Real.log r₁| = Real.log r₁ - Real.log r₃ := by
      rw [abs_sub_comm, abs_of_nonneg hL]
    have hexp : Real.exp (-(Real.log r₁ - Real.log r₃)) = r₃ / r₁ := by
      rw [show -(Real.log r₁ - Real.log r₃) = Real.log r₃ - Real.log r₁ by ring, Real.exp_sub,
        Real.exp_log hr₃, Real.exp_log hr₁]
    have hr₃e : r₃ = r₁ * Real.exp (-(Real.log r₁ - Real.log r₃)) := by
      rw [hexp]; field_simp
    have key := exp_neg_mul_exp_sub_one_le hL hδ hδ2
    have hle1 : Real.exp (-(Real.log r₁ - Real.log r₃)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hpos : 0 ≤ Real.exp (δ * (Real.log r₁ - Real.log r₃)) - 1 := by
      linarith [Real.one_le_exp (mul_nonneg hδ hL)]
    have hexp0 := Real.exp_pos (-(Real.log r₁ - Real.log r₃))
    rw [habs]
    calc r₃ ^ 2 * (Real.exp (δ * (Real.log r₁ - Real.log r₃)) - 1)
        = (r₁ * Real.exp (-(Real.log r₁ - Real.log r₃))) ^ 2 *
            (Real.exp (δ * (Real.log r₁ - Real.log r₃)) - 1) := by rw [← hr₃e]
      _ = r₁ ^ 2 * Real.exp (-(Real.log r₁ - Real.log r₃)) *
          (Real.exp (-(Real.log r₁ - Real.log r₃)) *
            (Real.exp (δ * (Real.log r₁ - Real.log r₃)) - 1)) := by ring
      _ ≤ r₁ ^ 2 * 1 * (2 * δ) := by
          apply mul_le_mul _ key (mul_nonneg hexp0.le hpos) (by positivity)
          exact mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
      _ ≤ 8 * δ * r₁ ^ 2 := by nlinarith [sq_nonneg r₁]
  · have hL : 0 ≤ Real.log r₃ - Real.log r₁ := sub_nonneg.mpr hle
    have habs : |Real.log r₃ - Real.log r₁| = Real.log r₃ - Real.log r₁ := abs_of_nonneg hL
    have hexp : Real.exp (Real.log r₃ - Real.log r₁) = r₃ / r₁ := by
      rw [Real.exp_sub, Real.exp_log hr₃, Real.exp_log hr₁]
    have hr₃e : r₃ = r₁ * Real.exp (Real.log r₃ - Real.log r₁) := by
      rw [hexp]; field_simp
    have hL2 : Real.exp (Real.log r₃ - Real.log r₁) ≤ 2 := by
      rw [hexp, div_le_iff₀ hr₁]; exact h31.trans_eq (by ring)
    have key := exp_two_mul_exp_sub_one_le hL hL2 hδ (by linarith)
    rw [habs]
    have hY2 : Real.exp (2 * (Real.log r₃ - Real.log r₁)) =
        Real.exp (Real.log r₃ - Real.log r₁) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    calc r₃ ^ 2 * (Real.exp (δ * (Real.log r₃ - Real.log r₁)) - 1)
        = (r₁ * Real.exp (Real.log r₃ - Real.log r₁)) ^ 2 *
            (Real.exp (δ * (Real.log r₃ - Real.log r₁)) - 1) := by rw [← hr₃e]
      _ = r₁ ^ 2 * (Real.exp (2 * (Real.log r₃ - Real.log r₁)) *
            (Real.exp (δ * (Real.log r₃ - Real.log r₁)) - 1)) := by rw [hY2]; ring
      _ ≤ r₁ ^ 2 * (8 * δ) := mul_le_mul_of_nonneg_left key (sq_nonneg _)
      _ = 8 * δ * r₁ ^ 2 := by ring

/-- The real-variable core of the two-leg estimate: `r₂ ≤ r₁`, `r₃ ≤ 2 r₁`, the ratios of the
three profile values `a, a₂, a₃` controlled by `e^{δ|log r − log r₁|}`, and `N` within
`|√a − √a₂| r₂` of `√a r₃` give `|r₃² a₃ − N²| ≤ 13 δ r₁² a`. -/
private theorem two_leg_real {δ a a₂ a₃ r₁ r₂ r₃ N : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (ha : 0 < a) (ha₂ : 0 < a₂) (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) (h21 : r₂ ≤ r₁)
    (hr₃ : 0 ≤ r₃) (h31 : r₃ ≤ 2 * r₁) (hN : 0 ≤ N)
    (h12 : a₂ ≤ a * Real.exp (δ * |Real.log r₂ - Real.log r₁|))
    (h21' : a ≤ a₂ * Real.exp (δ * |Real.log r₂ - Real.log r₁|))
    (h13 : a₃ ≤ a * Real.exp (δ * |Real.log r₃ - Real.log r₁|))
    (h31' : a ≤ a₃ * Real.exp (δ * |Real.log r₃ - Real.log r₁|))
    (hNM : |N - Real.sqrt a * r₃| ≤ |Real.sqrt a - Real.sqrt a₂| * r₂) :
    |r₃ ^ 2 * a₃ - N ^ 2| ≤ 13 * δ * (r₁ ^ 2 * a) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  -- the term of `√a₂` against `√a`
  have hD : |Real.sqrt a - Real.sqrt a₂| * r₂ ≤ δ * Real.sqrt a * r₁ := by
    rcases hr₂.eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [mul_zero]; positivity
    · have ht : 0 ≤ δ / 2 * |Real.log r₂ - Real.log r₁| := by positivity
      have e : δ / 2 * |Real.log r₂ - Real.log r₁| + δ / 2 * |Real.log r₂ - Real.log r₁| =
          δ * |Real.log r₂ - Real.log r₁| := by ring
      have hs := abs_sqrt_sub_le ha ha₂ ht (by rw [e]; exact h12) (by rw [e]; exact h21')
      calc |Real.sqrt a - Real.sqrt a₂| * r₂ ≤ Real.sqrt a * (Real.exp (δ / 2 *
              |Real.log r₂ - Real.log r₁|) - 1) * r₂ := by
            rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right hs hr₂
        _ = Real.sqrt a * (r₂ * (Real.exp (δ / 2 * |Real.log r₂ - Real.log r₁|) - 1)) := by ring
        _ ≤ Real.sqrt a * (δ * r₁) :=
            mul_le_mul_of_nonneg_left (radial_half hδ hδ2 hpos h21) hsa.le
        _ = δ * Real.sqrt a * r₁ := by ring
  -- the profile at `r₃` against the profile at `r₁`
  have hU : |r₃ ^ 2 * a₃ - a * r₃ ^ 2| ≤ 8 * δ * (r₁ ^ 2 * a) := by
    rcases hr₃.eq_or_lt with h0 | hpos
    · rw [← h0, show (0 : ℝ) ^ 2 * a₃ - a * 0 ^ 2 = 0 by ring, abs_zero]; positivity
    · have hE : 1 ≤ Real.exp (δ * |Real.log r₃ - Real.log r₁|) :=
        Real.one_le_exp (by positivity)
      have h := abs_sub_le_of_ratio ha.le hE h13 h31'
      have hr := radial_two hδ hδ2 hr₁ hpos h31
      calc |r₃ ^ 2 * a₃ - a * r₃ ^ 2| = r₃ ^ 2 * |a₃ - a| := by
            rw [← abs_of_nonneg (sq_nonneg r₃), ← abs_mul, abs_of_nonneg (sq_nonneg r₃)]
            ring_nf
        _ ≤ r₃ ^ 2 * (a * (Real.exp (δ * |Real.log r₃ - Real.log r₁|) - 1)) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = a * (r₃ ^ 2 * (Real.exp (δ * |Real.log r₃ - Real.log r₁|) - 1)) := by ring
        _ ≤ a * (8 * δ * r₁ ^ 2) := mul_le_mul_of_nonneg_left hr ha.le
        _ = 8 * δ * (r₁ ^ 2 * a) := by ring
  -- the squares of `N` and `M = √a r₃`
  have hM : Real.sqrt a * r₃ ≤ 2 * (Real.sqrt a * r₁) := by nlinarith
  have hM0 : 0 ≤ Real.sqrt a * r₃ := by positivity
  have hdelta : δ * Real.sqrt a * r₁ ≤ 1 / 2 * (Real.sqrt a * r₁) := by
    have : 0 ≤ Real.sqrt a * r₁ := by positivity
    nlinarith
  have hNM' := (abs_le.mp (hNM.trans hD))
  have hsum : N + Real.sqrt a * r₃ ≤ 5 * (Real.sqrt a * r₁) := by
    nlinarith [hNM'.2]
  have hsq : |a * r₃ ^ 2 - N ^ 2| ≤ 5 * δ * (r₁ ^ 2 * a) := by
    have e : a * r₃ ^ 2 - N ^ 2 = -((N - Real.sqrt a * r₃) * (N + Real.sqrt a * r₃)) := by
      linear_combination (-r₃ ^ 2) * hsa2
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N + Real.sqrt a * r₃)]
    calc |N - Real.sqrt a * r₃| * (N + Real.sqrt a * r₃)
        ≤ (δ * Real.sqrt a * r₁) * (5 * (Real.sqrt a * r₁)) :=
          mul_le_mul (hNM.trans hD) hsum (by positivity) (by positivity)
      _ = 5 * δ * (Real.sqrt a ^ 2 * r₁ ^ 2) := by ring
      _ = 5 * δ * (r₁ ^ 2 * a) := by rw [hsa2]; ring
  calc |r₃ ^ 2 * a₃ - N ^ 2|
      ≤ |r₃ ^ 2 * a₃ - a * r₃ ^ 2| + |a * r₃ ^ 2 - N ^ 2| := abs_sub_le _ _ _
    _ ≤ 8 * δ * (r₁ ^ 2 * a) + 5 * δ * (r₁ ^ 2 * a) := add_le_add hU hsq
    _ = 13 * δ * (r₁ ^ 2 * a) := by ring

/-- The two-leg estimate for two vectors `p = X_i − X_j`, `q = X_k − X_j` with `‖q‖ ≤ ‖p‖`:
the bound `26 β u(‖p‖)`. -/
private theorem two_leg_aux {β : ℝ} {ψ : ℝ → ℝ} (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2)
    (hψ : IsLogLip β ψ) (b : ℝ) {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) (hpq : ‖q‖ ≤ ‖p‖) :
    |profU ψ b ‖p - q‖ -
        ‖Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) • p -
          Real.sqrt (ψ (Real.logb 2 ‖q‖ - b)) • q‖ ^ 2| ≤ 26 * β * profU ψ b ‖p‖ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : 1 / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hδ0 : 0 < β / Real.log 2 := div_pos hβ hl2
  have hδ2 : β / Real.log 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hl2]; linarith
  have hδβ : β / Real.log 2 ≤ 2 * β := by
    rw [div_le_iff₀ hl2]; nlinarith
  rcases (norm_nonneg p).eq_or_lt with h0 | hpos
  · have hp : p = 0 := norm_eq_zero.mp h0.symm
    have hq : q = 0 := norm_le_zero_iff.mp (by rw [← h0] at hpq; exact hpq)
    subst hp hq
    simp [profU]
  · have hq0 := norm_nonneg q
    have h3 : ‖p - q‖ ≤ 2 * ‖p‖ := by
      have := norm_sub_le p q
      linarith
    have hN : |‖Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) • p -
          Real.sqrt (ψ (Real.logb 2 ‖q‖ - b)) • q‖ -
        Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) * ‖p - q‖| ≤
        |Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) - Real.sqrt (ψ (Real.logb 2 ‖q‖ - b))| * ‖q‖ := by
      have e : Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) • p -
          Real.sqrt (ψ (Real.logb 2 ‖q‖ - b)) • q -
          Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) • (p - q) =
          (Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) - Real.sqrt (ψ (Real.logb 2 ‖q‖ - b))) • q := by
        rw [smul_sub, sub_smul]; abel
      have h := abs_norm_sub_norm_le (Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) • p -
        Real.sqrt (ψ (Real.logb 2 ‖q‖ - b)) • q) (Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) • (p - q))
      rw [e] at h
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg (ψ (Real.logb 2 ‖p‖ - b)))] at h
      exact h
    have key := two_leg_real hδ0.le hδ2 (hψ.pos (Real.logb 2 ‖p‖ - b))
      (hψ.pos (Real.logb 2 ‖q‖ - b)) hpos hq0 hpq
      (norm_nonneg _) h3 (norm_nonneg _)
      (profile_ratio hψ b ‖p‖ ‖q‖) (by
        have := profile_ratio hψ b ‖q‖ ‖p‖
        rwa [abs_sub_comm] at this)
      (profile_ratio hψ b ‖p‖ ‖p - q‖) (by
        have := profile_ratio hψ b ‖p - q‖ ‖p‖
        rwa [abs_sub_comm] at this) hN
    rw [profU_of_nonneg ψ b (norm_nonneg _), profU_of_nonneg ψ b (norm_nonneg _)]
    have hnn : 0 ≤ ‖p‖ ^ 2 * ψ (Real.logb 2 ‖p‖ - b) :=
      mul_nonneg (sq_nonneg _) (hψ.pos _).le
    calc _ ≤ 13 * (β / Real.log 2) * (‖p‖ ^ 2 * ψ (Real.logb 2 ‖p‖ - b)) := key
      _ ≤ 13 * (2 * β) * (‖p‖ ^ 2 * ψ (Real.logb 2 ‖p‖ - b)) := by gcongr
      _ = 26 * β * (‖p‖ ^ 2 * ψ (Real.logb 2 ‖p‖ - b)) := by ring

end Estimates

/-- `u` is nondecreasing on `[0, ∞)` and `u(2r) ≤ 2^{2+δ} u(r)`, `δ = β/log 2`
(§43.2.2). -/
theorem profU_doubling {β : ℝ} {ψ : ℝ → ℝ} (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2)
    (hψ : IsLogLip β ψ) (b : ℝ) :
    MonotoneOn (profU ψ b) (Set.Ici 0) ∧
      ∀ r, 0 < r → profU ψ b (2 * r) ≤ (2 : ℝ) ^ (2 + β / Real.log 2) * profU ψ b r := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    rcases hx.eq_or_lt with h0 | hxpos
    · rw [← h0]
      have : profU ψ b 0 = 0 := by simp [profU]
      rw [this]
      exact profU_nonneg hψ b y
    · have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
      rw [profU_of_nonneg ψ b hx, profU_of_nonneg ψ b hy]
      have ht0 : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hxpos hxy)
      have habs : |Real.log x - Real.log y| = Real.log y - Real.log x := by
        rw [abs_sub_comm, abs_of_nonneg ht0]
      have hexp : Real.exp (Real.log y - Real.log x) = y / x := by
        rw [Real.exp_sub, Real.exp_log hypos, Real.exp_log hxpos]
      have hye : y = x * Real.exp (Real.log y - Real.log x) := by
        rw [hexp]; field_simp
      have h1 := profile_ratio hψ b y x
      rw [habs] at h1
      have hδ : β / Real.log 2 * (Real.log y - Real.log x) ≤ 2 * (Real.log y - Real.log x) := by
        have : β / Real.log 2 ≤ 2 := by
          rw [div_le_iff₀ hl2]
          have := Real.log_two_gt_d9
          nlinarith
        exact mul_le_mul_of_nonneg_right this ht0
      have h2 : Real.exp (β / Real.log 2 * (Real.log y - Real.log x)) ≤
          Real.exp (Real.log y - Real.log x) ^ 2 := by
        rw [sq, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      calc x ^ 2 * ψ (Real.logb 2 x - b)
          ≤ x ^ 2 * (ψ (Real.logb 2 y - b) *
              Real.exp (β / Real.log 2 * (Real.log y - Real.log x))) :=
            mul_le_mul_of_nonneg_left h1 hx2
        _ ≤ x ^ 2 * (ψ (Real.logb 2 y - b) * Real.exp (Real.log y - Real.log x) ^ 2) := by
            gcongr
            exact (hψ.pos _).le
        _ = (x * Real.exp (Real.log y - Real.log x)) ^ 2 * ψ (Real.logb 2 y - b) := by ring
        _ = y ^ 2 * ψ (Real.logb 2 y - b) := by rw [← hye]
  · intro r hr
    rw [profU_of_nonneg ψ b (by positivity : (0 : ℝ) ≤ 2 * r), profU_of_nonneg ψ b hr.le]
    have hlog : Real.logb 2 (2 * r) = Real.logb 2 r + 1 := by
      rw [Real.logb_mul two_ne_zero hr.ne', Real.logb_self_eq_one one_lt_two]; ring
    have h := isLogLip_le_mul_exp hψ (Real.logb 2 r + 1 - b) (Real.logb 2 r - b)
    have e : |Real.logb 2 r + 1 - b - (Real.logb 2 r - b)| = 1 := by
      rw [show Real.logb 2 r + 1 - b - (Real.logb 2 r - b) = 1 by ring]; simp
    rw [e, mul_one] at h
    have hcancel : Real.log 2 * (β / Real.log 2) = β := by field_simp
    have hpow : (2 : ℝ) ^ (2 + β / Real.log 2) = 4 * Real.exp β := by
      rw [Real.rpow_add (by norm_num), Real.rpow_two,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hcancel]
      norm_num
    rw [hlog, hpow]
    calc (2 * r) ^ 2 * ψ (Real.logb 2 r + 1 - b)
        ≤ (2 * r) ^ 2 * (ψ (Real.logb 2 r - b) * Real.exp β) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = 4 * Real.exp β * (r ^ 2 * ψ (Real.logb 2 r - b)) := by ring

/-- The uniform two-leg estimate (43.14): with `z_i = √ψ(log₂ r_{ij} − b)(X_i − X_j)`,
`|u(r_{ik}) − |z_i − z_k|²| ≤ Cβ(u(r_{ij}) + u(r_{jk}))`. -/
theorem two_leg : ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ψ : ℝ → ℝ), 0 < β → β ≤ Real.log 2 / 2 →
    IsLogLip β ψ → ∀ (b : ℝ) (n : ℕ) (Xi Xj Xk : EuclideanSpace ℝ (Fin n)),
      |profU ψ b (dist Xi Xk) -
          ‖Real.sqrt (ψ (Real.logb 2 (dist Xi Xj) - b)) • (Xi - Xj) -
            Real.sqrt (ψ (Real.logb 2 (dist Xk Xj) - b)) • (Xk - Xj)‖ ^ 2| ≤
        C * β * (profU ψ b (dist Xi Xj) + profU ψ b (dist Xj Xk)) := by
  refine ⟨26, by norm_num, fun β ψ hβ hβ2 hψ b n Xi Xj Xk => ?_⟩
  have e1 : dist Xi Xj = ‖Xi - Xj‖ := dist_eq_norm _ _
  have e2 : dist Xk Xj = ‖Xk - Xj‖ := dist_eq_norm _ _
  have e3 : dist Xi Xk = ‖(Xi - Xj) - (Xk - Xj)‖ := by
    rw [sub_sub_sub_cancel_right, dist_eq_norm]
  have e4 : dist Xj Xk = ‖Xk - Xj‖ := by rw [dist_comm, e2]
  rw [e3, e1, e2, e4]
  generalize Xi - Xj = p
  generalize Xk - Xj = q
  have hp0 : 0 ≤ profU ψ b ‖p‖ := profU_nonneg hψ b _
  have hq0 : 0 ≤ profU ψ b ‖q‖ := profU_nonneg hψ b _
  rcases le_total ‖q‖ ‖p‖ with h | h
  · have := two_leg_aux hβ hβ2 hψ b p q h
    nlinarith [mul_nonneg hβ.le hq0]
  · have := two_leg_aux hβ hβ2 hψ b q p h
    rw [norm_sub_rev q p] at this
    rw [norm_sub_rev (Real.sqrt (ψ (Real.logb 2 ‖q‖ - b)) • q)
      (Real.sqrt (ψ (Real.logb 2 ‖p‖ - b)) • p)] at this
    nlinarith [mul_nonneg hβ.le hp0]

/-! ### The profile of §44.1 -/

/-- `ψ(r) = (β/2) exp(−β|log₂ r − b|)` for `r > 0`, `ψ(0) = 0`, (44.1). -/
def fsPsi (β b r : ℝ) : ℝ := if 0 < r then β / 2 * Real.exp (-(β * |Real.logb 2 r - b|)) else 0

/-- `Q(r) = r² ψ(r)` of (44.1). -/
def fsQ (β b r : ℝ) : ℝ := r ^ 2 * fsPsi β b r

/-- The comparison of §44.1.2: `v^{2−γ} Q(r) ≤ Q(vr) ≤ v^{2+γ} Q(r)` for `v ≥ 1`,
`γ = β/log 2`. -/
theorem fsQ_ratio {β b r v : ℝ} (hβ : 0 < β) (hr : 0 < r) (hv : 1 ≤ v) :
    v ^ (2 - β / Real.log 2) * fsQ β b r ≤ fsQ β b (v * r) ∧
      fsQ β b (v * r) ≤ v ^ (2 + β / Real.log 2) * fsQ β b r := by
  have hv0 : 0 < v := by linarith
  have hvr : 0 < v * r := mul_pos hv0 hr
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht0 : 0 ≤ Real.logb 2 v := Real.logb_nonneg one_lt_two hv
  have hlog : Real.logb 2 (v * r) = Real.logb 2 v + Real.logb 2 r :=
    Real.logb_mul hv0.ne' hr.ne'
  have hpow : ∀ c : ℝ, v ^ (2 + c) = v ^ 2 * Real.exp (c * Real.log v) := by
    intro c
    rw [Real.rpow_add hv0, Real.rpow_def_of_pos hv0 c, mul_comm (Real.log v) c]
    norm_cast
  have hγ : β / Real.log 2 * Real.log v = β * Real.logb 2 v := by
    rw [Real.logb]
    field_simp
  unfold fsQ fsPsi
  simp only [hr, hvr, ↓reduceIte, hlog]
  set t := Real.logb 2 v
  set x := Real.logb 2 r - b
  have e1 : t + Real.logb 2 r - b = t + x := by ring
  rw [e1]
  have hA : |x| - t ≤ |t + x| := by
    have := abs_sub_abs_le_abs_sub x (-t)
    rw [sub_neg_eq_add, abs_neg, abs_of_nonneg ht0, add_comm] at this
    linarith
  have hB : |t + x| ≤ |x| + t := by
    have := abs_add_le t x
    rw [abs_of_nonneg ht0] at this
    linarith
  have hc : 0 ≤ v ^ 2 * r ^ 2 * (β / 2) := by positivity
  constructor
  · rw [show 2 - β / Real.log 2 = 2 + (-(β / Real.log 2)) by ring, hpow, neg_mul, hγ]
    have key : Real.exp (-(β * t)) * Real.exp (-(β * |x|)) ≤ Real.exp (-(β * |t + x|)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc v ^ 2 * Real.exp (-(β * t)) * (r ^ 2 * (β / 2 * Real.exp (-(β * |x|))))
        = v ^ 2 * r ^ 2 * (β / 2) * (Real.exp (-(β * t)) * Real.exp (-(β * |x|))) := by ring
      _ ≤ v ^ 2 * r ^ 2 * (β / 2) * Real.exp (-(β * |t + x|)) := by gcongr
      _ = (v * r) ^ 2 * (β / 2 * Real.exp (-(β * |t + x|))) := by ring
  · rw [hpow, hγ]
    have key : Real.exp (-(β * |t + x|)) ≤ Real.exp (β * t) * Real.exp (-(β * |x|)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc (v * r) ^ 2 * (β / 2 * Real.exp (-(β * |t + x|)))
        = v ^ 2 * r ^ 2 * (β / 2) * Real.exp (-(β * |t + x|)) := by ring
      _ ≤ v ^ 2 * r ^ 2 * (β / 2) * (Real.exp (β * t) * Real.exp (-(β * |x|))) := by gcongr
      _ = v ^ 2 * Real.exp (β * t) * (r ^ 2 * (β / 2 * Real.exp (-(β * |x|)))) := by ring

/-! ### Instances -/

section Instances

local notation "xI" => (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
local notation "xK" => (!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2))
local notation "xJ" => (0 : EuclideanSpace ℝ (Fin 2))

end Instances

end Anderson2D.Variation
