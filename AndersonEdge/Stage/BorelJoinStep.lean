module

public import AndersonEdge.Stage.ProcessRoot
public import AndersonEdge.Stage.UnitFrame
public import Anderson2D.Stage.BorelJoinStep
public import AndersonEdge.Stage.DisplacementTest
public import AndersonEdge.Stage.LocalPoincare
public import AndersonEdge.Stage.StartOrdinary

/-!
# The join state one grid step after a node, at the variance `γ` (§18.2 [inw:12.2])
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

/-- The scales of the torus at a state of the warm stage: with `𝔪^{63} ≤ γl²` and `s ≤ 60 log 𝔪`,
`h^{−1/2} ≤ l`, `β⁻¹ ≤ l²`, `𝔪^{32} ≤ l`, and every mass with `y ≥ 3/4` is at least `l^{−2}`. -/
theorem borelJoinStep_scales {d : RespData l} {c₀ 𝔪 γ Y s : ℝ} (hc₀ : 0 < c₀) (h𝔪 : 1 ≤ 𝔪)
    (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hY : c₀ ≤ Y)
    (h1 : 1 ≤ c₀ ^ 2 * 𝔪) (h2 : 2 ≤ c₀ ^ 3 * 𝔪) (hs : s ≤ 60 * Real.log 𝔪) (hm : d.m = 𝔪 / Y)
    (hβ : d.β = Y ^ 2 * remVar γ s) :
    1 / Real.sqrt d.h ≤ l ∧ 1 / d.β ≤ (l : ℝ) ^ 2 ∧ 𝔪 ^ 32 ≤ (l : ℝ) ∧
      ∀ x, 3 / 4 ≤ d.y x → ((l : ℝ) ^ 2)⁻¹ ≤ d.mass x := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hY
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have he : Real.exp s ≤ 𝔪 ^ 60 := by
    refine (Real.exp_le_exp.2 hs).trans_eq ?_
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hY2 : c₀ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hc₀.le hY 2
  have hY3 : c₀ ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hc₀.le hY 3
  have hβe : d.β = Y ^ 2 * γ / Real.exp s := by rw [hβ, remVar, Real.exp_neg]; ring
  have hhe : d.h = Y ^ 3 * γ / (𝔪 * Real.exp s) := by
    rw [RespData.h, hβe, hm]; field_simp
  have hh0 : 0 < d.h := by rw [hhe]; positivity
  have hE0 := Real.exp_pos s
  have k1 : Real.exp s ≤ (l : ℝ) ^ 2 * (Y ^ 2 * γ) := by
    calc Real.exp s ≤ 𝔪 ^ 60 := he
      _ ≤ (c₀ ^ 2 * 𝔪) * 𝔪 ^ 60 := le_mul_of_one_le_left (by positivity) h1
      _ = c₀ ^ 2 * 𝔪 ^ 61 := by ring
      _ ≤ Y ^ 2 * 𝔪 ^ 63 := mul_le_mul hY2 (pow_le_pow_right₀ h𝔪 (by norm_num)) (by positivity)
          (by positivity)
      _ ≤ Y ^ 2 * (γ * (l : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have k2 : 2 * (𝔪 * Real.exp s) ≤ (l : ℝ) ^ 2 * (Y ^ 3 * γ) := by
    calc 2 * (𝔪 * Real.exp s) ≤ (c₀ ^ 3 * 𝔪) * (𝔪 * 𝔪 ^ 60) := by gcongr
      _ = c₀ ^ 3 * 𝔪 ^ 62 := by ring
      _ ≤ Y ^ 3 * 𝔪 ^ 63 := mul_le_mul hY3 (pow_le_pow_right₀ h𝔪 (by norm_num)) (by positivity)
          (by positivity)
      _ ≤ Y ^ 3 * (γ * (l : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have k3 : 2 * ((l : ℝ) ^ 2)⁻¹ ≤ d.h := by
    rw [hhe, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [div_le_iff₀ (Real.sqrt_pos.2 hh0)]
    have : ((l : ℝ))⁻¹ ≤ Real.sqrt d.h := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow]
      have : 0 < ((l : ℝ) ^ 2)⁻¹ := by positivity
      linarith
    calc (1 : ℝ) = l * (l : ℝ)⁻¹ := (mul_inv_cancel₀ hl0.ne').symm
      _ ≤ _ := by gcongr
  · rw [hβe, one_div_div, div_le_iff₀ (by positivity)]
    exact k1
  · have : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
      calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
        _ ≤ 𝔪 * (γ * (l : ℝ) ^ 2) := by gcongr
        _ = (γ * 𝔪) * (l : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hγ𝔪
    rw [show 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 by ring] at this
    exact (pow_le_pow_iff_left₀ (by positivity) hl0.le two_ne_zero).1 this
  · have hi : 0 < ((l : ℝ) ^ 2)⁻¹ := by positivity
    calc ((l : ℝ) ^ 2)⁻¹ ≤ 2 * ((l : ℝ) ^ 2)⁻¹ * (3 / 4) ^ 2 := by linarith
      _ ≤ d.h * d.y x ^ 2 :=
          mul_le_mul k3 (pow_le_pow_left₀ (by norm_num) hx 2) (by norm_num) hh0.le

open scoped Matrix.Norms.L2Operator in
/-- Two positive roots over one base matrix, one grid step apart: with root steps at most
`l^{−38}`, a time step at most `l^{−400}` and steps of the potential at most `l^{−160}`, the state
at the later node is near the state at the earlier one, with the distance `12l^{−36}` and masses at
least `l^{−2}`. -/
theorem borelJoinStep_near {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E 𝔪 γ Y c₀ ρ Δ μZ : ℝ} (p p' : (Site l → ℝ) × ℝ) (ν ν' : Site l → ℂ)
    (hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν)
    (hr' : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) ν')
    (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (hc₀ : 0 < c₀) (hY : c₀ ≤ Y) (hY𝔪 : Y ≤ 𝔪)
    (hY3 : Y ^ 3 * γ ≤ 𝔪) (h𝔪 : 64 ≤ 𝔪) (h𝔪c : 4 / c₀ ≤ 𝔪) (h𝔪c3 : 2 / c₀ ^ 3 ≤ 𝔪)
    (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hν : ∀ x, ‖ν' x - ν x‖ ≤ ρ) (hρ : ρ * (l : ℝ) ^ 38 ≤ 1)
    (hy : ∀ x, |(ν x).im / Y - 1| ≤ 1 / 4) (hre : ∀ x, |(ν x).re| ≤ 𝔪)
    (hs : 0 ≤ p.2) (hss : p.2 ≤ p'.2) (hs' : p'.2 ≤ 60 * Real.log 𝔪) (hΔ : p'.2 - p.2 ≤ Δ)
    (hΔl : Δ * (l : ℝ) ^ 400 ≤ 1) (hZ : ∀ x, |p'.1 x - p.1 x| ≤ μZ)
    (hμZ : μZ * (l : ℝ) ^ 160 ≤ 1) :
    BorelJoinLines_Near (baseData H0 E 𝔪 γ Y p ν) (baseData H0 E 𝔪 γ Y p' ν')
        (12 * ((l : ℝ) ^ 36)⁻¹) ((l : ℝ) ^ 2)⁻¹ ∧
      ∀ x, 1 / 2 ≤ (baseData H0 E 𝔪 γ Y p' ν').y x ∧ (baseData H0 E 𝔪 γ Y p' ν').y x ≤ 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hY
  set L : ℝ := (l : ℝ) with hL
  have hc2𝔪 : 1 ≤ c₀ ^ 2 * 𝔪 := by
    rcases le_total 1 c₀ with h | h
    · exact h𝔪1.trans (le_mul_of_one_le_left h𝔪0.le (one_le_pow₀ h))
    · have h1 : 2 ≤ 𝔪 * c₀ ^ 3 := (div_le_iff₀ (pow_pos hc₀ 3)).1 h𝔪c3
      have h2 : 𝔪 * c₀ ^ 3 ≤ 𝔪 * c₀ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc₀.le h (by norm_num)) h𝔪0.le
      linarith
  have hc3𝔪 : 2 ≤ c₀ ^ 3 * 𝔪 := by
    have h1 := (div_le_iff₀ (pow_pos hc₀ 3)).1 h𝔪c3
    linarith
  obtain ⟨-, -, hl32, hlowm⟩ := borelJoinStep_scales (d := baseData H0 E 𝔪 γ Y p ν) hc₀ h𝔪1 hγ hγ𝔪
    hl hY hc2𝔪 hc3𝔪 (hss.trans hs') rfl rfl
  rw [← hL] at hl32 hlowm
  have h𝔪L : 𝔪 ≤ L := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
  have hL64 : 64 ≤ L := h𝔪.trans h𝔪L
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hsmall : ∀ q : ℝ, ∀ n : ℕ, q * L ^ n ≤ 1 → q ≤ (L ^ n)⁻¹ := fun q n h => by
    rw [← one_div, le_div_iff₀ (pow_pos hL0 n)]
    exact h
  have hρ' := hsmall ρ 38 hρ
  have hΔ' := hsmall Δ 400 hΔl
  have hμZ' := hsmall μZ 160 hμZ
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hν (0, 0))
  have hD0 : 0 ≤ p'.2 - p.2 := by linarith
  have hΔ0 : 0 ≤ Δ := hD0.trans hΔ
  have hμZ0 : 0 ≤ μZ := (abs_nonneg _).trans (hZ (0, 0))
  have hpow : ∀ n k : ℕ, k + 1 ≤ n → 64 * (L ^ n)⁻¹ ≤ (L ^ k)⁻¹ := by
    intro n k h
    have h1 : 64 * L ^ k ≤ L ^ n := by
      refine le_trans ?_ (pow_le_pow_right₀ hL1 h)
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hL64 (pow_nonneg hL0.le _)
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hL0 n), inv_mul_eq_div,
      le_div_iff₀ (pow_pos hL0 k)]
    exact h1
  have h36 := pow_pos hL0 36
  have hinv36 : 0 < (L ^ 36)⁻¹ := inv_pos.2 h36
  -- the fields
  have haa : ∀ x, |(ν' x).im - (ν x).im| ≤ ρ := fun x => by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hν x)
  have hrr : ∀ x, |(ν' x).re - (ν x).re| ≤ ρ := fun x => by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hν x)
  have ha : ∀ x, 3 / 4 * Y ≤ (ν x).im ∧ (ν x).im ≤ 5 / 4 * Y := fun x => by
    obtain ⟨e1, e2⟩ := abs_le.1 (hy x)
    have e3 : (ν x).im = (ν x).im / Y * Y := (div_mul_cancel₀ _ hY0.ne').symm
    have e4 := mul_le_mul_of_nonneg_right (show 3 / 4 ≤ (ν x).im / Y by linarith) hY0.le
    have e5 := mul_le_mul_of_nonneg_right (show (ν x).im / Y ≤ 5 / 4 by linarith) hY0.le
    rw [← e3] at e4 e5
    exact ⟨e4, e5⟩
  have hρ𝔪 : ρ * 𝔪 ≤ (L ^ 37)⁻¹ := by
    refine (mul_le_mul hρ' h𝔪L h𝔪0.le (inv_nonneg.2 (pow_nonneg hL0.le _))).trans_eq ?_
    rw [pow_succ L 37, mul_inv, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
  have h4c : 1 / c₀ ≤ 𝔪 / 4 := by
    have e : 4 / c₀ = 4 * (1 / c₀) := by ring
    linarith
  have hρc : ρ / c₀ ≤ ρ * 𝔪 / 4 := by
    have h := mul_le_mul_of_nonneg_left h4c hρ0
    rw [mul_one_div] at h
    linarith
  have h37 : (L ^ 37)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hρY : ρ ≤ Y / 4 := by
    have h1 : ρ * 𝔪 ≤ 1 := hρ𝔪.trans h37
    have h2 : 4 ≤ c₀ * 𝔪 := by
      have h := (div_le_iff₀ hc₀).1 h𝔪c
      linarith
    have h3 : ρ * 4 ≤ ρ * (c₀ * 𝔪) := mul_le_mul_of_nonneg_left h2 hρ0
    have h4 := mul_le_mul_of_nonneg_left h1 hc₀.le
    have h5 : ρ * (c₀ * 𝔪) = c₀ * (ρ * 𝔪) := by ring
    linarith
  have ha' : ∀ x, Y / 2 ≤ (ν' x).im ∧ (ν' x).im ≤ 3 / 2 * Y := fun x => by
    obtain ⟨e1, e2⟩ := abs_le.1 (haa x)
    obtain ⟨e3, e4⟩ := ha x
    constructor <;> linarith
  have hyd : ∀ (q : (Site l → ℝ) × ℝ) (μ : Site l → ℂ) (x : Site l),
      (baseData H0 E 𝔪 γ Y q μ).y x = (μ x).im / Y := fun q μ x => by
    simp only [RespData.y, baseData, Complex.div_ofReal_im]
  have hh : ∀ (q : (Site l → ℝ) × ℝ) (μ : Site l → ℂ),
      (baseData H0 E 𝔪 γ Y q μ).h = Y ^ 3 * γ * Real.exp (-q.2) / 𝔪 := fun q μ => by
    simp only [RespData.h, baseData, remVar]
    field_simp
  have hmass : ∀ (q : (Site l → ℝ) × ℝ) (μ : Site l → ℂ) (x : Site l),
      (baseData H0 E 𝔪 γ Y q μ).mass x =
        Y ^ 3 * γ * Real.exp (-q.2) / 𝔪 * ((μ x).im / Y) ^ 2 := fun q μ x => by
    rw [RespData.mass, hh, hyd]
  have hm : (baseData H0 E 𝔪 γ Y p ν).m = 𝔪 / Y := by
    simp only [baseData]
  have hyq : ∀ x, 3 / 4 ≤ (ν x).im / Y ∧ (ν x).im / Y ≤ 5 / 4 := fun x => by
    obtain ⟨e1, e2⟩ := abs_le.1 (hy x)
    constructor <;> linarith
  have hyq' : ∀ x, 1 / 2 ≤ (ν' x).im / Y ∧ (ν' x).im / Y ≤ 2 := fun x => by
    rw [le_div_iff₀ hY0, div_le_iff₀ hY0]
    obtain ⟨e1, e2⟩ := ha' x
    constructor <;> linarith
  -- the masses
  have hlow : ∀ x, (L ^ 2)⁻¹ ≤ (baseData H0 E 𝔪 γ Y p ν).mass x := fun x =>
    hlowm x (by rw [hyd]; exact (hyq x).1)
  have hmassd : ∀ x, |(baseData H0 E 𝔪 γ Y p' ν').mass x -
      (baseData H0 E 𝔪 γ Y p ν).mass x| ≤ 12 * (L ^ 36)⁻¹ := by
    intro x
    set hh0 := Y ^ 3 * γ * Real.exp (-p.2) / 𝔪 with hhh0
    set hh1 := Y ^ 3 * γ * Real.exp (-p'.2) / 𝔪 with hhh1
    have hh00 : 0 ≤ hh0 := by positivity
    have hh10 : 0 ≤ hh1 := by positivity
    have hh01 : hh0 ≤ 1 := by
      rw [hhh0, div_le_one h𝔪0]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (by linarith))).trans hY3
    have e1 : hh1 = hh0 * Real.exp (-(p'.2 - p.2)) := by
      rw [hhh0, hhh1, show -p'.2 = -p.2 + -(p'.2 - p.2) by ring, Real.exp_add]
      ring
    have hle : hh1 ≤ hh0 := by
      rw [e1]
      exact mul_le_of_le_one_right hh00 (Real.exp_le_one_iff.2 (by linarith))
    have hdiff : hh0 - hh1 ≤ Δ := by
      have h1 : 1 - Real.exp (-(p'.2 - p.2)) ≤ p'.2 - p.2 := by
        have := Real.add_one_le_exp (-(p'.2 - p.2))
        linarith
      have h2 : hh0 - hh1 = hh0 * (1 - Real.exp (-(p'.2 - p.2))) := by rw [e1]; ring
      rw [h2]
      have h3 : 0 ≤ 1 - Real.exp (-(p'.2 - p.2)) := by
        have := Real.exp_le_one_iff.2 (show -(p'.2 - p.2) ≤ 0 by linarith)
        linarith
      exact (mul_le_mul hh01 (h1.trans hΔ) h3 zero_le_one).trans_eq (one_mul _)
    have hyy : |(ν' x).im / Y - (ν x).im / Y| ≤ ρ / c₀ := by
      rw [← sub_div, abs_div, abs_of_pos hY0]
      exact div_le_div₀ hρ0 (haa x) hc₀ hY
    set y0 := (ν x).im / Y with hy0
    set y1 := (ν' x).im / Y with hy1
    have h10 := hyq x
    have h11 := hyq' x
    rw [← hy0] at h10
    rw [← hy1] at h11
    have hsq : |y1 ^ 2 - y0 ^ 2| ≤ 4 * (ρ / c₀) := by
      have e : y1 ^ 2 - y0 ^ 2 = (y1 - y0) * (y1 + y0) := by ring
      rw [e, abs_mul, mul_comm 4]
      refine mul_le_mul hyy ?_ (abs_nonneg _) (div_nonneg hρ0 hc₀.le)
      rw [abs_of_nonneg (by linarith [h10.1, h11.1])]
      linarith [h10.2, h11.2]
    have hy02 : y0 ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ (show 0 ≤ y0 by linarith [h10.1]) h10.2 2
      linarith
    rw [hmass, hmass]
    rw [← hhh0, ← hhh1, ← hy0, ← hy1]
    have e : hh1 * y1 ^ 2 - hh0 * y0 ^ 2 = hh1 * (y1 ^ 2 - y0 ^ 2) - (hh0 - hh1) * y0 ^ 2 := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hh10, abs_of_nonneg (sub_nonneg.2 hle),
      abs_of_nonneg (sq_nonneg y0)]
    have t1 : hh1 * |y1 ^ 2 - y0 ^ 2| ≤ 1 * (4 * (ρ / c₀)) :=
      mul_le_mul (hle.trans hh01) hsq (abs_nonneg _) zero_le_one
    have t2 : (hh0 - hh1) * y0 ^ 2 ≤ Δ * 2 := mul_le_mul hdiff hy02 (sq_nonneg _) hΔ0
    have t3 : 4 * (ρ / c₀) ≤ (L ^ 36)⁻¹ := by
      have h1 : 4 * (ρ / c₀) ≤ ρ * 𝔪 := by linarith
      have h2 : (L ^ 37)⁻¹ ≤ (L ^ 36)⁻¹ :=
        inv_anti₀ h36 (pow_le_pow_right₀ hL1 (by norm_num))
      exact h1.trans (hρ𝔪.trans h2)
    have t4 : Δ * 2 ≤ (L ^ 36)⁻¹ := by
      have h1 := hpow 400 36 (by norm_num)
      linarith [inv_nonneg.2 (pow_nonneg hL0.le 400)]
    linarith
  -- the two inverses
  obtain ⟨-, hσ⟩ := remVar_shift h𝔪0 hγ hγ𝔪 p.2
  obtain ⟨-, hσ'⟩ := remVar_shift h𝔪0 hγ hγ𝔪 p'.2
  have hd := baseData_shift h𝔪0 hγ H0 E Y p.1 p.2 ν
  have hd' := baseData_shift h𝔪0 hγ H0 E Y p'.1 p'.2 ν'
  set σ := Real.log (1 / (𝔪 * γ))
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hrs := hr
  have hrs' := hr'
  rw [hσ] at hrs
  rw [hσ'] at hrs'
  have hroot : RootState (baseData H0 E 𝔪 γ Y p ν) := by
    rw [hd]
    exact passDiagNode_baseRoot hH hγ' hY0 (p.1, p.2 + σ) ν hrs
  have hroot' : RootState (baseData H0 E 𝔪 γ Y p' ν') := by
    rw [hd']
    exact passDiagNode_baseRoot hH hγ' hY0 (p'.1, p'.2 + σ) ν' hrs'
  set S : Site l → ℝ := fun x => Real.sqrt (remVar γ p.2 * (ν x).im) /
    Real.sqrt (remVar γ p'.2 * (ν' x).im) with hSd
  set D1 : Site l → ℝ := fun x => (p'.1 x - p.1 x -
    (remVar γ p'.2 * (ν' x).re - remVar γ p.2 * (ν x).re)) /
      (remVar γ p'.2 * (ν' x).im) with hD1d
  have hstep := restart_C_inv_step hγ' hY0 (p.1, p.2 + σ) (p'.1, p'.2 + σ) ν ν' hrs hrs' S D1
    (fun x => by rw [hSd, hσ, hσ']) (fun x => by rw [hD1d, hσ, hσ'])
  rw [← hd, ← hd'] at hstep
  -- the two diagonals
  set D : ℝ := p'.2 - p.2 with hDd
  set β : ℝ := remVar γ p.2 with hβd
  set β' : ℝ := remVar γ p'.2 with hβ'd
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hβ'0 : 0 < β' := mul_pos hγ (Real.exp_pos _)
  have hββ : β = β' * Real.exp D := by
    rw [hβd, hβ'd, remVar, remVar, mul_assoc, ← Real.exp_add, hDd]
    congr 2
    ring
  have hD1 : D ≤ 1 := by
    have h1 : (L ^ 400)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
    exact hΔ.trans (hΔ'.trans h1)
  have hexp : |Real.exp D - 1| ≤ 2 * D := by
    have h := Real.abs_exp_sub_one_le (x := D) (by rw [abs_of_nonneg hD0]; exact hD1)
    rwa [abs_of_nonneg hD0] at h
  have hS : ∀ x, |S x - 1| ≤ (L ^ 36)⁻¹ := by
    intro x
    have ha0 : 0 < (ν x).im := hr.2.2 x
    have ha0' : 0 < (ν' x).im := hr'.2.2 x
    have hS0 : 0 ≤ S x := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hS2 : S x ^ 2 = β * (ν x).im / (β' * (ν' x).im) := by
      rw [hSd, div_pow, Real.sq_sqrt (mul_pos hβ0 ha0).le, Real.sq_sqrt (mul_pos hβ'0 ha0').le]
    have h1 : |S x - 1| ≤ |S x ^ 2 - 1| := by
      have e : S x ^ 2 - 1 = (S x - 1) * (S x + 1) := by ring
      rw [e, abs_mul, abs_of_nonneg (show 0 ≤ S x + 1 by linarith)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have h2 : |(ν x).im - (ν' x).im| / (ν' x).im ≤ 2 * (ρ / c₀) := by
      rw [abs_sub_comm]
      have h3 : c₀ / 2 ≤ (ν' x).im := by linarith [(ha' x).1]
      refine (div_le_div₀ hρ0 (haa x) (by positivity) h3).trans_eq ?_
      field_simp
    have h4 : (ν x).im / (ν' x).im ≤ 2 := by
      rw [div_le_iff₀ ha0']
      obtain ⟨e1, e2⟩ := abs_le.1 (haa x)
      linarith [(ha x).1]
    have h5 : S x ^ 2 - 1 = (Real.exp D - 1) * ((ν x).im / (ν' x).im) +
        ((ν x).im - (ν' x).im) / (ν' x).im := by
      rw [hS2, hββ]
      field_simp
      ring
    have h6 : |S x ^ 2 - 1| ≤ 2 * D * 2 + 2 * (ρ / c₀) := by
      rw [h5]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (div_nonneg ha0.le ha0'.le)]
        exact mul_le_mul hexp h4 (div_nonneg ha0.le ha0'.le) (by linarith)
      · rwa [abs_div, abs_of_pos ha0']
    have t1 : 2 * (ρ / c₀) ≤ (L ^ 37)⁻¹ := by
      have h1 : 2 * (ρ / c₀) ≤ ρ * 𝔪 := by
        have := mul_nonneg hρ0 h𝔪0.le
        linarith
      exact h1.trans hρ𝔪
    have t2 : 2 * D * 2 ≤ (L ^ 37)⁻¹ := by
      have h1 := hpow 400 37 (by norm_num)
      linarith [inv_nonneg.2 (pow_nonneg hL0.le 400)]
    have t3 := hpow 37 36 le_rfl
    have t4 : (0 : ℝ) ≤ (L ^ 37)⁻¹ := inv_nonneg.2 (pow_nonneg hL0.le _)
    exact h1.trans (h6.trans (by linarith))
  have hD : ∀ x, |D1 x| ≤ (L ^ 36)⁻¹ := by
    intro x
    have ha0' : 0 < (ν' x).im := hr'.2.2 x
    have h3 : c₀ / 2 ≤ (ν' x).im := by linarith [(ha' x).1]
    have e : D1 x = (p'.1 x - p.1 x) / (β' * (ν' x).im) -
        ((ν' x).re - (ν x).re) / (ν' x).im + (Real.exp D - 1) * ((ν x).re / (ν' x).im) := by
      rw [hD1d, hββ]
      field_simp
      ring
    have hc2 : 1 / (ν' x).im ≤ 𝔪 / 2 := by
      have h4 := one_div_le_one_div_of_le (by positivity) h3
      rw [one_div_div] at h4
      have e : 2 / c₀ = 2 * (1 / c₀) := by ring
      linarith
    have hβinv : 1 / β' ≤ 𝔪 ^ 60 / γ := by
      have h1 : Real.exp p'.2 ≤ 𝔪 ^ 60 := by
        have h2 : Real.exp (60 * Real.log 𝔪) = 𝔪 ^ 60 := by
          rw [show (60 : ℝ) * Real.log 𝔪 = ((60 : ℕ) : ℝ) * Real.log 𝔪 by norm_num,
            Real.exp_natCast_mul, Real.exp_log h𝔪0]
        rw [← h2]
        exact Real.exp_le_exp.2 hs'
      have e : 1 / β' = Real.exp p'.2 / γ := by
        rw [hβ'd, remVar, Real.exp_neg]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h1 hγ.le
    have t1 : |(p'.1 x - p.1 x) / (β' * (ν' x).im)| ≤ (L ^ 37)⁻¹ := by
      rw [abs_div, abs_of_pos (mul_pos hβ'0 ha0')]
      have e : |p'.1 x - p.1 x| / (β' * (ν' x).im) =
          |p'.1 x - p.1 x| * ((1 / β') * (1 / (ν' x).im)) := by
        field_simp
      rw [e]
      have h5 : (1 / β') * (1 / (ν' x).im) ≤ 𝔪 ^ 60 / γ * (𝔪 / 2) :=
        mul_le_mul hβinv hc2 (one_div_nonneg.2 ha0'.le) (by positivity)
      have h6 : 𝔪 ^ 60 / γ * (𝔪 / 2) ≤ L ^ 2 := by
        have h7 : 𝔪 ^ 61 ≤ γ * L ^ 2 := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl
        have e : 𝔪 ^ 60 / γ * (𝔪 / 2) = 𝔪 ^ 61 / 2 / γ := by
          rw [pow_succ 𝔪 60]
          ring
        rw [e, div_le_iff₀ hγ]
        linarith [pow_nonneg h𝔪0.le 61]
      refine (mul_le_mul ((hZ x).trans hμZ') (h5.trans h6) (by positivity)
        (inv_nonneg.2 (pow_nonneg hL0.le _))).trans ?_
      have h9 : (L ^ 160)⁻¹ * L ^ 2 = (L ^ 158)⁻¹ := by
        rw [show (160 : ℕ) = 158 + 2 by norm_num, pow_add, mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 2 hL0.ne'), mul_one]
      rw [h9]
      exact inv_anti₀ (pow_pos hL0 _) (pow_le_pow_right₀ hL1 (by norm_num))
    have t2 : |((ν' x).re - (ν x).re) / (ν' x).im| ≤ (L ^ 37)⁻¹ := by
      rw [abs_div, abs_of_pos ha0']
      have h4 : |(ν' x).re - (ν x).re| / (ν' x).im ≤ 2 * (ρ / c₀) := by
        refine (div_le_div₀ hρ0 (hrr x) (by positivity) h3).trans_eq ?_
        field_simp
      have h5 : 2 * (ρ / c₀) ≤ ρ * 𝔪 := by
        have := mul_nonneg hρ0 h𝔪0.le
        linarith
      exact h4.trans (h5.trans hρ𝔪)
    have t3 : |(Real.exp D - 1) * ((ν x).re / (ν' x).im)| ≤ (L ^ 37)⁻¹ := by
      rw [abs_mul, abs_div, abs_of_pos ha0']
      have h4 : |(ν x).re| / (ν' x).im ≤ 𝔪 * (𝔪 / 2) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul (hre x) hc2 (one_div_nonneg.2 ha0'.le) h𝔪0.le
      have h5 : 𝔪 * (𝔪 / 2) ≤ L / 2 := by
        have h6 : 𝔪 ^ 2 ≤ L := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
        have e : 𝔪 * (𝔪 / 2) = 𝔪 ^ 2 / 2 := by ring
        rw [e]
        linarith
      have h7 := mul_le_mul hexp (h4.trans h5) (div_nonneg (abs_nonneg _) ha0'.le)
        (mul_nonneg zero_le_two hD0)
      refine h7.trans ?_
      have e : 2 * D * (L / 2) = D * L := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right (hΔ.trans hΔ') hL0.le).trans ?_
      have h8 : (L ^ 400)⁻¹ * L = (L ^ 399)⁻¹ := by
        rw [pow_succ L 399, mul_inv, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
      rw [h8]
      exact inv_anti₀ (pow_pos hL0 _) (pow_le_pow_right₀ hL1 (by norm_num))
    have t4 := hpow 37 36 le_rfl
    have t5 : (0 : ℝ) ≤ (L ^ 37)⁻¹ := inv_nonneg.2 (pow_nonneg hL0.le _)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith
  have h36q : (L ^ 36)⁻¹ ≤ 1 / 4 := by
    have h1 : 4 ≤ L ^ 36 := (show (4 : ℝ) ≤ L by linarith).trans (le_self_pow₀ hL1 (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  have hres : ∀ w : ℝ, 1 ≤ w → ∀ a b,
      ‖passiveC (baseData H0 E 𝔪 γ Y p' ν').C w a b -
        passiveC (baseData H0 E 𝔪 γ Y p ν).C w a b‖ ≤ 12 * (L ^ 36)⁻¹ := by
    intro w hw a b
    have h := BorelJoinLines_close _ _ hroot hroot' S D1 h36q hS hD hstep hw
    rw [← Matrix.sub_apply]
    exact (lateSmoothSteps_entry_le _ a b).trans h
  refine ⟨⟨hroot, hroot', rfl, ?_, inv_pos.2 (pow_pos hL0 _),
    inv_le_one_of_one_le₀ (one_le_pow₀ hL1), ?_, hlow, hmassd, hres⟩, fun x => ?_⟩
  · rw [hm, one_le_div hY0]
    exact hY𝔪
  · have h3 : 2400 ≤ L ^ 24 := by
      have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hL64 24
      exact le_trans (by norm_num) h4
    have e : ((L ^ 2)⁻¹) ^ 4 = (L ^ 8)⁻¹ := by
      rw [inv_pow, ← pow_mul]
    rw [← hL, e]
    have h5 : 200 * (12 * (L ^ 36)⁻¹) * L ^ 4 = 2400 * (L ^ 32)⁻¹ := by
      rw [show (36 : ℕ) = 32 + 4 by norm_num, pow_add, mul_inv]
      field_simp
      ring
    rw [h5]
    have h6 : (L ^ 8)⁻¹ = L ^ 24 * (L ^ 32)⁻¹ := by
      rw [show (32 : ℕ) = 24 + 8 by norm_num, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 24 hL0.ne'), one_mul]
    rw [h6]
    exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (pow_nonneg hL0.le _))
  · rw [hyd]
    exact hyq' x

private theorem borelJoinStep_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

private theorem borelJoinStep_mix_mono {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : MixLe c M t) (ht : t ≤ t') : MixLe c M t' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right ht (borelJoinStep_wNorm_nonneg _ hc x))

/-- The bounds `JumpHyp` that the correction of a join needs (§18.2 [inw:12.2]) at a state near a
node with the ordinary bounds, with `Δ ≤ 1/4`, caps at most twice the caps at the join, the
reference form decreasing and with a gap, the incoming matrix bounded, the field at most
`C(2 + log 𝔪)` and the scales `h^{−1/2} ≤ l`, `β⁻¹ ≤ l²`. -/
theorem borelJoinStep_jump {d d' d₀ : RespData l}
    {δ μ c₀ s s' 𝔪 𝔟 Λ As Bs A' B' CP C₈ Δ C aS bS R g : ℝ} {m : ℂ}
    (hN : BorelJoinLines_Near d d' δ μ)
    (hord : Ordinary d d₀ c₀ s m 𝔟 Λ As Bs CP C₈ Δ) (hΔ : Δ ≤ 1 / 4)
    (h𝔟 : (4 : ℝ) ^ (10000 / dExp) ≤ 𝔟) (hCP : 0 ≤ CP) (hA : 1 ≤ A') (hAs0 : 0 ≤ As)
    (hAs : As ≤ 2 * A') (hBs : Bs ≤ 2 * B') (hμB : μ ≤ B') (hBA : B' ≤ A' ^ 4)
    (hpsd : LoewnerLe 0 (refL d₀.Lap c₀ s))
    (hanti : LoewnerLe (refL d₀.Lap c₀ s') (refL d₀.Lap c₀ s))
    (hgap : ∀ f : Site l → ℝ, g * ∑ x, (f x - (∑ y, f y) / (l : ℝ) ^ 2) ^ 2 ≤
      f ⬝ᵥ (refL d₀.Lap c₀ s *ᵥ f))
    (hg : 12 * δ * (l : ℝ) ^ 2 ≤ g)
    (hy : ∀ x, 1 / 2 ≤ d'.y x ∧ d'.y x ≤ 2) (hν : ∀ x, ‖d'.ν x‖ ≤ C * (2 + Real.log 𝔪))
    (hG : IsUnit d'.G.det) (hGi : OpNormLe d'.G⁻¹ (𝔟 ^ dExp))
    (h1 : C⁻¹ ≤ 𝔪 / d'.m) (h2 : 𝔪 / d'.m ≤ C * Real.log 𝔪)
    (h3 : 1 / Real.sqrt d'.h ≤ l) (h4 : 1 / d'.β ≤ (l : ℝ) ^ 2)
    (h5 : 𝔪 ^ 32 ≤ (l : ℝ)) (hC : 17 ≤ C) (hCP' : 8 * CP + 1 ≤ C)
    (hSp : SpatialFirst d' distFam aS bS R C) :
    JumpHyp d' d₀ c₀ s' 𝔪 𝔟 A' B' C aS bS R := by
  have h𝔟1 : 1 ≤ 𝔟 :=
    le_trans (Real.one_le_rpow (by norm_num) (by norm_num [dExp])) h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hμ := hN.μ_pos
  have hmass : ∀ a, 0 ≤ d.mass a := fun a => hμ.le.trans (hN.low a)
  have hmass' : ∀ a, 0 ≤ d'.mass a := fun a => ((field_markov d' hN.root').2.2.2.2.1 a).le
  rw [ordinary_split] at hord
  obtain ⟨⟨-, hlow, -, hQ, -, hJ, -, -, -⟩, hmix, hdiag, hmixN⟩ := hord
  have hA2 : 1 ≤ A' ^ 2 := one_le_pow₀ hA
  have hAs2 : As ^ 2 ≤ 4 * A' ^ 2 := by
    have h := pow_le_pow_left₀ hAs0 hAs 2
    linear_combination h
  have hB0 : 0 ≤ B' := hμ.le.trans hμB
  have hC0 : 0 ≤ C := by linarith
  refine ⟨fun x => ⟨hν x, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSp, hG, hGi, h1, h2, h3, h4, h5⟩
  · refine le_trans ?_ (hy x).1
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith)
  · exact (hy x).2.trans (by linarith)
  · refine BorelJoinLines_gap hN fun x => (hQ x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg h𝔟0.le _) ?_ 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h6 : (4 : ℝ) ≤ 𝔟 ^ (dExp / 10000) := by
      have h7 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h𝔟
        (show 0 ≤ dExp / 10000 by norm_num [dExp])
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at h7
      have e : 10000 / dExp * (dExp / 10000) = 1 := by norm_num [dExp]
      rwa [e, Real.rpow_one] at h7
    rw [Real.rpow_neg h𝔟0.le, one_div]
    exact inv_anti₀ (by norm_num) h6
  · refine BorelJoinLines_lap hN (R := refL d₀.Lap c₀ s) (g := g) (fun f => ?_) hanti hgap hg
    refine le_trans ?_ (hlow f)
    have h6 := hpsd f
    rw [zero_mulVec, dotProduct_zero] at h6
    rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) h6
  · have h6 := BorelJoinLines_J hN
    have h7 : 17 * B' ≤ C * B' := mul_le_mul_of_nonneg_right hC hB0
    linarith
  · exact hBA.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · refine borelJoinStep_mix_mono hmass' (BorelJoinLines_mixC hN (sq_nonneg As) hmix) ?_
    have h6 : 17 * A' ^ 2 ≤ C * A' ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    linarith
  · intro w hw x
    refine (BorelJoinLines_diag hN hw hCP x (hdiag w hw x)).trans ?_
    linarith
  · intro w hw
    have hkw : 𝔟 ^ aExp ≤ 𝔟 ^ kwExp :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [aExp, kwExp])
    have hk1 : 1 ≤ 𝔟 ^ kwExp := Real.one_le_rpow h𝔟1 (by norm_num [kwExp])
    have ht : 0 ≤ CP * 𝔟 ^ aExp * As ^ 2 :=
      mul_nonneg (mul_nonneg hCP (Real.rpow_nonneg h𝔟0.le _)) (sq_nonneg _)
    refine borelJoinStep_mix_mono hmass' (BorelJoinLines_mixN hN hw ht (hmixN w hw)) ?_
    have h6 : CP * 𝔟 ^ aExp * As ^ 2 ≤ CP * 𝔟 ^ kwExp * (4 * A' ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hkw hCP) hAs2 (sq_nonneg _)
        (mul_nonneg hCP (Real.rpow_nonneg h𝔟0.le _))
    have h7 : 1 ≤ 𝔟 ^ kwExp * A' ^ 2 := one_le_mul_of_one_le_of_one_le hk1 hA2
    have h8 : (8 * CP + 1) * (𝔟 ^ kwExp * A' ^ 2) ≤ C * (𝔟 ^ kwExp * A' ^ 2) :=
      mul_le_mul_of_nonneg_right hCP' (by linarith)
    linear_combination 2 * h6 + h7 + h8

end

end AndersonEdge
