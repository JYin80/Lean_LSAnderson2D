module

public import Anderson2D.Stage.ConjPassiveDil

/-!
# Passive conjugation: the starts of the paths and the constants

The deterministic links of the second half of §14.6 of Proposition 8 [wa:prop], (14.16)
[wa:tworates] and (14.17) [wa:pass4], between the states of a stage:

* the inputs of the step at a state for one exponent, from the lines of §§14.2–14.6, and their
  change over one step of the grid and across a join;
* the state before the first join, by the regularized conjugation of §14.5;
* the ratio of the moving to the frozen exponent and the reset (8.20) [eq-B11-11-447];
* the constants `L₂`, `L₃`, the grid rate and `a_p`, in this order, with the hypotheses of
  (14.14) [wa:trace] and the passive line that they give.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### The inputs of the step at a state -/

section Base

variable {l : ℕ} [NeZero l]

/-- The inputs of the passive step of §14.6 at a state for one exponent `φ`, at every rate
`|r| ≤ a`, `T = e^{rφ}Ce^{−rφ}`: a positive solution, `p_{ω,x} ≤ C_p` at every width, `‖T‖ ≤ L`,
`‖Te_x‖² ≤ A Kc_x`, and (14.15) [wa:active] with the factor `Q`. -/
def ConjPassiveStart_Base (d : RespData l) (φ : Site l → ℝ) (a 𝔟 Cp L A Q : ℝ) : Prop :=
  RootState d ∧ PassiveDiagLine d Cp ∧ ∀ r : ℝ, |r| ≤ a →
    OpLe (conjPassiveCol_T (realL d) φ r 1) L ∧
    (∀ x, ∑ z, ‖conjPassiveCol_T (realL d) φ r 1 z x‖ ^ 2 ≤ A * (d.m * d.mass x)) ∧
    ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ Q * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000))) ∧
      (∀ v : Site l → ℂ, wNorm 4 d.mass (conjPassiveCol_T (realL d) φ r 1 *ᵥ v) ≤
        t₁ * Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
      ∀ x, wNorm 4 d.mass (fun z => conjPassiveCol_T (realL d) φ r 1 z x) ≤
        t₂ * Real.sqrt (d.m * d.mass x)

/-- Scaling the exponent scales the rate. -/
theorem conjPassiveStart_T_scale (L : Matrix (Site l) (Site l) ℝ) (φ : Site l → ℝ) (c r w : ℝ) :
    conjPassiveCol_T L (fun x => c * φ x) r w = conjPassiveCol_T L φ (c * r) w := by
  have h : ∀ z : ℂ, Wz (fun x => c * φ x) z = Wz φ (c * z) := fun z => by
    unfold Wz
    congr 1
    funext x
    push_cast
    ring_nf
  unfold conjPassiveCol_T
  rw [h, h]
  push_cast
  ring_nf

/-- The inputs for the exponent `φ` up to the rate `a` are those for `cφ` up to `a/c`. -/
theorem conjPassiveStart_scale {d : RespData l} {φ : Site l → ℝ} {a 𝔟 Cp L A Q c : ℝ}
    (hc : 0 < c) (h : ConjPassiveStart_Base d φ a 𝔟 Cp L A Q) :
    ConjPassiveStart_Base d (fun x => c * φ x) (a / c) 𝔟 Cp L A Q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun r hr => ?_⟩
  simp only [conjPassiveStart_T_scale]
  refine h3 (c * r) ?_
  rw [abs_mul, abs_of_pos hc]
  rw [le_div_iff₀ hc] at hr
  linarith

/-- The inputs are monotone in the rate and in the constants. -/
theorem conjPassiveStart_mono {d : RespData l} {φ : Site l → ℝ}
    {a a' 𝔟 Cp Cp' L L' A A' Q Q' : ℝ} (h𝔟 : 0 ≤ 𝔟) (hL0 : 0 ≤ L)
    (h : ConjPassiveStart_Base d φ a 𝔟 Cp L A Q) (ha : a' ≤ a) (hCp : Cp ≤ Cp') (hL : L ≤ L')
    (hA : A ≤ A') (hQ : Q ≤ Q') : ConjPassiveStart_Base d φ a' 𝔟 Cp' L' A' Q' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun w hw x => (h2 w hw x).trans hCp, fun r hr => ?_⟩
  obtain ⟨h4, h5, t₁, t₂, h6, h7⟩ := h3 r (hr.trans ha)
  refine ⟨conjPassiveCol_opLe_mono h4 hL0 hL, fun x => (h5 x).trans ?_, t₁, t₂, h6.trans ?_, h7⟩
  · exact mul_le_mul_of_nonneg_right hA (conjPassiveCol_im_diag d h1 x).2.1.le
  · exact mul_le_mul_of_nonneg_right hQ (mul_nonneg (Real.rpow_nonneg h1.2.1.le _)
      (Real.rpow_nonneg h𝔟 _))

/-- The two constants of a fourth-norm bound are nonnegative. -/
private theorem cps_nonneg {d : RespData l} (hd : RootState d) {M : Matrix (Site l) (Site l) ℂ}
    {t₁ t₂ : ℝ} (h1 : ∀ v : Site l → ℂ, wNorm 4 d.mass (M *ᵥ v) ≤
      t₁ * Real.sqrt (∑ x, ‖v x‖ ^ 2))
    (h2 : ∀ x, wNorm 4 d.mass (fun z => M z x) ≤ t₂ * Real.sqrt (d.m * d.mass x)) :
    0 ≤ t₁ ∧ 0 ≤ t₂ := by
  have hmass := (field_markov d hd).2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty (Site l) := inferInstance
  constructor
  · have h := (Return.transferSquares_w4_nonneg d.mass hmass _).trans (h1 (Pi.single x₀ 1))
    have e : ∑ x, ‖(Pi.single x₀ 1 : Site l → ℂ) x‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    rwa [e, Real.sqrt_one, mul_one] at h
  · have h := (Return.transferSquares_w4_nonneg d.mass hmass _).trans (h2 x₀)
    exact nonneg_of_mul_nonneg_left h
      (Real.sqrt_pos.2 (conjPassiveCol_im_diag d hd x₀).2.1)

private theorem cps_sign {σ : ℝ} (h : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases h with rfl | rfl <;> simp

private theorem cps_sign_mul {σ σ' : ℝ} (h : σ = 1 ∨ σ = -1) (h' : σ' = 1 ∨ σ' = -1) :
    σ' * σ = 1 ∨ σ' * σ = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

/-- Bounded widths of §14.6 at a state: `‖ωT_ω‖ ≤ 2` for `1 ≤ ω ≤ Λ₀` and every rate up to
`c(L, Λ₀)a`. -/
theorem conjPassiveStart_bounded (L Λ₀ : ℝ) (hΛ₀ : 1 ≤ Λ₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (φ : Site l → ℝ)
      (a 𝔟 Cp A Q : ℝ), 0 < a → 0 ≤ L → ConjPassiveStart_Base d φ a 𝔟 Cp L A Q →
        ∀ w r : ℝ, 1 ≤ w → w ≤ Λ₀ → |r| ≤ c * a →
          OpLe (w • conjPassiveCol_T (realL d) φ r w) 2 := by
  obtain ⟨c, hc, hc1, h⟩ := conjPassiveCol_width (max 1 L) Λ₀ (le_max_left _ _) hΛ₀
  refine ⟨c, hc, hc1, ?_⟩
  intro l _ d φ a 𝔟 Cp A Q ha hL hb w r hw hwΛ hr
  have hA : ∀ r' : ℝ, |r'| ≤ a → OpLe ((1 : ℝ) • conjPassiveCol_T (realL d) φ r' 1) (max 1 L) :=
    fun r' hr' => by
      rw [one_smul]
      exact conjPassiveCol_opLe_mono (hb.2.2 r' hr').1 hL (le_max_right _ _)
  exact h (Site l) (realL d) φ a 1 w r (conjPassiveCol_lap d hb.1).1 ha one_pos hw (by linarith)
    (hA a (abs_of_pos ha).le) (hA (-a) (by rw [abs_neg, abs_of_pos ha])) hr

/-- (14.17) [wa:pass4] at a state with the factor two, from the inputs with `A = 4`, `Q = 2`: in
the range `ω ≤ 8𝔟^θ` from (14.15) [wa:active] alone, and above it from the cap `L₂` at the tenfold
rate at one width `𝔟^θ/2 ≤ t' ≤ ω`. -/
theorem conjPassiveStart_four (L₂ Cp : ℝ) (hL₂ : 1 ≤ L₂) (hCp : 1 ≤ Cp) :
    ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → ∀ (l : ℕ) [NeZero l] (d : RespData l)
      (φ : Site l → ℝ) (a L r w : ℝ), ConjPassiveStart_Base d φ a 𝔟 Cp L 4 2 → 1 ≤ w →
      10 * |r| ≤ a →
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpLe (w • conjPassiveCol_T (realL d) φ (σ * r) w) L₂) →
      (w ≤ 8 * 𝔟 ^ (1e-16 : ℝ) ∨ ∃ t' : ℝ, 1 ≤ t' ∧ 𝔟 ^ (1e-16 : ℝ) / 2 ≤ t' ∧ t' ≤ w ∧
        ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          OpLe (t' • conjPassiveCol_T (realL d) φ (σ * (10 * r)) t') L₂) →
      (∀ v : Site l → ℂ, wNorm 4 d.mass (conjPassiveCol_T (realL d) φ r w *ᵥ v) ≤
        d.m ^ (1 / 4 : ℝ) * (2 * 𝔟 ^ (-(dExp / 10 ^ 8))) / Real.sqrt w *
          Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
      ∀ x, wNorm 4 d.mass (fun z => conjPassiveCol_T (realL d) φ r w z x) ≤
        d.m ^ (1 / 4 : ℝ) * (2 * 𝔟 ^ (-(dExp / 10 ^ 8))) * Real.sqrt (w * d.m * d.mass x) := by
  obtain ⟨𝔟₁, h𝔟₁, hp4⟩ := conjPassiveCol_pass4 L₂ Cp hL₂ hCp
  obtain ⟨𝔟₂, h𝔟₂, hb2⟩ := conjPassiveCol_large (18 * (1 + L₂)) 1.9e-15 (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ (50000 / dExp) := ⟨_, rfl⟩
  have hdE : 0 < dExp := by norm_num [dExp]
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow (by norm_num) (by positivity)
  have hq0 : 0 < q := by linarith
  have hqd : q ^ (dExp / 50000) = 2 := by
    rw [hq, ← Real.rpow_mul (by norm_num)]
    have : 50000 / dExp * (dExp / 50000) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hqχ : q ^ (dExp / 10 ^ 8) ≤ 2 := by
    rw [hq, ← Real.rpow_mul (by norm_num)]
    have : 50000 / dExp * (dExp / 10 ^ 8) = 1 / 2000 := by field_simp; norm_num
    rw [this]
    calc (2 : ℝ) ^ (1 / 2000 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  refine ⟨max (𝔟₁ * q) 𝔟₂, h𝔟₂.trans (le_max_right _ _), ?_⟩
  intro 𝔟 h𝔟 l _ d φ a L r w hbase hw hra hcap hfar
  obtain ⟨hd, hdiag, hact⟩ := hbase
  have h2 := hb2 𝔟 ((le_max_right _ _).trans h𝔟)
  have hb : 1 ≤ 𝔟 := h𝔟₂.trans ((le_max_right _ _).trans h𝔟)
  have hb0 : 0 < 𝔟 := by linarith
  have hr0 := abs_nonneg r
  have hw0 : 0 < w := by linarith
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw0
  have hmass := (field_markov d hd).2.2.2.2.1
  have hsym := (conjPassiveCol_lap d hd).1
  have hm : 0 < d.m := hd.2.1
  have hsr : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → |σ * r| ≤ a ∧ |σ * (10 * r)| ≤ a := fun σ hσ => by
    rw [abs_mul, abs_mul, abs_mul, cps_sign hσ, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    constructor <;> linarith
  obtain ⟨-, hc1, t₁, t₂, hsum, ha1, ha2⟩ := hact r (by linarith)
  rcases hfar with hwθ | hfar
  · -- the first range
    obtain ⟨ht₁, ht₂⟩ := cps_nonneg hd ha1 ha2
    have hd1 : dExp / 50000 = 2e-15 := by norm_num [dExp]
    have hd2 : dExp / 10 ^ 8 = 1e-18 := by norm_num [dExp]
    rw [hd1] at hsum
    rw [hd2]
    set K4 := d.m ^ (1 / 4 : ℝ) with hK4
    have hK40 : 0 < K4 := Real.rpow_pos_of_pos hm _
    set Y := K4 * 𝔟 ^ (-(1e-18 : ℝ)) with hY
    have hY0 : 0 < Y := mul_pos hK40 (Real.rpow_pos_of_pos hb0 _)
    have hp : 0 ≤ 𝔟 ^ (-(2e-15 : ℝ)) := by positivity
    have hfirst : ∀ v : Site l → ℂ, wNorm 4 d.mass (conjPassiveCol_T (realL d) φ r w *ᵥ v) ≤
        Y / 3 / Real.sqrt w * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
      have hcap1 : OpLe (w • conjPassiveCol_T (realL d) φ r w) L₂ := by
        have := hcap 1 (Or.inl rfl)
        rwa [one_mul] at this
      intro v
      refine (conjPassiveCol_four_near hsym φ hw (by linarith) ht₁ hcap1 ha1 v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [le_div_iff₀ hsw]
      have hsw2 : Real.sqrt w ≤ 3 * 𝔟 ^ (5e-17 : ℝ) := by
        refine (Real.sqrt_le_left (by positivity)).2 (hwθ.trans ?_)
        rw [mul_pow, ← Real.rpow_mul_natCast hb0.le]
        have : (5e-17 : ℝ) * ((2 : ℕ) : ℝ) = 1e-16 := by norm_num
        rw [this]
        have : 0 ≤ 𝔟 ^ (1e-16 : ℝ) := by positivity
        nlinarith
      have h3 : t₁ ≤ 2 * (K4 * 𝔟 ^ (-(2e-15 : ℝ))) := by linarith
      have h4 : 𝔟 ^ (1.9e-15 : ℝ) * (𝔟 ^ (-(2e-15 : ℝ)) * 𝔟 ^ (5e-17 : ℝ)) ≤
          𝔟 ^ (-(1e-18 : ℝ)) := by
        rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
        exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      have hp1 : 0 ≤ 𝔟 ^ (-(2e-15 : ℝ)) * 𝔟 ^ (5e-17 : ℝ) := by positivity
      calc t₁ * (1 + L₂) * Real.sqrt w
          ≤ 2 * (K4 * 𝔟 ^ (-(2e-15 : ℝ))) * (1 + L₂) * (3 * 𝔟 ^ (5e-17 : ℝ)) := by gcongr
        _ = K4 / 3 * (18 * (1 + L₂) * (𝔟 ^ (-(2e-15 : ℝ)) * 𝔟 ^ (5e-17 : ℝ))) := by ring
        _ ≤ K4 / 3 * (𝔟 ^ (1.9e-15 : ℝ) * (𝔟 ^ (-(2e-15 : ℝ)) * 𝔟 ^ (5e-17 : ℝ))) := by gcongr
        _ ≤ K4 / 3 * 𝔟 ^ (-(1e-18 : ℝ)) := by gcongr
        _ = Y / 3 := by rw [hY]; ring
    refine ⟨fun v => (hfirst v).trans ?_, fun x => ?_⟩
    · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hsw.le)
        (Real.sqrt_nonneg _)
      have : K4 * (2 * 𝔟 ^ (-(1e-18 : ℝ))) = 2 * Y := by rw [hY]; ring
      rw [this]
      linarith
    · have hk := (conjPassiveCol_im_diag d hd x).2.1
      have h3 := conjPassiveCol_four_col hsym φ hmass hw
        (X := Y / 3 / Real.sqrt w) (A₀ := 2) (t₂ := t₂) (r := r) (by positivity) (by norm_num)
        hfirst x ((hc1 x).trans (le_of_eq (by ring))) (ha2 x)
      refine h3.trans ?_
      rw [mul_assoc w, Real.sqrt_mul hw0.le, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h4 : t₂ ≤ Y / 3 * Real.sqrt w := by
        have h5 : t₂ ≤ 2 * (K4 * 𝔟 ^ (-(2e-15 : ℝ))) := by linarith
        have h6 : 𝔟 ^ (1.9e-15 : ℝ) * 𝔟 ^ (-(2e-15 : ℝ)) ≤ 𝔟 ^ (-(1e-18 : ℝ)) := by
          rw [← Real.rpow_add hb0]
          exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
        have h7 : (6 : ℝ) ≤ 𝔟 ^ (1.9e-15 : ℝ) := by linarith
        have h8 : 1 ≤ Real.sqrt w := Real.one_le_sqrt.2 hw
        calc t₂ ≤ 2 * (K4 * 𝔟 ^ (-(2e-15 : ℝ))) := h5
          _ = K4 / 3 * (6 * 𝔟 ^ (-(2e-15 : ℝ))) := by ring
          _ ≤ K4 / 3 * (𝔟 ^ (1.9e-15 : ℝ) * 𝔟 ^ (-(2e-15 : ℝ))) := by gcongr
          _ ≤ K4 / 3 * 𝔟 ^ (-(1e-18 : ℝ)) := by gcongr
          _ = Y / 3 := by rw [hY]; ring
          _ ≤ Y / 3 * Real.sqrt w := le_mul_of_one_le_right (by positivity) h8
      have h5 : (w - 1) * (Y / 3 / Real.sqrt w) * 2 ≤ 2 / 3 * Y * Real.sqrt w := by
        rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hsw]
        have h6 : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw0.le
        nlinarith
      have h6 : K4 * (2 * 𝔟 ^ (-(1e-18 : ℝ))) = 2 * Y := by rw [hY]; ring
      rw [h6]
      have : 0 ≤ Y * Real.sqrt w := by positivity
      linarith
  · -- the second range, with the base `𝔟/q`
    have hbq : 𝔟₁ ≤ 𝔟 / q := by
      rw [le_div_iff₀ hq0]
      exact (le_max_left _ _).trans h𝔟
    have hbq0 : 0 < 𝔟 / q := by positivity
    obtain ⟨t', ht1, ht2, ht3, ht4⟩ := hfar
    have hθ : (𝔟 / q) ^ (1e-16 : ℝ) ≤ 𝔟 ^ (1e-16 : ℝ) :=
      Real.rpow_le_rpow hbq0.le (div_le_self hb0.le hq1) (by norm_num)
    have e1 : (𝔟 / q) ^ (-(dExp / 50000)) = 2 * 𝔟 ^ (-(dExp / 50000)) := by
      rw [Real.div_rpow hb0.le hq0.le, Real.rpow_neg hq0.le (dExp / 50000), hqd, div_inv_eq_mul,
        mul_comm]
    have e2 : (𝔟 / q) ^ (-(dExp / 10 ^ 8)) ≤ 2 * 𝔟 ^ (-(dExp / 10 ^ 8)) := by
      rw [Real.div_rpow hb0.le hq0.le, Real.rpow_neg hq0.le (dExp / 10 ^ 8), div_inv_eq_mul,
        mul_comm]
      exact mul_le_mul_of_nonneg_right hqχ (Real.rpow_nonneg hb0.le _)
    have hK4 : 0 ≤ d.m ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm.le _
    obtain ⟨h5, h6⟩ := hp4 (𝔟 / q) hbq l d hd φ r w hw hdiag
      (fun σ hσ => ⟨hcap σ hσ, fun x =>
        ⟨((hact _ (hsr σ hσ).1).2.1 x).trans (le_of_eq (by ring)),
          ((hact _ (hsr σ hσ).2).2.1 x).trans (le_of_eq (by ring))⟩⟩)
      ⟨t₁, t₂, hsum.trans (le_of_eq (by rw [e1]; ring)), ha1, ha2⟩
      (fun _ => ⟨t', ht1, by linarith, ht3, ht4⟩)
    refine ⟨fun v => (h5 v).trans ?_, fun x => (h6 x).trans ?_⟩
    · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hsw.le)
        (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left e2 hK4
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hK4) (Real.sqrt_nonneg _)

/-- The provisional bounds of (14.14) [wa:trace] at a state of a window (§14.6): there are a width
`t₀`, a rate factor `c` and `𝔟₀` such that the inputs with `A = 4`, `Q = 2`, the cap `L₂` in both
signs at the width `ω ≥ t₀` and the rate `|r| ≤ ca` and, for `ω > 8𝔟^θ`, the cap `L₂` at the
tenfold rate at one smaller shift with width at least `𝔟^θ/2`, give the column factor `1/4` and
(14.17) [wa:pass4] with the saving `2𝔟^{−χ}`. -/
theorem conjPassiveStart_gate (L L₂ Cp : ℝ) (hL : 0 ≤ L) (hL₂ : 2 ≤ L₂) (hCp : 1 ≤ Cp) :
    ∃ t₀ c 𝔟₀ : ℝ, 1 ≤ t₀ ∧ 0 < c ∧ c ≤ 1 / 10 ∧ 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 →
      ∀ (l : ℕ) [NeZero l] (d : RespData l) (φ : Site l → ℝ) (a r v : ℝ), 0 < a →
      ConjPassiveStart_Base d φ a 𝔟 Cp L 4 2 → |r| ≤ c * a → 0 ≤ v →
      t₀ ≤ passiveWidth d.β v →
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
        conjPassiveCol_T (realL d) φ (σ * r) (passiveWidth d.β v)) L₂) →
      (passiveWidth d.β v ≤ 8 * 𝔟 ^ (1e-16 : ℝ) ∨ ∃ v' : ℝ, 0 ≤ v' ∧ v' ≤ v ∧
        𝔟 ^ (1e-16 : ℝ) / 2 ≤ passiveWidth d.β v' ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          OpLe (passiveWidth d.β v' •
            conjPassiveCol_T (realL d) φ (σ * (10 * r)) (passiveWidth d.β v')) L₂) →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ConjPassiveDil_Caps d φ (σ * r) v L₂ (1 / 4) (2 * 𝔟 ^ (-(dExp / 10 ^ 8))) := by
  obtain ⟨C, hC1, hrates⟩ := conjPassiveCol_rates L₂ Cp (by linarith) hCp
  obtain ⟨𝔟₀, h𝔟₀, hfour⟩ := conjPassiveStart_four L₂ Cp (by linarith) hCp
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = (4 * C) ^ (1 / 0.45 : ℝ) := ⟨_, rfl⟩
  have h4C : 1 ≤ 4 * C := by linarith
  have ht1 : 1 ≤ t₀ := by rw [ht₀]; exact Real.one_le_rpow h4C (by norm_num)
  have htC : C * t₀ ^ (-(0.45 : ℝ)) = 1 / 4 := by
    rw [ht₀, ← Real.rpow_mul (by linarith)]
    have : (1 / 0.45 : ℝ) * -(0.45 : ℝ) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    field_simp
  obtain ⟨c, hc, hc1, hbd⟩ := conjPassiveStart_bounded L t₀ ht1
  refine ⟨t₀, c / 10, 𝔟₀, ht1, by positivity, by linarith, h𝔟₀, ?_⟩
  intro 𝔟 h𝔟 l _ d φ a r v ha hbase hr hv hω hcap hfar σ hσ
  obtain ⟨hd, hdiag, hact⟩ := hbase
  have hβ := hd.1
  have hω1 : 1 ≤ passiveWidth d.β v := ht1.trans hω
  have hsym := (conjPassiveCol_lap d hd).1
  have hr10 : 10 * |r| ≤ c * a := by linarith
  have hca : c * a ≤ a := mul_le_of_le_one_left ha.le hc1
  have habs : ∀ s : ℝ, s = 1 ∨ s = -1 → |s * (10 * r)| = 10 * |r| := fun s hs => by
    rw [abs_mul, abs_mul, cps_sign hs, abs_of_pos (by norm_num : (0 : ℝ) < 10), one_mul]
  have hcol := hrates (Site l) (realL d) φ r t₀ (passiveWidth d.β v) hsym ht1 hω
    (fun s hs => ⟨hcap s hs, conjPassiveCol_opLe_mono
      (hbd l d φ a 𝔟 Cp 4 2 ha hL ⟨hd, hdiag, hact⟩ t₀ _ ht1 le_rfl (by
        rw [habs s hs]; exact hr10)) (by norm_num) hL₂, fun x => by
          rw [(conjPassiveCol_im_diag d hd x).1]
          exact ((hact _ (by rw [habs s hs]; linarith)).2.1 x).trans (le_of_eq (by ring))⟩)
    (fun x => by
      rw [(conjPassiveCol_im_diag d hd x).1]
      have h3 := hdiag t₀ ht1 x
      rw [div_le_iff₀ (conjPassiveCol_im_diag d hd x).2.1] at h3
      refine le_trans (le_of_eq ?_) h3
      rw [passiveN, (conjPassiveCol_passive d hd).1]
      simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul]
      rw [Complex.star_def, Complex.sub_conj]
      field_simp
      simp) σ hσ
  have h4 := hfour 𝔟 h𝔟 l d φ a L (σ * r) (passiveWidth d.β v) ⟨hd, hdiag, hact⟩ hω1
    (by rw [abs_mul, cps_sign hσ]; linarith)
    (fun s hs => by rw [← mul_assoc]; exact hcap _ (cps_sign_mul hσ hs))
    (hfar.imp id fun ⟨v', h1, h2, h3, h5⟩ => ⟨passiveWidth d.β v', by
        rw [passiveWidth]
        have : 0 ≤ v' / d.β := by positivity
        linarith, h3, by
        rw [passiveWidth, passiveWidth]
        have := div_le_div_of_nonneg_right h2 hβ.le
        linarith, fun s hs => by
        have := h5 _ (cps_sign_mul hσ hs)
        rwa [show s * (10 * (σ * r)) = s * σ * (10 * r) by ring]⟩)
  refine ⟨hcap σ hσ, fun x => ?_, h4.1, h4.2⟩
  have := hcol x
  rwa [htC, (conjPassiveCol_im_diag d hd x).1] at this

/-- The inputs of the step from the lines of a state: the normalized row test of §14.5, (14.15)
[wa:active] with the cap `L₁` and `p_{ω,x} ≤ C_pass` give them for the exponent `(F/(ℓ_sR))^b` up to
the rate `min(a_ac, τδ^b/(2(1 + τ)))ζ^b/2`, with `A = 2` and `Q = 1`. -/
theorem conjPassiveStart_base (d : RespData l) (hd : RootState d) {Fam : Set (Site l → ℝ)}
    {𝔪 side DS δ ζ b τ R j₀ s 𝔟 aac Ccol L₁ Cp : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ) (hb : 0 < b)
    (hb1 : b ≤ 1) (hτ : 0 < τ) (hR : 0 < R)
    (hrow : RowLine d 𝔪 side DS R δ ζ b τ j₀ s 1)
    (hact : ActiveConjLine d Fam 𝔟 aac ζ b R Ccol L₁) (hdiag : PassiveDiagLine d Cp)
    {F : Site l → ℝ} (hF : F ∈ Fam) (hFl : LipOne F) :
    ConjPassiveStart_Base d (conjPassiveCol_phi d b R F)
      (min aac (τ * δ ^ b / (2 * (1 + τ))) / 2 * ζ ^ b) 𝔟 Cp L₁ 2 1 := by
  set φ := conjPassiveCol_phi d b R F with hφ
  have hζb : 0 < ζ ^ b := Real.rpow_pos_of_pos hζ _
  obtain ⟨-, hC1⟩ := conjPassiveCol_passive d hd
  refine ⟨hd, hdiag, fun r hr => ?_⟩
  have h2r : |2 * r| ≤ min aac (τ * δ ^ b / (2 * (1 + τ))) * ζ ^ b := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hr0 := abs_nonneg r
  have hra : |r| / ζ ^ b ≤ aac := by
    rw [div_le_iff₀ hζb]
    have h1 := mul_le_mul_of_nonneg_right (min_le_left aac (τ * δ ^ b / (2 * (1 + τ)))) hζb.le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2r
    linarith
  obtain ⟨σ, hσ, hrσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * (|r| / ζ ^ b * ζ ^ b) = r := by
    rw [div_mul_cancel₀ _ hζb.ne']
    rcases le_total 0 r with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨h1, -, t₁, t₂, h3, h4, h5⟩ := hact (|r| / ζ ^ b) (by positivity) hra F hF σ hσ
  rw [conjPassiveCol_conjW, conjPassiveCol_conjW_neg, hC1, hrσ] at h1 h4 h5
  refine ⟨h1, fun x => ?_, t₁, t₂, by rw [one_mul]; exact h3, h4, h5⟩
  -- the columns, by Cauchy–Schwarz between the rates `0` and `2r`
  obtain ⟨hI1, hI2, hI3⟩ := conjPassiveCol_im_diag d hd x
  have h6 := conjPassiveCol_row d hd hδ hζ hb hb1 hτ hR hrow.2.1 hFl (r := 2 * r)
    (h2r.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hζb.le)) x
  have h7 : ∑ z, ‖Cw (realL d) 1 z x‖ ^ 2 = d.m * d.mass x := by
    rw [← hC1]
    simp only [hI3]
    rw [← Finset.mul_sum, (field_markov d hd).2.1 x, mul_one]
  have h8 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z => Real.exp (2 * r * (φ z - φ x)) * ‖Cw (realL d) 1 z x‖)
    (fun z => ‖Cw (realL d) 1 z x‖)
  have e1 : ∀ z, Real.exp (2 * r * (φ z - φ x)) * ‖Cw (realL d) 1 z x‖ * ‖Cw (realL d) 1 z x‖ =
      ‖conjPassiveCol_T (realL d) φ r 1 z x‖ ^ 2 := fun z => by
    rw [conjPassiveCol_T, conjPassiveCol_conj_norm, mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have e2 : ∀ z, (Real.exp (2 * r * (φ z - φ x)) * ‖Cw (realL d) 1 z x‖) ^ 2 =
      ‖conjPassiveCol_T (realL d) φ (2 * r) 1 z x‖ ^ 2 := fun z => by
    rw [conjPassiveCol_T, conjPassiveCol_conj_norm]
  simp only [e1, e2, h7] at h8
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h8.trans ?_)
  calc _ ≤ 2 ^ 2 * (d.m * d.mass x) * (d.m * d.mass x) := mul_le_mul_of_nonneg_right h6 hI2.le
    _ = _ := by ring

/-- The passive line of §14.6 at a state from the inputs with `A = 4`, `Q = 2`: there are factors
`c₁(L, Λ₀)`, `c₂(L₂)` such that, for `𝔟 ≥ 𝔟₀`, inputs up to the rate `a₀ζ^b`, a grid rate
`ã ≤ c₁a₀`, the bound `P` of the conjugated `C⁻¹` and the caps `L₂` at the dyadic widths `ω > Λ₀`,
at the rate `ã` for `ω ≤ 𝔟^θ` and `ã/10` above, give the cap `L₂` and (14.17) [wa:pass4] at every
width with the rate `a_p = c₂ã/10`. -/
theorem conjPassiveStart_line (L L₂ Cp Λ₀ : ℝ) (hL : 0 ≤ L) (hL₂ : 2 ≤ L₂) (hCp : 1 ≤ Cp)
    (hΛ₀ : 2 ≤ Λ₀) :
    ∃ c₁ c₂ 𝔟₀ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c₂ ∧ c₂ ≤ 1 ∧ 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 →
    ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d → ∀ (Fam : Set (Site l → ℝ))
      (𝔪 ζ b R a₀ ag Cp4 P vlo vhi : ℝ), 0 < ζ → 0 < a₀ → 0 < ag → ag ≤ c₁ * a₀ → 2 ≤ Cp4 →
      (∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassiveCol_phi d b R F) (a₀ * ζ ^ b) 𝔟 Cp L 4 2) →
      vlo ≤ d.β / 2 → 0 ≤ P → 2 * P + 2 ≤ 1 + vhi / d.β →
      (∀ F ∈ Fam, ∀ r : ℝ, |r| ≤ ag * ζ ^ b →
        OpLe (Wz (conjPassiveCol_phi d b R F) (r : ℂ) * d.C⁻¹ *
          Wz (conjPassiveCol_phi d b R F) (-(r : ℂ))) P) →
      (∀ v ∈ dyadGrid vlo vhi, Λ₀ < passiveWidth d.β v → ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        OpLe (passiveWidth d.β v • conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F)
          (σ * (passRate 𝔟 ag (passiveWidth d.β v) * ζ ^ b)) (passiveWidth d.β v)) L₂) →
      PassConjLine d Fam 𝔪 𝔟 (c₂ * ag / 10) ζ b R Cp4 L₂ := by
  obtain ⟨c₁, hc₁, hc₁1, hw1⟩ := conjPassiveStart_bounded L Λ₀ (by linarith)
  obtain ⟨c₂, hc₂, hc₂1, hw2⟩ := conjPassiveCol_width L₂ 2 (by linarith) (by norm_num)
  obtain ⟨𝔟₀, h𝔟₀, hp4⟩ := conjPassiveStart_four 2 Cp (by norm_num) hCp
  refine ⟨c₁, c₂, 𝔟₀, hc₁, hc₁1, hc₂, hc₂1, h𝔟₀, ?_⟩
  intro 𝔟 h𝔟 l _ d hd Fam 𝔪 ζ b R a₀ ag Cp4 P vlo vhi hζ ha₀ hag hagc hCp4 hbase hvlo hP hvhi
    hinv hgrid
  have hb0 : 0 < 𝔟 := by linarith
  have hβ : 0 < d.β := hd.1
  have hζb : 0 < ζ ^ b := Real.rpow_pos_of_pos hζ _
  have hsym := (conjPassiveCol_lap d hd).1
  have hrate : ∀ w, ag / 10 ≤ passRate 𝔟 ag w ∧ passRate 𝔟 ag w ≤ ag := fun w => by
    unfold passRate
    split_ifs <;> constructor <;> linarith
  -- the cap two at every width
  have hcap : ∀ F ∈ Fam, ∀ w : ℝ, 1 ≤ w → ∀ r : ℝ, |r| ≤ c₂ * passRate 𝔟 ag w * ζ ^ b →
      OpLe (w • conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r w) 2 := by
    intro F hF w hw r hr
    set φ := conjPassiveCol_phi d b R F with hφ
    have hr1 : |r| ≤ ag * ζ ^ b := by
      refine hr.trans (mul_le_mul_of_nonneg_right ?_ hζb.le)
      have h1 := (hrate w).2
      have h2 := (hrate w).1
      nlinarith
    -- bounded widths
    have hnear : ∀ w' r' : ℝ, 1 ≤ w' → w' ≤ Λ₀ → |r'| ≤ ag * ζ ^ b →
        OpLe (w' • conjPassiveCol_T (realL d) φ r' w') 2 := by
      intro w' r' h1 h2 h3
      refine hw1 l d φ (a₀ * ζ ^ b) 𝔟 Cp 4 2 (mul_pos ha₀ hζb) hL (hbase F hF) w' r' h1 h2
        (h3.trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hagc hζb.le
    rcases le_or_gt w Λ₀ with hwΛ | hwΛ
    · exact hnear w r hw hwΛ hr1
    -- the dyadic width below `ω`
    set v := d.β * (w - 1) with hv
    have hv0 : 0 < v := mul_pos hβ (by linarith)
    obtain ⟨e, he1, he2⟩ := exists_mem_Ico_zpow hv0 (one_lt_two : (1 : ℝ) < 2)
    set v₀ : ℝ := (2 : ℝ) ^ e with hv₀
    have he3 : v < 2 * v₀ := by
      rw [zpow_add_one₀ two_ne_zero] at he2
      linarith
    have hv₀0 : 0 < v₀ := by positivity
    have hvw : v / d.β = w - 1 := by rw [hv]; field_simp
    rcases le_or_gt v₀ vhi with hhi | hhi
    · set w₀ := passiveWidth d.β v₀ with hw₀
      have hw₀1 : 1 ≤ w₀ := by
        rw [hw₀, passiveWidth]
        have : 0 ≤ v₀ / d.β := by positivity
        linarith
      have hw₀w : w₀ ≤ w := by
        rw [hw₀, passiveWidth]
        have : v₀ / d.β ≤ v / d.β := div_le_div_of_nonneg_right he1 hβ.le
        linarith
      have hww₀ : w ≤ 2 * w₀ := by
        rw [hw₀, passiveWidth]
        have : v / d.β ≤ 2 * (v₀ / d.β) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right he3.le hβ.le
        linarith
      have hmono : passRate 𝔟 ag w ≤ passRate 𝔟 ag w₀ := by
        unfold passRate
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (hw₀w.trans h1) h2
        · linarith
        · exact le_rfl
      have hA0 : 0 < passRate 𝔟 ag w₀ * ζ ^ b :=
        mul_pos (lt_of_lt_of_le (by positivity) (hrate w₀).1) hζb
      have hgr : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          OpLe (w₀ • conjPassiveCol_T (realL d) φ (σ * (passRate 𝔟 ag w₀ * ζ ^ b)) w₀) L₂ := by
        intro σ hσ
        rcases le_or_gt w₀ Λ₀ with h1 | h1
        · refine conjPassiveCol_opLe_mono (hnear w₀ _ hw₀1 h1 ?_) (by norm_num) hL₂
          rw [abs_mul, cps_sign hσ, one_mul, abs_of_pos hA0]
          exact mul_le_mul_of_nonneg_right (hrate w₀).2 hζb.le
        · have hvlo' : vlo ≤ v₀ := by
            have : d.β * 1 ≤ v := by
              rw [hv]
              exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
            linarith
          exact hgrid v₀ ⟨e, rfl, hvlo', hhi⟩ h1 F hF σ hσ
      refine hw2 (Site l) (realL d) φ (passRate 𝔟 ag w₀ * ζ ^ b) w₀ w r hsym hA0 (by linarith)
        hw₀w hww₀ ?_ ?_ ?_
      · simpa using hgr 1 (Or.inl rfl)
      · simpa using hgr (-1) (Or.inr rfl)
      · refine hr.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono hζb.le) hc₂.le
    · -- the tail
      have h1 := hinv F hF r hr1
      rw [(conjPassiveCol_lap d hd).2] at h1
      refine conjPassiveCol_tail hsym φ r hP h1 ?_
      have : vhi / d.β ≤ v / d.β := div_le_div_of_nonneg_right (hhi.le.trans he1) hβ.le
      linarith
  -- the line
  intro w hw a' ha'0 ha' F hF σ hσ
  have ha'p : a' ≤ c₂ * ag / 10 := by
    refine ha'.trans ?_
    unfold passRate
    split_ifs
    · exact le_rfl
    · have : 0 < c₂ * ag / 10 := by positivity
      linarith
  set φ := conjPassiveCol_phi d b R F with hφ
  set r := σ * (a' * ζ ^ b) with hr
  have hra : |r| = a' * ζ ^ b := by
    rw [hr, abs_mul, cps_sign hσ, one_mul, abs_of_nonneg (mul_nonneg ha'0 hζb.le)]
  have h10 : 10 * |r| ≤ c₂ * ag * ζ ^ b := by
    rw [hra, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hζb.le
  have hr0 := abs_nonneg r
  have hrw : |r| ≤ c₂ * passRate 𝔟 ag w * ζ ^ b := by
    have h1 := (hrate w).1
    have h2 : c₂ * ag * ζ ^ b / 10 ≤ c₂ * passRate 𝔟 ag w * ζ ^ b := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc₂.le) hζb.le
      linarith
    linarith
  have hsr : ∀ σ' : ℝ, σ' = 1 ∨ σ' = -1 → |σ' * r| = |r| ∧ |σ' * (10 * r)| = 10 * |r| := by
    intro σ' hσ'
    rw [abs_mul σ' r, abs_mul σ' (10 * r), abs_mul 10 r, cps_sign hσ']
    norm_num
  have hmain := hp4 𝔟 h𝔟 l d φ (a₀ * ζ ^ b) L r w (hbase F hF) hw
    (h10.trans (mul_le_mul_of_nonneg_right (by nlinarith) hζb.le))
    (fun σ' hσ' => hcap F hF w hw _ (by rw [(hsr σ' hσ').1]; exact hrw))
    (by
      rcases le_or_gt w (8 * 𝔟 ^ (1e-16 : ℝ)) with h1 | h1
      · exact Or.inl h1
      · have hθ1 : 1 ≤ 𝔟 ^ (1e-16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        refine Or.inr ⟨𝔟 ^ (1e-16 : ℝ), hθ1, by linarith, by linarith, fun σ' hσ' => ?_⟩
        refine hcap F hF _ hθ1 _ ?_
        rw [(hsr σ' hσ').2, passRate, ite_eq_left le_rfl]
        exact h10)
  rw [conjPassiveCol_T_eq d hd]
  have hK : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) :=
    mul_nonneg (Real.rpow_nonneg hd.2.1.le _) (Real.rpow_nonneg hb0.le _)
  have h2K : d.m ^ (1 / 4 : ℝ) * (2 * 𝔟 ^ (-(dExp / 10 ^ 8))) ≤
      Cp4 * d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) := by
    calc _ = 2 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8))) := by ring
      _ ≤ Cp4 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8))) :=
          mul_le_mul_of_nonneg_right hCp4 hK
      _ = _ := by ring
  refine ⟨?_, fun v => (hmain.1 v).trans ?_, fun x => (hmain.2 x).trans ?_⟩
  · have h1 := conjPassiveCol_opLe_mono (hcap F hF w hw r hrw) (by norm_num) hL₂
    exact h1
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2K (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right h2K (Real.sqrt_nonneg _)

end Base

/-! ### The moving exponent and the reset -/

section Reset

variable {l : ℕ} [NeZero l]

/-- The rate `ζ` of §14.5 increases with logarithmic rate at most `1/16`. -/
private theorem cps_ramp {ζm sF i t : ℝ} (hζ : 0 < ζm) (hit : i ≤ t) :
    0 < zetaRamp ζm sF i ∧ zetaRamp ζm sF i ≤ zetaRamp ζm sF t ∧
      zetaRamp ζm sF t ≤ Real.exp ((t - i) / 16) * zetaRamp ζm sF i := by
  have he : 1 ≤ Real.exp ((t - i) / 16) := Real.one_le_exp (by linarith)
  have h1 : ζm * Real.exp ((t - sF) / 16) =
      Real.exp ((t - i) / 16) * (ζm * Real.exp ((i - sF) / 16)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have h0 : 0 < ζm * Real.exp ((i - sF) / 16) := by positivity
  unfold zetaRamp
  rw [h1]
  refine ⟨lt_min one_pos h0, min_le_min le_rfl (le_mul_of_one_le_left h0.le he), ?_⟩
  rw [mul_min_of_nonneg _ _ (by linarith), mul_one]
  exact min_le_min he le_rfl

/-- The length factor `R_s^len` of (14.1) [wa:caps] decreases with logarithmic rate at most
`1/4`. -/
private theorem cps_len {𝔟 s₀ i t : ℝ} (h𝔟 : 0 ≤ 𝔟) (hit : i ≤ t) :
    0 < capLen 𝔟 s₀ t ∧ capLen 𝔟 s₀ t ≤ capLen 𝔟 s₀ i ∧
      capLen 𝔟 s₀ i ≤ Real.exp ((t - i) / 4) * capLen 𝔟 s₀ t := by
  have he : 1 ≤ Real.exp ((t - i) / 4) := Real.one_le_exp (by linarith)
  have hp : 0 ≤ 𝔟 ^ dExp := Real.rpow_nonneg h𝔟 _
  have h1 : 𝔟 ^ dExp * Real.exp (-(i - s₀) / 4) =
      Real.exp ((t - i) / 4) * (𝔟 ^ dExp * Real.exp (-(t - s₀) / 4)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have h0 : 0 ≤ 𝔟 ^ dExp * Real.exp (-(t - s₀) / 4) := by positivity
  unfold capLen
  rw [h1]
  refine ⟨lt_of_lt_of_le one_pos (le_max_left _ _), max_le_max le_rfl
    (le_mul_of_one_le_left h0 he), ?_⟩
  rw [mul_max_of_nonneg _ _ (by linarith), mul_one]
  exact max_le_max he le_rfl

/-- The moving exponent of §14.6 on a stage: `(ζ(t)F/(ℓ_tR_t))^b = θ(ζ(i)F/(ℓ_iR_i))^b` with one
factor `e^{−b(t−i)/2} ≤ θ ≤ e^{−3b(t−i)/16}` for all `F` and all sites. -/
theorem conjPassiveStart_ramp {d₀ d : RespData l} {ζm sF 𝔟 s₀ b i t : ℝ} (hζ : 0 < ζm)
    (h𝔟 : 0 ≤ 𝔟) (hb : 0 < b) (hit : i ≤ t) (hh0 : 0 ≤ d₀.h)
    (hh : d.h = d₀.h * Real.exp (-(t - i))) :
    ∃ θ : ℝ, Real.exp (-(b * (t - i) / 2)) ≤ θ ∧ θ ≤ Real.exp (-(3 * b * (t - i) / 16)) ∧
      ∀ F : Site l → ℝ, (∀ x, 0 ≤ F x) → ∀ x,
        zetaRamp ζm sF t ^ b * conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F x =
          θ * (zetaRamp ζm sF i ^ b * conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F x) := by
  obtain ⟨hz0, hz1, hz2⟩ := cps_ramp (sF := sF) hζ hit
  obtain ⟨hR0, hR1, hR2⟩ := cps_len (s₀ := s₀) h𝔟 hit
  set ζi := zetaRamp ζm sF i
  set ζt := zetaRamp ζm sF t
  set Ri := capLen 𝔟 s₀ i
  set Rt := capLen 𝔟 s₀ t
  have hRi : 0 < Ri := lt_of_lt_of_le hR0 hR1
  have hζt : 0 < ζt := lt_of_lt_of_le hz0 hz1
  set e := Real.exp (-((t - i) / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hsq : Real.sqrt d.h = e * Real.sqrt d₀.h := by
    rw [hh, Real.sqrt_mul hh0, mul_comm]
    congr 1
    rw [he, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1
    ring
  set u := ζt / ζi * (e * (Ri / Rt)) with hu
  have hu0 : 0 < u := by positivity
  have h1 : 1 ≤ ζt / ζi := (one_le_div hz0).2 hz1
  have h2 : ζt / ζi ≤ Real.exp ((t - i) / 16) := (div_le_iff₀ hz0).2 hz2
  have h3 : 1 ≤ Ri / Rt := (one_le_div hR0).2 hR1
  have h4 : Ri / Rt ≤ Real.exp ((t - i) / 4) := (div_le_iff₀ hR0).2 hR2
  have hlo : e ≤ u := by
    rw [hu]
    calc e = 1 * (e * 1) := by ring
      _ ≤ _ := by gcongr
  have hup : u ≤ Real.exp (-(3 * (t - i) / 16)) := by
    calc u ≤ Real.exp ((t - i) / 16) * (e * Real.exp ((t - i) / 4)) := by rw [hu]; gcongr
      _ = _ := by
          rw [he, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  refine ⟨u ^ b, ?_, ?_, fun F hF x => ?_⟩
  · refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow he0.le hlo hb.le)
    rw [he, ← Real.exp_mul]
    congr 1
    ring
  · refine (Real.rpow_le_rpow hu0.le hup hb.le).trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    ring
  · have hX : ∀ (d' : RespData l) (R : ℝ), 0 < R → 0 ≤ F x * Real.sqrt d'.h / R := fun d' R hR =>
      div_nonneg (mul_nonneg (hF x) (Real.sqrt_nonneg _)) hR.le
    unfold conjPassiveCol_phi
    rw [← Real.mul_rpow hζt.le (hX d _ hR0), ← Real.mul_rpow hz0.le (hX d₀ _ hRi),
      ← Real.mul_rpow hu0.le (mul_nonneg hz0.le (hX d₀ _ hRi)), hsq, hu]
    congr 1
    field_simp

/-- The inputs of the step at a later state of a window of length two for the frozen exponent
(§14.6): inputs up to the rate `aζ(t)^b` for the moving exponent hold up to `aζ(i)^b/e` for the
exponent frozen at `i`. -/
theorem conjPassiveStart_frozen {d₀ d : RespData l} {ζm sF 𝔟 s₀ b i t a Cp L A Q : ℝ}
    (hζ : 0 < ζm) (h𝔟 : 0 ≤ 𝔟) (hb : 0 < b) (hb1 : b ≤ 1) (hit : i ≤ t) (hit2 : t ≤ i + 2)
    (hh0 : 0 ≤ d₀.h) (hh : d.h = d₀.h * Real.exp (-(t - i))) (ha : 0 ≤ a) (hL : 0 ≤ L)
    {F : Site l → ℝ} (hF : ∀ x, 0 ≤ F x)
    (h : ConjPassiveStart_Base d (conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F)
      (a * zetaRamp ζm sF t ^ b) 𝔟 Cp L A Q) :
    ConjPassiveStart_Base d (conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F)
      (a / Real.exp 1 * zetaRamp ζm sF i ^ b) 𝔟 Cp L A Q := by
  obtain ⟨θ, h1, h2, h3⟩ := conjPassiveStart_ramp (d₀ := d₀) (d := d) (sF := sF) (s₀ := s₀) hζ h𝔟
    hb hit hh0 hh
  have hz0 := (cps_ramp (sF := sF) hζ (le_refl i)).1
  have hz1 := (cps_ramp (sF := sF) hζ (le_refl t)).1
  have hzi : 0 < zetaRamp ζm sF i ^ b := Real.rpow_pos_of_pos hz0 _
  have hzt : 0 < zetaRamp ζm sF t ^ b := Real.rpow_pos_of_pos hz1 _
  have hθ0 : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) h1
  set c := zetaRamp ζm sF t ^ b / (θ * zetaRamp ζm sF i ^ b) with hc
  have hc0 : 0 < c := by positivity
  have e : conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F =
      fun x => c * conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F x := by
    funext x
    have h4 := h3 F hF x
    rw [hc, div_mul_eq_mul_div, h4]
    field_simp
  rw [e]
  refine conjPassiveStart_mono h𝔟 hL (conjPassiveStart_scale hc0 h) ?_ le_rfl le_rfl le_rfl le_rfl
  have h5 : (Real.exp 1)⁻¹ ≤ θ := by
    rw [← Real.exp_neg]
    refine le_trans (Real.exp_le_exp.2 ?_) h1
    nlinarith
  have h6 : a * zetaRamp ζm sF t ^ b / c = a * θ * zetaRamp ζm sF i ^ b := by
    rw [hc]
    field_simp
  rw [h6, div_eq_mul_inv]
  gcongr

/-- The caps are monotone in the rate, by the three lines theorem from `‖ωC_ω‖ ≤ 1`: a cap
`Q ≥ 1` at the rate `r` holds at the rates `θr`, `0 ≤ θ ≤ 1`. -/
theorem conjPassiveStart_rate_le {M : Matrix (Site l) (Site l) ℝ} (hM : M.IsSymm)
    {φ : Site l → ℝ} {r w θ Q : ℝ} (hw : 0 < w) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hQ : 1 ≤ Q)
    (h : OpLe (w • conjPassiveCol_T M φ r w) Q) :
    OpLe (w • conjPassiveCol_T M φ (θ * r) w) Q := by
  have e : ∀ s : ℝ, Dg (fun x => Real.exp (r * φ x)) s * (w • Cw M w) *
      Dg (fun x => Real.exp (r * φ x)) (-s) = w • conjPassiveCol_T M φ (s * r) w := fun s => by
    rw [conjPassiveCol_Dg, conjPassiveCol_Dg, Matrix.mul_smul, Matrix.smul_mul, conjPassiveCol_T]
    push_cast
    rw [neg_mul]
  have h0 : OpLe (w • Cw M w) 1 := by
    have := conjPassiveCol_contract hM φ hw
    have e0 : conjPassiveCol_T M φ 0 w = Cw M w := by simp [conjPassiveCol_T, Wz]
    rwa [e0] at this
  have h1 := threeLines_conj (w • Cw M w) (fun x => Real.exp (r * φ x)) θ 1 Q
    (fun x => Real.exp_pos _) ⟨hθ0, hθ1⟩ zero_le_one (by linarith) h0
    (by rw [e, one_mul]; exact h)
  rw [e, Real.one_rpow, one_mul] at h1
  refine conjPassiveCol_opLe_mono h1 (Real.rpow_nonneg (by linarith) _) ?_
  calc Q ^ θ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ hθ1
    _ = Q := Real.rpow_one _

/-- The inputs of the step for the moving exponent at a later time of a stage: those up to the rate
`aζ(i)^b` for the exponent of the time `i` hold up to `aζ(t)^b` for the exponent of the time
`t ≥ i`. -/
theorem conjPassiveStart_moving {d₀ d d' : RespData l} {ζm sF 𝔟 s₀ b i t a Cp L A Q : ℝ}
    (hζ : 0 < ζm) (h𝔟 : 0 ≤ 𝔟) (hb : 0 < b) (hit : i ≤ t)
    (hh0 : 0 ≤ d₀.h) (hh : d.h = d₀.h * Real.exp (-(t - i))) (ha : 0 ≤ a) (hL : 0 ≤ L)
    {F : Site l → ℝ} (hF : ∀ x, 0 ≤ F x)
    (h : ConjPassiveStart_Base d' (conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F)
      (a * zetaRamp ζm sF i ^ b) 𝔟 Cp L A Q) :
    ConjPassiveStart_Base d' (conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F)
      (a * zetaRamp ζm sF t ^ b) 𝔟 Cp L A Q := by
  obtain ⟨θ, h1, h2, h3⟩ := conjPassiveStart_ramp (d₀ := d₀) (d := d) (sF := sF) (s₀ := s₀) hζ h𝔟
    hb hit hh0 hh
  have hzi : 0 < zetaRamp ζm sF i ^ b :=
    Real.rpow_pos_of_pos (cps_ramp (sF := sF) hζ (le_refl i)).1 _
  have hzt : 0 < zetaRamp ζm sF t ^ b :=
    Real.rpow_pos_of_pos (cps_ramp (sF := sF) hζ (le_refl t)).1 _
  have hθ0 : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) h1
  have hθ1 : θ ≤ 1 := h2.trans (Real.exp_le_one_iff.2 (by nlinarith))
  set c := θ * zetaRamp ζm sF i ^ b / zetaRamp ζm sF t ^ b with hc
  have hc0 : 0 < c := by positivity
  have e : conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F =
      fun x => c * conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F x := by
    funext x
    have h4 := h3 F hF x
    rw [hc, div_mul_eq_mul_div, mul_assoc, ← h4]
    field_simp
  rw [e]
  refine conjPassiveStart_mono h𝔟 hL (conjPassiveStart_scale hc0 h) ?_ le_rfl le_rfl le_rfl le_rfl
  have h6 : a * zetaRamp ζm sF i ^ b / c = a * zetaRamp ζm sF t ^ b / θ := by
    rw [hc]
    field_simp
  rw [h6, le_div_iff₀ hθ0]
  exact mul_le_of_le_one_right (by positivity) hθ1

/-- The reset (8.20) [eq-B11-11-447] of §14.6: for `L ≥ L₀(H₀, b)`, a frozen bound `8Le^{2H₀}` of
`ωT_ω` at the rate `r` gives `L/2` at the rate `θr` for `0 ≤ θ ≤ e^{−3b/16}`. -/
theorem conjPassiveStart_reset (H₀ b : ℝ) (hH₀ : 0 ≤ H₀) (hb : 0 < b) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (8 * L * Real.exp (2 * H₀)) ^ Real.exp (-(3 * b / 16)) ≤ L / 2 ∧
      ∀ (l : ℕ) [NeZero l] (M : Matrix (Site l) (Site l) ℝ) (φ : Site l → ℝ) (r w θ : ℝ),
        M.IsSymm → 0 < w → 0 ≤ θ → θ ≤ Real.exp (-(3 * b / 16)) →
        OpLe (w • conjPassiveCol_T M φ r w) (8 * L * Real.exp (2 * H₀)) →
        OpLe (w • conjPassiveCol_T M φ (θ * r) w) (L / 2) := by
  obtain ⟨L₀, h1, h2⟩ := warm_movingWeight H₀ (3 * b / 16) hH₀ (by positivity)
  refine ⟨L₀, h1, fun L hL => ⟨(h2 L hL).1, ?_⟩⟩
  intro l _ M φ r w θ hM hw hθ0 hθ h
  have e : ∀ s : ℝ, Dg (fun x => Real.exp (r * φ x)) s * (w • Cw M w) *
      Dg (fun x => Real.exp (r * φ x)) (-s) = w • conjPassiveCol_T M φ (s * r) w := fun s => by
    rw [conjPassiveCol_Dg, conjPassiveCol_Dg, Matrix.mul_smul, Matrix.smul_mul, conjPassiveCol_T]
    push_cast
    rw [neg_mul]
  have h3 := (h2 L hL).2 (Site l) M (fun x => Real.exp (r * φ x)) w θ hM
    (fun x => Real.exp_pos _) hw hθ0 hθ (by rw [e, one_mul]; exact h)
  rwa [e] at h3

end Reset

/-! ### One step of the grid -/

section Mesh

open scoped Matrix.Norms.L2Operator

variable {l : ℕ} [NeZero l]

/-- Two states at distance `η`: `L' = DLD + diag(e)` for the real symmetric matrices `L = C⁻¹ + i`,
with `|D − 1| ≤ η`, `|e| ≤ η`, the same `𝔪` and masses within the factor `1 ± η`. -/
def ConjPassiveStart_Near (d d' : RespData l) (η : ℝ) : Prop :=
  d'.m = d.m ∧ (∀ x, (1 - η) * d.mass x ≤ d'.mass x) ∧ ∃ D e : Site l → ℝ,
    (∀ x, |D x - 1| ≤ η) ∧ (∀ x, |e x| ≤ η) ∧
    ∀ x z, realL d' x z = D x * D z * realL d x z + if x = z then e x else 0

private theorem cps_mulVec (M : Matrix (Site l) (Site l) ℂ) (u : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ u) a‖ ^ 2) ≤ ‖M‖ * Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 u)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  exact h

private theorem cps_sqrt_add (u w : Site l → ℂ) : Real.sqrt (∑ a, ‖(u + w) a‖ ^ 2) ≤
    Real.sqrt (∑ a, ‖u a‖ ^ 2) + Real.sqrt (∑ a, ‖w a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 w)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq] at h
  exact h

private theorem cps_diag_norm {f : Site l → ℂ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ x, ‖f x‖ ≤ t) :
    ‖(diagonal f : Matrix (Site l) (Site l) ℂ)‖ ≤ t := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg ht).2 h

/-- The Neumann argument for `S = T − TpS` with a diagonal `p`. -/
private theorem cps_neumann {S T : Matrix (Site l) (Site l) ℂ} {p : Site l → ℂ} {L ε : ℝ}
    (h : T = S + T * diagonal p * S) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hp : ∀ x, ‖p x‖ ≤ ε)
    (hT : ‖T‖ ≤ L) (hLε : L * ε ≤ 1 / 8) :
    (∀ u, Real.sqrt (∑ a, ‖(S *ᵥ u) a‖ ^ 2) ≤ 8 / 7 * Real.sqrt (∑ a, ‖(T *ᵥ u) a‖ ^ 2)) ∧
    (∀ u, Real.sqrt (∑ a, ‖(diagonal p *ᵥ (S *ᵥ u)) a‖ ^ 2) ≤
      ε * (8 / 7 * Real.sqrt (∑ a, ‖(T *ᵥ u) a‖ ^ 2))) ∧
    ∀ u, S *ᵥ u = T *ᵥ (u + -(diagonal p *ᵥ (S *ᵥ u))) := by
  have hpn := cps_diag_norm hε hp
  have h3 : ∀ u, S *ᵥ u = T *ᵥ (u + -(diagonal p *ᵥ (S *ᵥ u))) := fun u => by
    have h4 : T *ᵥ u = S *ᵥ u + T *ᵥ (diagonal p *ᵥ (S *ᵥ u)) := by
      conv_lhs => rw [h]
      rw [Matrix.add_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, h4]
    abel
  have h1 : ∀ u, Real.sqrt (∑ a, ‖(S *ᵥ u) a‖ ^ 2) ≤
      8 / 7 * Real.sqrt (∑ a, ‖(T *ᵥ u) a‖ ^ 2) := fun u => by
    have h4 : S *ᵥ u = T *ᵥ u + -((T * diagonal p) *ᵥ (S *ᵥ u)) := by
      conv_lhs => rw [h3 u]
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, ← mulVec_mulVec]
    have h5 := cps_sqrt_add (T *ᵥ u) (-((T * diagonal p) *ᵥ (S *ᵥ u)))
    rw [← h4] at h5
    have h6 := cps_mulVec (T * diagonal p) (S *ᵥ u)
    have h7 : ‖T * diagonal p‖ ≤ 1 / 8 := (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hT hpn (norm_nonneg _) hL).trans hLε)
    simp only [Pi.neg_apply, norm_neg] at h5
    have h8 := mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg (∑ a, ‖(S *ᵥ u) a‖ ^ 2))
    linarith
  refine ⟨h1, fun u => (cps_mulVec _ _).trans ?_, h3⟩
  exact mul_le_mul hpn (h1 u) (Real.sqrt_nonneg _) hε

/-- The perturbation of `T_ω` between two states at distance `η`: `S = DT'_ωD` satisfies
`T_ω = S + T_ωqS` with a diagonal `q`, `|q| ≤ 4ηω`. -/
private theorem cps_near {d d' : RespData l} (hd : RootState d) (hd' : RootState d') {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 100) (φ : Site l → ℝ) (r : ℝ) {w : ℝ} (hw : 1 ≤ w)
    {D e : Site l → ℝ} (hD : ∀ x, |D x - 1| ≤ η) (he : ∀ x, |e x| ≤ η)
    (h : ∀ x z, realL d' x z = D x * D z * realL d x z + if x = z then e x else 0) :
    ∃ q : Site l → ℂ, (∀ x, ‖q x‖ ≤ 4 * η * w) ∧
      let S := diagonal (fun x => (D x : ℂ)) * conjPassiveCol_T (realL d') φ r w *
        diagonal (fun x => (D x : ℂ))
      conjPassiveCol_T (realL d) φ r w = S + conjPassiveCol_T (realL d) φ r w * diagonal q * S := by
  have hw0 : 0 < w := by linarith
  have hD0 : ∀ x, 99 / 100 ≤ D x := fun x => by
    have := (abs_le.1 (hD x)).1
    linarith
  have hDc : ∀ x, (D x : ℂ) ≠ 0 := fun x => by
    have := hD0 x
    exact_mod_cast (by linarith : D x ≠ 0)
  set q : Site l → ℂ := fun x =>
    ((e x : ℂ) - Complex.I * w * (1 - (D x : ℂ) ^ 2)) / (D x : ℂ) ^ 2 with hq
  refine ⟨q, fun x => ?_, ?_⟩
  · have h0 := hD0 x
    have h1 : |1 - D x ^ 2| ≤ 2.01 * η := by
      have h2 : 1 - D x ^ 2 = -((D x - 1) * (D x + 1)) := by ring
      rw [h2, abs_neg, abs_mul, mul_comm (2.01 : ℝ)]
      have h3 := abs_le.1 (hD x)
      refine mul_le_mul (hD x) ?_ (abs_nonneg _) hη0
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : ‖(e x : ℂ) - Complex.I * w * (1 - (D x : ℂ) ^ 2)‖ ≤ 3.01 * η * w := by
      refine (norm_sub_le _ _).trans ?_
      have h3 : (1 - (D x : ℂ) ^ 2) = ((1 - D x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h3, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw0]
      have h4 := mul_le_mul_of_nonneg_left h1 hw0.le
      have h5 := (he x).trans (le_mul_of_one_le_right hη0 hw)
      linarith
    rw [hq]
    beta_reduce
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_le_iff₀ (by positivity)]
    have h3 : (0.98 : ℝ) ≤ D x ^ 2 := by nlinarith
    have h4 : 0 ≤ η * w := by positivity
    nlinarith
  · intro S
    set L := realL d with hL
    set L' := realL d' with hL'
    have hsym := (conjPassiveCol_lap d hd).1
    have hsym' := (conjPassiveCol_lap d' hd').1
    set Dm : Matrix (Site l) (Site l) ℂ := diagonal fun x => (D x : ℂ) with hDm
    set R : Matrix (Site l) (Site l) ℂ :=
      L.map (fun r => (r : ℂ)) - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ) with hR
    set R' : Matrix (Site l) (Site l) ℂ :=
      L'.map (fun r => (r : ℂ)) - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ) with hR'
    have h1 : Dm * (R + diagonal q) * Dm = R' := by
      ext x z
      rw [hDm, mul_diagonal, diagonal_mul, Matrix.add_apply, hR, hR', Matrix.sub_apply,
        Matrix.sub_apply, map_apply, map_apply, h x z]
      by_cases hxz : x = z
      · subst hxz
        simp only [ite_eq_left, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq, hq, smul_eq_mul]
        have := hDc x
        push_cast
        field_simp
        ring
      · simp [hxz]
        ring
    have h2 : (R + diagonal q) * (Dm * Cw L' w * Dm) = 1 := by
      have h3 : R' * Cw L' w = 1 := conjPassiveCol_res_mul hsym' hw0.ne'
      set Di : Matrix (Site l) (Site l) ℂ := diagonal fun x => (D x : ℂ)⁻¹ with hDi
      have h4 : Di * Dm = 1 := by
        rw [hDi, hDm, diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext x
        exact inv_mul_cancel₀ (hDc x)
      calc (R + diagonal q) * (Dm * Cw L' w * Dm)
          = Di * Dm * ((R + diagonal q) * (Dm * Cw L' w * Dm)) := by rw [h4, Matrix.one_mul]
        _ = Di * (Dm * (R + diagonal q) * Dm * Cw L' w) * Dm := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, h3, Matrix.mul_one, h4]
    have h3 : Cw L w = Dm * Cw L' w * Dm + Cw L w * diagonal q * (Dm * Cw L' w * Dm) := by
      have h4 : Cw L w * R = 1 := conjPassiveCol_mul_res hsym hw0.ne'
      calc Cw L w = Cw L w * ((R + diagonal q) * (Dm * Cw L' w * Dm)) := by rw [h2, Matrix.mul_one]
        _ = Cw L w * R * (Dm * Cw L' w * Dm) + Cw L w * diagonal q * (Dm * Cw L' w * Dm) := by
            rw [Matrix.add_mul, Matrix.mul_add]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h4, Matrix.one_mul]
    have hcomm : ∀ (f : Site l → ℂ) (z : ℂ), Wz φ z * diagonal f = diagonal f * Wz φ z :=
      fun f z => by
        rw [Wz, diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        funext x
        ring
    have hS : Wz φ (r : ℂ) * (Dm * Cw L' w * Dm) * Wz φ (-(r : ℂ)) = S := by
      change _ = Dm * (Wz φ (r : ℂ) * Cw L' w * Wz φ (-(r : ℂ))) * Dm
      calc _ = Wz φ (r : ℂ) * Dm * Cw L' w * (Dm * Wz φ (-(r : ℂ))) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hDm, hcomm, ← hcomm _ (-(r : ℂ))]
            simp only [Matrix.mul_assoc]
    calc conjPassiveCol_T L φ r w
        = Wz φ (r : ℂ) * (Dm * Cw L' w * Dm + Cw L w * diagonal q * (Dm * Cw L' w * Dm)) *
            Wz φ (-(r : ℂ)) := by rw [← h3]; rfl
      _ = S + Wz φ (r : ℂ) * Cw L w * (diagonal q * Wz φ (-(r : ℂ))) *
            (Wz φ (r : ℂ) * (Dm * Cw L' w * Dm) * Wz φ (-(r : ℂ))) := by
          rw [Matrix.mul_add, Matrix.add_mul, hS]
          congr 1
          rw [conjPassiveCol_conj_mul, hS, ← hcomm]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (diagonal q), ← hcomm, Matrix.mul_assoc]
      _ = _ := by
          rw [hS, ← hcomm]
          unfold conjPassiveCol_T
          simp only [Matrix.mul_assoc]

/-- `ω∑_z|C_ω(z, x)|² = Im C_ω(x, x)`. -/
private theorem cps_ward {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsSymm) {w : ℝ} (hw : w ≠ 0)
    (x : Site l) : w * ∑ z, ‖Cw L w z x‖ ^ 2 = (Cw L w x x).im := by
  set A : Matrix (Site l) (Site l) ℂ :=
    L.map (fun r => (r : ℂ)) - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set C := Cw L w with hC
  have h1 : A * C = 1 := conjPassiveCol_res_mul hL hw
  have h2 : Cᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h3 : Aᴴ - A = (2 * Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    have hs : L b a = L a b := congrFun (congrFun hL a) b
    by_cases h : a = b
    · subst h
      simp [hA, conjTranspose_apply]
      ring
    · simp [hA, conjTranspose_apply, h, hs]
  have h4 : C - Cᴴ = (2 * Complex.I * w) • (Cᴴ * C) := by
    have h5 : Cᴴ * (Aᴴ - A) * C = C - Cᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← h5, h3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h5 := congrFun (congrFun h4 x) x
  have h6 : (Cᴴ * C) x x = ((∑ z, ‖C z x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  rw [Matrix.sub_apply, Matrix.smul_apply, h6, conjTranspose_apply] at h5
  set S : ℝ := ∑ z, ‖C z x‖ ^ 2 with hS
  have h8 : (2 * Complex.I * w) • (S : ℂ) = 2 * Complex.I * ((w * S : ℝ) : ℂ) := by
    push_cast; rw [smul_eq_mul]; ring
  have h9 : C x x - star (C x x) = 2 * Complex.I * ((C x x).im : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [h8, h9] at h5; exact (Complex.ofReal_injective (mul_left_cancel₀ (by simp) h5)).symm

/-- `p_{ω,x} = Im C_ω(x, x)/(Kc_x)` for the passive matrix. -/
private theorem cps_unw (d : RespData l) (hd : RootState d) {w : ℝ}
    (x : Site l) : (passiveN d.C w x x).re = (Cw (realL d) w x x).im := by
  rw [passiveN, (conjPassiveCol_passive d hd).1, Matrix.smul_apply, Matrix.sub_apply,
    conjTranspose_apply]
  set z := Cw (realL d) w x x
  have : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [this, smul_eq_mul, inv_mul_cancel_left₀ (by simp), Complex.ofReal_re]

/-- The two norms of a state and of a state with masses at least `99/100` as large, and the
division by a diagonal at distance `1/100` from one. -/
private theorem cps_w4_div {c c' : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (hcc : ∀ x, 99 / 100 * c x ≤ c' x) {D : Site l → ℝ} (hD : ∀ x, 99 / 100 ≤ D x) {t : ℝ}
    (ht : 99 / 100 ≤ t) (u : Site l → ℂ) :
    wNorm 4 c' (fun z => u z / ((D z * t : ℝ) : ℂ)) ≤ (100 / 99) ^ 3 * wNorm 4 c u := by
  have hc' : ∀ x, 0 < c' x := fun x => by linarith [hc x, hcc x]
  have h0 := Return.transferSquares_w4_nonneg c hc u
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [mul_pow, Return.transferSquares_w4_pow c hc, Return.transferSquares_w4_pow c' hc',
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : (99 / 100 : ℝ) ^ 2 ≤ D x * t := by
    have := mul_le_mul (hD x) ht (by norm_num) (by linarith [hD x])
    linarith
  have h2 : 0 < D x * t := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2, div_pow]
  have h3 : (99 / 100 : ℝ) ^ 9 * c x ≤ (D x * t) ^ 4 * c' x := by
    have h4 : ((99 / 100 : ℝ) ^ 2) ^ 4 ≤ (D x * t) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    calc (99 / 100 : ℝ) ^ 9 * c x = ((99 / 100 : ℝ) ^ 2) ^ 4 * (99 / 100 * c x) := by ring
      _ ≤ _ := mul_le_mul h4 (hcc x) (by linarith [hc x]) (by positivity)
  have h5 := hc x
  rw [div_div]
  calc ‖u x‖ ^ 4 / ((D x * t) ^ 4 * c' x) ≤ ‖u x‖ ^ 4 / ((99 / 100 : ℝ) ^ 9 * c x) := by gcongr
    _ ≤ (100 / 99) ^ 12 * (‖u x‖ ^ 4 / c x) := by
        rw [div_mul_eq_div_div_swap, div_le_iff₀ (by norm_num)]
        have : 0 ≤ ‖u x‖ ^ 4 / c x := by positivity
        nlinarith
    _ = _ := by ring

/-- One step of the grid (§14.6): the inputs with the constants `C_p`, `L`, `A = 2`, `Q = 1` at a
state give the inputs with `2C_p`, `2L`, `A = 4`, `Q = 2` at a state at distance `η ≤ 1/(100L)`,
for the same exponent. -/
theorem conjPassiveStart_mesh {d d' : RespData l} (hd' : RootState d') {η Cp L 𝔟 : ℝ}
    (hη0 : 0 ≤ η) (hL : 1 ≤ L) (hη : η ≤ 1 / (100 * L)) (h𝔟 : 0 ≤ 𝔟) (hCp : 0 ≤ Cp)
    (hn : ConjPassiveStart_Near d d' η) {φ : Site l → ℝ} {a : ℝ}
    (h : ConjPassiveStart_Base d φ a 𝔟 Cp L 2 1) :
    ConjPassiveStart_Base d' φ a 𝔟 (2 * Cp) (2 * L) 4 2 := by
  obtain ⟨hd, hdiag, hact⟩ := h
  obtain ⟨hm, hmass', D, e, hD, he, hL'⟩ := hn
  have hL0 : 0 < L := by linarith
  have hηL : L * η ≤ 1 / 100 := by
    rw [le_div_iff₀ (by positivity)] at hη
    linarith
  have hη1 : η ≤ 1 / 100 := by nlinarith
  have hmass := (field_markov d hd).2.2.2.2.1
  have hm0 := hd.2.1
  have hcc : ∀ x, 99 / 100 * d.mass x ≤ d'.mass x := fun x => by
    have := hmass' x
    nlinarith [hmass x]
  have hD0 : ∀ x, 99 / 100 ≤ D x := fun x => by
    have := (abs_le.1 (hD x)).1
    linarith
  have hDc : ∀ x, (D x : ℂ) ≠ 0 := fun x => by
    have := hD0 x
    exact_mod_cast (by linarith : D x ≠ 0)
  -- the entries of `T'` from those of `S = DT'D`
  have hSent : ∀ (T' : Matrix (Site l) (Site l) ℂ) (z x : Site l), T' z x =
      (diagonal (fun x => (D x : ℂ)) * T' * diagonal (fun x => (D x : ℂ))) z x /
        ((D z * D x : ℝ) : ℂ) := fun T' z x => by
    rw [mul_diagonal, diagonal_mul]
    have h1 := hDc z
    have h2 := hDc x
    push_cast
    field_simp
  have hcolS : ∀ (T' : Matrix (Site l) (Site l) ℂ) (x : Site l) (X : ℝ),
      ∑ z, ‖(diagonal (fun x => (D x : ℂ)) * T' * diagonal (fun x => (D x : ℂ))) z x‖ ^ 2 ≤ X →
      ∑ z, ‖T' z x‖ ^ 2 ≤ (100 / 99) ^ 4 * X := fun T' x X hX => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hX (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    conv_lhs => rw [hSent T' z x]
    have h1 : (99 / 100 : ℝ) ^ 2 ≤ D z * D x := by
      have := mul_le_mul (hD0 z) (hD0 x) (by norm_num) (by linarith [hD0 z])
      linarith
    have h2 : 0 < D z * D x := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2, div_pow,
      div_le_iff₀ (by positivity)]
    have h3 : ((99 / 100 : ℝ) ^ 2) ^ 2 ≤ (D z * D x) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    set N := ‖(diagonal (fun x => (D x : ℂ)) * T' * diagonal (fun x => (D x : ℂ))) z x‖ ^ 2
    have h4 : 0 ≤ N := by positivity
    nlinarith
  have hcolv : ∀ (M : Matrix (Site l) (Site l) ℂ) (x : Site l), M *ᵥ Pi.single x 1 =
      fun z => M z x := fun M x => by
    ext z
    simp
  have hkk : ∀ x, 99 / 100 * (d.m * d.mass x) ≤ d'.m * d'.mass x := fun x => by
    rw [hm]
    have := mul_le_mul_of_nonneg_left (hcc x) hm0.le
    linarith
  refine ⟨hd', fun w hw x => ?_, fun r hr => ?_⟩
  · -- the passive diagonal
    have hw0 : 0 < w := by linarith
    obtain ⟨q, hq, hT⟩ := cps_near hd hd' hη0 hη1 (fun _ => 0) 0 hw hD he hL'
    have hT0 : ∀ L : Matrix (Site l) (Site l) ℝ, conjPassiveCol_T L (fun _ => 0) 0 w = Cw L w :=
      fun L => by simp [conjPassiveCol_T, Wz]
    rw [hT0, hT0] at hT
    have hC1 : ‖Cw (realL d) w‖ ≤ 1 / w := by
      rw [← (conjPassiveCol_passive d hd).1]
      exact conjPassiveCol_norm_of_opLe (by positivity) ((field_markov d hd).2.2.2.2.2.2 w hw)
    obtain ⟨h1, -, -⟩ := cps_neumann hT (by positivity) (by positivity) hq hC1 (by
      have : 1 / w * (4 * η * w) = 4 * η := by field_simp
      rw [this]
      linarith)
    have h2 := h1 (Pi.single x 1)
    rw [hcolv, hcolv] at h2
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h3
    have h4 := hcolS (Cw (realL d') w) x _ h3
    have h5 := cps_ward (conjPassiveCol_lap d hd).1 hw0.ne' x
    have h6 := cps_ward (conjPassiveCol_lap d' hd').1 hw0.ne' x
    have h7 := hdiag w hw x
    have hk := (conjPassiveCol_im_diag d hd x).2.1
    have hk' := (conjPassiveCol_im_diag d' hd' x).2.1
    rw [cps_unw d hd x, div_le_iff₀ hk, ← h5] at h7
    rw [cps_unw d' hd' x, div_le_iff₀ hk', ← h6]
    have h8 := mul_le_mul_of_nonneg_left h4 hw0.le
    have h9 := mul_le_mul_of_nonneg_left (hkk x) hCp
    have h10 : 0 ≤ Cp * (d.m * d.mass x) := by positivity
    set X := ∑ z, ‖Cw (realL d) w z x‖ ^ 2
    nlinarith
  · obtain ⟨h1, h2, t₁, t₂, h3, h4, h5⟩ := hact r hr
    obtain ⟨ht1, ht2⟩ := cps_nonneg hd h4 h5
    obtain ⟨q, hq, hT⟩ := cps_near hd hd' hη0 hη1 φ r le_rfl hD he hL'
    rw [mul_one] at hq
    set T := conjPassiveCol_T (realL d) φ r 1 with hTdef
    set T' := conjPassiveCol_T (realL d') φ r 1 with hTdef'
    set S := diagonal (fun x => (D x : ℂ)) * T' * diagonal (fun x => (D x : ℂ)) with hS
    have hTn : ‖T‖ ≤ L := conjPassiveCol_norm_of_opLe hL0.le h1
    obtain ⟨n1, n2, n3⟩ := cps_neumann hT (by positivity) hL0.le hq hTn (by linarith)
    set Di : Site l → ℂ := fun x => ((D x : ℝ) : ℂ)⁻¹ with hDi
    have hDin : ∀ x, ‖Di x‖ ≤ 100 / 99 := fun x => by
      rw [hDi]
      beta_reduce
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hD0 x]),
        inv_le_comm₀ (by linarith [hD0 x]) (by norm_num)]
      exact le_trans (by norm_num) (hD0 x)
    have hT'v : ∀ v : Site l → ℂ, T' *ᵥ v = fun z =>
        (S *ᵥ (diagonal Di *ᵥ v)) z / ((D z * 1 : ℝ) : ℂ) := fun v => by
      funext z
      have h6 : T' = diagonal Di * S * diagonal Di := by
        ext a b
        rw [mul_diagonal, diagonal_mul, hSent T' a b, hDi, ← hS]
        have h7 := hDc a
        have h8 := hDc b
        push_cast
        field_simp
      rw [h6, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hDi, mul_one,
        div_eq_inv_mul]
    have hDv : ∀ v : Site l → ℂ, Real.sqrt (∑ a, ‖(diagonal Di *ᵥ v) a‖ ^ 2) ≤
        100 / 99 * Real.sqrt (∑ a, ‖v a‖ ^ 2) := fun v =>
      (cps_mulVec _ _).trans (mul_le_mul_of_nonneg_right (cps_diag_norm (by norm_num) hDin)
        (Real.sqrt_nonneg _))
    have hS4 : ∀ v : Site l → ℂ, wNorm 4 d.mass (S *ᵥ v) ≤
        t₁ * (8 / 7 * Real.sqrt (∑ a, ‖v a‖ ^ 2)) := fun v => by
      rw [n3 v]
      refine (h4 _).trans (mul_le_mul_of_nonneg_left ?_ ht1)
      refine (cps_sqrt_add _ _).trans ?_
      simp only [Pi.neg_apply, norm_neg]
      have h6 := n2 v
      have h7 := (cps_mulVec T v).trans (mul_le_mul_of_nonneg_right hTn (Real.sqrt_nonneg _))
      set V := Real.sqrt (∑ a, ‖v a‖ ^ 2)
      have hV : 0 ≤ V := Real.sqrt_nonneg _
      have h8 : 4 * η * (8 / 7 * Real.sqrt (∑ a, ‖(T *ᵥ v) a‖ ^ 2)) ≤
          4 * η * (8 / 7 * (L * V)) := by gcongr
      nlinarith
    refine ⟨?_, fun x => ?_, 3 / 2 * t₁, 3 / 2 * (t₂ + t₁ / 4), ?_, fun v => ?_, fun x => ?_⟩
    · -- the operator norm
      have h6 : OpLe T' ((100 / 99) * (8 / 7 * L * (100 / 99))) := by
        refine conjPassiveCol_opLe_of_norm ?_
        have h7 : T' = diagonal Di * S * diagonal Di := by
          ext a b
          rw [mul_diagonal, diagonal_mul, hSent T' a b, hDi, ← hS]
          have h7 := hDc a
          have h8 := hDc b
          push_cast
          field_simp
        have h8 : ‖S‖ ≤ 8 / 7 * L := by
          refine conjPassiveCol_norm_of_opLe (by positivity) fun v => ?_
          have h9 := (n1 v).trans (mul_le_mul_of_nonneg_left ((cps_mulVec T v).trans
            (mul_le_mul_of_nonneg_right hTn (Real.sqrt_nonneg _))) (by norm_num))
          have h10 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h9 2
          rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h10
          rw [mul_pow]
          linarith
        have h9 := cps_diag_norm (by norm_num) hDin
        rw [h7, Matrix.mul_assoc]
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h9 ?_ (norm_nonneg _) (by norm_num))
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h8 h9 (norm_nonneg _) (by positivity))
      exact conjPassiveCol_opLe_mono h6 (by positivity) (by linarith)
    · -- the columns
      have h6 := n1 (Pi.single x 1)
      rw [hcolv, hcolv] at h6
      have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h7
      have h8 := hcolS T' x _ h7
      have h9 := h2 x
      have h10 := hkk x
      have hk := (conjPassiveCol_im_diag d hd x).2.1
      linarith
    · have h6 : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) := by positivity
      rw [hm]
      linarith
    · -- the first bound of (14.15)
      rw [hT'v v]
      refine (cps_w4_div hmass hcc hD0 (by norm_num) _).trans ?_
      have h6 := hS4 (diagonal Di *ᵥ v)
      have h7 := mul_le_mul_of_nonneg_left (hDv v) ht1
      have h8 : 0 ≤ t₁ * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by positivity
      nlinarith
    · -- the fourth-norm columns
      have h6 : (fun z => T' z x) = fun z => (S *ᵥ Pi.single x 1) z / ((D z * D x : ℝ) : ℂ) := by
        funext z
        rw [hcolv, hSent T' z x]
      rw [h6]
      refine (cps_w4_div hmass hcc hD0 (hD0 x) _).trans ?_
      have h7 : wNorm 4 d.mass (S *ᵥ Pi.single x 1) ≤ (t₂ + t₁ / 4) *
          Real.sqrt (d.m * d.mass x) := by
        rw [n3, Matrix.mulVec_add, hcolv T, hcolv S]
        refine (Return.transferSquares_w4_add _ hmass _ _).trans ?_
        have h8 := h5 x
        have h9 := h4 (-(diagonal q *ᵥ (S *ᵥ Pi.single x 1)))
        simp only [Pi.neg_apply, norm_neg] at h9
        have h10 := n2 (Pi.single x 1)
        rw [hcolv S] at h9 h10
        have h11 : Real.sqrt (∑ a, ‖(T *ᵥ Pi.single x 1) a‖ ^ 2) ≤
            2 * Real.sqrt (d.m * d.mass x) := by
          rw [hcolv]
          refine (Real.sqrt_le_sqrt (h2 x)).trans ?_
          rw [Real.sqrt_mul (by norm_num)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
            (Real.sqrt_nonneg _)
        set Kx := Real.sqrt (d.m * d.mass x)
        have hKx : 0 ≤ Kx := Real.sqrt_nonneg _
        have h12 : 4 * η * (8 / 7 * Real.sqrt (∑ a, ‖(T *ᵥ Pi.single x 1) a‖ ^ 2)) ≤
            1 / 25 * (8 / 7 * (2 * Kx)) := by
          gcongr
          linarith
        have h13 := mul_le_mul_of_nonneg_left (h10.trans h12) ht1
        have h14 : 0 ≤ t₁ * Kx := by positivity
        linarith
      have h8 : Real.sqrt (d.m * d.mass x) ≤ 101 / 100 * Real.sqrt (d'.m * d'.mass x) := by
        rw [show (101 / 100 : ℝ) = Real.sqrt ((101 / 100) ^ 2) by
          rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        have h9 := hkk x
        have hk := (conjPassiveCol_im_diag d hd x).2.1
        nlinarith
      have h9 : 0 ≤ t₂ + t₁ / 4 := by positivity
      have h10 := mul_le_mul_of_nonneg_left h8 h9
      have h11 : 0 ≤ (t₂ + t₁ / 4) * Real.sqrt (d'.m * d'.mass x) := by positivity
      nlinarith

/-- The real matrix `C⁻¹ + i` of the base data (14.1) [wa:caps] in terms of the pencil of (4.2). -/
private theorem cps_realL {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) (x z : Site l) :
    realL (baseData H0 E γ Y p ν) x z =
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν x z).re /
        (Real.sqrt (remVar γ p.2 * (ν x).im) * Real.sqrt (remVar γ p.2 * (ν z).im)) := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hd, hG⟩ := conjPassiveDil_root (Y := Y) (ν := fun _ => ν) (q := p) hH hγ hY hν
  change RootState (baseData H0 E γ Y p ν) at hd
  change (baseData H0 E γ Y p ν).G⁻¹ = _ at hG
  obtain ⟨h1, h2, H, E', h3, h4, h5⟩ := hd
  obtain ⟨-, -, h6⟩ := conjPassiveCol_Cinv _ h1 h4 h5
  have h7 : (baseData H0 E γ Y p ν).G⁻¹ = fieldPencil H E' (baseData H0 E γ Y p ν).β
      (baseData H0 E γ Y p ν).ν := by
    rw [h5, Matrix.nonsing_inv_nonsing_inv _ h4.1]
  rw [realL, of_apply, h6, ← h7, hG, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hy : ∀ a, (baseData H0 E γ Y p ν).y a = (ν a).im / Y := fun a => by
    change (ν a / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have hsy : ∀ a, Real.sqrt ((ν a).im / Y) = Real.sqrt (ν a).im / Real.sqrt Y := fun a =>
    Real.sqrt_div (hν.2.2 a).le _
  have hb : (baseData H0 E γ Y p ν).β = Y ^ 2 * remVar γ p.2 := rfl
  rw [hy, hy, hsy, hsy, hb, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  have h8 := Real.sqrt_pos.2 (hν.2.2 x)
  have h9 := Real.sqrt_pos.2 (hν.2.2 z)
  have h10 := Real.sqrt_pos.2 hY
  have h11 := Real.sqrt_pos.2 hβ
  have h12 := Real.sq_sqrt hY.le
  have h13 := Real.sq_sqrt hβ.le
  have h14 : (Y ^ 2 * remVar γ p.2 * (Real.sqrt (ν x).im / Real.sqrt Y) *
      (Real.sqrt (ν z).im / Real.sqrt Y))⁻¹ * Y =
      (Real.sqrt (remVar γ p.2) * Real.sqrt (ν x).im *
        (Real.sqrt (remVar γ p.2) * Real.sqrt (ν z).im))⁻¹ := by
    have e1 : Y ^ 2 * remVar γ p.2 * (Real.sqrt (ν x).im / Real.sqrt Y) *
      (Real.sqrt (ν z).im / Real.sqrt Y) = Y * (Real.sqrt (remVar γ p.2) * Real.sqrt (ν x).im *
        (Real.sqrt (remVar γ p.2) * Real.sqrt (ν z).im)) := by
      field_simp
      rw [h12, h13]
    rw [e1, mul_inv, mul_comm Y⁻¹, mul_assoc, inv_mul_cancel₀ hY.ne', mul_one]
  rw [h14, div_eq_inv_mul]

/-- Two base states of one step of the grid are at distance `4(1 + V)η/y₀`: the clock moves by at
most `η`, the potential by at most `ηβ'` and the root by at most `η`, with `|ν| ≤ V` and
`Im ν, Im ν' ≥ y₀`. -/
theorem conjPassiveStart_near {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {p p' : (Site l → ℝ) × ℝ} {ν ν' : Site l → ℂ}
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν)
    (hν' : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) ν') {η V y₀ : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1) (hs : p.2 ≤ p'.2) (hs' : p'.2 ≤ p.2 + η)
    (hZ : ∀ x, |p'.1 x - p.1 x| ≤ η * remVar γ p'.2) (hdν : ∀ x, ‖ν' x - ν x‖ ≤ η)
    (hy₀ : 0 < y₀) (hy : ∀ x, y₀ ≤ (ν x).im) (hy' : ∀ x, y₀ ≤ (ν' x).im)
    (hV : ∀ x, ‖ν x‖ ≤ V) :
    ConjPassiveStart_Near (baseData H0 E γ Y p ν) (baseData H0 E γ Y p' ν')
      (4 * (1 + V) / y₀ * η) := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hβ' : 0 < remVar γ p'.2 := mul_pos hγ (Real.exp_pos _)
  obtain ⟨x₀⟩ : Nonempty (Site l) := inferInstance
  have hVy : y₀ ≤ V := (hy x₀).trans ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
    (hV x₀)))
  have hV0 : 0 < V := by linarith
  -- the ratio of the widths
  have hββ : remVar γ p'.2 ≤ remVar γ p.2 := by
    unfold remVar
    gcongr
  have hββ2 : remVar γ p.2 ≤ (1 + 2 * η) * remVar γ p'.2 := by
    unfold remVar
    have h1 : Real.exp (-p.2) = Real.exp (p'.2 - p.2) * Real.exp (-p'.2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (p'.2 - p.2) ≤ 1 + 2 * η := by
      refine (Real.exp_le_exp.2 (by linarith : p'.2 - p.2 ≤ η)).trans ?_
      have h3 := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_nonneg hη0]; exact hη)
      rw [abs_of_nonneg hη0] at h3
      linarith [(abs_le.1 h3).2]
    rw [h1]
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-p'.2)).le
    nlinarith
  have hββ3 : (1 - 2 * η) * remVar γ p.2 ≤ remVar γ p'.2 := by nlinarith
  set β := remVar γ p.2 with hβdef
  set β' := remVar γ p'.2 with hβdef'
  have hηy : η ≤ (1 + V) / y₀ * η := by
    refine le_mul_of_one_le_left hη0 ?_
    rw [one_le_div hy₀]
    linarith
  have him : ∀ x, |(ν' x).im - (ν x).im| ≤ η := fun x => by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hdν x)
  have hre : ∀ x, |(ν' x).re - (ν x).re| ≤ η := fun x => by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hdν x)
  have hreV : ∀ x, |(ν x).re| ≤ V := fun x => (Complex.abs_re_le_norm _).trans (hV x)
  have himV : ∀ x, (ν x).im ≤ V := fun x =>
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hV x))
  have hsq : ∀ x, 0 < Real.sqrt (β * (ν x).im) := fun x => Real.sqrt_pos.2 (mul_pos hβ (hν.2.2 x))
  have hsq' : ∀ x, 0 < Real.sqrt (β' * (ν' x).im) := fun x =>
    Real.sqrt_pos.2 (mul_pos hβ' (hν'.2.2 x))
  have hE : ∀ x (t : ℝ), |t| ≤ 2 * (1 + V) * η * β' → |t / (β' * (ν' x).im)| ≤
      4 * (1 + V) / y₀ * η := fun x t ht => by
    have h1 : 0 < β' * (ν' x).im := mul_pos hβ' (hν'.2.2 x)
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
    refine ht.trans ?_
    have h2 : 4 * (1 + V) / y₀ * η * (β' * y₀) ≤ 4 * (1 + V) / y₀ * η * (β' * (ν' x).im) := by
      have := hy' x
      gcongr
    refine le_trans ?_ h2
    have h3 : 4 * (1 + V) / y₀ * η * (β' * y₀) = 4 * (1 + V) * η * β' := by field_simp
    rw [h3]
    have : 0 ≤ (1 + V) * η * β' := by positivity
    linarith
  refine ⟨rfl, fun x => ?_, fun x => Real.sqrt (β * (ν x).im) / Real.sqrt (β' * (ν' x).im),
    fun x => (p'.1 x - p.1 x - β' * (ν' x).re + β * (ν x).re) / (β' * (ν' x).im),
    fun x => ?_, fun x => hE x _ ?_, fun x z => ?_⟩
  · -- the masses
    have hms : ∀ (q : (Site l → ℝ) × ℝ) (μ : Site l → ℂ), (baseData H0 E γ Y q μ).mass x =
        γ * Y * (remVar γ q.2 * (μ x).im ^ 2) := fun q μ => by
      change Y ^ 2 * remVar γ q.2 / (1 / (γ * Y)) * (μ x / (Y : ℂ)).im ^ 2 = _
      rw [Complex.div_ofReal_im]
      field_simp
    rw [hms, hms, ← hβdef, ← hβdef']
    have h1 := him x
    have h2 := hy x
    have h3 := (abs_le.1 h1).1
    have h0 : (0 : ℝ) < γ * Y := mul_pos hγ hY
    set y := (ν x).im
    set y' := (ν' x).im
    have hy0 : 0 < y := by linarith
    have h7 : η ≤ η / y₀ * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hy₀]
      exact mul_le_mul_of_nonneg_left h2 hη0
    have h4 : (1 - 2 * (η / y₀)) * y ^ 2 ≤ y' ^ 2 := by
      have h8 : y - η ≤ y' := by linarith
      rcases le_or_gt η y with h9 | h9
      · have h10 := pow_le_pow_left₀ (by linarith) h8 2
        nlinarith
      · nlinarith [sq_nonneg y']
    have h5 : (1 - 4 * (1 + V) / y₀ * η) * (β * y ^ 2) ≤ β' * y' ^ 2 := by
      have h8 : 0 ≤ β * y ^ 2 := by positivity
      have h9 : 4 * (1 + V) / y₀ * η = 4 * (η / y₀) + 4 * (V / y₀ * η) := by ring
      have h10 : η ≤ V / y₀ * η := by
        refine le_mul_of_one_le_left hη0 ?_
        rw [one_le_div hy₀]
        exact hVy
      have h11 : 0 ≤ η / y₀ := by positivity
      rcases le_or_gt (2 * (η / y₀)) 1 with h12 | h12
      · have h13 : (1 - 2 * η) * (1 - 2 * (η / y₀)) * (β * y ^ 2) ≤ β' * y' ^ 2 := by
          calc _ = (1 - 2 * η) * β * ((1 - 2 * (η / y₀)) * y ^ 2) := by ring
            _ ≤ β' * ((1 - 2 * (η / y₀)) * y ^ 2) :=
                mul_le_mul_of_nonneg_right hββ3 (mul_nonneg (by linarith) (by positivity))
            _ ≤ _ := mul_le_mul_of_nonneg_left h4 hβ'.le
        refine le_trans (mul_le_mul_of_nonneg_right ?_ h8) h13
        have h14 : 0 ≤ η * (η / y₀) := by positivity
        rw [h9]
        nlinarith
      · have : (1 - 4 * (1 + V) / y₀ * η) ≤ 0 := by
          rw [h9]
          linarith
        exact (mul_nonpos_of_nonpos_of_nonneg this h8).trans (by positivity)
    calc _ = γ * Y * ((1 - 4 * (1 + V) / y₀ * η) * (β * y ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 h0.le
  · -- the diagonal factor
    beta_reduce
    rw [← Real.sqrt_div (mul_pos hβ (hν.2.2 x)).le]
    have h1 : ∀ u : ℝ, 0 ≤ u → |Real.sqrt u - 1| ≤ |u - 1| := fun u hu => by
      have h2 : u - 1 = (Real.sqrt u - 1) * (Real.sqrt u + 1) := by
        have := Real.mul_self_sqrt hu
        nlinarith
      rw [h2, abs_mul]
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.sqrt_nonneg u]
    refine (h1 _ (div_nonneg (mul_pos hβ (hν.2.2 x)).le (mul_pos hβ' (hν'.2.2 x)).le)).trans ?_
    rw [div_sub_one (mul_pos hβ' (hν'.2.2 x)).ne']
    refine hE x _ ?_
    have h2 : β * (ν x).im - β' * (ν' x).im =
        (β - β') * (ν x).im - β' * ((ν' x).im - (ν x).im) := by ring
    rw [h2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β - β'), abs_of_pos hβ',
      abs_of_pos (hν.2.2 x)]
    have h3 : (β - β') * (ν x).im ≤ 2 * η * β' * V :=
      mul_le_mul (by linarith) (himV x) (hν.2.2 x).le (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (him x) hβ'.le
    have h5 : 0 ≤ η * β' := by positivity
    nlinarith
  · -- the added diagonal
    have h2 : p'.1 x - p.1 x - β' * (ν' x).re + β * (ν x).re =
        (p'.1 x - p.1 x) + (-(β' * ((ν' x).re - (ν x).re)) + (β - β') * (ν x).re) := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (hZ x) (abs_add_le _ _)).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β - β'), abs_of_pos hβ']
    have h3 : (β - β') * |(ν x).re| ≤ 2 * η * β' * V :=
      mul_le_mul (by linarith) (hreV x) (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (hre x) hβ'.le
    linarith
  · -- the entries
    rw [cps_realL hH hγ hY hν', cps_realL hH hγ hY hν, ← hβdef, ← hβdef']
    have h1 := (hsq x).ne'
    have h2 := (hsq z).ne'
    have h3 := (hsq' x).ne'
    have h4 := (hsq' z).ne'
    by_cases hxz : x = z
    · subst hxz
      have h5 : β' * (ν' x).im = Real.sqrt (β' * (ν' x).im) * Real.sqrt (β' * (ν' x).im) :=
        (Real.mul_self_sqrt (mul_pos hβ' (hν'.2.2 x)).le).symm
      beta_reduce
      rw [ite_eq_left rfl]
      have h6 : ∀ t : ℝ, t / (β' * (ν' x).im) =
          t / (Real.sqrt (β' * (ν' x).im) * Real.sqrt (β' * (ν' x).im)) := fun t => by rw [← h5]
      rw [h6]
      generalize Real.sqrt (β' * (ν' x).im) = a' at h3 ⊢
      generalize Real.sqrt (β * (ν x).im) = a at h1 ⊢
      field_simp
      simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply_eq, diagonal_apply_eq, smul_eq_mul, Complex.sub_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.one_re]
      ring
    · rw [ite_eq_right hxz, add_zero]
      field_simp
      simp [fieldPencil, respHam', hxz]

end Mesh

/-! ### The joins -/

section Join

open scoped Matrix.Norms.L2Operator

variable {l : ℕ} [NeZero l]

private theorem cps_expWeight (d : RespData l) (q b R σ : ℝ) (F : Site l → ℝ) :
    expWeight d q b R σ F = Wz (conjPassiveCol_phi d b R F) ((σ * q : ℝ) : ℂ) := by
  unfold expWeight Wz conjPassiveCol_phi
  congr 1
  funext x
  push_cast
  rfl

private theorem cps_wNorm_two (c : Site l → ℝ) (u : Site l → ℂ) :
    wNorm 2 c u = Real.sqrt (∑ x, ‖u x‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  norm_num

private theorem cps_rhoSet (d : RespData l) (z x : Site l) : rhoSet d z {x} = d.rho z x := by
  unfold rhoSet
  simp

/-- (15.5) [co:weighted], line 1, at a passive width: `‖Wω(C⁺_ω − C_ω)W⁻¹‖ ≤ ξ`. -/
private theorem cps_join_op {d d' : RespData l} (hd : RootState d) (hd' : RootState d')
    {c : Site l → ℝ} {ξ A q b R : ℝ} (h : JumpWeighted' c d d' ξ A q b R) {F : Site l → ℝ}
    (hF : LipOne F) {r : ℝ} (hr : |r| = q) {w : ℝ} (hw : 1 ≤ w) :
    OpLe (w • (conjPassiveCol_T (realL d') (conjPassiveCol_phi d b R F) r w -
      conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r w)) ξ := by
  obtain ⟨⟨t₁, t₂, h12, ht₁, hP, hY⟩, -⟩ := h
  obtain ⟨x₀⟩ : Nonempty (Site l) := inferInstance
  have ht₂ : 0 ≤ t₂ := by
    have := hY x₀
    rw [cps_wNorm_two] at this
    exact (Real.sqrt_nonneg _).trans this
  obtain ⟨σ, hσ, hrσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * q = r := by
    rcases le_total 0 r with h | h
    · exact ⟨1, Or.inl rfl, by rw [← hr, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [← hr, abs_of_nonpos h]; ring⟩
  have h1 := hP w hw F hF σ hσ
  have e2 : ((-σ * q : ℝ) : ℂ) = -(r : ℂ) := by
    rw [← hrσ]
    push_cast
    ring
  rw [cps_expWeight, cps_expWeight, hrσ, e2, (conjPassiveCol_passive d hd).1,
    (conjPassiveCol_passive d' hd').1] at h1
  refine conjPassiveCol_opLe_mono (s := t₁) ?_ ht₁ (by linarith)
  have e3 : w • (conjPassiveCol_T (realL d') (conjPassiveCol_phi d b R F) r w -
      conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r w) =
      Wz (conjPassiveCol_phi d b R F) (r : ℂ) * ((w : ℂ) • (Cw (realL d') w - Cw (realL d) w)) *
        Wz (conjPassiveCol_phi d b R F) (-(r : ℂ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    ext a b
    simp [conjPassiveCol_T, Complex.real_smul]
  rw [e3]
  exact h1

/-- The caps across a join, by (15.5) [co:weighted]: they grow by at most `ξ`. -/
theorem conjPassiveStart_join_cap {d d' : RespData l} (hd : RootState d) (hd' : RootState d')
    {c : Site l → ℝ} {ξ A b R r w Q : ℝ} (hξ : 0 ≤ ξ) (hQ : 0 ≤ Q)
    (h : JumpWeighted' c d d' ξ A |r| b R) {F : Site l → ℝ} (hF : LipOne F) (hw : 1 ≤ w)
    (hcap : OpLe (w • conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r w) Q) :
    OpLe (w • conjPassiveCol_T (realL d') (conjPassiveCol_phi d b R F) r w) (Q + ξ) := by
  have h1 := conjPassiveCol_norm_of_opLe hξ (cps_join_op hd hd' h hF rfl hw)
  have h2 := conjPassiveCol_norm_of_opLe hQ hcap
  refine conjPassiveCol_opLe_of_norm ?_
  have e : w • conjPassiveCol_T (realL d') (conjPassiveCol_phi d b R F) r w =
      w • conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r w +
      w • (conjPassiveCol_T (realL d') (conjPassiveCol_phi d b R F) r w -
        conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r w) := by
    rw [smul_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

/-- The normalized conjugated columns across a join are controlled by the weights `w_x` of (15.5)
[co:weighted]. -/
private theorem cps_join_col {d d' : RespData l} (hd : RootState d) (hd' : RootState d')
    {b R r : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hR : 0 < R) {F : Site l → ℝ} (hF : LipOne F)
    (z x : Site l) :
    ‖conjPassiveCol_T (realL d') (conjPassiveCol_phi d b R F) r 1 z x /
        ((Real.sqrt (d'.m * d'.mass x) : ℝ) : ℂ) -
      conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r 1 z x /
        ((Real.sqrt (d.m * d.mass x) : ℝ) : ℂ)‖ ≤
      ‖(setWeight d |r| b R {x} *ᵥ (colY d' x - colY d x)) z‖ := by
  set φ := conjPassiveCol_phi d b R F with hφ
  have e : ∀ (M : Matrix (Site l) (Site l) ℂ) (t : ℂ),
      (Wz φ (r : ℂ) * M * Wz φ (-(r : ℂ))) z x / t =
        Complex.exp ((r : ℂ) * φ z) * Complex.exp (-(r : ℂ) * φ x) * (M z x / t) := fun M t => by
    rw [Wz, Wz, mul_diagonal, diagonal_mul]
    ring
  unfold conjPassiveCol_T
  rw [e, e, ← mul_sub, norm_mul, setWeight, mulVec_diagonal, norm_mul ((Real.exp _ : ℝ) : ℂ),
    ← (conjPassiveCol_passive d hd).2, ← (conjPassiveCol_passive d' hd').2]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← Complex.exp_add, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 : ((r : ℂ) * φ z + -(r : ℂ) * φ x).re = r * (φ z - φ x) := by
    have : (r : ℂ) * φ z + -(r : ℂ) * φ x = ((r * (φ z - φ x) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [h1, cps_rhoSet]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (conjPassiveCol_phi_lip d hb hb1 hR hF z x) (abs_nonneg _)

/-- The inputs of the step across a join (§14.6, by (15.3) [co:active], (15.4) [co:passive] and
(15.5) [co:weighted]), when `ξ` is small against `K^{1/4}𝔟^{−d/50000}` also after multiplication by
`A`: the constants `C_p`, `L`, `A = 2`, `Q = 1` before the join become `2C_p`, `2L`, `4`, `2`. -/
private theorem cps_join {d d' : RespData l} (hd' : RootState d') (hβ : d'.β = d.β)
    (hm : d'.m = d.m) (hy : ∀ x, 1 / 2 ≤ d.y x) {ξ A b R a 𝔟 Cp L : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hR : 0 < R) (hCp : 1 ≤ Cp) (hL : 1 ≤ L) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 1000)
    (hsA : ξ * A ≤ 1 / 8 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000))))
    (hsm : ξ * d.m ^ (1 / 4 : ℝ) ≤ 1 / 32 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000))))
    (hact : JumpActive' d d' ξ) (hpass : JumpPassive d d' ξ A)
    (hwt : ∀ q : ℝ, 0 ≤ q → q ≤ a → JumpWeighted' d'.mass d d' ξ A q b R)
    {F : Site l → ℝ} (hF : LipOne F)
    (h : ConjPassiveStart_Base d (conjPassiveCol_phi d b R F) a 𝔟 Cp L 2 1) :
    ConjPassiveStart_Base d' (conjPassiveCol_phi d b R F) a 𝔟 (2 * Cp) (2 * L) 4 2 := by
  obtain ⟨hd, hdiag, hbase⟩ := h
  have hmass := (field_markov d hd).2.2.2.2.1
  have hmass' := (field_markov d' hd').2.2.2.2.1
  have hm0 := hd.2.1
  have hβ0 := hd.1
  -- the imaginary parts
  have hdy : ∀ x, |d'.y x - d.y x| ≤ ξ := fun x => by
    obtain ⟨⟨⟨t₁, t₂, h12, ht₂, hG, -⟩, -⟩, -⟩ := hact
    obtain ⟨-, -, H, E, -, hν, hGr⟩ := hd
    obtain ⟨-, -, H', E', -, hν', hGr'⟩ := hd'
    have h1 := hG x x
    rw [hGr, hGr', ← hν.2.1 x, ← hν'.2.1 x] at h1
    change |(d'.ν x).im - (d.ν x).im| ≤ ξ
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (h1.trans (by linarith))
  have hs : ∀ x, Real.sqrt (d.m * d.mass x) = Real.sqrt d.β * d.y x ∧
      Real.sqrt (d'.m * d'.mass x) = Real.sqrt d.β * d'.y x := fun x => by
    have e1 : d.m * d.mass x = d.β * d.y x ^ 2 := by
      unfold RespData.mass RespData.h
      field_simp
    have e2 : d'.m * d'.mass x = d.β * d'.y x ^ 2 := by
      unfold RespData.mass RespData.h
      rw [hm, hβ]
      field_simp
    have h1 : 0 ≤ d'.y x := by linarith [(abs_le.1 (hdy x)).1, hy x]
    rw [e1, e2, Real.sqrt_mul hβ0.le, Real.sqrt_mul hβ0.le, Real.sqrt_sq (by linarith [hy x]),
      Real.sqrt_sq h1]
    exact ⟨rfl, rfl⟩
  have hsβ : 0 < Real.sqrt d.β := Real.sqrt_pos.2 hβ0
  have hcc : ∀ x, 99 / 100 * d.mass x ≤ d'.mass x := fun x => by
    have h1 : (499 / 500) * d.y x ≤ d'.y x := by linarith [(abs_le.1 (hdy x)).1, hy x]
    have h2 := pow_le_pow_left₀ (by linarith [hy x]) h1 2
    have h3 : 0 < d.β / d.m := by positivity
    unfold RespData.mass RespData.h
    rw [hm, hβ]
    calc 99 / 100 * (d.β / d.m * d.y x ^ 2) ≤ d.β / d.m * ((499 / 500 * d.y x) ^ 2) := by
          have : 0 ≤ d.β / d.m * d.y x ^ 2 := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3.le
  have h22 : Real.sqrt 2 ≤ 71 / 50 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  set S : Site l → ℝ := fun x => Real.sqrt (d.m * d.mass x) with hS
  set S' : Site l → ℝ := fun x => Real.sqrt (d'.m * d'.mass x) with hS'
  have hS0 : ∀ x, 0 < S x := fun x => by
    rw [hS]
    beta_reduce
    rw [(hs x).1]
    exact mul_pos hsβ (by linarith [hy x])
  have hS0' : ∀ x, 0 < S' x := fun x => Real.sqrt_pos.2 (mul_pos hd'.2.1 (hmass' x))
  have hdS : ∀ x, |S' x - S x| ≤ 2 * ξ * S x := fun x => by
    rw [hS, hS']
    beta_reduce
    rw [(hs x).1, (hs x).2, ← mul_sub, abs_mul, abs_of_pos hsβ]
    have h1 := mul_le_mul_of_nonneg_left (hdy x) hsβ.le
    have h2 : Real.sqrt d.β * ξ ≤ Real.sqrt d.β * (2 * ξ * d.y x) := by
      refine mul_le_mul_of_nonneg_left ?_ hsβ.le
      nlinarith [hy x]
    linarith
  set φ := conjPassiveCol_phi d b R F with hφ
  -- the columns of `T'` at every rate
  have hcol : ∀ r : ℝ, |r| ≤ a → ∀ x,
      Real.sqrt (∑ z, ‖conjPassiveCol_T (realL d') φ r 1 z x / ((S' x : ℝ) : ℂ) -
        conjPassiveCol_T (realL d) φ r 1 z x / ((S x : ℝ) : ℂ)‖ ^ 2) ≤ ξ := fun r hr x => by
    obtain ⟨⟨t₁, t₂, h12, ht₁, -, hY⟩, -⟩ := hwt |r| (abs_nonneg r) hr
    have h1 := hY x
    rw [cps_wNorm_two] at h1
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun z _ => ?_)) (h1.trans (by linarith))
    exact pow_le_pow_left₀ (norm_nonneg _) (cps_join_col hd hd' hb hb1 hR hF z x) 2
  have hTn : ∀ r : ℝ, |r| ≤ a → ∀ x,
      Real.sqrt (∑ z, ‖conjPassiveCol_T (realL d) φ r 1 z x / ((S x : ℝ) : ℂ)‖ ^ 2) ≤ 71 / 50 :=
    fun r hr x => by
    refine le_trans (Real.sqrt_le_sqrt ?_) h22
    have h1 := (hbase r hr).2.1 x
    simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_div, div_le_iff₀ (pow_pos (hS0 x) 2)]
    rw [hS]
    beta_reduce
    rwa [Real.sq_sqrt (mul_pos hm0 (hmass x)).le]
  refine ⟨hd', fun w hw x => ?_, fun r hr => ?_⟩
  · -- the passive diagonal
    have h1 := (hpass w hw).1 x
    have h2 := hdiag w hw x
    have h3 : w ^ (-(0.015 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
    have h4 := (abs_le.1 h1).2
    have h5 : ξ * ((passiveN d.C w x x).re / (d.m * d.mass x) + w ^ (-(0.015 : ℝ))) ≤
        ξ * (Cp + 1) := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hξ0
    nlinarith
  · obtain ⟨h1, h2, t₁, t₂, h3, h4, h5⟩ := hbase r hr
    obtain ⟨ht1, ht2⟩ := cps_nonneg hd h4 h5
    have hw1 := hwt |r| (abs_nonneg r) hr
    have hop : OpLe (conjPassiveCol_T (realL d') φ r 1 - conjPassiveCol_T (realL d) φ r 1) ξ := by
      have := cps_join_op hd hd' hw1 hF rfl le_rfl
      rwa [one_smul] at this
    set κ := d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) with hκ
    set K4 := d.m ^ (1 / 4 : ℝ) with hK4
    have hK40 : 0 ≤ K4 := Real.rpow_nonneg hm0.le _
    set T := conjPassiveCol_T (realL d) φ r 1 with hT
    set T' := conjPassiveCol_T (realL d') φ r 1 with hT'
    have hdiv1 : ∀ u : Site l → ℂ, wNorm 4 d'.mass u ≤ (100 / 99) ^ 3 * wNorm 4 d.mass u :=
      fun u => by
      have h6 := cps_w4_div hmass hcc (D := fun _ => 1) (fun _ => by norm_num) (t := 1)
        (by norm_num) u
      simpa using h6
    refine ⟨?_, fun x => ?_, (100 / 99) ^ 3 * (t₁ + 2 * (ξ * K4)), (100 / 99) ^ 3 * t₂ + ξ * A,
      ?_, fun v => ?_, fun x => ?_⟩
    · have h6 := conjPassiveStart_join_cap hd hd' (Q := L) hξ0 (by linarith) hw1 hF le_rfl
        (by rw [one_smul]; exact h1)
      rw [one_smul] at h6
      exact conjPassiveCol_opLe_mono h6 (by linarith) (by linarith)
    · -- the columns
      have h6 : Real.sqrt (∑ z, ‖T' z x / ((S' x : ℝ) : ℂ)‖ ^ 2) ≤ 2 := by
        have h7 := cps_sqrt_add (fun z => T' z x / ((S' x : ℝ) : ℂ) - T z x / ((S x : ℝ) : ℂ))
          (fun z => T z x / ((S x : ℝ) : ℂ))
        simp only [Pi.add_apply, sub_add_cancel] at h7
        linarith [hcol r hr x, hTn r hr x]
      have h7 := (Real.sqrt_le_left (by norm_num)).1 h6
      simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h7
      rw [← Finset.sum_div, div_le_iff₀ (pow_pos (hS0' x) 2)] at h7
      have h8 : S' x ^ 2 = d'.m * d'.mass x := Real.sq_sqrt (mul_pos hd'.2.1 (hmass' x)).le
      rw [h8] at h7
      linarith
    · have h6 : 0 ≤ κ := by linarith
      rw [hm]
      linarith
    · -- `2 → 4,c`, by interpolation of the difference
      have hrow : ∀ x, ∑ z, ‖(T' - T) x z‖ ^ 2 ≤ (4 * ξ * Real.sqrt d.m) ^ 2 * d.mass x :=
        fun x => by
        have h6 : ∀ z, ‖(T' - T) x z‖ = ‖conjPassiveCol_T (realL d') φ (-r) 1 z x -
            conjPassiveCol_T (realL d) φ (-r) 1 z x‖ := fun z => by
          have e1 : T' - T = Wz φ (r : ℂ) * (Cw (realL d') 1 - Cw (realL d) 1) *
              Wz φ (-(r : ℂ)) := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
            rfl
          have e2 : conjPassiveCol_T (realL d') φ (-r) 1 z x -
              conjPassiveCol_T (realL d) φ (-r) 1 z x =
              (Wz φ ((-r : ℝ) : ℂ) * (Cw (realL d') 1 - Cw (realL d) 1) *
                Wz φ (-((-r : ℝ) : ℂ))) z x := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
            rfl
          rw [e1, e2, conjPassiveCol_conj_norm, conjPassiveCol_conj_norm, Matrix.sub_apply,
            Matrix.sub_apply,
            show Cw (realL d') 1 x z = Cw (realL d') 1 z x from congrFun (congrFun
              (conjPassiveCol_Cw_symm (conjPassiveCol_lap d' hd').1 1).symm x) z,
            show Cw (realL d) 1 x z = Cw (realL d) 1 z x from congrFun (congrFun
              (conjPassiveCol_Cw_symm (conjPassiveCol_lap d hd).1 1).symm x) z]
          congr 2
          ring
        simp only [h6]
        have hr' : |-r| ≤ a := by rwa [abs_neg]
        have h7 := cps_sqrt_add
          (fun z => ((S' x : ℝ) : ℂ) * (conjPassiveCol_T (realL d') φ (-r) 1 z x /
            ((S' x : ℝ) : ℂ) - conjPassiveCol_T (realL d) φ (-r) 1 z x / ((S x : ℝ) : ℂ)))
          (fun z => ((S' x - S x : ℝ) : ℂ) *
            (conjPassiveCol_T (realL d) φ (-r) 1 z x / ((S x : ℝ) : ℂ)))
        have e3 : ∀ z, ((S' x : ℝ) : ℂ) * (conjPassiveCol_T (realL d') φ (-r) 1 z x /
            ((S' x : ℝ) : ℂ) - conjPassiveCol_T (realL d) φ (-r) 1 z x / ((S x : ℝ) : ℂ)) +
            ((S' x - S x : ℝ) : ℂ) *
              (conjPassiveCol_T (realL d) φ (-r) 1 z x / ((S x : ℝ) : ℂ)) =
            conjPassiveCol_T (realL d') φ (-r) 1 z x - conjPassiveCol_T (realL d) φ (-r) 1 z x :=
          fun z => by
          have h8 : ((S x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hS0 x).ne'
          have h9 : ((S' x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hS0' x).ne'
          push_cast
          field_simp
          ring
        simp only [Pi.add_apply, e3, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_real,
          Real.norm_eq_abs, sq_abs] at h7
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hS0' x).le,
          Real.sqrt_sq_eq_abs] at h7
        have h8 := mul_le_mul_of_nonneg_left (hcol (-r) hr' x) (hS0' x).le
        have h9 := mul_le_mul (hdS x) (hTn (-r) hr' x) (Real.sqrt_nonneg _)
          (by have := hS0 x; positivity)
        have h10 := (abs_le.1 (hdS x)).2
        have h11 : S' x * ξ ≤ 1.01 * S x * ξ := by
          refine mul_le_mul_of_nonneg_right ?_ hξ0
          nlinarith [hS0 x]
        have h12 : 0 ≤ ξ * S x := mul_nonneg hξ0 (hS0 x).le
        have h13 := h7.trans (by linarith : _ ≤ 4 * ξ * S x)
        have h14 := (Real.sqrt_le_left (by positivity)).1 h13
        refine h14.trans (le_of_eq ?_)
        rw [mul_pow (4 * ξ), mul_pow (4 * ξ) (Real.sqrt d.m), Real.sq_sqrt hm0.le, hS]
        beta_reduce
        rw [Real.sq_sqrt (mul_pos hm0 (hmass x)).le]
        ring
      have h6 := conjPassiveCol_four_interp hmass (B := 4 * ξ * Real.sqrt d.m) (by positivity) hξ0
        hrow hop v
      have h7 : Real.sqrt (4 * ξ * Real.sqrt d.m * ξ) = 2 * (ξ * K4) := by
        have e1 : 4 * ξ * Real.sqrt d.m * ξ = (2 * (ξ * K4)) ^ 2 := by
          have : K4 ^ 2 = Real.sqrt d.m := by
            rw [hK4, ← Real.rpow_mul_natCast hm0.le, Real.sqrt_eq_rpow]
            norm_num
          rw [mul_pow, mul_pow, this]
          ring
        rw [e1, Real.sqrt_sq (by positivity)]
      rw [h7] at h6
      have h8 : T' *ᵥ v = T *ᵥ v + (T' - T) *ᵥ v := by
        rw [Matrix.sub_mulVec]
        abel
      refine (hdiv1 _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [h8]
      refine (Return.transferSquares_w4_add _ hmass _ _).trans ?_
      have h9 := h4 v
      linarith
    · -- the fourth-norm columns
      have h6 := hw1.2.1 x
      have h7 : wNorm 4 d'.mass (fun z => T' z x / ((S' x : ℝ) : ℂ)) ≤
          (100 / 99) ^ 3 * t₂ + ξ * A := by
        have e1 : (fun z => T' z x / ((S' x : ℝ) : ℂ)) =
            (fun z => T z x / ((S x : ℝ) : ℂ)) +
              fun z => T' z x / ((S' x : ℝ) : ℂ) - T z x / ((S x : ℝ) : ℂ) := by
          funext z
          simp
        rw [e1]
        refine (Return.transferSquares_w4_add _ hmass' _ _).trans (add_le_add ?_ ?_)
        · refine (hdiv1 _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          have e2 : (fun z => T z x / ((S x : ℝ) : ℂ)) =
              (((S x)⁻¹ : ℝ) : ℂ) • fun z => T z x := by
            funext z
            rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv, div_eq_inv_mul]
          rw [e2, Return.transferSquares_w4_smul _ hmass, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 (hS0 x)), inv_mul_le_iff₀ (hS0 x), mul_comm (S x)]
          exact h5 x
        · exact (Return.transferSquares_w4_mono _ hmass' _ _
            fun z => cps_join_col hd hd' hb hb1 hR hF z x).trans h6
      have e2 : (fun z => T' z x) = ((S' x : ℝ) : ℂ) • fun z => T' z x / ((S' x : ℝ) : ℂ) := by
        funext z
        have h9 : ((S' x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hS0' x).ne'
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e2, Return.transferSquares_w4_smul _ hmass', Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hS0' x), mul_comm]
      exact mul_le_mul_of_nonneg_right h7 (hS0' x).le

/-- The inputs of the step across a join (§14.6), at `ξ = 𝔟^{−b_j}`, with the allowance `A` of
(14.1) [wa:caps], `𝔟^{−b_j}A⁴ ≤ B ≤ K𝔟^{−d/12}`: for `𝔟 ≥ 𝔟₀`, inputs with `C_p`, `L`, `A = 2`,
`Q = 1` before the join up to a rate `a ≤ q_max` give inputs with `2C_p`, `2L`, `4`, `2` after it.
The fourth norm of a column changes by `ξA ≤ K^{1/4}𝔟^{−3b_j/4−d/48}`, the norm `2 → 4,c` by
`O(ξK^{1/4})`. -/
theorem conjPassiveStart_join :
    ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → ∀ (l : ℕ) [NeZero l] (d d' : RespData l)
      (A b R a Cp L : ℝ) (F : Site l → ℝ), RootState d' → d'.β = d.β → d'.m = d.m →
      (∀ x, 1 / 2 ≤ d.y x) → 0 < b → b ≤ 1 → 0 < R → 1 ≤ Cp → 1 ≤ L → 0 ≤ A →
      𝔟 ^ (-bjExp) * A ^ 4 ≤ d.m * 𝔟 ^ (-(dExp / 12)) →
      JumpActive' d d' (𝔟 ^ (-bjExp)) → JumpPassive d d' (𝔟 ^ (-bjExp)) A →
      (∀ q : ℝ, 0 ≤ q → q ≤ a → JumpWeighted' d'.mass d d' (𝔟 ^ (-bjExp)) A q b R) →
      LipOne F → ConjPassiveStart_Base d (conjPassiveCol_phi d b R F) a 𝔟 Cp L 2 1 →
      ConjPassiveStart_Base d' (conjPassiveCol_phi d b R F) a 𝔟 (2 * Cp) (2 * L) 4 2 := by
  obtain ⟨𝔟₀, h𝔟₀, hbig⟩ := conjPassiveCol_large 1000 2e-6 (by norm_num)
  refine ⟨𝔟₀, h𝔟₀, ?_⟩
  intro 𝔟 h𝔟 l _ d d' A b R a Cp L F hd' hβ hm hy hb hb1 hR hCp hL hA hAB hact hpass hwt hF h
  have hb1' : 1 ≤ 𝔟 := h𝔟₀.trans h𝔟
  have hb0 : 0 < 𝔟 := by linarith
  have h0 := hbig 𝔟 h𝔟
  have hm0 : 0 < d.m := h.1.2.1
  have hbj : bjExp = 3.125e-6 := by norm_num [bjExp]
  have hdE : dExp = 1e-10 := by norm_num [dExp]
  have hK4 : 0 ≤ d.m ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm0.le _
  have hξ0 : 0 ≤ 𝔟 ^ (-bjExp) := Real.rpow_nonneg hb0.le _
  -- `1000𝔟^{−2·10⁻⁶−e} ≤ 𝔟^{−e}`
  have hsm : ∀ u v : ℝ, u + 2e-6 ≤ v → 1000 * 𝔟 ^ u ≤ 𝔟 ^ v := fun u v huv => by
    calc 1000 * 𝔟 ^ u ≤ 𝔟 ^ (2e-6 : ℝ) * 𝔟 ^ u :=
          mul_le_mul_of_nonneg_right h0 (Real.rpow_nonneg hb0.le _)
      _ = 𝔟 ^ (2e-6 + u : ℝ) := (Real.rpow_add hb0 _ _).symm
      _ ≤ 𝔟 ^ v := Real.rpow_le_rpow_of_exponent_le hb1' (by linarith)
  have hξA : 𝔟 ^ (-bjExp) * A ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(3 / 4 * bjExp + dExp / 48)) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (mul_nonneg hK4 (Real.rpow_nonneg hb0.le _)) ?_
    have e1 : (d.m ^ (1 / 4 : ℝ)) ^ 4 = d.m := by
      rw [← Real.rpow_mul_natCast hm0.le]
      norm_num
    have e2 : (𝔟 ^ (-(3 / 4 * bjExp + dExp / 48))) ^ 4 =
        (𝔟 ^ (-bjExp)) ^ 3 * 𝔟 ^ (-(dExp / 12)) := by
      rw [← Real.rpow_mul_natCast hb0.le, ← Real.rpow_mul_natCast hb0.le, ← Real.rpow_add hb0]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, e1, e2]
    calc (𝔟 ^ (-bjExp)) ^ 4 * A ^ 4 = (𝔟 ^ (-bjExp)) ^ 3 * (𝔟 ^ (-bjExp) * A ^ 4) := by ring
      _ ≤ (𝔟 ^ (-bjExp)) ^ 3 * (d.m * 𝔟 ^ (-(dExp / 12))) :=
          mul_le_mul_of_nonneg_left hAB (pow_nonneg hξ0 3)
      _ = _ := by ring
  refine cps_join hd' hβ hm hy hb hb1 hR hCp hL hξ0 ?_ ?_ ?_ hact hpass hwt hF h
  · have h1 := hsm (-bjExp) 0 (by rw [hbj]; norm_num)
    rw [Real.rpow_zero] at h1
    linarith
  · refine hξA.trans ?_
    have h1 := hsm (-(3 / 4 * bjExp + dExp / 48)) (-(dExp / 50000)) (by
      rw [hbj, hdE]; norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hK4
    have h3 : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) :=
      mul_nonneg hK4 (Real.rpow_nonneg hb0.le _)
    linarith
  · have h1 := hsm (-bjExp) (-(dExp / 50000)) (by rw [hbj, hdE]; norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hK4
    have h3 : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) :=
      mul_nonneg hK4 (Real.rpow_nonneg hb0.le _)
    linarith

/-- The rates of the passive step lie below the rates `q ≤ a_endκ_w/(1600A_b)` of (15.5)
[co:weighted] at the joins (§14.7), by the choice of the ramp start `ζ₋`: with a factor four. -/
theorem conjPassiveStart_rate {ζm b δ aac ap aEnd Ab : ℝ} (hζ : 0 < ζm) (hAb : 1 ≤ Ab)
    (hE : 0 < aEnd)
    (h : ζm ^ b * max (δ ^ b) (max aac ap) < aEnd * kwExp / (6400 * Ab)) {q : ℝ}
    (hq : q ≤ aac * ζm ^ b) : q ≤ aEnd * kwExp / (1600 * Ab) := by
  have h1 : 0 < ζm ^ b := Real.rpow_pos_of_pos hζ _
  have h2 : aac * ζm ^ b ≤ ζm ^ b * max (δ ^ b) (max aac ap) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) h1.le
  have h3 : aEnd * kwExp / (6400 * Ab) ≤ aEnd * kwExp / (1600 * Ab) := by
    have h4 : 0 < kwExp := by norm_num [kwExp]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    linarith
  linarith

end Join

/-! ### The state before the first join -/

section First

open scoped Matrix.Norms.L2Operator

variable {l : ℕ} [NeZero l]

/-- The regularized conjugation of §14.5: if `φ'` changes by at most `ε/|r|` over the nonzero
entries of `L`, the off-diagonal row sums of `L` are at most `P` with `2εP ≤ 1/2`, and
`0 ≤ φ' − φ ≤ 1`, then `‖ωe^{rφ}C_ωe^{−rφ}‖ ≤ 2e^{2|r|}` at every width. -/
theorem conjPassiveStart_regular {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsSymm)
    {φ φ' : Site l → ℝ} {r ε P w : ℝ} (hw : 1 ≤ w) (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hφ : ∀ x z, x ≠ z → L x z ≠ 0 → |r| * |φ' x - φ' z| ≤ ε)
    (hrow : ∀ x, ∑ z ∈ Finset.univ.erase x, |L x z| ≤ P) (hP : 2 * ε * P ≤ 1 / 2)
    (h0 : ∀ x, 0 ≤ φ' x - φ x) (h1 : ∀ x, φ' x - φ x ≤ 1) :
    OpLe (w • conjPassiveCol_T L φ r w) (2 * Real.exp (2 * |r|)) := by
  have hw0 : 0 < w := by linarith
  set C := Cw L w with hC
  set T' := conjPassiveCol_T L φ' r w with hT'
  set A : Matrix (Site l) (Site l) ℂ :=
    L.map (fun r => (r : ℂ)) - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set Δ : Matrix (Site l) (Site l) ℂ := Wz φ' (r : ℂ) * A * Wz φ' (-(r : ℂ)) - A with hΔ
  have hCA : C * A = 1 := conjPassiveCol_mul_res hL hw0.ne'
  have hAC : A * C = 1 := conjPassiveCol_res_mul hL hw0.ne'
  have hAT : Wz φ' (r : ℂ) * A * Wz φ' (-(r : ℂ)) * T' = 1 := by
    rw [hT', conjPassiveCol_T, ← conjPassiveCol_conj_mul, hAC, Matrix.mul_one, Wz, Wz,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hT : T' = C - C * Δ * T' := by
    have h2 : C * (Wz φ' (r : ℂ) * A * Wz φ' (-(r : ℂ)) * T') = C := by rw [hAT, Matrix.mul_one]
    have h3 : Wz φ' (r : ℂ) * A * Wz φ' (-(r : ℂ)) = A + Δ := by
      rw [hΔ]
      abel
    rw [h3, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, hCA, Matrix.one_mul,
      ← Matrix.mul_assoc] at h2
    exact eq_sub_of_add_eq h2
  -- the entries of `Δ`
  have hent : ∀ x z, ‖Δ x z‖ ≤ if x = z then 0 else 2 * ε * |L x z| := fun x z => by
    have e1 : Δ x z = (Complex.exp ((r * (φ' x - φ' z) : ℝ) : ℂ) - 1) * A x z := by
      rw [hΔ, Matrix.sub_apply, Wz, Wz, mul_diagonal, diagonal_mul]
      have : Complex.exp ((r * (φ' x - φ' z) : ℝ) : ℂ) =
          Complex.exp ((r : ℂ) * φ' x) * Complex.exp (-(r : ℂ) * φ' z) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    by_cases hxz : x = z
    · subst hxz
      rw [ite_eq_left rfl, e1, sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero, sub_self,
        zero_mul, norm_zero]
    · rw [ite_eq_right hxz, e1, hA, Matrix.sub_apply, map_apply, Matrix.smul_apply,
        one_apply_ne hxz, smul_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hz : L x z = 0
      · simp [hz]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h2 := hφ x z hxz hz
      rw [← abs_mul] at h2
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have h3 := Real.abs_exp_sub_one_le (x := r * (φ' x - φ' z)) (h2.trans hε)
      linarith
  have hsumr : ∀ x, ∑ z, ‖Δ x z‖ ≤ 1 / 2 := fun x => by
    refine (Finset.sum_le_sum fun z _ => hent x z).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left rfl, zero_add]
    calc ∑ z ∈ Finset.univ.erase x, (if x = z then 0 else 2 * ε * |L x z|)
        = ∑ z ∈ Finset.univ.erase x, 2 * ε * |L x z| :=
          Finset.sum_congr rfl fun z hz => ite_eq_right (Finset.ne_of_mem_erase hz).symm
      _ = 2 * ε * ∑ z ∈ Finset.univ.erase x, |L x z| := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ε * P := mul_le_mul_of_nonneg_left (hrow x) (by linarith)
      _ ≤ _ := hP
  have hsumc : ∀ z, ∑ x, ‖Δ x z‖ ≤ 1 / 2 := fun z => by
    refine (Finset.sum_le_sum fun x _ => hent x z).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), ite_eq_left rfl, zero_add]
    calc ∑ x ∈ Finset.univ.erase z, (if x = z then 0 else 2 * ε * |L x z|)
        = ∑ x ∈ Finset.univ.erase z, 2 * ε * |L z x| :=
          Finset.sum_congr rfl fun x hx => by
            rw [ite_eq_right (Finset.ne_of_mem_erase hx),
              show L x z = L z x from congrFun (congrFun hL z) x]
      _ = 2 * ε * ∑ x ∈ Finset.univ.erase z, |L z x| := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ε * P := mul_le_mul_of_nonneg_left (hrow z) (by linarith)
      _ ≤ _ := hP
  have hΔn : ‖Δ‖ ≤ 1 / 2 :=
    conjPassiveCol_norm_of_opLe (by norm_num) (conjPassiveCol_schur hsumr hsumc)
  have hCn : ‖C‖ ≤ 1 / w := by
    have h2 := conjPassiveCol_norm_of_opLe zero_le_one (conjPassiveCol_contract hL (fun _ => 0) hw0)
    have e : conjPassiveCol_T L (fun _ => 0) 0 w = C := by simp [conjPassiveCol_T, Wz, hC]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hw0] at h2
    rw [le_div_iff₀ hw0]
    linarith
  have hw1 : 1 / w ≤ 1 := (div_le_one hw0).2 hw
  have hT'n : ‖T'‖ ≤ 2 / w := by
    have h2 : ‖T'‖ ≤ ‖C‖ + ‖C * Δ * T'‖ := by
      conv_lhs => rw [hT]
      exact norm_sub_le _ _
    have h3 : ‖C * Δ * T'‖ ≤ 1 / 2 * ‖T'‖ := by
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      calc ‖C‖ * ‖Δ‖ ≤ 1 * (1 / 2) :=
            mul_le_mul (hCn.trans hw1) hΔn (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h4 : 2 / w = 2 * (1 / w) := by ring
    rw [h4]
    linarith
  -- the removal of the regularization
  have hE : ∀ s : ℝ, |s| = |r| → ‖Wz (fun x => φ x - φ' x) (s : ℂ)‖ ≤ Real.exp |r| := fun s hs => by
    refine cps_diag_norm (Real.exp_pos _).le fun x => ?_
    have e : (s : ℂ) * ((φ x - φ' x : ℝ) : ℂ) = ((s * (φ x - φ' x) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, hs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_le]
    constructor <;> linarith [h0 x, h1 x]
  have hsplit : conjPassiveCol_T L φ r w = Wz (fun x => φ x - φ' x) (r : ℂ) * T' *
      Wz (fun x => φ x - φ' x) ((-r : ℝ) : ℂ) := by
    ext x z
    simp only [hT', conjPassiveCol_T, Wz, mul_diagonal, diagonal_mul]
    have e1 : Complex.exp ((r : ℂ) * φ x) = Complex.exp ((r : ℂ) * ((φ x - φ' x : ℝ) : ℂ)) *
        Complex.exp ((r : ℂ) * φ' x) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (-(r : ℂ) * φ z) = Complex.exp (-(r : ℂ) * φ' z) *
        Complex.exp (((-r : ℝ) : ℂ) * ((φ z - φ' z : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e1, e2]
    ring
  refine conjPassiveCol_opLe_of_norm ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw0, hsplit]
  have h2 : ‖Wz (fun x => φ x - φ' x) (r : ℂ) * T' * Wz (fun x => φ x - φ' x) ((-r : ℝ) : ℂ)‖ ≤
      Real.exp |r| * (2 / w) * Real.exp |r| := by
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (hE _ (abs_neg r)) (norm_nonneg _)
      (by positivity))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hE r rfl) hT'n (norm_nonneg _)
      (Real.exp_pos _).le)
  calc w * _ ≤ w * (Real.exp |r| * (2 / w) * Real.exp |r|) := mul_le_mul_of_nonneg_left h2 hw0.le
    _ = 2 * (Real.exp |r| * Real.exp |r|) := by field_simp
    _ = 2 * Real.exp (2 * |r|) := by rw [← Real.exp_add]; ring_nf

private theorem cps_hop_real : RealSym (hopping l) := by
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, fun x z => ?_⟩
  · have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
    ring
  · simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp

private theorem cps_hop_row (x : Site l) : ∑ z, |(hopping l x z).re| ≤ 4 := by
  have e : ∀ z, |(hopping l x z).re| = ((if z = x + (1, 0) then 1 else 0) +
      (if z = x - (1, 0) then 1 else 0) + (if z = x + (0, 1) then 1 else 0) +
      (if z = x - (0, 1) then 1 else 0) : ℝ) := fun z => by
    have h : (hopping l x z).re = ((if z = x + (1, 0) then 1 else 0) +
      (if z = x - (1, 0) then 1 else 0) + (if z = x + (0, 1) then 1 else 0) +
      (if z = x - (0, 1) then 1 else 0) : ℝ) := by
      simp only [hopping, Matrix.of_apply, Complex.add_re, apply_ite Complex.re, Complex.one_re,
        Complex.zero_re]
    rw [h, abs_of_nonneg]
    have h2 : ∀ q : Prop, ∀ [Decidable q], (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by
      split_ifs <;> norm_num
    have h3 := h2 (z = x + (1, 0))
    have h4 := h2 (z = x - (1, 0))
    have h5 := h2 (z = x + (0, 1))
    have h6 := h2 (z = x - (0, 1))
    linarith
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

private theorem cps_hop_dist {x z : Site l} (hxz : hopping l x z ≠ 0) : torusDist x z ≤ 1 := by
  have hcyc : ∀ a b : ZMod l, cyclicDist a b ≤ (b - a).val := fun a b => min_le_right _ _
  have hval1 : (1 : ZMod l).val ≤ 1 := by
    rcases Nat.lt_or_ge 1 l with h | h
    · have : Fact (1 < l) := ⟨h⟩
      rw [ZMod.val_one]
    · rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
  have hc : ∀ a b : ZMod l, (b = a + 1 ∨ b = a - 1 ∨ b = a) → cyclicDist a b ≤ 1 := by
    intro a b hab
    rcases hab with rfl | rfl | rfl
    · exact (hcyc _ _).trans (by simpa using hval1)
    · have : cyclicDist a (a - 1) ≤ (a - (a - 1)).val := min_le_left _ _
      exact this.trans (by simpa using hval1)
    · exact (hcyc _ _).trans (by simp)
  simp only [hopping, Matrix.of_apply] at hxz
  unfold torusDist
  by_cases h1 : z = x + (1, 0)
  · subst h1
    exact max_le (hc _ _ (Or.inl rfl)) (hc _ _ (Or.inr (Or.inr (by simp))))
  by_cases h2 : z = x - (1, 0)
  · subst h2
    exact max_le (hc _ _ (Or.inr (Or.inl rfl))) (hc _ _ (Or.inr (Or.inr (by simp))))
  by_cases h3 : z = x + (0, 1)
  · subst h3
    exact max_le (hc _ _ (Or.inr (Or.inr (by simp)))) (hc _ _ (Or.inl rfl))
  by_cases h4 : z = x - (0, 1)
  · subst h4
    exact max_le (hc _ _ (Or.inr (Or.inr (by simp)))) (hc _ _ (Or.inr (Or.inl rfl)))
  simp [h1, h2, h3, h4] at hxz

/-- `(1 + u)^b` is 1-Lipschitz on `u ≥ 0` for `0 < b ≤ 1`, and lies between `u^b` and
`u^b + 1`. -/
private theorem cps_shift_pow {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) : |(1 + u) ^ b - (1 + v) ^ b| ≤ |u - v| ∧ 0 ≤ (1 + u) ^ b - u ^ b ∧
      (1 + u) ^ b - u ^ b ≤ 1 := by
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → (1 + t) ^ b - (1 + s) ^ b ≤ t - s ∧
      (1 + s) ^ b ≤ (1 + t) ^ b := fun s t hs hst => by
    have h1 : 0 < 1 + s := by linarith
    have h2 : 1 ≤ (1 + t) / (1 + s) := (one_le_div h1).2 (by linarith)
    have h3 : (1 + t) ^ b = (1 + s) ^ b * ((1 + t) / (1 + s)) ^ b := by
      rw [← Real.mul_rpow h1.le (by linarith), mul_div_cancel₀ _ h1.ne']
    have h4 : ((1 + t) / (1 + s)) ^ b ≤ (1 + t) / (1 + s) := by
      calc _ ≤ ((1 + t) / (1 + s)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hb1
        _ = _ := Real.rpow_one _
    have h5 : (1 + s) ^ b ≤ 1 + s := by
      calc _ ≤ (1 + s) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hb1
        _ = _ := Real.rpow_one _
    refine ⟨?_, Real.rpow_le_rpow h1.le (by linarith) hb.le⟩
    calc (1 + t) ^ b - (1 + s) ^ b = (1 + s) ^ b * (((1 + t) / (1 + s)) ^ b - 1) := by rw [h3]; ring
      _ ≤ (1 + s) * ((1 + t) / (1 + s) - 1) := by
          have h6 : 0 ≤ ((1 + t) / (1 + s)) ^ b - 1 := by
            have := Real.one_le_rpow h2 hb.le
            linarith
          exact mul_le_mul h5 (by linarith) h6 h1.le
      _ = t - s := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total u v with h | h
    · obtain ⟨h1, h2⟩ := key u v hu h
      rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact h1
    · obtain ⟨h1, h2⟩ := key v u hv h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact h1
  · have := Real.rpow_le_rpow hu (by linarith : u ≤ 1 + u) hb.le
    linarith
  · have h1 := Real.rpow_add_le_add_rpow (zero_le_one' ℝ) hu hb.le hb1
    rw [Real.one_rpow] at h1
    linarith

/-- The passive caps at the state before the first join (§14.5, §14.6): at `s₀ = d log 𝔟` with the
length factor `R = 𝔟^d` and the hopping matrix as base, `‖ωe^{rφ}C_ωe^{−rφ}‖ ≤ 3` for every width
`ω ≥ 1`, every rate `|r| ≤ 1/10` and `φ = (F/(ℓ_sR))^b`, once `𝔟 ≥ 𝔟₀`. -/
theorem conjPassiveStart_first (C₀ Ab : ℝ) (hC₀ : 0 ≤ C₀) (hAb : 0 ≤ Ab) :
    ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → ∀ (l : ℕ) [NeZero l] (𝔪 Y E b r w : ℝ)
      (Z : Site l → ℝ) (ν : Site l → ℂ) (F : Site l → ℝ), 1 ≤ 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
      0 < Y → Y ≤ C₀ * (2 + Real.log 𝔪) →
      IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) (dExp * Real.log 𝔟)) ν →
      (∀ x, Y / 2 ≤ (ν x).im) → 0 < b → b ≤ 1 → LipOne F → |r| ≤ 1 / 10 → 1 ≤ w →
      OpLe (w • conjPassiveCol_T
        (realL (clData E (1 / 𝔪) Y (Z, dExp * Real.log 𝔟) ν))
        (conjPassiveCol_phi (clData E (1 / 𝔪) Y (Z, dExp * Real.log 𝔟) ν) b
          (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) F) r w) 3 := by
  have hdE : dExp = 1e-10 := by norm_num [dExp]
  have hd0 : 0 < dExp := by norm_num [dExp]
  obtain ⟨𝔟₀, h𝔟₀, hbig⟩ := conjPassiveCol_large (16 * (C₀ * (2 + Ab * (2 / dExp)))) (dExp / 2)
    (by positivity)
  refine ⟨𝔟₀, h𝔟₀, ?_⟩
  intro 𝔟 h𝔟 l _ 𝔪 Y E b r w Z ν F h𝔪 h𝔪b hY hYC hν hy hb hb1 hF hr hw
  have hb1' : 1 ≤ 𝔟 := h𝔟₀.trans h𝔟
  have hb0 : 0 < 𝔟 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  -- `16Y ≤ 𝔟^d`
  have hYb : 16 * Y ≤ 𝔟 ^ dExp := by
    have h1 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
      rw [← Real.log_rpow hb0]
      exact Real.log_le_log h𝔪0 h𝔪b
    have h2 : Real.log 𝔟 ≤ 2 / dExp * 𝔟 ^ (dExp / 2) := by
      have := Real.log_le_rpow_div hb0.le (by positivity : 0 < dExp / 2)
      refine this.trans (le_of_eq ?_)
      field_simp
    have h3 : 1 ≤ 𝔟 ^ (dExp / 2) := Real.one_le_rpow hb1' (by positivity)
    have h4 := hbig 𝔟 h𝔟
    have h5 : 2 + Real.log 𝔪 ≤ (2 + Ab * (2 / dExp)) * 𝔟 ^ (dExp / 2) := by
      have h6 := h1.trans (mul_le_mul_of_nonneg_left h2 hAb)
      nlinarith
    calc 16 * Y ≤ 16 * (C₀ * ((2 + Ab * (2 / dExp)) * 𝔟 ^ (dExp / 2))) := by
          have := hYC.trans (mul_le_mul_of_nonneg_left h5 hC₀)
          linarith
      _ = 16 * (C₀ * (2 + Ab * (2 / dExp))) * 𝔟 ^ (dExp / 2) := by ring
      _ ≤ 𝔟 ^ (dExp / 2) * 𝔟 ^ (dExp / 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 𝔟 ^ dExp := by
          rw [← Real.rpow_add hb0]
          ring_nf
  set s₀ := dExp * Real.log 𝔟 with hs₀
  set B := 𝔟 ^ dExp with hB
  have hB1 : 1 ≤ B := Real.one_le_rpow hb1' hd0.le
  have hB0 : 0 < B := by linarith
  have hes : Real.exp (-s₀) = B⁻¹ := by
    rw [hs₀, Real.exp_neg, hB, Real.rpow_def_of_pos hb0, mul_comm]
  have hR : capLen 𝔟 s₀ s₀ = B := by
    unfold capLen
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact max_eq_right hB1
  set β := remVar (1 / 𝔪) s₀ with hβ
  have hβe : β = 1 / 𝔪 * B⁻¹ := by rw [hβ, remVar, hes]
  have hβ0 : 0 < β := by rw [hβe]; positivity
  set d := clData E (1 / 𝔪) Y (Z, s₀) ν with hd
  have hrs : RealSym (hopping l) := cps_hop_real
  have hrootd := (conjPassiveDil_root (H0 := hopping l) (ν := fun _ => ν) (q := (Z, s₀))
    hrs (E := E) (Y := Y) (by positivity : 0 < 1 / 𝔪) hY hν).1
  change RootState d at hrootd
  have hsym := (conjPassiveCol_lap d hrootd).1
  -- the scale `h`
  have hh : d.h = Y ^ 3 * β / 𝔪 := by
    change Y ^ 2 * remVar (1 / 𝔪) s₀ / (1 / (1 / 𝔪 * Y)) = _
    rw [← hβ]
    field_simp
  -- the entries of `L` off the diagonal
  have hLe : ∀ x z, x ≠ z → |realL d x z| ≤ 2 / (β * Y) * |(hopping l x z).re| := fun x z hxz => by
    have h1 := cps_realL (H0 := hopping l) hrs (E := E) (Y := Y) (p := (Z, s₀))
      (by positivity : 0 < 1 / 𝔪) hY hν x z
    change realL d x z = _ at h1
    have h2 : (fieldPencil (respHam' (hopping l) Z) E β ν x z).re = (hopping l x z).re := by
      simp [fieldPencil, respHam', hxz]
    rw [h1, h2, ← hβ, abs_div, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h3 : β * Y / 2 ≤ Real.sqrt (β * (ν x).im) * Real.sqrt (β * (ν z).im) := by
      have h4 : ∀ a, Real.sqrt (β * Y / 2) ≤ Real.sqrt (β * (ν a).im) := fun a => by
        refine Real.sqrt_le_sqrt ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hy a) hβ0.le
      calc β * Y / 2 = Real.sqrt (β * Y / 2) * Real.sqrt (β * Y / 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ _ := mul_le_mul (h4 x) (h4 z) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ (β * Y / 2)⁻¹ := inv_anti₀ (by positivity) h3
      _ = _ := by rw [inv_div]
  set φ := conjPassiveCol_phi d b (capLen 𝔟 s₀ s₀) F with hφ
  set u : Site l → ℝ := fun x => F x * Real.sqrt d.h / B with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => div_nonneg (mul_nonneg (hF.1 x) (Real.sqrt_nonneg _)) hB0.le
  have hφu : ∀ x, φ x = u x ^ b := fun x => by rw [hφ, conjPassiveCol_phi, hR]
  set κ := Real.sqrt d.h / B with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- `κ ≤ βY/16·…`: the square of `κ`
  have hκ2 : κ ^ 2 = Y ^ 3 * β / 𝔪 / B ^ 2 := by
    rw [hκ, div_pow, Real.sq_sqrt (by rw [hh]; positivity), hh]
  have hκβ : κ ≤ β * Y / 4 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [hκ2]
    have h1 : 1 / 𝔪 = β * B := by rw [hβe]; field_simp
    calc Y ^ 3 * β / 𝔪 / B ^ 2 = Y ^ 3 * β * (1 / 𝔪) / B ^ 2 := by ring
      _ = Y ^ 2 * β ^ 2 * (Y / B) := by rw [h1]; field_simp
      _ ≤ Y ^ 2 * β ^ 2 * (1 / 16) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hB0]
          linarith
      _ = _ := by ring
  have hβY : β * Y ≤ 1 / 16 := by
    rw [hβe]
    calc 1 / 𝔪 * B⁻¹ * Y = Y / B / 𝔪 := by field_simp
      _ ≤ 1 / 16 / 1 := by
          refine div_le_div₀ (by norm_num) ?_ one_pos h𝔪
          rw [div_le_iff₀ hB0]
          linarith
      _ = _ := by norm_num
  have hmain := conjPassiveStart_regular hsym (φ := φ) (φ' := fun x => (1 + u x) ^ b) (r := r)
    (ε := |r| * κ) (P := 8 / (β * Y)) hw (by positivity) (by nlinarith [abs_nonneg r])
    (fun x z hxz hne => ?_) (fun x => ?_) ?_
    (fun x => by rw [hφu]; exact (cps_shift_pow hb hb1 (hu0 x) (hu0 x)).2.1)
    (fun x => by rw [hφu]; exact (cps_shift_pow hb hb1 (hu0 x) (hu0 x)).2.2)
  · refine conjPassiveCol_opLe_mono hmain (by positivity) ?_
    have h1 : Real.exp (2 * |r|) ≤ Real.exp (1 / 5) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (1 / 5) ≤ 3 / 2 := by
      have h3 := Real.abs_exp_sub_one_le (x := 1 / 5) (by norm_num [abs_of_pos])
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at h3
      linarith [(abs_le.1 h3).2]
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (cps_shift_pow hb hb1 (hu0 x) (hu0 z)).1.trans ?_
    have h1 : hopping l x z ≠ 0 := fun h => by
      have := hLe x z hxz
      rw [h, Complex.zero_re, abs_zero, mul_zero] at this
      exact hne (abs_nonpos_iff.1 this)
    have h2 : (torusDist x z : ℝ) ≤ 1 := by exact_mod_cast cps_hop_dist h1
    have h3 : u x - u z = (F x - F z) * κ := by rw [hu, hκ]; ring
    rw [h3, abs_mul, abs_of_nonneg hκ0]
    exact mul_le_of_le_one_left hκ0 ((hF.2 x z).trans h2)
  · calc ∑ z ∈ Finset.univ.erase x, |realL d x z|
        ≤ ∑ z ∈ Finset.univ.erase x, 2 / (β * Y) * |(hopping l x z).re| :=
          Finset.sum_le_sum fun z hz => hLe x z (Finset.ne_of_mem_erase hz).symm
      _ ≤ ∑ z, 2 / (β * Y) * |(hopping l x z).re| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => by positivity
      _ = 2 / (β * Y) * ∑ z, |(hopping l x z).re| := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 / (β * Y) * 4 := mul_le_mul_of_nonneg_left (cps_hop_row x) (by positivity)
      _ = 8 / (β * Y) := by ring
  · have hβY0 : 0 < β * Y := by positivity
    calc 2 * (|r| * κ) * (8 / (β * Y)) ≤ 2 * (1 / 10 * (β * Y / 4)) * (8 / (β * Y)) := by gcongr
      _ = 2 / 5 := by field_simp; norm_num
      _ ≤ _ := by norm_num

end First

/-! ### The window and the constants -/

section Chain

/-- The window relation of §14.6 between the state at the start of a window and a later state, from
`|ν_x − m/Y| ≤ Δ` of (14.2) [wa:ordinary] at both: `|y_i/y − 1| ≤ 4Δ` and `1/2 ≤ y ≤ 2`. -/
theorem conjPassiveStart_win {l : ℕ} [NeZero l] {di d : RespData l} (hi : RootState di)
    {h Δ : ℝ} {m : ℂ} (hm0 : 0 < m.im) (hβ : d.β = di.β * Real.exp (-h)) (hm : d.m = di.m)
    (hh0 : 0 ≤ h) (hh2 : h ≤ 2) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / 32)
    (hνi : ∀ x, ‖di.ν x - m / (m.im : ℂ)‖ ≤ Δ) (hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) :
    ConjPassiveDil_Win di d h (4 * Δ) ∧ ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := by
  have him : (m / (m.im : ℂ)).im = 1 := by
    rw [Complex.div_ofReal_im, div_self hm0.ne']
  have hy : ∀ (e : RespData l), (∀ x, ‖e.ν x - m / (m.im : ℂ)‖ ≤ Δ) → ∀ x, |e.y x - 1| ≤ Δ :=
    fun e he x => by
      have h1 := (Complex.abs_im_le_norm _).trans (he x)
      rwa [Complex.sub_im, him] at h1
  have h1 := hy di hνi
  have h2 := hy d hν
  refine ⟨⟨hi.1, hi.2.1, fun x => ?_, hβ, hm, hh0, hh2, by linarith, by linarith, fun x => ?_⟩,
    fun x => ?_⟩
  · linarith [(abs_le.1 (h1 x)).1]
  · have h3 := abs_le.1 (h1 x)
    have h4 := abs_le.1 (h2 x)
    have h5 : 0 < d.y x := by linarith
    rw [div_sub_one h5.ne', abs_div, abs_of_pos h5, div_le_iff₀ h5, abs_le]
    constructor <;> nlinarith
  · have h4 := abs_le.1 (h2 x)
    constructor <;> linarith

/-- The rate of the inputs of the passive step (§14.6): `min(a_ac, τδ^b/(2(1 + τ)))/2`. -/
def conjPassiveStart_a₀ (aac τ δ b : ℝ) : ℝ := min aac (τ * δ ^ b / (2 * (1 + τ))) / 2

theorem conjPassiveStart_a₀_pos {aac τ δ b : ℝ} (haac : 0 < aac) (hτ : 0 < τ) (hδ : 0 < δ) :
    0 < conjPassiveStart_a₀ aac τ δ b := by
  have h : 0 < δ ^ b := Real.rpow_pos_of_pos hδ _
  exact half_pos (lt_min haac (by positivity))

/-- The constants of the passive conjugation in the order of §14.6. For `H₀` of (14.14)
[wa:trace], the exponent `b`, the rates and constants of the inputs, and the constants `C`, `A` of
the insertion bound there are, in this order, `L_p`, `L₂ > max(16L₁, 8L_pe^{2H₀})`, `L₃`, a grid
rate `ã` and `a_p ≤ a_ac` with:

* the reset: the frozen bound `8L_pe^{2H₀}` at rate `r` gives `L_p/2` at the rates `θr`,
  `0 ≤ θ ≤ e^{−3b/16}`;
* the insertion bound is at most `(4L_pe^{2H₀})⁻¹` for `ω ≥ L₃`;
* the bounded widths `ω ≤ 8L₃`: `‖ωT_ω‖ ≤ 2` up to the tenfold grid rate;
* for `ω ≥ L₃` the provisional bounds of (14.16) [wa:tworates] and (14.17) [wa:pass4] at the
  frozen exponent, from the inputs at the state, the cap `L₂` at `ω`, and, for `ω > 8𝔟^θ`, the cap
  `L₂` at the tenfold rate at one smaller shift;
* the passive line with the rate `a_p`, from the inputs and the caps `L₂` at the dyadic widths
  `ω > 8L₃`.

None of the constants depends on `𝔟` or on the side. The insertion bound and the last two items
hold for `𝔟 ≥ 𝔟₀`. -/
theorem conjPassiveStart_chain (H₀ b aac L₁ Cp τ δ C A : ℝ) (hH₀ : 0 ≤ H₀) (hb : 0 < b)
    (haac : 0 < aac) (hL₁ : 0 < L₁) (hτ : 0 < τ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ Lp L₂ L₃ ag ap : ℝ, 4 ≤ Lp ∧ 16 * L₁ < L₂ ∧ 8 * Lp * Real.exp (2 * H₀) < L₂ ∧ 1 ≤ L₃ ∧
      0 < ag ∧ ag ≤ 1 / 10 ∧ 10 * ag ≤ aac ∧ 0 < ap ∧ ap ≤ aac ∧ 10 * ap ≤ ag ∧
      (∀ (l : ℕ) [NeZero l] (M : Matrix (Site l) (Site l) ℝ) (φ : Site l → ℝ) (r w θ : ℝ),
        M.IsSymm → 0 < w → 0 ≤ θ → θ ≤ Real.exp (-(3 * b / 16)) →
        OpLe (w • conjPassiveCol_T M φ r w) (8 * Lp * Real.exp (2 * H₀)) →
        OpLe (w • conjPassiveCol_T M φ (θ * r) w) (Lp / 2)) ∧
      (∀ (l : ℕ) [NeZero l] (d : RespData l) (φ : Site l → ℝ) (Z 𝔟 w r : ℝ), 0 < Z →
        ConjPassiveStart_Base d φ (conjPassiveStart_a₀ aac τ δ b / Real.exp 1 * Z) 𝔟
          (2 * max 1 Cp) (2 * max 1 L₁) 4 2 →
        1 ≤ w → w ≤ 8 * L₃ → |r| ≤ 10 * ag * Z → OpLe (w • conjPassiveCol_T (realL d) φ r w) 2) ∧
      ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 →
        (∀ ω ε : ℝ, L₃ ≤ ω → ε ≤ 𝔟 ^ (-(dExp / 12)) →
          C * (1 / Real.sqrt ω + (1 + Real.log (2 * 𝔟 ^ A)) * Real.sqrt ε) ≤
            1 / (4 * Lp * Real.exp (2 * H₀))) ∧
        (∀ (l : ℕ) [NeZero l] (d : RespData l) (φ : Site l → ℝ) (Z r v : ℝ), 0 < Z →
          ConjPassiveStart_Base d φ (conjPassiveStart_a₀ aac τ δ b / Real.exp 1 * Z) 𝔟
            (2 * max 1 Cp) (2 * max 1 L₁) 4 2 →
          |r| ≤ ag * Z → 0 ≤ v → L₃ ≤ passiveWidth d.β v →
          (∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
            conjPassiveCol_T (realL d) φ (σ * r) (passiveWidth d.β v)) L₂) →
          (passiveWidth d.β v ≤ 8 * 𝔟 ^ (1e-16 : ℝ) ∨ ∃ v' : ℝ, 0 ≤ v' ∧ v' ≤ v ∧
            𝔟 ^ (1e-16 : ℝ) / 2 ≤ passiveWidth d.β v' ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
              OpLe (passiveWidth d.β v' •
                conjPassiveCol_T (realL d) φ (σ * (10 * r)) (passiveWidth d.β v')) L₂) →
          ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
            ConjPassiveDil_Caps d φ (σ * r) v L₂ (1 / 4) (2 * 𝔟 ^ (-(dExp / 10 ^ 8)))) ∧
        ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d → ∀ (Fam : Set (Site l → ℝ))
          (𝔪 ζ R Cp4 P vlo vhi : ℝ), 0 < ζ → 2 ≤ Cp4 →
          (∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassiveCol_phi d b R F)
            (conjPassiveStart_a₀ aac τ δ b * ζ ^ b) 𝔟 (2 * max 1 Cp) (2 * max 1 L₁) 4 2) →
          vlo ≤ d.β / 2 → 0 ≤ P → 2 * P + 2 ≤ 1 + vhi / d.β →
          (∀ F ∈ Fam, ∀ r : ℝ, |r| ≤ ag * ζ ^ b →
            OpLe (Wz (conjPassiveCol_phi d b R F) (r : ℂ) * d.C⁻¹ *
              Wz (conjPassiveCol_phi d b R F) (-(r : ℂ))) P) →
          (∀ v ∈ dyadGrid vlo vhi, 8 * L₃ < passiveWidth d.β v → ∀ F ∈ Fam, ∀ σ : ℝ,
            σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
              conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F)
                (σ * (passRate 𝔟 ag (passiveWidth d.β v) * ζ ^ b)) (passiveWidth d.β v)) L₂) →
          PassConjLine d Fam 𝔪 𝔟 ap ζ b R Cp4 L₂ := by
  obtain ⟨L₀, hL₀1, hres⟩ := conjPassiveStart_reset H₀ b hH₀ hb
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = max L₀ 4 := ⟨_, rfl⟩
  have hLp3 : 4 ≤ Lp := by rw [hLp]; exact le_max_right _ _
  have hLp0 : 0 < Lp := by linarith
  have he2 : 0 < Real.exp (2 * H₀) := Real.exp_pos _
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : ℝ, L₂ = 16 * L₁ + 8 * Lp * Real.exp (2 * H₀) + 2 := ⟨_, rfl⟩
  have h8 : 0 < 8 * Lp * Real.exp (2 * H₀) := by positivity
  have hL₂2 : 2 ≤ L₂ := by rw [hL₂]; linarith
  have hL2 : (1 : ℝ) ≤ 2 * max 1 L₁ := by linarith [le_max_left 1 L₁]
  have hCp2 : (1 : ℝ) ≤ 2 * max 1 Cp := by linarith [le_max_left 1 Cp]
  obtain ⟨t₀, c, 𝔟₁, ht₀, hc, hc10, h𝔟₁, hgate⟩ :=
    conjPassiveStart_gate (2 * max 1 L₁) L₂ (2 * max 1 Cp) (by linarith) hL₂2 hCp2
  obtain ⟨L₃', 𝔟₂, hL₃', h𝔟₂, hbud⟩ := conjPassiveDil_budget C A
    (1 / (4 * Lp * Real.exp (2 * H₀))) hC (by positivity)
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : ℝ, L₃ = max L₃' t₀ := ⟨_, rfl⟩
  have hL₃1 : 1 ≤ L₃ := by rw [hL₃]; exact hL₃'.trans (le_max_left _ _)
  obtain ⟨c', hc', hc'1, hnear⟩ := conjPassiveStart_bounded (2 * max 1 L₁) (8 * L₃) (by linarith)
  obtain ⟨c₁, c₂, 𝔟₃, hc₁, hc₁1, hc₂, hc₂1, h𝔟₃, hline⟩ := conjPassiveStart_line (2 * max 1 L₁) L₂
    (2 * max 1 Cp) (8 * L₃) (by linarith) hL₂2 hCp2 (by linarith)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = conjPassiveStart_a₀ aac τ δ b := ⟨_, rfl⟩
  have ha₀0 : 0 < a₀ := by rw [ha₀]; exact conjPassiveStart_a₀_pos haac hτ hδ
  have ha₀a : a₀ ≤ aac := by
    rw [ha₀, conjPassiveStart_a₀]
    linarith [min_le_left aac (τ * δ ^ b / (2 * (1 + τ)))]
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min c (min (c' / 10) (c₁ / 10)) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact lt_min hc (lt_min (by positivity) (by positivity))
  have hc₀1 : c₀ ≤ c := by rw [hc₀]; exact min_le_left _ _
  have hc₀2 : c₀ ≤ c' / 10 := by
    rw [hc₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc₀3 : c₀ ≤ c₁ / 10 := by
    rw [hc₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ag, hag'⟩ : ∃ ag : ℝ, ag = min (c₀ * (a₀ / Real.exp 1)) (1 / 10) := ⟨_, rfl⟩
  have hag : ag ≤ c₀ * (a₀ / Real.exp 1) := by rw [hag']; exact min_le_left _ _
  have ha₀e : 0 < a₀ / Real.exp 1 := by positivity
  have ha₀e1 : a₀ / Real.exp 1 ≤ a₀ := div_le_self ha₀0.le he1
  have hag0 : 0 < ag := by rw [hag']; exact lt_min (by positivity) (by norm_num)
  have hag1 : 10 * ag ≤ c₁ * a₀ := by
    calc 10 * ag ≤ 10 * (c₁ / 10 * a₀) := by
          refine mul_le_mul_of_nonneg_left (hag.trans ?_) (by norm_num)
          gcongr
      _ = _ := by ring
  have hag2 : 10 * ag ≤ aac := by
    refine hag1.trans (le_trans ?_ ha₀a)
    exact mul_le_of_le_one_left ha₀0.le hc₁1
  have hap : 10 * (c₂ * ag / 10) ≤ ag := by
    have := mul_le_of_le_one_left hag0.le hc₂1
    linarith
  refine ⟨Lp, L₂, L₃, ag, c₂ * ag / 10, hLp3, by rw [hL₂]; linarith, by rw [hL₂]; linarith, hL₃1,
    hag0, by rw [hag']; exact min_le_right _ _, hag2, by positivity, by linarith, hap,
    (hres Lp (by rw [hLp]; exact le_max_left _ _)).2,
    ?_, max 𝔟₁ (max 𝔟₂ 𝔟₃), h𝔟₁.trans (le_max_left _ _), ?_⟩
  · intro l _ d φ Z 𝔟 w r hZ hbase hw hw8 hr
    rw [← ha₀] at hbase
    refine hnear l d φ _ 𝔟 _ 4 2 (by positivity) (by linarith) hbase w r hw hw8 (hr.trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hZ.le
    calc 10 * ag ≤ 10 * (c' / 10 * (a₀ / Real.exp 1)) := by
          refine mul_le_mul_of_nonneg_left (hag.trans ?_) (by norm_num)
          gcongr
      _ = _ := by ring
  · intro 𝔟 h𝔟
    have h1 : 𝔟₁ ≤ 𝔟 := (le_max_left _ _).trans h𝔟
    have h2 : 𝔟₂ ≤ 𝔟 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔟)
    have h3 : 𝔟₃ ≤ 𝔟 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔟)
    refine ⟨fun ω ε hω hε => hbud ω ε 𝔟 ((le_max_left _ _).trans (by rw [← hL₃]; exact hω)) h2 hε,
      ?_, ?_⟩
    · intro l _ d φ Z r v hZ hbase hr hv hω hcap hfar
      rw [← ha₀] at hbase
      refine hgate 𝔟 h1 l d φ _ r v (by positivity) hbase (hr.trans ?_) hv
        ((le_max_right _ _).trans (by rw [← hL₃]; exact hω)) hcap hfar
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hag.trans (mul_le_mul_of_nonneg_right hc₀1 ha₀e.le)) hZ.le
    · intro l _ d hd Fam 𝔪 ζ R Cp4 P vlo vhi hζ hCp4 hbase hvlo hP hvhi hinv hgrid
      rw [← ha₀] at hbase
      exact hline 𝔟 h3 l d hd Fam 𝔪 ζ b R a₀ ag Cp4 P vlo vhi hζ ha₀0 hag0 (by linarith) hCp4 hbase
        hvlo hP hvhi hinv hgrid

end Chain

end Anderson2D.Stage
