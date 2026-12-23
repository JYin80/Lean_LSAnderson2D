module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.ConjPassiveStage

/-!
# Passive conjugation along a stage

The step unit of the second part of §14.6 of Proposition 8 [wa:prop], (14.16) [wa:tworates],
(14.17) [wa:pass4] and the passive conjugation.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-- L3-c2, §14.6 second part, (14.16) [wa:tworates], (14.17) [wa:pass4], over a frame:
`∃ L₂ > 16L₁`, then `a_p`, after `τ, b, δ, a_ac, L₁`; the passive conjugation cap `L₂` at the two
rates of `passRate` at every width, for a ramp start `ζ₋` small against the join rate, §14.7. -/
def L3c2StmtF' (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∀ τ b δ aac L₁ : ℝ, 0 < τ → 0 < b → b < 1 → 0 < δ → 0 < aac → 0 < L₁ →
  ∃ L₂ ap : ℝ, 16 * L₁ < L₂ ∧ 0 < ap ∧ ap ≤ aac ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ → t6.aac = aac → t6.L₁ = L₁ →
    t6.L₂ = L₂ → t6.ap = ap →
  t6.ζm ^ t6.bS < t6.τ / 2 →
    t6.ζm ^ t6.bS * max (t6.δR ^ t6.bS) (max t6.aac t6.ap) < t6.aEnd * kwExp / (6400 * Ab) →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => PassConjLine d Fam c.𝔪 c.𝔟 t6.ap
      (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂)
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => PassConjLine d Fam c.𝔪 c.𝔟 t6.ap
      (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂)

open Filter

section Aux

variable {l : ℕ} [NeZero l]

/-- `M ≤ 𝔟` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem cpa_big (Ab M : ℝ) (hAb : 1 ≤ Ab) (hM : 0 < M) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → M ≤ 𝔟 := by
  filter_upwards [eventually_ge_atTop (M ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  exact (Real.rpow_le_rpow_iff hM.le h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (h𝔪.trans h𝔪𝔟)

/-- `2^{x log 𝔪} = 𝔪^{x log 2}`. -/
private theorem cpa_two_pow (x 𝔪 : ℝ) (h𝔪 : 0 < 𝔪) :
    (2 : ℝ) ^ (x * Real.log 𝔪) = 𝔪 ^ (x * Real.log 2) := by
  rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos h𝔪]
  congr 1
  ring

/-- The dyadic exponents of §14.6 for large `𝔪`: `e₀ = −⌈128 log 𝔪⌉` lies below every `β` of the
process, `e₁ = ⌈8 log 𝔪⌉` above the bound of the comparison of resolvents, both of size
`O(log 𝔪)`, and `2^{e₁} ≤ 𝔪⁸`. -/
private theorem cpa_exps (c₀ C₀ Lp : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hLp : 0 < Lp) :
    ∀ᶠ 𝔪 : ℝ in atTop, 1 ≤ Real.log 𝔪 ∧
      ((2 : ℝ) ^ ⌈128 * Real.log 𝔪⌉₊)⁻¹ ≤ c₀ ^ 2 * 𝔪 ^ (-(61 : ℝ)) / 2 ∧
      (⌈128 * Real.log 𝔪⌉₊ : ℝ) ≤ 129 * Real.log 𝔪 ∧ (⌈8 * Real.log 𝔪⌉₊ : ℝ) ≤ 129 * Real.log 𝔪 ∧
      (2 : ℝ) ^ ⌈8 * Real.log 𝔪⌉₊ ≤ 𝔪 ^ 8 ∧
      ∀ Y : ℝ, 0 ≤ Y → Y ≤ C₀ * (2 + Real.log 𝔪) →
        32 * Lp * Y * (1 + 2 * (C₀ + 2 * Y)) ≤ (2 : ℝ) ^ (⌈8 * Real.log 𝔪⌉₊ + 1) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hYm : ∀ᶠ 𝔪 : ℝ in atTop, C₀ * (2 + Real.log 𝔪) ≤ 𝔪 := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * C₀) by positivity))
    filter_upwards [h1, eventually_ge_atTop (4 * C₀), eventually_ge_atTop 1] with 𝔪 h1 h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 hC₀.le
    have h5 : C₀ * (1 / (2 * C₀) * 𝔪) = 𝔪 / 2 := by field_simp
    linarith
  filter_upwards [hYm, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (2 / c₀ ^ 2),
    eventually_ge_atTop (1 + 2 * C₀), eventually_ge_atTop (80 * Lp), eventually_ge_atTop 2]
    with 𝔪 hY𝔪 he h2c h1C hLp𝔪 h𝔪2
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hlog1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    exact he
  have hlog0 : 0 ≤ Real.log 𝔪 := by linarith
  have hpow : ∀ x : ℝ, 0 ≤ x → 𝔪 ^ (x * Real.log 2) ≤ (2 : ℝ) ^ ⌈x * Real.log 𝔪⌉₊ ∧
      (2 : ℝ) ^ ⌈x * Real.log 𝔪⌉₊ ≤ 2 * 𝔪 ^ (x * Real.log 2) := by
    intro x hx
    have hx0 : 0 ≤ x * Real.log 𝔪 := mul_nonneg hx hlog0
    rw [← cpa_two_pow x 𝔪 h𝔪0, ← Real.rpow_natCast]
    constructor
    · exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
    · calc (2 : ℝ) ^ (⌈x * Real.log 𝔪⌉₊ : ℝ) ≤ 2 ^ (x * Real.log 𝔪 + 1) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one hx0).le
        _ = 2 * 2 ^ (x * Real.log 𝔪) := by rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
  obtain ⟨h128, -⟩ := hpow 128 (by norm_num)
  obtain ⟨h8lo, h8hi⟩ := hpow 8 (by norm_num)
  have hnat : ∀ k : ℕ, 𝔪 ^ (k : ℝ) = 𝔪 ^ k := fun k => Real.rpow_natCast 𝔪 k
  refine ⟨hlog1, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝔪 ^ (88 : ℝ) ≤ 𝔪 ^ (128 * Real.log 2) :=
      Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    have h2 : 2 / c₀ ^ 2 * 𝔪 ^ (61 : ℝ) ≤ 𝔪 ^ (88 : ℝ) := by
      have h3 : 𝔪 ^ (88 : ℝ) = 𝔪 ^ (27 : ℝ) * 𝔪 ^ (61 : ℝ) := by
        rw [← Real.rpow_add h𝔪0]
        norm_num
      have h4 : 𝔪 ≤ 𝔪 ^ (27 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 : ℝ) ≤ 27 by norm_num)
        rwa [Real.rpow_one] at this
      rw [h3]
      exact mul_le_mul_of_nonneg_right (h2c.trans h4) (by positivity)
    have h5 : 0 < 2 / c₀ ^ 2 * 𝔪 ^ (61 : ℝ) := by positivity
    refine (inv_anti₀ h5 (h2.trans (h1.trans h128))).trans (le_of_eq ?_)
    rw [Real.rpow_neg h𝔪0.le]
    field_simp
  · have := Nat.ceil_lt_add_one (show 0 ≤ 128 * Real.log 𝔪 by positivity)
    linarith
  · have := Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.log 𝔪 by positivity)
    linarith
  · refine h8hi.trans ?_
    have h1 : 𝔪 ^ (8 * Real.log 2) ≤ 𝔪 ^ ((6 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num; linarith)
    rw [hnat] at h1
    have h3 : 2 * 𝔪 ^ 6 ≤ 𝔪 ^ 8 := by
      have e : 𝔪 ^ 8 = 𝔪 ^ 2 * 𝔪 ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  · intro Y hY0 hY
    have hYm' : Y ≤ 𝔪 := hY.trans hY𝔪
    have h1 : 𝔪 ^ ((5 : ℕ) : ℝ) ≤ 𝔪 ^ (8 * Real.log 2) :=
      Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num; linarith)
    rw [hnat] at h1
    have h3 : 32 * Lp * Y * (1 + 2 * (C₀ + 2 * Y)) ≤ 160 * Lp * 𝔪 ^ 2 := by
      have h4 : 1 + 2 * (C₀ + 2 * Y) ≤ 5 * 𝔪 := by linarith
      have h5 : 32 * Lp * Y ≤ 32 * Lp * 𝔪 := by gcongr
      calc _ ≤ 32 * Lp * 𝔪 * (5 * 𝔪) := mul_le_mul h5 h4 (by positivity) (by positivity)
        _ = 160 * Lp * 𝔪 ^ 2 := by ring
    have h6 : 160 * Lp * 𝔪 ^ 2 ≤ 2 * 𝔪 ^ 5 := by
      have h7 : 80 * Lp ≤ 𝔪 ^ 3 := hLp𝔪.trans (le_self_pow₀ h𝔪1 (by norm_num))
      calc 160 * Lp * 𝔪 ^ 2 = 2 * (80 * Lp) * 𝔪 ^ 2 := by ring
        _ ≤ 2 * 𝔪 ^ 3 * 𝔪 ^ 2 := by gcongr
        _ = 2 * 𝔪 ^ 5 := by ring
    rw [pow_succ]
    linarith

/-- The ramp of §14.7 lies between `ζ₋` and `1` after its start. -/
private theorem cpa_ramp {ζm sF s : ℝ} (hζ : 0 < ζm) (hζ1 : ζm ≤ 1) (h : sF ≤ s) :
    ζm ≤ zetaRamp ζm sF s ∧ zetaRamp ζm sF s ≤ 1 :=
  ⟨le_min hζ1 (le_mul_of_one_le_right hζ.le (Real.one_le_exp (by linarith))), min_le_left _ _⟩

/-- A sign has absolute value one. -/
private theorem cpa_sign {σ : ℝ} (h : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases h with rfl | rfl <;> simp

/-- The grid rate of §14.6 is positive and at most `ã`. -/
private theorem cpa_passRate (𝔟 ag w : ℝ) (hag : 0 < ag) :
    0 < passRate 𝔟 ag w ∧ passRate 𝔟 ag w ≤ ag := by
  unfold passRate
  constructor <;> split_ifs <;> linarith

/-- Two states with the same `β` and `𝔪` have the same exponent, rates and widths. -/
private theorem cpa_same {n : ℕ} {g : GridNodes n} {d d' : RespData l} (hβ : d'.β = d.β)
    (hm : d'.m = d.m) (𝔟 b ag ζ : ℝ) (t : ℕ) (F : Site l → ℝ) (v : ℝ) :
    conjPassivePath_phi 𝔟 b g d' t F = conjPassivePath_phi 𝔟 b g d t F ∧
      conjPassivePath_rate 𝔟 ag b ζ d' v = conjPassivePath_rate 𝔟 ag b ζ d v ∧
      passiveWidth d'.β v = passiveWidth d.β v := by
  refine ⟨?_, ?_, by rw [hβ]⟩
  · unfold conjPassivePath_phi conjPassiveCol_phi RespData.h
    rw [hβ, hm]
  · simp only [conjPassivePath_rate, hβ]

/-- The field after a join stays within the factor `1 ± 1/4` of the field before it, so
`1/2 ≤ y ≤ 2` after the join (Proposition 9 [co:jump]). -/
private theorem cpa_jump_y {d : RespData l} {M : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (h : JumpOk d M t) (ht : t ≤ 1 / 4) (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) (x : Site l) :
    1 / 2 ≤ (jumpState d M t).y x ∧ (jumpState d M t).y x ≤ 2 := by
  have hv := h.exists.choose_spec.1 x
  have e : (jumpState d M t).y x = d.y x + d.y x * (h.exists.choose x).im := by
    simp [jumpState, h, RespData.y, Complex.mul_im]
  have h1 := (Complex.abs_im_le_norm (h.exists.choose x)).trans hv
  rw [abs_le] at h1
  rw [e]
  obtain ⟨h2, h3⟩ := hy x
  constructor <;> nlinarith [h1.1, h1.2]

/-- The passive line of §14.6 at a state: the provisional bound of `conjPassiveStart_chain`, with
the bound `P` of `conjPassiveStage_inv` and the caps `L₂` at every dyadic shift from `2^{e₀}` on. -/
private theorem cpa_line {n : ℕ} {g : GridNodes n} {t : ℕ} {𝔟 b a₀ ag ap Cq Lq L₂ L₃ 𝔪 C ζ : ℝ}
    {e₀ : ℤ} (Fam : Finset (Site l → ℝ))
    (hline : ∀ (d : RespData l), RootState d → ∀ (Fam : Set (Site l → ℝ))
      (𝔪 ζ R Cp4 P vlo vhi : ℝ), 0 < ζ → 2 ≤ Cp4 →
      (∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassiveCol_phi d b R F) (a₀ * ζ ^ b) 𝔟 Cq Lq 4 2) →
      vlo ≤ d.β / 2 → 0 ≤ P → 2 * P + 2 ≤ 1 + vhi / d.β →
      (∀ F ∈ Fam, ∀ r : ℝ, |r| ≤ ag * ζ ^ b →
        OpLe (Wz (conjPassiveCol_phi d b R F) (r : ℂ) * d.C⁻¹ *
          Wz (conjPassiveCol_phi d b R F) (-(r : ℂ))) P) →
      (∀ v ∈ dyadGrid vlo vhi, 8 * L₃ < passiveWidth d.β v → ∀ F ∈ Fam, ∀ σ : ℝ,
        σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
          conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F)
            (σ * (passRate 𝔟 ag (passiveWidth d.β v) * ζ ^ b)) (passiveWidth d.β v)) L₂) →
      PassConjLine d Fam 𝔪 𝔟 ap ζ b R Cp4 L₂)
    (hFam : ∀ F ∈ Fam, LipOne F) (hb : 0 < b) (hb1 : b ≤ 1) (hag : 0 < ag) (hC : 2 ≤ C)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (d : RespData l) (hd : RootState d)
    (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2)
    (hbase : ∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassivePath_phi 𝔟 b g d t F) (a₀ * ζ ^ b) 𝔟
      Cq Lq 4 2)
    (he₀ : (2 : ℝ) ^ e₀ ≤ d.β / 2)
    (hcaps : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d t F)
      (conjPassivePath_rate 𝔟 ag b ζ d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) L₂) :
    PassConjLine d (↑Fam) 𝔪 𝔟 ap ζ b (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g t)) C L₂ := by
  have hR : 1 ≤ capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g t) := le_max_left _ _
  obtain ⟨P, hP0, hP⟩ := conjPassiveStage_inv d hd (A := ag) hR hb hb1 hy
  have hZ1 : ζ ^ b ≤ 1 := Real.rpow_le_one hζ.le hζ1 hb.le
  have hβ : 0 < d.β := hd.1
  refine hline d hd (↑Fam) 𝔪 ζ _ C P ((2 : ℝ) ^ e₀) ((2 * P + 1) * d.β) hζ hC
    (fun F hF => hbase F hF) he₀ hP0 ?_ ?_ ?_
  · rw [mul_div_assoc, div_self hβ.ne']
    linarith
  · intro F hF r hr
    exact hP F (hFam F hF) r (hr.trans (mul_le_of_le_one_right hag.le hZ1))
  · rintro v ⟨e, rfl, hlo, -⟩ _ F hF σ hσ
    exact hcaps F hF e ((zpow_le_zpow_iff_right₀ one_lt_two).1 hlo) σ hσ

/-- The inputs of the step at the next node of a stage (§14.6): from the bundle at a node, the
mesh step to a close state and the passage to the moving exponent. -/
private theorem cpa_baseNext {n : ℕ} {g : GridNodes n} {d₀ d : RespData l} {i t : ℕ}
    {ζm sF 𝔟 b a Cp L η : ℝ} (hd : RootState d) (hζ : 0 < ζm) (h𝔟 : 0 ≤ 𝔟) (hb : 0 < b)
    (hit : i ≤ t) (hh0 : 0 ≤ d₀.h) (hh : d.h = d₀.h * Real.exp (-(gridTime g t - gridTime g i)))
    (ha : 0 ≤ a) (hL : 0 < L) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (100 * max 1 L))
    (hn : ConjPassiveStart_Near d₀ d η) {F : Site l → ℝ} (hF : ∀ x, 0 ≤ F x)
    (h : ConjPassiveStart_Base d₀ (conjPassivePath_phi 𝔟 b g d₀ i F)
      (a * zetaRamp ζm sF (gridTime g i) ^ b) 𝔟 Cp L 2 1) :
    ConjPassiveStart_Base d (conjPassivePath_phi 𝔟 b g d t F)
      (a * zetaRamp ζm sF (gridTime g t) ^ b) 𝔟 (2 * max 1 Cp) (2 * max 1 L) 4 2 :=
  conjPassiveStart_moving (s₀ := dExp * Real.log 𝔟) hζ h𝔟 hb (stb_time_mono g hit) hh0 hh ha
    (by positivity) hF
    (conjPassiveStart_mesh hd hη0 (le_max_left _ _) hη h𝔟 (by positivity) hn
      (conjPassiveStart_mono h𝔟 hL.le h le_rfl (le_max_right 1 Cp) (le_max_right 1 L) le_rfl
        le_rfl))

end Aux

section Process

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- The last join of a node of stage `J` is `J`. -/
private theorem cpa_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ} (hi : k J ≤ i)
    (hi' : i < k (J + 1)) : lastJoin k i = J := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- Before the first join the last join is `0` by convention. -/
private theorem cpa_lastJoin_zero {k : ℕ → ℕ} (hk : StrictMono k) : lastJoin k (k 0 - 1) = 0 := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_zero_iff]
  intro j hj hj' h
  have := hk hj
  omega

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stopped bundle at a node `i ≥ k₀` gives the node condition of the tests with bounded
draws: a failed root search has `ν = 0`, against `‖ν − m/Y‖ ≤ Δ < 1` of (14.2) [wa:ordinary]. -/
private theorem cpa_stop (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    {d₀ : RespData l} {cr Λ A B CP C Δ Cp : ℝ} (hΔ : Δ ≤ 1 / 4) (hd₀ : d₀ = clData E (1 / 𝔪) m.im
      (0, 0) (fun _ => m)) (hcr : cr = d₀.β / d₀.m) (hΛ : Λ = Real.log 𝔪)
    (hord : Ordinary (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) d₀ cr (gridTime g i) m 𝔟 Λ A B CP C Δ)
    (hP : PassiveDiagLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) Cp) :
    passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i := by
  subst hd₀ hcr hΛ
  have hm : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).m = 1 / (1 / 𝔪 * m.im) := by
    unfold stageDataE
    split_ifs <;> rfl
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => hP w (by exact_mod_cast hw) x⟩
  cases hr : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i with
  | some ν => rfl
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

end Process

/-- The exponent and the rate of the conjugation depend on the scale and the width only. -/
private theorem cpa_idx_congr {l : ℕ} [NeZero l] {n : ℕ} {d d' : RespData l} (hh : d.h = d'.h)
    (hβ : d.β = d'.β) (𝔟 ag b σ ζ v : ℝ) (g : GridNodes n) (t : ℕ) (F : Site l → ℝ) :
    (conjPassivePath_phi 𝔟 b g d t F, σ * conjPassivePath_rate 𝔟 ag b ζ d v, v) =
      (conjPassivePath_phi 𝔟 b g d' t F, σ * conjPassivePath_rate 𝔟 ag b ζ d' v, v) := by
  have h : conjPassivePath_phi 𝔟 b g d t F = conjPassivePath_phi 𝔟 b g d' t F := by
    funext x
    simp only [conjPassivePath_phi, conjPassiveCol_phi, hh]
  simp only [conjPassivePath_rate, h, hβ]

set_option maxHeartbeats 1000000 in -- the stage induction of §14.6 is one declaration
/-- Proposition 8 [wa:prop], §14.6, second part: over every frame with the record
`UnitFrame.OK`, the passive conjugation bounds hold along a stage. -/
theorem conjPassive_holds : FrameGen L3c2StmtF' := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -⟩ := hU
  intro t2 ht2 Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 τ b δ aac L₁ hτ hb hb1 hδ haac hL₁
  obtain ⟨hB31, hDS, haρ, hCF, -⟩ := h5
  have hB₀ : 0 ≤ B₀ := by linarith
  set Cp : ℝ := max 1 t2.Cpass with hCpd
  have hCp1 : 1 ≤ Cp := le_max_left _ _
  obtain ⟨H₀, Cg, hH₀, hCg, hprobF⟩ := conjPassiveProb_prob c₀ C₀ Ab B₀ Cp hc₀ hC₀ hAb hB₀ hCp1
  obtain ⟨Lp, L₂, L₃, ag, ap, hLp4, hL₂16, hL₂8, hL₃1, hag0, hag1, hag10, hap0, hapac, -,
    hreset, hbdd, 𝔟c, h𝔟c, hchain⟩ :=
    conjPassiveStart_chain H₀ b aac L₁ t2.Cpass τ δ Cg 1 hH₀.le hb haac hL₁ hτ hδ hCg
  refine ⟨L₂, ap, hL₂16, hap0, hapac, ?_⟩
  rintro t6 ht6 rfl rfl rfl rfl rfl rfl rfl - hP2
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨2, 1, two_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC : 2 ≤ C := h8.2.2.1
  have hC' : 0 < t8.C := show 0 < C by linarith
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hζm : 0 < t6.ζm := ht6.2.2.2.2.2.2.2.1
  have hζm1 : t6.ζm ≤ 1 := ht6.2.2.2.2.2.2.2.2.1
  have haE : 0 < t6.aEnd := ht6.1.trans ht6.2.1
  have hL₀3 : 3 ≤ L₀ := by
    have h1 : 2000 * Real.log 16 ≤ t6.L₀s := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith
  have hb1' : t6.bS ≤ 1 := hb1.le
  set a₀ := conjPassiveStart_a₀ t6.aac t6.τ t6.δR t6.bS with ha₀d
  have ha₀ : 0 < a₀ := conjPassiveStart_a₀_pos haac hτ hδ
  have ha₀ac : a₀ ≤ t6.aac := by
    have h1 := min_le_left t6.aac (t6.τ * t6.δR ^ t6.bS / (2 * (1 + t6.τ)))
    rw [ha₀d, conjPassiveStart_a₀]
    linarith
  have hexp1 : 1 ≤ Real.exp (2 * H₀) := Real.one_le_exp (by linarith)
  have hLpe : Lp ≤ Lp * Real.exp (2 * H₀) := le_mul_of_one_le_right (by linarith) hexp1
  have hL₂0 : 0 < t6.L₂ := by linarith
  set δt : ℝ := 1 / (64 * t6.L₂) with hδtd
  set δ₀ : ℝ := δt / 4 with hδ₀d
  have hδt0 : 0 < δt := by positivity
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδt8 : δt ≤ 1 / 8 := by
    rw [hδtd, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ₀1 : δ₀ ≤ 1 / 32 := by rw [hδ₀d]; linarith
  have hL₂δ : t6.L₂ * δt ≤ 1 / 8 := by
    rw [hδtd, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδL : 5 * Lp * Real.exp (2 * H₀) * δt ≤ 1 / 8 := by
    rw [hδtd, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδLp : 64 * Lp * δ₀ ≤ 1 := by
    have h1 : 16 * Lp * δt ≤ 1 := by
      rw [hδtd, mul_one_div, div_le_one (by positivity)]
      linarith
    rw [hδ₀d]
    linarith
  set ηs : ℝ := min (δ₀ / 2) (1 / (100 * max 1 t6.L₁)) with hηsd
  have hηs0 : 0 < ηs := lt_min (by positivity) (by positivity)
  have hηsδ : ηs ≤ δ₀ / 2 := min_le_left _ _
  have hηsL : ηs ≤ 1 / (100 * max 1 t6.L₁) := min_le_right _ _
  have hηs1 : ηs ≤ 1 := hηsδ.trans (by linarith)
  set CI : ℝ := (B₀ + 1) * CF + 2 with hCId
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC' (δ₀ / 2) (by positivity) Ab
  obtain ⟨Ag₁, hstepF⟩ :=
    conjPassiveStage_step c₀ C₀ Ab B₀ Cp aρ ηs hc₀ hC₀ hAb hB₀ hCp1 haρ hηs0 hηs1
  obtain ⟨Ag₂, hprobE⟩ := hprobF Lp t6.L₂ L₃ (by linarith) (by linarith)
    ⟨𝔟c, fun 𝔟 h => (hchain 𝔟 h).1⟩ L₀ (DS + 1) CI hL₀3 (by linarith) (by positivity)
  obtain ⟨𝔟f, -, hfirst⟩ := conjPassiveStart_first C₀ Ab hC₀.le (by linarith)
  obtain ⟨𝔟j, -, hjoinB⟩ := conjPassiveStart_join
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hstepF.and (hprobE.and
    ((conjPassiveTail_prob B₀ DS).and ((conjPassiveProb_card B₀ CF 129 hCF.le).and
    ((cpa_exps c₀ C₀ Lp hc₀ hC₀ (by linarith)).and
    ((cpa_big Ab (max 2 (max 𝔟c (max 𝔟f 𝔟j))) hAb (lt_max_of_lt_left two_pos)).and
    ((conjPassiveStage_small Ab 1e-16 (1 / (2 * L₃)) (by linarith) (by norm_num)
      (by positivity)).and
    ((conjPassiveStage_small Ab (bcExp - 50 * kwExp) (1 / 4) (by linarith)
      (by norm_num [bcExp, kwExp]) (by norm_num)).and
    ((eventually_ge_atTop 𝔪B).and ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and
      (eventually_ge_atTop (10 : ℝ)))))))))))))
  refine ⟨max Ag₁ (max Ag₂ 1), 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hstep, hprob, htail, hcard, ⟨hlog1, he₀b, hN₀, hN₁, h2N₁, he₁b⟩, hbig, hthr, htS, h1, h2,
    h3, h𝔪10⟩ := h𝔪₀ 𝔪 h𝔪
  have hAg1 : Ag₁ ≤ max Ag₁ (max Ag₂ 1) := le_max_left _ _
  have hAg2 : Ag₂ ≤ max Ag₁ (max Ag₂ 1) := (le_max_left _ _).trans (le_max_right _ _)
  have hAg3 : (1 : ℝ) ≤ max Ag₁ (max Ag₂ 1) := (le_max_right _ _).trans (le_max_right _ _)
  set Ag := max Ag₁ (max Ag₂ 1) with hAgd
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, -, hmesh, hdiv⟩ := hB B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟M := hbig 𝔟 h𝔟0 h𝔪𝔟
  have h𝔟2' : 2 ≤ 𝔟 := (le_max_left _ _).trans h𝔟M
  have h𝔟c' : 𝔟c ≤ 𝔟 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔟M
  have h𝔟f' : 𝔟f ≤ 𝔟 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h𝔟M
  have h𝔟j' : 𝔟j ≤ 𝔟 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h𝔟M
  have h𝔟1 : (1 : ℝ) < 𝔟 := by linarith
  have hthr' : 2 * L₃ ≤ 𝔟 ^ (1e-16 : ℝ) := by
    have h := hthr 𝔟 h𝔟0 h𝔪𝔟
    rw [Real.rpow_neg h𝔟0.le, one_div] at h
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos h𝔟0 _) (by positivity)).1 h
  have htS' : tStar 𝔟 ≤ 1 / 4 := htS 𝔟 h𝔟0 h𝔪𝔟
  have hξ1 : 𝔟 ^ (-bjExp) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [bjExp])
  have hξ0 : 0 ≤ 𝔟 ^ (-bjExp) := Real.rpow_nonneg h𝔟0.le _
  have hk : StrictMono k := hdiv.1
  have hkN : k N ≤ n := hdiv.2.1
  have hts : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have hmono : ∀ {p q : ℕ}, p ≤ q → gridTime g p ≤ gridTime g q := fun h => stb_time_mono g h
  have hrr : ∀ s, zetaRamp t6.ζm s s = t6.ζm := fun s => by
    rw [zetaRamp, sub_self, zero_div, Real.exp_zero, mul_one, min_eq_right hζm1]
  have hl1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
  have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 := hl1.trans (le_self_pow₀ (h𝔪1.trans hl1) two_ne_zero)
  have hmesh10 : g.mesh ≤ 1 / 10 := by
    calc g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
      _ ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hAg3)
      _ ≤ 1 / 10 := by
          rw [Real.rpow_neg_one, one_div]
          exact inv_anti₀ (by norm_num) (by linarith)
  have hrem : ∀ s, s ≤ 60 * Real.log 𝔪 → 𝔪 ^ (-(61 : ℝ)) ≤ remVar (1 / 𝔪) s := fun s hs => by
    have h6 : Real.exp (-(60 * Real.log 𝔪)) = 𝔪 ^ (-(60 : ℝ)) := by
      rw [Real.rpow_def_of_pos h𝔪0]
      congr 1
      ring
    have h7 : 𝔪 ^ (-(61 : ℝ)) = 1 / 𝔪 * 𝔪 ^ (-(60 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]
      norm_num
    rw [h7, remVar, ← h6]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hs)) (by positivity)
  set N₀ : ℕ := ⌈128 * Real.log 𝔪⌉₊ with hN₀d
  set N₁ : ℕ := ⌈8 * Real.log 𝔪⌉₊ with hN₁d
  set e₀ : ℤ := -(N₀ : ℤ) with he₀d
  set e₁ : ℤ := (N₁ : ℤ) with he₁d
  have hbeta : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs) (t : ℕ),
      gridTime g t ≤ 60 * Real.log 𝔪 →
      (2 : ℝ) ^ e₀ ≤ (conjPassivePath_state H0 E 𝔪 m g ω t).β / 2 := by
    intro H0 ω t ht
    change (2 : ℝ) ^ e₀ ≤ m.im ^ 2 * remVar (1 / 𝔪) (gridTime g t) / 2
    rw [he₀d, _root_.zpow_neg, zpow_natCast]
    refine he₀b.trans ?_
    have h4 : c₀ ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ hc₀.le hYlo 2
    have h5 : c₀ ^ 2 * 𝔪 ^ (-(61 : ℝ)) ≤ m.im ^ 2 * remVar (1 / 𝔪) (gridTime g t) :=
      mul_le_mul h4 (hrem _ ht) (by positivity) (by positivity)
    linarith
  obtain ⟨Idx, hIdx⟩ : ∃ Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ), Idx = fun u =>
      conjPassiveProb_idx Fam e₀ e₁
        (fun F => conjPassivePath_phi 𝔟 t6.bS g
          (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E (1 / 𝔪) m.im
            (0, gridTime g u)) u F)
        (fun v => {(conjPassivePath_rate 𝔟 ag t6.bS
            (zetaRamp t6.ζm (gridTime g (k (lastJoin k u))) (gridTime g u))
            (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E (1 / 𝔪) m.im
              (0, gridTime g u)) v),
          -(conjPassivePath_rate 𝔟 ag t6.bS
            (zetaRamp t6.ζm (gridTime g (k (lastJoin k u))) (gridTime g u))
            (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E (1 / 𝔪) m.im
              (0, gridTime g u)) v)}) :=
    ⟨_, rfl⟩
  have hIdxcard : ∀ i, ((Idx i).card : ℝ) ≤ 𝔪 ^ CI := fun i => by
    rw [hIdx]
    refine hcard l hlB Fam e₀ e₁ _ _ hFam.2.2 ?_ ?_ fun v => ?_
    · rw [he₀d]
      push_cast
      linarith
    · rw [he₁d]
      push_cast
      linarith
    · exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]; norm_num)
  have hIdxshift : ∀ i, ∀ p ∈ Idx i, 0 ≤ p.2.2 ∧ p.2.2 ≤ (l : ℝ) ^ 8 := fun i p hp => by
    rw [hIdx] at hp
    obtain ⟨F, -, e, -, he, r, -, rfl⟩ := conjPassiveProb_mem_idx.1 hp
    refine ⟨by positivity, ?_⟩
    have h4 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ e₁ := zpow_le_zpow_right₀ one_le_two he
    rw [he₁d, zpow_natCast] at h4
    exact h4.trans (h2N₁.trans (pow_le_pow_left₀ h𝔪0.le hl1 8))
  refine ⟨fun ℰ j => conjPassiveProb_tests E 𝔪 𝔟 m Cp Lp t6.L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δt
    g k Idx ℰ j ∩ conjPassiveTail_incr (l := l) (Ωs := Ωs) 𝔪 g k j, ?_, ?_⟩
  · exact htail l hlB n Ωs P g N k _ _ hk hkN (fun ℰ j ω hω => hω.1)
      (hprob 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs P g E ρ 2 Cc Ag δt N k Idx hAg2 hmesh
        hdiv hδt0.le hδt8 hL₂δ hIdxcard hIdxshift)
  intro ℰ hℰ A B hAB c d₀ c₀' ω j hj _ hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  set Δ : ℝ := U.delta t8 𝔟 m.im with hΔd
  have hΔ4 : Δ ≤ 1 / 4 := hΔ.trans (by linarith)
  have hH : ∀ J, RealSym (stageBaseE m.im ℰ ω J) := fun J =>
    passDiagTests_base_realSym m.im ℰ hs ω J
  -- what the bundle gives at a node of a stage
  have hnodeAt : ∀ J, J ≤ j → ∀ t, k J ≤ t → t < k (J + 1) →
      ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k t))) (gridTime g (k (lastJoin k t)))
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω t) (gridTime g t) →
      let D := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω t = D t ∧
        (gridX g (1 / 𝔪) t ω, gridTime g t) ∈ rootDomain' (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) ∧
        ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp (D t) ∧
        stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J (t + 1) = D (t + 1) ∧
        (gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1)) ∈
          rootDomain' (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) ∧
        ConjPassiveStart_Near (D t) (D (t + 1)) ηs ∧
        (∀ x, ‖(D t).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2) ∧
        (∀ x, ‖(D (t + 1)).ν x - m / (m.im : ℂ)‖ ≤ δ₀) ∧
        ∀ F ∈ Fam, ConjPassiveStart_Base (D t) (conjPassivePath_phi 𝔟 t6.bS g (D t) t F)
          (a₀ * zetaRamp t6.ζm (gridTime g (k J)) (gridTime g t) ^ t6.bS) 𝔟 t2.Cpass t6.L₁ 2 1 := by
    intro J hJ t ht1 ht2 hbd D
    rw [cpa_lastJoin hk ht1 ht2] at hbd
    obtain ⟨hord, -, -, hpass, -, -, hrow, hact, -⟩ := hbd
    have hJN : J < N := lt_of_le_of_lt hJ hj
    have hk1 : k (J + 1) ≤ k N := hk.monotone hJN
    have hstop := cpa_stop E 𝔪 𝔟 ρ m g ℰ k ω ((hk.monotone (Nat.zero_le J)).trans ht1) hY hΔ4 rfl
      rfl rfl hord fun w hw x => (hpass w hw x).trans (le_max_right 1 t2.Cpass)
    have htn : t < n := lt_of_lt_of_le ht2 (hk1.trans hkN)
    have ht60 : gridTime g (t + 1) ≤ 60 * Real.log 𝔪 := by
      rw [← hdiv.2.2.2.1]
      exact hmono (by omega : t + 1 ≤ k N)
    obtain ⟨e1, hdom, hN, e2, hdom', hnear, hfield⟩ := hstep 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo
      hYhi hre n Ωs g E t2.CP C Δ Ag ℰ k hk hs hΔ4 hAg1 hmesh ω J t ht1 ht2 htn ht60 hstop
      ((hT J hJ).1.1 t ht1 ht2 htn)
    have e3 : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω t = D t :=
      (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω J t ht1 ht2).symm.trans e1
    have hf : ∀ x, ‖(D t).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 := fun x => by
      have h4 := hord.1 x
      rw [e3] at h4
      exact h4.trans hΔ
    rw [e3] at hrow hact hpass
    refine ⟨e3, hdom, hN, e2, hdom', hnear, hf, fun x => (hfield x).trans (by linarith [hf x]),
      fun F hF => ?_⟩
    exact conjPassiveStart_base _ (conjPassivePath_root (hH (J + 1)) h𝔪0 hY hdom) hδ
      (lt_min one_pos (mul_pos hζm (Real.exp_pos _))) hb hb1' hτ
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hrow hact hpass (Finset.mem_coe.2 hF)
      (hFam.1 F hF)
  set SC : ℕ → Prop := fun J => ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
    ConjPassivePath_Cap (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J))
      (conjPassivePath_phi 𝔟 t6.bS g (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) (k J) F)
      (conjPassivePath_rate 𝔟 ag t6.bS t6.ζm (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) ((2 : ℝ) ^ e))
      ((2 : ℝ) ^ e) Lp with hSCd
  -- one stage
  have hrun : ∀ J, J ≤ j → ∀ i, k J < i → i ≤ k (J + 1) →
      (∀ t, k J ≤ t → t < i → ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k t))) (gridTime g (k (lastJoin k t)))
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω t) (gridTime g t)) → SC J →
      let D := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω
      stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J i = D i ∧ RootState (D i) ∧
        (∀ x, 1 / 2 ≤ (D i).y x ∧ (D i).y x ≤ 2) ∧ (2 : ℝ) ^ e₀ ≤ (D i).β / 2 ∧
        (∀ F ∈ Fam, ConjPassiveStart_Base (D i) (conjPassivePath_phi 𝔟 t6.bS g (D i) i F)
          (a₀ * zetaRamp t6.ζm (gridTime g (k J)) (gridTime g i) ^ t6.bS) 𝔟
          (2 * max 1 t2.Cpass) (2 * max 1 t6.L₁) 4 2) ∧
        (∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → ConjPassivePath_Cap (D i)
          (conjPassivePath_phi 𝔟 t6.bS g (D i) i F) (conjPassivePath_rate 𝔟 ag t6.bS
            (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g i)) (D i) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
          t6.L₂) ∧
        (i = k (J + 1) → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → ConjPassivePath_Cap (D i)
          (conjPassivePath_phi 𝔟 t6.bS g (D i) i F) (conjPassivePath_rate 𝔟 ag t6.bS
            (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g i)) (D i) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
          (Lp / 2)) := by
    intro J hJ i hJi hiJ hprov hSJ D
    have hJN : J < N := lt_of_le_of_lt hJ hj
    have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    have hk1 : k (J + 1) ≤ k N := hk.monotone hJN
    have htop : ∀ t, t ≤ k (J + 1) → gridTime g t ≤ 60 * Real.log 𝔪 := fun t ht => by
      rw [← hdiv.2.2.2.1]
      exact hmono (ht.trans hk1)
    have hfacts := fun t (ht1 : k J ≤ t) (ht2 : t < i) =>
      hnodeAt J hJ t ht1 (lt_of_lt_of_le ht2 hiJ) (hprov t ht1 ht2)
    have hpt : ∀ t, k J ≤ t → t ≤ i → ConjPassivePath_Pt (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 𝔟 m g
        ω Fam t6.ζm t6.bS a₀ (2 * max 1 t2.Cpass) (2 * max 1 t6.L₁) δ₀ (gridTime g (k J)) t := by
      intro t ht1 ht2
      rcases ht2.lt_or_eq with ht2 | rfl
      · obtain ⟨-, hdom, -, -, -, -, hf, -, hbase⟩ := hfacts t ht1 ht2
        exact ⟨hdom, fun x => (hf x).trans (by linarith), fun F hF =>
          conjPassiveStart_mono h𝔟0.le hL₁.le (hbase F hF) le_rfl
            (by linarith [le_max_right 1 t2.Cpass]) (by linarith [le_max_right 1 t6.L₁])
            (by norm_num) (by norm_num)⟩
      · obtain ⟨-, -, -, -, hdom', hnear, -, hf', hbase⟩ := hfacts (t - 1) (by omega) (by omega)
        have et : t - 1 + 1 = t := by omega
        rw [et] at hdom' hnear hf'
        refine ⟨hdom', hf', fun F hF => ?_⟩
        obtain ⟨-, -, hh0, -, -, hh, -⟩ := conjPassivePath_beta (stageBaseE m.im ℰ ω (J + 1)) E 𝔪
          m g ω (Nat.sub_le t 1) h𝔪0 hY
        exact cpa_baseNext (conjPassivePath_root (hH (J + 1)) h𝔪0 hY hdom') hζm h𝔟0.le hb
          (Nat.sub_le t 1) hh0.le hh ha₀.le hL₁ hηs0.le hηsL hnear (hFam.1 F hF).1 (hbase F hF)
    have hnode : ∀ t, k J ≤ t → t < i → ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp (D t) :=
      fun t ht1 ht2 => (hfacts t ht1 ht2).2.2.1
    have hlenJ := hdiv.2.2.2.2 J hJN
    obtain ⟨-, hw0, hwq, hwin⟩ := conjPassiveProb_windows g k J hL₀3 hJJ (hk1.trans hkN) hlenJ.1
      hlenJ.2 hmesh10
    have hidx : ∀ a < conjPassiveProb_count g k J, ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
        ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let u := conjPassiveProb_win g k J a
        let d := D u
        (conjPassivePath_phi 𝔟 t6.bS g d u F, σ * conjPassivePath_rate 𝔟 ag t6.bS
          (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e), (2 : ℝ) ^ e) ∈
          Idx u := by
      intro a ha F hF e he he' σ hσ u d
      have hu := hwin a ha
      have hlj : lastJoin k u = J := cpa_lastJoin hk hu.1 (lt_of_lt_of_le hu.2.1 hu.2.2.1)
      rw [hIdx]
      refine conjPassiveProb_mem_idx.2 ⟨F, hF, e, he, he', σ * conjPassivePath_rate 𝔟 ag t6.bS
        (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g u))
        (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E (1 / 𝔪) m.im (0, gridTime g u))
        ((2 : ℝ) ^ e), ?_, cpa_idx_congr (Eq.trans
          (b := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g u) / (1 / (1 / 𝔪 * m.im))) rfl rfl)
        (Eq.trans (b := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g u)) rfl rfl) _ _ _ _ _ _ _ _ _⟩
      simp only [hlj, Finset.mem_insert, Finset.mem_singleton]
      rcases hσ with rfl | rfl
      · left
        ring
      · right
        ring
    have he₁J : ∀ e : ℤ, e₁ < e → 1 + 2 * (‖m‖ + m.im) ≤ (2 : ℝ) ^ e / (32 * Lp * m.im) := by
      intro e he
      have h4 : (2 : ℝ) ^ (N₁ + 1) ≤ (2 : ℝ) ^ e := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ one_le_two (by rw [he₁d] at he; push_cast; omega)
      have h5 : ‖m‖ ≤ C₀ + m.im := by
        have h6 := Complex.norm_le_abs_re_add_abs_im m
        rw [abs_of_pos hY] at h6
        linarith
      have h6 := he₁b m.im hY.le hYhi
      have h7 : (1 + 2 * (‖m‖ + m.im)) * (32 * Lp * m.im) ≤
          32 * Lp * m.im * (1 + 2 * (C₀ + 2 * m.im)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨e0, -, -, -, -, -, -, -, -⟩ := hfacts (k J) le_rfl hJi
    have hstart : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
        let d := D (k J)
        ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 t6.bS g d (k J) F)
          (conjPassivePath_rate 𝔟 ag t6.bS (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g (k J)))
            d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp := by
      intro F hF e he d
      rw [hrr]
      have h4 := hSJ F hF e he
      rw [e0] at h4
      exact h4
    have hConst : ConjPassivePath_Const (l := l) H₀ t6.bS a₀ (2 * max 1 t2.Cpass)
        (2 * max 1 t6.L₁) Lp t6.L₂ L₃ ag 𝔟 :=
      ⟨hLp4, hL₂8.le, hH₀.le, hL₃1, hag0, ha₀, by positivity, hthr',
        fun M φ r w θ => hreset l M φ r w θ, fun d φ Z w r => hbdd l d φ Z 𝔟 w r,
        (hchain 𝔟 h𝔟c').2.1 l⟩
    obtain ⟨hcapsI, hend⟩ := conjPassivePath_stage hConst h𝔪1 hY h𝔟0 hb hb1' hζm hδ₀0.le hδ₀1
      (by rw [hδ₀d]; linarith) hδt8 hδL hδLp hs hFam.1 (hT J hJ).1 (hT J hJ).2 hw0 hwq hwin
      hJi.le hiJ (by linarith [hlenJ.1]) hpt hnode
      (fun t _ ht2 => hbeta _ ω t (htop t (ht2.trans hiJ))) he₁J hidx hstart
    have hpti := hpt i hJi.le le_rfl
    obtain ⟨-, -, -, e2, -, -, -, -, -⟩ := hfacts (i - 1) (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega] at e2
    exact ⟨e2, conjPassivePath_root (hH (J + 1)) h𝔪0 hY hpti.1,
      fun x => conjPassiveStage_y hY (by linarith) hpti.2.1 x, hbeta _ ω i (htop i hiJ),
      hpti.2.2, hcapsI i hJi.le le_rfl, hend⟩
  -- the states at a join
  have hjoinSt : ∀ J ≤ j + 1,
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2) →
      RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J) ∧
        (∀ x, 1 / 2 ≤ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).y x) ∧
        RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) ∧
        (∀ x, 1 / 2 ≤ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)).y x ∧
          (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)).y x ≤ 2) ∧
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)).m = (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).m ∧
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)).β = (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).β := by
    intro J hJ hν
    obtain ⟨hroot, hy, hst⟩ := conjActiveStart_states E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY h𝔟1 J
      fun x => (hν x).trans (by linarith)
    have hJok := (hJn J hJ).1
    obtain ⟨hroot', hjs, hm', hβ'⟩ := hst hJok
    refine ⟨hroot, hy, hroot', fun x => ?_, hm', hβ'⟩
    rw [hjs]
    refine cpa_jump_y hJok htS' (fun x => ?_) x
    have h4 := abs_le.1 (rowNode_y hY hν x)
    constructor <;> linarith [h4.1, h4.2]
  -- the caps across a join
  have hjoinCaps : ∀ J ≤ j + 1,
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2) →
      (∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        OpLe (passiveWidth (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).β ((2 : ℝ) ^ e) •
          conjPassiveCol_T (realL (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J))
            (conjPassivePath_phi 𝔟 t6.bS g (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J) (k J) F)
            (σ * conjPassivePath_rate 𝔟 ag t6.bS t6.ζm (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
              ((2 : ℝ) ^ e))
            (passiveWidth (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).β ((2 : ℝ) ^ e))) (Lp - 1)) →
      SC J := by
    intro J hJ hν hcap F hF e he σ hσ
    obtain ⟨hroot, -, hroot', -, hm', hβ'⟩ := hjoinSt J hJ hν
    obtain ⟨-, -, -, hJW⟩ := hJn J hJ
    obtain ⟨e1, e2, e3⟩ := cpa_same (g := g) hβ' hm' 𝔟 t6.bS ag t6.ζm (k J) F ((2 : ℝ) ^ e)
    rw [e1, e2, e3]
    have hβ0 : 0 < (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).β := hroot.1
    have hw1 : 1 ≤ passiveWidth (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).β ((2 : ℝ) ^ e) := by
      unfold passiveWidth
      have : 0 < (2 : ℝ) ^ e / (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).β := by positivity
      linarith
    obtain ⟨hp0, hp1⟩ := cpa_passRate 𝔟 ag
      (passiveWidth (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).β ((2 : ℝ) ^ e)) hag0
    have hZ : 0 ≤ t6.ζm ^ t6.bS := Real.rpow_nonneg hζm.le _
    have hr : |σ * conjPassivePath_rate 𝔟 ag t6.bS t6.ζm (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
        ((2 : ℝ) ^ e)| ≤ t6.aac * t6.ζm ^ t6.bS := by
      rw [abs_mul, cpa_sign hσ, one_mul, conjPassivePath_rate,
        abs_of_nonneg (mul_nonneg hp0.le hZ)]
      exact mul_le_mul_of_nonneg_right (by linarith) hZ
    have hW := (hJW _ (abs_nonneg _) (conjPassiveStart_rate hζm hAb haE hP2 hr)).2
    have h4 := conjPassiveStart_join_cap hroot hroot' hξ0 (by linarith) hW (hFam.1 F hF) hw1
      (hcap F hF e he σ hσ)
    exact conjPassiveCol_opLe_mono h4 (by linarith) (by linarith)
  -- the caps at the stage starts
  have hS : ∀ J ≤ j + 1,
      (∀ i', k 0 ≤ i' → i' < k J → ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      (∀ j' ≤ J, ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k (k j' - 1))))
        (gridTime g (k (lastJoin k (k j' - 1)))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j')
        (gridTime g (k j'))) → SC J := by
    intro J
    induction J with
    | zero =>
      intro hJ _ hpre
      have hbd := hpre 0 le_rfl
      have hν : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 :=
        fun x => (hbd.1.1 x).trans hΔ
      obtain ⟨hroot, hy, -⟩ := hjoinSt 0 hJ hν
      refine hjoinCaps 0 hJ hν fun F hF e he σ hσ => ?_
      have hbase0 : stageBaseE m.im ℰ ω 0 = hopping l := by simp [stageBaseE]
      have e0 : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 = baseData (hopping l) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k 0) ω, dExp * Real.log 𝔟)
          ((stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).getD 0) := by
        simp only [stagePreE, stagePreOfE, hbase0, hts]
      set ν0 := (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).getD 0 with hν0d
      rw [e0] at hroot hy ⊢
      have hν0r := passDiagData_posRoot hY _ _ hroot
      have hβ0 : 0 < (baseData (hopping l) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k 0) ω, dExp * Real.log 𝔟) ν0).β := hroot.1
      obtain ⟨hp0, hp1⟩ := cpa_passRate 𝔟 ag (passiveWidth (baseData (hopping l) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k 0) ω, dExp * Real.log 𝔟) ν0).β ((2 : ℝ) ^ e)) hag0
      have hZ : 0 ≤ t6.ζm ^ t6.bS := Real.rpow_nonneg hζm.le _
      have hZ1 : t6.ζm ^ t6.bS ≤ 1 := Real.rpow_le_one hζm.le hζm1 hb.le
      have hr : |σ * conjPassivePath_rate 𝔟 ag t6.bS t6.ζm (baseData (hopping l) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k 0) ω, dExp * Real.log 𝔟) ν0) ((2 : ℝ) ^ e)| ≤ 1 / 10 := by
        rw [abs_mul, cpa_sign hσ, one_mul, conjPassivePath_rate,
          abs_of_nonneg (mul_nonneg hp0.le hZ)]
        nlinarith
      have hw1 : 1 ≤ passiveWidth (baseData (hopping l) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k 0) ω, dExp * Real.log 𝔟) ν0).β ((2 : ℝ) ^ e) := by
        unfold passiveWidth
        have : 0 < (2 : ℝ) ^ e / (baseData (hopping l) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k 0) ω, dExp * Real.log 𝔟) ν0).β := by positivity
        linarith
      have h4 := hfirst 𝔟 h𝔟f' l 𝔪 m.im E t6.bS _ _ (gridX g (1 / 𝔪) (k 0) ω) ν0 F h𝔪1 h𝔪𝔟 hY hYhi
        hν0r (fun x => by
          have h5 := (hy x)
          change 1 / 2 ≤ (ν0 x / (m.im : ℂ)).im at h5
          rw [Complex.div_ofReal_im, le_div_iff₀ hY] at h5
          linarith) hb hb1' (hFam.1 F hF) hr hw1
      change OpLe (_ • conjPassiveCol_T _ (conjPassiveCol_phi _ t6.bS
        (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k 0))) F) _ _) (Lp - 1)
      rw [hts]
      exact conjPassiveCol_opLe_mono h4 (by norm_num) (by linarith)
    | succ J ih =>
      intro hJ hpr hpre
      have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
      have hSJ := ih (by omega) (fun i' h9 h10 => hpr i' h9 (by omega))
        fun j' hj' => hpre j' (by omega)
      obtain ⟨e1, -, -, -, -, -, hend⟩ := hrun J (by omega) (k (J + 1)) hJJ le_rfl
        (fun t ht1 ht2 => hpr t ((hk.monotone (Nat.zero_le J)).trans ht1) ht2) hSJ
      rw [stageRunDataE_eq_pre] at e1
      have hbd := hpre (J + 1) le_rfl
      have hν : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1)).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 :=
        fun x => (hbd.1.1 x).trans hΔ
      obtain ⟨hroot, -⟩ := hjoinSt (J + 1) hJ hν
      refine hjoinCaps (J + 1) hJ hν fun F hF e he σ hσ => ?_
      have h4 := hend rfl F hF e he σ hσ
      rw [← e1] at h4
      set ζJ := zetaRamp t6.ζm (gridTime g (k J)) (gridTime g (k (J + 1))) with hζJd
      have hζJ : t6.ζm ≤ ζJ := (cpa_ramp hζm hζm1 (hmono hJJ.le)).1
      have hζJ0 : 0 < ζJ ^ t6.bS := Real.rpow_pos_of_pos (hζm.trans_le hζJ) _
      have hθ1 : t6.ζm ^ t6.bS / ζJ ^ t6.bS ≤ 1 :=
        (div_le_one hζJ0).2 (Real.rpow_le_rpow hζm.le hζJ hb.le)
      have e2 : σ * conjPassivePath_rate 𝔟 ag t6.bS t6.ζm (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1))
          ((2 : ℝ) ^ e) = (t6.ζm ^ t6.bS / ζJ ^ t6.bS) * (σ * conjPassivePath_rate 𝔟 ag t6.bS ζJ
            (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1)) ((2 : ℝ) ^ e)) := by
        unfold conjPassivePath_rate
        field_simp
      rw [e2]
      have hw0 : 0 < passiveWidth (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1)).β ((2 : ℝ) ^ e) := by
        unfold passiveWidth
        have := hroot.1
        positivity
      exact conjPassiveCol_opLe_mono (conjPassiveStart_rate_le (conjPassiveCol_lap _ hroot).1 hw0
        (by positivity) hθ1 (by linarith) h4) (by linarith) (by linarith)
  -- the inputs of the step after a join
  have hjoinBase : ∀ J ≤ j + 1, ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k (k J - 1))))
        (gridTime g (k (lastJoin k (k J - 1)))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
        (gridTime g (k J)) →
      ∀ F ∈ Fam, ConjPassiveStart_Base (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J))
        (conjPassivePath_phi 𝔟 t6.bS g (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) (k J) F)
        (a₀ * t6.ζm ^ t6.bS) 𝔟 (2 * max 1 t2.Cpass) (2 * max 1 t6.L₁) 4 2 := by
    intro J hJ hbd F hF
    have hsF : gridTime g (k (lastJoin k (k J - 1))) ≤ gridTime g (k J) := by
      rcases J with _ | J
      · rw [cpa_lastJoin_zero hk]
      · have h4 : k J < k (J + 1) := hk (Nat.lt_succ_self J)
        rw [cpa_lastJoin hk (show k J ≤ k (J + 1) - 1 by omega) (by omega)]
        exact hmono h4.le
    obtain ⟨hord, -, -, hpass, -, -, hrow, hact, -⟩ := hbd
    have hν : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 :=
      fun x => (hord.1 x).trans hΔ
    obtain ⟨hroot, hy, hroot', -, hm', hβ'⟩ := hjoinSt J hJ hν
    obtain ⟨-, hJA, hJP, hJW⟩ := hJn J hJ
    obtain ⟨hζp, -⟩ := cpa_ramp (sF := gridTime g (k (lastJoin k (k J - 1)))) hζm hζm1 hsF
    have hbase := conjPassiveStart_base _ hroot hδ (hζm.trans_le hζp) hb hb1' hτ
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hrow hact hpass (Finset.mem_coe.2 hF)
      (hFam.1 F hF)
    have hbase2 := conjPassiveStart_mono h𝔟0.le hL₁.le hbase
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hζm.le hζp hb.le) ha₀.le)
      (le_max_right 1 t2.Cpass) (le_max_right 1 t6.L₁) le_rfl le_rfl
    have hs0 : s₀ ≤ gridTime g (k J) := by
      change dExp * Real.log 𝔟 ≤ _
      rw [← hts]
      exact hmono (hk.monotone (Nat.zero_le J))
    obtain ⟨hA1, hA2, -, hA4⟩ := hAB.2.1 _ hs0
    have hK : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).m = 𝔪 / m.im := by
      rw [(conjActiveStart_pre_data E 𝔪 𝔟 ρ m g ℰ k ω J).1]
      field_simp
    have hjn := hjoinB 𝔟 h𝔟j' l (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) (A (gridTime g (k J))) t6.bS
      (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k J))) (a₀ * t6.ζm ^ t6.bS) (max 1 t2.Cpass)
      (max 1 t6.L₁) F hroot' hβ' hm' hy hb hb1' (lt_of_lt_of_le one_pos (le_max_left _ _))
      (le_max_left _ _) (le_max_left _ _) ((Real.rpow_nonneg h𝔟0.le _).trans hA1)
      (hA2.trans (hA4.trans (le_of_eq (by rw [hK])))) hJA hJP
      (fun q hq0 hq => (hJW q hq0 (conjPassiveStart_rate hζm hAb haE hP2
        (hq.trans (mul_le_mul_of_nonneg_right ha₀ac (Real.rpow_nonneg hζm.le _))))).2)
      (hFam.1 F hF) hbase2
    obtain ⟨e1, -, -⟩ := cpa_same (g := g) hβ' hm' 𝔟 t6.bS ag t6.ζm (k J) F 0
    rw [e1]
    exact hjn
  refine ⟨fun i hi0 hij hprov hpre => ?_, fun j' hj'1 hj'j hprov hpre => ?_⟩
  · change PassConjLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (↑Fam) 𝔪 𝔟 t6.ap
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k i))) (gridTime g i)) t6.bS
      (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) C t6.L₂
    obtain ⟨J, hJi, hiJ⟩ := passDiagCompare_stageIdx k hk hi0
    have hJj : J ≤ j + 1 := hk.le_iff_le.1 (hJi.trans hij)
    rw [cpa_lastJoin hk hJi hiJ]
    have hSJ := hS J hJj (fun i' h9 h10 => hprov i' h9 (by omega))
      fun j' hj' => hpre j' ((hk.monotone hj').trans hJi)
    rcases hJi.eq_or_lt with h9 | h9
    · subst h9
      rw [hrr]
      have hbd := hpre J le_rfl
      have hν : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 :=
        fun x => (hbd.1.1 x).trans hΔ
      obtain ⟨-, -, hroot', hy', -, hβ'⟩ := hjoinSt J hJj hν
      have hJN : k J ≤ k N := hk.monotone (by omega)
      refine cpa_line Fam ((hchain 𝔟 h𝔟c').2.2 l) hFam.1 hb hb1' hag0 hC hζm hζm1 _ hroot' hy'
        (hjoinBase J hJj hbd) ?_ fun F hF e he σ hσ =>
          conjPassiveCol_opLe_mono (hSJ F hF e he σ hσ) (by linarith) (by linarith)
      rw [hβ', (conjActiveStart_pre_data E 𝔪 𝔟 ρ m g ℰ k ω J).2]
      exact hbeta (stageBaseE m.im ℰ ω (J + 1)) ω (k J) (by rw [← hdiv.2.2.2.1]; exact hmono hJN)
    · have hJj' : J ≤ j := by
        by_contra h
        have : J = j + 1 := by omega
        subst this
        omega
      obtain ⟨e1, hroot, hy, hβ, hbase, hcaps, -⟩ := hrun J hJj' i h9 hiJ.le
        (fun t ht1 ht2 => hprov t ((hk.monotone (Nat.zero_le J)).trans ht1) ht2) hSJ
      rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω J i hJi hiJ] at e1
      rw [e1]
      obtain ⟨hζ, hζ1⟩ := cpa_ramp hζm hζm1 (hmono hJi)
      exact cpa_line Fam ((hchain 𝔟 h𝔟c').2.2 l) hFam.1 hb hb1' hag0 hC (hζm.trans_le hζ) hζ1 _
        hroot hy hbase hβ hcaps
  · change PassConjLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j') (↑Fam) 𝔪 𝔟 t6.ap
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k (k j' - 1)))) (gridTime g (k j'))) t6.bS
      (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j'))) C t6.L₂
    obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
    have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    rw [cpa_lastJoin hk (show k J ≤ k (J + 1) - 1 by omega) (by omega)]
    have hSJ := hS J (by omega) (fun i' h9 h10 => hprov i' h9 (by omega))
      fun j'' hj'' => hpre j'' (by omega)
    obtain ⟨e1, hroot, hy, hβ, hbase, hcaps, -⟩ := hrun J (by omega) (k (J + 1)) hJJ le_rfl
      (fun t ht1 ht2 => hprov t ((hk.monotone (Nat.zero_le J)).trans ht1) ht2) hSJ
    rw [stageRunDataE_eq_pre] at e1
    rw [e1]
    obtain ⟨hζ, hζ1⟩ := cpa_ramp hζm hζm1 (hmono hJJ.le)
    exact cpa_line Fam ((hchain 𝔟 h𝔟c').2.2 l) hFam.1 hb hb1' hag0 hC (hζm.trans_le hζ) hζ1 _
      hroot hy hbase hβ hcaps

end Anderson2D.Stage
