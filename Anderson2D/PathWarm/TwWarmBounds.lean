module

public import Anderson2D.PathWarm.TwWarmStmt

/-!
# The bounds of the transition path from the lines of the units

The bounds (20.2) [tw:bounds] and `TwGood` of Proposition 16 [tw:warm] at a state of time
`s ≥ s₀ = d log 𝔟`, from (14.2) [wa:ordinary] with the caps (20.1) [tw:caps] and the spatial lines
(14.3) [wa:spatial].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- `A(s)²(1 + C_P𝔟^a) ≤ 𝔪^{.461}` for `s ≥ s₀` and large `𝔪`, with `A` of (20.1) [tw:caps]. -/
theorem twWarmBounds_mix (CP : ℝ) (hCP : 0 ≤ CP) : ∃ 𝔪₀ : ℝ, 2 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 s₀ s : ℝ,
    𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → s₀ ≤ s →
    twA 𝔪 𝔟 s₀ s ^ 2 + CP * 𝔟 ^ aExp * twA 𝔪 𝔟 s₀ s ^ 2 ≤ 𝔪 ^ (0.461 : ℝ) := by
  have ha : aExp = 1 / 3200000000 := by norm_num [aExp]
  refine ⟨max 2 ((4 * (1 + CP)) ^ 2000), le_max_left _ _, fun 𝔪 𝔟 s₀ s h𝔪 h𝔟 h2 hs => ?_⟩
  have h𝔪2 : 2 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hx : ∀ p q : ℝ, 𝔪 ^ (p + q) = 𝔪 ^ p * 𝔪 ^ q := fun p q => Real.rpow_add h𝔪0 p q
  have hba : ∀ e : ℝ, 2 * aExp ≤ e → 𝔟 ^ aExp ≤ 𝔪 ^ e := fun e he => by
    have e1 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [h2, h𝔪2]
    refine (Real.rpow_le_rpow h𝔟.le e1 (by rw [ha]; norm_num)).trans ?_
    rw [← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 he
  have h23 : 0 < 𝔪 ^ (0.23 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have hb0 : 0 < 𝔟 ^ aExp := Real.rpow_pos_of_pos h𝔟 _
  have hA0 : 0 ≤ twA 𝔪 𝔟 s₀ s := by unfold twA; positivity
  have hA : twA 𝔪 𝔟 s₀ s ≤ 2 * 𝔪 ^ (0.23 : ℝ) := by
    have e1 : Real.exp (-(s - s₀) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 := mul_le_mul_of_nonneg_left e1 h23.le
    have e3 := hba 0.23 (by rw [ha]; norm_num)
    unfold twA
    linarith only [e2, e3]
  have hA2 : twA 𝔪 𝔟 s₀ s ^ 2 ≤ 4 * 𝔪 ^ (0.46 : ℝ) := by
    have e1 := pow_le_pow_left₀ hA0 hA 2
    have e2 : 𝔪 ^ (0.46 : ℝ) = 𝔪 ^ (0.23 : ℝ) * 𝔪 ^ (0.23 : ℝ) := by rw [← hx]; norm_num
    rw [e2]
    linarith only [e1]
  have hq0 : 0 ≤ 4 * (1 + CP) := by linarith
  have hq : 4 * (1 + CP) ≤ 𝔪 ^ (0.0005 : ℝ) := by
    have e1 : (4 * (1 + CP) : ℝ) = ((4 * (1 + CP)) ^ 2000) ^ (0.0005 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
    rw [e1]
    exact Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans h𝔪) (by norm_num)
  have h5 := hba 0.0005 (by rw [ha]; norm_num)
  have h51 : 1 ≤ 𝔪 ^ (0.0005 : ℝ) := Real.one_le_rpow h𝔪1 (by norm_num)
  have h46 : 0 < 𝔪 ^ (0.46 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have e461 : 𝔪 ^ (0.461 : ℝ) = 𝔪 ^ (0.46 : ℝ) * (𝔪 ^ (0.0005 : ℝ) * 𝔪 ^ (0.0005 : ℝ)) := by
    rw [← hx, ← hx]; norm_num
  have h6 : 1 + CP * 𝔟 ^ aExp ≤ (1 + CP) * 𝔪 ^ (0.0005 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h5 hCP
    linarith only [this, h51]
  calc _ = (1 + CP * 𝔟 ^ aExp) * twA 𝔪 𝔟 s₀ s ^ 2 := by ring
    _ ≤ (1 + CP) * 𝔪 ^ (0.0005 : ℝ) * (4 * 𝔪 ^ (0.46 : ℝ)) :=
        mul_le_mul h6 hA2 (sq_nonneg _) (by positivity)
    _ = 𝔪 ^ (0.46 : ℝ) * (4 * (1 + CP) * 𝔪 ^ (0.0005 : ℝ)) := by ring
    _ ≤ _ := by
        rw [e461]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (by positivity)) h46.le

/-- (14.2) [wa:ordinary] with `A, B_♭` of (20.1) [tw:caps] gives the remaining clauses of (20.2)
[tw:bounds] at every time `s ≥ s₀ = d log 𝔟`: `|y − 1| ≤ Δ`, `B/K ≤ 𝔪^{−.069}` and
`‖C‖_mix + sup_ω ‖N_ω‖_mix ≤ 𝔪^{.461}`. -/
theorem twWarmBounds_ordinary (c C₀ Ab Bs CP : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hBs : 0 < Bs) (hCP : 0 ≤ CP) : ∃ 𝔪₀ : ℝ, 2 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    𝔪 ≤ 𝔟 ^ Ab → ∀ m : ℂ, c ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (l : ℕ) [NeZero l] (d d₀ : RespData l) (c₀ s C Δ : ℝ), d.m = 𝔪 / m.im →
    dExp * Real.log 𝔟 ≤ s →
    Ordinary d d₀ c₀ s m 𝔟 (Real.log 𝔪) (twA 𝔪 𝔟 (dExp * Real.log 𝔟) s)
      (twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s) CP C Δ →
    TwBounds d 𝔪 (twB Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s) Δ := by
  obtain ⟨M₁, hM₁, h1⟩ := twWarmBounds_mix CP hCP
  obtain ⟨M₂, h2⟩ := tw_margin c C₀ Ab Bs hc hC₀ hAb hBs
  refine ⟨max M₁ M₂, hM₁.trans (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb m hcY hYC l _ d d₀ c₀ s C Δ hK hs hO
  obtain ⟨o1, -, -, -, -, -, -, -, o9, -, o11, -⟩ := hO
  have hY : (m.im : ℂ) ≠ 0 := by exact_mod_cast (hc.trans_le hcY).ne'
  refine ⟨fun x => ?_, ?_, _, _, h1 𝔪 𝔟 _ s ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 hs, o9, o11⟩
  · have e1 := (Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))).trans (o1 x)
    rwa [Complex.sub_im, Complex.div_ofReal_im, div_self (hc.trans_le hcY).ne'] at e1
  · rw [hK]
    exact ((h2 𝔪 𝔟 m.im ((le_max_right _ _).trans h𝔪) h𝔟 h𝔟2 hmb hcY hYC).1 s hs).2

/-- `TwGood` of Proposition 16 [tw:warm] at a state of time `s ≥ s₀` from (14.2) [wa:ordinary]
with the caps (20.1) [tw:caps], the first line of (14.3) [wa:spatial], and, for `s ≥ 31 log 𝔪`, its
second line and `J_{m'} ≤ C_{m'}`. -/
theorem twWarmBounds_good (c C₀ Ab Bs CP : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hBs : 0 < Bs) (hCP : 0 ≤ CP) : ∃ 𝔪₀ : ℝ, 2 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    𝔪 ≤ 𝔟 ^ Ab → ∀ m : ℂ, c ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (l : ℕ) [NeZero l] (d d₀ : RespData l) (s C Δ aS bS : ℝ) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
      (Cm : ℕ → ℝ), d.m = 𝔪 / m.im → dExp * Real.log 𝔟 ≤ s →
    Ordinary d d₀ (d₀.β / d₀.m) s m 𝔟 (Real.log 𝔪) (twA 𝔪 𝔟 (dExp * Real.log 𝔟) s)
      (twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) s) CP C Δ →
    SpatialFirst d Fam aS bS (capLen 𝔟 (dExp * Real.log 𝔟) s) C →
    (31 * Real.log 𝔪 ≤ s → SpatialLate d aS bS (capLen 𝔟 (dExp * Real.log 𝔟) s) C ∧
      ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ Cm m') →
    TwGood d d₀ m s 𝔪 𝔟 Bs CP C Δ aS bS Fam Mo Cm := by
  obtain ⟨M, hM, h⟩ := twWarmBounds_ordinary c C₀ Ab Bs CP hc hC₀ hAb hBs hCP
  exact ⟨M, hM, fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb m hcY hYC l _ d d₀ s C Δ aS bS Fam Mo Cm hK hs hO hS hL =>
    ⟨hO, h 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb m hcY hYC l d d₀ _ s C Δ hK hs hO, hS, hL⟩⟩

end Anderson2D.PathWarm
