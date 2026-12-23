module

public import Anderson2D.Stage.RowExpStep
public import Anderson2D.Stage.PassDiagCompare

/-!
# The tests of the row functionals along a stage

The stop, the observables and the stage tests of §14.5 of Proposition 8 [wa:prop]: the node
condition with the row line (14.11) [wa:high], (14.12) [wa:decline] and the displacement
(14.10) [wa:displacement], the normalized functionals as observables of the state, and their drift,
noise and derivatives at the nodes before the stop.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-! ### The constants -/

/-- The constants of the row tests of §14.5: `δ, ζ₋, b, τ`, the displacement pair `K₀, n₀`, the
exponent `D_*` and the bound `C_J` of `J₀` from `30Λ`. -/
structure RowExpTests_Par where
  /-- The scale `δ`. -/
  δ : ℝ
  /-- The ramp start `ζ₋`. -/
  ζm : ℝ
  /-- The exponent `b`. -/
  b : ℝ
  /-- The exponent `τ`. -/
  τ : ℝ
  /-- The displacement constant `K₀`. -/
  K₀ : ℝ
  /-- The displacement order `n₀`. -/
  n₀ : ℕ
  /-- The failure exponent `D_*`. -/
  DS : ℝ
  /-- The bound of `J₀` from `30Λ`. -/
  CJ : ℝ

/-- The conditions on the constants of §14.5 at the size exponent `a`: `τ` small, then `b` small
against `τ`, then `δ` small. -/
structure RowExpTests_Par.OK (q : RowExpTests_Par) (Ab B₀ a : ℝ) : Prop where
  δ_pos : 0 < q.δ
  δ_le : q.δ ≤ 1
  ζm_pos : 0 < q.ζm
  ζm_le : q.ζm ≤ 1
  b_pos : 0 < q.b
  b_le : q.b ≤ 1
  b_quarter : (3 : ℝ) ^ q.b - 1 ≤ 1 / 4
  b_τ : (3 : ℝ) ^ q.b - 1 ≤ q.τ
  τ_pos : 0 < q.τ
  τ_le : q.τ ≤ 1 / 8
  n₀_pos : 1 ≤ q.n₀
  K₀_pos : 0 < q.K₀
  DS_nonneg : 0 ≤ q.DS
  CJ_nonneg : 0 ≤ q.CJ
  row : rowExpWeight_C * q.δ * (q.K₀ + 2) ≤ 1 / 2
  fourth : rowExpWeight_C * q.δ * (q.K₀ + 2) * (2 + q.CJ) ≤ 1
  exp_row : 2 * q.τ * Ab * (rowExpColumn_exp a q.DS + 1) < dExp / 50000
  exp_high : Ab * (3 * (B₀ + 1) * q.b + 2 * ((q.DS + 4) / 2 + B₀ + 1) * (3 ^ q.b - 1)) <
    dExp / 10000
  exp_first : 4 * q.τ * (4 * a + q.DS + 4) ≤ 1 / 200

omit n Ωs l in
/-- The ramp is in `[0, 1]`. -/
theorem rowExpTests_ramp {q : RowExpTests_Par} (hq : 0 < q.ζm) (sF s : ℝ) :
    0 ≤ zetaRamp q.ζm sF s ∧ zetaRamp q.ζm sF s ≤ 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-! ### The functionals at a node -/

omit n Ωs in
/-- The row functional of (14.12) [wa:decline] at the node `p` with declining lengths. -/
def rowExpTests_row (q : RowExpTests_Par) (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 𝔟 Y sF : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) (x : Site l) :
    (Site l → ℝ) × ℝ → ℝ :=
  rowExpColumn_F H0 E (1 / 𝔪) Y ν q.δ (zetaRamp q.ζm sF p.2) q.b q.τ
    (rDist (baseBranch H0 E (1 / 𝔪) Y ν p) (capLen 𝔟 (dExp * Real.log 𝔟) p.2)) 1 (fun _ => 1) p.2 x

omit n Ωs in
/-- The fourth functional of (14.12) [wa:decline] over `B₄` at the node `p`. -/
def rowExpTests_fourth (q : RowExpTests_Par) (j₀ : ℝ) (H0 : Matrix (Site l) (Site l) ℂ)
    (E 𝔪 𝔟 Y sF : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) (x : Site l) :
    (Site l → ℝ) × ℝ → ℝ :=
  rowExpColumn_F H0 E (1 / 𝔪) Y ν q.δ (zetaRamp q.ζm sF p.2) q.b q.τ
    (rDist (baseBranch H0 E (1 / 𝔪) Y ν p) (capLen 𝔟 (dExp * Real.log 𝔟) p.2)) 2 (rowB4 𝔪 j₀) p.2 x

omit n Ωs in
/-- The functional `Z_h` of (14.11) [wa:high] at the node `p` with declining lengths. -/
def rowExpTests_high (q : RowExpTests_Par) (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 𝔟 Y sF : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) : (Site l → ℝ) × ℝ → ℝ :=
  rowExpHigh_F H0 E (1 / 𝔪) Y ν q.δ (zetaRamp q.ζm sF p.2) q.b
    (rDist (baseBranch H0 E (1 / 𝔪) Y ν p) (capLen 𝔟 (dExp * Real.log 𝔟) p.2)) p.2

/-! ### The stop -/

omit n Ωs in
/-- The node condition of the row tests at time `s` of a stage started at `s_F`, with the next
time `s'`: the displacement (14.10) [wa:displacement], the row line at ratio one, and
`J₀ ≤ C_J` when the next time is at least `j₀`. -/
def rowExpTests_cond (q : RowExpTests_Par) (j₀ 𝔪 𝔟 sF s s' : ℝ) (d : RespData l) : Prop :=
  DisplLine d (capLen 𝔟 (dExp * Real.log 𝔟) s) q.K₀ q.n₀ 1 ∧
    RowLine d 𝔪 l q.DS (capLen 𝔟 (dExp * Real.log 𝔟) s) q.δ (zetaRamp q.ζm sF s) q.b q.τ j₀ s 1 ∧
    (j₀ ≤ s' → d.J 0 ≤ q.CJ)

/-- The node condition of the stop of the row tests at the node `i` of the `ℰ`-process: the stop
of §14.2 and the condition `rowExpTests_cond` with the start of the current stage. -/
def rowExpTests_stop (q : RowExpTests_Par) (j₀ E 𝔪 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i ∧
    rowExpTests_cond q j₀ 𝔪 𝔟 (gridTime g (k (lastJoin k i))) (gridTime g i) (gridTime g (i + 1))
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i)

/-! ### The facts at a node before the stop -/

/-- The facts at the node `i` of stage `J` before the stop: the root, the branch on the ball of
radius `r`, the caps `K` of the three functionals, their drifts and noises, and the first fourth
test when `j₀` lies in the next step. -/
structure RowExpTests_At (q : RowExpTests_Par) (j₀ E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (K r : ℝ)
    (ω : GridSpace (Site l) n Ωs) (J i : ℕ) (H0 : Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) : Prop where
  base : H0 = stageBaseE m.im ℰ ω (J + 1)
  point : p = (gridX g (1 / 𝔪) i ω, gridTime g i)
  branch_fn : ν = stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀
  root : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = some ν₀
  data : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = baseBranch H0 E (1 / 𝔪) m.im ν p
  realSym : RealSym H0
  branch : IsBranch' H0 E (1 / 𝔪) ν {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r}
  mem : p ∈ {x : (Site l → ℝ) × ℝ | ‖x.1 - p.1‖ + |x.2 - p.2| < r}
  step : ∀ x : (Site l → ℝ) × ℝ, ‖x.1 - p.1‖ + |x.2 - p.2| < r →
    baseStep H0 E (1 / 𝔪) ρ x ν₀ = some (ν x)
  row_cap : ∀ x, branchStep_cap {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r}
    (rowExpTests_row q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x) K
  fourth_cap : j₀ ≤ p.2 + 1 → ∀ x, branchStep_cap {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r}
    (rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x) K
  high_cap : branchStep_cap {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r}
    (rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p) K
  row_gen : ∀ x, (gen (1 / 𝔪) (fun y =>
      ((rowExpTests_row q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x y : ℝ) : ℂ)) p).re ≤
    -151 * rowExpTests_row q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x p + 9
  row_noise : ∀ x, ∑ y, ‖noiseCoef (1 / 𝔪) (fun y =>
      ((rowExpTests_row q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x y : ℝ) : ℂ)) p y‖ ^ 2 ≤
    𝔟 ^ (-(dExp / 40))
  fourth_gen : j₀ ≤ p.2 → ∀ x, (gen (1 / 𝔪) (fun y =>
      ((rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x y : ℝ) : ℂ)) p).re ≤
    -300 * rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x p + 49
  fourth_noise : j₀ ≤ p.2 → ∀ x, ∑ y, ‖noiseCoef (1 / 𝔪) (fun y =>
      ((rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x y : ℝ) : ℂ)) p y‖ ^ 2 ≤
    𝔟 ^ (-(dExp / 40))
  high_gen : (gen (1 / 𝔪) (fun y =>
      ((rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p y : ℝ) : ℂ)) p).re ≤
    243 / 2 * Real.exp (288 / q.b)
  high_noise : ∑ y, ‖noiseCoef (1 / 𝔪) (fun y =>
      ((rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p y : ℝ) : ℂ)) p y‖ ^ 2 ≤
    (9 * rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p p) ^ 2
  row_nonneg : ∀ x, 0 ≤ rowExpTests_row q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x p
  fourth_nonneg : ∀ x, 0 ≤ rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x p
  high_nonneg : 0 ≤ rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p p
  first : p.2 ≤ j₀ → j₀ ≤ gridTime g (i + 1) → ∀ x,
    rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x p ≤ 1 / 8

omit Ωs n l in
/-- For large `𝔪`: `Y² ≤ 𝔪` and `1/Y ≤ 𝔪` for `c₀ ≤ Y ≤ C₀(2 + log 𝔪)`. -/
private theorem rt_height (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) : ∀ᶠ 𝔪 : ℝ in atTop,
    ∀ Y : ℝ, c₀ ≤ Y → Y ≤ C₀ * (2 + Real.log 𝔪) → Y ^ 2 ≤ 𝔪 ∧ 1 / Y ≤ 𝔪 := by
  obtain ⟨𝔪₁, h1, h⟩ := rowExpColumn_log (4 * C₀ ^ 2) 1 1 one_pos one_pos
  filter_upwards [eventually_ge_atTop 𝔪₁, eventually_ge_atTop (1 / c₀)] with 𝔪 h2 h3 Y hY1 hY2
  have h𝔪 : 1 < 𝔪 := h1.trans_le h2
  have hl := Real.log_nonneg h𝔪.le
  have h4 := h 𝔪 𝔪 h2 (by linarith) (by rw [Real.rpow_one])
  rw [Real.rpow_one] at h4
  refine ⟨le_trans ?_ h4, (one_div_le_one_div_of_le hc₀ hY1).trans h3⟩
  calc Y ^ 2 ≤ (C₀ * (2 * (1 + Real.log 𝔪))) ^ 2 := by
        refine pow_le_pow_left₀ (by linarith) (hY2.trans ?_) 2
        exact mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    _ = 4 * C₀ ^ 2 * (1 + Real.log 𝔪) ^ 2 := by ring

omit Ωs n l in
/-- `𝔟^{−s} ≤ ε` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
theorem rowExpTests_small (Ab s ε : ℝ) (hAb : 0 < Ab) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-s) ≤ ε := by
  filter_upwards [eventually_ge_atTop ((ε⁻¹ ^ (1 / s)) ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  have h0 : 0 ≤ ε⁻¹ ^ (1 / s) := Real.rpow_nonneg (inv_nonneg.2 hε.le) _
  have h1 : ε⁻¹ ^ (1 / s) ≤ 𝔟 := (Real.rpow_le_rpow_iff h0 h𝔟.le hAb).1 (h𝔪.trans h𝔪𝔟)
  have h2 := Real.rpow_le_rpow h0 h1 hs.le
  rw [← Real.rpow_mul (inv_nonneg.2 hε.le), one_div_mul_cancel hs.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le]
  exact (inv_anti₀ (inv_pos.2 hε) h2).trans_eq (inv_inv ε)

/-- The facts at every node before the stop (§14.5): for large `𝔪`, on the frame, with the caps
`cS^k` and the radius of `rowExpStep_rad`. -/
theorem rowExpTests_at (c₀ C₀ Ab B₀ Cp : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (q : RowExpTests_Par)
    (hq : q.OK Ab B₀ (2 * (Ab * (2 * B₀ + 64)))) :
    ∃ (Cd A c : ℝ) (kk : ℕ), 0 < Cd ∧ 0 ≤ A ∧ 1 ≤ c ∧ ∀ᶠ 𝔪 : ℝ in atTop,
    ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (j₀ E aρ CP C Δ : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → 19 ≤ aρ → Δ ≤ 1 / 4 →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), k J ≤ i → i < k (J + 1) → 0 ≤ gridTime g i →
      gridTime g i ≤ 60 * Real.log 𝔪 →
      rowExpTests_stop q j₀ E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      ∃ (H0 : Matrix (Site l) (Site l) ℂ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ)
        (ν : (Site l → ℝ) × ℝ → Site l → ℂ),
        RowExpTests_At q j₀ E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k
          (c * rowExpStep_S Cd A q.DS ((l : ℝ) ^ 2) ^ kk)
          (rowExpStep_rad Cd A q.DS ((l : ℝ) ^ 2) (((l : ℝ) ^ 2) ^ (-aρ))) ω J i H0 p ν₀ ν := by
  obtain ⟨Cd, A, hCd, hA, hbranch⟩ := stb_branch_ex
  obtain ⟨c, kk, hc, hcaps⟩ := rowExpStep_caps
  have ha₀ : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  set a := 2 * (Ab * (2 * B₀ + 64)) with ha
  have ha0 : 0 < a := by linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨𝔪₁, h𝔪₁, hhigh⟩ := rowExpHigh_const (4 / 3) a Ab (by norm_num) ha0 (by linarith)
  obtain ⟨𝔪₂, h𝔪₂, hcol⟩ := rowExpColumn_const (4 / 3) a q.CJ q.DS q.b q.τ Ab (by norm_num) ha0
    hq.CJ_nonneg hq.DS_nonneg hq.b_pos hq.b_le hq.b_quarter hq.τ_pos
    (hq.τ_le.trans (by norm_num)) hAb hq.exp_row
  obtain ⟨𝔪₃, h𝔪₃, hfirst⟩ := rowExpStart_first a q.CJ q.DS q.b q.τ (1 / 8) hq.b_pos hq.τ_pos
    (by linarith [hq.τ_le]) hq.exp_first (by norm_num)
  refine ⟨Cd, A, c, kk, hCd, hA, hc, ?_⟩
  filter_upwards [passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, rt_height c₀ C₀ hc₀ hC₀,
    rowExpTests_small Ab (dExp / 40) 1 (by linarith) (by linarith) one_pos,
    eventually_ge_atTop 𝔪₁, eventually_ge_atTop 𝔪₂, eventually_ge_atTop 𝔪₃,
    eventually_ge_atTop (3 : ℝ)] with 𝔪 hnode hheight hsmall h𝔪1' h𝔪2' h𝔪3' h𝔪3
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs g j₀ E aρ CP C Δ ℰ k hk hs haρ hΔ ω J i
    hJi hiJ ht0 ht1 hstop
  obtain ⟨hstop1, hdisp, hrow, hJC⟩ := hstop
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hl2 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  obtain ⟨hY1, hY2⟩ := hheight m.im hYlo hYhi
  obtain ⟨ν₀, hν, hP, hD⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ CP C Δ Cp
    ℰ k hk hs haρ hΔ hCp ω J i hJi hiJ ht0 ht1 hstop1
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  have hlj : lastJoin k i = J := rowExpStart_lastJoin hk hJi hiJ
  rw [hlj] at hrow
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  have hy : ∀ x, |(baseData H0 E (1 / 𝔪) m.im p ν₀).y x - 1| ≤ 1 / 4 := by
    rw [← hD]
    exact rowNode_y hY fun x => (hstop1.2.1.1 x).trans hΔ
  have hN := rowExpStep_node hCd hA hbranch ha₀ hq.DS_nonneg hP (by linarith) h𝔟2 hl2 hY1 hY2 ht0
    (fun x => by linarith [(abs_le.1 (hy x)).2]) (fun x => by linarith [(abs_le.1 (hy x)).1])
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hνdef
  set S := rowExpStep_S Cd A q.DS ((l : ℝ) ^ 2) with hS
  set r := rowExpStep_rad Cd A q.DS ((l : ℝ) ^ 2) ρ with hr
  set W : Set ((Site l → ℝ) × ℝ) := {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r} with hW
  have ed : baseBranch H0 E (1 / 𝔪) m.im ν p = baseData H0 E (1 / 𝔪) m.im p ν₀ := by
    change baseData H0 E (1 / 𝔪) m.im p (ν p) = _
    rw [hN.node]
  have hD' : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = baseBranch H0 E (1 / 𝔪) m.im ν p := by
    rw [ed]; exact hD
  rw [hD'] at hdisp hrow hJC
  set d := baseBranch H0 E (1 / 𝔪) m.im ν p with hd
  set sF := gridTime g (k J) with hsF
  set R := capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i) with hR
  set ζ := zetaRamp q.ζm sF (gridTime g i) with hζ
  obtain ⟨hζ0, hζ1⟩ : 0 ≤ ζ ∧ ζ ≤ 1 := rowExpTests_ramp hq.ζm_pos sF (gridTime g i)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hδζ : 0 ≤ q.δ * ζ := mul_nonneg hq.δ_pos.le hζ0
  have hδζ' : q.δ * ζ ≤ q.δ := mul_le_of_le_one_right hq.δ_pos.le hζ1
  have hδζ1 : q.δ * ζ ≤ 1 := hδζ'.trans hq.δ_le
  have hst := hN.state
  have hRS : RootState d := rowExpHigh_rootState hst.1 hst.2.1 hY hst.2.2.2.2.1 hst.2.2.2.2.2.1
  have hZ : rowExpHigh_Z d (fun x z => rowH q.δ ζ q.b (rDist d R x z)) ≤ 𝔪 ^ (q.DS + 4) := hrow.1
  have hPt := hN.caps q.δ ζ q.b q.τ R hδζ hδζ1 hq.b_pos hq.b_le hq.τ_pos.le
    (hq.τ_le.trans (by norm_num)) hR1 hZ
  obtain ⟨cap1, cap2, cap3⟩ := hcaps l H0 E (1 / 𝔪) m.im q.δ ζ q.b q.τ S r ν W p (rDist d R) hPt
  have hC0 := rowExpWeight_C_pos
  have hK2 : 0 < q.K₀ + 2 := by linarith [hq.K₀_pos]
  have hrowδ : rowExpWeight_C * (q.δ * ζ) * (q.K₀ + 2) ≤ 1 / 2 :=
    le_trans (by gcongr) hq.row
  have hfourthδ : rowExpWeight_C * (q.δ * ζ) * (q.K₀ + 2) * (2 + q.CJ) ≤ 1 := by
    have := hq.CJ_nonneg
    exact le_trans (by gcongr) hq.fourth
  have hη : 𝔟 ^ (-(dExp / 40)) ≤ 1 := hsmall 𝔟 h𝔟0 h𝔪𝔟
  have hsq : ∀ (N : Site l → ℝ) (F : (Site l → ℝ) × ℝ → ℂ),
      (∀ j, noiseCoef (1 / 𝔪) F p j = ((N j : ℝ) : ℂ)) →
      ∑ y, ‖noiseCoef (1 / 𝔪) F p y‖ ^ 2 = ∑ j, N j ^ 2 := fun N F h =>
    Finset.sum_congr rfl fun j _ => by
      rw [h j, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq2 : ∀ N : Site l → ℝ, Real.sqrt (∑ j, N j ^ 2) ≤ 𝔟 ^ (-(dExp / 80)) →
      ∑ j, N j ^ 2 ≤ 𝔟 ^ (-(dExp / 40)) := fun N h => by
    have h0 : 0 ≤ ∑ j, N j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt h0, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have hc12 := hcol l H0 E (1 / 𝔪) m.im ν W p 𝔪 𝔟 q.δ ζ R j₀ q.K₀ q.n₀ h𝔪2' hst hN.small
    hN.β_le_one hR0 hδζ h𝔟0 h𝔪𝔟 hq.n₀_pos hdisp hrowδ hrow
  obtain ⟨L₃, N₃, a1, a2, -, a4, a5⟩ := hhigh l H0 E (1 / 𝔪) m.im ν W p 𝔪 𝔟 B₀ q.DS q.δ ζ q.b q.τ R
    j₀ (gridTime g i) h𝔪1' hst hN.small hN.β_le_one hN.β_le_m hN.y_le hR1 hq.b_pos hq.b_le
    hq.b_quarter hq.b_τ hδζ hδζ1 hB₀ hq.DS_nonneg h𝔟0 h𝔪𝔟 hlB hq.exp_high hrow
  have hB4 : 0 < rowB4 𝔪 j₀ p.2 := by
    unfold rowB4
    have := Real.rpow_nonneg h𝔪0.le (0.01 : ℝ)
    positivity
  have hD0 := field_markov d hRS
  have hfself : ∀ x, rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im sF ν p x p =
      (∑ z, d.mass z * rowWt q.δ ζ q.b q.τ (rDist d R x z) ^ 4 * d.D x z ^ 2) /
        rowB4 𝔪 j₀ p.2 := fun x => by
    have h1 := rowExpColumn_F_fourth (p' := p) (δ := q.δ) (ζ := ζ) (b := q.b) (τ := q.τ)
      (r := rDist d R) hRS (rowB4 𝔪 j₀) p.2 x
    rw [rowExpColumn_wt_self] at h1
    exact h1
  have hself3 : rowExpTests_high q H0 E 𝔪 𝔟 m.im sF ν p p =
      rowExpHigh_Z d fun x z => rowH q.δ ζ q.b (rDist d R x z) := rowExpHigh_F_self
  refine ⟨H0, p, ν₀, ν, ⟨rfl, rfl, rfl, hν, hD', hst.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hN.step,
    cap1, fun hj x => ?_, cap3, fun x => ?_, fun x => ?_, fun hj x => ?_, fun hj x => ?_, ?_, ?_,
    fun x => ?_, fun x => ?_, ?_, fun hj hj' x => ?_⟩⟩
  · refine cap2 𝔪 j₀ h𝔪0.le ?_ x
    have hS𝔪 : 𝔪 * 3 ≤ S := by
      obtain ⟨V, T, -, -, -⟩ := hPt.prim
      have h1 := hPt.card
      rw [stb_card] at h1
      refine le_trans ?_ (hl2.trans h1)
      calc 𝔪 * 3 ≤ 𝔪 * 𝔪 := by nlinarith
        _ = 𝔪 ^ 2 := by ring
        _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    have h1 : 𝔪 ^ (0.01 : ℝ) ≤ 𝔪 := by
      have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (0.01 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h2 : Real.exp (-(p.2 - j₀)) ≤ 3 := by
      refine (Real.exp_le_exp.2 (show -(p.2 - j₀) ≤ 1 by linarith)).trans ?_
      linarith [Real.exp_one_lt_d9]
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le h𝔪0.le).trans hS𝔪
  · obtain ⟨⟨L, N, -, b2, b3, -⟩, -⟩ := hc12 x
    change (gen (1 / 𝔪) (fun p' => ((rowExpColumn_F H0 E (1 / 𝔪) m.im ν q.δ ζ q.b q.τ (rDist d R) 1
      (fun _ => 1) p.2 x p' : ℝ) : ℂ)) p).re ≤ _
    rw [b2, Complex.ofReal_re]
    refine b3.trans ?_
    change _ ≤ -151 * rowExpColumn_F H0 E (1 / 𝔪) m.im ν q.δ ζ q.b q.τ (rDist d R) 1
      (fun _ => 1) p.2 x p + 9
    linarith
  · obtain ⟨⟨L, N, b1, -, -, b4⟩, -⟩ := hc12 x
    exact (hsq N _ b1).trans_le (hsq2 N b4)
  · obtain ⟨-, h2⟩ := hc12 x
    obtain ⟨L, N, -, b2, b3, -⟩ := h2 hj
      (hJC (hj.trans (stb_time_mono g (Nat.le_succ i)))) hfourthδ
    change (gen (1 / 𝔪) (fun p' => ((rowExpColumn_F H0 E (1 / 𝔪) m.im ν q.δ ζ q.b q.τ (rDist d R) 2
      (rowB4 𝔪 j₀) p.2 x p' : ℝ) : ℂ)) p).re ≤ _
    rw [b2, Complex.ofReal_re]
    refine b3.trans ?_
    change _ ≤ -300 * rowExpColumn_F H0 E (1 / 𝔪) m.im ν q.δ ζ q.b q.τ (rDist d R) 2
      (rowB4 𝔪 j₀) p.2 x p + 49
    linarith
  · obtain ⟨-, h2⟩ := hc12 x
    obtain ⟨L, N, b1, -, -, b4⟩ := h2 hj
      (hJC (hj.trans (stb_time_mono g (Nat.le_succ i)))) hfourthδ
    exact (hsq N _ b1).trans_le (hsq2 N b4)
  · change (gen (1 / 𝔪) (fun p' => ((rowExpHigh_F H0 E (1 / 𝔪) m.im ν q.δ ζ q.b (rDist d R)
      p.2 p' : ℝ) : ℂ)) p).re ≤ _
    rw [a2, Complex.ofReal_re]
    exact a4
  · rw [hself3]
    exact (hsq N₃ _ a1).trans_le a5
  · have h1 := rowExpColumn_F_row (p' := p) (δ := q.δ) (ζ := ζ) (b := q.b) (τ := q.τ)
      (r := rDist d R) hRS p.2 x
    change 0 ≤ rowExpColumn_F H0 E (1 / 𝔪) m.im ν q.δ ζ q.b q.τ (rDist d R) 1 (fun _ => 1) p.2 x p
    rw [h1]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hD0.1 x z)
  · rw [hfself x]
    refine div_nonneg (Finset.sum_nonneg fun z _ => ?_) hB4.le
    have := (hD0.2.2.2.2.1 z).le
    positivity
  · rw [hself3]
    exact rowExpHigh_Z_nonneg hRS _
  · rw [hfself x, div_le_iff₀ hB4]
    exact hfirst l d 𝔪 q.δ ζ R j₀ p.2 h𝔪3' hRS hst.2.2.2.2.2.2.2 hN.β_le_one (hJC hj') hR0 hδζ hZ
      hj x

/-! ### Causality -/

/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem rt_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem rt_post_congr (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν := by
  have hB := rt_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 m g ℰ k ω j ν = stagePreOfE E 𝔪 m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem rt_preRoot_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [rt_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      rt_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

/-- On stage `j` the base, the roots and the states of the `ℰ`-process read the corrections at
joins `≤ j` only. -/
private theorem rt_node_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
  have hB := rt_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := rt_preRoot_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν :=
    fun ν => rt_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := rowExpStart_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem rt_stageTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) → ∀ X,
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i) :
    StageTestOKE E 𝔪 𝔟 ρ m g ℰ k OK obs obsχ tol tolχ ω j ↔
      StageTestOKE E 𝔪 𝔟 ρ m g ℰ' k OK' obs obsχ tol tolχ ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X) ω k₁ k₂ =
        gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X) ω k₁ k₂ := by
    intro X k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  have hchaos : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j → ∀ a a',
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace)) =
      ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace) := by
    intro X k₁ k₂ h1 h2 a a'
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  unfold StageTestOKE
  simp only [← hτ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun X hX k₁ k₂ hk₁ hk₂ hk₃ => ?_, fun X hX k₁ k₂ hk₁ hk₂ hk₃ a a' => ?_⟩
    · rw [← hprim X k₁ k₂ hk₁ hk₃]
      exact h2 X hX k₁ k₂ hk₁ hk₂ hk₃
    · rw [← hchaos X k₁ k₂ hk₁ hk₃ a a']
      exact h3 X hX k₁ k₂ hk₁ hk₂ hk₃ a a'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun X hX k₁ k₂ hk₁ hk₂ hk₃ => ?_, fun X hX k₁ k₂ hk₁ hk₂ hk₃ a a' => ?_⟩
    · rw [hprim X k₁ k₂ hk₁ hk₃]
      exact h2 X hX k₁ k₂ hk₁ hk₂ hk₃
    · rw [hchaos X k₁ k₂ hk₁ hk₃ a a']
      exact h3 X hX k₁ k₂ hk₁ hk₂ hk₃ a a'

/-- The mass scale and the width of the state at a node do not depend on the sample. -/
private theorem rt_data_const (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i =
      ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).G, (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν⟩ := by
  by_cases hi : i < k 0
  · simp only [stageDataE, hi, ↓reduceIte]
    rfl
  · simp only [stageDataE, hi, ↓reduceIte]
    rfl

/-! ### The observables -/

section Observables

omit n Ωs

/-- The time `s = log(Y²/(𝔪β))` of a state of width `β = Y²e^{−s}/𝔪`. -/
def rowExpTests_time (𝔪 Y : ℝ) (d : RespData l) : ℝ := Real.log (Y ^ 2 / (𝔪 * d.β))

/-- The time of a state on a branch is its time coordinate. -/
theorem rowExpTests_time_eq (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {𝔪 Y : ℝ} (h𝔪 : 0 < 𝔪)
    (hY : 0 < Y) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    rowExpTests_time 𝔪 Y (baseBranch H0 E (1 / 𝔪) Y ν p) = p.2 := by
  have e : Y ^ 2 / (𝔪 * (Y ^ 2 * (1 / 𝔪 * Real.exp (-p.2)))) = Real.exp p.2 := by
    rw [Real.exp_neg]
    have := (Real.exp_pos p.2).ne'
    field_simp
  change Real.log (Y ^ 2 / (𝔪 * (Y ^ 2 * (1 / 𝔪 * Real.exp (-p.2))))) = p.2
  rw [e, Real.log_exp]

/-- The weight `w` of (14.12) [wa:decline] at a state, on a stage started at `s_F`. -/
def rowExpTests_wt (q : RowExpTests_Par) (𝔪 𝔟 Y sF : ℝ) (d : RespData l) (x z : Site l) : ℝ :=
  rowWt q.δ (zetaRamp q.ζm sF (rowExpTests_time 𝔪 Y d)) q.b q.τ
    (rDist d (capLen 𝔟 (dExp * Real.log 𝔟) (rowExpTests_time 𝔪 Y d)) x z)

/-- `Z_h` of (14.11) [wa:high] at a state, on a stage started at `s_F`. -/
def rowExpTests_Z (q : RowExpTests_Par) (𝔪 𝔟 Y sF : ℝ) (d : RespData l) : ℝ :=
  rowExpHigh_Z d fun x z => rowH q.δ (zetaRamp q.ζm sF (rowExpTests_time 𝔪 Y d)) q.b
    (rDist d (capLen 𝔟 (dExp * Real.log 𝔟) (rowExpTests_time 𝔪 Y d)) x z)

/-- The row observable `diag_x(∑_z w²𝒫_xz)`. -/
def rowExpTests_X1 (q : RowExpTests_Par) (𝔪 𝔟 Y sF : ℝ) (_ d : RespData l) :
    Matrix (Site l) (Site l) ℂ :=
  diagonal fun x => ((Warm.colY d 1 (rowExpTests_wt q 𝔪 𝔟 Y sF d x) x : ℝ) : ℂ)

/-- The fourth observable `diag_x(B₄⁻¹∫w⁴D_xz² dc_z)` on the stages started at or after `j₀`, and
zero on the earlier stages. -/
def rowExpTests_X2 (q : RowExpTests_Par) (j₀ 𝔪 𝔟 Y sF : ℝ) (_ d : RespData l) :
    Matrix (Site l) (Site l) ℂ := by
  classical
  exact if j₀ ≤ sF then diagonal fun x =>
    ((Warm.colY d 2 (rowExpTests_wt q 𝔪 𝔟 Y sF d x) x /
      rowB4 𝔪 j₀ (rowExpTests_time 𝔪 Y d) : ℝ) : ℂ) else 0

/-- The scale `κ = 𝔟^{−d/1000}/Λ` of the observable of `Z_h`. -/
def rowExpTests_κ (𝔪 𝔟 : ℝ) : ℝ := 𝔟 ^ (-(dExp / 1000)) / Real.log 𝔪

/-- The observable `κZ_h(d)/(1 + Z_h(d_i))` of (14.11) [wa:high], normalized at the state `d_i` of
the node. -/
def rowExpTests_X3 (q : RowExpTests_Par) (𝔪 𝔟 Y sF : ℝ) (d₀ d : RespData l) :
    Matrix (Site l) (Site l) ℂ :=
  diagonal fun _ => ((rowExpTests_κ 𝔪 𝔟 * (1 + rowExpTests_Z q 𝔪 𝔟 Y sF d₀)⁻¹ *
    rowExpTests_Z q 𝔪 𝔟 Y sF d : ℝ) : ℂ)

/-- The observables of the row tests of a stage started at `s_F`. -/
def rowExpTests_list (l : ℕ) [NeZero l] (q : RowExpTests_Par) (j₀ 𝔪 𝔟 Y sF : ℝ) :
    List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  [rowExpTests_X1 q 𝔪 𝔟 Y sF, rowExpTests_X2 q j₀ 𝔪 𝔟 Y sF, rowExpTests_X3 q 𝔪 𝔟 Y sF]

/-- At a fixed mass scale and width, `mass`, `C`, `𝒫` and `D` of the state are Borel in the
resolvent and the field. -/
private theorem rt_resp_meas (mm β : ℝ) :
    let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
    (∀ a, Measurable fun q => (d q).mass a) ∧ (∀ a b, Measurable fun q => (d q).C a b) ∧
      (∀ a b, Measurable fun q => (d q).D a b) ∧ ∀ a b, Measurable fun q => (d q).P a b := by
  intro d
  have hG : Measurable fun q => (d q).G := measurable_fst
  have hν : Measurable fun q => (d q).ν := measurable_snd
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, d]
    exact ((hy a).pow_const 2).const_mul _
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply, d]
    exact ((((Complex.measurable_ofReal.comp (hy a).sqrt)).const_mul _).mul
      (stp_meas_matrix.1 hG a b)).mul (Complex.measurable_ofReal.comp (hy b).sqrt)
  have hDm : ∀ a b, Measurable fun q => (d q).D a b := fun a b => by
    simp only [RespData.D]
    exact ((hC a b).norm.pow_const 2).div (((hmass a).const_mul _).mul (hmass b))
  exact ⟨hmass, hC, hDm, fun a b => (hmass b).mul (hDm a b)⟩

/-- `Z_h` with fixed weights is Borel in the resolvent and the field. -/
private theorem rt_Z_meas (mm β : ℝ) (w : Site l → Site l → ℝ) :
    Measurable fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      rowExpHigh_Z (⟨mm, β, q.1, q.2⟩ : RespData l) w := by
  obtain ⟨-, hC, -, -⟩ := rt_resp_meas (l := l) mm β
  unfold rowExpHigh_Z
  exact (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun z _ =>
    ((hC x z).norm.pow_const 2).const_mul _).div_const ((l : ℝ) ^ 2 * β)

/-- The column moments with a fixed weight are Borel in the resolvent and the field. -/
private theorem rt_colY_meas (mm β : ℝ) (k : ℕ) (w : Site l → ℝ) (x : Site l) :
    Measurable fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      Warm.colY (⟨mm, β, q.1, q.2⟩ : RespData l) k w x := by
  obtain ⟨hmass, hC, -, -⟩ := rt_resp_meas (l := l) mm β
  unfold Warm.colY colZ
  refine Finset.measurable_sum _ fun z _ => ?_
  refine (((hmass z).pow_const _).mul_const _).mul (Measurable.pow_const ?_ _)
  have h1 : Measurable fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      ((Real.sqrt (mm * (⟨mm, β, q.1, q.2⟩ : RespData l).mass x) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((hmass x).const_mul mm).sqrt
  exact ((hC z x).div h1).norm

omit [NeZero l] in
/-- A diagonal matrix with real Borel entries is Borel. -/
private theorem rt_diag_meas {α : Type*} {mα : MeasurableSpace α} {f : α → Site l → ℝ}
    (hf : ∀ x, Measurable fun a => f a x) :
    Measurable fun a => (diagonal fun x => ((f a x : ℝ) : ℂ) : Matrix (Site l) (Site l) ℂ) := by
  refine stp_meas_matrix.2 fun x z => ?_
  by_cases h : x = z
  · subst h
    simp only [diagonal_apply_eq]
    exact Complex.measurable_ofReal.comp (hf x)
  · simp only [diagonal_apply_ne _ h]
    exact measurable_const

/-- The observables are Borel in the two states. -/
theorem rowExpTests_list_borel (q : RowExpTests_Par) (j₀ 𝔪 𝔟 Y sF : ℝ) :
    ∀ X ∈ rowExpTests_list l q j₀ 𝔪 𝔟 Y sF, stepTestProb_ObsBorel X := by
  intro X hX
  simp only [rowExpTests_list, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl
  · exact stepTestProb_obsBorel_local (X := fun d => rowExpTests_X1 q 𝔪 𝔟 Y sF d d) fun mm β =>
      rt_diag_meas fun x => rt_colY_meas mm β 1
        (rowExpTests_wt q 𝔪 𝔟 Y sF (⟨mm, β, 0, 0⟩ : RespData l) x) x
  · unfold rowExpTests_X2
    split_ifs
    · exact stepTestProb_obsBorel_local (X := fun d => diagonal fun x =>
        ((Warm.colY d 2 (rowExpTests_wt q 𝔪 𝔟 Y sF d x) x /
          rowB4 𝔪 j₀ (rowExpTests_time 𝔪 Y d) : ℝ) : ℂ)) fun mm β =>
        rt_diag_meas fun x => (rt_colY_meas mm β 2
          (rowExpTests_wt q 𝔪 𝔟 Y sF (⟨mm, β, 0, 0⟩ : RespData l) x) x).div_const
            (rowB4 𝔪 j₀ (rowExpTests_time 𝔪 Y (⟨mm, β, 0, 0⟩ : RespData l)))
    · exact fun _ _ _ _ => measurable_const
  · intro m₁ β₁ m₂ β₂
    have h1 : ∀ w : Site l → Site l → ℝ, Measurable fun x : (Matrix (Site l) (Site l) ℂ ×
        (Site l → ℂ)) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) =>
        rowExpHigh_Z (⟨m₁, β₁, x.1.1, x.1.2⟩ : RespData l) w := fun w =>
      (rt_Z_meas m₁ β₁ w).comp measurable_fst
    have h2 : ∀ w : Site l → Site l → ℝ, Measurable fun x : (Matrix (Site l) (Site l) ℂ ×
        (Site l → ℂ)) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) =>
        rowExpHigh_Z (⟨m₂, β₂, x.2.1, x.2.2⟩ : RespData l) w := fun w =>
      (rt_Z_meas m₂ β₂ w).comp measurable_snd
    exact rt_diag_meas fun _ => (((h1 fun x z => rowH q.δ (zetaRamp q.ζm sF
      (rowExpTests_time 𝔪 Y (⟨m₁, β₁, 0, 0⟩ : RespData l))) q.b
      (rDist (⟨m₁, β₁, 0, 0⟩ : RespData l) (capLen 𝔟 (dExp * Real.log 𝔟)
        (rowExpTests_time 𝔪 Y (⟨m₁, β₁, 0, 0⟩ : RespData l))) x z)).const_add 1).inv.const_mul
      _).mul (h2 fun x z => rowH q.δ (zetaRamp q.ζm sF
      (rowExpTests_time 𝔪 Y (⟨m₂, β₂, 0, 0⟩ : RespData l))) q.b
      (rDist (⟨m₂, β₂, 0, 0⟩ : RespData l) (capLen 𝔟 (dExp * Real.log 𝔟)
        (rowExpTests_time 𝔪 Y (⟨m₂, β₂, 0, 0⟩ : RespData l))) x z))

/-- At a fixed mass scale and width the node condition is a Borel condition on the resolvent and
the field. -/
theorem rowExpTests_cond_measurableSet (q : RowExpTests_Par) (j₀ 𝔪 𝔟 sF s s' mm β : ℝ) :
    MeasurableSet {x : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      rowExpTests_cond q j₀ 𝔪 𝔟 sF s s' ⟨mm, β, x.1, x.2⟩} := by
  obtain ⟨hmass, hC, hD, hP⟩ := rt_resp_meas (l := l) mm β
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  let d₁ : RespData l := ⟨mm, β, 0, 0⟩
  have hpow : ∀ j : ℕ, ∀ x z, Measurable fun q => (pKer (d q) ^ j) x z := by
    intro j
    induction j with
    | zero =>
      intro x z
      simp only [pow_zero]
      exact measurable_const
    | succ j ih =>
      intro x z
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun y _ => (ih x y).mul (hP y z)
  have h1 : MeasurableSet {x : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      DisplLine (d x) (capLen 𝔟 (dExp * Real.log 𝔟) s) q.K₀ q.n₀ 1} := by
    have e : {x : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
        DisplLine (d x) (capLen 𝔟 (dExp * Real.log 𝔟) s) q.K₀ q.n₀ 1} =
        ⋂ j : ℕ, ⋂ _ : 1 ≤ j, ⋂ _ : j ≤ q.n₀, ⋂ x : Site l,
          {y | ∑ z, (pKer (d y) ^ j) x z *
            rDist d₁ (capLen 𝔟 (dExp * Real.log 𝔟) s) x z ^ (400 : ℕ) ≤
              1 * (j : ℝ) ^ 2 * q.K₀} := by
      ext y
      simp only [DisplLine, Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [e]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun z _ => (hpow j x z).mul_const _
  have h2 : MeasurableSet {x : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      RowLine (d x) 𝔪 l q.DS (capLen 𝔟 (dExp * Real.log 𝔟) s) q.δ (zetaRamp q.ζm sF s) q.b q.τ
        j₀ s 1} := by
    set R := capLen 𝔟 (dExp * Real.log 𝔟) s with hR
    set ζ := zetaRamp q.ζm sF s with hζ
    have e : {x : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
        RowLine (d x) 𝔪 l q.DS R q.δ ζ q.b q.τ j₀ s 1} =
        {y | rowExpHigh_Z (d y) (fun x z => rowH q.δ ζ q.b (rDist d₁ R x z)) ≤ 𝔪 ^ (q.DS + 4)} ∩
        ((⋂ x : Site l, {y | ∑ z, rowWt q.δ ζ q.b q.τ (rDist d₁ R x z) ^ 2 * (d y).P x z ≤ 1}) ∩
        ⋂ _ : j₀ ≤ s, ⋂ x : Site l, {y | ∑ z, (d y).mass z *
          rowWt q.δ ζ q.b q.τ (rDist d₁ R x z) ^ 4 * (d y).D x z ^ 2 ≤ 1 * rowB4 𝔪 j₀ s}) := by
      ext y
      simp only [RowLine, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [e]
    refine (measurableSet_le (rt_Z_meas mm β _) measurable_const).inter
      ((MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const).inter
        (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun x =>
          measurableSet_le ?_ measurable_const))
    · exact Finset.measurable_sum _ fun z _ => (hP x z).const_mul _
    · exact Finset.measurable_sum _ fun z _ =>
        ((hmass z).mul_const _).mul ((hD x z).pow_const 2)
  have h3 : MeasurableSet {x : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      j₀ ≤ s' → (d x).J 0 ≤ q.CJ} := by
    have e : {x : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) | j₀ ≤ s' → (d x).J 0 ≤ q.CJ} =
        ⋂ _ : j₀ ≤ s', ⋂ a : Site l,
          {y | ∑ b, (d y).mass b * d₁.rho a b ^ (2 * 0) * (d y).D a b ^ 2 ≤ q.CJ} := by
      ext y
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      refine imp_congr_right fun _ => ?_
      exact ciSup_le_iff (Set.finite_range _).bddAbove
    rw [e]
    refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun a =>
      measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun z _ => ((hmass z).mul_const _).mul ((hD a z).pow_const 2)
  exact h1.inter (h2.inter h3)

end Observables

/-! ### The observables at the nodes before the stop -/

section NodeObs

variable {q : RowExpTests_Par} {j₀ E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {K r : ℝ}
  {ω : GridSpace (Site l) n Ωs} {J i : ℕ} {H0 : Matrix (Site l) (Site l) ℂ}
  {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}

/-- The local state of stage `J` at a node before the stop is the state of the branch. -/
private theorem rt_local (h : RowExpTests_At q j₀ E 𝔪 𝔟 ρ m g ℰ k K r ω J i H0 p ν₀ ν)
    (Z : Site l → ℝ) :
    stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω J i Z = baseBranch H0 E (1 / 𝔪) m.im ν (Z, p.2) := by
  rw [h.branch_fn, h.base, h.point]
  unfold stageLocalE
  rw [h.root]
  rfl

/-- The scaled distance of the state of the branch depends on the time only. -/
private theorem rt_rDist (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) (Z : Site l → ℝ) (R : ℝ) :
    rDist (baseBranch H0 E γ Y ν (Z, p.2)) R = rDist (baseBranch H0 E γ Y ν p) R := by
  have h : ∀ q : (Site l → ℝ) × ℝ,
      (baseBranch H0 E γ Y ν q).h = Y ^ 2 * remVar γ q.2 / (1 / (γ * Y)) := fun _ => rfl
  funext x z
  simp only [rDist, RespData.rho, h]

/-- The weight of the observables on the branch. -/
private theorem rt_wt_branch (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (sF : ℝ) (Z : Site l → ℝ) (x : Site l) :
    rowExpTests_wt q 𝔪 𝔟 m.im sF (baseBranch H0 E (1 / 𝔪) m.im ν (Z, p.2)) x =
      rowExpColumn_wt q.δ (zetaRamp q.ζm sF p.2) q.b q.τ
        (rDist (baseBranch H0 E (1 / 𝔪) m.im ν p) (capLen 𝔟 (dExp * Real.log 𝔟) p.2))
        p.2 p.2 x := by
  funext z
  rw [rowExpColumn_wt_self]
  unfold rowExpTests_wt
  rw [rowExpTests_time_eq H0 E h𝔪 hY ν (Z, p.2)]
  simp only [rt_rDist]

/-- `Z_h` of the observables on the branch. -/
private theorem rt_Z_branch (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (sF : ℝ) (Z : Site l → ℝ) :
    rowExpTests_Z q 𝔪 𝔟 m.im sF (baseBranch H0 E (1 / 𝔪) m.im ν (Z, p.2)) =
      rowExpTests_high q H0 E 𝔪 𝔟 m.im sF ν p (Z, p.2) := by
  unfold rowExpTests_Z rowExpTests_high rowExpHigh_F
  rw [rowExpTests_time_eq H0 E h𝔪 hY ν (Z, p.2)]
  refine congrArg _ (funext fun x => funext fun z => ?_)
  rw [rowExpHigh_wt_self]
  simp only [rt_rDist]

/-- The row observable at a node before the stop. -/
theorem rowExpTests_obs1 (h : RowExpTests_At q j₀ E 𝔪 𝔟 ρ m g ℰ k K r ω J i H0 p ν₀ ν)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (Z : Site l → ℝ) :
    stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X1 q 𝔪 𝔟 m.im (gridTime g (k J))) i Z =
      diagonal fun x =>
        ((rowExpTests_row q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x (Z, p.2) : ℝ) : ℂ) := by
  unfold stageObsFnE rowExpTests_X1
  rw [rt_local h]
  refine congrArg _ (funext fun x => ?_)
  rw [rt_wt_branch h𝔪 hY]
  unfold rowExpTests_row rowExpColumn_F
  rw [div_one]

/-- The fourth observable at a node before the stop, on a stage started at or after `j₀`. -/
theorem rowExpTests_obs2 (h : RowExpTests_At q j₀ E 𝔪 𝔟 ρ m g ℰ k K r ω J i H0 p ν₀ ν)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (hj : j₀ ≤ gridTime g (k J)) (Z : Site l → ℝ) :
    stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X2 q j₀ 𝔪 𝔟 m.im (gridTime g (k J))) i Z =
      diagonal fun x =>
        ((rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x (Z, p.2) : ℝ) : ℂ) := by
  unfold stageObsFnE rowExpTests_X2
  rw [rt_local h, ite_eq_left_of_eq_true _ _ (eq_true hj)]
  refine congrArg _ (funext fun x => ?_)
  rw [rt_wt_branch h𝔪 hY, rowExpTests_time_eq H0 E h𝔪 hY ν (Z, p.2)]
  rfl

/-- The observable of `Z_h` at a node before the stop. -/
theorem rowExpTests_obs3 (h : RowExpTests_At q j₀ E 𝔪 𝔟 ρ m g ℰ k K r ω J i H0 p ν₀ ν)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (Z : Site l → ℝ) :
    stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 𝔟 m.im (gridTime g (k J))) i Z =
      diagonal fun _ => ((rowExpTests_κ 𝔪 𝔟 *
        (1 + rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p p)⁻¹ *
        rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p (Z, p.2) : ℝ) : ℂ) := by
  unfold stageObsFnE rowExpTests_X3
  rw [rt_local h, h.data]
  have e1 := rt_Z_branch (q := q) (𝔟 := 𝔟) (H0 := H0) (E := E) (ν := ν) (p := p) h𝔪 hY
    (gridTime g (k J)) Z
  have e2 := rt_Z_branch (q := q) (𝔟 := 𝔟) (H0 := H0) (E := E) (ν := ν) (p := p) h𝔪 hY
    (gridTime g (k J)) p.1
  rw [e1]
  change (diagonal fun _ : Site l => ((rowExpTests_κ 𝔪 𝔟 * (1 + rowExpTests_Z q 𝔪 𝔟 m.im
    (gridTime g (k J)) (baseBranch H0 E (1 / 𝔪) m.im ν (p.1, p.2)))⁻¹ * _ : ℝ) : ℂ)) = _
  rw [e2]

omit Ωs n in
/-- The slice of a function with a cap is smooth. -/
private theorem rt_slice {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {F : (Site l → ℝ) × ℝ → ℂ} {K : ℝ} (hF : branchStep_cap W F K) (hp : p ∈ W) :
    ContDiffAt ℝ 3 (fun Z => F (Z, p.2)) p.1 :=
  (show ContDiffAt ℝ 3 F (p.1, p.2) from hF.2.1.contDiffAt (hW.mem_nhds hp)).comp p.1
    (contDiffAt_id.prodMk contDiffAt_const)

omit Ωs n in
/-- The noise of a constant multiple. -/
theorem rowExpTests_noise_mul (γ c : ℝ) (f : (Site l → ℝ) × ℝ → ℝ) {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) {K : ℝ} (hf : branchStep_cap W f K) (hp : p ∈ W) :
    ∑ y, ‖noiseCoef γ (fun x => ((c * f x : ℝ) : ℂ)) p y‖ ^ 2 =
      c ^ 2 * ∑ y, ‖noiseCoef γ (fun x => ((f x : ℝ) : ℂ)) p y‖ ^ 2 := by
  have hs := rt_slice hW (rowExpStep_ofReal hW hf) hp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (fun Z => ((c * f (Z, p.2) : ℝ) : ℂ)) = fun Z => (c : ℂ) * ((f (Z, p.2) : ℝ) : ℂ) :=
    funext fun Z => Complex.ofReal_mul _ _
  have hd : DifferentiableAt ℝ (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1 :=
    hs.differentiableAt (by norm_num)
  simp only [noiseCoef]
  rw [e, fderiv_const_mul hd]
  simp only [_root_.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

omit Ωs n in
/-- The generator of a constant multiple. -/
theorem rowExpTests_gen_mul (γ c : ℝ) (f : (Site l → ℝ) × ℝ → ℝ) {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) {K : ℝ} (hf : branchStep_cap W f K) (hp : p ∈ W) :
    gen γ (fun x => ((c * f x : ℝ) : ℂ)) p = c * gen γ (fun x => ((f x : ℝ) : ℂ)) p := by
  have hs : ContDiffAt ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1 :=
    (rt_slice hW (rowExpStep_ofReal hW hf) hp).of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have e1 : (fun s => ((c * f (p.1, s) : ℝ) : ℂ)) = fun s => (c : ℂ) * ((f (p.1, s) : ℝ) : ℂ) :=
    funext fun s => Complex.ofReal_mul _ _
  have e2 : (fun Z => ((c * f (Z, p.2) : ℝ) : ℂ)) = (c : ℂ) • fun Z => ((f (Z, p.2) : ℝ) : ℂ) :=
    funext fun Z => Complex.ofReal_mul _ _
  simp only [gen]
  rw [e1, e2, deriv_const_mul_field, iteratedFDeriv_const_smul_apply hs, mul_add, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.smul_apply, smul_eq_mul]
  ring

/-- The observables at a node before the stop are diagonal with real entries, with caps `8K` and
noises at most `𝔟^{−d/40} + 81κ²`. -/
theorem rowExpTests_obs (h : RowExpTests_At q j₀ E 𝔪 𝔟 ρ m g ℰ k K r ω J i H0 p ν₀ ν)
    (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (hY : 0 < m.im) (hJi : k J ≤ i)
    (hκ0 : 0 ≤ rowExpTests_κ 𝔪 𝔟) (hκ1 : rowExpTests_κ 𝔪 𝔟 ≤ 1) :
    ∀ X ∈ rowExpTests_list l q j₀ 𝔪 𝔟 m.im (gridTime g (k J)),
      ∃ f : Site l → (Site l → ℝ) × ℝ → ℝ,
        (∀ Z, stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J X i Z =
          diagonal fun x => ((f x (Z, p.2) : ℝ) : ℂ)) ∧
        (∀ x, branchStep_cap {y | ‖y.1 - p.1‖ + |y.2 - p.2| < r} (f x) (8 * K)) ∧
        ∀ x, ∑ y, ‖noiseCoef (1 / 𝔪) (fun z => ((f x z : ℝ) : ℂ)) p y‖ ^ 2 ≤
          𝔟 ^ (-(dExp / 40)) + 81 * rowExpTests_κ 𝔪 𝔟 ^ 2 := by
  have hK0 : 0 ≤ K := h.high_cap.1
  have hb0 : 0 ≤ 𝔟 ^ (-(dExp / 40)) := Real.rpow_nonneg h𝔟.le _
  have hκ2 : 0 ≤ 81 * rowExpTests_κ 𝔪 𝔟 ^ 2 := by positivity
  have hW := h.branch.1
  intro X hX
  simp only [rowExpTests_list, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl
  · exact ⟨_, rowExpTests_obs1 h h𝔪 hY, fun x => be_cap_mono (h.row_cap x) (by linarith),
      fun x => (h.row_noise x).trans (by linarith)⟩
  · by_cases hj : j₀ ≤ gridTime g (k J)
    · have hj' : j₀ ≤ p.2 := by
        rw [h.point]
        exact hj.trans (stb_time_mono g hJi)
      exact ⟨_, rowExpTests_obs2 h h𝔪 hY hj,
        fun x => be_cap_mono (h.fourth_cap (by linarith) x) (by linarith),
        fun x => (h.fourth_noise hj' x).trans (by linarith)⟩
    · refine ⟨fun _ _ => 0, fun Z => ?_, fun x => be_cap_const (by simpa using hK0), fun x => ?_⟩
      · unfold stageObsFnE rowExpTests_X2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
        simp
      · refine le_trans (le_of_eq ?_) (add_nonneg hb0 hκ2)
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [noiseCoef]
  · set z₀ := rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p p with hz₀
    have hz0 : 0 ≤ z₀ := h.high_nonneg
    have hz1 : (1 + z₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hz2 : 0 ≤ (1 + z₀)⁻¹ := inv_nonneg.2 (by linarith)
    set c := rowExpTests_κ 𝔪 𝔟 * (1 + z₀)⁻¹ with hc
    have hc0 : 0 ≤ c := mul_nonneg hκ0 hz2
    have hc1 : c ≤ 1 := (mul_le_of_le_one_right hκ0 hz1).trans hκ1
    refine ⟨fun _ x => c * rowExpTests_high q H0 E 𝔪 𝔟 m.im (gridTime g (k J)) ν p x,
      fun Z => rowExpTests_obs3 h h𝔪 hY Z, fun x => ?_, fun x => ?_⟩
    · have h1 := be_cap_mul hW (be_cap_const (U := {y : (Site l → ℝ) × ℝ |
        ‖y.1 - p.1‖ + |y.2 - p.2| < r}) (c := c) (T := 1)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1)) h.high_cap
      exact be_cap_mono h1 (by linarith)
    · rw [rowExpTests_noise_mul (1 / 𝔪) c _ hW h.high_cap h.mem]
      refine le_trans (mul_le_mul_of_nonneg_left h.high_noise (sq_nonneg c)) ?_
      have h2 : (1 + z₀)⁻¹ * z₀ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by linarith)]
        linarith
      have h3 : ((1 + z₀)⁻¹ * z₀) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hz2 hz0) h2
      calc c ^ 2 * (9 * z₀) ^ 2 = 81 * rowExpTests_κ 𝔪 𝔟 ^ 2 * ((1 + z₀)⁻¹ * z₀) ^ 2 := by
            rw [hc]; ring
        _ ≤ 81 * rowExpTests_κ 𝔪 𝔟 ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 hκ2
        _ ≤ _ := by linarith

end NodeObs

/-! ### Causality and measurability of the tests -/

/-- The set of the row tests of the stage `j`. -/
def rowExpTests_set (q : RowExpTests_Par) (j₀ E 𝔪 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (tolχ : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (rowExpTests_stop q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k)
    (rowExpTests_list l q j₀ 𝔪 𝔟 m.im (gridTime g (k j)))
    (rowExpTests_list l q j₀ 𝔪 𝔟 m.im (gridTime g (k j))) (𝔟 ^ (-(dExp / 1000))) tolχ ω j}

/-- The row tests are causal: the tests of stage `j` read the corrections at joins `≤ j` only. -/
theorem rowExpTests_causal (q : RowExpTests_Par) (j₀ E 𝔪 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ)
    (g : GridNodes n) (k : ℕ → ℕ) (hk : StrictMono k) (tolχ : ℝ) :
    TestCausalE (rowExpTests_set (l := l) (Ωs := Ωs) q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g k tolχ) := by
  intro ℰ ℰ' j ω h
  obtain ⟨hB, hN⟩ := rt_node_causal E 𝔪 𝔟 ρ m g ℰ ℰ' k hk ω j h
  refine rt_stageTestOK_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k hk _ _ _ _ _ tolχ ω j (fun r hr => ?_)
    fun i hi hi' X => ?_
  · obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
    simp only [rowExpTests_stop, passDiagTests_stop, hR, hD]
  · obtain ⟨hR, hD⟩ := hN i hi hi'
    have hL : stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageLocalE E 𝔪 𝔟 ρ m g ℰ' k ω j i := by
      funext Z
      simp only [stageLocalE, hB, hR]
    funext Z
    simp only [stageObsFnE, hD, hL]

/-- The node condition of the row tests is measurable for the past at the node. -/
theorem rowExpTests_stop_measurable [∀ k, MeasurableSpace (Ωs k)] (q : RowExpTests_Par)
    (j₀ E 𝔪 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : Monotone k) (hℰ : CorrAdapted k ℰ) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | rowExpTests_stop q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i} := by
  have h0 := passDiagTests_stop_measurable E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k hk hℰ i
  obtain ⟨hs, hme⟩ := hℰ
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  obtain ⟨-, hG, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV i
  have hO := rowExpTests_cond_measurableSet (l := l) q j₀ 𝔪 𝔟 (gridTime g (k (lastJoin k i)))
    (gridTime g i) (gridTime g (i + 1)) (1 / (1 / 𝔪 * m.im))
    (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i))
  have e : {ω : GridSpace (Site l) n Ωs |
      rowExpTests_stop q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i} =
      {ω | passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i} ∩
        (fun ω => ((stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).G,
          (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).ν)) ⁻¹'
          {x : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
            rowExpTests_cond q j₀ 𝔪 𝔟 (gridTime g (k (lastJoin k i))) (gridTime g i)
              (gridTime g (i + 1)) ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
                x.1, x.2⟩} := by
    ext ω
    have hD := stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i
    have hc := rt_data_const E 𝔪 𝔟 ρ m g ℰ k ω i
    simp only [rowExpTests_stop, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, ← hD]
    rw [← hc]
  rw [e]
  exact h0.inter ((hG.prodMk hν) hO)

/-! ### The three rates -/

omit Ωs n l in
/-- The second-order sums with the cap `cV^e` of the squared Hessian and a mesh `V^{−A_g}`,
`A_g ≥ e + 14 + D_*`. -/
private theorem rt_chaos (DS e c : ℝ) (hDS : 0 ≤ DS) (hc : 0 < c) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ V mesh Ag num : ℝ, 𝔪 ^ 64 ≤ V → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      e + 14 + DS ≤ Ag → 0 ≤ num → num ≤ V →
      num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (c * V ^ e)) /
        (V ^ (-(4 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-DS) / 192 := by
  filter_upwards [eventually_ge_atTop (192 * 8 * c), eventually_ge_atTop (1 : ℝ)] with 𝔪 hK h1
  intro V mesh Ag num hV hmesh0 hmesh hAg hnum0 hnum
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h1 (by norm_num)
  have h𝔪V : 𝔪 ≤ V := h𝔪64.trans hV
  have hV1 : 1 ≤ V := h1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  have e1 : (V ^ (-(4 : ℝ))) ^ 2 = (V ^ (8 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast (V ^ (-(4 : ℝ))), ← Real.rpow_mul hV0.le,
      ← Real.rpow_natCast V 8, ← Real.rpow_neg hV0.le]
    norm_num
  set X := V ^ (e) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hV0 _
  have hbig : V ^ (13 : ℕ) * X * mesh ≤ V ^ (-(1 : ℝ) - DS) := by
    have h2 : V ^ (13 : ℕ) * X * V ^ (-Ag) ≤ V ^ (-(1 : ℝ) - DS) := by
      rw [hX, ← Real.rpow_natCast V 13, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      push_cast
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hmesh
      (mul_nonneg (pow_nonneg hV0.le _) hX0.le)) h2
  have hVDS : V ^ (-(1 : ℝ) - DS) ≤ 𝔪 ^ (-DS) * V⁻¹ := by
    rw [show -(1 : ℝ) - DS = -DS + -1 by ring, Real.rpow_add hV0, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪V (by linarith)) (inv_nonneg.2 hV0.le)
  have hsum : num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (c * X)) /
      (V ^ (-(4 : ℝ))) ^ 2)) ≤ 8 * c * (1 / 𝔪 ^ 2) * (V ^ (13 : ℕ) * X * mesh) := by
    rw [e1, div_inv_eq_mul]
    have h3 : num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (c * X)) * V ^ (8 : ℕ))) =
        num * (8 * c * (1 / 𝔪 ^ 2) * (V ^ (12 : ℕ) * X * mesh)) := by
      ring
    rw [h3]
    have h4 : 0 ≤ 8 * c * (1 / 𝔪 ^ 2) * (V ^ (12 : ℕ) * X * mesh) := by
      have := hX0.le
      positivity
    refine (mul_le_mul_of_nonneg_right hnum h4).trans (le_of_eq ?_)
    ring
  refine hsum.trans ?_
  have h4 : 8 * c * (1 / 𝔪 ^ 2) * (V ^ (13 : ℕ) * X * mesh) ≤
      8 * c * (1 / 𝔪 ^ 2) * (𝔪 ^ (-DS) * V⁻¹) :=
    mul_le_mul_of_nonneg_left (hbig.trans hVDS) (by positivity)
  refine h4.trans ?_
  have h5 : 8 * c * (1 / 𝔪 ^ 2) * V⁻¹ ≤ 1 / 192 := by
    have h6 : 192 * 8 * c ≤ V := hK.trans h𝔪V
    have h7 : (1 : ℝ) / 𝔪 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ h1
    have h8 : 8 * c * V⁻¹ ≤ 1 / 192 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 (by norm_num)]
      linarith
    calc 8 * c * (1 / 𝔪 ^ 2) * V⁻¹ = 8 * c * V⁻¹ * (1 / 𝔪 ^ 2) := by ring
      _ ≤ 8 * c * V⁻¹ * 1 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 1 / 192 := by rwa [mul_one]
  have h9 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  calc 8 * c * (1 / 𝔪 ^ 2) * (𝔪 ^ (-DS) * V⁻¹)
      = 𝔪 ^ (-DS) * (8 * c * (1 / 𝔪 ^ 2) * V⁻¹) := by ring
    _ ≤ 𝔪 ^ (-DS) * (1 / 192) := mul_le_mul_of_nonneg_left h5 h9
    _ = 𝔪 ^ (-DS) / 192 := by ring

omit Ωs n l in
/-- The primitives: with the bracket `𝔟^{−d/40} + 81κ²` per unit time over a stage of length at
most `2L₀` and the threshold `𝔟^{−d/1000}`, their failure is at most `𝔪^{−D_*}/192`. -/
private theorem rt_prim (DS L₀ Ab B₀ : ℝ) (hDS : 0 ≤ DS) (hL₀ : 0 < L₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 V : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 0 ≤ V → V ≤ 𝔪 ^ (2 * B₀ + 2) →
      3 * (2 * V * Real.exp (-(𝔟 ^ (-(dExp / 1000))) ^ 2 /
        (8 * ((𝔟 ^ (-(dExp / 40)) + 81 * rowExpTests_κ 𝔪 𝔟 ^ 2) * (2 * L₀))))) ≤
        𝔪 ^ (-DS) / 192 := by
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨𝔪₁, h𝔪₁, hlog⟩ := rowExpColumn_log 1 Ab (dExp * (23 / 1000)) (by linarith) (by positivity)
  filter_upwards [eventually_ge_atTop 𝔪₁, eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop
      (1312 * L₀ * (Real.log 1152 + (DS + 2 * B₀ + 2)) + 1)] with 𝔪 h1 h3 hΛ
  intro 𝔟 V h𝔟 h𝔪𝔟 hV0 hV
  have h𝔪0 : 0 < 𝔪 := by linarith
  set Λ := Real.log 𝔪 with hΛdef
  have hl0 : 0 ≤ Real.log 1152 := Real.log_nonneg (by norm_num)
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ 1312 * L₀ * (Real.log 1152 + (DS + 2 * B₀ + 2)) := by positivity
    linarith
  have hΛ0 : 0 < Λ := by linarith
  set X := 𝔟 ^ (-(dExp / 500)) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos h𝔟 _
  have htol : (𝔟 ^ (-(dExp / 1000))) ^ 2 = X := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    congr 1
    push_cast
    ring
  have hκ : rowExpTests_κ 𝔪 𝔟 ^ 2 = X / Λ ^ 2 := by rw [rowExpTests_κ, div_pow, htol]
  have h40 : 𝔟 ^ (-(dExp / 40)) ≤ X / Λ ^ 2 := by
    have h4 := hlog 𝔪 𝔟 h1 h𝔟 h𝔪𝔟
    have h5 : Λ ^ 2 ≤ 𝔟 ^ (dExp * (23 / 1000)) := by
      refine le_trans ?_ h4
      rw [one_mul]
      exact pow_le_pow_left₀ hΛ0.le (by linarith) 2
    rw [le_div_iff₀ (by positivity)]
    calc 𝔟 ^ (-(dExp / 40)) * Λ ^ 2 ≤ 𝔟 ^ (-(dExp / 40)) * 𝔟 ^ (dExp * (23 / 1000)) :=
          mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg h𝔟.le _)
      _ = X := by
          rw [← Real.rpow_add h𝔟, hX]
          congr 1
          ring
  set θ := 𝔟 ^ (-(dExp / 40)) + 81 * rowExpTests_κ 𝔪 𝔟 ^ 2 with hθ
  have hθ0 : 0 < θ := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h𝔟 _) (by positivity)
  have hθle : θ ≤ 82 * (X / Λ ^ 2) := by rw [hθ, hκ]; linarith
  have hbig : Real.log 1152 + (DS + 2 * B₀ + 2) * Λ ≤ X / (8 * (θ * (2 * L₀))) := by
    have h5 : Λ ^ 2 / (1312 * L₀) ≤ X / (8 * (θ * (2 * L₀))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : θ * Λ ^ 2 ≤ 82 * X := by
        have := mul_le_mul_of_nonneg_right hθle (sq_nonneg Λ)
        rwa [mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
      have := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 16 * L₀ by positivity)
      linarith
    refine le_trans ?_ h5
    rw [le_div_iff₀ (by positivity)]
    have h6 : Real.log 1152 + (DS + 2 * B₀ + 2) * Λ ≤ (Real.log 1152 + (DS + 2 * B₀ + 2)) * Λ := by
      nlinarith
    calc (Real.log 1152 + (DS + 2 * B₀ + 2) * Λ) * (1312 * L₀)
        ≤ (Real.log 1152 + (DS + 2 * B₀ + 2)) * Λ * (1312 * L₀) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = 1312 * L₀ * (Real.log 1152 + (DS + 2 * B₀ + 2)) * Λ := by ring
      _ ≤ Λ * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ0.le
      _ = Λ ^ 2 := by ring
  have hexp : Real.exp (-X / (8 * (θ * (2 * L₀)))) ≤ 𝔪 ^ (-(DS + 2 * B₀ + 2)) / 1152 := by
    rw [neg_div]
    refine (Real.exp_le_exp.2 (neg_le_neg hbig)).trans (le_of_eq ?_)
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1152),
      Real.rpow_def_of_pos h𝔪0, show Real.log 𝔪 * -(DS + 2 * B₀ + 2) =
        -((DS + 2 * B₀ + 2) * Real.log 𝔪) by ring]
    ring
  rw [htol]
  have h4 : 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(DS + 2 * B₀ + 2)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪0]
    congr 1
    ring
  calc 3 * (2 * V * Real.exp (-X / (8 * (θ * (2 * L₀)))))
      ≤ 3 * (2 * 𝔪 ^ (2 * B₀ + 2) * (𝔪 ^ (-(DS + 2 * B₀ + 2)) / 1152)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le
          (mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _))
    _ = 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(DS + 2 * B₀ + 2)) / 192 := by ring
    _ = 𝔪 ^ (-DS) / 192 := by rw [h4]

omit Ωs n l in
/-- The scale `κ` is in `[0, 1]` for `𝔪 ≥ 3`. -/
theorem rowExpTests_κ_mem {𝔪 𝔟 : ℝ} (h𝔪 : 3 ≤ 𝔪) (h𝔟 : 1 ≤ 𝔟) :
    0 < rowExpTests_κ 𝔪 𝔟 ∧ rowExpTests_κ 𝔪 𝔟 ≤ 1 := by
  have h1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h2 : 𝔟 ^ (-(dExp / 1000)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num [dExp])
  refine ⟨div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith), ?_⟩
  rw [rowExpTests_κ, div_le_one (by linarith)]
  linarith

omit Ωs n l in
/-- `V^{2ek} = ((V^e)^k)²`. -/
private theorem rt_pow {V : ℝ} (hV : 0 < V) (e : ℝ) (kk : ℕ) :
    V ^ (2 * (e * kk)) = ((V ^ e) ^ kk) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hV.le, ← Real.rpow_mul hV.le]
  congr 1
  push_cast
  ring

/-! ### The probability of the tests -/

/-- The row tests (§14.5): causal in the corrections, measurable for the past at the end of the
stage, and failing with conditional probability at most `𝔪^{−D_*}/64` given the past at its
start. -/
theorem rowExpTests_prob (c₀ C₀ Ab B₀ Cp L₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (hL₀ : 0 < L₀) (q : RowExpTests_Par)
    (hq : q.OK Ab B₀ (2 * (Ab * (2 * B₀ + 64)))) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (j₀ E aρ CP C Δ Cc Ag : ℝ) (N : ℕ) (k : ℕ → ℕ),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k → 19 ≤ aρ → Δ ≤ 1 / 4 →
      StepTestsE (l := l) 𝔪 q.DS P k N
        (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
        (rowExpTests_set q j₀ E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g k
          (((l : ℝ) ^ 2) ^ (-(4 : ℝ)))) := by
  obtain ⟨Cd, A, c, kk, hCd, hA, hc, hat⟩ := rowExpTests_at c₀ C₀ Ab B₀ Cp hc₀ hC₀ hAb hB₀ hCp q hq
  have hDS := hq.DS_nonneg
  set e₀ := A + q.DS + 9 with he₀
  have he₀0 : 0 ≤ e₀ := by linarith
  have hcc : 0 < (8 * (c * (Cd + 18) ^ kk)) ^ 2 := by positivity
  refine ⟨2 * (e₀ * kk) + 14 + q.DS, ?_⟩
  filter_upwards [hat, rt_chaos q.DS (2 * (e₀ * kk)) _ hDS hcc,
    rt_prim q.DS L₀ Ab B₀ hDS hL₀ hAb hB₀,
    eventually_ge_atTop (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)), eventually_ge_atTop (16 : ℝ)]
    with 𝔪 hnode hchaos hprim hC12 h16
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ P _ g j₀ E aρ CP C Δ Cc Ag N k hAg
    hmesh hdiv haρ hΔ
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hk : StrictMono k := hdiv.1
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  obtain ⟨hκ0, hκ1⟩ := rowExpTests_κ_mem (𝔪 := 𝔪) (by linarith) h𝔟1.le
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  have hl2 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos (h𝔪1.trans h𝔪V)
  refine ⟨rowExpTests_causal q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g k hk _, fun ℰ hℰ => ?_⟩
  have hadapt : CorrAdapted k ℰ := hℰ.1
  have hs := hadapt.1
  have hme := hadapt.2
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV' : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  set OK := rowExpTests_stop q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k with hOKdef
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    rowExpTests_stop_measurable q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k hk.monotone hadapt i
  set L : ℕ → List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) := fun j =>
    rowExpTests_list l q j₀ 𝔪 𝔟 m.im (gridTime g (k j)) with hL
  have hobs : ∀ j, ∀ X ∈ L j, stepTestProb_ObsBorel X := fun j =>
    rowExpTests_list_borel q j₀ 𝔪 𝔟 m.im (gridTime g (k j))
  have hobsE : ∀ ω j X i, stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i =
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i := fun ω j X i => by
    funext Z
    rw [stageObsFn_eq_E, hcorr]
  -- the set of the tests as the tests of the one-cell family
  have hset : ∀ j, rowExpTests_set q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g k (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ℰ j =
      {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k OK (L j) (L j) (𝔟 ^ (-(dExp / 1000)))
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j} := fun j => by
    ext ω
    simp only [rowExpTests_set, Set.mem_ofPred_eq, StageTestOK, StageTestOKE, stageObsFn_eq_E,
      hcorr, hOKdef, hL]
  set θ : ℝ := 𝔟 ^ (-(dExp / 40)) + 81 * rowExpTests_κ 𝔪 𝔟 ^ 2 with hθ
  have hθ0 : 0 < θ := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h𝔟0 _) (by positivity)
  set K₁ : ℝ := c * rowExpStep_S Cd A q.DS ((l : ℝ) ^ 2) ^ kk with hK₁
  set r := rowExpStep_rad Cd A q.DS ((l : ℝ) ^ 2) ρ with hr
  -- the observables at the nodes before the stop
  have hpt : ∀ j < N, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ X ∈ L j,
      ∃ (W : Set ((Site l → ℝ) × ℝ)) (f : Site l → (Site l → ℝ) × ℝ → ℝ), IsOpen W ∧
        (gridX g (1 / 𝔪) i ω, gridTime g i) ∈ W ∧
        (∀ Z, stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z =
          diagonal fun x => ((f x (Z, gridTime g i) : ℝ) : ℂ)) ∧
        (∀ x, branchStep_cap W (fun y => ((f x y : ℝ) : ℂ)) (8 * K₁)) ∧
        ∀ x, ∑ y, ‖noiseCoef (1 / 𝔪) (fun z => ((f x z : ℝ) : ℂ))
          (gridX g (1 / 𝔪) i ω, gridTime g i) y‖ ^ 2 ≤ θ := by
    intro j hj ω i hji hib X hX
    have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
    have hτ := stepTestProb_stop_le (OK ω) k j
    have hij : i < k (j + 1) := by omega
    have hok : OK ω i := by
      have h := stepTestProb_stop_ok (OK ω) k j (r := i - k j) (by omega)
      rwa [show k j + (i - k j) = i by omega] at h
    obtain ⟨htimes, -⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hl2
    obtain ⟨ht0, ht1, -⟩ := htimes i hji hij
    obtain ⟨H0, p, ν₀, ν, hN⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g j₀ E aρ CP
      C Δ ℰ k hk hs haρ hΔ ω j i hji hij ht0 ht1 hok
    obtain ⟨f, h1, h2, h3⟩ := rowExpTests_obs hN h𝔪0 h𝔟0 hY hji hκ0.le hκ1 X hX
    have hp := hN.point
    have hm := hN.mem
    subst hp
    exact ⟨_, f, hN.branch.1, hm, fun Z => by rw [hobsE]; exact h1 Z,
      fun x => rowExpStep_ofReal hN.branch.1 (h2 x), h3⟩
  -- the entries of the observables
  have hentry : ∀ {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ}
      {ω : GridSpace (Site l) n Ωs} {i j : ℕ} {f : Site l → (Site l → ℝ) × ℝ → ℝ},
      (∀ Z, stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z =
          diagonal fun x => ((f x (Z, gridTime g i) : ℝ) : ℂ)) → ∀ a b : Site l,
      (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b) =
        if a = b then fun Z => ((f a (Z, gridTime g i) : ℝ) : ℂ) else fun _ => 0 := by
    intro X ω i j f hf a b
    funext Z
    rw [hf Z]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_of_eq_true _ _ (eq_self a), diagonal_apply_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hab), diagonal_apply_ne _ hab]
  have hsm : ∀ j < N, ∀ X ∈ L j, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) ∧
      ∀ y y' : Site l,
        ‖iteratedFDeriv ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
          (gridX g (1 / 𝔪) i ω) ![Pi.single y 1, Pi.single y' 1]‖ ≤ 8 * K₁ := by
    intro j hj X hX ω i hji hib a b
    obtain ⟨W, f, hWo, hpW, hf, hcap, -⟩ := hpt j hj ω i hji hib X hX
    rw [hentry hf a b]
    by_cases hab : a = b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
      have hGp : ContDiffAt ℝ 3 (fun y => ((f a y : ℝ) : ℂ))
          ((gridX g (1 / 𝔪) i ω, gridTime g i) : (Site l → ℝ) × ℝ) :=
        (hcap a).2.1.contDiffAt (hWo.mem_nhds hpW)
      refine ⟨?_, fun y y' => ?_⟩
      · exact (hGp.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).comp (gridX g (1 / 𝔪) i ω)
          (contDiffAt_id.prodMk contDiffAt_const)
      · exact (stb_quad_le hWo (hcap a).2.1 hpW y y').trans
          ((hcap a).2.2 _ hpW 2 (by norm_num))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
      refine ⟨contDiffAt_const, fun y y' => ?_⟩
      rw [iteratedFDeriv_const_of_ne (by norm_num)]
      simpa using (hcap a).1
  have hd2 : ∀ j < N, ∀ X ∈ L j, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := fun j hj X hX ω i hji hib a b =>
    (hsm j hj X hX ω i hji hib a b).1
  have hd : ∀ j < N, ∀ X ∈ L j, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := fun j hj X hX ω i hji hib a b =>
    (hd2 j hj X hX ω i hji hib a b).differentiableAt (by norm_num)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hset j]
    exact stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK _ _
      _ _ j (fun i hi => gridPast_mono (ι := Site l) (Ωs := Ωs) hi.le _ (hOK i)) (hobs j) (hobs j)
      (hd j hj) (hd2 j hj)
  -- the brackets
  have hbr : ∀ X ∈ L j, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
    intro X hX ω i hji hib w
    obtain ⟨W, f, hWo, hpW, hf, hcap, hnoise⟩ := hpt j hj ω i hji hib X hX
    set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
    set D := fun y => stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y with hD
    have hDoff : ∀ y a b, a ≠ b → D y a b = 0 := by
      intro y a b hab
      change fderiv ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b) p.1
        (Pi.single y 1) = 0
      rw [hentry hf a b, ite_eq_right_of_eq_false _ _ (eq_false hab), fderiv_const_apply]
      rfl
    have hDdiag : ∀ y x, D y x x =
        fderiv ℝ (fun Z => ((f x (Z, p.2) : ℝ) : ℂ)) p.1 (Pi.single y 1) := by
      intro y x
      change fderiv ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z x x) p.1
        (Pi.single y 1) = _
      rw [hentry hf x x, ite_eq_left_of_eq_true _ _ (eq_self x)]
    have hD_mulVec : ∀ y (z : Site l → ℂ) x, (D y *ᵥ z) x = D y x x * z x := by
      intro y z x
      rw [mulVec, dotProduct]
      exact Finset.sum_eq_single x (fun b _ hb => by rw [hDoff y x b hb.symm, zero_mul])
        fun h => absurd (Finset.mem_univ x) h
    have hD_conj : ∀ y (z : Site l → ℂ) x, ((D y)ᴴ *ᵥ z) x = star (D y x x) * z x := by
      intro y z x
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_single x (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ x) h
      rw [conjTranspose_apply, hDoff y b x hb, star_zero, zero_mul]
    -- the bracket at a site
    have hsite : ∀ x, g.stepVarN (1 / 𝔪) i * ∑ y, ‖D y x x‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) := by
      intro x
      have hrem : 0 < remVar (1 / 𝔪) p.2 := mul_pos hγ (Real.exp_pos _)
      have hnc : ∀ y, ‖noiseCoef (1 / 𝔪) (fun z => ((f x z : ℝ) : ℂ)) p y‖ ^ 2 =
          remVar (1 / 𝔪) p.2 * ‖D y x x‖ ^ 2 := by
        intro y
        rw [noiseCoef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hrem.le, hDdiag]
      have h1 : remVar (1 / 𝔪) p.2 * ∑ y, ‖D y x x‖ ^ 2 ≤ θ := by
        rw [Finset.mul_sum]
        simp_rw [← hnc]
        exact hnoise x
      obtain ⟨-, hv⟩ := stb_stepVar g hγ.le i
      have h2 : 0 ≤ gridTime g (i + 1) - gridTime g i :=
        sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
      have h3 : 0 ≤ ∑ y, ‖D y x x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc g.stepVarN (1 / 𝔪) i * ∑ y, ‖D y x x‖ ^ 2
          ≤ remVar (1 / 𝔪) (gridTime g i) * (gridTime g (i + 1) - gridTime g i) *
              ∑ y, ‖D y x x‖ ^ 2 := mul_le_mul_of_nonneg_right hv h3
        _ = remVar (1 / 𝔪) p.2 * (∑ y, ‖D y x x‖ ^ 2) *
              (gridTime g (i + 1) - gridTime g i) := by
            rw [hp]
            ring
        _ ≤ θ * (gridTime g (i + 1) - gridTime g i) := mul_le_mul_of_nonneg_right h1 h2
    have hsum : ∀ (F : Site l → Site l → ℂ), (∀ y x, ‖F y x‖ = ‖D y x x‖ * ‖w x‖) →
        g.stepVarN (1 / 𝔪) i * ∑ y, ∑ x, ‖F y x‖ ^ 2 ≤
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ x, ‖w x‖ ^ 2 := by
      intro F hF'
      have h1 : ∑ y, ∑ x, ‖F y x‖ ^ 2 = ∑ x, (∑ y, ‖D y x x‖ ^ 2) * ‖w x‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by rw [hF', mul_pow]
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsite x) (sq_nonneg _)
    refine ⟨hsum (fun y x => (D y *ᵥ w) x) fun y x => ?_,
      hsum (fun y x => ((D y)ᴴ *ᵥ w) x) fun y x => ?_⟩
    · rw [hD_mulVec, norm_mul]
    · rw [hD_conj, norm_mul, norm_star]
  have hhess : ∀ X ∈ L j, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a a' y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i)
        (gridX g (1 / 𝔪) i ω) a a' y y'‖ ≤ 8 * K₁ := fun X hX ω i hji hib a a' y y' =>
    (hsm j hj X hX ω i hji hib a a').2 y y'
  obtain ⟨-, hT⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hl2
  have hfail := stb_stageFail (l := l) P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' h𝔪0 OK hOK
    (L j) (L j) (hobs j) (hobs j)
    (tol := 𝔟 ^ (-(dExp / 1000))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) (θ := θ) (T := 2 * L₀)
    (K := 8 * K₁) (M := 1 / 𝔪 * g.mesh) j (Real.rpow_pos_of_pos h𝔟0 _) (Real.rpow_pos_of_pos hV0 _)
    hθ0 (by linarith) hT (fun i => stb_stepVar_mesh g hγ.le i) (hd j hj) (hd2 j hj) hbr hhess
  change Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (rowExpTests_set q j₀ E 𝔪 𝔟 ρ CP
    C Δ Cp m g k (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ℰ j)ᶜ (𝔪 ^ (-q.DS) / 64)
  rw [hset j]
  refine stb_jfb_le ?_ hfail
  have hmesh0 : 0 ≤ g.mesh := by
    have h1 := (stb_stepVar_mesh g hγ.le 0)
    have h2 := (stb_stepVar g hγ.le 0).1
    exact nonneg_of_mul_nonneg_right (h2.trans h1) hγ
  have hkk : 0 ≤ e₀ * (kk : ℝ) := by positivity
  have hdraw : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-q.DS) / 192 := by
    have hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2 :=
      hC12.trans (le_self_pow₀ h𝔪1 (by norm_num))
    refine (stb_rate_draw (l := l) g h𝔪1 (DS := q.DS + 1) hC h𝔪V hmesh (by linarith)
      (by linarith) (k j) (k (j + 1))).trans ?_
    have h1 : 𝔪 ^ (-(q.DS + 1)) = 𝔪 ^ (-q.DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (192 : ℝ) ≤ 𝔪 * 12 by linarith)
      (Real.rpow_nonneg h𝔪0.le (-q.DS))
    linarith
  have hVB : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    congr 1
    push_cast
    ring
  have hprim' := hprim 𝔟 ((l : ℝ) ^ 2) h𝔟0 h𝔪𝔟 hV0.le hVB
  have hchaos' := hchaos ((l : ℝ) ^ 2) g.mesh Ag 3 hl2 hmesh0 hmesh hAg (by norm_num)
    (by linarith)
  have hK2 : (8 * (c * (Cd + 18) ^ kk)) ^ 2 * ((l : ℝ) ^ 2) ^ (2 * (e₀ * kk)) = (8 * K₁) ^ 2 := by
    have e1 := rt_pow hV0 e₀ kk
    rw [e1, hK₁, rowExpStep_S, ← he₀, mul_pow _ _ kk]
    ring
  rw [hK2] at hchaos'
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
  have hlen : (((L j).length : ℕ) : ℝ) = 3 := by
    simp [hL, rowExpTests_list]
  rw [hcard] at hdraw ⊢
  rw [hlen]
  have hfin : 𝔪 ^ (-q.DS) / 192 + 𝔪 ^ (-q.DS) / 192 + 𝔪 ^ (-q.DS) / 192 =
      𝔪 ^ (-q.DS) / 64 := by ring
  rw [← hfin]
  exact add_le_add (add_le_add hdraw hprim') hchaos'

end Anderson2D.Stage
