module

public import AndersonEdge.Stage.FourthTests
public import Anderson2D.Stage.FourthPath

/-!
# One grid step of the column fourth moments at the variance `γ` (§17.4 [sub:warm-4])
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

/-- The observable of order `n` of the stage tests of §17.4 [sub:warm-4] of the warm stage:
`∫D_xz² dc_z` for `n = 0`, `∫(δ_nρ_xz)^{4n}D_xz² dc_z / (1 + κβ)` for `n ≥ 1`. -/
def fourthPath_obs (p : FourthTests_Cst) (𝔪 γ : ℝ) (m : ℂ) (j₀ : ℝ) (n : ℕ) (d : RespData l) :
    Matrix (Site l) (Site l) ℂ :=
  fourthStep_obs (fourthTests_delta p.Bs p.K₀ n) n
    (if n = 0 then 0 else fourthTests_kappa 𝔪 γ m.im j₀) d

/-- The value of the observable of order `n` at `x`. -/
def fourthPath_X (p : FourthTests_Cst) (𝔪 γ : ℝ) (m : ℂ) (j₀ : ℝ) (n : ℕ) (d : RespData l)
    (x : Site l) : ℝ :=
  (fourthPath_obs p 𝔪 γ m j₀ n d x x).re

/-- `1 + κβ = B₄(s)` of (18.1) [eq:W19] at `β = Y²γe^{−s}`. -/
private theorem fourthPath_kappa_mul {γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (𝔪 j₀ s : ℝ) :
    1 + fourthTests_kappa 𝔪 γ Y j₀ * (Y ^ 2 * (γ * Real.exp (-s))) = rowB4 𝔪 j₀ s := by
  have he : Real.exp (-(s - j₀)) = Real.exp j₀ * Real.exp (-s) := by
    rw [← Real.exp_add]
    ring_nf
  rw [fourthTests_kappa, rowB4, he]
  have := hγ.ne'
  have := hY.ne'
  field_simp

/-- At the base data of a node the observable of order `n` is the column moment over the reference
level at the node time. -/
theorem fourthPath_X_base (p : FourthTests_Cst) (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ)
    {𝔪 γ : ℝ} {m : ℂ} (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (j₀ : ℝ) (n : ℕ)
    (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (x : Site l) :
    fourthPath_X p 𝔪 γ m j₀ n (baseData H0 E 𝔪 γ m.im q w) x =
      fourthStep_V (fourthTests_delta p.Bs p.K₀ n) n (baseData H0 E 𝔪 γ m.im q w) x /
        fourthPath_level 𝔪 j₀ q.2 n := by
  have hβ : (baseData H0 E 𝔪 γ m.im q w).β = m.im ^ 2 * (γ * Real.exp (-q.2)) := by
    simp only [baseData, remVar]
  have e : 1 + (if n = 0 then 0 else fourthTests_kappa 𝔪 γ m.im j₀) *
      (baseData H0 E 𝔪 γ m.im q w).β = fourthPath_level 𝔪 j₀ q.2 n := by
    unfold fourthPath_level
    split_ifs with h
    · ring
    · rw [hβ]
      exact fourthPath_kappa_mul hγ hY 𝔪 j₀ q.2
  unfold fourthPath_X fourthPath_obs fourthStep_obs
  rw [diagonal_apply_eq, Complex.ofReal_re, e]

/-- The primitive term of one grid step of the observable of order `n` of stage `J`. -/
def fourthPath_P (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (J : ℕ) (p : FourthTests_Cst) (j₀ : ℝ) (n' q : ℕ)
    (x : Site l) : ℝ :=
  (gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J
    (fun _ d => fourthPath_obs p 𝔪 γ m j₀ n' d)) ω q (q + 1) x x).re

/-- The second-order term of one grid step of the observable of order `n` of stage `J`. -/
def fourthPath_H (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (J : ℕ) (p : FourthTests_Cst) (j₀ : ℝ) (n' q : ℕ)
    (x : Site l) : ℝ :=
  let F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (fun _ d => fourthPath_obs p 𝔪 γ m j₀ n' d)
  let w : Site l → ℂ := fun y => ((drawAt ω q y : ℝ) : ℂ)
  (((g.stepVarN γ q / 2 : ℝ) : ℂ) *
    (w ⬝ᵥ (stageHess (F q) (gridX g γ q ω) x x *ᵥ w) -
      (stageHess (F q) (gridX g γ q ω) x x).trace)).re

/-- `‖x‖_{p,c} ≥ 0`. -/
private theorem fourthPath_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `C(2 + log 𝔪) ≤ 𝔪^{1/10}` for large `𝔪`. -/
private theorem fourthPath_log_small (C : ℝ) :
    ∀ᶠ 𝔪 : ℝ in atTop, C * (2 + Real.log 𝔪) ≤ 𝔪 ^ (1 / 10 : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 10 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-(1 / 10 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 := ((h2.const_mul (2 * C)).add (h1.const_mul C))
  rw [mul_zero, mul_zero, add_zero] at h3
  filter_upwards [h3.eventually_le_const (zero_lt_one' ℝ), eventually_gt_atTop (0 : ℝ)]
    with x hx h0
  have h4 : 0 < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos h0 _
  have e : C * (2 + Real.log x) = (2 * C * x ^ (-(1 / 10 : ℝ)) +
      C * (Real.log x / x ^ (1 / 10 : ℝ))) * x ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_neg h0.le]
    field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_right hx h4.le).trans_eq (one_mul _)

/-- The errors of the column drift are at most one for large `𝔪`. -/
private theorem fourthPath_err_small (C J : ℝ) (hJ : 0 ≤ J) :
    ∀ᶠ 𝔪 : ℝ in atTop, C * (𝔪 ^ (-(1 / 4 : ℝ)) + (𝔪 ^ (-(1 / 4 : ℝ))) ^ 2 +
      (1 + Real.log (2 * 𝔪)) * Real.sqrt (J / 𝔪 ^ (9 / 10 : ℝ))) ≤ 1 := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun x : ℝ => x ^ (-(9 / 20 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ (9 / 20 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).tendsto_div_nhds_zero
  have h4 := ((h1.add (h1.pow 2)).add
    (((h2.const_mul (1 + Real.log 2)).add h3).const_mul (Real.sqrt J))).const_mul C
  simp only [mul_zero, add_zero, zero_pow two_ne_zero] at h4
  filter_upwards [h4.eventually_le_const (zero_lt_one' ℝ), eventually_gt_atTop (0 : ℝ)]
    with x hx h0
  refine le_trans (le_of_eq ?_) hx
  have e : Real.sqrt (J / x ^ (9 / 10 : ℝ)) = Real.sqrt J * x ^ (-(9 / 20 : ℝ)) := by
    rw [Real.sqrt_div hJ, Real.rpow_neg h0.le, div_eq_mul_inv, Real.sqrt_eq_rpow (x ^ _),
      ← Real.rpow_mul h0.le]
    norm_num
  have e2 : Real.log x / x ^ (9 / 20 : ℝ) = Real.log x * x ^ (-(9 / 20 : ℝ)) := by
    rw [Real.rpow_neg h0.le, div_eq_mul_inv]
  rw [e, e2, Real.log_mul two_ne_zero h0.ne']
  ring

/-- The numerics of one grid step of §17.4 [sub:warm-4]: with `V ≥ 1`, `2C₁ < V²`, a mesh
`τ ≤ V^{−A_g}` with `A_g` large and a field increment `Z ≤ v^{5/12}`, `v ≤ τ`, the step stays in
the expansion ball and the remainder is at most `τ`. -/
private theorem fourthPath_num {V τ v C₁ A₁ a Ag Z : ℝ} (hV : 1 ≤ V) (hC₁ : 1 ≤ C₁)
    (hV2 : 2 * C₁ < V ^ 2) (hA₁ : 0 ≤ A₁) (hAg1 : 4 * (A₁ + 2) ≤ Ag)
    (hAg2 : 3 * (A₁ + a + 2) ≤ Ag) (hτ0 : 0 < τ) (hτ : τ ≤ V ^ (-Ag)) (hv0 : 0 < v)
    (hvτ : v ≤ τ) (hZ0 : 0 ≤ Z) (hZ : Z ≤ v ^ (5 / 12 : ℝ)) :
    Z + τ < 1 / C₁ * V ^ (-A₁) * V ^ (-a) ∧
      C₁ * V ^ A₁ * (Z ^ 3 + τ ^ (3 / 2 : ℝ)) ≤ τ := by
  have hV0 : 0 < V := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hτ1 : τ ≤ 1 := hτ.trans (Real.rpow_le_one_of_one_le_of_nonpos hV (by linarith))
  have hZτ : Z ≤ τ ^ (5 / 12 : ℝ) :=
    hZ.trans (Real.rpow_le_rpow hv0.le hvτ (by norm_num))
  have hττ : τ ≤ τ ^ (5 / 12 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (show (5 / 12 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have h512 : τ ^ (5 / 12 : ℝ) ≤ V ^ (-(A₁ + a + 2)) := by
    refine (Real.rpow_le_rpow hτ0.le hτ (by norm_num)).trans ?_
    rw [← Real.rpow_mul hV0.le]
    exact Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have hsplit : V ^ (-(A₁ + a + 2)) = V ^ (-A₁) * V ^ (-a) * (V ^ 2)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_neg hV0.le, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
    congr 1
    ring
  have hV2inv : 2 * (V ^ 2)⁻¹ < C₁⁻¹ := by
    have h1 : 0 < V ^ 2 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_lt_div_iff₀ h1 hC0]
    linarith
  have hP : 0 < V ^ (-A₁) * V ^ (-a) :=
    mul_pos (Real.rpow_pos_of_pos hV0 _) (Real.rpow_pos_of_pos hV0 _)
  constructor
  · calc Z + τ ≤ 2 * V ^ (-(A₁ + a + 2)) := by linarith [hττ.trans h512, hZτ.trans h512]
      _ = V ^ (-A₁) * V ^ (-a) * (2 * (V ^ 2)⁻¹) := by rw [hsplit]; ring
      _ < V ^ (-A₁) * V ^ (-a) * C₁⁻¹ := mul_lt_mul_of_pos_left hV2inv hP
      _ = 1 / C₁ * V ^ (-A₁) * V ^ (-a) := by ring
  · have h54 : Z ^ 3 ≤ τ ^ (5 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ hZ0 hZτ 3).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
      norm_num
    have h32 : τ ^ (3 / 2 : ℝ) ≤ τ ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
    have h14 : τ ^ (1 / 4 : ℝ) ≤ V ^ (-(A₁ + 2)) := by
      refine (Real.rpow_le_rpow hτ0.le hτ (by norm_num)).trans ?_
      rw [← Real.rpow_mul hV0.le]
      exact Real.rpow_le_rpow_of_exponent_le hV (by linarith)
    have e54 : τ ^ (5 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) * τ := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hτ0, Real.rpow_one]
    have hVA : V ^ A₁ * V ^ (-(A₁ + 2)) = (V ^ 2)⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_neg hV0.le, ← Real.rpow_add hV0]
      congr 1
      ring
    have h2C : C₁ * (2 * (V ^ 2)⁻¹) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hV2inv.le hC0.le
      rwa [mul_inv_cancel₀ hC0.ne'] at h
    have hVA0 : 0 ≤ V ^ A₁ := Real.rpow_nonneg hV0.le _
    calc C₁ * V ^ A₁ * (Z ^ 3 + τ ^ (3 / 2 : ℝ))
        ≤ C₁ * V ^ A₁ * (2 * (V ^ (-(A₁ + 2)) * τ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0.le hVA0)
          have h := mul_le_mul_of_nonneg_right h14 hτ0.le
          rw [← e54] at h
          linarith
      _ = C₁ * (2 * (V ^ A₁ * V ^ (-(A₁ + 2)))) * τ := by ring
      _ = C₁ * (2 * (V ^ 2)⁻¹) * τ := by rw [hVA]
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right h2C hτ0.le
      _ = τ := one_mul _

/-- `0 ≤ E_b` of the column estimate at positive masses. -/
private theorem fourthPath_colE_nonneg (d : RespData l) (hmass : ∀ x, 0 < d.mass x)
    (b : Site l → ℝ) (a : Site l) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ colE d 2 b a T :=
  mul_nonneg (Real.rpow_nonneg hT _)
    (add_nonneg (fourthPath_wNorm_nonneg _ hmass _) (Real.sqrt_nonneg _))

/-- One grid step of the column moments of §17.4 [sub:warm-4] of the warm stage along stage `J`: at
a node `k_J ≤ q < k_{J+1}` under the stop, with the draws of the step bounded, the state at `q + 1`
is a positive solution and every observable `X` moves by at most `Δs·G + P + H`, with `P`, `H` the
primitive and second-order test terms; here `G ≤ 6(3 + √J + J) + 2`, and for `l ≥ 100` under
`J₀ ≤ B_* + 2` and `X ≤ 1` at every `x`, `G ≤ 17 − 2lX`. -/
theorem fourthPath_step (p : FourthTests_Cst) (hp : p.OK) (c₀ C₀ Ab B₀ Cp aρ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E CP C Δ Ag j₀ : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₀ ≤ Ag →
      g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    ∀ (ω : GridSpace (Site l) n Ωs) (J q : ℕ), k J ≤ q → q < k (J + 1) → q < n →
      gridTime g q ≤ 60 * Real.log 𝔪 → gridTime g (q + 1) ≤ 60 * Real.log 𝔪 →
      fourthTests_stop p E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp j₀ m g (oneCell ℰ) k ω q →
      (∀ y, |drawAt ω q y| ≤ g.stepVarN γ q ^ (-(1 / 12 : ℝ))) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J q
    let d' := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (q + 1)
    RootState d' ∧
    ∀ n' : ℕ, n' = 0 ∨ 100 ≤ n' ∧ n' ≤ p.lmax → ∀ x : Site l,
      fourthPath_X p 𝔪 γ m j₀ n' d' x ≤ fourthPath_X p 𝔪 γ m j₀ n' d x +
          (gridTime g (q + 1) - gridTime g q) * fourthPath_Gmax p.J +
          fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x +
          fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x ∧
      (100 ≤ n' → d.J 0 ≤ p.Bs + 2 →
        (∀ z, fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n' d z ≤
          rowB4 𝔪 j₀ (gridTime g q)) →
        fourthPath_X p 𝔪 γ m j₀ n' d' x ≤ fourthPath_X p 𝔪 γ m j₀ n' d x +
          (gridTime g (q + 1) - gridTime g q) * (17 - 2 * n' * fourthPath_X p 𝔪 γ m j₀ n' d x) +
          fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x +
          fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x) := by
  obtain ⟨hBs, hJ0, hDS, hδR, hζm, hbS, hbS1⟩ := id hp
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = Ab * (2 * B₀ + 64) := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [ha_def]
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := fourthStep_expand (4 / 3) (by norm_num) p.lmax
  obtain ⟨_, _, _, Agq, -, -, -, -, hpath⟩ :=
    passDiagPath_step c₀ C₀ Ab B₀ Cp aρ hc₀ hC₀ hAb hB₀ hCp haρ
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  obtain ⟨Cs1, hCs1, hdrift⟩ :=
    fourthStep_drift (4 / 3) a (4 + Real.sqrt p.J + 2 * p.J) (by norm_num) ha
  obtain ⟨Cs2, hCs2, hdrift1⟩ := fourthStep_drift_one (4 / 3) a (by norm_num) ha
  have herr := fourthTests_err (4 / 3) a Ab p.J p.δR p.ζm p.bS p.DS p.lmax
    (fourthTests_delta p.Bs p.K₀) (by norm_num) ha (lt_of_lt_of_le one_pos hAb) hJ0 hδR hζm hbS
    hbS1 hDS (fun n => (fourthTests_delta_mem hBs p.K₀ n).1.le)
  refine ⟨max Agq (max (4 * (A₁ + 2)) (3 * (A₁ + aρ + 2))), ?_⟩
  filter_upwards [fourthTests_stageNode p c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, hpath, herr,
    fourthPath_log_small C₀, fourthPath_err_small (Cs1 + Cs2) p.J hJ0.le,
    eventually_ge_atTop c₀⁻¹, eventually_gt_atTop (2 * C₁), eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).eventually_ge_atTop p.J]
    with 𝔪 hnode hpath𝔪 herr𝔪 hlog hsmall h𝔪c h𝔪C h𝔪2 h𝔪J
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ g E CP C Δ Ag j₀ ℰ k hk
    hs hΔ hAg hmesh ω J q hJq hqJ hqn hs0 hs1 hstop hdraw ρ d d'
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  -- the library estimates are applied at the variance `1/𝔪` and the shifted time
  obtain ⟨γu, hγu_def⟩ : ∃ γu : ℝ, γu = 1 / 𝔪 := ⟨_, rfl⟩
  have hγu : 0 < γu := by
    rw [hγu_def]
    exact one_div_pos.2 h𝔪0
  have hγu1 : γu ≤ 1 := by
    rw [hγu_def, div_le_one h𝔪0]
    exact h𝔪1
  have hγγu : γ ≤ γu := by
    rw [hγu_def, le_div_iff₀ h𝔪0]
    exact hγ𝔪
  have hγ1 : γ ≤ 1 := hγγu.trans hγu1
  obtain ⟨τL, hτL⟩ : ∃ τL : ℝ, τL = Real.log (1 / (𝔪 * γ)) := ⟨_, rfl⟩
  have hrv : ∀ s, remVar γu (s + τL) = remVar γ s := fun s => by
    rw [hγu_def, hτL]
    exact (remVar_shift h𝔪0 hγ hγ𝔪 s).2.symm
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have h𝔪64 : 𝔪 ^ 64 ≤ V := by
    calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * V) := by
          rw [hV]
          exact mul_le_mul_of_nonneg_left hl63 h𝔪0.le
      _ = (γ * 𝔪) * V := by ring
      _ ≤ V := mul_le_of_le_one_left (by rw [hV]; exact sq_nonneg _) hγ𝔪
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num : (64 : ℕ) ≠ 0)).trans h𝔪64
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  have hC₁V : 2 * C₁ < V ^ 2 :=
    h𝔪C.trans_le (h𝔪V.trans (le_self_pow₀ hV1 two_ne_zero))
  have hY9 : m.im ≤ 𝔪 ^ (1 / 10 : ℝ) := hYhi.trans hlog
  have hYm : m.im ≤ 𝔪 := by
    refine hY9.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 / 10 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  -- the node
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have htq : 0 ≤ gridTime g q := stb_time_nonneg g q
  obtain ⟨ν₀, hν, hP, hdat, hN⟩ := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n
    Ωs g E aρ CP C Δ Cp j₀ ℰ k hk hs haρ hΔ hCp ω J q hJq hqJ htq hs0 hstop
  have hρV : ρ = V ^ (-aρ) := by rw [hV]
  rw [← hγu_def, ← hτL, ← ha_def, ← hV, ← hρV] at hP
  have hrootE : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω q = some ν₀ := by
    rw [← hcorr, ← stageRoot_eq_E]
    exact hν
  have hrun : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω J q = some ν₀ := by
    rw [stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J q hJq hqJ, hrootE]
  have hpass : passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω q := by
    refine ⟨by rw [hrootE]; rfl, ?_⟩
    rw [stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω q]
    exact hstop.2.1
  obtain ⟨ν, ν', hν1, hbs, hRS', -, -⟩ := hpath𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi
    hre n Ωs g E CP C Δ Ag ℰ k hk hs hΔ ((le_max_left _ _).trans hAg) hmesh ω J q hJq hqJ hqn
    htq hs0 hs1 hpass hdraw
  obtain rfl : ν = ν₀ := Option.some.inj (hν1.symm.trans hrootE)
  have hrun' : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (q + 1) = some ν' := by
    rw [stageRunE_succ E 𝔪 γ 𝔟 ρ m g ℰ k ω J q hJq, hrun]
    exact hbs
  obtain ⟨H0, hH0⟩ : ∃ H0, H0 = stageBaseE m.im ℰ ω (J + 1) := ⟨_, rfl⟩
  rw [← hH0] at hP hbs hRS'
  obtain ⟨P0, hP0⟩ : ∃ P0 : (Site l → ℝ) × ℝ, P0 = (gridX g γ q ω, gridTime g q + τL) :=
    ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1 : (Site l → ℝ) × ℝ,
      P1 = (gridX g γ (q + 1) ω, gridTime g (q + 1) + τL) := ⟨_, rfl⟩
  rw [← hP0] at hP
  have hd : d = baseData H0 E 𝔪 γ m.im (gridX g γ q ω, gridTime g q) ν := by
    simp only [d, stageRunDataE, hrun, Option.getD_some, hH0]
  have hd' : d' = baseData H0 E 𝔪 γ m.im (gridX g γ (q + 1) ω, gridTime g (q + 1)) ν' := by
    simp only [d', stageRunDataE, hrun', Option.getD_some, hH0]
  have hdL : d = Anderson2D.Stage.baseData H0 E γu m.im P0 ν := by
    rw [hd, baseData_shift h𝔪0 hγ, hP0, hγu_def, hτL]
  have hdL' : d' = Anderson2D.Stage.baseData H0 E γu m.im P1 ν' := by
    rw [hd', baseData_shift h𝔪0 hγ, hP1, hγu_def, hτL]
  have hbsL : baseStep H0 E γu ρ P1 ν = some ν' := by
    have h := (baseStep_shift h𝔪0 hγ H0 E m.im ρ (fourthPath_obs p 𝔪 γ m j₀ 0) ν
      (gridX g γ (q + 1) ω) (gridTime g (q + 1))).1
    rw [hP1, hγu_def, hτL, ← h]
    exact hbs
  have hRSd' : RootState d' := by
    rw [hd']
    exact hRS'
  refine ⟨hRSd', fun n' hn' x => ?_⟩
  have hn'max : n' ≤ p.lmax := by
    rcases hn' with rfl | h
    exacts [Nat.zero_le _, h.2]
  -- the branch at the node
  obtain ⟨hbranch, hpU, hνp, -, -, -⟩ := hbr l H0 E γu V ρ P0 ν hP.realSym hP.γ_pos hP.side_le
    hP.beta_le hP.root hP.inv hP.cap hP.ρ_pos hP.ρ_le
  obtain ⟨nu, hnu⟩ : ∃ nu, nu = stepTestBound_nu H0 E γu ρ ν := ⟨_, rfl⟩
  have hbranch' : IsBranch' H0 E γu nu (stepTestBound_U V ρ P0) := by
    rw [hnu]
    exact hbranch
  have hνp' : nu P0 = ν := by
    rw [hnu]
    exact hνp
  have hbase : Anderson2D.Stage.baseBranch H0 E γu m.im nu P0 = d := by
    rw [hdL]
    unfold Anderson2D.Stage.baseBranch
    rw [hνp']
  have hmassPos := passDiagNode_mass_pos hP.γ_pos hP.Y_pos (Y := m.im) hP.root
  have hRS : RootState d := by
    rw [hdL]
    exact passDiagNode_baseRoot hP.realSym hP.γ_pos hP.Y_pos P0 ν hP.root
  have hNd : fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g q)) d := by
    have h := hN
    rw [hdat, ← hH0] at h
    rw [hd]
    exact h
  have hInv : InvBound d (4 / 3) := by
    obtain ⟨-, -, eQ, -⟩ := passDiagCaps_base_eq H0 E γu hP.Y_pos P0 ν
    have h1 := (invBound_iff_opNormLe (branchData' H0 (1 / γu) E γu (fun _ => ν) P0) (4 / 3)
      (div_pos (mul_pos hP.γ_pos (Real.exp_pos _)) (one_div_pos.2 hP.γ_pos))
      (fun z => hP.root.2.2 z)).1 hP.inv
    rw [hdL]
    refine (invBound_iff_opNormLe _ (4 / 3) (hmassPos (0, 0)).1 fun z => (hmassPos z).2.1).2 ?_
    rw [show analyticQ (Anderson2D.Stage.baseData H0 E γu m.im P0 ν).G
      (Anderson2D.Stage.baseData H0 E γu m.im P0 ν).β = _ from eQ]
    exact h1
  have hPS : PolySize d 𝔟 a := by
    rw [hdL]
    exact hP.size
  have hBST : BranchState' H0 E γu m.im a (4 / 3) 𝔟 nu (stepTestBound_U V ρ P0) P0 :=
    ⟨hP.realSym, hP.γ_pos, hP.Y_pos, hP.one_lt, hbranch', hpU, by rw [hbase]; exact hInv,
      by rw [hbase]; exact hPS⟩
  -- the sizes of the state
  have hdm : d.m = 𝔪 / m.im := by
    rw [hd]
    simp only [baseData]
  have hdβ : d.β = m.im ^ 2 * (γ * Real.exp (-gridTime g q)) := by
    rw [hd]
    simp only [baseData, remVar]
  have hm9 : 𝔪 ^ (9 / 10 : ℝ) ≤ d.m := by
    rw [hdm, le_div_iff₀ hY]
    refine (mul_le_mul_of_nonneg_left hY9 (Real.rpow_nonneg h𝔪0.le _)).trans (le_of_eq ?_)
    rw [← Real.rpow_add h𝔪0, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
  have hβ1 : d.β ≤ 1 := by
    have h1 : m.im ^ 2 ≤ 𝔪 := by
      refine (pow_le_pow_left₀ hY.le hY9 2).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      have h := Real.rpow_le_rpow_of_exponent_le h𝔪1
        (show (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h
    have h2 : Real.exp (-gridTime g q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : γ * Real.exp (-gridTime g q) ≤ γ := mul_le_of_le_one_right hγ.le h2
    rw [hdβ]
    refine (mul_le_mul h1 h3 (mul_nonneg hγ.le (Real.exp_pos _).le) h𝔪0.le).trans ?_
    rw [mul_comm]
    exact hγ𝔪
  obtain ⟨hNJ, hNM, hNZ, -⟩ := id hNd
  have hJm : d.J 0 ≤ d.m := hNJ.trans (h𝔪J.trans hm9)
  obtain ⟨δn, hδn⟩ : ∃ δn : ℝ, δn = fourthTests_delta p.Bs p.K₀ n' := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Site l → ℝ, b = fun z => (δn * d.rho x z) ^ n' := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = fourthPath_level 𝔪 j₀ (gridTime g q) n' := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by
    rw [hT]
    exact fourthPath_one_le_level h𝔪0.le j₀ _ n'
  have hT0 : 0 < T := by linarith
  have hE : colE d 2 b x T ≤ 𝔪 ^ (-(1 / 4 : ℝ)) := by
    rw [hb, hδn]
    exact (herr𝔪 l d 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 hRS hInv (ha_def ▸ hPS) hNJ hm9 hβ1 hNZ n' hn'max x T hT1).2
  have hE0 : 0 ≤ colE d 2 b x T :=
    fourthPath_colE_nonneg d (fourthPath_root d hRS).2.1 b x hT0.le
  have h𝔟1 : 1 < 𝔟 := hP.one_lt
  have hlog𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1.le
  have herrall : ∀ Cs : ℝ, 0 ≤ Cs → Cs ≤ Cs1 + Cs2 →
      Cs * (colE d 2 b x T + colE d 2 b x T ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) ≤ 1 := by
    intro Cs h0 hle
    have h1 : Real.sqrt (d.J 0 / d.m) ≤ Real.sqrt (p.J / 𝔪 ^ (9 / 10 : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      exact div_le_div₀ hJ0.le hNJ (Real.rpow_pos_of_pos h𝔪0 _) hm9
    have h2 : 1 + Real.log 𝔟 ≤ 1 + Real.log (2 * 𝔪) := by
      linarith [Real.log_le_log h𝔟0 h𝔟2]
    have h3 : colE d 2 b x T + colE d 2 b x T ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) ≤ 𝔪 ^ (-(1 / 4 : ℝ)) +
          (𝔪 ^ (-(1 / 4 : ℝ))) ^ 2 +
          (1 + Real.log (2 * 𝔪)) * Real.sqrt (p.J / 𝔪 ^ (9 / 10 : ℝ)) :=
      add_le_add (add_le_add hE (pow_le_pow_left₀ hE0 hE 2))
        (mul_le_mul h2 h1 (Real.sqrt_nonneg _)
          (by linarith [Real.log_le_log h𝔟0 h𝔟2]))
    have h4 : 0 ≤ colE d 2 b x T + colE d 2 b x T ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) :=
      add_nonneg (add_nonneg hE0 (sq_nonneg _))
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    exact (mul_le_mul hle h3 h4 (by linarith)).trans hsmall
  -- the drift
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = if n' = 0 then 0 else fourthTests_kappa 𝔪 γ m.im j₀ := ⟨_, rfl⟩
  have hobs : ∀ e : RespData l, fourthPath_obs p 𝔪 γ m j₀ n' e = fourthStep_obs δn n' κ e := by
    intro e
    rw [hδn, hκ]
    rfl
  obtain ⟨X, hX⟩ : ∃ X : (Site l → ℝ) × ℝ → ℂ, X = fun q' =>
      fourthStep_obs δn n' κ (Anderson2D.Stage.baseBranch H0 E γu m.im nu q') x x := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    split_ifs
    · exact le_rfl
    · unfold fourthTests_kappa
      positivity
  have hδmem : 0 < δn ∧ δn ≤ 1 := by
    rw [hδn]
    exact fourthTests_delta_mem hBs p.K₀ n'
  have hTd : 1 + κ * d.β = T := by
    rw [hT, hκ]
    unfold fourthPath_level
    split_ifs
    · ring
    · rw [hdβ]
      exact fourthPath_kappa_mul hγ hY 𝔪 j₀ (gridTime g q)
  have hXd : fourthPath_X p 𝔪 γ m j₀ n' d x = fourthStep_V δn n' d x / T := by
    have h := fourthPath_X_base p H0 E hγ h𝔪0 hY j₀ n' (gridX g γ q ω, gridTime g q) ν x
    rw [← hd, ← hδn, ← hT] at h
    exact h
  have hcol := fourthPath_column p hp h𝔪0.le d hRS hNd hn' x
  rw [← hδn, ← hb, ← hT] at hcol
  have hKT : fourthStep_V δn n' d x + Warm.colI d 2 b x ≤
      (4 + Real.sqrt p.J + 2 * p.J) * (1 + κ * d.β) := by
    rw [hTd]
    exact hcol.2
  have hG1 : (gen γu X P0).re ≤ 6 * (3 + Real.sqrt p.J + p.J) + 1 := by
    have h := (hdrift l H0 E γu m.im 𝔟 δn κ nu (stepTestBound_U V ρ P0) P0 n' x hBST hδmem.1.le
      hκ0 (by rw [hbase]; exact hJm) (by rw [hbase, ← hb]; exact hKT)).1
    rw [hbase, ← hX, ← hb] at h
    change (gen γu X P0).re ≤ -(2 * (n' : ℝ)) * (fourthStep_V δn n' d x / (1 + κ * d.β)) +
      6 * (Warm.colI d 2 b x / (1 + κ * d.β)) + Cs1 * (colE d 2 b x (1 + κ * d.β) +
        colE d 2 b x (1 + κ * d.β) ^ 2 + (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) at h
    rw [hTd] at h
    have h1 : Warm.colI d 2 b x / T ≤ 3 + Real.sqrt p.J + p.J := by
      rw [div_le_iff₀ hT0]
      exact hcol.1
    have h2 : 0 ≤ (n' : ℝ) * (fourthStep_V δn n' d x / T) :=
      mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (fourthStep_V_nonneg _ _ _ (fun z => ((fourthPath_root d hRS).2.1 z).le) _)
          hT0.le)
    have h3 := herrall Cs1 hCs1.le (by linarith)
    linarith
  -- the expansion over the step
  have hτ := passDiagPath_time_step g q
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = gridTime g (q + 1) - gridTime g q := ⟨_, rfl⟩
  rw [← hτdef] at hτ
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = g.stepVarN γ q := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    have h : gridTime g q < gridTime g (q + 1) := by
      unfold gridTime
      refine g.strictMono (Fin.mk_lt_mk.2 ?_)
      omega
    linarith
  have hvdef : v = remVar γ (gridTime g q) - remVar γ (gridTime g (q + 1)) := by
    have e1 : gridTime g q = g.time (⟨q, hqn⟩ : Fin n).castSucc := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left hqn.le)
    have e2 : gridTime g (q + 1) = g.time (⟨q, hqn⟩ : Fin n).succ := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left hqn)
    rw [e1, e2, hv]
    unfold GridNodes.stepVarN GridNodes.stepVar
    rw [dite_eq_left hqn]
  have hv0 : 0 < v := by
    rw [hvdef]
    unfold remVar
    refine sub_pos.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hγ)
  have hvτ : v ≤ τ := by
    have h1 : Real.exp (-gridTime g q) - Real.exp (-gridTime g (q + 1)) ≤ τ := by
      have e : Real.exp (-gridTime g (q + 1)) = Real.exp (-gridTime g q) * Real.exp (-τ) := by
        rw [← Real.exp_add, hτdef]
        congr 1
        ring
      have h2 := Real.add_one_le_exp (-τ)
      have h3 : Real.exp (-gridTime g q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h4 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h5 : Real.exp (-gridTime g q) * (1 - Real.exp (-τ)) ≤ 1 * τ :=
        mul_le_mul h3 (by linarith) (by linarith) zero_le_one
      rw [e]
      linarith
    have h2 : 0 ≤ Real.exp (-gridTime g q) - Real.exp (-gridTime g (q + 1)) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
    rw [hvdef]
    unfold remVar
    rw [← mul_sub]
    exact (mul_le_of_le_one_left h2 hγ1).trans h1
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, w = drawAt ω q := ⟨_, rfl⟩
  have hZ : (fun y => P1.1 y - P0.1 y) = fun y => Real.sqrt v * w y := by
    rw [hP0, hP1, hv, hw]
    exact gridX_succ_sub g γ q hqn ω
  have hZn : ‖P1.1 - P0.1‖ ≤ v ^ (5 / 12 : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hv0.le _)).2 fun y => ?_
    have e : (P1.1 - P0.1) y = Real.sqrt v * w y := congrFun hZ y
    rw [e, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    have hdraw' : |w y| ≤ v ^ (-(1 / 12 : ℝ)) := by
      rw [hw, hv]
      exact hdraw y
    refine (mul_le_mul_of_nonneg_left hdraw' (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
    norm_num
  have hτmesh : τ ≤ V ^ (-Ag) := by
    rw [hV]
    exact hτ.2.trans hmesh
  have hnum := fourthPath_num (a := aρ) hV1 hC₁ hC₁V hA₁
    ((le_max_left _ _).trans ((le_max_right _ _).trans hAg))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hAg)) hτ0 hτmesh hv0 hvτ
    (norm_nonneg _) hZn
  have eτ : P1.2 - P0.2 = τ := by
    rw [hP0, hP1, hτdef]
    ring
  have hball : ‖P1.1 - P0.1‖ + (P1.2 - P0.2) < 1 / C₁ * V ^ (-A₁) * ρ := by
    rw [eτ, hρV]
    exact hnum.1
  have hexpand := hexp l H0 E γu m.im V ρ δn κ P0 P1 ν hP.realSym hP.γ_pos hP.Y_pos
    (by
      rw [hγu_def, one_div]
      exact inv_anti₀ h𝔪0 h𝔪V)
    (hγu1.trans hV1)
    ((inv_le_of_inv_le₀ hc₀ (h𝔪c.trans h𝔪V)).trans hYlo) (hYm.trans h𝔪V) hδmem.1.le
    hδmem.2 hκ0 hP.side_le hP.beta_le hP.root hP.inv hP.cap hP.ρ_pos hP.ρ_le
    (by linarith) hball n' hn'max x
  dsimp only at hexpand
  obtain ⟨F, hF⟩ : ∃ F, F = baseObsFn H0 E γu m.im ρ (fourthStep_obs δn n' κ) ν := ⟨_, rfl⟩
  rw [← hF] at hexpand
  have hFX : (fun q' => F q' x x) = X := by
    rw [hF, hX, hnu]
    rfl
  have hF0 : F P0 x x = fourthStep_obs δn n' κ d x x := by
    have e : F P0 x x = X P0 := congrFun hFX P0
    rw [e, hX]
    dsimp only
    rw [hbase]
  have hF1 : F P1 x x = fourthStep_obs δn n' κ d' x x := by
    rw [hF]
    unfold baseObsFn
    rw [hbsL, Option.getD_some, ← hdL']
  have hgen : genM γu F P0 x x = gen γu X P0 := by
    rw [← hFX]
    rfl
  have eF : ∀ Z, stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J
      (fun _ d => fourthPath_obs p 𝔪 γ m j₀ n' d) q Z = F (Z, P0.2) := by
    intro Z
    have h := stageObsFnE_eq_run E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J q hJq hqJ
      (fourthPath_obs p 𝔪 γ m j₀ n') Z h𝔪0 hγ
    rw [hrun, Option.getD_some, ← hH0, ← hγu_def, ← hτL] at h
    have e0 : P0.2 = gridTime g q + τL := by rw [hP0]
    rw [h, hF, e0, funext hobs]
  have hPeq : fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x =
      (∑ y, ((P1.1 y - P0.1 y : ℝ) : ℂ) * comparisonStep_lin F P0 y x x).re := by
    unfold fourthPath_P gridPrimitive
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : P1.1 y - P0.1 y = Real.sqrt v * w y := congrFun hZ y
    rw [e1, Matrix.smul_apply, smul_eq_mul, of_apply]
    have e2 : (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J
        (fun _ d => fourthPath_obs p 𝔪 γ m j₀ n' d) q Z x x) =
        fun Z => F (Z, P0.2) x x := funext fun Z => by rw [eF Z]
    have e3 : P0.1 = gridX g γ q ω := by rw [hP0]
    rw [e2, ← e3, ← hv, ← hw, Complex.ofReal_mul, mul_assoc]
    rfl
  have hHeq : fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x =
      ((1 / 2 : ℂ) * ((fun y => ((P1.1 y - P0.1 y : ℝ) : ℂ)) ⬝ᵥ (comparisonStep_quad F P0 x x *ᵥ
          fun y => ((P1.1 y - P0.1 y : ℝ) : ℂ))) -
        (((remVar γu P0.2 - remVar γu P1.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad F P0 x x).trace).re := by
    have e3 : P0.1 = gridX g γ q ω := by rw [hP0]
    have eH : stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J
        (fun _ d => fourthPath_obs p 𝔪 γ m j₀ n' d) q) (gridX g γ q ω) x x =
        comparisonStep_quad F P0 x x := by
      have eF' : (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J
          (fun _ d => fourthPath_obs p 𝔪 γ m j₀ n' d) q Z x x) = fun Z => F (Z, P0.2) x x :=
        funext fun Z => by rw [eF Z]
      unfold stageHess comparisonStep_quad
      rw [eF', e3]
    have edZ : (fun y => ((P1.1 y - P0.1 y : ℝ) : ℂ)) =
        ((Real.sqrt v : ℝ) : ℂ) • fun y => ((w y : ℝ) : ℂ) := by
      funext y
      have e1 : P1.1 y - P0.1 y = Real.sqrt v * w y := congrFun hZ y
      rw [e1, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have ev : remVar γu P0.2 - remVar γu P1.2 = v := by
      have e0 : P0.2 = gridTime g q + τL := by rw [hP0]
      have e1 : P1.2 = gridTime g (q + 1) + τL := by rw [hP1]
      rw [e0, e1, hrv, hrv, hvdef]
    have hsq : ((Real.sqrt v : ℝ) : ℂ) * ((Real.sqrt v : ℝ) : ℂ) = (v : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0.le]
    unfold fourthPath_H
    dsimp only
    rw [eH, edZ, ev, ← hv, ← hw, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc (((Real.sqrt v : ℝ) : ℂ)), hsq]
    push_cast
    congr 1
    ring
  have hrem : (fourthStep_obs δn n' κ d' x x).re ≤ (fourthStep_obs δn n' κ d x x).re +
      τ * ((gen γu X P0).re + 1) + fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x +
      fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x := by
    have h := (Complex.re_le_norm _).trans
      (hexpand.trans (show C₁ * V ^ A₁ * (‖P1.1 - P0.1‖ ^ 3 + (P1.2 - P0.2) ^ (3 / 2 : ℝ)) ≤ τ by
        rw [eτ]
        exact hnum.2))
    rw [hF0, hF1, hgen] at h
    simp only [Complex.sub_re] at h
    rw [eτ, Complex.re_ofReal_mul] at h
    rw [hPeq, hHeq]
    simp only [Complex.sub_re]
    linarith
  have hXeq : ∀ e : RespData l, (fourthStep_obs δn n' κ e x x).re =
      fourthPath_X p 𝔪 γ m j₀ n' e x := fun e => by
    unfold fourthPath_X
    rw [hobs]
  rw [hXeq, hXeq] at hrem
  have hG : fourthPath_Gmax p.J = 6 * (3 + Real.sqrt p.J + p.J) + 1 + 1 := by
    unfold fourthPath_Gmax
    ring
  rw [← hτdef]
  refine ⟨?_, fun h100 hJ2 hV1x => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (add_le_add_left hG1 1) hτ0.le
    rw [hG]
    linarith
  · have hn0 : n' ≠ 0 := by omega
    have hδ4 : δn = fourth_delta p.Bs p.K₀ n' := by
      rw [hδn]
      simp [fourthTests_delta, hn0]
    have hTr : T = rowB4 𝔪 j₀ (gridTime g q) := by
      rw [hT]
      simp [fourthPath_level, hn0]
    have h := (hdrift1 l H0 E γu m.im 𝔟 p.Bs p.K₀ κ nu (stepTestBound_U V ρ P0) P0 n' x hBST hBs
      (by omega) hκ0 (by rw [hbase]; exact hJm) (by rw [hbase]; exact hNM)
      (by
        rw [hbase]
        intro z
        have h := (fourthPath_V_zero_le d z).trans hJ2
        simpa [fourthStep_V] using h)
      (by
        rw [hbase, hTd, hTr, ← hδ4, hδn]
        exact hV1x)).1
    rw [hbase, ← hδ4, ← hX, ← hb] at h
    change (gen γu X P0).re ≤ -(2 * (n' : ℝ)) * (fourthStep_V δn n' d x / (1 + κ * d.β)) + 15 +
      Cs2 * (colE d 2 b x (1 + κ * d.β) + colE d 2 b x (1 + κ * d.β) ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) at h
    rw [hTd] at h
    have h3 := herrall Cs2 hCs2.le (by linarith)
    have h4 : (gen γu X P0).re + 1 ≤ 17 - 2 * n' * fourthPath_X p 𝔪 γ m j₀ n' d x := by
      rw [hXd]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hτ0.le
    linarith

/-- The stage tests of §17.4 [sub:warm-4] of the warm stage under the stop: if the stop condition
holds at every node `k_J ≤ q < e`, `e ≤ k_{J+1}`, the draws of these steps are bounded and on every
window `[s, e)` the primitive terms sum to at most `𝔟^{−d/200}` and the second-order terms to at
most `(l²)^{−4}`. -/
theorem fourthPath_tests (p : FourthTests_Cst) (E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ) {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (J : ℕ)
    (hT : ω ∈ fourthTests_T p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g k ℰ J) (e : ℕ) (he : k J ≤ e)
    (he1 : e ≤ k (J + 1))
    (hOK : ∀ q, k J ≤ q → q < e →
      fourthTests_stop p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k ω q) :
    (∀ q, k J ≤ q → q < e → q < n → ∀ y,
      |drawAt ω q y| ≤ g.stepVarN γ q ^ (-(1 / 12 : ℝ))) ∧
    ∀ n' : ℕ, n' = 0 ∨ 100 ≤ n' ∧ n' ≤ p.lmax → ∀ (x : Site l) (s : ℕ), k J ≤ s → s ≤ e →
      ∑ q ∈ Finset.Ico s e, fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x ≤
          𝔟 ^ (-(dExp / 200)) ∧
        ∑ q ∈ Finset.Ico s e, fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j₀ n' q x ≤
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := by
  obtain ⟨hdraw, hprim, hchaos⟩ := hT
  set OK := fourthTests_stop p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k ω with hOKdef
  have hb : e ≤ k J + stageStop OK k J := by
    rcases he.lt_or_eq with h | h
    · have h1 : e - k J - 1 < k (J + 1) - k J := by omega
      have h2 := (stepTestProb_lt_stop_iff OK k J h1).2
        fun r hr => hOK (k J + r) (by omega) (by omega)
      omega
    · omega
  refine ⟨fun q hq hqe hqn => hdraw q hq (lt_of_lt_of_le hqe hb) hqn, fun n' hn' x s hs1 hse => ?_⟩
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  set X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
    fun _ d => fourthPath_obs p 𝔪 γ m j₀ n' d with hX
  have hmem : X ∈ fourthTests_list l p (fourthTests_kappa 𝔪 γ m.im j₀) := by
    refine List.mem_map.2 ⟨n', ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_insert, Finset.mem_Icc]
    exact hn'
  have hF : stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω J X =
      stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J X := by
    rw [stageObsFn_eq_E, hcorr]
  constructor
  · have h := hprim X hmem s e hs1 hse hb
    rw [hF] at h
    have h1 := (Complex.re_le_norm _).trans ((rowNode_entry_le_opNorm _ x x).trans h)
    refine le_trans (le_of_eq ?_) h1
    unfold fourthPath_P gridPrimitive
    rw [Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  · have h := hchaos X hmem s e hs1 hse hb x x
    rw [hF] at h
    have h1 := (Complex.re_le_norm _).trans h
    refine le_trans (le_of_eq ?_) h1
    rw [Complex.re_sum]
    rfl

end

end AndersonEdge
