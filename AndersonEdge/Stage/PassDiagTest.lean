module

public import AndersonEdge.Stage.StageNode
public import AndersonEdge.Warm.FreeSymbol
public import Anderson2D.Stage.PassDiagProb

/-!
# The stage tests of the passive diagonals at the variance `γ` (§18.1 [sub:closure-1])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

/-- The lowest width exponent `−⌈(4B₀ + 4) log u⌉` of the passive diagonals; the depth depends on
`B₀`, because `Y²γu^{−60}` can be as small as a constant times `u^{1−2B₀}`. -/
def passDiagTests_low (B₀ 𝔪 : ℝ) : ℤ := -⌈(4 * B₀ + 4) * Real.log 𝔪⌉

/-- The lowest width is at most `u^{−(2B₀+2)}`, and the number of dyadic widths is at most
`(4B₀ + 4) log u + 2`. -/
theorem passDiagTests_low_le {B₀ 𝔪 : ℝ} (hB₀ : 0 ≤ B₀) (h𝔪 : 1 ≤ 𝔪) :
    (2 : ℝ) ^ passDiagTests_low B₀ 𝔪 ≤ 𝔪 ^ (-(2 * B₀ + 2)) ∧
      ((1 - passDiagTests_low B₀ 𝔪).toNat : ℝ) ≤ (4 * B₀ + 4) * Real.log 𝔪 + 2 := by
  have h0 : 0 < 𝔪 := by linarith
  have hc0 : 0 ≤ (4 * B₀ + 4) * Real.log 𝔪 :=
    mul_nonneg (by linarith) (Real.log_nonneg h𝔪)
  have hceil := Int.le_ceil ((4 * B₀ + 4) * Real.log 𝔪)
  unfold passDiagTests_low
  constructor
  · rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos h0, Real.exp_le_exp]
    push_cast
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 := mul_le_mul h2 hceil hc0 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    linarith
  · have h1 : 0 ≤ ⌈(4 * B₀ + 4) * Real.log 𝔪⌉ := Int.ceil_nonneg hc0
    have h2 : (((1 - -⌈(4 * B₀ + 4) * Real.log 𝔪⌉).toNat : ℕ) : ℤ) =
        1 + ⌈(4 * B₀ + 4) * Real.log 𝔪⌉ := by
      rw [sub_neg_eq_add, Int.toNat_of_nonneg (by omega)]
    have h3 := congrArg (fun z : ℤ => (z : ℝ)) h2
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_one] at h3
    have h4 := Int.ceil_lt_add_one ((4 * B₀ + 4) * Real.log 𝔪)
    linarith

end

section

variable {l : ℕ} [NeZero l]

/-! ### The number of widths and the three rates -/

/-- The bound `(4B₀ + 4) log 𝔪 + 2` on the number of widths is at most `𝔪`, for large `𝔪`. -/
private theorem passDiagTest_count {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, (4 * B₀ + 4) * Real.log 𝔪 + 2 ≤ 𝔪 := by
  filter_upwards [eventually_ge_atTop ((8 * B₀ + 10) ^ 2), eventually_ge_atTop (1 : ℝ)]
    with 𝔪 h h1
  have h0 : 0 < 𝔪 := by linarith
  have hs : 8 * B₀ + 10 ≤ Real.sqrt 𝔪 := by
    rw [Real.le_sqrt (by linarith) h0.le]
    exact h
  have hss : Real.sqrt 𝔪 * Real.sqrt 𝔪 = 𝔪 := Real.mul_self_sqrt h0.le
  have hlog : Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by
    have := Real.log_le_rpow_div h0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * B₀ + 4 by linarith),
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg 𝔪)]

/-- The second-order sums with the cap `c V^{128A+256}` of the squared Hessian and a mesh
`V^{−A_g}`, `A_g ≥ 128A + 270 + D_*`. -/
private theorem pp_chaos_abs (DS A c : ℝ) (hDS : 0 ≤ DS) (hc : 0 < c) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ V mesh Ag num : ℝ, 𝔪 ^ 64 ≤ V → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      128 * A + 270 + DS ≤ Ag → 0 ≤ num → num ≤ V →
      num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (c * V ^ (128 * A + 256))) /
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
  set X := V ^ (128 * A + 256) with hX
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

/-- The second-order sums: with the cap `10³⁶((C_d+16)V^{A+2})⁶⁴` of the Hessian and a mesh
`V^{−A_g}`, `A_g ≥ 128A + 270 + D_*`, their failure is at most `𝔪^{−D_*}/192`. -/
private theorem pp_chaos (DS Cd A : ℝ) (hDS : 0 ≤ DS) (hCd : 0 < Cd) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ V mesh Ag num : ℝ, 𝔪 ^ 64 ≤ V → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      128 * A + 270 + DS ≤ Ag → 0 ≤ num → num ≤ V →
      num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 *
        (10 ^ 36 * ((Cd + 16) * V ^ (A + 2)) ^ 64) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2)) ≤
        𝔪 ^ (-DS) / 192 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Cd + 16 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 10 ^ 36 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; linarith
  have hT0 : 0 < T := by rw [hT]; exact pow_pos (by norm_num) _
  have hc : 0 < T ^ 2 * B ^ 128 := mul_pos (pow_pos hT0 _) (pow_pos hB0 _)
  rw [← hB, ← hT]
  filter_upwards [pp_chaos_abs DS A _ hDS hc, eventually_ge_atTop (1 : ℝ)] with 𝔪 h h1
  intro V mesh Ag num hV hmesh0 hmesh hAg hnum0 hnum
  have hV0 : 0 < V := lt_of_lt_of_le (pow_pos (by linarith) _) hV
  have e2 : (V ^ (A + 2)) ^ 128 = V ^ (128 * A + 256) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
    congr 1
    push_cast
    ring
  have e3 : (T * (B * V ^ (A + 2)) ^ 64) ^ 2 = T ^ 2 * B ^ 128 * V ^ (128 * A + 256) := by
    rw [← e2, mul_pow, ← pow_mul, mul_pow, mul_assoc]
  rw [e3]
  exact h V mesh Ag num hV hmesh0 hmesh hAg hnum0 hnum

/-- The primitives: with the bracket `C_st(P³η^{1/15} + η)`, `η = 𝔟^{−d/12}`, per unit time over
a stage of length at most `2L₀` and the threshold `𝔟^{−d/1000}`, their failure is at most
`𝔪^{−D_*}/192`. -/
private theorem pp_prim (DS Cst P L₀ Ab B₀ : ℝ) (hDS : 0 ≤ DS) (hCst : 0 < Cst) (hP : 1 ≤ P)
    (hL₀ : 0 < L₀) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 V num : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 0 ≤ V → V ≤ 𝔪 ^ (2 * B₀ + 2) →
      0 ≤ num → num ≤ 𝔪 →
      num * (2 * V * Real.exp (-(𝔟 ^ (-(dExp / 1000))) ^ 2 /
        (8 * (Cst * (P ^ 3 * (𝔟 ^ (-(dExp / 12))) ^ (1 / 15 : ℝ) + 𝔟 ^ (-(dExp / 12))) *
          (2 * L₀))))) ≤ 𝔪 ^ (-DS) / 192 := by
  have hdE : 0 < dExp := by norm_num [dExp]
  have he : (0 : ℝ) < dExp * 32 / 9000 := by positivity
  have hP0 : 0 < P := by linarith
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := Real.log 384) (K1 := (DS + 2 * B₀ + 3) * Ab)
    (K2 := 32 * Cst * P ^ 3 * L₀) (e := dExp * 32 / 9000) (Real.log_nonneg (by norm_num))
    (mul_nonneg (by linarith) (by linarith)) (by positivity) he
  filter_upwards [eventually_ge_atTop (M ^ Ab), eventually_ge_atTop (1 : ℝ)] with 𝔪 h𝔪M h𝔪1
  intro 𝔟 V num h𝔟 h𝔪𝔟 hV0 hV hnum0 hnum
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hM0 : 0 ≤ M := by linarith
  have h𝔟M : M ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff hM0 h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (h𝔪M.trans h𝔪𝔟)
  have h𝔟1 : 1 ≤ 𝔟 := hM1.trans h𝔟M
  set η := 𝔟 ^ (-(dExp / 12)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos h𝔟 _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by linarith)
  have hη15 : η ^ (1 / 15 : ℝ) = 𝔟 ^ (-(dExp / 180)) := by
    rw [hη, ← Real.rpow_mul h𝔟.le]
    congr 1
    ring
  have hηle : η ≤ η ^ (1 / 15 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (show (1 / 15 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  set θ := Cst * (P ^ 3 * η ^ (1 / 15 : ℝ) + η) with hθ
  have hθ0 : 0 < θ := by
    have : 0 < η ^ (1 / 15 : ℝ) := Real.rpow_pos_of_pos hη0 _
    positivity
  have hθle : θ ≤ 2 * Cst * P ^ 3 * 𝔟 ^ (-(dExp / 180)) := by
    have h1 : η ≤ P ^ 3 * η ^ (1 / 15 : ℝ) :=
      hηle.trans (le_mul_of_one_le_left (Real.rpow_nonneg hη0.le _) (one_le_pow₀ hP))
    rw [hθ, ← hη15]
    calc Cst * (P ^ 3 * η ^ (1 / 15 : ℝ) + η)
        ≤ Cst * (P ^ 3 * η ^ (1 / 15 : ℝ) + P ^ 3 * η ^ (1 / 15 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCst.le
      _ = 2 * Cst * P ^ 3 * η ^ (1 / 15 : ℝ) := by ring
  have htol : (𝔟 ^ (-(dExp / 1000))) ^ 2 = 𝔟 ^ (-(dExp / 500)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    congr 1
    push_cast
    ring
  have hX : 𝔟 ^ (dExp * 32 / 9000) / (32 * Cst * P ^ 3 * L₀) ≤
      (𝔟 ^ (-(dExp / 1000))) ^ 2 / (8 * (θ * (2 * L₀))) := by
    have hden : 8 * (θ * (2 * L₀)) ≤
        32 * Cst * P ^ 3 * L₀ * 𝔟 ^ (-(dExp / 180)) := by
      have := mul_le_mul_of_nonneg_right hθle (show (0 : ℝ) ≤ 16 * L₀ by positivity)
      linarith
    have hden0 : 0 < 8 * (θ * (2 * L₀)) := by positivity
    rw [htol, div_le_div_iff₀ (by positivity) hden0]
    have e1 : 𝔟 ^ (dExp * 32 / 9000) * 𝔟 ^ (-(dExp / 180)) = 𝔟 ^ (-(dExp / 500)) := by
      rw [← Real.rpow_add h𝔟]
      congr 1
      ring
    calc 𝔟 ^ (dExp * 32 / 9000) * (8 * (θ * (2 * L₀)))
        ≤ 𝔟 ^ (dExp * 32 / 9000) * (32 * Cst * P ^ 3 * L₀ * 𝔟 ^ (-(dExp / 180))) :=
          mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg h𝔟.le _)
      _ = (𝔟 ^ (dExp * 32 / 9000) * 𝔟 ^ (-(dExp / 180))) * (32 * Cst * P ^ 3 * L₀) := by ring
      _ = 𝔟 ^ (-(dExp / 500)) * (32 * Cst * P ^ 3 * L₀) := by rw [e1]
  have hlogm : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟] at this
  have hbig : Real.log 384 + (DS + 2 * B₀ + 3) * Real.log 𝔪 ≤
      (𝔟 ^ (-(dExp / 1000))) ^ 2 / (8 * (θ * (2 * L₀))) := by
    refine le_trans ?_ (le_trans (hM 𝔟 h𝔟M) hX)
    rw [mul_assoc (DS + 2 * B₀ + 3)]
    have := mul_le_mul_of_nonneg_left hlogm (show (0 : ℝ) ≤ DS + 2 * B₀ + 3 by linarith)
    linarith
  have hexp : Real.exp (-(𝔟 ^ (-(dExp / 1000))) ^ 2 / (8 * (θ * (2 * L₀)))) ≤
      𝔪 ^ (-(DS + 2 * B₀ + 3)) / 384 := by
    rw [neg_div]
    refine (Real.exp_le_exp.2 (neg_le_neg hbig)).trans (le_of_eq ?_)
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 384),
      Real.rpow_def_of_pos h𝔪0, show Real.log 𝔪 * -(DS + 2 * B₀ + 3) =
        -((DS + 2 * B₀ + 3) * Real.log 𝔪) by ring]
    ring
  have h1 : num * (2 * V) ≤ 2 * 𝔪 ^ (2 * B₀ + 3) := by
    have h2 : num * V ≤ 𝔪 * 𝔪 ^ (2 * B₀ + 2) := mul_le_mul hnum hV hV0 h𝔪0.le
    have h3 : 𝔪 * 𝔪 ^ (2 * B₀ + 2) = 𝔪 ^ (2 * B₀ + 3) := by
      rw [show 2 * B₀ + 3 = (2 * B₀ + 2) + 1 by ring, Real.rpow_add_one h𝔪0.ne', mul_comm]
    linarith
  have h4 : 𝔪 ^ (2 * B₀ + 3) * 𝔪 ^ (-(DS + 2 * B₀ + 3)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪0]
    congr 1
    ring
  calc num * (2 * V * Real.exp (-(𝔟 ^ (-(dExp / 1000))) ^ 2 / (8 * (θ * (2 * L₀)))))
      = num * (2 * V) *
          Real.exp (-(𝔟 ^ (-(dExp / 1000))) ^ 2 / (8 * (θ * (2 * L₀)))) := by ring
    _ ≤ 2 * 𝔪 ^ (2 * B₀ + 3) * (𝔪 ^ (-(DS + 2 * B₀ + 3)) / 384) :=
        mul_le_mul h1 hexp (Real.exp_pos _).le
          (mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _))
    _ = 𝔪 ^ (2 * B₀ + 3) * 𝔪 ^ (-(DS + 2 * B₀ + 3)) / 192 := by ring
    _ = 𝔪 ^ (-DS) / 192 := by rw [h4]

/-! ### The tests -/

/-- The stage tests of the passive observable (§18.1 [sub:closure-1]): causal in the corrections,
measurable for the past at the end of the stage, and failing with conditional probability at most
`𝔪^{−D_*}/64` given the past at its start. -/
theorem passDiagProb_prob (c₀ C₀ Ab B₀ DS Cp L₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hDS : 0 ≤ DS) (hCp : 1 ≤ Cp) (hL₀ : 0 < L₀) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (E aρ CP C Δ Cc Ag : ℝ) (N : ℕ) (k : ℕ → ℕ),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k → 19 ≤ aρ → Δ ≤ 1 / 4 →
      StepTestsE (l := l) 𝔪 DS P k N
        (CorrHyp E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
        (fun ℰ j => {ω | StageTestOKE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k
          (passDiagTests_stop E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k)
          (passDiagTests_list l (passDiagTests_low B₀ 𝔪)) (passDiagTests_list l
              (passDiagTests_low B₀ 𝔪))
          (𝔟 ^ (-(dExp / 1000))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}) := by
  obtain ⟨Cd, A, hCd, hA, hbranch⟩ := stb_branch_ex
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  obtain ⟨Cst, hCst, hB⟩ := passDiagNode_bounds _ ha
  set P0 : ℝ := 2 * Cp with hP0
  have hP01 : 1 ≤ P0 := by linarith
  refine ⟨128 * A + 270 + DS, ?_⟩
  filter_upwards [passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, passDiagTest_count hB₀,
    pp_chaos DS Cd A hDS hCd, pp_prim DS Cst P0 L₀ Ab B₀ hDS hCst hP01 hL₀ hAb hB₀,
    eventually_ge_atTop (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)), eventually_ge_atTop (16 : ℝ),
    eventually_ge_atTop (1 / c₀)]
    with 𝔪 hnode hcount hchaos hprim hC12 h16 hc₀𝔪
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ P _ g E aρ CP C Δ Cc Ag N k
    hAg hmesh hdiv haρ hΔ
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  set e₀ := passDiagTests_low B₀ 𝔪 with he₀
  have hlen : (((passDiagTests_list l e₀).length : ℕ) : ℝ) ≤ 𝔪 := by
    rw [passDiagTests_list_length]
    exact (passDiagTests_low_le hB₀ h𝔪1).2.trans hcount
  have hl2 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hl63 h𝔪0.le
      _ = (γ * 𝔪) * (l : ℝ) ^ 2 := by ring
      _ ≤ (l : ℝ) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hγ𝔪
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪V
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hV1
  refine ⟨passDiagTests_causal E 𝔪 γ 𝔟 ρ CP C Δ Cp _ _ m g e₀ k hk, fun ℰ hℰ => ?_⟩
  have hadapt : CorrAdapted k ℰ := hℰ.1
  have hs := hadapt.1
  have hme := hadapt.2
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV' : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  set OK := passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k with hOKdef
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    passDiagTests_stop_measurable E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k hk.monotone hadapt i
  have hobs := passDiagTests_list_borel (l := l) e₀
  -- the set of the tests as the tests of the one-cell family
  have hset : ∀ j, {ω | StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK (passDiagTests_list l e₀)
        (passDiagTests_list l e₀) (𝔟 ^ (-(dExp / 1000))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j} =
      {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k OK (passDiagTests_list l e₀)
        (passDiagTests_list l e₀) (𝔟 ^ (-(dExp / 1000))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j} :=
      fun j => by
    ext ω
    simp only [Set.mem_ofPred_eq, StageTestOK, StageTestOKE, stageObsFn_eq_E, hcorr]
  -- the observable at a node under the stop, at the shifted time
  have hF : ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (ν₀ : Site l → ℂ) (v : ℝ),
      stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = some ν₀ → ∀ Z,
      stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => passDiagCaps_obs v d) i Z =
        baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ (passDiagCaps_obs v) ν₀
          (Z, gridTime g i + Real.log (1 / (𝔪 * γ))) := by
    intro ω j i ν₀ v hν Z
    rw [stageObsFn_eq_E, hcorr]
    simp only [stageObsFnE, stageLocalE, hν, Option.getD_some]
    exact (baseStep_shift h𝔪0 hγ (stageBaseE m.im ℰ ω (j + 1)) E m.im ρ (passDiagCaps_obs v) ν₀
      Z (gridTime g i)).2
  -- the facts at the nodes before the stop
  have hpt : ∀ j < N, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j →
      (i < k (j + 1) ∧ ∃ ν₀ : Site l → ℂ, stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
        PassDiagNode_Pt (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ ((l : ℝ) ^ 2) 𝔟
          (Ab * (2 * B₀ + 64)) P0 (𝔟 ^ (-(dExp / 12)))
          (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) ν₀) := by
    intro j hj ω i hji hib
    have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
    have hτ := stepTestProb_stop_le (OK ω) k j
    have hij : i < k (j + 1) := by omega
    have hok : OK ω i := by
      have h := stepTestProb_stop_ok (OK ω) k j (r := i - k j) (by omega)
      rwa [show k j + (i - k j) = i by omega] at h
    obtain ⟨htimes, -⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hγ hl63
    obtain ⟨ht0, ht1, -⟩ := htimes i hji hij
    obtain ⟨ν₀, hν, hP, -⟩ := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs g E
      aρ CP C Δ Cp ℰ k hk hs haρ hΔ hCp ω j i hji hij ht0 ht1 hok
    exact ⟨hij, ν₀, hν, hP⟩
  have hv1 : ∀ e : ℤ, e ≤ 0 → 0 ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e / m.im ^ 2 ≤ (l : ℝ) ^ 2 := by
    intro e he
    refine ⟨(zpow_pos (by norm_num) e).le, ?_⟩
    have h1 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) he
    have h2 : 1 / m.im ≤ 𝔪 := (one_div_le_one_div_of_le hc₀ hYlo).trans hc₀𝔪
    have h3 : (1 / m.im) ^ 2 ≤ (l : ℝ) ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) h2 2).trans (le_trans ?_ hl2)
      exact pow_le_pow_right₀ h𝔪1 (by norm_num)
    refine le_trans ?_ h3
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  -- smoothness of the observable at a node before the stop
  have hsm : ∀ j < N, ∀ X ∈ passDiagTests_list l e₀,
      ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) ∧
      ∀ y y' : Site l,
        ‖iteratedFDeriv ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
          (gridX g γ i ω) ![Pi.single y 1, Pi.single y' 1]‖ ≤
          10 ^ 36 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 64 := by
    intro j hj X hX ω i hji hib a b
    obtain ⟨-, ν₀, hν, hP⟩ := hpt j hj ω i hji hib
    obtain ⟨e, -, he, rfl⟩ := passDiagTests_list_mem hX
    obtain ⟨hv0, hvV⟩ := hv1 e he
    obtain ⟨hUo, hpU, hcap⟩ := passDiagNode_cap hCd hA hbranch hP hv0 hvV a b
    set p : (Site l → ℝ) × ℝ :=
      (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hp
    set G : (Site l → ℝ) × ℝ → ℂ := fun q => baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪)
      m.im ρ (passDiagCaps_obs ((2 : ℝ) ^ e)) ν₀ q a b with hG
    have hfun : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => passDiagCaps_obs ((2 : ℝ) ^ e) d) i Z a b) = fun Z => G (Z, p.2) := by
      funext Z
      rw [hF ω j i ν₀ _ hν Z]
    have hGp : ContDiffAt ℝ 3 G p := hcap.2.1.contDiffAt (hUo.mem_nhds hpU)
    refine ⟨?_, fun y y' => ?_⟩
    · rw [hfun]
      exact (hGp.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).comp p.1
        (contDiffAt_id.prodMk contDiffAt_const)
    · rw [hfun]
      exact (stb_quad_le hUo hcap.2.1 hpU y y').trans (hcap.2.2 p hpU 2 (by norm_num))
  have hd2 : ∀ j < N, ∀ X ∈ passDiagTests_list l e₀,
      ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) := fun j hj X hX ω i hji hib a b =>
    (hsm j hj X hX ω i hji hib a b).1
  have hd : ∀ j < N, ∀ X ∈ passDiagTests_list l e₀,
      ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) := fun j hj X hX ω i hji hib a b =>
    (hd2 j hj X hX ω i hji hib a b).differentiableAt (by norm_num)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · change MeasurableSet[gridPast (k (j + 1))] {ω | StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK
      (passDiagTests_list l e₀) (passDiagTests_list l e₀) (𝔟 ^ (-(dExp / 1000)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}
    rw [hset j]
    exact stepTestProb_stageTestOK_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK _ _
      _ _ j (fun i hi => gridPast_mono (ι := Site l) (Ωs := Ωs) hi.le _ (hOK i)) hobs hobs
      (hd j hj) (hd2 j hj)
  -- the failure bound
  set η : ℝ := 𝔟 ^ (-(dExp / 12)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos h𝔟0 _
  set θ : ℝ := Cst * (P0 ^ 3 * η ^ (1 / 15 : ℝ) + η) with hθ
  have hθ0 : 0 < θ := by
    have : 0 < η ^ (1 / 15 : ℝ) := Real.rpow_pos_of_pos hη0 _
    have : 0 < P0 := by linarith
    positivity
  set K : ℝ := 10 ^ 36 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 64 with hK
  have hbr : ∀ X ∈ passDiagTests_list l e₀, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN γ i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
    intro X hX ω i hji hib w
    obtain ⟨-, ν₀, hν, hP⟩ := hpt j hj ω i hji hib
    obtain ⟨e, -, he, rfl⟩ := passDiagTests_list_mem hX
    obtain ⟨hv0, -⟩ := hv1 e he
    set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
    set p : (Site l → ℝ) × ℝ :=
      (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hp
    set Xf : Site l → (Site l → ℝ) × ℝ → ℂ := fun x q =>
      baseObsFn H0 E (1 / 𝔪) m.im ρ (passDiagCaps_obs ((2 : ℝ) ^ e)) ν₀ q x x with hXf
    have hfun : ∀ a b : Site l, (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => passDiagCaps_obs ((2 : ℝ) ^ e) d) i Z a b) = fun Z =>
        baseObsFn H0 E (1 / 𝔪) m.im ρ (passDiagCaps_obs ((2 : ℝ) ^ e)) ν₀ (Z, p.2) a b := by
      intro a b
      funext Z
      rw [hF ω j i ν₀ _ hν Z]
    set D := fun y => stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
      (fun _ d => passDiagCaps_obs ((2 : ℝ) ^ e) d) i y with hD
    have hDentry : ∀ y a b, D y a b = fderiv ℝ (fun Z => baseObsFn H0 E (1 / 𝔪) m.im ρ
        (passDiagCaps_obs ((2 : ℝ) ^ e)) ν₀ (Z, p.2) a b) p.1 (Pi.single y 1) := by
      intro y a b
      simp only [hD, stepTestBound_D, Matrix.of_apply]
      rw [hfun a b]
    have hDoff : ∀ y a b, a ≠ b → D y a b = 0 := by
      intro y a b hab
      have h0 : (fun Z => baseObsFn H0 E (1 / 𝔪) m.im ρ (passDiagCaps_obs ((2 : ℝ) ^ e)) ν₀
          (Z, p.2) a b) = fun _ => (0 : ℂ) := by
        funext Z
        simp only [baseObsFn, passDiagCaps_obs, diagonal_apply_ne _ hab]
      rw [hDentry, h0, fderiv_const_apply, _root_.zero_apply]
    have hDdiag : ∀ y x, D y x x = fderiv ℝ (fun Z => Xf x (Z, p.2)) p.1 (Pi.single y 1) :=
      fun y x => hDentry y x x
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
    have hsite : ∀ x, g.stepVarN γ i * ∑ y, ‖D y x x‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) := by
      intro x
      have hPv : ∀ z, (passiveN (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀).C
          (wideLam (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀) ((2 : ℝ) ^ e)) z z).re /
          ((Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀).m *
            (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀).mass z) ≤ P0 := by
        intro z
        refine hP.passive _ ?_ z
        have hβ : 0 < (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀).β := by
          change 0 < m.im ^ 2 * remVar (1 / 𝔪) p.2
          exact mul_pos (pow_pos hY 2) (mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _))
        unfold wideLam
        have := div_nonneg hv0 hβ.le
        linarith
      obtain ⟨-, hnoise, -⟩ := hB l H0 E (1 / 𝔪) m.im ρ ((l : ℝ) ^ 2) 𝔟 P0 η ((2 : ℝ) ^ e) P0 p ν₀
        hP hv0 le_rfl hPv x
      have hrem0 : 0 < remVar (1 / 𝔪) p.2 := mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)
      have hnc : ∀ y, ‖noiseCoef (1 / 𝔪) (Xf x) p y‖ ^ 2 = remVar (1 / 𝔪) p.2 * ‖D y x x‖ ^ 2 := by
        intro y
        rw [noiseCoef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hrem0.le, hDdiag]
      have h1 : remVar (1 / 𝔪) p.2 * ∑ y, ‖D y x x‖ ^ 2 ≤ θ := by
        rw [Finset.mul_sum]
        simp_rw [← hnc]
        exact hnoise
      obtain ⟨-, hv⟩ := stb_stepVar g hγ.le i
      have hrem : remVar γ (gridTime g i) = remVar (1 / 𝔪) p.2 :=
        (remVar_shift h𝔪0 hγ hγ𝔪 (gridTime g i)).2
      have h2 : 0 ≤ gridTime g (i + 1) - gridTime g i :=
        sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
      have h3 : 0 ≤ ∑ y, ‖D y x x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc g.stepVarN γ i * ∑ y, ‖D y x x‖ ^ 2
          ≤ remVar γ (gridTime g i) * (gridTime g (i + 1) - gridTime g i) *
              ∑ y, ‖D y x x‖ ^ 2 := mul_le_mul_of_nonneg_right hv h3
        _ = remVar (1 / 𝔪) p.2 * (∑ y, ‖D y x x‖ ^ 2) *
              (gridTime g (i + 1) - gridTime g i) := by
            rw [hrem]
            ring
        _ ≤ θ * (gridTime g (i + 1) - gridTime g i) := mul_le_mul_of_nonneg_right h1 h2
    have hsum : ∀ (F : Site l → Site l → ℂ), (∀ y x, ‖F y x‖ = ‖D y x x‖ * ‖w x‖) →
        g.stepVarN γ i * ∑ y, ∑ x, ‖F y x‖ ^ 2 ≤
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
  have hhess : ∀ X ∈ passDiagTests_list l e₀, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a a' y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i)
        (gridX g γ i ω) a a' y y'‖ ≤ K := fun X hX ω i hji hib a a' y y' =>
    (hsm j hj X hX ω i hji hib a a').2 y y'
  obtain ⟨-, hT⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hγ hl63
  have hfail := stb_stageFail (l := l) P E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' hγ h𝔪0 OK
    hOK (passDiagTests_list l e₀) (passDiagTests_list l e₀) hobs hobs
    (tol := 𝔟 ^ (-(dExp / 1000))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) (θ := θ) (T := 2 * L₀)
    (K := K) (M := γ * g.mesh) j (Real.rpow_pos_of_pos h𝔟0 _) (Real.rpow_pos_of_pos hV0 _)
    hθ0 (by linarith) hT (fun i => stb_stepVar_mesh g hγ.le i) (hd j hj) (hd2 j hj) hbr hhess
  change Return.JointFailureBound (gridMeasure P) (gridPast (k j)) {ω | StageTestOKE E 𝔪 γ 𝔟 ρ m g
    ℰ k OK (passDiagTests_list l e₀) (passDiagTests_list l e₀) (𝔟 ^ (-(dExp / 1000)))
    (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}ᶜ (𝔪 ^ (-DS) / 64)
  rw [hset j]
  refine stb_jfb_le ?_ hfail
  have hmesh0 : 0 ≤ g.mesh := by
    have h1 := stb_stepVar_mesh g hγ.le 0
    have h2 := (stb_stepVar g hγ.le 0).1
    exact nonneg_of_mul_nonneg_right (h2.trans h1) hγ
  have hdraw : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
      Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 192 := by
    have hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2 :=
      hC12.trans (le_self_pow₀ h𝔪1 (by norm_num))
    refine (stb_rate_draw (l := l) g hγ hγ𝔪 h𝔪1 (DS := DS + 1) hC h𝔪V hmesh (by linarith)
      (by linarith) (k j) (k (j + 1))).trans ?_
    have h1 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (192 : ℝ) ≤ 𝔪 * 12 by linarith)
      (Real.rpow_nonneg h𝔪0.le (-DS))
    linarith
  have hlen0 : (0 : ℝ) ≤ ((passDiagTests_list l e₀).length : ℝ) := Nat.cast_nonneg _
  have hVB : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    congr 1
    push_cast
    ring
  have hprim' := hprim 𝔟 ((l : ℝ) ^ 2) _ h𝔟0 h𝔪𝔟 hV0.le hVB hlen0 hlen
  have hchaos' := hchaos ((l : ℝ) ^ 2) g.mesh Ag _ hl2 hmesh0 hmesh hAg hlen0 (hlen.trans h𝔪V)
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
  rw [hcard] at hdraw ⊢
  have hγm : γ ≤ 1 / 𝔪 := (le_div_iff₀ h𝔪0).2 hγ𝔪
  have hvar : γ * g.mesh * γ ≤ 1 / 𝔪 * g.mesh * (1 / 𝔪) := by
    have : 0 ≤ 1 / 𝔪 := (one_div_pos.2 h𝔪0).le
    gcongr
  have hmono : ((passDiagTests_list l e₀).length : ℝ) * (((l : ℝ) ^ 2) ^ 2 *
        (8 * (γ * g.mesh * γ * ((l : ℝ) ^ 2) ^ 2 * K ^ 2) /
          (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) ≤
      ((passDiagTests_list l e₀).length : ℝ) * (((l : ℝ) ^ 2) ^ 2 *
        (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * ((l : ℝ) ^ 2) ^ 2 * K ^ 2) /
          (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) := by gcongr
  have hfin : 𝔪 ^ (-DS) / 192 + 𝔪 ^ (-DS) / 192 + 𝔪 ^ (-DS) / 192 = 𝔪 ^ (-DS) / 64 := by ring
  rw [← hfin]
  exact add_le_add (add_le_add hdraw hprim') (hmono.trans hchaos')

end

end AndersonEdge
