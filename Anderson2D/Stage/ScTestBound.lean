module

public import Anderson2D.Stage.StepTestBound
public import Anderson2D.Stage.StepTestProb

/-!
# The failure bound of the scalar stage tests

The stopped primitive, chaos and draw tests of the scalar family of a stage are causal,
measurable for the past at the end of the stage (for the stages `j < N` of the division) and
fail with probability at most `𝔪^{−D_*}/4` given any past event.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Rates of the scalar family -/

/-- The Hessian cap of the scalar chaos observables is a power of `V`:
`128T³ + C_kV⁶(65600V²T⁶)³(8V³)⁴ ≤ C_K V^{18A+60}` with `T = (C_d + 16)V^{A+2}`,
`C_K = 128(C_d + 16)³ + 65600³·8⁴·C_k(C_d + 16)^{18}`, for `V ≥ 1`, `A ≥ 0`. -/
theorem scTestBound_K_le {Cd A Ck V : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A) (hV : 1 ≤ V) :
    128 * ((Cd + 16) * V ^ (A + 2)) ^ 3 + Ck * V ^ 6 *
        (65600 * V ^ 2 * ((Cd + 16) * V ^ (A + 2)) ^ 6) ^ 3 * (8 * V ^ 3) ^ 4 ≤
      (128 * (Cd + 16) ^ 3 + Ck * 65600 ^ 3 * (Cd + 16) ^ 18 * 8 ^ 4) * V ^ (18 * A + 60) := by
  have hV0 : 0 < V := by linarith
  set P := V ^ (A + 2) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hV (by linarith)
  have hVe : V ^ (18 * A + 60) = P ^ 18 * V ^ 24 := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hV0.le, ← Real.rpow_natCast V 24,
      ← Real.rpow_add hV0]
    congr 1
    push_cast
    ring
  have h1 : P ^ 3 ≤ P ^ 18 * V ^ 24 :=
    (pow_le_pow_right₀ hP1 (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hV))
  have hc : 0 ≤ 128 * (Cd + 16) ^ 3 := by positivity
  rw [hVe]
  calc 128 * ((Cd + 16) * P) ^ 3 + Ck * V ^ 6 * (65600 * V ^ 2 * ((Cd + 16) * P) ^ 6) ^ 3 *
        (8 * V ^ 3) ^ 4 =
      128 * (Cd + 16) ^ 3 * P ^ 3 +
        Ck * 65600 ^ 3 * (Cd + 16) ^ 18 * 8 ^ 4 * (P ^ 18 * V ^ 24) := by
        ring
    _ ≤ 128 * (Cd + 16) ^ 3 * (P ^ 18 * V ^ 24) +
        Ck * 65600 ^ 3 * (Cd + 16) ^ 18 * 8 ^ 4 * (P ^ 18 * V ^ 24) := by gcongr
    _ = _ := by ring

/-- The chaos rate of the four scalar observables is at most `𝔪^{−D_*}/12` when
`384C_K² ≤ 𝔪²`, `l² ≥ 𝔪`, `mesh ≤ (l²)^{−A_g}` and `A_g = 2(18A + 60) + 13 + D_*`, at the
Hessian cap `C_K(l²)^{18A+60}`. -/
theorem scTestBound_rate_chaos {n : ℕ} (g : GridNodes n) {𝔪 DS A CK : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hDS : 0 ≤ DS) (hC : 384 * CK ^ 2 ≤ 𝔪 ^ 2) (hV : 𝔪 ≤ (l : ℝ) ^ 2)
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(36 * A + 133 + DS))) :
    4 * (Fintype.card (Site l) ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) *
      Fintype.card (Site l) ^ 2 * (CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-DS) / 12 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  set V := (l : ℝ) ^ 2 with hVdef
  have hV1 : 1 ≤ V := h𝔪.trans hV
  have hV0 : 0 < V := by linarith
  rw [stb_card]
  have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
    ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
  have hpow : V ^ 2 * V ^ 2 * (V ^ (18 * A + 60)) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 *
      V ^ (-(36 * A + 133 + DS)) = V ^ (-(1 + DS)) := by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
    rw [div_eq_mul_inv, ← Real.rpow_neg hV0.le]
    simp only [← Real.rpow_add hV0]
    congr 1
    push_cast
    ring
  have hfin : V ^ (-(1 + DS)) ≤ 𝔪 ^ (-DS) :=
    (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith))
  have hlhs : 4 * (V ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 *
      (CK * V ^ (18 * A + 60)) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2)) =
      32 * CK ^ 2 * (1 / 𝔪 ^ 2) *
        (g.mesh * (V ^ 2 * V ^ 2 * (V ^ (18 * A + 60)) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) := by
    ring
  rw [hlhs]
  have hX : 0 ≤ V ^ 2 * V ^ 2 * (V ^ (18 * A + 60)) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 := by positivity
  have hK : 0 ≤ 32 * CK ^ 2 * (1 / 𝔪 ^ 2) := by positivity
  calc 32 * CK ^ 2 * (1 / 𝔪 ^ 2) *
        (g.mesh * (V ^ 2 * V ^ 2 * (V ^ (18 * A + 60)) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) ≤
      32 * CK ^ 2 * (1 / 𝔪 ^ 2) * (V ^ (-(36 * A + 133 + DS)) *
        (V ^ 2 * V ^ 2 * (V ^ (18 * A + 60)) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) := by gcongr
    _ = 32 * CK ^ 2 * (1 / 𝔪 ^ 2) * V ^ (-(1 + DS)) := by rw [← hpow]; ring
    _ ≤ 32 * CK ^ 2 * (1 / 𝔪 ^ 2) * 𝔪 ^ (-DS) := by gcongr
    _ ≤ 𝔪 ^ (-DS) / 12 := by
        have h1 : 32 * CK ^ 2 * (1 / 𝔪 ^ 2) ≤ 1 / 12 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
        nlinarith

/-- The primitive rate of the `3 + ⌈2L₀⌉` scalar families (the three observables and the
normalized inverse on its windows) is at most `𝔪^{−D_*}/12` when
`log(24(2L₀ + 4)) + (2B₀ + 2 + D_*) log 𝔪 ≤ 𝔟^{32d/900}/(32C_θL₀)` and `l² ≤ 𝔪^{2B₀+2}`, at
`σ² = 2C_θ𝔟^{−d/18}·2L₀` and tolerance `𝔟^{−d/100}`. -/
theorem scTestBound_rate_prim {𝔪 𝔟 Cθ L₀ B₀ DS : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔟 : 0 < 𝔟)
    (hCθ : 0 < Cθ) (hL₀ : 0 < L₀) (hl : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2))
    (hlog : Real.log (24 * (2 * L₀ + 4)) + (2 * B₀ + 2 + DS) * Real.log 𝔪 ≤
      𝔟 ^ (dExp * 32 / 900) / (32 * Cθ * L₀)) :
    ((3 : ℝ) + ⌈2 * L₀⌉₊) * (2 * Fintype.card (Site l) * Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 /
      (8 * (Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (2 * L₀))))) ≤ 𝔪 ^ (-DS) / 12 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  rw [stb_card]
  have he : (𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (2 * L₀))) =
      𝔟 ^ (dExp * 32 / 900) / (32 * Cθ * L₀) := by
    have e1 : (𝔟 ^ (-(dExp / 100))) ^ 2 = 𝔟 ^ (dExp * 32 / 900) * 𝔟 ^ (-(dExp / 18)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, ← Real.rpow_add h𝔟]
      congr 1
      push_cast
      ring
    rw [e1]
    have : 0 < 𝔟 ^ (-(dExp / 18)) := Real.rpow_pos_of_pos h𝔟 _
    field_simp
    ring
  rw [neg_div, he]
  have hK : 0 < 24 * (2 * L₀ + 4) := by positivity
  have hx : Real.exp (-(𝔟 ^ (dExp * 32 / 900) / (32 * Cθ * L₀))) ≤
      Real.exp (-(Real.log (24 * (2 * L₀ + 4)) + (2 * B₀ + 2 + DS) * Real.log 𝔪)) :=
    Real.exp_le_exp.2 (neg_le_neg hlog)
  have hE : Real.exp (-(Real.log (24 * (2 * L₀ + 4)) + (2 * B₀ + 2 + DS) * Real.log 𝔪)) =
      1 / (24 * (2 * L₀ + 4) * (𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ DS)) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hK, ← Real.rpow_add h𝔪0,
      Real.rpow_def_of_pos h𝔪0]
    rw [one_div]
    congr 2
    ring_nf
  rw [hE] at hx
  have hP : 0 < 𝔪 ^ (2 * B₀ + 2) := Real.rpow_pos_of_pos h𝔪0 _
  have hD : 0 < 𝔪 ^ DS := Real.rpow_pos_of_pos h𝔪0 _
  have hneg : 𝔪 ^ (-DS) = 1 / 𝔪 ^ DS := by rw [Real.rpow_neg h𝔪0.le, one_div]
  have hc : ((3 : ℝ) + ⌈2 * L₀⌉₊) ≤ 2 * L₀ + 4 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * L₀ by linarith)
    linarith
  have hc0 : (0 : ℝ) ≤ 3 + ⌈2 * L₀⌉₊ := by positivity
  rw [hneg]
  calc ((3 : ℝ) + ⌈2 * L₀⌉₊) * (2 * (l : ℝ) ^ 2 *
        Real.exp (-(𝔟 ^ (dExp * 32 / 900) / (32 * Cθ * L₀)))) ≤
      (2 * L₀ + 4) * (2 * 𝔪 ^ (2 * B₀ + 2) *
        (1 / (24 * (2 * L₀ + 4) * (𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ DS)))) := by
        gcongr
    _ = 1 / 𝔪 ^ DS / 12 := by field_simp; ring

/-! ### The size bound at the base `𝔪` -/

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- At a node of stage `j` where the node condition holds, the frozen data has the size bound
`PolySize` at the base `𝔪` and `a′ = 2B₀ + 64`, under the frame of the node lemma at `V = l²`,
`1/8 ≤ Y ≤ 𝔪` and `0 ≤ s_i ≤ 60 log 𝔪`. -/
theorem scTestBound_node_poly (E 𝔪 𝔟 ρ CP Bs C ϑ B₀ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hk : StrictMono k) (h𝔪 : 2048 ≤ 𝔪) (hY8 : 1 / 8 ≤ m.im) (hYm : m.im ≤ 𝔪)
    (h𝔟 : 1 < 𝔟) (hji : k j ≤ i) (hij : i < k (j + 1))
    (hord : stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ (l : ℝ) ^ 2) (hs0 : 0 ≤ gridTime g i)
    (hs : gridTime g i ≤ 60 * Real.log 𝔪) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hB₀ : 0 ≤ B₀) :
    PolySize (stageData E 𝔪 𝔟 ρ m g c k ω i) 𝔪 (2 * B₀ + 64) := by
  have hY : 0 < m.im := by linarith
  obtain ⟨-, -, -, -, hdat⟩ := stepTestProb_node E 𝔪 𝔟 ρ CP Bs C ϑ ((l : ℝ) ^ 2) m g c k ω j i hk
    (by linarith) hY h𝔟 hji hij hord hQ hδ hVm
  set d := stageData E 𝔪 𝔟 ρ m g c k ω i with hd
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := by
    intro x
    have h1 := hord.2.1 x
    have h2 : (m / (m.im : ℂ)).im = 1 := by
      rw [Complex.div_ofReal_im, div_self hY.ne']
    have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
    rw [Complex.sub_im, h2] at h3
    have := abs_le.1 (h3.trans (h1.trans hδ))
    change 1 / 2 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 3 / 2
    constructor <;> linarith [this.1, this.2]
  have h := stb_poly (𝔟 := 𝔪) (Ab := 1) d (by rw [hdat]; rfl) (by rw [hdat]; rfl) hy hY8 hYm hs0
    hs h𝔪 hl (by rw [Real.rpow_one]) (by linarith) hB₀
  rwa [one_mul] at h

end Node

end Anderson2D.Stage
