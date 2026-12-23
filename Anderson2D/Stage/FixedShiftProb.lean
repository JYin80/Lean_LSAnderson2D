module

public import Anderson2D.Stage.FixedShiftScale

/-!
# Failure probability of the tests of the fixed shifts

§14.3 of Proposition 8 [wa:prop]: the tests of the fixed shifts are causal and measurable, and fail
with conditional probability at most `𝔪^{−D_*}/64`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-- The entropy row: the number of averages of atoms of one level is absorbed by the Gaussian
bound of the scalar tests at that level. -/
private theorem fs_union {Θ x c : ℝ} {M : ℕ} (hΘ : 2 ^ 30 ≤ Θ) (hc1 : 1 ≤ c)
    (hc : Real.log c ≤ Θ) (hx : Θ ^ 1000 ≤ x) (hM : (M : ℝ) ≤ 2 * (x / Θ ^ 150)) :
    c ^ (2 * M) * (4 * Real.exp (-(x / (524288 * Θ ^ 10)))) ≤ 4 * Real.exp (-Θ) := by
  have hΘ0 : 0 < Θ := by linarith [show (0 : ℝ) < 2 ^ 30 by norm_num]
  have hΘ1 : 1 ≤ Θ := by linarith [show (1 : ℝ) ≤ 2 ^ 30 by norm_num]
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < Θ ^ 1000).trans_le hx
  have hl := Real.log_nonneg hc1
  have h1 : c ^ (2 * M) = Real.exp ((2 * M : ℕ) * Real.log c) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h2 : ((2 * M : ℕ) : ℝ) * Real.log c ≤ 4 * (x / Θ ^ 149) := by
    push_cast
    calc 2 * (M : ℝ) * Real.log c ≤ 2 * (2 * (x / Θ ^ 150)) * Θ := by gcongr
      _ = 4 * (x / Θ ^ 149) := by field_simp; ring
  have h3 : 4 * (x / Θ ^ 149) ≤ x / (2 * (524288 * Θ ^ 10)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 4 * (2 * 524288) * Θ ^ 10 ≤ Θ ^ 149 := by
      calc 4 * (2 * 524288) * Θ ^ 10 ≤ Θ * Θ ^ 10 := by
            gcongr; exact le_trans (by norm_num) hΘ
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ 149 := pow_le_pow_right₀ hΘ1 (by norm_num)
    nlinarith
  have h5 : Θ ≤ x / (2 * (524288 * Θ ^ 10)) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hx
    calc Θ * (2 * (524288 * Θ ^ 10)) = 1048576 * Θ ^ 11 := by ring
      _ ≤ Θ * Θ ^ 11 := by gcongr; exact le_trans (by norm_num) hΘ
      _ = Θ ^ 12 := by ring
      _ ≤ Θ ^ 1000 := pow_le_pow_right₀ hΘ1 (by norm_num)
  have h6 : x / (524288 * Θ ^ 10) = 2 * (x / (2 * (524288 * Θ ^ 10))) := by field_simp
  rw [h1, mul_left_comm, ← Real.exp_add]
  gcongr
  linarith

/-- The chaos row: the second-order sums of the shifts of the tests. -/
private theorem fs_chaos {L C A μ 𝔪 DS : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔪L : 𝔪 ≤ L) (hC : 6144 * C ^ 2 ≤ 𝔪)
    (hC0 : 0 < C) (hDS : 0 ≤ DS) (hμ : μ ≤ L ^ (-(2 * A + 12 + DS))) :
    (2 * L + 2) * (L ^ 2 * (8 * (1 / 𝔪 * μ * (1 / 𝔪) * L ^ 2 * (C * L ^ A) ^ 2) /
      (L ^ (-(3 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-DS) / 192 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hL1 : 1 ≤ L := h𝔪.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have e1 : (L ^ (-(3 : ℝ))) ^ 2 = L ^ (-(6 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have e2 : L ^ (1 + (2 : ℝ) + 2 + 2 * A + 6) * L ^ (-(2 * A + 12 + DS)) = L⁻¹ * L ^ (-DS) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
  have e3 : L * L ^ 2 * L ^ 2 * (L ^ A) ^ 2 / L ^ (-(6 : ℝ)) =
      L ^ (1 + (2 : ℝ) + 2 + 2 * A + 6) := by
    rw [Real.rpow_neg hL0.le, div_inv_eq_mul, Real.rpow_add hL0, Real.rpow_add hL0,
      Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one, mul_comm 2 A, Real.rpow_mul hL0.le]
    norm_cast
  have h1 : L ^ (-DS) ≤ 𝔪 ^ (-DS) := Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪L (by linarith)
  have hp : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hp6 : 0 < L ^ (-(6 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hpD : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
  rw [e1]
  calc (2 * L + 2) * (L ^ 2 * (8 * (1 / 𝔪 * μ * (1 / 𝔪) * L ^ 2 * (C * L ^ A) ^ 2) /
        L ^ (-(6 : ℝ)))) ≤ (2 * L + 2 * L) * (L ^ 2 * (8 * (1 / 1 * L ^ (-(2 * A + 12 + DS)) *
          (1 / 1) * L ^ 2 * (C * L ^ A) ^ 2) / L ^ (-(6 : ℝ)))) := by
        have : 1 / 𝔪 * μ * (1 / 𝔪) ≤ 1 / 1 * L ^ (-(2 * A + 12 + DS)) * (1 / 1) := by
          have h2 : 0 < L ^ (-(2 * A + 12 + DS)) := Real.rpow_pos_of_pos hL0 _
          calc 1 / 𝔪 * μ * (1 / 𝔪) ≤ 1 / 𝔪 * L ^ (-(2 * A + 12 + DS)) * (1 / 𝔪) := by gcongr
            _ ≤ _ := by gcongr
        by_cases hμ0 : 0 ≤ μ
        · gcongr; linarith
        · have h3 : 1 / 𝔪 * μ * (1 / 𝔪) ≤ 0 := by
            have : 1 / 𝔪 * μ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            exact mul_nonpos_of_nonpos_of_nonneg this (by positivity)
          have h4 : (2 * L + 2) * (L ^ 2 * (8 * (1 / 𝔪 * μ * (1 / 𝔪) * L ^ 2 * (C * L ^ A) ^ 2) /
              L ^ (-(6 : ℝ)))) ≤ 0 := by
            have h5 : 8 * (1 / 𝔪 * μ * (1 / 𝔪) * L ^ 2 * (C * L ^ A) ^ 2) ≤ 0 := by
              have := mul_nonpos_of_nonpos_of_nonneg h3
                (by positivity : 0 ≤ L ^ 2 * (C * L ^ A) ^ 2)
              nlinarith
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (mul_nonpos_of_nonneg_of_nonpos (by positivity)
                (div_nonpos_of_nonpos_of_nonneg h5 hp6.le))
          exact h4.trans (by have := Real.rpow_pos_of_pos hL0 (-(2 * A + 12 + DS)); positivity)
    _ = 32 * C ^ 2 * (L * L ^ 2 * L ^ 2 * (L ^ A) ^ 2 / L ^ (-(6 : ℝ)) *
          L ^ (-(2 * A + 12 + DS))) := by ring
    _ = 32 * C ^ 2 * (L⁻¹ * L ^ (-DS)) := by rw [e3, e2]
    _ ≤ 32 * C ^ 2 * (𝔪⁻¹ * 𝔪 ^ (-DS)) := by gcongr
    _ = 32 * C ^ 2 / 𝔪 * 𝔪 ^ (-DS) := by ring
    _ ≤ 1 / 192 * 𝔪 ^ (-DS) := by
        refine mul_le_mul_of_nonneg_right ?_ hpD.le
        rw [div_le_iff₀ h𝔪0]; linarith
    _ = _ := by ring

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The three failure rates of one stage: draws, second-order sums, scalar tests. -/
private theorem fs_rates {𝔪 𝔟 Θ K B₀ DS : ℝ} {g : GridNodes n} (hS : fixed_Size K 𝔪 𝔟 Θ)
    (hDS : 0 < DS) (hK1 : 2 ^ 30 ≤ K) (hK2 : 6144 * fixed_C₁ ^ 2 ≤ K)
    (hK3 : DS + 4 * B₀ + 10 ≤ K) (h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1))
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * fixed_A₁ + 12 + DS))) (a b : ℕ) :
    2 * Fintype.card (Site l) * (∑ i ∈ Finset.Ico a (min b n),
          Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
        (2 * (l : ℝ) ^ 2 + 2) * (Fintype.card (Site l) ^ 2 *
          (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * Fintype.card (Site l) ^ 2 *
            (fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁) ^ 2) / fixed_ϖ l ^ 2)) +
        (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * (4 * Real.exp (-Θ))) ≤
      𝔪 ^ (-DS) / 64 := by
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [hS.h2]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hC1 : 1 ≤ fixed_C₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have hdraw : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico a (min b n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 192 := by
    have h30 : (2 : ℝ) ^ 30 ≤ 𝔪 := hK1.trans hS.h𝔪
    have hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h30 2)
      norm_num [Nat.factorial]
    refine (stb_rate_draw (l := l) g h𝔪1 (DS := DS + 1) hC h𝔪L hmesh (by linarith)
      (by linarith) a b).trans ?_
    have h1 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (192 : ℝ) ≤ 𝔪 * 12 by linarith)
      (Real.rpow_nonneg h𝔪0.le (-DS))
    linarith
  have hchaos := fs_chaos (L := (l : ℝ) ^ 2) (A := fixed_A₁) h𝔪1 h𝔪L (hK2.trans hS.h𝔪)
    (by linarith) hDS.le hmesh
  have hent : (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * (4 * Real.exp (-Θ))) ≤
      𝔪 ^ (-DS) / 192 := by
    have h1 : Real.exp (-Θ) ≤ 𝔪 ^ (-(DS + 4 * B₀ + 10)) := by
      rw [Real.rpow_def_of_pos h𝔪0, Real.exp_le_exp]
      have h2 := hS.log
      have h3 := mul_le_mul_of_nonneg_right hK3 hΛ
      linarith
    have h2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      congr 1; push_cast; ring
    have h30 : (2 : ℝ) ^ 30 ≤ 𝔪 := hK1.trans hS.h𝔪
    have h4 : 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(DS + 4 * B₀ + 10)) =
        𝔪 ^ (-DS) * 𝔪 ^ (-(6 : ℝ)) := by
      rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
      congr 1; ring
    have h5 : 𝔪 ^ (-(6 : ℝ)) ≤ 1 / 9216 := by
      calc 𝔪 ^ (-(6 : ℝ)) ≤ 𝔪 ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
        _ = 1 / 𝔪 := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) h30)
    have hpD : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
    calc (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * (4 * Real.exp (-Θ))) ≤
          (4 * (l : ℝ) ^ 2) * ((3 * (l : ℝ) ^ 2) * (4 * Real.exp (-Θ))) := by gcongr <;> linarith
      _ = 48 * ((l : ℝ) ^ 2 * (l : ℝ) ^ 2 * Real.exp (-Θ)) := by ring
      _ ≤ 48 * (𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(DS + 4 * B₀ + 10))) := by gcongr
      _ = 48 * (𝔪 ^ (-DS) * 𝔪 ^ (-(6 : ℝ))) := by rw [h4]
      _ ≤ 48 * (𝔪 ^ (-DS) * (1 / 9216)) := by gcongr
      _ = 𝔪 ^ (-DS) / 192 := by ring
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
  rw [hcard] at hdraw ⊢
  unfold fixed_ϖ
  linarith

/-- The entropy condition of the scalar tests at one level. -/
private theorem fs_entropy {𝔪 𝔟 Θ K B₀ β : ℝ} (hS : fixed_Size K 𝔪 𝔟 Θ) (hB₀ : 0 ≤ B₀)
    (hK1 : 2 ^ 30 ≤ K) (hK3 : 4 * B₀ + 10 ≤ K) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hβ0 : 0 < β) (e : ℤ)
    (he : Θ ^ 1000 * (β * ((2 : ℝ) ^ e) ^ 2) ≤ 1) :
    (Fintype.card (fixed_Lab (fixed_R 𝔪) (Site l)) : ℝ) ^ (2 * fixed_m Θ β (2 ^ e)) *
      (4 * Real.exp (-(1 / (524288 * (Θ ^ 10 * (β * ((2 : ℝ) ^ e) ^ 2)))))) ≤
      4 * Real.exp (-Θ) := by
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [hS.h2]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hK0 : 0 < K := by linarith [show (0 : ℝ) < 2 ^ 30 by norm_num]
  have hKΘ : K ≤ Θ := (le_add_of_nonneg_right (by positivity)).trans hS.log
  have hΘ0 : 0 < Θ := by linarith
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hy : 0 < β * ((2 : ℝ) ^ e) ^ 2 := by positivity
  have hx : Θ ^ 1000 ≤ 1 / (β * ((2 : ℝ) ^ e) ^ 2) := by rwa [le_div_iff₀ hy]
  have hc1 : (1 : ℝ) ≤ Fintype.card (fixed_Lab (fixed_R 𝔪) (Site l)) := by
    exact_mod_cast Fintype.card_pos
  have hlog : Real.log (Fintype.card (fixed_Lab (fixed_R 𝔪) (Site l))) ≤ Θ := by
    have h1 : (Fintype.card (fixed_Lab (fixed_R 𝔪) (Site l)) : ℝ) =
        2 * (fixed_R 𝔪 * (l : ℝ) ^ 2) + 1 := by
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
      push_cast
      rw [stb_card]
    have h2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      congr 1; push_cast; ring
    have h30 : (2 : ℝ) ^ 30 ≤ 𝔪 := hK1.trans hS.h𝔪
    have h3 : (fixed_R 𝔪 : ℝ) ≤ 𝔪 ^ 2 := by
      have h4 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 200 * Real.log 𝔪)).le
      have h5 := Real.log_le_sub_one_of_pos h𝔪0
      refine h4.trans ?_
      nlinarith
    have h6 : 2 * ((fixed_R 𝔪 : ℝ) * (l : ℝ) ^ 2) + 1 ≤ 𝔪 ^ (2 * B₀ + 5) := by
      have h7 : 𝔪 ^ (2 * B₀ + 5) = 𝔪 ^ 3 * 𝔪 ^ (2 * B₀ + 2) := by
        rw [← Real.rpow_natCast 𝔪 3, ← Real.rpow_add h𝔪0]; congr 1; push_cast; ring
      have h8 : 1 ≤ 𝔪 ^ (2 * B₀ + 2) := Real.one_le_rpow h𝔪1 (by linarith)
      rw [h7]
      calc 2 * ((fixed_R 𝔪 : ℝ) * (l : ℝ) ^ 2) + 1 ≤
            2 * (𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2)) + 𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2) := by
            have : 1 ≤ 𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2) :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ h𝔪1) h8
            gcongr
        _ = 3 * (𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2)) := by ring
        _ ≤ 𝔪 * (𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2)) := by gcongr; linarith
        _ = _ := by ring
    rw [h1]
    refine (Real.log_le_log (by positivity) h6).trans ?_
    rw [Real.log_rpow h𝔪0]
    have h9 := hS.log
    have := mul_le_mul_of_nonneg_right (show 2 * B₀ + 5 ≤ K by linarith) hΛ
    linarith
  have hM : (fixed_m Θ β (2 ^ e) : ℝ) ≤
      2 * (1 / (β * ((2 : ℝ) ^ e) ^ 2) / Θ ^ 150) := by
    have h1 : 1 / (Θ ^ 150 * (β * ((2 : ℝ) ^ e) ^ 2)) =
        1 / (β * ((2 : ℝ) ^ e) ^ 2) / Θ ^ 150 := by field_simp
    have h2 : 1 ≤ 1 / (β * ((2 : ℝ) ^ e) ^ 2) / Θ ^ 150 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact (pow_le_pow_right₀ (by linarith [show (1 : ℝ) ≤ 2 ^ 30 by norm_num])
        (by norm_num)).trans hx
    unfold fixed_m
    rw [h1]
    have h3 := (Nat.ceil_lt_add_one (by linarith :
      0 ≤ 1 / (β * ((2 : ℝ) ^ e) ^ 2) / Θ ^ 150)).le
    linarith
  have h5 := fs_union (hK1.trans hKΘ) hc1 hlog hx hM
  have h6 : 1 / (524288 * (Θ ^ 10 * (β * ((2 : ℝ) ^ e) ^ 2))) =
      1 / (β * ((2 : ℝ) ^ e) ^ 2) / (524288 * Θ ^ 10) := by field_simp
  rw [h6]
  exact h5

/-- The tests of the fixed shifts are causal in the corrections, measurable for the past at the end
of their stage, and fail with conditional probability at most `𝔪^{−D_*}/64` (§14.3). -/
theorem fixed_tests (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {E 𝔪 𝔟 ρ L₀ Θ Cp CP vlo vhi K B₀ DS CJ Cc : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
    (h : fixed_Env 𝔪 𝔟 ρ m g k N l L₀ Θ ((l : ℝ) ^ 2) (fixed_ϖ l) (fixed_ϖ l) Cp CP vlo vhi
      (fixed_R 𝔪)) (hS : fixed_Size K 𝔪 𝔟 Θ) (hY : 0 < m.im) (hB₀ : 0 ≤ B₀) (hDS : 0 < DS)
    (hK1 : 2 ^ 30 ≤ K) (hK2 : 6144 * fixed_C₁ ^ 2 ≤ K) (hK3 : DS + 4 * B₀ + 10 ≤ K)
    (hl : 𝔪 ^ 32 ≤ (l : ℝ)) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1))
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * fixed_A₁ + 12 + DS))) :
    StepTestsE (l := l) 𝔪 DS P k N (CorrHyp E 𝔪 𝔟 ρ m g k N CJ Cc)
      (fixed_T E 𝔪 𝔟 ρ m g k Θ (fixed_R 𝔪) (fixed_ϖ l)) := by
  have h𝔪2 := hS.h2
  have h𝔪1 := h.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hK0 : 0 < K := by linarith [show (0 : ℝ) < 2 ^ 30 by norm_num]
  have hKΘ : K ≤ Θ := (le_add_of_nonneg_right (by positivity)).trans hS.log
  have hΘ0 : 0 < Θ := by linarith
  have hL64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl 2
    rwa [← pow_mul] at this
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hL64
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪L
  have hL0 : 0 < (l : ℝ) ^ 2 := by linarith
  have hstep := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2
  have hϖ0 : 0 < fixed_ϖ l := Real.rpow_pos_of_pos hL0 _
  have hrv : ∀ s, 0 < remVar (1 / 𝔪) s := fun s => mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)
  refine ⟨fixed_causal E 𝔪 𝔟 ρ m g k h.hk Θ _ _, fun ℰ hℰ => ?_⟩
  have hs := hℰ.1.1
  have hme := hℰ.1.2
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hloc : ∀ r < N, ∀ X ∈ (fixed_vs l).map fixed_X, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
      k r ≤ i → i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r X i Z a b)
        (gridX g (1 / 𝔪) i ω) ∧
      ∀ y y' : Site l, ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r X i)
        (gridX g (1 / 𝔪) i ω) a b y y'‖ ≤ fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁ := by
    intro r hr X hX ω i h1 h2 a b
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hX
    have hv0 : 0 ≤ v := by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact le_rfl
      · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv
        positivity
    have hkk := h.hk (Nat.lt_add_one r)
    have hτ := stepTestProb_stop_le (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r
    have h2' : i < k (r + 1) := by omega
    have hOK := stepTestProb_stop_ok (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r (r := i - k r)
      (by omega)
    rw [show k r + (i - k r) = i by omega] at hOK
    obtain ⟨hsome, hgood⟩ := hOK
    rw [stageRoot_eq_E, hcE, ← stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k h.hk ω r i h1 h2'] at hsome
    rw [stageData_eq_E, hcE, ← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k h.hk ω r i h1 h2'] at hgood
    have h3 := hstep l E 𝔪 𝔟 ρ ((l : ℝ) ^ 2) m g ℰ k ω r i hs h.hk h𝔪0 hY h.h𝔟 h1 h2' h.hVY h.hYV
      h.hlV (h.hβV i (h2'.le.trans (h.hk.monotone hr))) h.hVm h.hρ h.hρW hsome hgood
    have h4 := h3.2.1 v hv0 a b
    rw [stageObsFn_eq_E, hcE]
    exact ⟨h4.1, h4.2.1⟩
  refine ⟨fun r hr => fixed_T_meas h.hk hY.ne' hme r fun X hX ω i h1 h2 a b =>
    (hloc r hr X hX ω i h1 h2 a b).1, fun r hr => ?_⟩
  have hβ : 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) := mul_pos (pow_pos hY 2) (hrv _)
  have hfail := fixed_T_fail P h.hk hY h𝔪0 hΘ0 (R := fixed_R 𝔪) hϖ0 hme r
    (K := fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁) (M := 1 / 𝔪 * g.mesh) (κ₀ := 4 * Real.exp (-Θ))
    (fun i => stb_stepVar_mesh g (one_div_pos.2 h𝔪0).le i) (by positivity) hβ
    (fun X hX ω i h1 h2 a b => (hloc r hr X hX ω i h1 h2 a b).1)
    (fun X hX ω i h1 h2 a b y y' => (hloc r hr X hX ω i h1 h2 a b).2 y y') ?_
  · refine stb_jfb_le ?_ hfail
    exact fs_rates hS hDS hK1 hK2 hK3 h𝔪L hlB hmesh _ _
  · exact fun e he => fs_entropy hS hB₀ hK1 (by linarith) hlB hβ e he

end Anderson2D.Stage
