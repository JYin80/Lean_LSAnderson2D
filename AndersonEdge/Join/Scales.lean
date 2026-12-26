module

public import AndersonEdge.Bridge
public import AndersonEdge.Period.Contract
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The scales of the common upper tail

The elementary inequalities of §67 [unified-test]: the region `|E| ≥ 4 - d₀` at the center of a
strip, the size of the test outside the free band, and the exponents of the relative tail after
(67.2) [eq:commonupper].
-/

@[expose] public section

open Filter

noncomputable section

namespace AndersonEdge

/-- `v ≤ c_λ` is the range `log(1/λ) ≥ 2πv` of §66 [growing]. -/
theorem le_edgeShift_iff {lam v : ℝ} :
    v ≤ edgeShift lam ↔ 2 * Real.pi * v ≤ Real.log (1 / lam) := by
  have h : edgeShift lam = Real.log (1 / lam) / (2 * Real.pi) := by
    unfold edgeShift invDisorder
    rw [Real.log_inv, Real.log_pow, one_div lam, Real.log_inv]
    field_simp
    push_cast
    ring
  rw [h, le_div_iff₀ (by positivity), mul_comm]

/-- A quadratic function is at most a multiple of the exponential for large arguments. -/
theorem quad_le_exp (a k : ℝ) (hk : 0 < k) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → a * (1 + u) ^ 2 ≤ k * Real.exp u := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (4 * |a|)
  rw [mul_zero] at h
  obtain ⟨u₀, hu⟩ := eventually_atTop.1 (h.eventually_le_const hk)
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu' => ?_⟩
  have h1 := hu u ((le_max_left _ _).trans hu')
  have h2 : 1 ≤ u := (le_max_right _ _).trans hu'
  have h3 : (1 + u) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have h4 : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg] at h1
  calc a * (1 + u) ^ 2 ≤ |a| * (4 * u ^ 2) :=
        mul_le_mul (le_abs_self a) h3 (by positivity) (abs_nonneg a)
    _ = 4 * |a| * (u ^ 2 * (Real.exp u)⁻¹) * Real.exp u := by field_simp
    _ ≤ _ := by gcongr

/-- **The region at the center of the strip.** For every `d₁` there is a `d₀` such that
`λ²(u - c_λ) ≤ d₀`, that is `|E| ≥ 4 - d₀` at the center, gives `λ²(u + 1) ≤ d₁` and `λ ≤ 1/4` for
large `u`, §67 [unified-test]. No separate threshold in `λ` occurs. -/
theorem strip_region {d₁ : ℝ} (hd : 0 < d₁) : ∃ d₀ u₀ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ 1 ≤ u₀ ∧
    ∀ u lam : ℝ, u₀ ≤ u → 0 < lam → lam ^ 2 * (u - edgeShift lam) ≤ d₀ →
      lam ^ 2 * (u + 1) ≤ d₁ ∧ lam ≤ 1 / 4 := by
  set ε := min (1 / 4) d₁ with hε
  have hε0 : 0 < ε := lt_min (by norm_num) hd
  refine ⟨min (d₁ / 2) (1 / 2), max 2 (2 / ε ^ 2), lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _),
    fun u lam hu hlam h => ?_⟩
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu3 : 2 / ε ^ 2 ≤ u := (le_max_right _ _).trans hu
  have h1 : lam ^ 2 * (u - edgeShift lam) ≤ d₁ / 2 := h.trans (min_le_left _ _)
  have h2 : lam ^ 2 * (u - edgeShift lam) ≤ 1 / 2 := h.trans (min_le_right _ _)
  have hc : lam ^ 2 * edgeShift lam ≤ lam / 6 := by
    have h3 : 2 * Real.pi * edgeShift lam ≤ Real.log (1 / lam) := le_edgeShift_iff.1 le_rfl
    have h4 : Real.log (1 / lam) ≤ 1 / lam := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / lam)]
    have h5 : edgeShift lam ≤ 1 / lam / 6 := by
      by_contra hn
      have hp : 0 < 1 / lam := by positivity
      have : 0 < edgeShift lam := by linarith
      nlinarith [Real.pi_gt_three]
    calc lam ^ 2 * edgeShift lam ≤ lam ^ 2 * (1 / lam / 6) := by gcongr
      _ = lam / 6 := by field_simp
  have hl1 : lam < 1 := by
    by_contra hn
    push Not at hn
    have h3 : edgeShift lam ≤ 0 := by
      have h4 : Real.log (1 / lam) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one hlam).2 hn)
      by_contra h5
      have := (le_edgeShift_iff (lam := lam)).1 le_rfl
      nlinarith [Real.pi_pos, mul_pos Real.pi_pos (not_le.1 h5)]
    nlinarith [one_le_pow₀ hn (n := 2)]
  have hl2 : lam ^ 2 ≤ ε ^ 2 := by
    have h3 : lam ^ 2 * u ≤ 2 := by nlinarith
    have h4 : lam ^ 2 * (2 / ε ^ 2) ≤ 2 := (mul_le_mul_of_nonneg_left hu3 (sq_nonneg _)).trans h3
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h4
    linarith
  have hl3 : lam ≤ ε := le_of_sq_le_sq hl2 hε0.le
  have hl4 : lam ≤ 1 / 4 := hl3.trans (min_le_left _ _)
  have hl5 : lam ≤ d₁ := hl3.trans (min_le_right _ _)
  exact ⟨by nlinarith, hl4⟩

/-- **The size of the test outside the free band.** A side `N` with `v - K ≤ log N ≤ C_N v + K` at
a point of the strip is between `2048` and `e^{C₃u}`, and `κ ≤ 1/2` for `B = 40`, `T = 2 + u`,
§67 [unified-test]. -/
theorem grow_scales {CN C₃ : ℝ} (hCN : 0 ≤ CN) (h : CN < C₃) (C K : ℝ) (hC : 0 ≤ C) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u v N : ℝ, u₀ ≤ u → |v - u| ≤ 1 → 0 < N → v - K ≤ Real.log N →
      Real.log N ≤ CN * v + K →
        2048 ≤ N ∧ N ≤ Real.exp (C₃ * u) ∧ periodRatio C (2 + u) N 40 ≤ 1 / 2 := by
  obtain ⟨u₁, h1, H⟩ := quad_le_exp (8 * C * Real.exp (1 + K)) 1 one_pos
  refine ⟨max u₁ (max (2048 + 1 + K) ((CN + K) / (C₃ - CN))), h1.trans (le_max_left _ _), ?_⟩
  intro u v N hu hv hN hN1 hN2
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu2 : 2048 + 1 + K ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu3 : (CN + K) / (C₃ - CN) ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hv' := abs_le.1 hv
  have e1 : Real.exp (u - 1 - K) ≤ N := by
    rw [← Real.le_log_iff_exp_le hN]
    linarith
  have e2 : 2048 ≤ N := by linarith [Real.add_one_le_exp (u - 1 - K)]
  have hu0 : 0 ≤ u := by linarith
  refine ⟨e2, ?_, ?_⟩
  · rw [← Real.log_le_iff_le_exp hN]
    rw [div_le_iff₀ (by linarith)] at hu3
    nlinarith
  · have h2 : N ^ (2 - (40 : ℝ) / 4) ≤ Real.exp (1 + K) * Real.exp (-u) := by
      calc N ^ (2 - (40 : ℝ) / 4) ≤ N ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = N⁻¹ := Real.rpow_neg_one N
        _ ≤ (Real.exp (u - 1 - K))⁻¹ := inv_anti₀ (Real.exp_pos _) e1
        _ = _ := by rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    have h3 := H u hu1
    unfold periodRatio
    calc C * (2 + u) ^ 2 * N ^ (2 - (40 : ℝ) / 4)
        ≤ C * (4 * (1 + u) ^ 2) * (Real.exp (1 + K) * Real.exp (-u)) := by
          gcongr
          nlinarith
      _ = (8 * C * Real.exp (1 + K) * (1 + u) ^ 2) * Real.exp (-u) / 2 := by ring
      _ ≤ (1 * Real.exp u) * Real.exp (-u) / 2 := by gcongr
      _ = 1 / 2 := by rw [one_mul, ← Real.exp_add]; simp

/-- **The double exponential tail.** With `N = e^{C₃u}` and `D ≥ e^{(C₃+1+δ)u}` the ratio of the two
bounds of (67.2) [eq:commonupper] is at most `e^{-e^u}`. The threshold in `u` depends on `δ` and not
on `D`. -/
theorem tail_scales {C C₃ δ : ℝ} (hC : 0 ≤ C) (hC₃ : 0 ≤ C₃) (hδ : 0 < δ) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u D : ℝ, u₀ ≤ u → Real.exp ((C₃ + 1 + δ) * u) ≤ D →
      12 * Real.exp (C₃ * u) ≤ D ∧ C * Real.exp (C₃ * u) ^ 2 *
        Real.exp (C * (2 + u) ^ 2 - Real.log 2 / 32 * (D / Real.exp (C₃ * u))) ≤
          Real.exp (-Real.exp u) := by
  obtain ⟨u₁, h1, H⟩ := quad_le_exp (5 * C + 2 * C₃) 1 one_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max u₁ (max 12 (64 / Real.log 2 / δ)), h1.trans (le_max_left _ _), fun u D hu hD => ?_⟩
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu2 : 12 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu3 : 64 / Real.log 2 / δ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  set N := Real.exp (C₃ * u) with hN
  have hN0 : 0 < N := Real.exp_pos _
  have e1 : Real.exp ((C₃ + 1 + δ) * u) = N * (Real.exp u * Real.exp (δ * u)) := by
    rw [hN, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have e2 : 64 / Real.log 2 ≤ Real.exp (δ * u) := by
    rw [div_le_iff₀ hδ] at hu3
    linarith [Real.add_one_le_exp (δ * u)]
  have e3 : 1 ≤ Real.exp (δ * u) := Real.one_le_exp (by positivity)
  have e4 : Real.exp u * Real.exp (δ * u) ≤ D / N := by
    rw [le_div_iff₀ hN0, mul_comm]
    rw [e1] at hD
    exact hD
  have e5 : 12 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  constructor
  · have : 12 * 1 ≤ Real.exp u * Real.exp (δ * u) := by gcongr
    calc 12 * N ≤ (Real.exp u * Real.exp (δ * u)) * N := by gcongr; linarith
      _ ≤ D / N * N := by gcongr
      _ = D := div_mul_cancel₀ _ hN0.ne'
  · have h3 := H u hu1
    have h4 : 2 * Real.exp u ≤ Real.log 2 / 32 * (D / N) := by
      calc 2 * Real.exp u = Real.log 2 / 32 * (Real.exp u * (64 / Real.log 2)) := by
            field_simp
            norm_num
        _ ≤ _ := by gcongr; exact (by gcongr : _ ≤ _).trans e4
    have h5 : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
    calc C * N ^ 2 * Real.exp (C * (2 + u) ^ 2 - Real.log 2 / 32 * (D / N))
        ≤ Real.exp C * Real.exp (2 * (C₃ * u)) *
            Real.exp (C * (2 + u) ^ 2 - Real.log 2 / 32 * (D / N)) := by
          have : N ^ 2 = Real.exp (2 * (C₃ * u)) := by
            rw [hN, ← Real.exp_natCast_mul]
            norm_num
          rw [this]
          gcongr
      _ = Real.exp (C + 2 * (C₃ * u) + (C * (2 + u) ^ 2 - Real.log 2 / 32 * (D / N))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have a1 : C + 2 * (C₃ * u) + C * (2 + u) ^ 2 ≤ (5 * C + 2 * C₃) * (1 + u) ^ 2 := by
            nlinarith [mul_nonneg hC (by nlinarith : 0 ≤ 4 * (1 + u) ^ 2 - (2 + u) ^ 2),
              mul_nonneg hC (by nlinarith : 0 ≤ (1 + u) ^ 2 - 1),
              mul_nonneg hC₃ (by nlinarith : 0 ≤ (1 + u) ^ 2 - u)]
          linarith

/-- The tail at a bounded side: for every `ε > 0` the ratio of the two bounds of
(67.2) [eq:commonupper] is at most `ε` from some `D₀ ≥ 12N` on, §67 [unified-test], bounded
strips. -/
theorem tail_bounded (C T : ℝ) {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) : ∃ D₀ : ℝ, 12 * N ≤ D₀ ∧
    ∀ D : ℝ, D₀ ≤ D →
      C * N ^ 2 * Real.exp (C * T ^ 2 - Real.log 2 / 32 * (D / N)) ≤ ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Tendsto (fun D : ℝ => Real.log 2 / 32 * (D / N)) atTop atTop :=
    (tendsto_id.atTop_div_const hN).const_mul_atTop (by positivity)
  have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
    (C * N ^ 2 * Real.exp (C * T ^ 2)))
  rw [mul_zero] at h2
  obtain ⟨D₁, H⟩ := eventually_atTop.1 (h2.eventually_le_const hε)
  refine ⟨max D₁ (12 * N), le_max_right _ _, fun D hD => ?_⟩
  refine le_trans (le_of_eq ?_) (H D ((le_max_left _ _).trans hD))
  simp only [Function.comp]
  rw [sub_eq_add_neg, Real.exp_add]
  ring

end AndersonEdge
