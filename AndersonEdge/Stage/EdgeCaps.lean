module

public import AndersonEdge.Warm.EdgeDefs
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.Stage.Caps
public import AndersonEdge.Warm.FreeFourth

/-!
# The allowances of the warm stage for `K` above the size (§18.3)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-! ### Auxiliary estimates -/

/-- The exponent `d` of §18.3 [sec:mixture] as a quotient of numerals. -/
private theorem caps_dExp : dExp = 1 / 10 ^ 10 := by norm_num [dExp]

/-- The exponent `a` of §18.3 [sec:mixture] as a quotient of numerals. -/
private theorem caps_aExp : aExp = 1 / 3200000000 := by norm_num [aExp]

/-- The allowances `A(s) = u^{.23}e^{−(s−s₀)/100} + 𝔟^a`, `B_♭ = B_* + 𝔟^{−b_j}A⁴` of the warm stage
under the hypotheses of the clean evolution: `CapHyp` at `K = u/Y`; from `s₀` on
`B_♭/K ≤ u^{−.069}`; at `s₀`, `A² ≥ u^{.46}`, `𝔟^{.0033} ≤ u^{−.9}B_♭` and
`A⁴ ≤ 16K𝔟^{−dExp/250}`. -/
theorem edgeCaps_clean (c C Ab Bs : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab) (hBs : 0 < Bs) :
    ∃ u₀ : ℝ, ∀ (B₀ u γ 𝔟 : ℝ), u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    let s₀ := dExp * Real.log 𝔟
    let K := u / m.im
    CapHyp (twA u 𝔟 s₀) (twBflat Bs u 𝔟 s₀) K 𝔟 s₀ (Real.log u)
        ((Bs + 2) * 𝔟 ^ (-(dExp / 20))) (Bs + 1) 2 ∧
      (∀ s : ℝ, s₀ ≤ s → twBflat Bs u 𝔟 s₀ s / K ≤ u ^ (-(0.069 : ℝ))) ∧
      u ^ (0.46 : ℝ) ≤ twA u 𝔟 s₀ s₀ ^ 2 ∧
      𝔟 ^ (0.0033 : ℝ) ≤ u ^ (-(0.9 : ℝ)) * twBflat Bs u 𝔟 s₀ s₀ ∧
      twA u 𝔟 s₀ s₀ ^ 4 ≤ 16 * K * 𝔟 ^ (-(dExp / 250)) := by
  obtain ⟨u₁, h1⟩ := tw_capHyp c C Ab Bs hc hC hAb hBs
  obtain ⟨u₂, h2⟩ := tw_margin c C Ab Bs hc hC hAb hBs
  refine ⟨max (max u₁ u₂) (Real.exp (1000000 * Ab + 100 * C + 1)), ?_⟩
  intro B₀ u γ 𝔟 hu l _ E m h s₀ K
  obtain ⟨-, -, h𝔟, h𝔟2, hu𝔟, -⟩ := h.base
  have hu1 : u₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hu2 : u₂ ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hu3 : Real.exp (1000000 * Ab + 100 * C + 1) ≤ u := (le_max_right _ _).trans hu
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu3
  have hΛ : 1000000 * Ab + 100 * C + 1 ≤ Real.log u := (Real.le_log_iff_exp_le hupos).2 hu3
  have hΛ0 : 0 ≤ Real.log u := by linarith
  have hcY : c ≤ m.im := h.free.im_ge
  have hY : 0 < m.im := lt_of_lt_of_le hc hcY
  have hYC : m.im ≤ C * (2 + Real.log u) :=
    h.free.im_le.trans (le_mul_of_one_le_right hC.le (by linarith))
  have hcap := h1 u 𝔟 m.im hu1 h𝔟 h𝔟2 hu𝔟 hcY hYC
  obtain ⟨hB, hA2, hb⟩ := h2 u 𝔟 m.im hu2 h𝔟 h𝔟2 hu𝔟 hcY hYC
  have hK : 0 < K := div_pos hupos hY
  refine ⟨hcap, fun s hs => ?_, hA2, hb, ?_⟩
  · exact (div_le_div_of_nonneg_right (hB s hs).1 hK.le).trans (hB s hs).2
  have hML : Real.log u ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log hupos hu𝔟
    rwa [Real.log_rpow h𝔟] at this
  have hℓ : 0 ≤ Real.log 𝔟 := by
    have h3 : Ab * 0 ≤ Ab * Real.log 𝔟 := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hLM : Real.log 𝔟 ≤ Real.log u + 1 := by
    have := Real.log_le_log h𝔟 h𝔟2
    rw [Real.log_mul (by norm_num) hupos.ne'] at this
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hPe : 𝔟 ^ aExp = Real.exp (Real.log 𝔟 / 3200000000) := by
    rw [Real.rpow_def_of_pos h𝔟, caps_aExp]; congr 1; ring
  have hXe : u ^ (0.23 : ℝ) = Real.exp (0.23 * Real.log u) := by
    rw [Real.rpow_def_of_pos hupos, mul_comm]
  have hPX : 𝔟 ^ aExp ≤ u ^ (0.23 : ℝ) := by
    rw [hPe, hXe]
    exact Real.exp_le_exp.2 (by linarith)
  have hAe : twA u 𝔟 s₀ s₀ = u ^ (0.23 : ℝ) + 𝔟 ^ aExp := by
    simp [twA]
  have hA0 : 0 ≤ twA u 𝔟 s₀ s₀ := by
    rw [hAe]; positivity
  have hA : twA u 𝔟 s₀ s₀ ≤ 2 * Real.exp (0.23 * Real.log u) := by
    rw [hAe, ← hXe]; linarith
  have hA4 : twA u 𝔟 s₀ s₀ ^ 4 ≤ 16 * Real.exp (0.92 * Real.log u) := by
    have e : (2 * Real.exp (0.23 * Real.log u)) ^ 4 = 16 * Real.exp (0.92 * Real.log u) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 1
      · norm_num
      · congr 1; push_cast; ring
    exact e ▸ pow_le_pow_left₀ hA0 hA 4
  have hQ : 𝔟 ^ (-(dExp / 250)) = Real.exp (-(Real.log 𝔟 / 2500000000000)) := by
    rw [Real.rpow_def_of_pos h𝔟, caps_dExp]; congr 1; ring
  have hKe : K = Real.exp (Real.log u - Real.log m.im) := by
    rw [Real.exp_sub, Real.exp_log hupos, Real.exp_log hY]
  have hlogY : Real.log m.im ≤ C := by
    linarith [Real.log_le_sub_one_of_pos hY, h.free.im_le]
  refine hA4.trans ?_
  rw [hQ, hKe, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)

/-- The choice of the exponent `A_b` (§17.1): from `u ≤ 𝔟^{A₀}` and `l ≤ u^{B₀+1}` there is one
`A_b ≥ A₀`, fixed after `A₀` and `B₀`, with `u ≤ 𝔟^{A_b}` and `l ≤ 𝔟^{30A_b}`. -/
theorem edgeAb_exists (A₀ B₀ : ℝ) (hA₀ : 1 ≤ A₀) (hB₀ : 0 ≤ B₀) : ∃ Ab : ℝ, A₀ ≤ Ab ∧ 1 ≤ Ab ∧
    ∀ u 𝔟 l : ℝ, 1 ≤ u → 1 ≤ 𝔟 → 0 ≤ l → u ≤ 𝔟 ^ A₀ → l ≤ u ^ (B₀ + 1) →
      u ≤ 𝔟 ^ Ab ∧ l ≤ 𝔟 ^ (30 * Ab) := by
  refine ⟨max A₀ (A₀ * (B₀ + 1) / 30), le_max_left _ _, hA₀.trans (le_max_left _ _), ?_⟩
  intro u 𝔟 l hu h𝔟 _ hu𝔟 hl
  refine ⟨hu𝔟.trans (Real.rpow_le_rpow_of_exponent_le h𝔟 (le_max_left _ _)), ?_⟩
  have h𝔟0 : 0 ≤ 𝔟 := by linarith
  calc l ≤ u ^ (B₀ + 1) := hl
    _ ≤ (𝔟 ^ A₀) ^ (B₀ + 1) := Real.rpow_le_rpow (by linarith) hu𝔟 (by linarith)
    _ = 𝔟 ^ (A₀ * (B₀ + 1)) := (Real.rpow_mul h𝔟0 _ _).symm
    _ ≤ 𝔟 ^ (30 * max A₀ (A₀ * (B₀ + 1) / 30)) :=
        Real.rpow_le_rpow_of_exponent_le h𝔟
          (by linarith [le_max_right A₀ (A₀ * (B₀ + 1) / 30)])

end AndersonEdge
