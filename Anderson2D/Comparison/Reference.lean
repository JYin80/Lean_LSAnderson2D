module

public import Anderson2D.Comparison.Restore
public import Anderson2D.Comparison.ProbedEntry
public import Anderson2D.Transmission.ProbeRemoval
public import Anderson2D.Transmission.TwoCut

/-!
# The reference bound, (46.15)

Removing the two probes from the restored product law gives `E |(H_N - E)^{-1}_{ij}|^{1/8} ≤
C N^{-25}` for `d(i, j) ≥ N/20` under the terminal smallness; this is the hypothesis of the
two-cut decay.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 256

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### Auxiliary facts -/

/-- The torus distance is symmetric. -/
private theorem reference_torusDist_comm {l : ℕ} [NeZero l] (x y : Site l) :
    torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- The exponent arithmetic of the probe removal: with `γ = N^{-2}` and the bound
`C₄ N^{-101}` on the scattering moment, `N^{1/4} (C₄ N^{-101})^{1/4} = C₄^{1/4} N^{-25}`. -/
private theorem reference_exponent (N C₄ : ℝ) (hN : 0 < N) (hC₄ : 0 ≤ C₄) :
    N ^ (1 / 4 : ℝ) * (C₄ * N ^ (-(101 : ℝ))) ^ (1 / 4 : ℝ) =
      C₄ ^ (1 / 4 : ℝ) * N ^ (-(25 : ℝ)) := by
  rw [Real.mul_rpow hC₄ (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le, ← mul_assoc,
    mul_comm (N ^ (1 / 4 : ℝ)) (C₄ ^ (1 / 4 : ℝ)), mul_assoc, ← Real.rpow_add hN]
  congr 2
  norm_num

/-- The correction factor of the probe removal is at most `2^{3/4}` once `M ≤ N`, `1 ≤ M`. -/
private theorem reference_factor (N M : ℝ) (hN : 1 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (1 + N ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  have h1 : M ^ (1 / 6 : ℝ) ≤ N ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hM0.le hMN (by norm_num)
  have h2 : N ^ (-(2 / 3 : ℝ)) * N ^ (1 / 6 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have h3 : N ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN0.le _)) h2
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)

/-! ### The reference bound -/

/-- (46.15) in the form used by (46.18):
`E |(H_N - E)^{-1}_{ij}|^{1/8} ≤ C N^{-B/4}` for `d(i, j) ≥ N/20` under (41.1). -/
theorem reference_moment {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ ε₀ C₅ : ℝ, 0 < ε₀ ∧ 0 < C₅ ∧
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ : Site N,
      TerminalSmall χ M D₁ D₂ Db cc N c₀ τ T n ε₀ →
      ∀ i j : Site N, (N : ℝ) / 20 ≤ torusDist i j →
        greenMoment M cc.E (1 / 8) i j ≤ ENNReal.ofReal (C₅ * (N : ℝ) ^ (-(25 : ℝ))) := by
  obtain ⟨D₂₀, hrp⟩ := restore_product hK
  obtain ⟨C, hC, hrem⟩ := probe_removal
  refine ⟨D₂₀, fun D₂ hD₂ => ?_⟩
  obtain ⟨ε₀, C₄, hε₀, hC₄, hrp'⟩ := hrp D₂ hD₂
  refine ⟨ε₀, (2 : ℝ) ^ (3 / 4 : ℝ) * C * C₄ ^ (1 / 4 : ℝ), hε₀, by positivity,
    fun CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hrp' CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  refine ⟨max (max M₁ M₂) 1, fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ hsm i j hij => ?_⟩
  obtain ⟨⟨hMa, hMb⟩, hMc⟩ := by simpa only [max_le_iff] using hM
  have hM0 : 0 < M := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  -- `M ≤ M⁴ ≤ N`
  have hMN : M ≤ N := by
    obtain ⟨-, -, -, -, hscale, -⟩ := hM₂ M hMb Y hY1 hY2
    have hNdef : (N : ℝ) = (refSide M CN (trialMass M / Y) : ℝ) := by
      rw [hS.2.2.2.1]
    have h4 : M ≤ M ^ 4 := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 4 := pow_le_pow_right₀ hMc (by norm_num)
    linarith
  -- the pair `(i, j)` is distinct
  have hji : j ≠ i := by
    intro h
    have h0 : torusDist i i = 0 := by simp [torusDist, cyclicDist]
    rw [h, h0] at hij
    have : (0 : ℝ) < (N : ℝ) / 20 := by positivity
    simp only [Nat.cast_zero] at hij
    linarith
  have hdist : (N : ℝ) / 20 ≤ torusDist j i := by
    rw [reference_torusDist_comm]
    exact hij
  have hrestore := hM₁ M hMa Y hY1 hY2 cc τ T n N hS c₀ hsm j i hdist
  have hγ : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hae := probedEntry_eq M cc.E ((N : ℝ) ^ (-(2 : ℝ))) hM0 hγ N j i hji
  have hint : ∫⁻ ω, ENNReal.ofReal (‖probedEntry M cc.E ((N : ℝ) ^ (-(2 : ℝ))) j i ω‖ ^
        (1 / 2 : ℝ)) ∂noiseLaw N ≤ ENNReal.ofReal (C₄ * (N : ℝ) ^ (-(101 : ℝ))) := by
    refine le_trans (le_of_eq (lintegral_congr_ae (hae.mono fun ω hω => ?_))) hrestore
    exact congrArg (fun z => ENNReal.ofReal (‖z‖ ^ (1 / 2 : ℝ))) hω
  refine le_trans (hrem M cc.E hM0 N j i (C₄ * (N : ℝ) ^ (-(101 : ℝ)))
    (mul_nonneg hC₄.le (Real.rpow_nonneg (by linarith) _)) hint) (ENNReal.ofReal_le_ofReal ?_)
  have hfac := reference_factor (N : ℝ) M hNr (by linarith) hMN
  have hexp := reference_exponent (N : ℝ) C₄ (by linarith) hC₄.le
  have hCC : 0 ≤ C * (C₄ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(25 : ℝ))) := by positivity
  calc C * (N : ℝ) ^ (1 / 4 : ℝ) * (C₄ * (N : ℝ) ^ (-(101 : ℝ))) ^ (1 / 4 : ℝ) *
        (1 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ)
      = C * ((N : ℝ) ^ (1 / 4 : ℝ) * (C₄ * (N : ℝ) ^ (-(101 : ℝ))) ^ (1 / 4 : ℝ)) *
        (1 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ) := by ring
    _ = C * (C₄ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(25 : ℝ))) *
        (1 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ) := by rw [hexp]
    _ ≤ C * (C₄ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(25 : ℝ))) * (2 : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hfac hCC
    _ = (2 : ℝ) ^ (3 / 4 : ℝ) * C * C₄ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(25 : ℝ)) := by ring

/-- The conclusion of `reference_moment` is the hypothesis of `twoCut_decay`, (46.18): with the
two-cut constant `A` chosen before all parameters. -/
theorem reference_twoCut :
    ∃ A : ℝ, 0 < A ∧ ∀ M E C₅ : ℝ, 0 < M → 0 ≤ C₅ → ∀ (N : ℕ) [NeZero N], 48 ≤ N →
      (∀ i j : Site N, (N : ℝ) / 20 ≤ torusDist i j →
        greenMoment M E (1 / 8) i j ≤ ENNReal.ofReal (C₅ * (N : ℝ) ^ (-(25 : ℝ)))) →
      A * C₅ * M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) ≤ 1 / 2 →
      ∀ (l : ℕ) [NeZero l] (x y : Site l), greenMoment M E (1 / 8) x y ≤
        ENNReal.ofReal (A * M ^ (1 / 16 : ℝ) *
          Real.exp (-(2 * Real.log 2) * (torusDist x y : ℝ) / N)) := by
  obtain ⟨A, hA, h⟩ := twoCut_decay
  exact ⟨A, hA, fun M E C₅ hM hC₅ N _ hN href => h M E C₅ hM hC₅ N hN href⟩

end Anderson2D.Comparison
