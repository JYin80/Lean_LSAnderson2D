module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameters of the transmission estimate

The scales `D`, `P`, `η_f`, the trial mass, the cell side, the candidate period, the reference
side and the passage time of Section 36 [bulk:upper], (37.1) [ph:scales] and (37.2) [ph:clock],
and the parameter inequalities that hold for all large `M`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace Anderson2D.Transmission

/-- `D = M^{10^{-4}}` of Section 36 [bulk:upper]. -/
def transD (M : ℝ) : ℝ := M ^ (1 / 10000 : ℝ)

/-- `P = M D^{-.00005}` of Section 36 [bulk:upper]. -/
def transP (M : ℝ) : ℝ := M * transD M ^ (-(5 / 100000) : ℝ)

/-- `η_f = e^{-128P}` of (23.2) [sharp:reserve]. -/
def etaF (M : ℝ) : ℝ := Real.exp (-128 * transP M)

/-- `𝔪 = (M^{-1} + η_f)^{-1}` of (23.2) [sharp:reserve]. -/
def trialMass (M : ℝ) : ℝ := (M⁻¹ + etaF M)⁻¹

/-- The cell side `L_c = ⌈M^{1/5}⌉` of (37.1) [ph:scales]. -/
def cellSide (M : ℝ) : ℕ := ⌈M ^ (1 / 5 : ℝ)⌉₊

/-- The candidate period `P_* = 100 L_c` of (37.1) [ph:scales]. -/
def candPeriod (M : ℝ) : ℕ := 100 * cellSide M

/-- The reference side `N = P_*⌈e^{C_N K}/P_*⌉` of (37.2) [ph:clock]. -/
def refSide (M CN K : ℝ) : ℕ := candPeriod M * ⌈Real.exp (CN * K) / candPeriod M⌉₊

/-- `s_* = 1000B(T + log(10V))` with `B = 100`, `T = C_T K`, `V = N^2` of (37.2) [ph:clock]. -/
def passTime (M CT CN K : ℝ) : ℝ :=
  1000 * 100 * (CT * K + Real.log (10 * (refSide M CN K : ℝ) ^ 2))

/-- `P = M^{1 - 5·10^{-9}}` exactly (Section 36 [bulk:upper]). -/
theorem transP_eq_rpow {M : ℝ} (hM : 0 < M) : transP M = M ^ (1 - 5 / 10 ^ 9 : ℝ) := by
  unfold transP transD
  rw [← Real.rpow_mul hM.le,
    show (1 - 5 / 10 ^ 9 : ℝ) = 1 + (1 / 10000 * -(5 / 100000)) by norm_num,
    Real.rpow_add hM, Real.rpow_one]

/-- `η_f ≤ M^{-1}` once `log M ≤ 128 P`, hence `M/2 ≤ 𝔪 ≤ M` (Section 36 [bulk:upper]). -/
theorem trialMass_bounds {M : ℝ} (hM : 0 < M) (hP : Real.log M ≤ 128 * transP M) :
    M / 2 ≤ trialMass M ∧ trialMass M ≤ M := by
  have hη : 0 < etaF M := Real.exp_pos _
  have hηle : etaF M ≤ M⁻¹ := by
    rw [etaF, ← Real.exp_log (inv_pos.2 hM), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith)
  have hMi : 0 < M⁻¹ := inv_pos.2 hM
  refine ⟨?_, ?_⟩
  · have h2 : M⁻¹ + etaF M ≤ 2 * M⁻¹ := by linarith
    calc M / 2 = (2 * M⁻¹)⁻¹ := by field_simp
      _ ≤ (M⁻¹ + etaF M)⁻¹ := inv_anti₀ (by positivity) h2
  · calc trialMass M = (M⁻¹ + etaF M)⁻¹ := rfl
      _ ≤ (M⁻¹)⁻¹ := inv_anti₀ hMi (by linarith)
      _ = M := inv_inv M

/-- Rows P2, P3, T1-a, T1-b of the parameter table, for all large `M`: with
`c ≤ Y ≤ B log M`, `K = 𝔪/Y` satisfies `M/2 ≤ 𝔪 ≤ M`, `log M ≤ P`, `9P ≤ K`, `1 ≤ K` and
`100 (log K)^4 ≤ 201 (log M)^4` (`P_acc = 100`, `A₀ = 201` in (45.1) [eq:FA1]). -/
theorem gate_parameters_eventually {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ M in atTop, ∀ Y : ℝ, c ≤ Y → Y ≤ B * Real.log M →
      M / 2 ≤ trialMass M ∧ trialMass M ≤ M ∧ Real.log M ≤ transP M ∧
        9 * transP M ≤ trialMass M / Y ∧ 1 ≤ trialMass M / Y ∧
        100 * Real.log (trialMass M / Y) ^ 4 ≤ 201 * Real.log M ^ 4 := by
  have hr : (0 : ℝ) < 1 - 5 / 10 ^ 9 := by norm_num
  have hε : (0 : ℝ) < 5 / 10 ^ 9 := by norm_num
  have h1 := (isLittleO_log_rpow_atTop hr).def (c := 1) one_pos
  have h2 := (isLittleO_log_rpow_atTop hε).def (c := 1 / (18 * B)) (by positivity)
  have h3 := Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (6 * |Real.log c|))
  filter_upwards [h1, h2, h3, eventually_gt_atTop (0 : ℝ)] with M h1 h2 h3 hM
  intro Y hcY hYB
  have hY : 0 < Y := lt_of_lt_of_le hc hcY
  have hlog1 : 1 ≤ Real.log M := le_trans (le_max_left _ _) h3
  have hlog6 : 6 * |Real.log c| ≤ Real.log M := le_trans (le_max_right _ _) h3
  have hPr : transP M = M ^ (1 - 5 / 10 ^ 9 : ℝ) := transP_eq_rpow hM
  have hpos : 0 < M ^ (1 - 5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM _
  have hpos' : 0 < M ^ (5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, one_mul] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos'] at h2
  have hlogP : Real.log M ≤ transP M := hPr ▸ le_trans (le_abs_self _) h1
  have hmass := trialMass_bounds hM (by linarith)
  have hsplit : M ^ (1 - 5 / 10 ^ 9 : ℝ) * M ^ (5 / 10 ^ 9 : ℝ) = M := by
    rw [← Real.rpow_add hM]; norm_num
  have hPlog : 18 * B * transP M * Real.log M ≤ M := by
    have hl : Real.log M ≤ 1 / (18 * B) * M ^ (5 / 10 ^ 9 : ℝ) := le_trans (le_abs_self _) h2
    have hPn : 0 ≤ transP M := hPr ▸ hpos.le
    calc 18 * B * transP M * Real.log M
        ≤ 18 * B * transP M * (1 / (18 * B) * M ^ (5 / 10 ^ 9 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = transP M * M ^ (5 / 10 ^ 9 : ℝ) := by field_simp
      _ = M := by rw [hPr, hsplit]
  have hK9 : 9 * transP M ≤ trialMass M / Y := by
    rw [le_div_iff₀ hY]
    have : 9 * transP M * (B * Real.log M) ≤ M / 2 := by nlinarith
    calc 9 * transP M * Y ≤ 9 * transP M * (B * Real.log M) :=
          mul_le_mul_of_nonneg_left hYB (by linarith)
      _ ≤ M / 2 := this
      _ ≤ trialMass M := hmass.1
  have hK1 : 1 ≤ trialMass M / Y := by linarith
  refine ⟨hmass.1, hmass.2, hlogP, hK9, hK1, ?_⟩
  have hKpos : 0 < trialMass M / Y := by linarith
  have hKle : trialMass M / Y ≤ M / c :=
    div_le_div₀ hM.le hmass.2 hc hcY
  have hlogK : Real.log (trialMass M / Y) ≤ Real.log M + |Real.log c| := by
    calc Real.log (trialMass M / Y) ≤ Real.log (M / c) := Real.log_le_log hKpos hKle
      _ = Real.log M - Real.log c := Real.log_div hM.ne' hc.ne'
      _ ≤ Real.log M + |Real.log c| := by linarith [neg_abs_le (Real.log c)]
  have hlogK0 : 0 ≤ Real.log (trialMass M / Y) := Real.log_nonneg hK1
  have hlogK' : Real.log (trialMass M / Y) ≤ 7 / 6 * Real.log M := by linarith
  have hpow : Real.log (trialMass M / Y) ^ 4 ≤ (7 / 6 * Real.log M) ^ 4 :=
    pow_le_pow_left₀ hlogK0 hlogK' 4
  have hΛ : 0 ≤ Real.log M ^ 4 := by positivity
  nlinarith [hpow, hΛ]

/-- Row D-e of the parameter table for all large `M`: if `N ≥ e^{500K}` with `K ≥ 9 log M`, then
`A C₁ M^{1/16} N^{-23} ≤ 1/2`, the smallness used in the two-cut recursion of Section 46.2
[step:KC5]. -/
theorem twoCut_smallness_eventually {A C₁ : ℝ} (hA : 0 < A) (hC₁ : 0 < C₁) :
    ∀ᶠ M in atTop, ∀ K N : ℝ, 9 * Real.log M ≤ K → Real.exp (500 * K) ≤ N →
      A * C₁ * M ^ (1 / 16 : ℝ) * N ^ (-(23 : ℝ)) ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * A * C₁))] with M hM
  intro K N hK hN
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hMA : 2 * A * C₁ ≤ M := le_trans (le_max_right _ _) hM
  have hM0 : 0 < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hlogN : 500 * K ≤ Real.log N := by
    rw [← Real.log_exp (500 * K)]; exact Real.log_le_log (Real.exp_pos _) hN
  have hNpow : N ^ (-(23 : ℝ)) ≤ (M ^ 2)⁻¹ := by
    rw [Real.rpow_def_of_pos hNpos, ← Real.exp_log (inv_pos.2 (pow_pos hM0 2)), Real.log_inv,
      Real.log_pow]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  have hM16 : M ^ (1 / 16 : ℝ) ≤ M := by
    calc M ^ (1 / 16 : ℝ) ≤ M ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = M := Real.rpow_one M
  have hp2 : 0 ≤ N ^ (-(23 : ℝ)) := (Real.rpow_pos_of_pos hNpos _).le
  calc A * C₁ * M ^ (1 / 16 : ℝ) * N ^ (-(23 : ℝ)) ≤ A * C₁ * M * (M ^ 2)⁻¹ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hM16 (by positivity)) hNpow hp2
        positivity
    _ = A * C₁ / M := by field_simp
    _ ≤ 1 / 2 := by rw [div_le_iff₀ hM0]; linarith

end Anderson2D.Transmission
