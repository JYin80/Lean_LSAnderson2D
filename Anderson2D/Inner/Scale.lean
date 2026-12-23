module

public import Anderson2D.Sharp.VolumeRows
public import Anderson2D.Sharp.ReturnTimes
public import Anderson2D.Sharp.Schedule
public import Anderson2D.Free.Central

/-!
# The scales of the central range

The height of the free root, the two volumes and the clock of §33.1, (33.1) [low:I:1].
-/

@[expose] public section

open Filter Topology
open Anderson2D Anderson2D.Sharp Anderson2D.Free

noncomputable section

namespace Anderson2D.Inner

/-- `a_* = D^{-.00008}` of (33.8) [inner:terminal]. -/
def aStar (M : ℝ) : ℝ := dPow M (-(8 / 100000))

/-- `|u| ≤ 3D^{-.003}`. -/
def CenEnergy (M u : ℝ) : Prop := |u| ≤ 3 * dPow M (-(3 / 1000))

/-- `K ≍ M/Λ` and `1 ≤ p ≤ C M/Λ`. -/
def CenRange (C M K p : ℝ) : Prop :=
  1 ≤ Real.log M ∧ M / Real.log M ≤ C * K ∧ K ≤ C * (M / Real.log M) ∧ 1 ≤ p ∧
    p ≤ C * (M / Real.log M)

/-- The two observations at the test energy `u`: `E` fixes the side, `b ≤ 1`. -/
def ObsAt (b₀ a M u : ℝ) : Obs → Prop
  | .spectral b E => b₀ ≤ b ∧ b ≤ 1 ∧ |u - E| ≤ 2 * (a + 1) / scale M E
  | .transmission => True

/-- `p/K` at most a multiple of `b`, or at most `δ`. -/
def volCoef (C δ : ℝ) : Obs → ℝ
  | .spectral b _ => C * b
  | .transmission => δ

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem cen_dPow_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `|u| ≤ 3 M^{-3·10^{-7}}` in the central window. -/
private theorem cen_abs_le {M u : ℝ} (hM : 0 ≤ M) (hu : CenEnergy M u) :
    |u| ≤ 3 * M ^ (-(3 / 10 ^ 7) : ℝ) := by
  have h : dPow M (-(3 / 1000)) = M ^ (-(3 / 10 ^ 7) : ℝ) := by
    rw [cen_dPow_eq hM]
    norm_num
  unfold CenEnergy at hu
  rwa [h] at hu

/-- Every constant multiple of `log M` is eventually at most `M^r`, for `r > 0`. -/
private theorem cen_mul_log_le (K : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ M in atTop, K * Real.log M ≤ M ^ r := by
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg h1
  have hpow : 0 ≤ M ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hΛ, Real.norm_of_nonneg hpow, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_left (le_abs_self K) hΛ
  nlinarith

/-- Every constant multiple of `log² M` is eventually at most `M`. -/
private theorem cen_mul_sq_log_le (K : ℝ) : ∀ᶠ M in atTop, K * Real.log M ^ 2 ≤ M := by
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 2)).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have h2 : 0 ≤ Real.log M ^ 2 := sq_nonneg _
  have hM0 : 0 ≤ M := by linarith
  rw [Real.norm_of_nonneg h2, id, Real.norm_of_nonneg hM0, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_right (le_abs_self K) h2
  nlinarith

/-- `log x ≤ log 5 − 3·10^{-7} log M` for `0 < x ≤ 5 M^{-3·10^{-7}}`. -/
private theorem cen_log_le {M x : ℝ} (hM : 0 < M) (hx : 0 < x)
    (h : x ≤ 5 * M ^ (-(3 / 10 ^ 7) : ℝ)) :
    Real.log x ≤ Real.log 5 - 3 / 10 ^ 7 * Real.log M := by
  have h1 := Real.log_le_log hx h
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hM _).ne', Real.log_rpow hM] at h1
  linarith

/-- `M⁻¹ ≤ M^{-3·10^{-7}}` for `M ≥ 1`. -/
private theorem cen_inv_le {M : ℝ} (hM : 1 ≤ M) : M⁻¹ ≤ M ^ (-(3 / 10 ^ 7) : ℝ) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

/-- `h(v) ≤ 1 + log M` for `M ≥ 1`. -/
private theorem cen_height_le {M : ℝ} (hM : 1 ≤ M) (v : ℝ) : height M v ≤ 1 + Real.log M := by
  have hM0 : 0 < M := by linarith
  have h1 : Real.log (1 / (|v| + M⁻¹)) ≤ Real.log M := by
    refine Real.log_le_log (by positivity) ?_
    rw [one_div]
    exact inv_le_of_inv_le₀ hM0 (le_add_of_nonneg_left (abs_nonneg v))
  have h2 := max_le h1 (Real.log_nonneg hM)
  unfold height
  linarith

/-- `2·10^{-7} log M ≤ h(v)` for `|v| ≤ 4 M^{-3·10^{-7}}` and `log M ≥ 10^8`. -/
private theorem cen_le_height {M v : ℝ} (hM : 1 ≤ M) (hΛ : (10 : ℝ) ^ 8 ≤ Real.log M)
    (hv : |v| ≤ 4 * M ^ (-(3 / 10 ^ 7) : ℝ)) : 2 / 10 ^ 7 * Real.log M ≤ height M v := by
  have hM0 : 0 < M := by linarith
  have hden : 0 < |v| + M⁻¹ := by positivity
  have hlog := cen_log_le hM0 hden (by linarith [cen_inv_le hM])
  have h1 : Real.log (1 / (|v| + M⁻¹)) = -Real.log (|v| + M⁻¹) := by rw [one_div, Real.log_inv]
  have h2 := le_max_left (Real.log (1 / (|v| + M⁻¹))) 0
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  unfold height
  linarith

/-- `M^4 ≤ L_*` once `p ≥ 1 + 8 log M`. -/
private theorem cen_pow_le_hostSide {M : ℝ} (hM : 0 < M) (o : Obs)
    (h : 1 + 8 * Real.log M ≤ logVol o M) : M ^ 4 ≤ (hostSide o M : ℝ) := by
  have h1 : 1 ≤ hostSide o M := (hostSide_props o hM).1
  have hpos : (0 : ℝ) < (hostSide o M : ℝ) := by exact_mod_cast (by omega : 0 < hostSide o M)
  have hlog : Real.log (hostVol o M : ℝ) = 2 * Real.log (hostSide o M : ℝ) := by
    unfold hostVol
    push_cast
    rw [Real.log_pow]
    norm_num
  unfold logVol at h
  rw [hlog] at h
  refine (Real.log_le_log_iff (by positivity) hpos).1 ?_
  rw [Real.log_pow]
  push_cast
  linarith

/-- First part: the free root at every side `l ≥ M^4` and its height. -/
theorem inner_root : ∃ cq Cq : ℝ, 0 < cq ∧ cq ≤ Cq ∧ ∀ᶠ M in atTop, ∀ u : ℝ, CenEnergy M u →
    ∀ 𝔪 : ℝ, M / 2 ≤ 𝔪 → 𝔪 ≤ M → ∀ (l : ℕ) [NeZero l], M ^ 4 ≤ (l : ℝ) →
    ∃ m : ℂ, FreeRoot l u (1 / 𝔪) m ∧ cq * Real.log M ≤ m.im ∧ m.im ≤ Cq * Real.log M ∧
      cq * height M u ≤ m.im ∧ m.im ≤ Cq * height M u := by
  obtain ⟨𝔪₀, h𝔪₀⟩ := freeRoot_central (2 / 10 ^ 7) (by norm_num) (1 / 2) (by norm_num)
  refine ⟨1 / 10 ^ 8, 10 ^ 7, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 * 𝔪₀),
    Real.tendsto_log_atTop.eventually_ge_atTop ((10 : ℝ) ^ 8),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10 ^ 7)).eventually_ge_atTop 3]
    with M hM2 hM𝔪 hΛ h3 u hu 𝔪 h𝔪1 h𝔪2 l _ hl
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hu' : |u| ≤ 3 * M ^ (-(3 / 10 ^ 7) : ℝ) := cen_abs_le hM0.le hu
  have hwin : |u| ≤ 𝔪 ^ (-(2 / 10 ^ 7) : ℝ) := by
    have h1 : 3 * M ^ (-(3 / 10 ^ 7) : ℝ) ≤ M ^ (-(2 / 10 ^ 7) : ℝ) := by
      have h2 : M ^ (-(2 / 10 ^ 7) : ℝ) =
          M ^ (1 / 10 ^ 7 : ℝ) * M ^ (-(3 / 10 ^ 7) : ℝ) := by
        rw [← Real.rpow_add hM0]
        norm_num
      rw [h2]
      exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hM0.le _)
    exact hu'.trans (h1.trans (Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪2 (by norm_num)))
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_left₀ h𝔪0.le h𝔪2 4).trans hl
  obtain ⟨⟨m, hm, -⟩, hall⟩ := h𝔪₀ 𝔪 (by linarith) l hl4 u hwin
  obtain ⟨-, hY, -, -⟩ := hall m hm
  -- the free height `h_f = log(16/(|u| + 1/𝔪))` is between `3·10^{-7} log M` and `2 log M`
  have hden : 0 < |u| + 1 / 𝔪 := by positivity
  have h𝔪inv : 1 / 𝔪 ≤ 2 * M⁻¹ := by
    refine (one_div_le_one_div_of_le (by positivity) h𝔪1).trans (le_of_eq ?_)
    rw [one_div_div, div_eq_mul_inv]
  have hMinv : M⁻¹ ≤ 1 / 𝔪 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le h𝔪0 h𝔪2
  have hfree : freeHeight u (1 / 𝔪) = Real.log 16 - Real.log (|u| + 1 / 𝔪) := by
    rw [freeHeight, Real.log_div (by norm_num) hden.ne']
  have h5 : Real.log (|u| + 1 / 𝔪) ≤ Real.log 5 - 3 / 10 ^ 7 * Real.log M :=
    cen_log_le hM0 hden (by linarith [cen_inv_le hM1])
  have hlow : -Real.log M ≤ Real.log (|u| + 1 / 𝔪) := by
    have h1 := Real.log_le_log (inv_pos.2 hM0)
      (hMinv.trans (le_add_of_nonneg_left (abs_nonneg u)))
    rwa [Real.log_inv] at h1
  have h516 : Real.log 5 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
  have h16 : Real.log 16 ≤ 15 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    linarith
  have hf1 : 3 / 10 ^ 7 * Real.log M ≤ freeHeight u (1 / 𝔪) := by
    rw [hfree]
    linarith
  have hf2 : freeHeight u (1 / 𝔪) ≤ 2 * Real.log M := by
    rw [hfree]
    linarith
  have hf0 : 0 ≤ freeHeight u (1 / 𝔪) := le_trans (by positivity) hf1
  rw [abs_le] at hY
  have hπ2 := Real.two_le_pi
  have hπ4 := Real.pi_le_four
  have hΛ0 : 0 ≤ Real.log M := by linarith
  have hy0 : 0 ≤ m.im := by
    by_contra hneg
    push Not at hneg
    have h1 : 2 * Real.pi * m.im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
    linarith [hY.1]
  have hylow : 15 / 10 ^ 9 * Real.log M ≤ m.im := by
    have h1 : 2 * Real.pi * m.im ≤ 2 * 4 * m.im :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith [hY.1]
  have hyup : m.im ≤ Real.log M := by
    have h1 : 2 * 2 * m.im ≤ 2 * Real.pi * m.im :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith [hY.2]
  have hh1 := cen_le_height hM1 hΛ (v := u)
    (hu'.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hM0.le _)))
  have hh2 := cen_height_le hM1 u
  exact ⟨m, hm, by linarith, by linarith, by linarith, by linarith⟩

/-- Second part: the clock at both observations, for every `Y ≍ Λ`. -/
theorem inner_clock (cq Cq : ℝ) (hc : 0 < cq) (hC : cq ≤ Cq) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b₀ δ : ℝ, 0 < b₀ → 0 < δ → ∀ᶠ M in atTop, ∀ (o : Obs) (u Y : ℝ),
    CenEnergy M u → ObsAt b₀ a M u o → cq * Real.log M ≤ Y → Y ≤ Cq * Real.log M →
      CenRange C M (trialMassOf o M / Y) (logVol o M) ∧
      logVol o M ≤ volCoef C δ o * (trialMassOf o M / Y) ∧
      100 * lastTime M ≤ logVol o M ∧ Real.exp (11 * lastTime M) ≤ hostSide o M ∧
      lastTime M + Real.log (Y * trialMassOf o M) ≤ -Real.log (excessVar o M) ∧
      M ^ 4 ≤ (hostSide o M : ℝ) := by
  have hCq : 0 < Cq := hc.trans_le hC
  have hci : 0 < 1 / cq := one_div_pos.2 hc
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 1 + 1 / cq + 2 * Cq + 7 * 10 ^ 8 + 13 * 10 ^ 8 * Cq :=
    ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith
  have hCci : 1 / cq ≤ C := by linarith
  have hC2 : 2 * Cq ≤ C := by linarith
  have hC7 : 7 * 10 ^ 8 ≤ C := by linarith
  have hC13 : 13 * 10 ^ 8 * Cq ≤ C := by linarith
  refine ⟨C, hC1, ?_⟩
  intro b₀ δ hb₀ hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((10 : ℝ) ^ 8), logVol_bounds, trialMassOf_bounds,
    return_time_rows (R := 1) (b := b₀) (c := cq) (B := Cq) (ε := 1) one_pos hb₀ hc hCq one_pos,
    logVol_div_K_transmission (B := Cq) (ε := δ) hCq hδ,
    cen_mul_log_le (4 * (a + 1)) (r := 1 / 2) (by norm_num),
    cen_mul_log_le 1 (r := 5 / 10 ^ 9) (by norm_num),
    cen_mul_sq_log_le (20 / b₀), cen_mul_sq_log_le 1]
    with M hM1 hΛ hlv hmass hrt htr hA hD hB hE o u Y hu hobs hcY hYC
  have hM0 : 0 < M := by linarith
  have hΛpos : 0 < Real.log M := by linarith
  have hΛ0 : 0 ≤ Real.log M := hΛpos.le
  have hΛ1 : 1 ≤ Real.log M := by linarith
  have hsq : Real.log M ^ 2 ≤ M := by simpa using hE
  have hP0 : 0 ≤ volP o M := by
    cases o with
    | spectral b E =>
      obtain ⟨hb1, -, -⟩ := hobs
      exact mul_nonneg (hb₀.le.trans hb1)
        (div_nonneg hM0.le (zero_le_one.trans (one_le_height M E)))
    | transmission =>
      change 0 ≤ Transmission.transP M
      rw [Transmission.transP_eq_rpow hM0]
      exact Real.rpow_nonneg hM0.le _
  have hco : o.CoeffGe b₀ := by
    cases o with
    | spectral b E => exact hobs.1
    | transmission => trivial
  obtain ⟨hp1, hp2⟩ := hlv o hP0
  obtain ⟨hm1, hm2⟩ := hmass o hP0
  have hmpos : 0 < trialMassOf o M := by linarith
  have hY : 0 < Y := (mul_pos hc hΛpos).trans_le hcY
  have hK : 0 < trialMassOf o M / Y := div_pos hmpos hY
  have hX : 0 < M / Real.log M := div_pos hM0 hΛpos
  have hKlow : M / Real.log M ≤ 2 * Cq * (trialMassOf o M / Y) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hΛpos hY]
    calc M * Y ≤ M * (Cq * Real.log M) := mul_le_mul_of_nonneg_left hYC hM0.le
      _ = 2 * Cq * (M / 2) * Real.log M := by ring
      _ ≤ 2 * Cq * trialMassOf o M * Real.log M := by gcongr
  have hKup : trialMassOf o M / Y ≤ 1 / cq * (M / Real.log M) := by
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ hY (mul_pos hΛpos hc)]
    calc trialMassOf o M * (Real.log M * cq) ≤ M * (Real.log M * cq) :=
          mul_le_mul_of_nonneg_right hm2 (mul_nonneg hΛ0 hc.le)
      _ ≤ M * Y := mul_le_mul_of_nonneg_left (by linarith) hM0.le
  have hh0 : height M 0 = 1 + Real.log M := by
    unfold height
    rw [abs_zero, zero_add, one_div, inv_inv, max_eq_left hΛ0]
  have hYh : Y ≤ Cq * height M 0 := by
    rw [hh0]
    exact hYC.trans (mul_le_mul_of_nonneg_left (by linarith) hCq.le)
  have key : logVol o M ≤ C * (M / Real.log M) ∧
      logVol o M ≤ volCoef C δ o * (trialMassOf o M / Y) := by
    cases o with
    | spectral b E =>
      obtain ⟨hb1, hb2, huE⟩ := hobs
      have hb : 0 < b := hb₀.trans_le hb1
      -- the center `E` stays in the window `|E| ≤ 4 D^{-.003}`
      have hhE : 0 < height M E := zero_lt_one.trans_le (one_le_height M E)
      have hdist : |u - E| ≤ M ^ (-(3 / 10 ^ 7) : ℝ) := by
        have h1 : 2 * (a + 1) / scale M E ≤ 4 * (a + 1) * Real.log M / M := by
          unfold scale
          rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hM0]
          have h2 : height M E ≤ 2 * Real.log M := (cen_height_le hM1 E).trans (by linarith)
          calc 2 * (a + 1) * height M E ≤ 2 * (a + 1) * (2 * Real.log M) :=
                mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = 4 * (a + 1) * Real.log M := by ring
        have h3 : 4 * (a + 1) * Real.log M / M ≤ M ^ (-(1 / 2) : ℝ) := by
          have h4 : M ^ (-(1 / 2) : ℝ) = M ^ (1 / 2 : ℝ) / M := by
            rw [← Real.rpow_sub_one hM0.ne']
            norm_num
          rw [h4]
          exact div_le_div_of_nonneg_right hA hM0.le
        exact huE.trans (h1.trans (h3.trans
          (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))))
      have hE4 : |E| ≤ 4 * M ^ (-(3 / 10 ^ 7) : ℝ) := by
        have h1 := abs_sub_abs_le_abs_sub E u
        rw [abs_sub_comm] at h1
        linarith [cen_abs_le hM0.le hu]
      have hlow := cen_le_height hM1 hΛ hE4
      -- `p ≤ 6.5·10^8 b M / log M`
      have hPX : volP (.spectral b E) M ≤ 5 * 10 ^ 6 * (b * (M / Real.log M)) := by
        have h1 : M / height M E ≤ 5 * 10 ^ 6 * (M / Real.log M) := by
          refine (div_le_div_of_nonneg_left hM0.le (by positivity) hlow).trans (le_of_eq ?_)
          field_simp
          ring
        calc volP (.spectral b E) M = b * (M / height M E) := rfl
          _ ≤ b * (5 * 10 ^ 6 * (M / Real.log M)) := mul_le_mul_of_nonneg_left h1 hb.le
          _ = 5 * 10 ^ 6 * (b * (M / Real.log M)) := by ring
      have hrem : 8 * Real.log M + 2 ≤ b * (M / Real.log M) / 2 := by
        have h1 : 20 * Real.log M ^ 2 ≤ b * M := by
          have h2 := mul_le_mul_of_nonneg_left hB hb₀.le
          rw [show b₀ * (20 / b₀ * Real.log M ^ 2) = 20 * Real.log M ^ 2 by
            field_simp] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right hb1 hM0.le)
        rw [← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
        nlinarith
      have hp : logVol (.spectral b E) M ≤ 65 * 10 ^ 7 * (b * (M / Real.log M)) := by
        have := mul_nonneg hb.le hX.le
        linarith
      constructor
      · refine hp.trans ?_
        have h1 : b * (M / Real.log M) ≤ M / Real.log M := mul_le_of_le_one_left hX.le hb2
        have h2 : (7 : ℝ) * 10 ^ 8 * (M / Real.log M) ≤ C * (M / Real.log M) :=
          mul_le_mul_of_nonneg_right hC7 hX.le
        linarith
      · change logVol (.spectral b E) M ≤ C * b * (trialMassOf (.spectral b E) M / Y)
        refine hp.trans ?_
        have h1 : 65 * 10 ^ 7 * (b * (M / Real.log M)) ≤
            65 * 10 ^ 7 * (b * (2 * Cq * (trialMassOf (.spectral b E) M / Y))) := by
          gcongr
        have h2 : 13 * 10 ^ 8 * Cq * (b * (trialMassOf (.spectral b E) M / Y)) ≤
            C * (b * (trialMassOf (.spectral b E) M / Y)) :=
          mul_le_mul_of_nonneg_right hC13 (mul_nonneg hb.le hK.le)
        linarith
    | transmission =>
      have hP : volP .transmission M = M ^ (1 - 5 / 10 ^ 9 : ℝ) :=
        Transmission.transP_eq_rpow hM0
      have hlog : Real.log M ≤ M ^ (5 / 10 ^ 9 : ℝ) := by simpa using hD
      constructor
      · rw [← mul_div_assoc, le_div_iff₀ hΛpos]
        have h1 : M ^ (1 - 5 / 10 ^ 9 : ℝ) * Real.log M ≤ M := by
          refine (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hM0.le _)).trans (le_of_eq ?_)
          rw [← Real.rpow_add hM0]
          norm_num
        have h2 : logVol .transmission M ≤
            128 * M ^ (1 - 5 / 10 ^ 9 : ℝ) + 10 * Real.log M := by
          rw [hP] at hp2
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 hΛ0
        have h4 : 7 * 10 ^ 8 * M ≤ C * M := mul_le_mul_of_nonneg_right hC7 hM0.le
        nlinarith
      · exact (div_le_iff₀ hK).1 (htr 0 Y hY hYh)
  have hT0 : 0 ≤ lastTime M := by
    unfold lastTime dPow Transmission.transD
    positivity
  have hcY' : cq ≤ Y := (le_mul_of_one_le_right hc.le hΛ1).trans hcY
  obtain ⟨-, hr2, hr3, hr4, -⟩ := hrt o hco 0 Y hcY' hYh (lastTime M) hT0
    (by rw [one_mul]; rfl)
  rw [one_mul] at hr4
  have hp8 : 1 + 8 * Real.log M ≤ logVol o M := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨⟨hΛ1, ?_, ?_, by linarith, key.1⟩, key.2, hr3, hr4, hr2,
    cen_pow_le_hostSide hM0 o hp8⟩
  · exact hKlow.trans (mul_le_mul_of_nonneg_right hC2 hK.le)
  · exact hKup.trans (mul_le_mul_of_nonneg_right hCci hX.le)

end Anderson2D.Inner
