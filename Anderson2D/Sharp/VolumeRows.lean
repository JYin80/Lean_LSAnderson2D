module

public import Anderson2D.Sharp.Volumes
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Volume rows V2–V5

The eventual bounds on `p = 1 + log V_*`, the trial mass, the spectral excess variance and the
scale `K` (rows V2–V5 of the volumes of (23.1) [sharp:volumes] and (23.2) [sharp:reserve]).
-/

@[expose] public section

open Filter

noncomputable section

namespace Anderson2D.Sharp

/-- `P_* ≥ 100` for `M > 0`. -/
private theorem candPeriod_ge {M : ℝ} (hM : 0 < M) : 100 ≤ Transmission.candPeriod M := by
  have hc : 1 ≤ Transmission.cellSide M :=
    Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hM _)
  unfold Transmission.candPeriod
  omega

/-- `P_* ≤ 200 M` for `M ≥ 1`. -/
private theorem candPeriod_le {M : ℝ} (hM : 1 ≤ M) :
    (Transmission.candPeriod M : ℝ) ≤ 200 * M := by
  have h0 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h1 : M ^ (1 / 5 : ℝ) ≤ M := by
    calc M ^ (1 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
      _ = M := Real.rpow_one M
  have h2 : ((⌈M ^ (1 / 5 : ℝ)⌉₊ : ℕ) : ℝ) < M ^ (1 / 5 : ℝ) + 1 := Nat.ceil_lt_add_one h0
  unfold Transmission.candPeriod Transmission.cellSide
  push_cast
  linarith

/-- `M^4 e^{64P} ≤ L_* < M^4 e^{64P} + P_*` for `M > 0`. -/
private theorem hostSide_bounds (o : Obs) {M : ℝ} (hM : 0 < M) :
    M ^ 4 * Real.exp (64 * volP o M) ≤ (hostSide o M : ℝ) ∧
      (hostSide o M : ℝ) <
        M ^ 4 * Real.exp (64 * volP o M) + (Transmission.candPeriod M : ℝ) := by
  have hP : (0 : ℝ) < (Transmission.candPeriod M : ℝ) := by
    have := candPeriod_ge hM
    exact_mod_cast (by omega : 0 < Transmission.candPeriod M)
  have hX : 0 < M ^ 4 * Real.exp (64 * volP o M) := by positivity
  have h1 := Nat.le_ceil (M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ))
  have h2 := Nat.ceil_lt_add_one
    (div_nonneg hX.le hP.le : 0 ≤ M ^ 4 * Real.exp (64 * volP o M) /
      (Transmission.candPeriod M : ℝ))
  have hL : (hostSide o M : ℝ) = (Transmission.candPeriod M : ℝ) *
      ((⌈M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ)⌉₊ : ℕ) : ℝ) := by
    unfold hostSide
    push_cast
    rfl
  rw [hL]
  constructor
  · calc M ^ 4 * Real.exp (64 * volP o M)
        = (Transmission.candPeriod M : ℝ) *
            (M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hP.le
  · calc (Transmission.candPeriod M : ℝ) *
          ((⌈M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ)⌉₊ : ℕ) : ℝ)
        < (Transmission.candPeriod M : ℝ) *
            (M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ) + 1) :=
          mul_lt_mul_of_pos_left h2 hP
      _ = _ := by field_simp

/-- `log V_* = 2 log L_*` for `M > 0`. -/
private theorem log_hostVol (o : Obs) {M : ℝ} (hM : 0 < M) :
    Real.log (hostVol o M : ℝ) = 2 * Real.log (hostSide o M : ℝ) := by
  have h1 : 1 ≤ hostSide o M := (hostSide_props o hM).1
  unfold hostVol
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

/-- `log (M^4 e^{64P}) = 4 log M + 64P`. -/
private theorem log_hostX (o : Obs) {M : ℝ} (hM : 0 < M) :
    Real.log (M ^ 4 * Real.exp (64 * volP o M)) = 4 * Real.log M + 64 * volP o M := by
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  push_cast
  ring

/-- `log L_* ≥ 4 log M + 64P` for `M > 0`. -/
private theorem log_hostSide_ge (o : Obs) {M : ℝ} (hM : 0 < M) :
    4 * Real.log M + 64 * volP o M ≤ Real.log (hostSide o M : ℝ) := by
  have hX : 0 < M ^ 4 * Real.exp (64 * volP o M) := by positivity
  rw [← log_hostX o hM]
  exact Real.log_le_log hX (hostSide_bounds o hM).1

/-- The spectral excess variance is at most `e^{-6 log M - 96P}` for `M > 0`. -/
private theorem excessVar_spectral_le (b E : ℝ) {M : ℝ} (hM : 0 < M) :
    0 < excessVar (.spectral b E) M ∧
      excessVar (.spectral b E) M ≤
        Real.exp (-(6 * Real.log M + 96 * volP (.spectral b E) M)) := by
  have h1 : 1 ≤ hostSide (.spectral b E) M := (hostSide_props (.spectral b E) hM).1
  have hpos : (0 : ℝ) < (hostSide (.spectral b E) M : ℝ) := by
    exact_mod_cast (by omega : 0 < hostSide (.spectral b E) M)
  have hx : (0 : ℝ) < ((hostVol (.spectral b E) M : ℕ) : ℝ) := by
    unfold hostVol
    push_cast
    positivity
  have hex : excessVar (.spectral b E) M =
      Real.exp (Real.log (hostVol (.spectral b E) M : ℝ) * (-(3 / 4) : ℝ)) := by
    simp only [excessVar]
    exact Real.rpow_def_of_pos hx _
  refine ⟨?_, ?_⟩
  · rw [hex]
    exact Real.exp_pos _
  · rw [hex]
    refine Real.exp_le_exp.2 ?_
    rw [log_hostVol _ hM]
    have := log_hostSide_ge (.spectral b E) hM
    linarith

/-- `1 ≤ M` implies `1 ≤ height ≤ 1 + log M`, so `M/(1 + log M) ≤ K_E`. -/
private theorem scale_ge {M : ℝ} (hM : 1 ≤ M) (E : ℝ) :
    M / (1 + Real.log M) ≤ scale M E := by
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have hh : height M E ≤ 1 + Real.log M := by
    unfold height
    have hden : 0 < |E| + M⁻¹ := by positivity
    have h1 : Real.log (1 / (|E| + M⁻¹)) ≤ Real.log M := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hden]
      have : 1 ≤ M * M⁻¹ := by rw [mul_inv_cancel₀ hM0.ne']
      nlinarith [abs_nonneg E, mul_nonneg hM0.le (abs_nonneg E)]
    have := max_le h1 hΛ
    linarith
  have hh1 : 1 ≤ height M E := one_le_height M E
  unfold scale
  exact div_le_div_of_nonneg_left hM0.le (by linarith) hh

/-- Row V2: the bounds on `logVol` for `M ≥ 8` and `P ≥ 0`. -/
private theorem logVol_bounds_of_ge {M : ℝ} (hM : 8 ≤ M) (o : Obs) (hP : 0 ≤ volP o M) :
    128 * volP o M + 8 * Real.log M + 1 ≤ logVol o M ∧
      logVol o M ≤ 128 * volP o M + 8 * Real.log M + 2 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨hXL, hLX⟩ := hostSide_bounds o hM0
  have hXpos : 0 < M ^ 4 * Real.exp (64 * volP o M) := by positivity
  have hLpos : (0 : ℝ) < (hostSide o M : ℝ) := lt_of_lt_of_le hXpos hXL
  have hM4 : M ^ 4 ≤ M ^ 4 * Real.exp (64 * volP o M) := by
    have : 1 ≤ Real.exp (64 * volP o M) := Real.one_le_exp (by linarith)
    calc M ^ 4 = M ^ 4 * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  have hlow := log_hostSide_ge o hM0
  have hup : Real.log (hostSide o M : ℝ) ≤ 4 * Real.log M + 64 * volP o M + 1 / 2 := by
    have h1 : Real.log ((hostSide o M : ℝ) / (M ^ 4 * Real.exp (64 * volP o M))) ≤
        (hostSide o M : ℝ) / (M ^ 4 * Real.exp (64 * volP o M)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hLpos hXpos)
    rw [Real.log_div hLpos.ne' hXpos.ne', log_hostX o hM0] at h1
    have h2 : (hostSide o M : ℝ) / (M ^ 4 * Real.exp (64 * volP o M)) - 1 ≤ 1 / 2 := by
      rw [div_sub_one hXpos.ne', div_le_iff₀ hXpos]
      have h3 := candPeriod_le hM1
      have h4 : (8 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM 3
      have h5 : M ^ 4 = M ^ 3 * M := by ring
      nlinarith
    linarith
  unfold logVol
  rw [log_hostVol o hM0]
  constructor <;> linarith

/-- Row V2: `128P + 8Λ + 1 ≤ p ≤ 128P + 8Λ + 2` for all large `M`, uniformly in the
observation with `P ≥ 0`. -/
theorem logVol_bounds :
    ∀ᶠ M in atTop, ∀ o : Obs, 0 ≤ volP o M →
      128 * volP o M + 8 * Real.log M + 1 ≤ logVol o M ∧
        logVol o M ≤ 128 * volP o M + 8 * Real.log M + 2 := by
  filter_upwards [eventually_ge_atTop (8 : ℝ)] with M hM o hP
  exact logVol_bounds_of_ge hM o hP

/-- `M⁻¹ + η ≠ 0` and `M/2 ≤ (M⁻¹ + η)⁻¹ ≤ M` once `0 < η ≤ M⁻¹`. -/
private theorem trialMass_of_excess {M η : ℝ} (hM : 0 < M) (hη : 0 < η) (hηle : η ≤ M⁻¹) :
    M⁻¹ + η ≠ 0 ∧ M / 2 ≤ (M⁻¹ + η)⁻¹ ∧ (M⁻¹ + η)⁻¹ ≤ M := by
  have hMi : 0 < M⁻¹ := inv_pos.2 hM
  refine ⟨by positivity, ?_, ?_⟩
  · have h2 : M⁻¹ + η ≤ 2 * M⁻¹ := by linarith
    calc M / 2 = (2 * M⁻¹)⁻¹ := by field_simp
      _ ≤ (M⁻¹ + η)⁻¹ := inv_anti₀ (by positivity) h2
  · calc (M⁻¹ + η)⁻¹ ≤ (M⁻¹)⁻¹ := inv_anti₀ hMi (by linarith)
      _ = M := inv_inv M

/-- `log M ≤ 128 P` for the transmission observation, every `M > 0`. -/
private theorem log_le_transP {M : ℝ} (hM : 0 < M) :
    Real.log M ≤ 128 * Transmission.transP M := by
  have h1 : Real.log M ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) / (1 - 5 / 10 ^ 9 : ℝ) :=
    Real.log_le_rpow_div hM.le (by norm_num)
  have h2 : 0 ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) := Real.rpow_nonneg hM.le _
  rw [Transmission.transP_eq_rpow hM]
  have h3 : M ^ (1 - 5 / 10 ^ 9 : ℝ) / (1 - 5 / 10 ^ 9 : ℝ) ≤
      128 * M ^ (1 - 5 / 10 ^ 9 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  linarith

/-- Row V4: `M/2 ≤ 𝔪 ≤ M` for all large `M`, uniformly in the observation with `P ≥ 0`. -/
theorem trialMassOf_bounds :
    ∀ᶠ M in atTop, ∀ o : Obs, 0 ≤ volP o M →
      M / 2 ≤ trialMassOf o M ∧ trialMassOf o M ≤ M := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM o hP
  have hM0 : 0 < M := by linarith
  cases o with
  | spectral b E =>
    obtain ⟨hpos, hle⟩ := excessVar_spectral_le b E hM0
    have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
    have h1 : Real.exp (-(6 * Real.log M + 96 * volP (.spectral b E) M)) ≤ M⁻¹ := by
      rw [← Real.exp_log (inv_pos.2 hM0), Real.log_inv]
      exact Real.exp_le_exp.2 (by linarith)
    exact (trialMass_of_excess hM0 hpos (le_trans hle h1)).2
  | transmission =>
    rw [trialMassOf_transmission]
    exact Transmission.trialMass_bounds hM0 (log_le_transP hM0)

/-- Row V3: `η_f ≤ M^{-k}` for all large `M`, uniformly in the center and in spectral
coefficients at least `b`. -/
theorem excessVar_le_rpow (k : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ M in atTop, ∀ o : Obs, o.CoeffGe b → excessVar o M ≤ M ^ (-k) := by
  have hκ0 : 0 ≤ max k 0 := le_max_right _ _
  have hkκ : k ≤ max k 0 := le_max_left _ _
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop
      (max 1 (max (5 * max k 0 / (24 * b)) (max k 0 / 32)))] with M hM1 hs o ho
  have hs1 : 1 ≤ M ^ (1 / 4 : ℝ) := le_trans (le_max_left _ _) hs
  have hsb : 5 * max k 0 / (24 * b) ≤ M ^ (1 / 4 : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hsk : max k 0 / 32 ≤ M ^ (1 / 4 : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hM0 : 0 < M := by linarith
  have hMs : (M ^ (1 / 4 : ℝ)) ^ 4 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    norm_num
  have hΛ0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hΛs : Real.log M ≤ 4 * M ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 : M ^ (1 / 4 : ℝ) / (1 / 4) = 4 * M ^ (1 / 4 : ℝ) := by ring
    linarith
  have hs2 : (M ^ (1 / 4 : ℝ)) ^ 2 = M ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    norm_num
  have hkΛ : k * Real.log M ≤ max k 0 * Real.log M := mul_le_mul_of_nonneg_right hkκ hΛ0
  rw [Real.rpow_def_of_pos hM0]
  cases o with
  | spectral b' E =>
    have hb' : b ≤ b' := ho
    obtain ⟨_, hle⟩ := excessVar_spectral_le b' E hM0
    refine le_trans hle (Real.exp_le_exp.2 ?_)
    have hvol : b * (M / (1 + Real.log M)) ≤ volP (.spectral b' E) M := by
      change b * (M / (1 + Real.log M)) ≤ b' * scale M E
      exact mul_le_mul hb' (scale_ge hM1 E) (by positivity) (by linarith)
    have h5 : 5 * max k 0 ≤ 24 * b * M ^ (1 / 4 : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 24 * b)).1 hsb
      linarith
    have hkey : max k 0 * Real.log M * (1 + Real.log M) ≤ 96 * b * M := by
      calc max k 0 * Real.log M * (1 + Real.log M)
          ≤ max k 0 * (4 * M ^ (1 / 4 : ℝ)) * (5 * M ^ (1 / 4 : ℝ)) := by
            gcongr
            linarith
        _ = 4 * (5 * max k 0) * (M ^ (1 / 4 : ℝ)) ^ 2 := by ring
        _ ≤ 4 * (24 * b * M ^ (1 / 4 : ℝ)) * (M ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
        _ = 96 * b * (M ^ (1 / 4 : ℝ)) ^ 3 := by ring
        _ ≤ 96 * b * (M ^ (1 / 4 : ℝ)) ^ 4 := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (by norm_num)) (by positivity)
        _ = 96 * b * M := by rw [hMs]
    have hdiv : max k 0 * Real.log M ≤ 96 * (b * (M / (1 + Real.log M))) := by
      have : 96 * (b * (M / (1 + Real.log M))) = 96 * b * M / (1 + Real.log M) := by ring
      rw [this, le_div_iff₀ (by linarith)]
      exact hkey
    linarith
  | transmission =>
    simp only [excessVar, Transmission.etaF]
    refine Real.exp_le_exp.2 ?_
    rw [Transmission.transP_eq_rpow hM0]
    have hp : M ^ (1 / 2 : ℝ) ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have h32 : max k 0 ≤ 32 * M ^ (1 / 4 : ℝ) := by
      have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).1
        (by linarith : max k 0 / 32 ≤ M ^ (1 / 4 : ℝ) * 1)
      linarith
    have h1 : max k 0 * Real.log M ≤ max k 0 * (4 * M ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hΛs hκ0
    have h2 : max k 0 * (4 * M ^ (1 / 4 : ℝ)) ≤
        32 * M ^ (1 / 4 : ℝ) * (4 * M ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right h32 (by positivity)
    nlinarith

/-- Row V5, (23.3) [sharp:times]: under the free-root bounds `c ≤ Y ≤ B h(E)`,
`K_E/(2B) ≤ K = 𝔪/Y ≤ M/c`. -/
theorem scaleK_bounds {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ M in atTop, ∀ o : Obs, 0 ≤ volP o M → ∀ E Y : ℝ, c ≤ Y → Y ≤ B * height M E →
      scale M E / (2 * B) ≤ trialMassOf o M / Y ∧ trialMassOf o M / Y ≤ M / c := by
  filter_upwards [trialMassOf_bounds, eventually_gt_atTop (0 : ℝ)] with M hM hM0 o hP E Y hcY hYB
  obtain ⟨h1, h2⟩ := hM o hP
  have hY : 0 < Y := lt_of_lt_of_le hc hcY
  have hh : 1 ≤ height M E := one_le_height M E
  refine ⟨?_, ?_⟩
  · unfold scale
    calc M / height M E / (2 * B) = (M / 2) / (B * height M E) := by
          field_simp
      _ ≤ (M / 2) / Y := div_le_div_of_nonneg_left (by positivity) hY hYB
      _ ≤ trialMassOf o M / Y := div_le_div_of_nonneg_right h1 hY.le
  · calc trialMassOf o M / Y ≤ M / Y := div_le_div_of_nonneg_right h2 hY.le
      _ ≤ M / c := div_le_div_of_nonneg_left hM0.le hc hcY

end Anderson2D.Sharp
