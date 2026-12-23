module

public import Anderson2D.Sharp.Volumes
public import Anderson2D.Sharp.VolumeRows
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Return times and the transmission order

The rows V6–V12 of the volumes: `p/K` at the spectral and the transmission volume, the return-time
rows, and the order of the transmission times (Section 23, the table of Section 2.4 [sec:map]).
-/

@[expose] public section

open Filter

noncomputable section

namespace Anderson2D.Sharp

/-- `1 + log M ≤ (1 + 1/t) M^t` for `M ≥ 1` and `t > 0`. -/
private theorem one_add_log_le {M t : ℝ} (hM : 1 ≤ M) (ht : 0 < t) :
    1 + Real.log M ≤ (1 + 1 / t) * M ^ t := by
  have h1 : Real.log M ≤ M ^ t / t := Real.log_le_rpow_div (by linarith) ht
  have h2 : 1 ≤ M ^ t := Real.one_le_rpow hM ht.le
  have h3 : M ^ t / t = 1 / t * M ^ t := by ring
  nlinarith

/-- Every constant multiple of a power of `1 + log M` is eventually at most `M^a`, for `a > 0`. -/
private theorem eventually_mul_pow_log_le (n : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ M in atTop, C * (1 + Real.log M) ^ n ≤ M ^ a := by
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = a / (2 * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have ht : 0 < t := by rw [htd]; exact div_pos ha hn
  have hta : t * n ≤ a / 2 := by
    have h1 : t * n ≤ t * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    have h2 : t * ((n : ℝ) + 1) = a / 2 := by rw [htd]; field_simp
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < a / 2)).eventually_ge_atTop
      (|C| * (1 + 1 / t) ^ n)] with M hM hbig
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have h1 := one_add_log_le hM ht
  have h2 : (1 + Real.log M) ^ n ≤ ((1 + 1 / t) * M ^ t) ^ n :=
    pow_le_pow_left₀ (by linarith) h1 n
  have h3 : ((1 + 1 / t) * M ^ t) ^ n = (1 + 1 / t) ^ n * M ^ (t * n) := by
    rw [mul_pow, ← Real.rpow_natCast (M ^ t) n, ← Real.rpow_mul hM0.le]
  have h4 : M ^ (t * n) ≤ M ^ (a / 2) := Real.rpow_le_rpow_of_exponent_le hM hta
  have h5 : 0 ≤ (1 + 1 / t) ^ n := by positivity
  have h6 : 0 ≤ (1 + Real.log M) ^ n := by positivity
  have h7 : C * (1 + Real.log M) ^ n ≤ |C| * (1 + Real.log M) ^ n :=
    mul_le_mul_of_nonneg_right (le_abs_self C) h6
  have h8 : (1 + Real.log M) ^ n ≤ (1 + 1 / t) ^ n * M ^ (a / 2) :=
    calc (1 + Real.log M) ^ n ≤ ((1 + 1 / t) * M ^ t) ^ n := h2
      _ = (1 + 1 / t) ^ n * M ^ (t * n) := h3
      _ ≤ (1 + 1 / t) ^ n * M ^ (a / 2) := mul_le_mul_of_nonneg_left h4 h5
  have h9 : |C| * (1 + Real.log M) ^ n ≤ (|C| * (1 + 1 / t) ^ n) * M ^ (a / 2) := by
    calc |C| * (1 + Real.log M) ^ n ≤ |C| * ((1 + 1 / t) ^ n * M ^ (a / 2)) :=
          mul_le_mul_of_nonneg_left h8 (abs_nonneg C)
      _ = (|C| * (1 + 1 / t) ^ n) * M ^ (a / 2) := by ring
  have h10 : (|C| * (1 + 1 / t) ^ n) * M ^ (a / 2) ≤ M ^ (a / 2) * M ^ (a / 2) :=
    mul_le_mul_of_nonneg_right hbig (by positivity)
  have h11 : M ^ (a / 2) * M ^ (a / 2) = M ^ a := by
    rw [← Real.rpow_add hM0]
    congr 1
    ring
  linarith

/-- `height M E ≤ 1 + log M` for `M ≥ 1`. -/
private theorem height_le_one_add_log {M : ℝ} (hM : 1 ≤ M) (E : ℝ) :
    height M E ≤ 1 + Real.log M := by
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  unfold height
  have hden : 0 < |E| + M⁻¹ := by positivity
  have h1 : Real.log (1 / (|E| + M⁻¹)) ≤ Real.log M := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hden]
    have : 1 ≤ M * M⁻¹ := by rw [mul_inv_cancel₀ hM0.ne']
    nlinarith [abs_nonneg E, mul_nonneg hM0.le (abs_nonneg E)]
  have := max_le h1 hΛ
  linarith

/-- `M / (1 + log M) ≤ K_E` for `M ≥ 1`. -/
private theorem scale_ge_aux {M : ℝ} (hM : 1 ≤ M) (E : ℝ) :
    M / (1 + Real.log M) ≤ scale M E := by
  have hM0 : 0 < M := by linarith
  have hh1 : 1 ≤ height M E := one_le_height M E
  unfold scale
  exact div_le_div_of_nonneg_left hM0.le (by linarith) (height_le_one_add_log hM E)

/-- `M^s M^{1 - s} = M` for `M > 0`. -/
private theorem rpow_mul_rpow_sub {M : ℝ} (hM : 0 < M) (s : ℝ) : M ^ s * M ^ (1 - s) = M := by
  rw [← Real.rpow_add hM]
  simp

/-- A spectral coefficient at least `b` and the transmission observation both give
`P ≥ M^{1 - 5·10^{-9}}`, once `1 + log M ≤ b M^{5·10^{-9}}`. -/
private theorem volP_ge {b M : ℝ} (hb : 0 < b) (hM : 1 ≤ M)
    (hs : 1 + Real.log M ≤ b * M ^ (5 / 10 ^ 9 : ℝ)) (o : Obs) (ho : o.CoeffGe b) :
    M ^ (1 - 5 / 10 ^ 9 : ℝ) ≤ volP o M := by
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  cases o with
  | transmission =>
    change M ^ (1 - 5 / 10 ^ 9 : ℝ) ≤ Transmission.transP M
    rw [Transmission.transP_eq_rpow hM0]
  | spectral b' E =>
    have hb' : b ≤ b' := ho
    change M ^ (1 - 5 / 10 ^ 9 : ℝ) ≤ b' * scale M E
    have h1 : b * (M / (1 + Real.log M)) ≤ b' * scale M E :=
      mul_le_mul hb' (scale_ge_aux hM E) (by positivity) (by linarith)
    have hPm : 0 < M ^ (1 - 5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM0 _
    have h2 : M ^ (1 - 5 / 10 ^ 9 : ℝ) ≤ b * (M / (1 + Real.log M)) := by
      have hpos : 0 < 1 + Real.log M := by linarith
      rw [← mul_div_assoc, le_div_iff₀ hpos]
      calc M ^ (1 - 5 / 10 ^ 9 : ℝ) * (1 + Real.log M)
          ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) * (b * M ^ (5 / 10 ^ 9 : ℝ)) :=
            mul_le_mul_of_nonneg_left hs hPm.le
        _ = b * (M ^ (5 / 10 ^ 9 : ℝ) * M ^ (1 - 5 / 10 ^ 9 : ℝ)) := by ring
        _ = b * M := by rw [rpow_mul_rpow_sub hM0]
    linarith

/-- The return-time cap is `R M^{1 - 10^{-8}} = (R M^{-5·10^{-9}}) M^{1 - 5·10^{-9}}`. -/
private theorem jcap_eq {M : ℝ} (hM : 0 < M) (R : ℝ) :
    R * M * dPow M (-(1 / 10000)) =
      R * M ^ (-(5 / 10 ^ 9 : ℝ)) * M ^ (1 - 5 / 10 ^ 9 : ℝ) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  have h1 : M * M ^ ((1 / 10000 : ℝ) * (-(1 / 10000))) =
      M ^ (-(5 / 10 ^ 9 : ℝ)) * M ^ (1 - 5 / 10 ^ 9 : ℝ) := by
    rw [← Real.rpow_add hM]
    nth_rewrite 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM]
    congr 1
    norm_num
  calc R * M * M ^ ((1 / 10000 : ℝ) * (-(1 / 10000)))
      = R * (M * M ^ ((1 / 10000 : ℝ) * (-(1 / 10000)))) := by ring
    _ = R * (M ^ (-(5 / 10 ^ 9 : ℝ)) * M ^ (1 - 5 / 10 ^ 9 : ℝ)) := by rw [h1]
    _ = _ := by ring

/-- For every `R, ε > 0` and all large `M`, a return time `0 ≤ j ≤ R M D^{-.0001}` has
`j ≤ M^{1 - 5·10^{-9}}` and `j log M ≤ ε M^{1 - 5·10^{-9}}`. -/
private theorem jcap_bounds {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ ∀ j : ℝ, 0 ≤ j → j ≤ R * M * dPow M (-(1 / 10000)) →
      j ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) ∧ Real.log M * j ≤ ε * M ^ (1 - 5 / 10 ^ 9 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_mul_pow_log_le 1 (a := 5 / 10 ^ 9) (by norm_num) (R / ε),
    eventually_mul_pow_log_le 0 (a := 5 / 10 ^ 9) (by norm_num) R] with M hM h1 h2
  refine ⟨hM, fun j hj0 hj => ?_⟩
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have hs : 0 < M ^ (5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hPm : 0 < M ^ (1 - 5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM0 _
  rw [jcap_eq hM0, Real.rpow_neg hM0.le] at hj
  have h2' : R ≤ M ^ (5 / 10 ^ 9 : ℝ) := by simpa using h2
  have h1' : R * (1 + Real.log M) ≤ ε * M ^ (5 / 10 ^ 9 : ℝ) := by
    have h := h1
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hε] at h
    linarith
  have hu1 : R * (M ^ (5 / 10 ^ 9 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hs]
    exact h2'
  have hu2 : Real.log M * (R * (M ^ (5 / 10 ^ 9 : ℝ))⁻¹) ≤ ε := by
    calc Real.log M * (R * (M ^ (5 / 10 ^ 9 : ℝ))⁻¹)
        = (R * Real.log M) / M ^ (5 / 10 ^ 9 : ℝ) := by field_simp
      _ ≤ ε := by
        rw [div_le_iff₀ hs]
        nlinarith
  have hu0 : 0 ≤ R * (M ^ (5 / 10 ^ 9 : ℝ))⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · calc j ≤ R * (M ^ (5 / 10 ^ 9 : ℝ))⁻¹ * M ^ (1 - 5 / 10 ^ 9 : ℝ) := hj
      _ ≤ 1 * M ^ (1 - 5 / 10 ^ 9 : ℝ) := mul_le_mul_of_nonneg_right hu1 hPm.le
      _ = _ := one_mul _
  · calc Real.log M * j
        ≤ Real.log M * (R * (M ^ (5 / 10 ^ 9 : ℝ))⁻¹ * M ^ (1 - 5 / 10 ^ 9 : ℝ)) :=
          mul_le_mul_of_nonneg_left hj hΛ
      _ = (Real.log M * (R * (M ^ (5 / 10 ^ 9 : ℝ))⁻¹)) * M ^ (1 - 5 / 10 ^ 9 : ℝ) := by ring
      _ ≤ ε * M ^ (1 - 5 / 10 ^ 9 : ℝ) := mul_le_mul_of_nonneg_right hu2 hPm.le

/-- `4 log M + 64 P ≤ log L_*` from the lower bound on `p`, for `M > 0`. -/
private theorem log_hostSide_ge_of {M : ℝ} (hM : 0 < M) (o : Obs)
    (h : 128 * volP o M + 8 * Real.log M + 1 ≤ logVol o M) :
    4 * Real.log M + 64 * volP o M ≤ Real.log (hostSide o M : ℝ) := by
  have h1 : 1 ≤ hostSide o M := (hostSide_props o hM).1
  have hlog : Real.log (hostVol o M : ℝ) = 2 * Real.log (hostSide o M : ℝ) := by
    unfold hostVol
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  unfold logVol at h
  rw [hlog] at h
  linarith

/-- `M e^{64P} ≤ L_*` from the lower bound on `p`, for `M ≥ 1`. -/
private theorem hostSide_ge_exp {M : ℝ} (hM : 1 ≤ M) (o : Obs)
    (h : 128 * volP o M + 8 * Real.log M + 1 ≤ logVol o M) :
    M * Real.exp (64 * volP o M) ≤ (hostSide o M : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have h1 : 1 ≤ hostSide o M := (hostSide_props o hM0).1
  have hpos : (0 : ℝ) < (hostSide o M : ℝ) := by
    exact_mod_cast (by omega : 0 < hostSide o M)
  have h2 := log_hostSide_ge_of hM0 o h
  calc M * Real.exp (64 * volP o M) = Real.exp (Real.log M + 64 * volP o M) := by
        rw [Real.exp_add, Real.exp_log hM0]
    _ ≤ Real.exp (Real.log (hostSide o M : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ = _ := Real.exp_log hpos

/-- `-log η_f ≥ 96 P` for `M ≥ 1`, when `P ≥ 0` and the lower bound on `p` holds. -/
private theorem neg_log_excessVar_ge {M : ℝ} (hM : 1 ≤ M) (o : Obs) (hP : 0 ≤ volP o M)
    (h : 128 * volP o M + 8 * Real.log M + 1 ≤ logVol o M) :
    96 * volP o M ≤ -Real.log (excessVar o M) := by
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  cases o with
  | spectral b E =>
    rw [neg_log_excessVar_spectral b E hM0]
    have := log_hostSide_ge_of hM0 (.spectral b E) h
    linarith
  | transmission =>
    change 96 * Transmission.transP M ≤ -Real.log (Transmission.etaF M)
    have hP' : 0 ≤ Transmission.transP M := hP
    simp only [Transmission.etaF, Real.log_exp]
    linarith

/-- Row V7: `p/K → 0` at the transmission volume. -/
theorem logVol_div_K_transmission {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ E Y : ℝ, 0 < Y → Y ≤ B * height M E →
      logVol .transmission M / (trialMassOf .transmission M / Y) ≤ ε := by
  filter_upwards [logVol_bounds, trialMassOf_bounds, eventually_ge_atTop (1 : ℝ),
    eventually_mul_pow_log_le 1 (a := 5 / 10 ^ 9) (by norm_num) (512 * B / ε),
    eventually_mul_pow_log_le 2 (a := 1) one_pos (32 * B / ε)]
    with M hlv hmass hM hs hpoly E Y hY hYB
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have hh1 : 1 ≤ height M E := one_le_height M E
  have hh2 : height M E ≤ 1 + Real.log M := height_le_one_add_log hM E
  have hPm : 0 < M ^ (1 - 5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hP : volP .transmission M = M ^ (1 - 5 / 10 ^ 9 : ℝ) := Transmission.transP_eq_rpow hM0
  have hP0 : 0 ≤ volP .transmission M := by rw [hP]; exact hPm.le
  obtain ⟨hp1, hp2⟩ := hlv _ hP0
  obtain ⟨hm1, hm2⟩ := hmass _ hP0
  have hmpos : 0 < trialMassOf .transmission M := by linarith
  have hs' : 512 * B * (1 + Real.log M) ≤ ε * M ^ (5 / 10 ^ 9 : ℝ) := by
    have h := hs
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hε] at h
    linarith
  have hpoly' : 32 * B * (1 + Real.log M) ^ 2 ≤ ε * M := by
    have h := hpoly
    rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hε] at h
    linarith
  rw [div_div_eq_mul_div, div_le_iff₀ hmpos]
  have hp0 : 0 ≤ logVol .transmission M := by nlinarith
  have hB1 : 0 ≤ B * (1 + Real.log M) := by positivity
  have hBh : B * height M E ≤ B * (1 + Real.log M) := mul_le_mul_of_nonneg_left hh2 hB.le
  have hsM : M ^ (5 / 10 ^ 9 : ℝ) * M ^ (1 - 5 / 10 ^ 9 : ℝ) = M := rpow_mul_rpow_sub hM0 _
  calc logVol .transmission M * Y
      ≤ logVol .transmission M * (B * (1 + Real.log M)) :=
        mul_le_mul_of_nonneg_left (hYB.trans hBh) hp0
    _ ≤ (128 * M ^ (1 - 5 / 10 ^ 9 : ℝ) + 8 * (1 + Real.log M)) * (B * (1 + Real.log M)) := by
        refine mul_le_mul_of_nonneg_right ?_ hB1
        rw [hP] at hp2
        linarith
    _ = 128 * (B * (1 + Real.log M)) * M ^ (1 - 5 / 10 ^ 9 : ℝ) +
        8 * B * (1 + Real.log M) ^ 2 := by ring
    _ ≤ ε * M / 4 + ε * M / 4 := by
        have h1 : 128 * (B * (1 + Real.log M)) * M ^ (1 - 5 / 10 ^ 9 : ℝ) ≤ ε * M / 4 := by
          have h2 : 512 * B * (1 + Real.log M) * M ^ (1 - 5 / 10 ^ 9 : ℝ) ≤
              ε * M ^ (5 / 10 ^ 9 : ℝ) * M ^ (1 - 5 / 10 ^ 9 : ℝ) :=
            mul_le_mul_of_nonneg_right hs' hPm.le
          nlinarith
        nlinarith
    _ ≤ ε * trialMassOf .transmission M := by nlinarith

/-- Rows V8–V10, V12 and (23.3) [sharp:times]: every return time `0 ≤ j ≤ R M D^{-.0001}`
has `jΛ ≤ εP`, exposure at most `M^{-1}` (`j + log(Y𝔪) ≤ -log η_f`), `100 j ≤ p`,
`e^{11j} ≤ ε L_*` and `ℓ_j = K e^{j/2} ≤ ε L_*`. -/
theorem return_time_rows {R b c B ε : ℝ} (hR : 0 < R) (hb : 0 < b) (hc : 0 < c)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ o : Obs, o.CoeffGe b → ∀ E Y : ℝ, c ≤ Y → Y ≤ B * height M E →
      ∀ j : ℝ, 0 ≤ j → j ≤ R * M * dPow M (-(1 / 10000)) →
        j * Real.log M ≤ ε * volP o M ∧
        j + Real.log (Y * trialMassOf o M) ≤ -Real.log (excessVar o M) ∧
        100 * j ≤ logVol o M ∧
        Real.exp (11 * j) ≤ ε * hostSide o M ∧
        trialMassOf o M / Y * Real.exp (j / 2) ≤ ε * hostSide o M := by
  filter_upwards [jcap_bounds hR hε, logVol_bounds, trialMassOf_bounds,
    eventually_mul_pow_log_le 1 (a := 5 / 10 ^ 9) (by norm_num) (1 / b),
    eventually_mul_pow_log_le 1 (a := 1 - 5 / 10 ^ 9) (by norm_num) ((B + 2) / 95),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 5 / 10 ^ 9)).eventually_ge_atTop (1 / ε),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 5 / 10 ^ 9)).eventually_ge_atTop
      (1 / (c * ε))] with M hjc hlv hmass hvol hB2 hE4 hE5 o ho E Y hcY hYB j hj0 hjcap
  obtain ⟨hM, hjc⟩ := hjc
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have hY : 0 < Y := lt_of_lt_of_le hc hcY
  have hPm : 0 < M ^ (1 - 5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hvol' : 1 + Real.log M ≤ b * M ^ (5 / 10 ^ 9 : ℝ) := by
    have h := hvol
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hb] at h
    linarith
  have hPge : M ^ (1 - 5 / 10 ^ 9 : ℝ) ≤ volP o M := volP_ge hb hM hvol' o ho
  have hP0 : 0 ≤ volP o M := hPm.le.trans hPge
  obtain ⟨hj1, hj2⟩ := hjc j hj0 hjcap
  obtain ⟨hp1, hp2⟩ := hlv o hP0
  obtain ⟨hm1, hm2⟩ := hmass o hP0
  have hmpos : 0 < trialMassOf o M := by linarith
  have hL := hostSide_ge_exp hM o hp1
  have hjP : j ≤ volP o M := hj1.trans hPge
  have hexp1 : 0 < Real.exp (64 * volP o M) := Real.exp_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc j * Real.log M = Real.log M * j := mul_comm _ _
      _ ≤ ε * M ^ (1 - 5 / 10 ^ 9 : ℝ) := hj2
      _ ≤ ε * volP o M := mul_le_mul_of_nonneg_left hPge hε.le
  · have hneg := neg_log_excessVar_ge hM o hP0 hp1
    have hYm : Y * trialMassOf o M ≤ B * (1 + Real.log M) * M := by
      have hh : height M E ≤ 1 + Real.log M := height_le_one_add_log hM E
      have hY' : Y ≤ B * (1 + Real.log M) :=
        hYB.trans (mul_le_mul_of_nonneg_left hh hB.le)
      exact mul_le_mul hY' hm2 hmpos.le (by positivity)
    have hlog : Real.log (Y * trialMassOf o M) ≤ B - 1 + Real.log M + Real.log M := by
      have hpos : 0 < Y * trialMassOf o M := mul_pos hY hmpos
      have h1 : 0 < B * (1 + Real.log M) := by positivity
      calc Real.log (Y * trialMassOf o M) ≤ Real.log (B * (1 + Real.log M) * M) :=
            Real.log_le_log hpos hYm
        _ = Real.log B + Real.log (1 + Real.log M) + Real.log M := by
            rw [Real.log_mul h1.ne' hM0.ne', Real.log_mul hB.ne' (by linarith)]
        _ ≤ B - 1 + Real.log M + Real.log M := by
            have h2 := Real.log_le_sub_one_of_pos hB
            have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.log M)
            linarith
    have hB2' : (B + 2) * (1 + Real.log M) ≤ 95 * M ^ (1 - 5 / 10 ^ 9 : ℝ) := by
      have h := hB2
      rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at h
      linarith
    have hBΛ : 0 ≤ B * Real.log M := by positivity
    nlinarith
  · linarith
  · have h53 : 1 / ε ≤ Real.exp (53 * volP o M) := by
      have := Real.add_one_le_exp (53 * volP o M)
      linarith
    have h53' : 1 ≤ ε * Real.exp (53 * volP o M) := by
      rw [div_le_iff₀ hε] at h53
      linarith
    have hM1 : Real.exp (64 * volP o M) ≤ M * Real.exp (64 * volP o M) := by
      nlinarith
    calc Real.exp (11 * j) ≤ Real.exp (11 * volP o M) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 * Real.exp (11 * volP o M) := (one_mul _).symm
      _ ≤ (ε * Real.exp (53 * volP o M)) * Real.exp (11 * volP o M) :=
          mul_le_mul_of_nonneg_right h53' (Real.exp_pos _).le
      _ = ε * Real.exp (64 * volP o M) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ ε * (M * Real.exp (64 * volP o M)) := mul_le_mul_of_nonneg_left hM1 hε.le
      _ ≤ ε * hostSide o M := mul_le_mul_of_nonneg_left hL hε.le
  · have h63 : 1 / (c * ε) ≤ Real.exp (63 * volP o M) := by
      have := Real.add_one_le_exp (63 * volP o M)
      linarith
    have h63' : 1 / c ≤ ε * Real.exp (63 * volP o M) := by
      rw [div_le_iff₀ (by positivity)] at h63
      rw [div_le_iff₀ hc]
      nlinarith
    have hK : trialMassOf o M / Y ≤ M / c := by
      calc trialMassOf o M / Y ≤ M / Y := div_le_div_of_nonneg_right hm2 hY.le
        _ ≤ M / c := div_le_div_of_nonneg_left hM0.le hc hcY
    have hj2' : Real.exp (j / 2) ≤ Real.exp (volP o M) := Real.exp_le_exp.2 (by linarith)
    have hQ : 0 < Real.exp (volP o M) := Real.exp_pos _
    calc trialMassOf o M / Y * Real.exp (j / 2) ≤ M / c * Real.exp (volP o M) :=
          mul_le_mul hK hj2' (Real.exp_pos _).le (by positivity)
      _ = (M * Real.exp (volP o M)) * (1 / c) := by ring
      _ ≤ (M * Real.exp (volP o M)) * (ε * Real.exp (63 * volP o M)) :=
          mul_le_mul_of_nonneg_left h63' (by positivity)
      _ = ε * (M * Real.exp (64 * volP o M)) := by
          have : Real.exp (64 * volP o M) = Real.exp (volP o M) * Real.exp (63 * volP o M) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [this]
          ring
      _ ≤ ε * hostSide o M := mul_le_mul_of_nonneg_left hL hε.le

/-- Row V11 and the table of Section 2.4 [sec:map]: `0 < r < M^{-1}` and
`R M D^{-.0001} < i < T_g ≤ p` for transmission. -/
theorem transmission_order {R c B : ℝ} (hR : 0 < R) (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ M in atTop, ∀ E Y : ℝ, c ≤ Y → Y ≤ B * height M E →
      0 < markVar M ∧ markVar M < M⁻¹ ∧
      R * M * dPow M (-(1 / 10000)) < markTime M Y ∧
      markTime M Y < obsTime .transmission M Y ∧
      obsTime .transmission M Y ≤ logVol .transmission M := by
  filter_upwards [jcap_bounds hR (by norm_num : (0 : ℝ) < 1 / 4), logVol_bounds,
    trialMassOf_bounds, eventually_ge_atTop (2 / c),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_mul_pow_log_le 2 (a := 1 - 5 / 10 ^ 9) (by norm_num) (4 * B + 4)]
    with M hjc hlv hmass hMc hΛ1 hpoly E Y hcY hYB
  obtain ⟨hM, hjc⟩ := hjc
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hY : 0 < Y := lt_of_lt_of_le hc hcY
  have hPm : 0 < M ^ (1 - 5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hP : Transmission.transP M = M ^ (1 - 5 / 10 ^ 9 : ℝ) := Transmission.transP_eq_rpow hM0
  have hP0 : 0 ≤ volP .transmission M := by
    change 0 ≤ Transmission.transP M
    rw [hP]
    exact hPm.le
  obtain ⟨hp1, hp2⟩ := hlv _ hP0
  obtain ⟨hm1, hm2⟩ := hmass _ hP0
  have hmpos : 0 < trialMassOf .transmission M := by linarith
  have hetapos : 0 < Transmission.etaF M := Real.exp_pos _
  have hrpos : 0 < markVar M := Real.exp_pos _
  have hvolP : volP .transmission M = Transmission.transP M := rfl
  rw [hvolP] at hp1 hp2
  have hpoly1 : (4 * B + 4) * (1 + Real.log M) ^ 2 ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) := by
    simpa using hpoly
  have hΛsq : Real.log M * Real.log M < Transmission.transP M := by
    rw [hP]
    nlinarith [mul_nonneg hB.le (sq_nonneg (1 + Real.log M))]
  refine ⟨hrpos, ?_, ?_, ?_, ?_⟩
  · -- `r < M⁻¹`
    have : (M⁻¹ : ℝ) = Real.exp (-Real.log M) := by
      rw [Real.exp_neg, Real.exp_log hM0]
    rw [this]
    unfold markVar
    refine Real.exp_lt_exp.2 ?_
    have : Real.log M < Transmission.transP M / Real.log M := by
      rw [lt_div_iff₀ hΛ0]
      exact hΛsq
    linarith
  · -- `R M D^{-.0001} < i`
    have hj0 : 0 ≤ R * M * dPow M (-(1 / 10000)) := by
      unfold dPow Transmission.transD
      positivity
    obtain ⟨-, hj2⟩ := hjc _ hj0 le_rfl
    rw [← hP] at hj2
    set j := R * M * dPow M (-(1 / 10000)) with hjdef
    have hηr : Transmission.etaF M ≤ markVar M := by
      unfold Transmission.etaF markVar
      refine Real.exp_le_exp.2 ?_
      have : Transmission.transP M / Real.log M ≤ 128 * Transmission.transP M := by
        rw [div_le_iff₀ hΛ0]
        have hPnn : 0 ≤ Transmission.transP M := by rw [hP]; exact hPm.le
        nlinarith
      linarith
    have hYm : trialMassOf .transmission M * Y ≤ M * (B * (1 + Real.log M)) := by
      have hh : height M E ≤ 1 + Real.log M := height_le_one_add_log hM E
      have hY' : Y ≤ B * (1 + Real.log M) :=
        hYB.trans (mul_le_mul_of_nonneg_left hh hB.le)
      exact mul_le_mul hm2 hY' hY.le hM0.le
    have hX : trialMassOf .transmission M * Y * unusedVar .transmission M ≤
        2 * B * (1 + Real.log M) * M * markVar M := by
      have hu : unusedVar .transmission M ≤ 2 * markVar M := by
        change Transmission.etaF M + markVar M ≤ 2 * markVar M
        linarith
      calc trialMassOf .transmission M * Y * unusedVar .transmission M
          ≤ (M * (B * (1 + Real.log M))) * (2 * markVar M) :=
            mul_le_mul hYm hu (by change 0 ≤ Transmission.etaF M + markVar M; positivity)
              (by positivity)
        _ = 2 * B * (1 + Real.log M) * M * markVar M := by ring
    have hXpos : 0 < trialMassOf .transmission M * Y * unusedVar .transmission M := by
      have : 0 < unusedVar .transmission M := by
        change 0 < Transmission.etaF M + markVar M
        positivity
      positivity
    have hApos : 0 < 2 * B * (1 + Real.log M) * M := by positivity
    have hlogX : Real.log (trialMassOf .transmission M * Y * unusedVar .transmission M) ≤
        2 * B - 1 + Real.log M + Real.log M - Transmission.transP M / Real.log M := by
      calc Real.log (trialMassOf .transmission M * Y * unusedVar .transmission M)
          ≤ Real.log (2 * B * (1 + Real.log M) * M * markVar M) := Real.log_le_log hXpos hX
        _ = Real.log (2 * B) + Real.log (1 + Real.log M) + Real.log M +
            Real.log (markVar M) := by
            rw [Real.log_mul hApos.ne' hrpos.ne', Real.log_mul (by positivity) hM0.ne',
              Real.log_mul (by positivity) (by linarith)]
        _ ≤ 2 * B - 1 + Real.log M + Real.log M - Transmission.transP M / Real.log M := by
            have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * B)
            have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.log M)
            have h4 : Real.log (markVar M) = -(Transmission.transP M / Real.log M) := by
              unfold markVar
              rw [Real.log_exp]
            rw [h4]
            linarith
    have hkey : j + (2 * B - 1 + Real.log M + Real.log M) < Transmission.transP M / Real.log M := by
      rw [lt_div_iff₀ hΛ0]
      have hpoly2 : (4 * B + 4) * (1 + Real.log M) ^ 2 ≤ Transmission.transP M := by
        rw [hP]
        exact hpoly1
      nlinarith [mul_nonneg hB.le hΛ0.le, mul_nonneg hB.le (sq_nonneg (Real.log M)),
        mul_nonneg hB.le (mul_nonneg hΛ0.le hΛ0.le), sq_nonneg (Real.log M)]
    unfold markTime
    rw [one_div, Real.log_inv]
    linarith
  · -- `i < T_g`
    unfold markTime obsTime
    have hη : 0 < trialMassOf .transmission M * Y * excessVar .transmission M := by
      change 0 < trialMassOf .transmission M * Y * Transmission.etaF M
      positivity
    have hlt : trialMassOf .transmission M * Y * excessVar .transmission M <
        trialMassOf .transmission M * Y * unusedVar .transmission M := by
      change trialMassOf .transmission M * Y * Transmission.etaF M <
        trialMassOf .transmission M * Y * (Transmission.etaF M + markVar M)
      have : 0 < trialMassOf .transmission M * Y := mul_pos hmpos hY
      nlinarith
    refine Real.log_lt_log (by
      have : 0 < trialMassOf .transmission M * Y * unusedVar .transmission M := hη.trans hlt
      positivity) ?_
    exact one_div_lt_one_div_of_lt hη hlt
  · -- `T_g ≤ p`
    have hmY : 1 ≤ trialMassOf .transmission M * Y := by
      have h1 : 2 / c * c / 2 ≤ M * c / 2 := by gcongr
      have h2 : M / 2 * c ≤ trialMassOf .transmission M * Y := mul_le_mul hm1 hcY hc.le hmpos.le
      have h3 : 2 / c * c / 2 = 1 := by field_simp
      nlinarith
    unfold obsTime
    have hη : 0 < trialMassOf .transmission M * Y * excessVar .transmission M := by
      change 0 < trialMassOf .transmission M * Y * Transmission.etaF M
      positivity
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 : 1 / (trialMassOf .transmission M * Y * excessVar .transmission M) ≤
        Real.exp (128 * Transmission.transP M) := by
      rw [div_le_iff₀ hη]
      have h2 : Real.exp (128 * Transmission.transP M) * excessVar .transmission M = 1 := by
        change Real.exp (128 * Transmission.transP M) * Transmission.etaF M = 1
        unfold Transmission.etaF
        rw [← Real.exp_add]
        simp
      calc (1 : ℝ) ≤ trialMassOf .transmission M * Y := hmY
        _ = trialMassOf .transmission M * Y *
            (Real.exp (128 * Transmission.transP M) * excessVar .transmission M) := by
            rw [h2, mul_one]
        _ = _ := by ring
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ Real.log M := hΛ0.le
    linarith

end Anderson2D.Sharp
