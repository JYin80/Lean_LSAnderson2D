module

public import Anderson2D.Sharp.Volumes
public import Anderson2D.Sharp.Schedule
public import Anderson2D.Sharp.ScheduleRows
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The schedule hypotheses of Section 29 for both schedules

The schedule hypotheses (29.2) [low:D:2] of Section 29 for the central schedule and for the path
schedule (the rows of §34.2 [trn:forest]).
-/

@[expose] public section

open Filter

noncomputable section

namespace Anderson2D.Sharp

/-- `D^x = M^{x/10^4}` for `M > 0`, with `D = M^{10^{-4}}`. -/
private theorem forestRows_dPow_eq {M : ℝ} (hM : 0 < M) (x : ℝ) :
    dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

/-- `D^x > 0` for `M > 0`. -/
private theorem forestRows_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x := by
  rw [forestRows_dPow_eq hM]
  exact Real.rpow_pos_of_pos hM _

/-- `D^x D^y = D^{x+y}` for `M > 0`. -/
private theorem forestRows_dPow_add {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * dPow M y = dPow M (x + y) := by
  rw [forestRows_dPow_eq hM, forestRows_dPow_eq hM, forestRows_dPow_eq hM, ← Real.rpow_add hM]
  congr 1
  ring

/-- `D^x` is nondecreasing in `x` for `M ≥ 1`. -/
private theorem forestRows_dPow_mono {M : ℝ} (hM : 1 ≤ M) {x y : ℝ} (h : x ≤ y) :
    dPow M x ≤ dPow M y := by
  have hM0 : 0 < M := by linarith
  rw [forestRows_dPow_eq hM0, forestRows_dPow_eq hM0]
  exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)

/-- `D^0 = 1` for `M > 0`. -/
private theorem forestRows_dPow_zero {M : ℝ} (hM : 0 < M) : dPow M 0 = 1 := by
  rw [forestRows_dPow_eq hM]
  simp

/-- `D^x ≥ 1` for `x ≥ 0` and `M ≥ 1`. -/
private theorem forestRows_one_le_dPow {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ dPow M x := by
  have h := forestRows_dPow_mono hM hx
  rwa [forestRows_dPow_zero (by linarith)] at h

/-- `D^x ≤ 1` for `x ≤ 0` and `M ≥ 1`. -/
private theorem forestRows_dPow_le_one {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx : x ≤ 0) :
    dPow M x ≤ 1 := by
  have h := forestRows_dPow_mono hM hx
  rwa [forestRows_dPow_zero (by linarith)] at h

/-- `D^{-x} D^x = 1` for `M > 0`. -/
private theorem forestRows_dPow_neg_mul {M : ℝ} (hM : 0 < M) (x : ℝ) :
    dPow M (-x) * dPow M x = 1 := by
  rw [forestRows_dPow_add hM, neg_add_cancel, forestRows_dPow_zero hM]

/-- `M D^x = M^{1 + x/10^4}` for `M > 0`. -/
private theorem forestRows_mul_dPow_eq_rpow {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M * dPow M x = M ^ (1 + x / 10000) := by
  rw [forestRows_dPow_eq hM, Real.rpow_add hM, Real.rpow_one]

/-- `⌊x⌋ ≥ x/2` once `x ≥ 1`. -/
private theorem forestRows_half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx
  have h2 := Nat.lt_floor_add_one x
  by_cases h : x < 2
  · linarith
  · linarith

/-- `c Λ^k ≤ M^a` eventually, for `a > 0`, with `Λ = log M`. -/
private theorem forestRows_eventually_pow_log_le_rpow (c : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, c * Real.log M ^ k ≤ M ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).def (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with M hM hM1
  have hΛ : 0 ≤ Real.log M := (Real.log_pos hM1).le
  have hp : 0 < M ^ a := Real.rpow_pos_of_pos (by linarith) a
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg hΛ k)] at hM
  have h3 : |c| / (|c| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc c * Real.log M ^ k ≤ |c| * Real.log M ^ k :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg hΛ k)
    _ ≤ |c| * (1 / (|c| + 1) * M ^ a) := mul_le_mul_of_nonneg_left hM (abs_nonneg c)
    _ = |c| / (|c| + 1) * M ^ a := by ring
    _ ≤ 1 * M ^ a := mul_le_mul_of_nonneg_right h3 hp.le
    _ = M ^ a := one_mul _

/-- `c Λ^k ≤ D^a` eventually, for `a > 0`. -/
private theorem forestRows_eventually_pow_log_le_dPow (c : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, c * Real.log M ^ k ≤ dPow M a := by
  filter_upwards [forestRows_eventually_pow_log_le_rpow c k (a := a / 10000) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with M h hM0
  rwa [forestRows_dPow_eq hM0]

/-- `c ≤ D^a` eventually, for `a > 0`. -/
private theorem forestRows_eventually_le_dPow (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, c ≤ dPow M a := by
  filter_upwards [(tendsto_rpow_atTop (y := a / 10000) (by positivity)).eventually_ge_atTop c,
    eventually_gt_atTop (0 : ℝ)] with M h hM0
  rwa [forestRows_dPow_eq hM0]

/-- `c ≤ M D^x` eventually, for `x > -10^4`. -/
private theorem forestRows_eventually_le_mul_dPow (c : ℝ) {x : ℝ} (hx : -10000 < x) :
    ∀ᶠ M : ℝ in atTop, c ≤ M * dPow M x := by
  filter_upwards [(tendsto_rpow_atTop (y := 1 + x / 10000) (by linarith)).eventually_ge_atTop c,
    eventually_gt_atTop (0 : ℝ)] with M h hM0
  rwa [forestRows_mul_dPow_eq_rpow hM0]

/-- The level `h + 1` is `R_*` times the level `h`, for `h ≥ 1`. -/
private theorem forestRows_levelTime_succ (C₁ R M : ℝ) {h : ℕ} (hh : 1 ≤ h) :
    levelTime C₁ R M (h + 1) = R * levelTime C₁ R M h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  simp only [levelTime, Nat.add_sub_cancel]
  ring

/-- `T_h ≥ T_1 = C_1 Λ`. -/
private theorem forestRows_levelTime_ge {C₁ R M : ℝ} (hC : 0 ≤ C₁ * Real.log M) (hR : 1 ≤ R)
    (h : ℕ) : C₁ * Real.log M ≤ levelTime C₁ R M h := by
  unfold levelTime
  exact le_mul_of_one_le_right hC (one_le_pow₀ hR)

/-- A term of the sums of (29.2) [low:D:2]: if `t ≤ r T` and `T P ≤ U`, then
`t / (Λ^{-2} U) ≤ r Λ² / P`. -/
private theorem forestRows_term_le {t T U P r Λ : ℝ} (hΛ : 0 < Λ) (hT : 0 < T) (hP : 0 < P)
    (hr : 0 ≤ r) (hU : T * P ≤ U) (ht : t ≤ r * T) : t / (Λ⁻¹ ^ 2 * U) ≤ r * Λ ^ 2 / P := by
  have hU0 : 0 < U := lt_of_lt_of_le (mul_pos hT hP) hU
  have hx : 0 < Λ⁻¹ ^ 2 := by positivity
  rw [div_le_div_iff₀ (mul_pos hx hU0) hP]
  have e : r * Λ ^ 2 * (Λ⁻¹ ^ 2 * U) = r * U := by
    field_simp
  rw [e]
  calc t * P ≤ r * T * P := mul_le_mul_of_nonneg_right ht hP.le
    _ = r * (T * P) := by ring
    _ ≤ r * U := mul_le_mul_of_nonneg_left hU hr

/-- A sum over `Ico 1 J` of terms bounded by `B ≥ 0` is at most `N B` when `J ≤ N`. -/
private theorem forestRows_sum_le {f : ℕ → ℝ} {J : ℕ} {B N : ℝ} (hB : 0 ≤ B)
    (hN : (J : ℝ) ≤ N) (h : ∀ i ∈ Finset.Ico 1 J, f i ≤ B) :
    ∑ i ∈ Finset.Ico 1 J, f i ≤ N * B := by
  calc ∑ i ∈ Finset.Ico 1 J, f i ≤ ∑ _i ∈ Finset.Ico 1 J, B := Finset.sum_le_sum h
    _ = ((J - 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ N * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact le_trans (Nat.cast_le.2 (Nat.sub_le _ _)) hN

/-- `(a + Λ/ℓ) (r Λ² / (κ Q)) ≤ δ/2` once `2 r (a + 1/ℓ) Λ³ / (δ κ) ≤ Q`, for `Λ ≥ 1`. -/
private theorem forestRows_sum_bound {a r κ δ Λ ℓ Q : ℝ} (hΛ : 1 ≤ Λ) (hℓ : 0 < ℓ)
    (hδ : 0 < δ) (hκ : 0 < κ) (hQ0 : 0 < Q) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hQ : 2 * r * (a + 1 / ℓ) / (δ * κ) * Λ ^ 3 ≤ Q) :
    (a + Λ / ℓ) * (r * Λ ^ 2 / (κ * Q)) ≤ δ / 2 := by
  have hδ' : δ ≠ 0 := hδ.ne'
  have hκ' : κ ≠ 0 := hκ.ne'
  have hΛ0 : 0 ≤ Λ := by linarith
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos hκ hQ0)]
  have h1 : a + Λ / ℓ ≤ (a + 1 / ℓ) * Λ := by
    have e : (a + 1 / ℓ) * Λ - (a + Λ / ℓ) = a * (Λ - 1) := by ring
    have : 0 ≤ a * (Λ - 1) := mul_nonneg ha (by linarith)
    linarith
  have h2 : r * (a + 1 / ℓ) * Λ ^ 3 ≤ δ / 2 * (κ * Q) := by
    have h3 := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ δ / 2 * κ)
    have e : δ / 2 * κ * (2 * r * (a + 1 / ℓ) / (δ * κ) * Λ ^ 3) =
        r * (a + 1 / ℓ) * Λ ^ 3 := by
      field_simp
    linarith
  have hnn : 0 ≤ r * Λ ^ 2 := by positivity
  calc (a + Λ / ℓ) * (r * Λ ^ 2) ≤ ((a + 1 / ℓ) * Λ) * (r * Λ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = r * (a + 1 / ℓ) * Λ ^ 3 := by ring
    _ ≤ δ / 2 * (κ * Q) := h2

/-- `r Λ² / (κ Q) ≤ δ/2` once `2 r Λ² / (δ κ) ≤ Q`. -/
private theorem forestRows_last_bound {r κ δ Λ Q : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hQ0 : 0 < Q)
    (hQ : 2 * r / (δ * κ) * Λ ^ 2 ≤ Q) : r * Λ ^ 2 / (κ * Q) ≤ δ / 2 := by
  have hδ' : δ ≠ 0 := hδ.ne'
  have hκ' : κ ≠ 0 := hκ.ne'
  rw [div_le_iff₀ (mul_pos hκ hQ0)]
  have h3 := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ δ / 2 * κ)
  have e : δ / 2 * κ * (2 * r / (δ * κ) * Λ ^ 2) = r * Λ ^ 2 := by
    field_simp
  linarith

/-- Row F8 of (29.2) [low:D:2]: `1 - δ ≤ (1 - Λ^{-2})^n` once `n ≤ a + Λ/ℓ` and
`(a + 1/ℓ)/δ ≤ Λ`. -/
private theorem forestRows_bernoulli {a δ Λ ℓ : ℝ} {n : ℕ} (hΛ : 1 ≤ Λ) (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hn : (n : ℝ) ≤ a + Λ / ℓ) (hΛδ : (a + 1 / ℓ) / δ ≤ Λ) :
    1 - δ ≤ (1 - Λ⁻¹ ^ 2) ^ n := by
  have hΛ0 : 0 < Λ := by linarith
  have hΛ' : Λ ≠ 0 := hΛ0.ne'
  have hℓ' : ℓ ≠ 0 := hℓ.ne'
  have hx0 : 0 < Λ⁻¹ ^ 2 := by positivity
  have hx1 : Λ⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hΛ)
  have hb := one_add_mul_le_pow (a := -(Λ⁻¹ ^ 2)) (by linarith) n
  have h1 : (n : ℝ) ≤ (a + 1 / ℓ) * Λ := by
    have e : (a + 1 / ℓ) * Λ - (a + Λ / ℓ) = a * (Λ - 1) := by ring
    have : 0 ≤ a * (Λ - 1) := mul_nonneg ha (by linarith)
    linarith
  have h2 : (n : ℝ) * Λ⁻¹ ^ 2 ≤ δ := by
    calc (n : ℝ) * Λ⁻¹ ^ 2 ≤ ((a + 1 / ℓ) * Λ) * Λ⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hx0.le
      _ = (a + 1 / ℓ) / Λ := by field_simp
      _ ≤ δ := by
          rw [div_le_iff₀ hΛ0]
          have := (div_le_iff₀ hδ).1 hΛδ
          linarith
  have e : 1 + -(Λ⁻¹ ^ 2) = 1 - Λ⁻¹ ^ 2 := by ring
  rw [e] at hb
  linarith

/-- The path index is at most `2 + Λ/log R_*`, once `C_1 Λ ≥ 1` and `M > 1`. -/
private theorem forestRows_pathH_le {C₁ R M : ℝ} (hM : 1 < M) (hC : 1 ≤ C₁ * Real.log M)
    (hR : 1 < R) (h2 : 2 ≤ pathH C₁ R M) :
    (pathH C₁ R M : ℝ) ≤ 2 + Real.log M / Real.log R := by
  have hM0 : 0 < M := by linarith
  have hCΛ : 0 < C₁ * Real.log M := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have spec : 1 ≤ pathH C₁ R M ∧
      M * dPow M (-(4 / 100)) ≤ levelTime C₁ R M (pathH C₁ R M) ∧
      ∀ l : ℕ, 1 ≤ l → l < pathH C₁ R M →
        levelTime C₁ R M l < M * dPow M (-(4 / 100)) :=
    firstLevel_spec hCΛ hR
  obtain ⟨k, hk⟩ : ∃ k, pathH C₁ R M = k + 2 := ⟨pathH C₁ R M - 2, by omega⟩
  have hlt := spec.2.2 (k + 1) (by omega) (by omega)
  have hθ : M * dPow M (-(4 / 100)) ≤ M := by
    have := forestRows_dPow_le_one hM.le (x := -(4 / 100)) (by norm_num)
    nlinarith
  have e : levelTime C₁ R M (k + 1) = C₁ * Real.log M * R ^ k := by
    unfold levelTime
    simp
  have h1 : C₁ * Real.log M * R ^ k < M := by
    rw [← e]
    exact lt_of_lt_of_le hlt hθ
  have h2' : R ^ k < M := by
    have : R ^ k ≤ C₁ * Real.log M * R ^ k := le_mul_of_one_le_left (by positivity) hC
    linarith
  have h6 : (k : ℝ) * Real.log R ≤ Real.log M := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2'.le
  have h7 : (k : ℝ) ≤ Real.log M / Real.log R := (le_div_iff₀ hlogR).2 h6
  have : (pathH C₁ R M : ℝ) = (k : ℝ) + 2 := by
    rw [hk]
    push_cast
    ring
  linarith

/-- (29.2) [low:D:2] and the conditions of Section 29.1 [low:D:s1] for the central schedule
(`n_d = 1`, `t_1 = T_*`, `δ = Λ^{-2}`): rows F1, F3, F6, F8. -/
theorem cen_forest_rows {ε C₁ R δ : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁) (hR : 1 < R)
    (hδ : 0 < δ) :
    ∀ᶠ M in atTop,
      (∑ h ∈ Finset.Ico 1 (cenJ C₁ R M),
          levelTime C₁ R M (h + 1) / ((Real.log M)⁻¹ ^ 2 * cenU ε C₁ R M h)) +
        lastTime M / ((Real.log M)⁻¹ ^ 2 * cenU ε C₁ R M (cenJ C₁ R M)) ≤ δ ∧
      (∀ h ∈ Finset.Ico 1 (cenJ C₁ R M),
        levelTime C₁ R M (h + 1) / (levelTime C₁ R M h * listLen ε C₁ R M h) ≤ δ) ∧
      lastTime M / (levelTime C₁ R M (cenJ C₁ R M) * listLen ε C₁ R M (cenJ C₁ R M)) ≤ δ ∧
      11 * levelTime C₁ R M (cenJ C₁ R M) < 10 * lastTime M ∧
      1 - δ ≤ (1 - (Real.log M)⁻¹ ^ 2) ^ cenJ C₁ R M := by
  have hℓ : 0 < Real.log R := Real.log_pos hR
  filter_upwards [cen_schedule_eventually hε hC₁ hR, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (10 / (ε * C₁)),
    Real.tendsto_log_atTop.eventually_ge_atTop ((1 + 1 / Real.log R) / δ),
    forestRows_eventually_pow_log_le_dPow (2 * R * (1 + 1 / Real.log R) / (δ * (ε / 40))) 3
      (a := 75 / 100000) (by norm_num),
    forestRows_eventually_pow_log_le_dPow (2 * 1 / (δ * (ε / 40))) 2
      (a := 3 / 100000) (by norm_num),
    forestRows_eventually_le_dPow (40 * R / (δ * ε * C₁)) (a := 135 / 100000) (by norm_num),
    forestRows_eventually_le_mul_dPow (40 / (δ * ε)) (x := -(127 / 100000)) (by norm_num),
    forestRows_eventually_le_dPow (11 * R / 10) (a := 126 / 100000) (by norm_num)] with
    M hS hM1 hΛ1 hΛ2 hΛ3 hP1 hP2 hP3 hP4 hP5
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hCΛ : 0 < C₁ * Real.log M := mul_pos hC₁ hΛ0
  have hDd : ∀ x : ℝ, 0 < dPow M x := fun x => forestRows_dPow_pos hM0 x
  obtain ⟨hJ2, hJle, -, hTlo, hThi, hkJ, -, hUJ, -, -⟩ := hS
  have hTs : 0 < lastTime M := by
    unfold lastTime
    exact mul_pos hM0 (hDd _)
  -- lower bound of `k_h`
  have hk : ∀ h : ℕ,
      ε * levelTime C₁ R M h * dPow M (135 / 100000) / 40 ≤ (listLen ε C₁ R M h : ℝ) := by
    intro h
    have hT := forestRows_levelTime_ge hCΛ.le hR.le h
    have h10 : 10 ≤ ε * (C₁ * Real.log M) := by
      have := (div_le_iff₀ (mul_pos hε hC₁)).1 hΛ2
      linarith
    have hx1 : 1 ≤ ε * levelTime C₁ R M h / 10 := by
      have := mul_le_mul_of_nonneg_left hT hε.le
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have hy1 : 1 ≤ dPow M (135 / 100000) := forestRows_one_le_dPow hM1.le (by norm_num)
    have hfx := forestRows_half_le_floor hx1
    have hHh := forestRows_half_le_floor hy1
    unfold listLen listCount listBlock
    push_cast
    calc ε * levelTime C₁ R M h * dPow M (135 / 100000) / 40
        = (ε * levelTime C₁ R M h / 10 / 2) * (dPow M (135 / 100000) / 2) := by ring
      _ ≤ _ := mul_le_mul hfx hHh (by linarith) (Nat.cast_nonneg _)
  -- lower bound of `U_h`
  have hU : ∀ h : ℕ,
      levelTime C₁ R M h * (ε / 40 * dPow M (75 / 100000)) ≤ cenU ε C₁ R M h := by
    intro h
    have hkh := hk h
    have hdd : dPow M (135 / 100000) * dPow M (-(6 / 10000)) = dPow M (75 / 100000) := by
      rw [forestRows_dPow_add hM0]
      norm_num
    unfold cenU
    calc levelTime C₁ R M h * (ε / 40 * dPow M (75 / 100000))
        = (ε * levelTime C₁ R M h * dPow M (135 / 100000) / 40) * dPow M (-(6 / 10000)) := by
          rw [← hdd]
          ring
      _ ≤ _ := by
          refine mul_le_mul hkh ?_ (hDd _).le (Nat.cast_nonneg _)
          split_ifs
          · exact le_rfl
          · exact forestRows_dPow_mono hM1.le (by norm_num)
  have hPpos : 0 < ε / 40 * dPow M (75 / 100000) := mul_pos (by positivity) (hDd _)
  -- row F1, levels `h < J`
  have hterm : ∀ h ∈ Finset.Ico 1 (cenJ C₁ R M),
      levelTime C₁ R M (h + 1) / ((Real.log M)⁻¹ ^ 2 * cenU ε C₁ R M h) ≤
        R * Real.log M ^ 2 / (ε / 40 * dPow M (75 / 100000)) := by
    intro h hh
    have hh1 := (Finset.mem_Ico.1 hh).1
    have hT := forestRows_levelTime_ge hCΛ.le hR.le h
    exact forestRows_term_le hΛ0 (lt_of_lt_of_le hCΛ hT) hPpos (by linarith) (hU h)
      (forestRows_levelTime_succ C₁ R M hh1).le
  have hsum := forestRows_sum_le (f := fun h => levelTime C₁ R M (h + 1) /
      ((Real.log M)⁻¹ ^ 2 * cenU ε C₁ R M h)) (J := cenJ C₁ R M)
    (div_nonneg (by positivity) hPpos.le) hJle hterm
  have hsum' : (1 + Real.log M / Real.log R) *
      (R * Real.log M ^ 2 / (ε / 40 * dPow M (75 / 100000))) ≤ δ / 2 :=
    forestRows_sum_bound hΛ1 hℓ hδ (by positivity) (hDd _) zero_le_one (by linarith) hP1
  -- row F1, level `J`
  have hUJ' : lastTime M * (ε / 40 * dPow M (3 / 100000)) ≤
      cenU ε C₁ R M (cenJ C₁ R M) := by
    rw [hUJ]
    have e1 : dPow M (-(1 / 10000)) * dPow M (3 / 100000) = dPow M (-(7 / 100000)) := by
      rw [forestRows_dPow_add hM0]
      norm_num
    have e2 : dPow M (-(1 / 100000)) * dPow M (-(6 / 100000)) = dPow M (-(7 / 100000)) := by
      rw [forestRows_dPow_add hM0]
      norm_num
    calc lastTime M * (ε / 40 * dPow M (3 / 100000))
        = ε / 40 * M * (dPow M (-(1 / 10000)) * dPow M (3 / 100000)) := by
          unfold lastTime
          ring
      _ = ε / 40 * M * (dPow M (-(1 / 100000)) * dPow M (-(6 / 100000))) := by rw [e1, e2]
      _ = (ε / 40 * M * dPow M (-(1 / 100000))) * dPow M (-(6 / 100000)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkJ (hDd _).le
  have hlast : lastTime M / ((Real.log M)⁻¹ ^ 2 * cenU ε C₁ R M (cenJ C₁ R M)) ≤ δ / 2 := by
    have h1 := forestRows_term_le hΛ0 hTs (mul_pos (by positivity) (hDd (3 / 100000)))
      zero_le_one hUJ' (by linarith : lastTime M ≤ 1 * lastTime M)
    refine h1.trans ?_
    exact forestRows_last_bound hδ (by positivity) (hDd _) hP2
  -- the pieces
  have hxpos : 0 < (Real.log M)⁻¹ ^ 2 := by positivity
  have hF1 := add_le_add (hsum.trans hsum') hlast
  have hTpos : 0 < levelTime C₁ R M (cenJ C₁ R M) := by
    have : dPow M (-(126 / 100000)) * lastTime M ≤ levelTime C₁ R M (cenJ C₁ R M) :=
      (le_div_iff₀ hTs).1 hTlo
    have := mul_pos (hDd (-(126 / 100000))) hTs
    linarith
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · -- row F3, levels `h < J`
    intro h hh
    have hh1 := (Finset.mem_Ico.1 hh).1
    have hT := forestRows_levelTime_ge hCΛ.le hR.le h
    have hT0 : 0 < levelTime C₁ R M h := lt_of_lt_of_le hCΛ hT
    have hCle : C₁ ≤ levelTime C₁ R M h := by
      have : C₁ ≤ C₁ * Real.log M := le_mul_of_one_le_right hC₁.le hΛ1
      linarith
    have hRδ : R ≤ δ * ε * C₁ * dPow M (135 / 100000) / 40 := by
      have := (div_le_iff₀ (by positivity : 0 < δ * ε * C₁)).1 hP3
      linarith
    have hkh := hk h
    have hkk : ε * C₁ * dPow M (135 / 100000) / 40 ≤ (listLen ε C₁ R M h : ℝ) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCle hε.le) (hDd (135 / 100000)).le
      linarith
    have hkpos : 0 < (listLen ε C₁ R M h : ℝ) :=
      lt_of_lt_of_le (by have := hDd (135 / 100000); positivity) hkk
    rw [forestRows_levelTime_succ C₁ R M hh1, div_le_iff₀ (mul_pos hT0 hkpos)]
    have hδk : R ≤ δ * (listLen ε C₁ R M h : ℝ) := by
      have := mul_le_mul_of_nonneg_left hkk hδ.le
      linarith
    calc R * levelTime C₁ R M h = levelTime C₁ R M h * R := by ring
      _ ≤ levelTime C₁ R M h * (δ * (listLen ε C₁ R M h : ℝ)) :=
          mul_le_mul_of_nonneg_left hδk hT0.le
      _ = δ * (levelTime C₁ R M h * (listLen ε C₁ R M h : ℝ)) := by ring
  · -- row F3, level `J`
    have hTJ : dPow M (-(126 / 100000)) * lastTime M ≤ levelTime C₁ R M (cenJ C₁ R M) :=
      (le_div_iff₀ hTs).1 hTlo
    have hg : dPow M (-(126 / 100000)) * dPow M (-(1 / 100000)) =
        dPow M (-(127 / 100000)) := by
      rw [forestRows_dPow_add hM0]
      norm_num
    have hkpos : 0 < ε / 40 * M * dPow M (-(1 / 100000)) := by
      have := hDd (-(1 / 100000))
      positivity
    have hkJpos : 0 < (listLen ε C₁ R M (cenJ C₁ R M) : ℝ) := lt_of_lt_of_le hkpos hkJ
    rw [div_le_iff₀ (mul_pos hTpos hkJpos)]
    have h4 : 1 ≤ δ * (ε / 40 * (M * dPow M (-(127 / 100000)))) := by
      have := (div_le_iff₀ (mul_pos hδ hε)).1 hP4
      linarith
    calc lastTime M = lastTime M * 1 := by ring
      _ ≤ lastTime M * (δ * (ε / 40 * (M * dPow M (-(127 / 100000))))) :=
          mul_le_mul_of_nonneg_left h4 hTs.le
      _ = δ * ((dPow M (-(126 / 100000)) * lastTime M) *
            (ε / 40 * M * dPow M (-(1 / 100000)))) := by
          rw [← hg]
          ring
      _ ≤ δ * (levelTime C₁ R M (cenJ C₁ R M) * (listLen ε C₁ R M (cenJ C₁ R M) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hδ.le
          exact mul_le_mul hTJ hkJ hkpos.le hTpos.le
  · -- row F6
    have hTJ : levelTime C₁ R M (cenJ C₁ R M) < R * dPow M (-(126 / 100000)) * lastTime M :=
      (div_lt_iff₀ hTs).1 hThi
    have hone := forestRows_dPow_neg_mul hM0 (126 / 100000)
    have hd := hDd (-(126 / 100000))
    have h5 : 11 * R * dPow M (-(126 / 100000)) ≤ 10 := by
      have := mul_le_mul_of_nonneg_right hP5 hd.le
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h5 hTs.le]
  · -- row F8
    exact forestRows_bernoulli hΛ1 hℓ zero_le_one hδ (by linarith) hΛ3

/-- (29.2) [low:D:2] and the conditions of Section 29.1 [low:D:s1] for the path schedule
(`n_d = 500`, `t_s` of (34.4) [trn:rounds], `δ = Λ^{-2}`): rows F1–F3, F6, F8. -/
theorem path_forest_rows {cp C₁ R δ : ℝ} (hcp : 0 < cp) (hC₁ : 0 < C₁) (hR : 1 < R)
    (hδ : 0 < δ) :
    ∀ᶠ M in atTop,
      (∑ h ∈ Finset.Ico 1 (pathH C₁ R M),
          levelTime C₁ R M (h + 1) / ((Real.log M)⁻¹ ^ 2 * pathU cp C₁ R M h)) +
        roundTime C₁ R M 1 / ((Real.log M)⁻¹ ^ 2 * pathU cp C₁ R M (pathH C₁ R M)) ≤ δ ∧
      (∑ s ∈ Finset.Ico 1 500, roundTime C₁ R M (s + 1) / roundW C₁ R M s) ≤ δ ∧
      (∀ h ∈ Finset.Ico 1 (pathH C₁ R M),
        levelTime C₁ R M (h + 1) / (levelTime C₁ R M h * pathLen cp C₁ R M h) ≤ δ) ∧
      roundTime C₁ R M 1 /
          (levelTime C₁ R M (pathH C₁ R M) * pathLen cp C₁ R M (pathH C₁ R M)) ≤ δ ∧
      11 * levelTime C₁ R M (pathH C₁ R M) < 10 * roundTime C₁ R M 1 ∧
      1 - δ ≤ (1 - (Real.log M)⁻¹ ^ 2) ^ pathH C₁ R M := by
  have hℓ : 0 < Real.log R := Real.log_pos hR
  filter_upwards [path_schedule_eventually hcp hC₁ hR zero_lt_one, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / C₁),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / (cp * C₁)),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * R / (δ * cp * C₁)),
    Real.tendsto_log_atTop.eventually_ge_atTop ((2 + 1 / Real.log R) / δ),
    forestRows_eventually_pow_log_le_dPow (2 * R * (2 + 1 / Real.log R) / (δ * (cp / 2))) 3
      (a := 12 / 100000) (by norm_num),
    forestRows_eventually_pow_log_le_dPow (2 * 1 / (δ * (cp / 2))) 2 (a := 6 / 100000)
      (by norm_num),
    forestRows_eventually_le_dPow (499 / δ) (a := 2 / 100000) (by norm_num),
    forestRows_eventually_le_mul_dPow (2 / (δ * cp)) (x := -(4006 / 100000)) (by norm_num),
    forestRows_eventually_le_dPow 2 (a := 6 / 100000) (by norm_num)] with
    M hS hM1 hΛ1 hΛ2 hΛ3 hΛ4 hΛ5 hP1 hP2 hP3 hP4 hP5
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hCΛ : 0 < C₁ * Real.log M := mul_pos hC₁ hΛ0
  have hDd : ∀ x : ℝ, 0 < dPow M x := fun x => forestRows_dPow_pos hM0 x
  obtain ⟨hH2, -, -, -, -, hratio⟩ := hS
  have hC1 : 1 ≤ C₁ * Real.log M := by
    have := (div_le_iff₀ hC₁).1 hΛ2
    linarith
  have hcpC : 1 ≤ cp * (C₁ * Real.log M) := by
    have := (div_le_iff₀ (mul_pos hcp hC₁)).1 hΛ3
    linarith
  have hspec : 1 ≤ pathH C₁ R M ∧
      M * dPow M (-(4 / 100)) ≤ levelTime C₁ R M (pathH C₁ R M) ∧
      ∀ l : ℕ, 1 ≤ l → l < pathH C₁ R M →
        levelTime C₁ R M l < M * dPow M (-(4 / 100)) :=
    firstLevel_spec hCΛ hR
  have hTHlo : M * dPow M (-(4 / 100)) ≤ levelTime C₁ R M (pathH C₁ R M) := hspec.2.1
  have hTH : 0 < levelTime C₁ R M (pathH C₁ R M) :=
    lt_of_lt_of_le (mul_pos hM0 (hDd _)) hTHlo
  have hHle := forestRows_pathH_le hM1 hC1 hR hH2
  -- lower bound of `k_h`
  have hkp : ∀ h : ℕ, cp / 2 * levelTime C₁ R M h ≤ (pathLen cp C₁ R M h : ℝ) := by
    intro h
    have hT := forestRows_levelTime_ge hCΛ.le hR.le h
    have h1 : 1 ≤ cp * levelTime C₁ R M h := by
      have := mul_le_mul_of_nonneg_left hT hcp.le
      linarith
    have := forestRows_half_le_floor h1
    unfold pathLen
    linarith
  -- lower bound of `U_h`
  have hUp : ∀ h : ℕ,
      levelTime C₁ R M h * (cp / 2 * dPow M (12 / 100000)) ≤ pathU cp C₁ R M h := by
    intro h
    unfold pathU
    calc levelTime C₁ R M h * (cp / 2 * dPow M (12 / 100000))
        = dPow M (12 / 100000) * (cp / 2 * levelTime C₁ R M h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hkp h) (hDd _).le
  have hPpos : 0 < cp / 2 * dPow M (12 / 100000) := mul_pos (by positivity) (hDd _)
  -- row F1, levels `h < H`
  have hterm : ∀ h ∈ Finset.Ico 1 (pathH C₁ R M),
      levelTime C₁ R M (h + 1) / ((Real.log M)⁻¹ ^ 2 * pathU cp C₁ R M h) ≤
        R * Real.log M ^ 2 / (cp / 2 * dPow M (12 / 100000)) := by
    intro h hh
    have hh1 := (Finset.mem_Ico.1 hh).1
    have hT := forestRows_levelTime_ge hCΛ.le hR.le h
    exact forestRows_term_le hΛ0 (lt_of_lt_of_le hCΛ hT) hPpos (by linarith) (hUp h)
      (forestRows_levelTime_succ C₁ R M hh1).le
  have hsum := forestRows_sum_le (f := fun h => levelTime C₁ R M (h + 1) /
      ((Real.log M)⁻¹ ^ 2 * pathU cp C₁ R M h)) (J := pathH C₁ R M)
    (div_nonneg (by positivity) hPpos.le) hHle hterm
  have hsum' : (2 + Real.log M / Real.log R) *
      (R * Real.log M ^ 2 / (cp / 2 * dPow M (12 / 100000))) ≤ δ / 2 :=
    forestRows_sum_bound hΛ1 hℓ hδ (by positivity) (hDd _) (by norm_num) (by linarith) hP1
  -- row F1, level `H`
  have hr1 : roundTime C₁ R M 1 =
      levelTime C₁ R M (pathH C₁ R M) * dPow M (6 / 100000) := by
    unfold roundTime
    rw [Nat.cast_one, mul_one]
  have hs6 : 0 < dPow M (6 / 100000) := hDd _
  have hlast : roundTime C₁ R M 1 /
      ((Real.log M)⁻¹ ^ 2 * pathU cp C₁ R M (pathH C₁ R M)) ≤ δ / 2 := by
    have h1 := forestRows_term_le hΛ0 hTH hPpos hs6.le (hUp (pathH C₁ R M))
      (le_of_eq (by rw [hr1]; ring) :
        roundTime C₁ R M 1 ≤ dPow M (6 / 100000) * levelTime C₁ R M (pathH C₁ R M))
    refine h1.trans ?_
    have hQ : dPow M (12 / 100000) = dPow M (6 / 100000) * dPow M (6 / 100000) := by
      rw [forestRows_dPow_add hM0]
      norm_num
    rw [hQ]
    have hs6' : dPow M (6 / 100000) ≠ 0 := hs6.ne'
    have hcp' : cp ≠ 0 := hcp.ne'
    have e : dPow M (6 / 100000) * Real.log M ^ 2 /
        (cp / 2 * (dPow M (6 / 100000) * dPow M (6 / 100000))) =
        1 * Real.log M ^ 2 / (cp / 2 * dPow M (6 / 100000)) := by
      field_simp
    rw [e]
    exact forestRows_last_bound hδ (by positivity) hs6 hP2
  -- row F2
  have hF2 : ∑ s ∈ Finset.Ico 1 500, roundTime C₁ R M (s + 1) / roundW C₁ R M s ≤ δ := by
    have e : ∑ s ∈ Finset.Ico 1 500, roundTime C₁ R M (s + 1) / roundW C₁ R M s =
        ∑ _s ∈ Finset.Ico 1 500, dPow M (-(2 / 100000)) :=
      Finset.sum_congr rfl (fun s _ => hratio s)
    have e2 : ((500 - 1 : ℕ) : ℝ) = 499 := by norm_num
    rw [e, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, e2]
    have hone := forestRows_dPow_neg_mul hM0 (2 / 100000)
    have h2 := (div_le_iff₀ hδ).1 hP3
    have hd := hDd (-(2 / 100000))
    calc 499 * dPow M (-(2 / 100000))
        ≤ (dPow M (2 / 100000) * δ) * dPow M (-(2 / 100000)) :=
          mul_le_mul_of_nonneg_right h2 hd.le
      _ = δ * (dPow M (-(2 / 100000)) * dPow M (2 / 100000)) := by ring
      _ = δ := by rw [hone, mul_one]
  -- row F3, levels `h < H`
  have hF3 : ∀ h ∈ Finset.Ico 1 (pathH C₁ R M),
      levelTime C₁ R M (h + 1) / (levelTime C₁ R M h * pathLen cp C₁ R M h) ≤ δ := by
    intro h hh
    have hh1 := (Finset.mem_Ico.1 hh).1
    have hT := forestRows_levelTime_ge hCΛ.le hR.le h
    have hT0 : 0 < levelTime C₁ R M h := lt_of_lt_of_le hCΛ hT
    have hkk : cp / 2 * (C₁ * Real.log M) ≤ (pathLen cp C₁ R M h : ℝ) := by
      have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ cp / 2)
      have := hkp h
      linarith
    have hkpos : 0 < (pathLen cp C₁ R M h : ℝ) :=
      lt_of_lt_of_le (mul_pos (by positivity) hCΛ) hkk
    rw [forestRows_levelTime_succ C₁ R M hh1, div_le_iff₀ (mul_pos hT0 hkpos)]
    have hδk : R ≤ δ * (pathLen cp C₁ R M h : ℝ) := by
      have h2 := (div_le_iff₀ (by positivity : 0 < δ * cp * C₁)).1 hΛ4
      have h3 := mul_le_mul_of_nonneg_left hkk hδ.le
      linarith
    calc R * levelTime C₁ R M h = levelTime C₁ R M h * R := by ring
      _ ≤ levelTime C₁ R M h * (δ * (pathLen cp C₁ R M h : ℝ)) :=
          mul_le_mul_of_nonneg_left hδk hT0.le
      _ = δ * (levelTime C₁ R M h * (pathLen cp C₁ R M h : ℝ)) := by ring
  -- row F3, level `H`
  have hF3H : roundTime C₁ R M 1 /
      (levelTime C₁ R M (pathH C₁ R M) * pathLen cp C₁ R M (pathH C₁ R M)) ≤ δ := by
    have hkH := hkp (pathH C₁ R M)
    have hkpos : 0 < (pathLen cp C₁ R M (pathH C₁ R M) : ℝ) :=
      lt_of_lt_of_le (mul_pos (by positivity) hTH) hkH
    rw [hr1, div_le_iff₀ (mul_pos hTH hkpos)]
    have hg : dPow M (-(4006 / 100000)) * dPow M (6 / 100000) = dPow M (-(4 / 100)) := by
      rw [forestRows_dPow_add hM0]
      norm_num
    have h2 := (div_le_iff₀ (mul_pos hδ hcp)).1 hP4
    have h3 := mul_le_mul_of_nonneg_right h2 hs6.le
    have h5 : dPow M (6 / 100000) ≤ δ * (cp / 2 * (M * dPow M (-(4 / 100)))) := by
      rw [← hg]
      linarith
    have h6 : cp / 2 * (M * dPow M (-(4 / 100))) ≤ cp / 2 * levelTime C₁ R M (pathH C₁ R M) :=
      mul_le_mul_of_nonneg_left hTHlo (by positivity)
    have h7 := mul_le_mul_of_nonneg_left (h6.trans hkH) hδ.le
    have h8 : dPow M (6 / 100000) ≤ δ * (pathLen cp C₁ R M (pathH C₁ R M) : ℝ) := by
      linarith
    calc levelTime C₁ R M (pathH C₁ R M) * dPow M (6 / 100000)
        ≤ levelTime C₁ R M (pathH C₁ R M) *
            (δ * (pathLen cp C₁ R M (pathH C₁ R M) : ℝ)) :=
          mul_le_mul_of_nonneg_left h8 hTH.le
      _ = δ * (levelTime C₁ R M (pathH C₁ R M) *
            (pathLen cp C₁ R M (pathH C₁ R M) : ℝ)) := by ring
  -- row F6
  have hF6 : 11 * levelTime C₁ R M (pathH C₁ R M) < 10 * roundTime C₁ R M 1 := by
    rw [hr1]
    have := mul_le_mul_of_nonneg_left hP5 hTH.le
    linarith
  refine ⟨by linarith [(hsum.trans hsum'), hlast], hF2, hF3, hF3H, hF6, ?_⟩
  exact forestRows_bernoulli hΛ1 hℓ (by norm_num) hδ hHle hΛ5

end Anderson2D.Sharp
