module

public import Anderson2D.Sharp.Volumes
public import Anderson2D.Sharp.Schedule
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Rows of the central and the path schedules

The list rows of the central schedule ((25.1) [low:A:1], (33.2) [low:I:2], Section 33.3
[inner:lists]), the rows of the path schedule ((28.1) [low:M:1], (34.2)–(34.5)), and the growth of
the levels.
-/

@[expose] public section

open Filter

noncomputable section

namespace Anderson2D.Sharp

/-- `D^x = M^{x/10^4}` for `M > 0`, with `D = M^{10^{-4}}`. -/
private theorem scheduleRows_dPow_eq {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

/-- `D^x > 0` for `M > 0`. -/
private theorem scheduleRows_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x := by
  rw [scheduleRows_dPow_eq hM]
  exact Real.rpow_pos_of_pos hM _

/-- `D^x D^y = D^{x+y}` for `M > 0`. -/
private theorem scheduleRows_dPow_add {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * dPow M y = dPow M (x + y) := by
  rw [scheduleRows_dPow_eq hM, scheduleRows_dPow_eq hM, scheduleRows_dPow_eq hM, ← Real.rpow_add hM]
  congr 1
  ring

/-- `D^0 = 1` for `M > 0`. -/
private theorem scheduleRows_dPow_zero {M : ℝ} (hM : 0 < M) : dPow M 0 = 1 := by
  rw [scheduleRows_dPow_eq hM]
  simp

/-- `D^x D^{-x} = 1` for `M > 0`. -/
private theorem scheduleRows_dPow_mul_neg {M : ℝ} (hM : 0 < M) (x : ℝ) :
    dPow M x * dPow M (-x) = 1 := by
  rw [scheduleRows_dPow_add hM, add_neg_cancel, scheduleRows_dPow_zero hM]

/-- `D^x (M D^y) = M D^{x+y}` for `M > 0`. -/
private theorem scheduleRows_dPow_mul_mul_dPow {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * (M * dPow M y) = M * dPow M (x + y) := by
  rw [← scheduleRows_dPow_add hM]
  ring

/-- `M D^x = M^{1 + x/10^4}` for `M > 0`. -/
private theorem scheduleRows_mul_dPow_eq_rpow {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M * dPow M x = M ^ (1 + x / 10000) := by
  rw [scheduleRows_dPow_eq hM, Real.rpow_add hM, Real.rpow_one]

/-- `⌊x⌋ ≥ x/2` once `x ≥ 1`. -/
private theorem scheduleRows_half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx
  have h2 := Nat.lt_floor_add_one x
  by_cases h : x < 2
  · linarith
  · linarith

/-- `c (1 + log M)^2 ≤ M^a` eventually, for `a > 0`. -/
private theorem scheduleRows_eventually_poly_le_rpow (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, c * (1 + Real.log M) ^ 2 ≤ M ^ a := by
  set η : ℝ := 1 / (2 * (|c| + 1)) with hη
  have hcpos : 0 < |c| + 1 := by positivity
  have hηpos : 0 < η := by positivity
  have hb : 0 < a / 2 := by linarith
  have h1 := (isLittleO_log_rpow_atTop hb).def hηpos
  have h2 := (tendsto_rpow_atTop hb).eventually_ge_atTop (1 / η)
  filter_upwards [h1, h2, eventually_gt_atTop (1 : ℝ)] with M hM1 hM2 hM3
  have hM0 : 0 < M := by linarith
  have hP : 0 < M ^ (a / 2) := Real.rpow_pos_of_pos hM0 _
  have hΛ : 0 ≤ Real.log M := (Real.log_pos hM3).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hP, abs_of_nonneg hΛ] at hM1
  have hone : 1 ≤ η * M ^ (a / 2) := by
    have := (div_le_iff₀ hηpos).1 hM2
    linarith
  have hsum : 1 + Real.log M ≤ 2 * η * M ^ (a / 2) := by linarith
  have hsq : (1 + Real.log M) ^ 2 ≤ (2 * η * M ^ (a / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hsum 2
  have hMa : (M ^ (a / 2)) ^ 2 = M ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    congr 1
    push_cast
    ring
  have hcη : |c| * (2 * η) ^ 2 ≤ 1 := by
    have e : |c| * (2 * η) ^ 2 = |c| / (|c| + 1) ^ 2 := by
      rw [hη]
      field_simp
    rw [e, div_le_one (by positivity)]
    nlinarith [abs_nonneg c]
  calc c * (1 + Real.log M) ^ 2 ≤ |c| * (1 + Real.log M) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)
    _ ≤ |c| * (2 * η * M ^ (a / 2)) ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg c)
    _ = |c| * (2 * η) ^ 2 * (M ^ (a / 2)) ^ 2 := by ring
    _ ≤ 1 * (M ^ (a / 2)) ^ 2 := mul_le_mul_of_nonneg_right hcη (sq_nonneg _)
    _ = M ^ a := by rw [one_mul, hMa]

/-- `c (1 + log M)^2 ≤ D^a` eventually, for `a > 0`. -/
private theorem scheduleRows_eventually_poly_le_dPow (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, c * (1 + Real.log M) ^ 2 ≤ dPow M a := by
  filter_upwards [scheduleRows_eventually_poly_le_rpow c (a := a / 10000) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with M h hM0
  rwa [scheduleRows_dPow_eq hM0]

/-- `c ≤ M D^x` eventually, for `x > -10^4`. -/
private theorem scheduleRows_eventually_le_mul_dPow (c : ℝ) {x : ℝ} (hx : -10000 < x) :
    ∀ᶠ M : ℝ in atTop, c ≤ M * dPow M x := by
  filter_upwards [(tendsto_rpow_atTop (y := 1 + x / 10000) (by linarith)).eventually_ge_atTop c,
    eventually_gt_atTop (0 : ℝ)] with M h hM0
  rwa [scheduleRows_mul_dPow_eq_rpow hM0]

/-- `c ≤ M^a` eventually, for `a > 0`. -/
private theorem scheduleRows_eventually_le_rpow (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, c ≤ M ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop c

/-- The times `T_l` of (25.1) [low:A:1] are nondecreasing in `l` once `R_* ≥ 1`, `C_1 Λ ≥ 0`. -/
private theorem scheduleRows_levelTime_mono {C₁ R M : ℝ} (hC : 0 ≤ C₁ * Real.log M) (hR : 1 ≤ R)
    {l m : ℕ} (h : l ≤ m) : levelTime C₁ R M l ≤ levelTime C₁ R M m := by
  unfold levelTime
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) hC

/-- The time `T_{l+1}` of (28.1) [low:M:1] is `R_*` times `T_l` for `l ≥ 1`. -/
private theorem scheduleRows_levelTime_succ (C₁ R M : ℝ) (k : ℕ) :
    levelTime C₁ R M (k + 2) = R * levelTime C₁ R M (k + 1) := by
  unfold levelTime
  have : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
  rw [this, pow_succ]
  ring

/-- The first time `T_1 = C_1 Λ` of (25.1) [low:A:1] and (28.1) [low:M:1]. -/
private theorem scheduleRows_levelTime_one (C₁ R M : ℝ) : levelTime C₁ R M 1 = C₁ * Real.log M := by
  simp [levelTime]

/-- The geometric sum `Σ_{l=1}^{n+1} T_l ≤ T_{n+1} R_*/(R_* - 1)` of the times of (28.1)
[low:M:1]. -/
private theorem scheduleRows_levelTime_sum_le {C₁ R M : ℝ} (hC : 0 ≤ C₁ * Real.log M) (hR : 1 < R)
    (n : ℕ) :
    ∑ l ∈ Finset.Icc 1 (n + 1), levelTime C₁ R M l ≤
      levelTime C₁ R M (n + 1) * (R / (R - 1)) := by
  have hR1 : 0 < R - 1 := by linarith
  induction n with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
    have h1 : 1 ≤ R / (R - 1) := by
      rw [le_div_iff₀ hR1]
      linarith
    have h2 : 0 ≤ levelTime C₁ R M 1 := by
      rw [scheduleRows_levelTime_one]
      exact hC
    nlinarith
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), scheduleRows_levelTime_succ]
    have e : levelTime C₁ R M (n + 1) * (R / (R - 1)) + R * levelTime C₁ R M (n + 1) =
        R * levelTime C₁ R M (n + 1) * (R / (R - 1)) := by
      field_simp
      ring
    linarith

/-- `c ≤ D^a` eventually, for `a > 0`. -/
private theorem scheduleRows_eventually_le_dPow (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, c ≤ dPow M a := by
  filter_upwards [scheduleRows_eventually_le_rpow c (a := a / 10000) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with M h hM0
  rwa [scheduleRows_dPow_eq hM0]

/-- If `K ≥ M/A` and `k A ≤ q M` with `q ≥ 0`, then `k ≤ q K`. -/
private theorem scheduleRows_le_mul_K {A M K k q : ℝ} (hA : 0 < A) (hq : 0 ≤ q) (hK : M / A ≤ K)
    (h : k * A ≤ q * M) : k ≤ q * K := by
  have h1 : k ≤ q * M / A := (le_div_iff₀ hA).2 h
  have h2 : q * M / A = q * (M / A) := mul_div_assoc _ _ _
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hK hq)

/-- Rows S1, S2, S9–S11, G4, G6 of Section 34.1 [trn:schedule], with `K ≥ M/(2B(1+Λ))`:
`U_h ≤ δ M D^{-.0105}`, `Σ_h r_h/K ≤ δ`, `k_h/K ≤ δ`, `k_h log 20 < ε T_h`,
`k_* log 20 + log 2 ≤ R_s^test`, `D^{.000016} U_*/k_* ≤ δ` and `T_H k_H ≥ 129 M/δ`. -/
theorem path_rows {cp ε C₁ R c₃ B δ : ℝ} (hcp : 0 < cp) (hcpε : cp * Real.log 20 < ε)
    (hC₁ : 0 < C₁) (hR : 1 < R) (hc₃ : 0 < c₃) (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ M in atTop, ∀ K : ℝ, M / (2 * B * (1 + Real.log M)) ≤ K →
      (∀ l : ℕ, 1 ≤ l → l ≤ pathH C₁ R M →
        pathU cp C₁ R M l ≤ δ * M * dPow M (-(105 / 10000)) ∧
        (pathLen cp C₁ R M l : ℝ) / K ≤ δ ∧
        pathLen cp C₁ R M l * Real.log 20 < ε * levelTime C₁ R M l) ∧
      (∑ l ∈ Finset.Icc 1 (pathH C₁ R M), pathRank cp C₁ R M l) / K ≤ δ ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ 500 →
        termLen M * Real.log 20 + Real.log 2 ≤ roundRtest c₃ C₁ R M s) ∧
      dPow M (16 / 1000000) * termU M / termLen M ≤ δ ∧
      129 * M ≤ δ * (levelTime C₁ R M (pathH C₁ R M) * pathLen cp C₁ R M (pathH C₁ R M)) := by
  have hl20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [path_schedule_eventually (cp := cp) hcp hC₁ hR hc₃,
    scheduleRows_eventually_le_dPow (cp * R / δ) (a := 2938 / 100000) (by norm_num),
    scheduleRows_eventually_poly_le_dPow (2 * B * cp * R / δ) (a := 4 / 100) (by norm_num),
    scheduleRows_eventually_poly_le_dPow (2 * B * cp * R ^ 2 / ((R - 1) * δ)) (a := 4006 / 100000)
      (by norm_num),
    scheduleRows_eventually_le_dPow ((Real.log 20 + Real.log 2) * 1000 / c₃) (a := 1002 / 100000)
      (by norm_num),
    scheduleRows_eventually_le_dPow (2 / δ) (a := 1149984 / 1000000) (by norm_num),
    scheduleRows_eventually_le_mul_dPow (1 / cp) (x := -(4 / 100)) (by norm_num),
    scheduleRows_eventually_le_mul_dPow (258 / (δ * cp)) (x := -(8 / 100)) (by norm_num),
    scheduleRows_eventually_le_mul_dPow 1 (x := -(5 / 100)) (by norm_num),
    eventually_gt_atTop (1 : ℝ)] with M hsched hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8 hM1
  obtain ⟨hH2, -, hJlo, hJhi, hS, -⟩ := hsched
  have hM0 : 0 < M := by linarith
  have hΛ : 0 < Real.log M := Real.log_pos hM1
  have hCΛ : 0 < C₁ * Real.log M := mul_pos hC₁ hΛ
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hA : 0 < 2 * B * (1 + Real.log M) := mul_pos (mul_pos two_pos hB) (by linarith)
  have hpoly1 : 1 + Real.log M ≤ (1 + Real.log M) ^ 2 := by nlinarith
  -- the top level `T = T_H`
  have hJ : pathJ C₁ R M = levelTime C₁ R M (pathH C₁ R M) * dPow M (3 / 100) := by
    unfold pathJ roundTime
    congr 2
    norm_num
  have hd3 := scheduleRows_dPow_pos hM0 (3 / 100)
  have hθ3 : M * dPow M (-(4 / 100)) * dPow M (3 / 100) = M * dPow M (-(1 / 100)) := by
    rw [mul_assoc, scheduleRows_dPow_add hM0]
    norm_num
  have hTlo : M * dPow M (-(4 / 100)) ≤ levelTime C₁ R M (pathH C₁ R M) := by
    refine le_of_mul_le_mul_right ?_ hd3
    rw [hθ3, ← hJ]
    exact hJlo
  have hThi : levelTime C₁ R M (pathH C₁ R M) ≤ R * (M * dPow M (-(4 / 100))) := by
    refine (lt_of_mul_lt_mul_right (?_ : levelTime C₁ R M (pathH C₁ R M) * dPow M (3 / 100) <
      R * (M * dPow M (-(4 / 100))) * dPow M (3 / 100)) hd3.le).le
    rw [← hJ]
    calc pathJ C₁ R M < R * M * dPow M (-(1 / 100)) := hJhi
      _ = R * (M * dPow M (-(4 / 100))) * dPow M (3 / 100) := by linear_combination (-R) * hθ3
  have hX : 0 < M * dPow M (-(4 / 100)) := mul_pos hM0 (scheduleRows_dPow_pos hM0 _)
  have hTpos : 0 < levelTime C₁ R M (pathH C₁ R M) := lt_of_lt_of_le hX hTlo
  have hlen : ∀ l : ℕ, (pathLen cp C₁ R M l : ℝ) ≤ cp * levelTime C₁ R M l := by
    intro l
    unfold pathLen
    refine Nat.floor_le (mul_nonneg hcp.le ?_)
    unfold levelTime
    exact mul_nonneg hCΛ.le (pow_nonneg hR0.le _)
  have hTl : ∀ l : ℕ, 1 ≤ l → l ≤ pathH C₁ R M →
      levelTime C₁ R M l ≤ R * (M * dPow M (-(4 / 100))) := fun l _ hl =>
    (scheduleRows_levelTime_mono hCΛ.le hR.le hl).trans hThi
  intro K hK
  have hKpos : 0 < K := lt_of_lt_of_le (div_pos hM0 hA) hK
  refine ⟨fun l hl1 hl2 => ?_, ?_, ?_, ?_, ?_⟩
  · have hTl' := hTl l hl1 hl2
    have hkl : (pathLen cp C₁ R M l : ℝ) ≤ cp * (R * (M * dPow M (-(4 / 100)))) :=
      (hlen l).trans (mul_le_mul_of_nonneg_left hTl' hcp.le)
    refine ⟨?_, ?_, ?_⟩
    · -- S1
      have hd12 := scheduleRows_dPow_pos hM0 (12 / 100000)
      unfold pathU
      calc dPow M (12 / 100000) * (pathLen cp C₁ R M l : ℝ)
          ≤ dPow M (12 / 100000) * (cp * (R * (M * dPow M (-(4 / 100))))) :=
            mul_le_mul_of_nonneg_left hkl hd12.le
        _ = cp * R * (M * dPow M (12 / 100000 + -(4 / 100))) := by
            rw [← scheduleRows_dPow_mul_mul_dPow hM0]
            ring
        _ ≤ δ * dPow M (2938 / 100000) * (M * dPow M (12 / 100000 + -(4 / 100))) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_pos hM0 (scheduleRows_dPow_pos hM0 _)).le
            rw [div_le_iff₀ hδ] at hP1
            linarith
        _ = δ * M * dPow M (-(105 / 10000)) := by
            rw [mul_assoc, scheduleRows_dPow_mul_mul_dPow hM0]
            have : δ * (M * dPow M (2938 / 100000 + (12 / 100000 + -(4 / 100)))) =
                δ * M * dPow M (2938 / 100000 + (12 / 100000 + -(4 / 100))) := by ring
            rw [this]
            norm_num
    · -- S11
      rw [div_le_iff₀ hKpos]
      refine scheduleRows_le_mul_K hA hδ.le hK ?_
      have h1 : 2 * B * cp * R * (1 + Real.log M) ≤ δ * dPow M (4 / 100) := by
        have h2 : 2 * B * cp * R / δ * (1 + Real.log M) ≤ dPow M (4 / 100) :=
          le_trans (mul_le_mul_of_nonneg_left hpoly1 (by positivity)) hP2
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h2
        linarith
      calc (pathLen cp C₁ R M l : ℝ) * (2 * B * (1 + Real.log M))
          ≤ cp * (R * (M * dPow M (-(4 / 100)))) * (2 * B * (1 + Real.log M)) :=
            mul_le_mul_of_nonneg_right hkl hA.le
        _ = (2 * B * cp * R * (1 + Real.log M)) * (M * dPow M (-(4 / 100))) := by ring
        _ ≤ (δ * dPow M (4 / 100)) * (M * dPow M (-(4 / 100))) :=
            mul_le_mul_of_nonneg_right h1 hX.le
        _ = δ * M := by
            rw [mul_assoc, scheduleRows_dPow_mul_mul_dPow hM0]
            have : dPow M (4 / 100 + -(4 / 100)) = 1 := by
              rw [add_neg_cancel, scheduleRows_dPow_zero hM0]
            rw [this]
            ring
    · -- S9
      have hTlpos : 0 < levelTime C₁ R M l := by
        unfold levelTime
        exact mul_pos hCΛ (pow_pos hR0 _)
      calc (pathLen cp C₁ R M l : ℝ) * Real.log 20
          ≤ cp * levelTime C₁ R M l * Real.log 20 :=
            mul_le_mul_of_nonneg_right (hlen l) hl20.le
        _ = (cp * Real.log 20) * levelTime C₁ R M l := by ring
        _ < ε * levelTime C₁ R M l := mul_lt_mul_of_pos_right hcpε hTlpos
  · -- S2
    have hsum := scheduleRows_levelTime_sum_le (M := M) (C₁ := C₁) (R := R) hCΛ.le hR
      (pathH C₁ R M - 1)
    rw [Nat.sub_add_cancel (by omega)] at hsum
    have hS' : (∑ l ∈ Finset.Icc 1 (pathH C₁ R M), levelTime C₁ R M l) * (R - 1) ≤
        levelTime C₁ R M (pathH C₁ R M) * R := by
      calc (∑ l ∈ Finset.Icc 1 (pathH C₁ R M), levelTime C₁ R M l) * (R - 1)
          ≤ levelTime C₁ R M (pathH C₁ R M) * (R / (R - 1)) * (R - 1) :=
            mul_le_mul_of_nonneg_right hsum hR1.le
        _ = levelTime C₁ R M (pathH C₁ R M) * R := by field_simp
    have hd6 := scheduleRows_dPow_pos hM0 (-(6 / 100000))
    have h1 : ∑ l ∈ Finset.Icc 1 (pathH C₁ R M), pathRank cp C₁ R M l ≤
        dPow M (-(6 / 100000)) * cp *
          ∑ l ∈ Finset.Icc 1 (pathH C₁ R M), levelTime C₁ R M l := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [pathRank_eq cp C₁ R hM0 l, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlen l) hd6.le
    have hQ : 2 * B * cp * R ^ 2 * (1 + Real.log M) ≤
        dPow M (4006 / 100000) * ((R - 1) * δ) := by
      have h2 : 2 * B * cp * R ^ 2 / ((R - 1) * δ) * (1 + Real.log M) ≤
          dPow M (4006 / 100000) :=
        le_trans (mul_le_mul_of_nonneg_left hpoly1 (by positivity)) hP3
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hR1 hδ)] at h2
      exact h2
    rw [div_le_iff₀ hKpos]
    refine scheduleRows_le_mul_K hA hδ.le hK ?_
    refine le_of_mul_le_mul_right ?_ hR1
    calc (∑ l ∈ Finset.Icc 1 (pathH C₁ R M), pathRank cp C₁ R M l) *
          (2 * B * (1 + Real.log M)) * (R - 1)
        ≤ (dPow M (-(6 / 100000)) * cp *
            ∑ l ∈ Finset.Icc 1 (pathH C₁ R M), levelTime C₁ R M l) *
          (2 * B * (1 + Real.log M)) * (R - 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hA.le) hR1.le
      _ = dPow M (-(6 / 100000)) * cp * (2 * B * (1 + Real.log M)) *
            ((∑ l ∈ Finset.Icc 1 (pathH C₁ R M), levelTime C₁ R M l) * (R - 1)) := by ring
      _ ≤ dPow M (-(6 / 100000)) * cp * (2 * B * (1 + Real.log M)) *
            (levelTime C₁ R M (pathH C₁ R M) * R) :=
          mul_le_mul_of_nonneg_left hS' (mul_nonneg (mul_nonneg hd6.le hcp.le) hA.le)
      _ ≤ dPow M (-(6 / 100000)) * cp * (2 * B * (1 + Real.log M)) *
            (R * (M * dPow M (-(4 / 100))) * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hThi hR0.le)
            (mul_nonneg (mul_nonneg hd6.le hcp.le) hA.le)
      _ = (2 * B * cp * R ^ 2 * (1 + Real.log M)) *
            (dPow M (-(6 / 100000)) * (M * dPow M (-(4 / 100)))) := by ring
      _ ≤ (dPow M (4006 / 100000) * ((R - 1) * δ)) *
            (dPow M (-(6 / 100000)) * (M * dPow M (-(4 / 100)))) :=
          mul_le_mul_of_nonneg_right hQ (mul_nonneg hd6.le hX.le)
      _ = (R - 1) * δ * (dPow M (4006 / 100000) *
            (dPow M (-(6 / 100000)) * (M * dPow M (-(4 / 100))))) := by ring
      _ = δ * M * (R - 1) := by
          rw [scheduleRows_dPow_mul_mul_dPow hM0, scheduleRows_dPow_mul_mul_dPow hM0]
          have : dPow M (4006 / 100000 + (-(6 / 100000) + -(4 / 100))) = 1 := by
            rw [show (4006 / 100000 + (-(6 / 100000) + -(4 / 100)) : ℝ) = 0 by norm_num,
              scheduleRows_dPow_zero hM0]
          rw [this]
          ring
  · -- S10
    intro s hs1 hs2
    have h1 := (hS s hs1 hs2).2
    have hτ : (1 : ℝ) ≤ termLen M := by
      unfold termLen
      exact_mod_cast (Nat.one_le_floor_iff _).2 hP8
    have hc : Real.log 20 + Real.log 2 ≤ c₃ / 1000 * dPow M (1002 / 100000) := by
      rw [div_le_iff₀ hc₃] at hP4
      linarith
    calc (termLen M : ℝ) * Real.log 20 + Real.log 2
        ≤ (termLen M : ℝ) * (Real.log 20 + Real.log 2) := by nlinarith
      _ ≤ (termLen M : ℝ) * (c₃ / 1000 * dPow M (1002 / 100000)) :=
          mul_le_mul_of_nonneg_left hc (by linarith)
      _ = c₃ / 1000 * dPow M (1002 / 100000) * termLen M := by ring
      _ ≤ roundRtest c₃ C₁ R M s := h1
  · -- G4
    have hhalf : M * dPow M (-(5 / 100)) / 2 ≤ (termLen M : ℝ) := scheduleRows_half_le_floor hP8
    have hτpos : 0 < (termLen M : ℝ) := by linarith
    rw [div_le_iff₀ hτpos]
    unfold termU
    have hmain : dPow M (16 / 1000000) * (M * dPow M (-(12 / 10))) =
        M * dPow M (-(5 / 100)) * dPow M (-(1149984 / 1000000)) := by
      rw [scheduleRows_dPow_mul_mul_dPow hM0, mul_assoc, scheduleRows_dPow_add hM0]
      norm_num
    have hD5 : dPow M (-(1149984 / 1000000)) ≤ δ / 2 := by
      rw [div_le_iff₀ hδ] at hP5
      have e := scheduleRows_dPow_mul_neg hM0 (1149984 / 1000000)
      have h1 := mul_le_mul_of_nonneg_left hP5 (scheduleRows_dPow_pos hM0 (-(1149984 / 1000000))).le
      have h2 : dPow M (-(1149984 / 1000000)) * (dPow M (1149984 / 1000000) * δ) = δ := by
        rw [← mul_assoc, mul_comm (dPow M (-(1149984 / 1000000))), e, one_mul]
      linarith
    rw [hmain]
    calc M * dPow M (-(5 / 100)) * dPow M (-(1149984 / 1000000))
        ≤ M * dPow M (-(5 / 100)) * (δ / 2) :=
          mul_le_mul_of_nonneg_left hD5 (mul_pos hM0 (scheduleRows_dPow_pos hM0 _)).le
      _ = δ * (M * dPow M (-(5 / 100)) / 2) := by ring
      _ ≤ δ * (termLen M : ℝ) := mul_le_mul_of_nonneg_left hhalf hδ.le
  · -- G6
    have hcpT : 1 ≤ cp * levelTime C₁ R M (pathH C₁ R M) := by
      have h1 : 1 / cp ≤ levelTime C₁ R M (pathH C₁ R M) := hP6.trans hTlo
      rw [div_le_iff₀ hcp] at h1
      linarith
    have hk : cp * levelTime C₁ R M (pathH C₁ R M) / 2 ≤
        (pathLen cp C₁ R M (pathH C₁ R M) : ℝ) := scheduleRows_half_le_floor hcpT
    have hX2 : 258 ≤ δ * cp * (M * dPow M (-(8 / 100))) := by
      rw [div_le_iff₀ (mul_pos hδ hcp)] at hP7
      linarith
    have hXX : (M * dPow M (-(4 / 100))) * (M * dPow M (-(4 / 100))) =
        M * (M * dPow M (-(8 / 100))) := by
      calc (M * dPow M (-(4 / 100))) * (M * dPow M (-(4 / 100)))
          = M * M * (dPow M (-(4 / 100)) * dPow M (-(4 / 100))) := by ring
        _ = M * (M * dPow M (-(8 / 100))) := by
          rw [scheduleRows_dPow_add hM0, mul_assoc]
          norm_num
    have hTT := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hX.le hTlo)
      (mul_pos hδ hcp).le
    calc 129 * M = 258 / 2 * M := by ring
      _ ≤ (δ * cp * (M * dPow M (-(8 / 100)))) / 2 * M :=
          mul_le_mul_of_nonneg_right (by linarith) hM0.le
      _ = δ * cp * ((M * dPow M (-(4 / 100))) * (M * dPow M (-(4 / 100)))) / 2 := by
          rw [hXX]
          ring
      _ ≤ δ * cp * (levelTime C₁ R M (pathH C₁ R M) *
            levelTime C₁ R M (pathH C₁ R M)) / 2 := by linarith
      _ = δ * (levelTime C₁ R M (pathH C₁ R M) *
            (cp * levelTime C₁ R M (pathH C₁ R M) / 2)) := by ring
      _ ≤ δ * (levelTime C₁ R M (pathH C₁ R M) *
            (pathLen cp C₁ R M (pathH C₁ R M) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hTpos.le) hδ.le

end Anderson2D.Sharp
