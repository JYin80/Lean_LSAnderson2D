module

public import Anderson2D.Trans.Scale
public import Anderson2D.Sharp.ScheduleRows

/-!
# The rows of the rounds

The scalar inequalities of §§34.3–34.5, uniform in the rounds, the premises of the transfer of
§30.3 and the sum of the charges.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid
open Anderson2D.Sharp Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Free
open Anderson2D.Inner
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### Powers of `D` -/

/-- `c (1 + log M)^n ≤ D^a` eventually, for `a > 0`. -/
private theorem trnRows_log_le (c : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M in atTop, c * (1 + Real.log M) ^ n ≤ dPow M a := by
  have hb : 0 < a / 10000 := by positivity
  have hQ : (0 : ℝ) < |c| * 2 ^ n + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (n : ℝ) hb).bound (one_div_pos.2 hQ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (0 : ℝ)]
    with M hM hΛ hM0
  have hΛ0 : 0 ≤ Real.log M := by linarith
  have hP : 0 ≤ M ^ (a / 10000) := Real.rpow_nonneg hM0.le _
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hΛ0 n), Real.norm_of_nonneg hP, one_div,
    inv_mul_eq_div, le_div_iff₀ hQ] at hM
  have h1 : (1 + Real.log M) ^ n ≤ 2 ^ n * Real.log M ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have h2 : dPow M a = M ^ (a / 10000) := by
    unfold dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    congr 1
    ring
  rw [h2]
  calc c * (1 + Real.log M) ^ n ≤ |c| * (2 ^ n * Real.log M ^ n) :=
        mul_le_mul (le_abs_self c) h1 (by positivity) (abs_nonneg c)
    _ = Real.log M ^ n * (|c| * 2 ^ n) := by ring
    _ ≤ Real.log M ^ n * (|c| * 2 ^ n + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hΛ0 n)
    _ ≤ M ^ (a / 10000) := hM

/-- `D^x ≥ 0` for `M ≥ 0`. -/
private theorem trnRows_dPow_nonneg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ dPow M x :=
  Real.rpow_nonneg (Real.rpow_nonneg hM _) _

/-! ### The rows -/

/-- The rows of §§34.3–34.5 at the round `s`, uniformly in `1 ≤ s ≤ 500`. -/
theorem trn_rows {C₁ Rs c₃ d₁ B δ : ℝ} (hC₁ : 1 < C₁) (hRs : 1 < Rs) (hc : 0 < c₃) (hd : 0 < d₁)
    (hB : 1 ≤ B) (hδ : 0 < δ) : ∀ᶠ M in atTop, ∀ K p : ℝ, TrnRange B M K p →
    ∀ s : ℕ, 1 ≤ s → s ≤ 500 →
      let Λ := Real.log M
      let T := roundTime C₁ Rs M s
      let a := roundA M s
      let R := roundRtest c₃ C₁ Rs M s
      let k₀ : ℝ := trnK0 d₁ M
      0 < T ∧ 0 < a ∧ a ≤ δ ∧ 1 ≤ δ * (a ^ 2 * T) ∧ 1 ≤ δ * (a * √K) ∧ Λ ≤ δ * (a * T) ∧
      roundTime C₁ Rs M (s - 1) ≤ δ * T ∧ T ≤ lastTime M ∧
      logT B c₃ C₁ Rs M K s * Λ ≤ δ * R ∧
      B * (levelTime C₁ Rs M (pathH C₁ Rs M) + Λ + √T + T * √(termLen M / K)) * Λ ≤ δ * R ∧
      B * (trnH M + 1) * Λ ≤ δ * (k₀ * R) ∧ B * (p + Λ + termLen M) ≤ δ * (k₀ * R) ∧
      B * (Λ + termLen M) ≤ δ * K ∧ B * p ≤ δ * R ^ 2 ∧
      termLen M * Real.log 20 + Real.log 2 ≤ R ∧
      B * (M * dPow M (-(12 / 10) + 16 / 1000000) + 1) ≤ δ * k₀ ∧ k₀ ≤ K ∧
      B * mPrev M s * a ≤ δ := by
  have hB0 : 0 < B := by linarith only [hB]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = δ * c₃ / 4000 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = δ * d₁ * c₃ / 8000 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  filter_upwards [path_schedule_eventually (cp := 1) (C₁ := C₁) (R := Rs) (c₃ := c₃) one_pos
      (by linarith only [hC₁]) hRs hc,
    eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    trnRows_log_le (1 / δ) 0 (a := 4 / 100000) (by norm_num),
    trnRows_log_le (1 / δ) 0 (a := 999995 / 100) (by norm_num),
    trnRows_log_le (B / δ ^ 2) 1 (a := 999996 / 100) (by norm_num),
    trnRows_log_le (1 / δ) 1 (a := 999996 / 100) (by norm_num),
    trnRows_log_le (1 / δ) 0 (a := 6 / 100000) (by norm_num),
    trnRows_log_le Rs 0 (a := 99 / 10000) (by norm_num),
    trnRows_log_le (B / κ) 2 (a := 999996 / 100) (by norm_num),
    trnRows_log_le (B * (1 + c₃) / κ) 1 (a := 2 / 100000) (by norm_num),
    trnRows_log_le (B ^ 2 / κ ^ 2) 2 (a := 999995 / 100) (by norm_num),
    trnRows_log_le (B ^ 3 / κ ^ 2) 3 (a := 999996 / 100) (by norm_num),
    trnRows_log_le (B / κ) 1 (a := 2 / 100000) (by norm_num),
    trnRows_log_le (B ^ 3 / κ ^ 2) 3 (a := 1 / 100) (by norm_num),
    trnRows_log_le (2 * B / μ) 1 (a := 21 / 100) (by norm_num),
    trnRows_log_le (B * (B + 2) / μ) 0 (a := 999991 / 100) (by norm_num),
    trnRows_log_le 1 1 (a := 999995 / 100) (by norm_num),
    trnRows_log_le (2 * B ^ 2 / δ) 1 (a := 5 / 100) (by norm_num),
    trnRows_log_le (B ^ 2 / (δ * (c₃ / 1000) ^ 2)) 0 (a := 999992 / 100) (by norm_num),
    trnRows_log_le ((Real.log 20 + Real.log 2) * 1000 / c₃) 0 (a := 1002 / 100000) (by norm_num),
    trnRows_log_le (16 * B / (δ * d₁)) 0 (a := 1149984 / 1000000) (by norm_num),
    trnRows_log_le (d₁ * B) 1 (a := 5 / 100) (by norm_num),
    trnRows_log_le (B / δ) 2 (a := 2 / 100000) (by norm_num),
    trnRows_log_le (8 / d₁) 0 (a := 999995 / 100) (by norm_num)]
    with M hsch hM1 hΛ E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20
      E21 E22
  intro K p hr s h1 h5
  dsimp only
  obtain ⟨-, hK1, -, -, hp⟩ := hr
  -- the base `D` and its powers
  have hM0 : 0 < M := by linarith only [hM1]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Transmission.transD M := ⟨_, rfl⟩
  have hdP : ∀ x : ℝ, dPow M x = D ^ x := fun x => by rw [hD]; rfl
  have hD1 : 1 ≤ D := by rw [hD]; exact Real.one_le_rpow hM1.le (by norm_num)
  have hD0 : 0 < D := by linarith only [hD1]
  have hMD : M = D ^ (10000 : ℝ) := by
    rw [hD, Transmission.transD, ← Real.rpow_mul hM0.le]; norm_num
  have hadd : ∀ x y : ℝ, D ^ x * D ^ y = D ^ (x + y) := fun x y => (Real.rpow_add hD0 x y).symm
  have hmono : ∀ {x y : ℝ}, x ≤ y → D ^ x ≤ D ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hD1 h
  have hpos : ∀ x : ℝ, 0 < D ^ x := fun x => Real.rpow_pos_of_pos hD0 x
  have hMx : ∀ x : ℝ, M * D ^ x = D ^ (10000 + x) := fun x => by rw [← hadd, ← hMD]
  have hinv : ∀ {c e : ℝ}, 0 < c → 1 / c ≤ D ^ e → D ^ (-e) ≤ c := fun hc' h => by
    rw [Real.rpow_neg hD0.le]
    exact inv_le_of_inv_le₀ hc' (by rwa [one_div] at h)
  have hclear : ∀ {c q y z : ℝ}, 0 < q → c / q * y ≤ z → c * y ≤ q * z := fun hq h => by
    rwa [div_mul_eq_mul_div, div_le_iff₀' hq] at h
  simp only [hdP, pow_zero, pow_one, mul_one] at E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15
  simp only [hdP, pow_zero, pow_one, mul_one] at E16 E17 E18 E19 E20 E21 E22
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = Real.log M := ⟨_, rfl⟩
  rw [← hΛd] at hΛ hK1 E3 E4 E7 E8 E9 E10 E11 E12 E13 E15 E16 E20 E21 ⊢
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hΛ1 : Λ ≤ 1 + Λ := le_add_of_nonneg_left zero_le_one
  have hΛM : Λ ≤ D ^ (10000 : ℝ) := by
    rw [← hMD, hΛd]; exact Real.log_le_self hM0.le
  -- the trial mass
  have hKlo : D ^ (10000 : ℝ) ≤ B * K * Λ := by
    rw [← hMD]; exact (div_le_iff₀ hΛ0).1 hK1
  have hK0 : 0 < K := by
    have : 0 < B * K * Λ := (hpos _).trans_le hKlo
    exact pos_of_mul_pos_right (pos_of_mul_pos_left this hΛ0.le) hB0.le
  have hBΛ : 0 < B * Λ := mul_pos hB0 hΛ0
  have hKuse : ∀ {y z : ℝ}, 0 ≤ z → y * (B * Λ) ≤ z * D ^ (10000 : ℝ) → y ≤ z * K := by
    intro y z hz h
    refine le_of_mul_le_mul_right (h.trans ?_) hBΛ
    exact (mul_le_mul_of_nonneg_left hKlo hz).trans_eq (by ring)
  have hpM : p ≤ B * D ^ (10000 : ℝ) := by rw [← hMD]; exact hp
  -- the last ordinary time `X = T_H`
  obtain ⟨-, -, hJlo, hJhi, hS, -⟩ := hsch
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = levelTime C₁ Rs M (pathH C₁ Rs M) := ⟨_, rfl⟩
  have hJ : pathJ C₁ Rs M = X * D ^ (3 / 100 : ℝ) := by
    unfold pathJ roundTime
    rw [hdP, ← hX]
    norm_num
  have e3 : M * dPow M (-(1 / 100)) = D ^ (999996 / 100 : ℝ) * D ^ (3 / 100 : ℝ) := by
    rw [hdP, hMx, hadd]; norm_num
  have hXlo : D ^ (999996 / 100 : ℝ) ≤ X := by
    refine le_of_mul_le_mul_right ?_ (hpos (3 / 100))
    rw [← e3, ← hJ]
    exact hJlo
  have hXhi : X ≤ Rs * D ^ (999996 / 100 : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (hpos (3 / 100))
    rw [← hJ]
    refine hJhi.le.trans_eq ?_
    rw [mul_assoc, e3, mul_assoc]
  have hX0 : 0 < X := (hpos _).trans_le hXlo
  -- the round: `W = D^{.00002 s}`
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h1
  have hs5 : (s : ℝ) ≤ 500 := by exact_mod_cast h5
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = D ^ (2 / 100000 * (s : ℝ)) := ⟨_, rfl⟩
  have hW0 : 0 < W := hW ▸ hpos _
  have hWlo : D ^ (2 / 100000 : ℝ) ≤ W := hW ▸ hmono (by linarith only [hs1])
  have hWhi : W ≤ D ^ (1 / 100 : ℝ) := hW ▸ hmono (by linarith only [hs5])
  have hW1 : 1 ≤ W := (Real.one_le_rpow hD1 (by norm_num)).trans hWlo
  have hW4 : W ^ 4 ≤ D ^ (4 / 100 : ℝ) := by
    refine (pow_le_pow_left₀ hW0.le hWhi 4).trans_eq ?_
    rw [← Real.rpow_mul_natCast hD0.le]
    norm_num
  have hW3 : D ^ (6 / 100000 * (s : ℝ)) = W ^ 3 := by
    rw [hW, ← Real.rpow_mul_natCast hD0.le]
    congr 1
    push_cast
    ring
  have hT : roundTime C₁ Rs M s = X * W ^ 3 := by
    unfold roundTime
    rw [hdP, ← hX, hW3]
  have hA : roundA M s = (W ^ 2)⁻¹ := by
    unfold roundA
    rw [hdP, Real.rpow_neg hD0.le, hW, ← Real.rpow_mul_natCast hD0.le]
    congr 2
    push_cast
    ring
  have hR : roundRtest c₃ C₁ Rs M s = c₃ / 1000 * (X * W) := by
    unfold roundRtest
    rw [hA, hT]
    field_simp
  have hXW : X ≤ X * W := le_mul_of_one_le_right hX0.le hW1
  have hXWlo : D ^ (999996 / 100 : ℝ) ≤ X * W := hXlo.trans hXW
  have hT0 : 0 < X * W ^ 3 := by positivity
  -- the terminal length and the order `k₀`
  have hkkhi : (termLen M : ℝ) ≤ D ^ (999995 / 100 : ℝ) := by
    have e : M * dPow M (-(5 / 100)) = D ^ (999995 / 100 : ℝ) := by
      rw [hdP, hMx]; norm_num
    unfold termLen
    rw [e]
    exact Nat.floor_le (hpos _).le
  have hkk1 : (1 : ℝ) ≤ termLen M := by
    have e : M * dPow M (-(5 / 100)) = D ^ (999995 / 100 : ℝ) := by
      rw [hdP, hMx]; norm_num
    unfold termLen
    rw [e]
    exact_mod_cast (Nat.one_le_floor_iff _).2 (Real.one_le_rpow hD1 (by norm_num))
  have hkklo : D ^ (999995 / 100 : ℝ) / 2 ≤ (termLen M : ℝ) := by
    have e : M * dPow M (-(5 / 100)) = D ^ (999995 / 100 : ℝ) := by
      rw [hdP, hMx]; norm_num
    have h := Nat.lt_floor_add_one (D ^ (999995 / 100 : ℝ))
    have h' : (termLen M : ℝ) = ⌊D ^ (999995 / 100 : ℝ)⌋₊ := by
      unfold termLen
      rw [e]
    linarith only [h, h', hkk1]
  have hk0hi : (trnK0 d₁ M : ℝ) ≤ d₁ * termLen M / 2 := by
    unfold trnK0
    exact Nat.floor_le (by positivity)
  have hk0lo : d₁ * D ^ (999995 / 100 : ℝ) / 8 ≤ (trnK0 d₁ M : ℝ) := by
    have h := Nat.lt_floor_add_one (d₁ * (termLen M : ℝ) / 2)
    have h' : (trnK0 d₁ M : ℝ) = ⌊d₁ * (termLen M : ℝ) / 2⌋₊ := rfl
    have h4 : 8 ≤ d₁ * D ^ (999995 / 100 : ℝ) := by
      rwa [div_le_iff₀' hd] at E22
    have h6 := mul_le_mul_of_nonneg_left hkklo hd.le
    linarith only [h, h', h4, h6]
  have hk0R : μ * D ^ (1999991 / 100 : ℝ) ≤
      δ * ((trnK0 d₁ M : ℝ) * (c₃ / 1000 * (X * W))) := by
    have h : d₁ * D ^ (999995 / 100 : ℝ) / 8 * (c₃ / 1000 * D ^ (999996 / 100 : ℝ)) ≤
        (trnK0 d₁ M : ℝ) * (c₃ / 1000 * (X * W)) :=
      mul_le_mul hk0lo (mul_le_mul_of_nonneg_left hXWlo (by positivity))
        (mul_nonneg (by positivity) (hpos _).le) (Nat.cast_nonneg _)
    have e : D ^ (999995 / 100 : ℝ) * D ^ (999996 / 100 : ℝ) = D ^ (1999991 / 100 : ℝ) := by
      rw [hadd]; norm_num
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hδ.le)
    rw [hμ, ← e]
    ring
  -- the terms of the entries and of the floor
  have hδR : δ * (c₃ / 1000 * (X * W)) = 4 * (κ * (X * W)) := by rw [hκ]; ring
  have t1 : B * (1 + Λ) * Λ ≤ κ * (X * W) := by
    have h : B * (1 + Λ) ^ 2 ≤ κ * D ^ (999996 / 100 : ℝ) := hclear hκ0 E7
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hXWlo hκ0.le))
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hΛ1 (by positivity)
  have t3 : B * √(X * W ^ 3) * Λ ≤ κ * (X * W) := by
    have h : B ^ 2 * (1 + Λ) ^ 2 ≤ κ ^ 2 * D ^ (999995 / 100 : ℝ) := hclear (by positivity) E9
    have h' : B ^ 2 * Λ ^ 2 * W ≤ κ ^ 2 * X := by
      have h2 : B ^ 2 * Λ ^ 2 ≤ κ ^ 2 * D ^ (999995 / 100 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0.le hΛ1 2)
          (sq_nonneg B)) h
      refine (mul_le_mul h2 hWhi hW0.le (mul_nonneg (sq_nonneg _) (hpos _).le)).trans ?_
      rw [mul_assoc, hadd]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hXlo) (sq_nonneg _)
      norm_num
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hT0.le]
    calc B ^ 2 * (X * W ^ 3) * Λ ^ 2 = (B ^ 2 * Λ ^ 2 * W) * (X * W ^ 2) := by ring
      _ ≤ (κ ^ 2 * X) * (X * W ^ 2) := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = (κ * (X * W)) ^ 2 := by ring
  -- the third powers of `BΛ`
  have hΛ3 : ∀ e : ℝ, B ^ 3 / κ ^ 2 * (1 + Λ) ^ 3 ≤ D ^ e → B ^ 3 * Λ ^ 3 ≤ κ ^ 2 * D ^ e :=
    fun e h => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0.le hΛ1 3)
      (by positivity)) (hclear (by positivity) h)
  have t4 : B * (X * W ^ 3 / √K) * Λ ≤ κ * (X * W) := by
    have h : (B * W ^ 2 * Λ) ^ 2 ≤ κ ^ 2 * K := by
      refine hKuse (sq_nonneg _) ?_
      have e : (B * W ^ 2 * Λ) ^ 2 * (B * Λ) = (B ^ 3 * Λ ^ 3) * W ^ 4 := by ring
      have e' : κ ^ 2 * D ^ (10000 : ℝ) =
          κ ^ 2 * D ^ (999996 / 100 : ℝ) * D ^ (4 / 100 : ℝ) := by
        rw [mul_assoc, hadd]; norm_num
      rw [e, e']
      exact mul_le_mul (hΛ3 _ E10) hW4 (by positivity) (mul_nonneg (sq_nonneg _) (hpos _).le)
    have h' : B * W ^ 2 * Λ ≤ κ * √K := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      rwa [mul_pow κ, Real.sq_sqrt hK0.le]
    have hsK : √K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
    calc B * (X * W ^ 3 / √K) * Λ = (B * W ^ 2 * Λ) * (X * W / √K) := by ring
      _ ≤ (κ * √K) * (X * W / √K) := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = κ * (X * W) := by field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `0 < t_s`
    rw [hT]; exact hT0
  · -- `0 < a_s`
    rw [hA]; positivity
  · -- `a_s ≤ δ`
    unfold roundA
    rw [hdP]
    exact (hmono (by linarith only [hs1])).trans (hinv hδ E1)
  · -- `a_s² t_s` is large
    have e : (W ^ 2)⁻¹ ^ 2 * (X * W ^ 3) = X * W⁻¹ := by field_simp
    have h : D ^ (999995 / 100 : ℝ) ≤ X * W⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hW0]
      refine (mul_le_mul_of_nonneg_left hWhi (hpos _).le).trans (le_trans (le_of_eq ?_) hXlo)
      rw [hadd]; norm_num
    rw [hA, hT, e]
    exact (div_le_iff₀' hδ).1 (E2.trans h)
  · -- `a_s √K` is large
    have h : D ^ (4 / 100 : ℝ) ≤ δ ^ 2 * K := by
      refine hKuse (sq_nonneg _) ?_
      have h1 : B * (1 + Λ) ≤ δ ^ 2 * D ^ (999996 / 100 : ℝ) := hclear (by positivity) E3
      have h2 : B * Λ ≤ δ ^ 2 * D ^ (999996 / 100 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hΛ1 hB0.le) h1
      refine (mul_le_mul_of_nonneg_left h2 (hpos _).le).trans_eq ?_
      rw [mul_left_comm, hadd]; norm_num
    rw [hA]
    refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
    have e : (δ * ((W ^ 2)⁻¹ * √K)) ^ 2 = δ ^ 2 * K / W ^ 4 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK0.le]
      field_simp
    rw [one_pow, e, le_div_iff₀ (by positivity), one_mul]
    exact hW4.trans h
  · -- `Λ ≤ δ a_s t_s`
    have e : (W ^ 2)⁻¹ * (X * W ^ 3) = X * W := by field_simp
    have h : 1 * (1 + Λ) ≤ δ * D ^ (999996 / 100 : ℝ) := hclear hδ E4
    rw [hA, hT, e]
    have h' := mul_le_mul_of_nonneg_left hXWlo hδ.le
    linarith only [h, h']
  · -- `t_{s−1} ≤ δ t_s`
    have e : roundTime C₁ Rs M (s - 1) = X * W ^ 3 * D ^ (-(6 / 100000) : ℝ) := by
      unfold roundTime
      rw [hdP, ← hX, Nat.cast_sub h1, Nat.cast_one, ← hW3, mul_assoc, hadd]
      congr 2
      ring
    rw [e, hT, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hinv hδ E5) hT0.le
  · -- `t_s ≤ T_*`
    have e : lastTime M = D ^ (999999 / 100 : ℝ) * D ^ (99 / 10000 : ℝ) := by
      unfold lastTime
      rw [hdP, hMx, hadd]
      norm_num
    have hW3' : W ^ 3 ≤ D ^ (3 / 100 : ℝ) := by
      refine (pow_le_pow_left₀ hW0.le hWhi 3).trans_eq ?_
      rw [← Real.rpow_mul_natCast hD0.le]
      norm_num
    have e' : D ^ (999996 / 100 : ℝ) * D ^ (3 / 100 : ℝ) = D ^ (999999 / 100 : ℝ) := by
      rw [hadd]; norm_num
    rw [hT, e]
    calc X * W ^ 3 ≤ (Rs * D ^ (999996 / 100 : ℝ)) * D ^ (3 / 100 : ℝ) :=
          mul_le_mul hXhi hW3' (by positivity) (mul_nonneg (by linarith only [hRs]) (hpos _).le)
      _ = D ^ (999999 / 100 : ℝ) * Rs := by rw [mul_assoc, e', mul_comm]
      _ ≤ D ^ (999999 / 100 : ℝ) * D ^ (99 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left E6 (hpos _).le
  · -- the entries
    have hst : stL c₃ C₁ Rs M s ≤ (1 + c₃) * (X * W * D ^ (-(2 / 100000) : ℝ)) := by
      unfold stL
      split_ifs with hs
      · have hs' : s = 1 := by omega
        have e : W * D ^ (-(2 / 100000) : ℝ) = 1 := by
          rw [hW, hadd, hs']; norm_num
        rw [← hX, mul_assoc X, e, mul_one]
        exact le_mul_of_one_le_left hX0.le (le_add_of_nonneg_right hc.le)
      · have e : D ^ (-(4 / 100000 * ((s : ℝ) - 1))) * D ^ (6 / 100000 * ((s : ℝ) - 1)) =
            W * D ^ (-(2 / 100000) : ℝ) := by
          rw [hW, hadd, hadd]
          congr 1
          ring
        have e' : c₃ * roundA M (s - 1) * roundTime C₁ Rs M (s - 1) =
            c₃ * (X * W * D ^ (-(2 / 100000) : ℝ)) := by
          unfold roundA roundTime
          rw [hdP, hdP, Nat.cast_sub h1, Nat.cast_one, ← hX, mul_assoc X, ← e]
          ring
        rw [e']
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : c₃ ≤ 1 + c₃)
          (mul_nonneg (mul_nonneg hX0.le hW0.le) (hpos _).le)
    have t2 : B * stL c₃ C₁ Rs M s * Λ ≤ κ * (X * W) := by
      have h : B * (1 + c₃) * (1 + Λ) ≤ κ * D ^ (2 / 100000 : ℝ) := hclear hκ0 E8
      have h' : B * (1 + c₃) * Λ ≤ κ * D ^ (2 / 100000 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hΛ1 (by positivity)) h
      have e : D ^ (2 / 100000 : ℝ) * D ^ (-(2 / 100000) : ℝ) = 1 := by
        rw [hadd, add_neg_cancel, Real.rpow_zero]
      calc B * stL c₃ C₁ Rs M s * Λ
          ≤ B * ((1 + c₃) * (X * W * D ^ (-(2 / 100000) : ℝ))) * Λ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hB0.le) hΛ0.le
        _ = (B * (1 + c₃) * Λ) * (X * W * D ^ (-(2 / 100000) : ℝ)) := by ring
        _ ≤ (κ * D ^ (2 / 100000 : ℝ)) * (X * W * D ^ (-(2 / 100000) : ℝ)) :=
            mul_le_mul_of_nonneg_right h' (mul_nonneg (mul_nonneg hX0.le hW0.le) (hpos _).le)
        _ = κ * (X * W) * (D ^ (2 / 100000 : ℝ) * D ^ (-(2 / 100000) : ℝ)) := by ring
        _ = κ * (X * W) := by rw [e, mul_one]
    unfold logT
    rw [← hΛd, hT, hR, hδR]
    linear_combination t1 + t2 + t3 + t4
  · -- the floor of the path spaces
    have u1 : B * X * Λ ≤ κ * (X * W) := by
      have h : B * (1 + Λ) ≤ κ * D ^ (2 / 100000 : ℝ) := hclear hκ0 E11
      have h' : B * Λ ≤ κ * W :=
        (mul_le_mul_of_nonneg_left hΛ1 hB0.le).trans
          (h.trans (mul_le_mul_of_nonneg_left hWlo hκ0.le))
      calc B * X * Λ = (B * Λ) * X := by ring
        _ ≤ (κ * W) * X := mul_le_mul_of_nonneg_right h' hX0.le
        _ = κ * (X * W) := by ring
    have u2 : B * Λ * Λ ≤ κ * (X * W) :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΛ1 hB0.le) hΛ0.le) t1
    have u4 : B * (X * W ^ 3 * √(termLen M / K)) * Λ ≤ κ * (X * W) := by
      have hk : (termLen M : ℝ) / K ≤ B * Λ * D ^ (-(5 / 100) : ℝ) := by
        rw [div_le_iff₀ hK0]
        refine hKuse (mul_nonneg hBΛ.le (hpos _).le) ?_
        have e : D ^ (-(5 / 100) : ℝ) * D ^ (10000 : ℝ) = D ^ (999995 / 100 : ℝ) := by
          rw [hadd]; norm_num
        rw [mul_assoc (B * Λ), e, mul_comm (B * Λ) (D ^ (999995 / 100 : ℝ))]
        exact mul_le_mul_of_nonneg_right hkkhi hBΛ.le
      have h : (B * W ^ 2 * Λ * √(termLen M / K)) ^ 2 ≤ κ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hK0.le)]
        have e : (B * W ^ 2 * Λ) ^ 2 * (B * Λ * D ^ (-(5 / 100) : ℝ)) =
            (B ^ 3 * Λ ^ 3) * W ^ 4 * D ^ (-(5 / 100) : ℝ) := by ring
        have e' : κ ^ 2 * D ^ (1 / 100 : ℝ) * D ^ (4 / 100 : ℝ) * D ^ (-(5 / 100) : ℝ) =
            κ ^ 2 := by
          rw [mul_assoc, mul_assoc, hadd, hadd]
          norm_num
        refine (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans ?_
        rw [e, ← e']
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hΛ3 _ E12) hW4 (by positivity) (mul_nonneg (sq_nonneg _) (hpos _).le))
          (hpos _).le
      have h' : B * W ^ 2 * Λ * √(termLen M / K) ≤ κ :=
        (sq_le_sq₀ (by positivity) hκ0.le).1 h
      calc B * (X * W ^ 3 * √(termLen M / K)) * Λ
          = (B * W ^ 2 * Λ * √(termLen M / K)) * (X * W) := by ring
        _ ≤ κ * (X * W) := mul_le_mul_of_nonneg_right h' (mul_nonneg hX0.le hW0.le)
    rw [← hX, hT, hR, hδR]
    linear_combination u1 + u2 + t3 + u4
  · -- the budget `𝓗`
    have eH : trnH M = D ^ (199997 / 10 : ℝ) := by
      unfold trnH
      rw [hdP, sq, mul_assoc, hMx]
      nth_rewrite 1 [hMD]
      rw [hadd]
      norm_num
    have h : 2 * B * (1 + Λ) ≤ μ * D ^ (21 / 100 : ℝ) := hclear hμ0 E13
    have h' : 2 * B * Λ ≤ μ * D ^ (21 / 100 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hΛ1 (by positivity)) h
    have hH1 : 1 ≤ D ^ (199997 / 10 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    have e : D ^ (21 / 100 : ℝ) * D ^ (199997 / 10 : ℝ) = D ^ (1999991 / 100 : ℝ) := by
      rw [hadd]; norm_num
    rw [hR, eH]
    refine le_trans ?_ hk0R
    calc B * (D ^ (199997 / 10 : ℝ) + 1) * Λ
        ≤ B * (2 * D ^ (199997 / 10 : ℝ)) * Λ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hH1]) hB0.le) hΛ0.le
      _ = (2 * B * Λ) * D ^ (199997 / 10 : ℝ) := by ring
      _ ≤ (μ * D ^ (21 / 100 : ℝ)) * D ^ (199997 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right h' (hpos _).le
      _ = μ * D ^ (1999991 / 100 : ℝ) := by rw [mul_assoc, e]
  · -- the path and net costs
    have h : B * (B + 2) ≤ μ * D ^ (999991 / 100 : ℝ) := (div_le_iff₀' hμ0).1 E14
    have hkk : (termLen M : ℝ) ≤ D ^ (10000 : ℝ) := hkkhi.trans (hmono (by norm_num))
    have e : D ^ (999991 / 100 : ℝ) * D ^ (10000 : ℝ) = D ^ (1999991 / 100 : ℝ) := by
      rw [hadd]; norm_num
    rw [hR]
    refine le_trans ?_ hk0R
    calc B * (p + Λ + termLen M)
        ≤ B * (B * D ^ (10000 : ℝ) + D ^ (10000 : ℝ) + D ^ (10000 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hpM hΛM) hkk) hB0.le
      _ = (B * (B + 2)) * D ^ (10000 : ℝ) := by ring
      _ ≤ (μ * D ^ (999991 / 100 : ℝ)) * D ^ (10000 : ℝ) :=
          mul_le_mul_of_nonneg_right h (hpos _).le
      _ = μ * D ^ (1999991 / 100 : ℝ) := by rw [mul_assoc, e]
  · -- the paths against `K`
    refine hKuse hδ.le ?_
    have hΛ5 : Λ ≤ D ^ (999995 / 100 : ℝ) := by linarith only [E15]
    have h : 2 * B ^ 2 * (1 + Λ) ≤ δ * D ^ (5 / 100 : ℝ) := hclear hδ E16
    have h' : 2 * B ^ 2 * Λ ≤ δ * D ^ (5 / 100 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hΛ1 (by positivity)) h
    have e : D ^ (5 / 100 : ℝ) * D ^ (999995 / 100 : ℝ) = D ^ (10000 : ℝ) := by
      rw [hadd]; norm_num
    calc B * (Λ + termLen M) * (B * Λ)
        ≤ B * (D ^ (999995 / 100 : ℝ) + D ^ (999995 / 100 : ℝ)) * (B * Λ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hΛ5 hkkhi) hB0.le) hBΛ.le
      _ = (2 * B ^ 2 * Λ) * D ^ (999995 / 100 : ℝ) := by ring
      _ ≤ (δ * D ^ (5 / 100 : ℝ)) * D ^ (999995 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h' (hpos _).le
      _ = δ * D ^ (10000 : ℝ) := by rw [mul_assoc, e]
  · -- the cutoffs
    have h : B ^ 2 ≤ δ * (c₃ / 1000) ^ 2 * D ^ (999992 / 100 : ℝ) :=
      (div_le_iff₀' (by positivity)).1 E17
    have e : D ^ (999992 / 100 : ℝ) * D ^ (10000 : ℝ) = (D ^ (999996 / 100 : ℝ)) ^ 2 := by
      rw [hadd, sq, hadd]; norm_num
    rw [hR]
    calc B * p ≤ B * (B * D ^ (10000 : ℝ)) := mul_le_mul_of_nonneg_left hpM hB0.le
      _ = B ^ 2 * D ^ (10000 : ℝ) := by ring
      _ ≤ (δ * (c₃ / 1000) ^ 2 * D ^ (999992 / 100 : ℝ)) * D ^ (10000 : ℝ) :=
          mul_le_mul_of_nonneg_right h (hpos _).le
      _ = δ * (c₃ / 1000 * D ^ (999996 / 100 : ℝ)) ^ 2 := by
          rw [mul_assoc _ (D ^ (999992 / 100 : ℝ)), e]; ring
      _ ≤ δ * (c₃ / 1000 * (X * W)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (hpos _).le)
            (mul_le_mul_of_nonneg_left hXWlo (by positivity)) 2) hδ.le
  · -- the path modulus
    have h := (hS s h1 h5).2
    rw [hdP] at h
    have h20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hc' : Real.log 20 + Real.log 2 ≤ c₃ / 1000 * D ^ (1002 / 100000 : ℝ) := by
      rw [div_le_iff₀ hc] at E18
      linarith only [E18]
    calc (termLen M : ℝ) * Real.log 20 + Real.log 2
        ≤ (termLen M : ℝ) * (Real.log 20 + Real.log 2) := by
          linarith only [le_mul_of_one_le_left h2 hkk1]
      _ ≤ (termLen M : ℝ) * (c₃ / 1000 * D ^ (1002 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _)
      _ = c₃ / 1000 * D ^ (1002 / 100000 : ℝ) * termLen M := by ring
      _ ≤ roundRtest c₃ C₁ Rs M s := h
  · -- the source space
    have h : 16 * B ≤ δ * d₁ * D ^ (1149984 / 1000000 : ℝ) :=
      (div_le_iff₀' (mul_pos hδ hd)).1 E19
    have e : D ^ (1149984 / 1000000 : ℝ) * D ^ (9998800016 / 1000000 : ℝ) =
        D ^ (999995 / 100 : ℝ) := by
      rw [hadd]; norm_num
    have eY : M * dPow M (-(12 / 10) + 16 / 1000000) = D ^ (9998800016 / 1000000 : ℝ) := by
      rw [hdP, hMx]; norm_num
    have hY1 : 1 ≤ D ^ (9998800016 / 1000000 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    have h' := mul_le_mul_of_nonneg_right h (hpos (9998800016 / 1000000)).le
    rw [mul_assoc (δ * d₁), e] at h'
    have h'' := mul_le_mul_of_nonneg_left hk0lo hδ.le
    have h3 := mul_le_mul_of_nonneg_left hY1 hB0.le
    rw [eY]
    linarith only [h', h'', h3]
  · -- `k₀ ≤ K`
    rw [← one_mul K]
    refine hKuse zero_le_one ?_
    have h : d₁ * B * Λ ≤ D ^ (5 / 100 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hΛ1 (by positivity)) E20
    have e : D ^ (5 / 100 : ℝ) * D ^ (999995 / 100 : ℝ) = D ^ (10000 : ℝ) := by
      rw [hadd]; norm_num
    have hk : (trnK0 d₁ M : ℝ) ≤ d₁ * D ^ (999995 / 100 : ℝ) :=
      hk0hi.trans ((div_le_self (mul_nonneg hd.le (Nat.cast_nonneg _)) one_le_two).trans
        (mul_le_mul_of_nonneg_left hkkhi hd.le))
    rw [one_mul, ← e]
    calc (trnK0 d₁ M : ℝ) * (B * Λ) ≤ (d₁ * D ^ (999995 / 100 : ℝ)) * (B * Λ) :=
          mul_le_mul_of_nonneg_right hk hBΛ.le
      _ = (d₁ * B * Λ) * D ^ (999995 / 100 : ℝ) := by ring
      _ ≤ D ^ (5 / 100 : ℝ) * D ^ (999995 / 100 : ℝ) := mul_le_mul_of_nonneg_right h (hpos _).le
  · -- the number of parts
    have h : B * (1 + Λ) ^ 2 ≤ δ * D ^ (2 / 100000 : ℝ) := hclear hδ E21
    have hm : mPrev M s * roundA M s ≤ (1 + Λ) ^ 2 * D ^ (-(2 / 100000) : ℝ) := by
      have hΛ2 : 1 ≤ (1 + Λ) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right hΛ0.le)
      have hA' : roundA M s = D ^ (-(4 / 100000 * (s : ℝ))) := hdP _
      unfold mPrev
      rw [hA', ← hΛd]
      split_ifs with hs hs'
      · have hs1' : s = 1 := by omega
        rw [hdP, mul_assoc, hadd, hs1']
        have e : (2 / 100000 : ℝ) + -(4 / 100000 * ((1 : ℕ) : ℝ)) = -(2 / 100000) := by
          norm_num
        rw [e]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΛ0.le hΛ1 2) (hpos _).le
      · have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
        rw [hdP, hadd]
        exact (hmono (by linarith only [hs2])).trans (le_mul_of_one_le_left (hpos _).le hΛ2)
      · have hs2 : (500 : ℝ) ≤ s := by exact_mod_cast (show 500 ≤ s by omega)
        rw [hdP, hadd]
        exact (hmono (by linarith only [hs2])).trans (le_mul_of_one_le_left (hpos _).le hΛ2)
    have e : D ^ (2 / 100000 : ℝ) * D ^ (-(2 / 100000) : ℝ) = 1 := by
      rw [hadd, add_neg_cancel, Real.rpow_zero]
    rw [mul_assoc]
    calc B * (mPrev M s * roundA M s)
        ≤ B * ((1 + Λ) ^ 2 * D ^ (-(2 / 100000) : ℝ)) := mul_le_mul_of_nonneg_left hm hB0.le
      _ = (B * (1 + Λ) ^ 2) * D ^ (-(2 / 100000) : ℝ) := by ring
      _ ≤ (δ * D ^ (2 / 100000 : ℝ)) * D ^ (-(2 / 100000) : ℝ) :=
          mul_le_mul_of_nonneg_right h (hpos _).le
      _ = δ := by rw [mul_assoc, e, mul_one]

/-! ### The premises of the transfer -/

/-- The scalar premises of the transfer of §30.3 at every round, from `trn_rows`: `b = c₂a_s`,
`τ_s = c₃a_s`, `α = τ_s/100`, `n = ⌊a_sK⌋`, and `m ≤ C m_prev` parts. -/
theorem trn_transfer_rows (k : ℕ) (C₀ sm m₀ c₂ c₃ Cc C₁ Rs : ℝ) (hC₁ : 1 < C₁) (hRs : 1 < Rs)
    (hC₀ : 1 ≤ C₀) (hs : 0 < sm) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₂₃ : c₃ ≤ c₂ / 200)
    (hCc : 1 ≤ Cc) : ∀ᶠ M in atTop, ∀ (K p : ℝ) (s m : ℕ), TrnRange Cc M K p → 1 ≤ s → s ≤ 500 →
      (m : ℝ) ≤ Cc * mPrev M s → (m : ℝ) ≤ M ^ 2 →
      let a := roundA M s
      let T := roundTime C₁ Rs M s
      0 < c₂ * a ∧ c₂ * a ≤ 1 / 200 ∧ 0 < c₃ * a ∧
      c₃ * a ≤ min (c₂ * a / 200) (1 / (1000 * ((k : ℝ) + 15))) ∧
      1 ≤ ⌊a * K⌋₊ ∧ m₀ ≤ K ∧ C₀ * Real.log (Real.exp 1 * K) ≤ c₃ * a / 100 * T ∧
      Real.log m ≤ c₂ * a / 8 * T ∧ (2 * m * ⌊a * K⌋₊ + 1 : ℝ) / K ≤ sm := by
  have lin : ∀ a b : ℝ, 0 < b → ∀ᶠ δ : ℝ in 𝓝[>] 0, a * δ ≤ b := fun a b hb => by
    have : Tendsto (fun δ : ℝ => a * δ) (𝓝[>] 0) (𝓝 (a * 0)) :=
      (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds hb)).mono fun _ h => h.le
  have hk15 : (0 : ℝ) < 1 / (1000 * ((k : ℝ) + 15)) := by positivity
  obtain ⟨δ, d1, d2, d3, d4, d5, d6, d7, hδ⟩ :=
    ((lin 1 1 one_pos).and ((lin 3 sm hs).and ((lin c₂ (1 / 200) (by norm_num)).and
      ((lin c₃ _ hk15).and ((lin (C₀ * (2 + Real.log Cc)) (c₃ / 100) (by positivity)).and
      ((lin 16 c₂ hc₂).and ((lin m₀ 1 one_pos).and self_mem_nhdsWithin))))))).exists
  have hδ0 : 0 < δ := hδ
  filter_upwards [trn_rows (C₁ := C₁) (Rs := Rs) (c₃ := c₃) (d₁ := 1) (B := Cc) (δ := δ) hC₁
    hRs hc₃ one_pos hCc hδ0, eventually_ge_atTop (1 : ℝ)] with M hM hM1
  intro K p s m hr h1s hs5 hm hm2
  obtain ⟨hT0, ha0, ha1, -, r4, hΛT, -, -, -, -, -, -, -, -, -, -, -, hma⟩ := hM K p hr s h1s hs5
  obtain ⟨hΛ, hK1, hK2, hp1, -⟩ := hr
  intro a T
  change 0 < T at hT0
  change 0 < a at ha0
  change a ≤ δ at ha1
  change 1 ≤ δ * (a * √K) at r4
  change Real.log M ≤ δ * (a * T) at hΛT
  change Cc * mPrev M s * a ≤ δ at hma
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hK0 : 0 < K := by
    have : 0 < Cc * K := (div_pos hM0 hΛ0).trans_le hK1
    exact pos_of_mul_pos_right this (by linarith)
  have hsq : 1 ≤ δ * √K := r4.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)) hδ0.le)
  have hsq1 : 1 ≤ √K := hsq.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith))
  have hsK : √K ≤ K := by nlinarith [Real.mul_self_sqrt hK0.le]
  have hδK : 1 ≤ δ * K := hsq.trans (mul_le_mul_of_nonneg_left hsK hδ0.le)
  have haK : 1 ≤ a * K := by
    have h1 : 1 ≤ a * √K := r4.trans (mul_le_of_le_one_left (by positivity) (by linarith))
    exact h1.trans (mul_le_mul_of_nonneg_left hsK ha0.le)
  have haT : 0 ≤ a * T := by positivity
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left ha1 hc₂.le).trans d3, by positivity,
    le_min (by nlinarith) ((mul_le_mul_of_nonneg_left ha1 hc₃.le).trans d4),
    Nat.le_floor (by exact_mod_cast haK), ?_, ?_, ?_, ?_⟩
  · rcases le_or_gt m₀ 0 with h0 | h0
    · linarith
    · have : m₀ * 1 ≤ m₀ * (δ * K) := mul_le_mul_of_nonneg_left hδK h0.le
      nlinarith
  · have hlK : Real.log K ≤ Real.log Cc + Real.log M := by
      rw [← Real.log_mul (by linarith) hM0.ne']
      exact Real.log_le_log hK0 hK2
    have hlC : 0 ≤ Real.log Cc := Real.log_nonneg hCc
    rw [Real.log_mul (Real.exp_pos 1).ne' hK0.ne', Real.log_exp]
    have h1 : 1 + Real.log K ≤ (2 + Real.log Cc) * Real.log M := by nlinarith
    calc C₀ * (1 + Real.log K) ≤ C₀ * ((2 + Real.log Cc) * (δ * (a * T))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left hΛT (by linarith)
      _ = C₀ * (2 + Real.log Cc) * δ * (a * T) := by ring
      _ ≤ c₃ / 100 * (a * T) := mul_le_mul_of_nonneg_right d5 haT
      _ = _ := by ring
  · have h1 : Real.log m ≤ 2 * Real.log M := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0]; simpa using hΛ0.le
      · calc Real.log m ≤ Real.log (M ^ 2) := Real.log_le_log (by exact_mod_cast h0) hm2
          _ = _ := by rw [Real.log_pow]; norm_num
    calc Real.log m ≤ 2 * (δ * (a * T)) := h1.trans (by linarith)
      _ ≤ c₂ / 8 * (a * T) := by nlinarith [mul_le_mul_of_nonneg_right d6 haT]
      _ = _ := by ring
  · rw [div_le_iff₀ hK0]
    have hn : (⌊a * K⌋₊ : ℝ) ≤ a * K := Nat.floor_le (by positivity)
    have h1 : (m : ℝ) * ⌊a * K⌋₊ ≤ δ * K := by
      calc (m : ℝ) * ⌊a * K⌋₊ ≤ m * (a * K) := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
        _ = m * a * K := by ring
        _ ≤ δ * K := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hm ha0.le).trans hma) hK0.le
    have h2 : 3 * δ * K ≤ sm * K := mul_le_mul_of_nonneg_right d2 hK0.le
    linarith

/-! ### The charges -/

/-- The jump charges `κ_i`: `r_h` at an ordinary return and `2m_prevd_s + 1` at a round, with the
constant `C` of (34.11) [trn:prev]. -/
def charge (C : ℝ) (pr : CenPar) (M K : ℝ) (i : ℕ) : ℝ :=
  if i ≤ lvJ pr M then pathRank (cPath pr) pr.C₁ pr.Rs M i else
    2 * (C * mPrev M (i - lvJ pr M)) * (roundA M (i - lvJ pr M) * K) + 1

/-- the sum of the charges is a small part of `K`, the premise `Σκ_i ≤ δ_jK` of the comparison. -/
theorem trn_charges (pr : CenPar) (hC₁ : 1 < pr.C₁) (hRs : 1 < pr.Rs) (hτ : 0 < pr.τ) {B C δ : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hδ : 0 < δ) : ∀ᶠ M in atTop, ∀ K p : ℝ, TrnRange B M K p →
    (∀ i, 0 ≤ charge C pr M K i) ∧
      ∑ i ∈ Finset.Icc 1 (lvJ pr M + 500), charge C pr M K i ≤ δ * K := by
  have hcp : 0 < cPath pr := by unfold cPath; positivity
  have hBC : 1 ≤ max B C := hB.trans (le_max_left _ _)
  filter_upwards [path_rows (cp := cPath pr) (ε := cPath pr * Real.log 20 + 1) (C₁ := pr.C₁)
      (R := pr.Rs) (c₃ := 1) (B := B) (δ := δ / 2) hcp (lt_add_one _) (by linarith) hRs one_pos
      (by linarith) (half_pos hδ),
    trn_rows (C₁ := pr.C₁) (Rs := pr.Rs) (c₃ := 1) (d₁ := 1) (B := max B C) (δ := δ / 4000) hC₁
      hRs one_pos one_pos hBC (by positivity),
    eventually_gt_atTop (1 : ℝ)] with M hrank hrow hM1
  intro K p hr
  have hM0 : 0 < M := by linarith
  obtain ⟨hΛ, hK1, hK2, hp1, hp2⟩ := hr
  have hΛ0 : 0 < Real.log M := by linarith
  have hK0 : 0 < K := by
    have : 0 < B * K := (div_pos hM0 hΛ0).trans_le hK1
    exact pos_of_mul_pos_right this (by linarith)
  have hr' : TrnRange (max B C) M K p :=
    ⟨hΛ, hK1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0.le),
      hK2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0.le), hp1,
      hp2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0.le)⟩
  have hm0 : ∀ s, 0 ≤ mPrev M s := fun s => by
    unfold mPrev
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (trnRows_dPow_nonneg hM0.le _)
    · exact trnRows_dPow_nonneg hM0.le _
    · exact trnRows_dPow_nonneg hM0.le _
  have ha0 : ∀ s, 0 ≤ roundA M s := fun s => trnRows_dPow_nonneg hM0.le _
  refine ⟨fun i => ?_, ?_⟩
  · unfold charge
    split_ifs
    · exact mul_nonneg (trnRows_dPow_nonneg hM0.le _)
        (mul_nonneg (trnRows_dPow_nonneg hM0.le _) (Nat.cast_nonneg _))
    · have := mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans hC)
        (hm0 (i - lvJ pr M)))) (mul_nonneg (ha0 (i - lvJ pr M)) hK0.le)
      linarith
  -- the number of rounds is paid by `K`
  have h1K : 1 ≤ δ / 4000 * K := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := hrow K p hr' 1 le_rfl (by norm_num)
    refine le_trans ?_ hk
    have h : 1 ≤ Real.log M + termLen M := le_add_of_le_of_nonneg hΛ (Nat.cast_nonneg _)
    exact one_le_mul_of_one_le_of_one_le hBC h
  have hsplit : ∑ i ∈ Finset.Icc 1 (lvJ pr M + 500), charge C pr M K i =
      (∑ i ∈ Finset.Icc 1 (lvJ pr M), charge C pr M K i) +
        ∑ i ∈ Finset.Ioc (lvJ pr M) (lvJ pr M + 500), charge C pr M K i := by
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    · refine Finset.disjoint_left.2 fun i h1 h2 => ?_
      rw [Finset.mem_Icc] at h1
      rw [Finset.mem_Ioc] at h2
      omega
  -- the ordinary returns
  have hord : ∑ i ∈ Finset.Icc 1 (lvJ pr M), charge C pr M K i ≤ δ / 2 * K := by
    have hK' : M / (2 * B * (1 + Real.log M)) ≤ K := by
      rw [div_le_iff₀ (by positivity)]
      have h := (div_le_iff₀ hΛ0).1 hK1
      have h' : B * K * Real.log M ≤ K * (2 * B * (1 + Real.log M)) := by
        have : 0 ≤ B * K * (2 + Real.log M) := mul_nonneg (mul_nonneg (by linarith) hK0.le)
          (by linarith)
        linarith
      exact h.trans h'
    have h := (hrank K hK').2.1
    rw [div_le_iff₀ hK0] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h
    rw [Finset.mem_Icc] at hi
    unfold charge
    simp only [hi.2, ↓reduceIte]
  -- the rounds
  have hrounds : ∑ i ∈ Finset.Ioc (lvJ pr M) (lvJ pr M + 500), charge C pr M K i ≤ δ / 2 * K := by
    have hterm : ∀ i ∈ Finset.Ioc (lvJ pr M) (lvJ pr M + 500),
        charge C pr M K i ≤ 2 * (δ / 4000) * K + 1 := by
      intro i hi
      rw [Finset.mem_Ioc] at hi
      have hi' : ¬ i ≤ lvJ pr M := by omega
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hma⟩ :=
        hrow K p hr' (i - lvJ pr M) (by omega) (by omega)
      have h : C * mPrev M (i - lvJ pr M) * roundA M (i - lvJ pr M) ≤ δ / 4000 :=
        le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right B C) (hm0 _)) (ha0 _)) hma
      have h' := mul_le_mul_of_nonneg_right h hK0.le
      unfold charge
      simp only [hi', ↓reduceIte]
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
    push_cast
    have : 0 ≤ δ * K := mul_nonneg hδ.le hK0.le
    linarith
  rw [hsplit]
  linarith

end Anderson2D.Trans
