module

public import Anderson2D.Inner.Scale
public import Anderson2D.Sharp.ScheduleRows

/-!
# The rows of the last return

(33.8) [inner:terminal] and the scales of §§33.5 and 33.6.
-/

@[expose] public section

open Filter Topology
open Anderson2D Anderson2D.Sharp

noncomputable section

namespace Anderson2D.Inner

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem rows_dPow_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `D^x > 0` for `M > 0`. -/
private theorem rows_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x := by
  rw [rows_dPow_eq hM.le]
  exact Real.rpow_pos_of_pos hM _

/-- `D^x D^y = D^{x+y}` for `M > 0`. -/
private theorem rows_dPow_add {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * dPow M y = dPow M (x + y) := by
  rw [rows_dPow_eq hM.le, rows_dPow_eq hM.le, rows_dPow_eq hM.le, ← Real.rpow_add hM]
  congr 1
  ring

/-- `D^x` is nondecreasing in `x` for `M ≥ 1`. -/
private theorem rows_dPow_mono {M : ℝ} (hM : 1 ≤ M) {x y : ℝ} (h : x ≤ y) :
    dPow M x ≤ dPow M y := by
  have hM0 : 0 ≤ M := by linarith
  rw [rows_dPow_eq hM0, rows_dPow_eq hM0]
  exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)

/-- `D^0 = 1` for `M > 0`. -/
private theorem rows_dPow_zero {M : ℝ} (hM : 0 < M) : dPow M 0 = 1 := by
  rw [rows_dPow_eq hM.le]
  simp

/-- `M D^x = D^{10^4 + x}` for `M > 0`. -/
private theorem rows_mul_dPow {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M * dPow M x = dPow M (10000 + x) := by
  have h : dPow M 10000 = M := by
    rw [rows_dPow_eq hM.le, div_self (by norm_num), Real.rpow_one]
  rw [← rows_dPow_add hM, h]

/-- `c log² M ≤ D^a` eventually, for `a > 0`; hence also `c log M` and `c`, for `c ≥ 0`. -/
private theorem rows_log_le {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    ∀ᶠ M in atTop, c ≤ dPow M a ∧ c * Real.log M ≤ dPow M a ∧
      c * Real.log M ^ 2 ≤ dPow M a := by
  have hr : 0 < a / 10000 / 2 := by positivity
  have hK : (0 : ℝ) < c + 1 := by linarith
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with M hM h1 hΛ
  have hM0 : 0 < M := by linarith
  have hP : 0 ≤ M ^ (a / 10000 / 2) := Real.rpow_nonneg hM0.le _
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hP, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  have hsq : dPow M a = M ^ (a / 10000 / 2) * M ^ (a / 10000 / 2) := by
    rw [rows_dPow_eq hM0.le, ← Real.rpow_add hM0]
    congr 1
    ring
  have h3 : c * Real.log M ^ 2 ≤ dPow M a := by
    rw [hsq]
    have h4 := mul_le_mul hM hM (mul_nonneg (by linarith) hK.le) hP
    have h5 : c ≤ (c + 1) * (c + 1) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (Real.log M))
    linarith
  have h7 : c * Real.log M ≤ c * Real.log M ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hΛ two_ne_zero) hc
  have h8 : c ≤ c * Real.log M := le_mul_of_one_le_right hc hΛ
  exact ⟨h8.trans (h7.trans h3), h7.trans h3, h3⟩

/-- A constant with `c/δ ≤ D^g` is absorbed by raising the exponent of `D` by `g`. -/
private theorem rows_gain {M c δ x y g : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) (h : c / δ ≤ dPow M g)
    (hxy : x + g ≤ y) : c * dPow M x ≤ δ * dPow M y := by
  have hM0 : 0 < M := by linarith
  have h1 : c ≤ δ * dPow M g := by
    rw [div_le_iff₀ hδ] at h
    linarith
  calc c * dPow M x ≤ δ * dPow M g * dPow M x :=
        mul_le_mul_of_nonneg_right h1 (rows_dPow_pos hM0 x).le
    _ = δ * dPow M (g + x) := by rw [mul_assoc, rows_dPow_add hM0]
    _ ≤ δ * dPow M y := mul_le_mul_of_nonneg_left (rows_dPow_mono hM (by linarith)) hδ.le

/-- The sizes of the schedule of (25.1) [low:A:1] at the last return: `T_J ≍ M D^{-.00136}`,
`n_* ≤ 2 M D^{-.00155}`, `h_0 ≤ Λ D^{.00135}`, `k_* ≤ M D^{-.0002}` and
`M D^{-.0002}/(2·10^4) ≤ k_0 ≤ M D^{-.0002}/10^4`. -/
private theorem rows_sizes {C₁ Rs : ℝ} (hC₁ : 0 < C₁) (hRs : 1 < Rs) :
    ∀ᶠ M in atTop,
      M * dPow M (-(136 / 100000)) ≤ levelTime C₁ Rs M (cenJ C₁ Rs M) ∧
      levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ Rs * (M * dPow M (-(136 / 100000))) ∧
      (lastCount M : ℝ) ≤ 2 * (M * dPow M (-(155 / 100000))) ∧
      (listStep M : ℝ) ≤ dPow M (135 / 100000) * Real.log M ∧
      (lastLen M : ℝ) ≤ M * dPow M (-(2 / 10000)) ∧
      M * dPow M (-(2 / 10000)) / 20000 ≤ (lastLen0 M : ℝ) ∧
      (lastLen0 M : ℝ) ≤ M * dPow M (-(2 / 10000)) / 10000 := by
  filter_upwards [cen_schedule_eventually one_pos hC₁ hRs, eventually_gt_atTop (1 : ℝ),
    rows_log_le (c := 20000) (a := 9999) (by norm_num) (by norm_num)]
    with M hs hM1 hbig
  obtain ⟨-, -, -, hlo, hup, -, -, -, -, hn⟩ := hs
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM1.le
  have hT : 0 < lastTime M := mul_pos hM0 (rows_dPow_pos hM0 _)
  have hTJ : dPow M (-(126 / 100000)) * lastTime M = M * dPow M (-(136 / 100000)) := by
    unfold lastTime
    rw [mul_left_comm, rows_dPow_add hM0]
    norm_num
  rw [le_div_iff₀ hT, hTJ] at hlo
  rw [div_lt_iff₀ hT, mul_assoc, hTJ] at hup
  -- the block length `H`
  have hH1 : 1 ≤ dPow M (135 / 100000) := by
    have h := rows_dPow_mono hM1.le (x := 0) (y := 135 / 100000) (by norm_num)
    rwa [rows_dPow_zero hM0] at h
  have hHge : (1 : ℝ) ≤ (listBlock M : ℝ) := by
    unfold listBlock
    exact_mod_cast (Nat.one_le_floor_iff _).2 hH1
  have hHle : (listBlock M : ℝ) ≤ dPow M (135 / 100000) := by
    unfold listBlock
    exact Nat.floor_le (by linarith)
  have hstep : (listStep M : ℝ) ≤ dPow M (135 / 100000) * Real.log M := by
    unfold listStep
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hΛ)).trans
      (mul_le_mul_of_nonneg_right hHle hΛ)
  -- `k_* = n_* H` lies in `(X - H, X]` with `X = M D^{-.0002}`
  have hX : 0 ≤ M * dPow M (-(2 / 10000)) := mul_nonneg hM0.le (rows_dPow_pos hM0 _).le
  have hHpos : (0 : ℝ) < (listBlock M : ℝ) := by linarith
  have hklen : (lastLen M : ℝ) = (lastCount M : ℝ) * (listBlock M : ℝ) := by
    unfold lastLen
    push_cast
    ring
  have hkup : (lastLen M : ℝ) ≤ M * dPow M (-(2 / 10000)) := by
    rw [hklen, ← le_div_iff₀ hHpos]
    unfold lastCount
    exact Nat.floor_le (div_nonneg hX hHpos.le)
  have hklo : M * dPow M (-(2 / 10000)) - (listBlock M : ℝ) ≤ (lastLen M : ℝ) := by
    have h : M * dPow M (-(2 / 10000)) / (listBlock M : ℝ) < (lastCount M : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hHpos, add_mul, one_mul, ← hklen] at h
    linarith
  have hHX : 20000 * dPow M (135 / 100000) ≤ M * dPow M (-(2 / 10000)) := by
    rw [rows_mul_dPow hM0]
    have h := rows_gain (c := 20000) (δ := 1) (x := 135 / 100000)
      (y := 10000 + -(2 / 10000)) (g := 9999) hM1.le one_pos (by rw [div_one]; exact hbig.1)
      (by norm_num)
    rwa [one_mul] at h
  have hdiv : lastLen0 M * 10000 ≤ lastLen M ∧ lastLen M ≤ lastLen0 M * 10000 + 9999 := by
    unfold lastLen0
    omega
  have h0up : (lastLen0 M : ℝ) * 10000 ≤ (lastLen M : ℝ) := by exact_mod_cast hdiv.1
  have h0lo : (lastLen M : ℝ) ≤ (lastLen0 M : ℝ) * 10000 + 9999 := by exact_mod_cast hdiv.2
  refine ⟨hlo, hup.le, ?_, hstep, hkup, ?_, ?_⟩
  · rwa [mul_assoc] at hn
  · linarith
  · linarith

/-- The rows of §§33.4–33.6 at the last return, with (33.8) [inner:terminal]. -/
theorem inner_rows {C₁ Rs c₃ B δ : ℝ} (hC₁ : 1 < C₁) (hRs : 1 < Rs) (hc : 0 < c₃) (hB : 1 ≤ B)
    (hδ : 0 < δ) : ∀ᶠ M in atTop, ∀ K p : ℝ, CenRange B M K p →
      let Λ := Real.log M
      let T := lastTime M
      let TJ := levelTime C₁ Rs M (cenJ C₁ Rs M)
      let R := cenR c₃ M
      let k₀ : ℝ := lastLen0 M
      let ζ := B * (TJ + √T + T / √K + Λ)
      TJ + Λ ≤ δ * (aStar M * T) ∧
      B * dPow M (73 / 1000000) * aStar M ≤ δ ∧
      1 ≤ δ * (aStar M ^ 2 * T) ∧ 1 ≤ δ * (aStar M * √K) ∧
      B * p ≤ δ * (K * aStar M ^ 2 * T) ∧
      B * (p + Λ + lastLen M + lastCount M * Λ) ≤ δ * (k₀ * R) ∧
      B * (lastLen M + lastCount M * Λ) ≤ δ * K ∧
      ζ * Λ ≤ δ * R ∧
      B * (M ^ 2 * dPow M (-(6 / 10000)) + 1) * Λ ≤ δ * (k₀ * R) ∧
      B * (M * dPow M (-(22 / 100000)) + ζ + Λ) * Λ ≤ δ * R ∧
      300 * (M * dPow M (-(3 / 10000)) + 1) ≤ k₀ ∧ k₀ ≤ K ∧
      B * lastCount M ≤ δ * R ∧
      B * ((lastCount M + ζ) * listStep M) ≤ δ * M ∧
      T ≤ δ * (TJ * √K) ∧ T ≤ δ * TJ ^ 2 ∧
      B * p ≤ δ * R ^ 2 := by
  have hC₀ : 0 < C₁ := by linarith
  have hB0 : 0 < B := by linarith
  have hRs0 : 0 < Rs := by linarith
  -- each row costs one constant, with at most `log² M`, against a positive power of `D`
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), rows_sizes hC₀ hRs,
    rows_log_le (c := 1) (a := 9999) (by norm_num) (by norm_num),
    rows_log_le (c := (Rs + 1) / δ) (a := 118 / 100000) (by positivity) (by norm_num),
    rows_log_le (c := B / δ) (a := 7 / 1000000) (by positivity) (by norm_num),
    rows_log_le (c := 1 / δ) (a := 9999) (by positivity) (by norm_num),
    rows_log_le (c := B / δ ^ 2) (a := 9999) (by positivity) (by norm_num),
    rows_log_le (c := B ^ 3 / δ) (a := 9999) (by positivity) (by norm_num),
    rows_log_le (c := 2) (a := 155 / 100000) (by norm_num) (by norm_num),
    rows_log_le (c := B * (B + 3) * 20000000 / c₃ / δ) (a := 9999) (by positivity) (by norm_num),
    rows_log_le (c := 3 * B ^ 2 / δ) (a := 2 / 10000) (by positivity) (by norm_num),
    rows_log_le (c := 1000 * B * (Rs + 3) / c₃ / δ) (a := 118 / 100000) (by positivity)
      (by norm_num),
    rows_log_le (c := B) (a := 9999) hB0.le (by norm_num),
    rows_log_le (c := 40000000 * B / c₃ / δ) (a := 22 / 100000) (by positivity) (by norm_num),
    rows_log_le (c := 1000 * B * (B * (Rs + 3) + 2) / c₃ / δ) (a := 4 / 100000) (by positivity)
      (by norm_num),
    rows_log_le (c := 12000000) (a := 1 / 10000) (by norm_num) (by norm_num),
    rows_log_le (c := B) (a := 2 / 10000) hB0.le (by norm_num),
    rows_log_le (c := 2000 * B / c₃ / δ) (a := 137 / 100000) (by positivity) (by norm_num),
    rows_log_le (c := B * (B * (Rs + 3) + 2) / δ) (a := 1 / 100000) (by positivity) (by norm_num),
    rows_log_le (c := 1000000 * B ^ 2 / c₃ ^ 2 / δ) (a := 9999) (by positivity) (by norm_num)]
    with M hM1 hΛ hsz e0 e1 e2 e3 e4 e5 e6a e6 e7 e8 e8a e9 e10 e11 e12 e13 e14 e17
  intro K p hr
  obtain ⟨-, hK1, -, -, hp2⟩ := hr
  intro Λ T TJ R k₀ ζ
  obtain ⟨hTJl, hTJu, hn, hh, hk, hk0l, hk0u⟩ := hsz
  have hM0 : 0 < M := by linarith
  have hΛ1 : 1 ≤ Λ := hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hd : ∀ x : ℝ, 0 < dPow M x := rows_dPow_pos hM0
  have ha : aStar M = dPow M (-(8 / 100000)) := rfl
  have ha0 : 0 < aStar M := hd _
  have hT : T = M * dPow M (-(1 / 10000)) := rfl
  have hT0 : 0 < T := mul_pos hM0 (hd _)
  have hR : R = c₃ / 1000 * (M * dPow M (-(18 / 100000))) := by
    have h : dPow M (-(8 / 100000)) * dPow M (-(1 / 10000)) = dPow M (-(18 / 100000)) := by
      rw [rows_dPow_add hM0]
      norm_num
    change c₃ * dPow M (-(8 / 100000)) * (M * dPow M (-(1 / 10000))) / 1000 = _
    rw [← h]
    ring
  have hR0 : 0 < R := by
    rw [hR]
    have := hd (-(18 / 100000))
    positivity
  have haT : aStar M * T = M * dPow M (-(18 / 100000)) := by
    rw [ha, hT, mul_left_comm, rows_dPow_add hM0]
    norm_num
  have haa : aStar M ^ 2 = dPow M (-(16 / 100000)) := by
    rw [ha, sq, rows_dPow_add hM0]
    norm_num
  have haaT : aStar M ^ 2 * T = M * dPow M (-(26 / 100000)) := by
    rw [haa, hT, mul_left_comm, rows_dPow_add hM0]
    norm_num
  -- the range of `K` and `p`
  have hMΛ : 0 < M / Λ := div_pos hM0 hΛ0
  have hMΛM : M / Λ ≤ M := div_le_self hM0.le hΛ1
  have hKl : M / (B * Λ) ≤ K := by
    have h : M / Λ ≤ B * K := hK1
    rw [mul_comm, ← div_div, div_le_iff₀ hB0, mul_comm]
    exact h
  have hK0 : 0 < K := lt_of_lt_of_le (div_pos hM0 (mul_pos hB0 hΛ0)) hKl
  have hsK : 0 < √K := Real.sqrt_pos.2 hK0
  have hsqK : √K ^ 2 = K := Real.sq_sqrt hK0.le
  have hp : p ≤ B * M := hp2.trans (mul_le_mul_of_nonneg_left hMΛM hB0.le)
  -- `Λ ≤ M D^{-.00136} ≤ M D^{-.00022}`
  have hΛs : Λ ≤ M * dPow M (-(136 / 100000)) := by
    have h := rows_gain (c := Λ) (δ := 1) (x := 0) (y := 10000 + -(136 / 100000)) (g := 9999)
      hM1.le one_pos (by rw [div_one]; simpa only [one_mul] using e0.2.1) (by norm_num)
    rw [rows_dPow_zero hM0, mul_one, one_mul, ← rows_mul_dPow hM0] at h
    exact h
  have hΛM : Λ ≤ M := Real.log_le_self hM0.le
  -- `ζ ≤ B (R_* + 3) M D^{-.00136}`
  have hTJ0 : 0 ≤ TJ := le_trans (mul_nonneg hM0.le (hd _).le) hTJl
  have hS0 : 0 < M * dPow M (-(136 / 100000)) := mul_pos hM0 (hd _)
  have hsqrtT : √T ≤ M * dPow M (-(136 / 100000)) := by
    rw [Real.sqrt_le_left hS0.le]
    have h : dPow M (-(1 / 10000)) ≤ M * dPow M (-(272 / 100000)) := by
      rw [rows_mul_dPow hM0]
      exact rows_dPow_mono hM1.le (by norm_num)
    have h2 : (M * dPow M (-(136 / 100000))) ^ 2 = M * (M * dPow M (-(272 / 100000))) := by
      rw [show (M * dPow M (-(136 / 100000))) ^ 2 =
        M * (M * (dPow M (-(136 / 100000)) * dPow M (-(136 / 100000)))) by ring,
        rows_dPow_add hM0]
      norm_num
    rw [h2, hT]
    exact mul_le_mul_of_nonneg_left h hM0.le
  have hTK : T / √K ≤ M * dPow M (-(136 / 100000)) := by
    rw [div_le_iff₀ hsK, ← sq_le_sq₀ hT0.le (mul_nonneg hS0.le hsK.le), mul_pow, hsqK]
    have h1 : B * Λ * dPow M (-(2 / 10000)) ≤ M * dPow M (-(272 / 100000)) := by
      have h := rows_gain (c := B * Λ) (δ := 1) (x := -(2 / 10000))
        (y := 10000 + -(272 / 100000)) (g := 9999) hM1.le one_pos
        (by rw [div_one]; exact e8a.2.1) (by norm_num)
      rwa [one_mul, ← rows_mul_dPow hM0] at h
    have h2 : T ^ 2 = M / (B * Λ) * (M * (B * Λ * dPow M (-(2 / 10000)))) := by
      have h3 : dPow M (-(1 / 10000)) * dPow M (-(1 / 10000)) = dPow M (-(2 / 10000)) := by
        rw [rows_dPow_add hM0]
        norm_num
      rw [hT, ← h3]
      field_simp
    have h4 : (M * dPow M (-(136 / 100000))) ^ 2 = M * (M * dPow M (-(272 / 100000))) := by
      have h5 : dPow M (-(136 / 100000)) * dPow M (-(136 / 100000)) =
          dPow M (-(272 / 100000)) := by
        rw [rows_dPow_add hM0]
        norm_num
      rw [← h5]
      ring
    rw [h2, h4, mul_comm _ K]
    exact mul_le_mul hKl (mul_le_mul_of_nonneg_left h1 hM0.le)
      (mul_nonneg hM0.le (mul_nonneg (mul_nonneg hB0.le hΛ0.le) (hd _).le)) hK0.le
  have hζ : ζ ≤ B * (Rs + 3) * (M * dPow M (-(136 / 100000))) := by
    have h : TJ + √T + T / √K + Λ ≤ (Rs + 3) * (M * dPow M (-(136 / 100000))) := by
      have h1 : TJ ≤ Rs * (M * dPow M (-(136 / 100000))) := hTJu
      linarith
    exact (mul_le_mul_of_nonneg_left h hB0.le).trans_eq (by ring)
  have hζ0 : 0 ≤ ζ := by
    refine mul_nonneg hB0.le ?_
    have : 0 ≤ T / √K := div_nonneg hT0.le hsK.le
    have := Real.sqrt_nonneg T
    linarith
  have hk₀l : M * dPow M (-(2 / 10000)) / 20000 ≤ k₀ := hk0l
  have hkR : c₃ / 20000000 * (M * (M * dPow M (-(38 / 100000)))) ≤ k₀ * R := by
    have h : dPow M (-(2 / 10000)) * dPow M (-(18 / 100000)) = dPow M (-(38 / 100000)) := by
      rw [rows_dPow_add hM0]
      norm_num
    have h1 := mul_le_mul_of_nonneg_right hk₀l hR0.le
    refine le_trans (le_of_eq ?_) h1
    rw [hR, ← h]
    ring
  have hk₀ : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have hkk : (0 : ℝ) ≤ lastLen M := Nat.cast_nonneg _
  have hnn : (0 : ℝ) ≤ lastCount M := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `T_J + Λ ≤ δ a_* T`
    have h := rows_gain (c := Rs + 1) (δ := δ) (x := -(136 / 100000)) (y := -(18 / 100000))
      (g := 118 / 100000) hM1.le hδ e1.1 (by norm_num)
    calc TJ + Λ ≤ Rs * (M * dPow M (-(136 / 100000))) + M * dPow M (-(136 / 100000)) :=
          add_le_add hTJu hΛs
      _ = M * ((Rs + 1) * dPow M (-(136 / 100000))) := by ring
      _ ≤ M * (δ * dPow M (-(18 / 100000))) := mul_le_mul_of_nonneg_left h hM0.le
      _ = δ * (aStar M * T) := by rw [haT]; ring
  · -- `B D^{.000073} a_* ≤ δ`
    have h := rows_gain (c := B) (δ := δ) (x := 73 / 1000000 + -(8 / 100000)) (y := 0)
      (g := 7 / 1000000) hM1.le hδ e2.1 (by norm_num)
    rwa [rows_dPow_zero hM0, mul_one, ← rows_dPow_add hM0, ← mul_assoc] at h
  · -- `1 ≤ δ a_*² T`
    have h := rows_gain (c := 1) (δ := δ) (x := 0) (y := 10000 + -(26 / 100000)) (g := 9999)
      hM1.le hδ e3.1 (by norm_num)
    rwa [rows_dPow_zero hM0, one_mul, ← rows_mul_dPow hM0, ← haaT] at h
  · -- `1 ≤ δ a_* √K`
    refine (one_le_sq_iff₀ (mul_nonneg hδ.le (mul_nonneg ha0.le hsK.le))).1 ?_
    have h := rows_gain (c := B * Λ) (δ := δ ^ 2) (x := 0) (y := 10000 + -(16 / 100000))
      (g := 9999) hM1.le (pow_pos hδ 2)
      (by rw [mul_div_right_comm]; exact e4.2.1) (by norm_num)
    rw [rows_dPow_zero hM0, mul_one, ← rows_mul_dPow hM0, ← haa] at h
    have h1 : 1 ≤ δ ^ 2 * aStar M ^ 2 * (M / (B * Λ)) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos hB0 hΛ0), one_mul]
      exact h.trans_eq (by ring)
    refine h1.trans ((mul_le_mul_of_nonneg_left hKl (by positivity)).trans_eq ?_)
    rw [mul_pow, mul_pow, hsqK]
    ring
  · -- `B p ≤ δ K a_*² T`
    have h := rows_gain (c := B ^ 3) (δ := δ) (x := 0) (y := 10000 + -(26 / 100000)) (g := 9999)
      hM1.le hδ e5.1 (by norm_num)
    rw [rows_dPow_zero hM0, mul_one, ← rows_mul_dPow hM0, ← haaT] at h
    calc B * p ≤ B * (B * (M / Λ)) := mul_le_mul_of_nonneg_left hp2 hB0.le
      _ = M / (B * Λ) * B ^ 3 := by field_simp
      _ ≤ K * (δ * (aStar M ^ 2 * T)) := mul_le_mul hKl h (by positivity) hK0.le
      _ = δ * (K * aStar M ^ 2 * T) := by ring
  · -- `B (p + Λ + k_* + n_* Λ) ≤ δ k_0 R`
    have hnΛ : (lastCount M : ℝ) * Λ ≤ M := by
      have h := rows_gain (c := 2 * Λ) (δ := 1) (x := -(155 / 100000)) (y := 0)
        (g := 155 / 100000) hM1.le one_pos (by rw [div_one]; exact e6a.2.1) (by norm_num)
      rw [rows_dPow_zero hM0, mul_one] at h
      calc (lastCount M : ℝ) * Λ ≤ 2 * (M * dPow M (-(155 / 100000))) * Λ :=
            mul_le_mul_of_nonneg_right hn hΛ0.le
        _ = M * (2 * Λ * dPow M (-(155 / 100000))) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left h hM0.le
        _ = M := mul_one M
    have hkM : (lastLen M : ℝ) ≤ M := by
      refine hk.trans (mul_le_of_le_one_right hM0.le ?_)
      have h := rows_dPow_mono hM1.le (x := -(2 / 10000)) (y := 0) (by norm_num)
      rwa [rows_dPow_zero hM0] at h
    have h := rows_gain (c := B * (B + 3) * 20000000 / c₃) (δ := δ) (x := 0)
      (y := 10000 + -(38 / 100000)) (g := 9999) hM1.le hδ e6.1 (by norm_num)
    rw [rows_dPow_zero hM0, mul_one, ← rows_mul_dPow hM0] at h
    have hsum : p + Λ + lastLen M + lastCount M * Λ ≤ (B + 3) * M := by linarith
    calc B * (p + Λ + lastLen M + lastCount M * Λ) ≤ B * ((B + 3) * M) :=
          mul_le_mul_of_nonneg_left hsum hB0.le
      _ = c₃ / 20000000 * (M * (B * (B + 3) * 20000000 / c₃)) := by field_simp
      _ ≤ c₃ / 20000000 * (M * (δ * (M * dPow M (-(38 / 100000))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hM0.le) (by positivity)
      _ = δ * (c₃ / 20000000 * (M * (M * dPow M (-(38 / 100000))))) := by ring
      _ ≤ δ * (k₀ * R) := mul_le_mul_of_nonneg_left hkR hδ.le
  · -- `B (k_* + n_* Λ) ≤ δ K`
    have h := rows_gain (c := 3 * B ^ 2 * Λ ^ 2) (δ := δ) (x := -(2 / 10000)) (y := 0)
      (g := 2 / 10000) hM1.le hδ (by rw [mul_div_right_comm]; exact e7.2.2) (by norm_num)
    rw [rows_dPow_zero hM0, mul_one] at h
    have hmono : dPow M (-(155 / 100000)) ≤ dPow M (-(2 / 10000)) :=
      rows_dPow_mono hM1.le (by norm_num)
    have hsum : (lastLen M : ℝ) + lastCount M * Λ ≤ 3 * (M * dPow M (-(2 / 10000))) * Λ := by
      have h1 : (lastCount M : ℝ) * Λ ≤ 2 * (M * dPow M (-(2 / 10000))) * Λ :=
        mul_le_mul_of_nonneg_right
          (hn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hM0.le)
            two_pos.le)) hΛ0.le
      have h2 : M * dPow M (-(2 / 10000)) ≤ M * dPow M (-(2 / 10000)) * Λ :=
        le_mul_of_one_le_right (mul_nonneg hM0.le (hd _).le) hΛ1
      linarith
    calc B * ((lastLen M : ℝ) + lastCount M * Λ)
        ≤ B * (3 * (M * dPow M (-(2 / 10000))) * Λ) := mul_le_mul_of_nonneg_left hsum hB0.le
      _ = M / (B * Λ) * (3 * B ^ 2 * Λ ^ 2 * dPow M (-(2 / 10000))) := by field_simp
      _ ≤ K * δ := mul_le_mul hKl h (mul_nonneg (by positivity) (hd _).le) hK0.le
      _ = δ * K := mul_comm _ _
  · -- `ζ Λ ≤ δ R`
    have h := rows_gain (c := 1000 * B * (Rs + 3) / c₃ * Λ) (δ := δ) (x := -(136 / 100000))
      (y := -(18 / 100000)) (g := 118 / 100000) hM1.le hδ
      (by rw [mul_div_right_comm]; exact e8.2.1) (by norm_num)
    calc ζ * Λ ≤ B * (Rs + 3) * (M * dPow M (-(136 / 100000))) * Λ :=
          mul_le_mul_of_nonneg_right hζ hΛ0.le
      _ = c₃ / 1000 * M *
            (1000 * B * (Rs + 3) / c₃ * Λ * dPow M (-(136 / 100000))) := by field_simp
      _ ≤ c₃ / 1000 * M * (δ * dPow M (-(18 / 100000))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = δ * R := by rw [hR]; ring
  · -- `B (M² D^{-.0006} + 1) Λ ≤ δ k_0 R`
    have h1le : 1 ≤ M ^ 2 * dPow M (-(6 / 10000)) := by
      have h : 1 ≤ M * dPow M (-(6 / 10000)) := by
        rw [rows_mul_dPow hM0, ← rows_dPow_zero hM0]
        exact rows_dPow_mono hM1.le (by norm_num)
      rw [sq, mul_assoc]
      exact one_le_mul_of_one_le_of_one_le hM1.le h
    have h := rows_gain (c := 40000000 * B / c₃ * Λ) (δ := δ) (x := -(6 / 10000))
      (y := -(38 / 100000)) (g := 22 / 100000) hM1.le hδ
      (by rw [mul_div_right_comm]; exact e9.2.1) (by norm_num)
    calc B * (M ^ 2 * dPow M (-(6 / 10000)) + 1) * Λ
        ≤ B * (2 * (M ^ 2 * dPow M (-(6 / 10000)))) * Λ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hB0.le) hΛ0.le
      _ = c₃ / 20000000 * M ^ 2 *
            (40000000 * B / c₃ * Λ * dPow M (-(6 / 10000))) := by
          field_simp
          ring
      _ ≤ c₃ / 20000000 * M ^ 2 * (δ * dPow M (-(38 / 100000))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = δ * (c₃ / 20000000 * (M * (M * dPow M (-(38 / 100000))))) := by ring
      _ ≤ δ * (k₀ * R) := mul_le_mul_of_nonneg_left hkR hδ.le
  · -- `B (M D^{-.00022} + ζ + Λ) Λ ≤ δ R`
    have hmono : M * dPow M (-(136 / 100000)) ≤ M * dPow M (-(22 / 100000)) :=
      mul_le_mul_of_nonneg_left (rows_dPow_mono hM1.le (by norm_num)) hM0.le
    have hsum : M * dPow M (-(22 / 100000)) + ζ + Λ ≤
        (B * (Rs + 3) + 2) * (M * dPow M (-(22 / 100000))) := by
      have h1 : ζ ≤ B * (Rs + 3) * (M * dPow M (-(22 / 100000))) :=
        hζ.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
      linarith [hΛs.trans hmono]
    have h := rows_gain (c := 1000 * B * (B * (Rs + 3) + 2) / c₃ * Λ) (δ := δ)
      (x := -(22 / 100000)) (y := -(18 / 100000)) (g := 4 / 100000) hM1.le hδ
      (by rw [mul_div_right_comm]; exact e10.2.1) (by norm_num)
    calc B * (M * dPow M (-(22 / 100000)) + ζ + Λ) * Λ
        ≤ B * ((B * (Rs + 3) + 2) * (M * dPow M (-(22 / 100000)))) * Λ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hB0.le) hΛ0.le
      _ = c₃ / 1000 * M *
            (1000 * B * (B * (Rs + 3) + 2) / c₃ * Λ * dPow M (-(22 / 100000))) := by field_simp
      _ ≤ c₃ / 1000 * M * (δ * dPow M (-(18 / 100000))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = δ * R := by rw [hR]; ring
  · -- `300 (M D^{-.0003} + 1) ≤ k_0`
    have h1le : 1 ≤ M * dPow M (-(3 / 10000)) := by
      rw [rows_mul_dPow hM0, ← rows_dPow_zero hM0]
      exact rows_dPow_mono hM1.le (by norm_num)
    have h := rows_gain (c := 12000000) (δ := 1) (x := -(3 / 10000)) (y := -(2 / 10000))
      (g := 1 / 10000) hM1.le one_pos (by rw [div_one]; exact e11.1) (by norm_num)
    rw [one_mul] at h
    have h2 := mul_le_mul_of_nonneg_left h hM0.le
    linarith
  · -- `k_0 ≤ K`
    have h := rows_gain (c := B * Λ) (δ := 1) (x := -(2 / 10000)) (y := 0) (g := 2 / 10000)
      hM1.le one_pos (by rw [div_one]; exact e12.2.1) (by norm_num)
    rw [rows_dPow_zero hM0, mul_one] at h
    have hX : 0 ≤ M * dPow M (-(2 / 10000)) := mul_nonneg hM0.le (hd _).le
    calc k₀ ≤ M * dPow M (-(2 / 10000)) / 10000 := hk0u
      _ ≤ M * dPow M (-(2 / 10000)) := div_le_self hX (by norm_num)
      _ = M / (B * Λ) * (B * Λ * dPow M (-(2 / 10000))) := by field_simp
      _ ≤ M / (B * Λ) * 1 := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ K := by rwa [mul_one]
  · -- `B n_* ≤ δ R`
    have h := rows_gain (c := 2000 * B / c₃) (δ := δ) (x := -(155 / 100000))
      (y := -(18 / 100000)) (g := 137 / 100000) hM1.le hδ e13.1 (by norm_num)
    calc B * (lastCount M : ℝ) ≤ B * (2 * (M * dPow M (-(155 / 100000)))) :=
          mul_le_mul_of_nonneg_left hn hB0.le
      _ = c₃ / 1000 * M * (2000 * B / c₃ * dPow M (-(155 / 100000))) := by
          field_simp
          ring
      _ ≤ c₃ / 1000 * M * (δ * dPow M (-(18 / 100000))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = δ * R := by rw [hR]; ring
  · -- `B (n_* + ζ) h_0 ≤ δ M`
    have hmono : M * dPow M (-(155 / 100000)) ≤ M * dPow M (-(136 / 100000)) :=
      mul_le_mul_of_nonneg_left (rows_dPow_mono hM1.le (by norm_num)) hM0.le
    have hsum : (lastCount M : ℝ) + ζ ≤
        (B * (Rs + 3) + 2) * (M * dPow M (-(136 / 100000))) := by
      linarith
    have h := rows_gain (c := B * (B * (Rs + 3) + 2) * Λ) (δ := δ) (x := -(1 / 100000))
      (y := 0) (g := 1 / 100000) hM1.le hδ
      (by rw [mul_div_right_comm]; exact e14.2.1) (by norm_num)
    rw [rows_dPow_zero hM0, mul_one] at h
    have hprod : dPow M (-(136 / 100000)) * dPow M (135 / 100000) = dPow M (-(1 / 100000)) := by
      rw [rows_dPow_add hM0]
      norm_num
    calc B * (((lastCount M : ℝ) + ζ) * (listStep M : ℝ))
        ≤ B * ((B * (Rs + 3) + 2) * (M * dPow M (-(136 / 100000))) *
            (dPow M (135 / 100000) * Λ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsum hh (Nat.cast_nonneg _)
            (mul_nonneg (by positivity) hS0.le)) hB0.le
      _ = M * (B * (B * (Rs + 3) + 2) * Λ * dPow M (-(1 / 100000))) := by
          rw [← hprod]
          ring
      _ ≤ M * δ := mul_le_mul_of_nonneg_left h hM0.le
      _ = δ * M := mul_comm _ _
  · -- `T ≤ δ T_J √K`
    have h := rows_gain (c := B * Λ) (δ := δ ^ 2) (x := 252 / 100000) (y := 10000) (g := 9999)
      hM1.le (pow_pos hδ 2) (by rw [mul_div_right_comm]; exact e4.2.1) (by norm_num)
    have htop : dPow M 10000 = M := by
      have h := rows_mul_dPow hM0 0
      rwa [rows_dPow_zero hM0, mul_one, add_zero, eq_comm] at h
    rw [htop] at h
    have hsq : dPow M (126 / 100000) ^ 2 = dPow M (252 / 100000) := by
      rw [sq, rows_dPow_add hM0]
      norm_num
    have hroot : dPow M (126 / 100000) ≤ δ * √K := by
      rw [← sq_le_sq₀ (hd _).le (mul_nonneg hδ.le hsK.le), mul_pow, hsqK, hsq]
      have h1 : dPow M (252 / 100000) ≤ δ ^ 2 * (M / (B * Λ)) := by
        rw [mul_div_assoc', le_div_iff₀ (mul_pos hB0 hΛ0), mul_comm]
        exact h
      exact h1.trans (mul_le_mul_of_nonneg_left hKl (sq_nonneg δ))
    have hTsplit : T = M * dPow M (-(136 / 100000)) * dPow M (126 / 100000) := by
      rw [hT, mul_assoc, rows_dPow_add hM0]
      norm_num
    calc T = M * dPow M (-(136 / 100000)) * dPow M (126 / 100000) := hTsplit
      _ ≤ TJ * (δ * √K) := mul_le_mul hTJl hroot (hd _).le hTJ0
      _ = δ * (TJ * √K) := by ring
  · -- `T ≤ δ T_J²`
    have h := rows_gain (c := 1) (δ := δ) (x := -(1 / 10000)) (y := 10000 + -(272 / 100000))
      (g := 9999) hM1.le hδ e3.1 (by norm_num)
    rw [one_mul, ← rows_mul_dPow hM0] at h
    have h2 : (M * dPow M (-(136 / 100000))) ^ 2 = M * (M * dPow M (-(272 / 100000))) := by
      have h5 : dPow M (-(136 / 100000)) * dPow M (-(136 / 100000)) =
          dPow M (-(272 / 100000)) := by
        rw [rows_dPow_add hM0]
        norm_num
      rw [← h5]
      ring
    calc T = M * dPow M (-(1 / 10000)) := hT
      _ ≤ M * (δ * (M * dPow M (-(272 / 100000)))) := mul_le_mul_of_nonneg_left h hM0.le
      _ = δ * (M * dPow M (-(136 / 100000))) ^ 2 := by rw [h2]; ring
      _ ≤ δ * TJ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0.le hTJl 2) hδ.le
  · -- `B p ≤ δ R²`
    have h := rows_gain (c := 1000000 * B ^ 2 / c₃ ^ 2) (δ := δ) (x := 0)
      (y := 10000 + -(36 / 100000)) (g := 9999) hM1.le hδ e17.1 (by norm_num)
    rw [rows_dPow_zero hM0, mul_one, ← rows_mul_dPow hM0] at h
    have h2 : dPow M (-(18 / 100000)) * dPow M (-(18 / 100000)) = dPow M (-(36 / 100000)) := by
      rw [rows_dPow_add hM0]
      norm_num
    calc B * p ≤ B * (B * M) := mul_le_mul_of_nonneg_left hp hB0.le
      _ = c₃ ^ 2 / 1000000 * M * (1000000 * B ^ 2 / c₃ ^ 2) := by field_simp
      _ ≤ c₃ ^ 2 / 1000000 * M * (δ * (M * dPow M (-(36 / 100000)))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = δ * R ^ 2 := by
          rw [hR, ← h2]
          ring

end Anderson2D.Inner
