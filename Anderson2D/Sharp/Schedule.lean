module

public import Anderson2D.Sharp.Volumes
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The central and the path schedules

The levels and lists of the central schedule (25.1) [low:A:1] with the thresholds (33.2)
[low:I:2], and the path schedule (28.1) [low:M:1] with the rank (34.3) [trn:rank] and the rounds
(34.4) [trn:rounds]; the first level and the eventual shape of both schedules.
-/

@[expose] public section

open Filter

noncomputable section

namespace Anderson2D.Sharp

/-- The ordinary times `T_l = C_1 Λ R_*^{l-1}` of (25.1) [low:A:1] and (28.1) [low:M:1]. -/
def levelTime (C₁ R M : ℝ) (l : ℕ) : ℝ := C₁ * Real.log M * R ^ (l - 1)

/-- The first level `l ≥ 1` with `T_l ≥ θ` (`0` when there is none). -/
def firstLevel (C₁ R M θ : ℝ) : ℕ := sInf {l : ℕ | 1 ≤ l ∧ θ ≤ levelTime C₁ R M l}

/-- `J = min{j : T_j ≥ M D^{-.00136}}` of (25.1) [low:A:1]. -/
def cenJ (C₁ R M : ℝ) : ℕ := firstLevel C₁ R M (M * dPow M (-(136 / 100000)))

/-- `H = min{l : T_l ≥ M D^{-.04}}` of (28.1) [low:M:1] and (34.2) [trn:ordinary]. -/
def pathH (C₁ R M : ℝ) : ℕ := firstLevel C₁ R M (M * dPow M (-(4 / 100)))

/-- The separate last time `T = T_{J+1} = T_* = M D^{-.0001}` of (25.1) [low:A:1]. -/
def lastTime (M : ℝ) : ℝ := M * dPow M (-(1 / 10000))

/-- `H = ⌊D^{.00135}⌋` of (25.1) [low:A:1]. -/
def listBlock (M : ℝ) : ℕ := ⌊dPow M (135 / 100000)⌋₊

/-- `h_0 = ⌊HΛ⌋` of (25.1) [low:A:1]. -/
def listStep (M : ℝ) : ℕ := ⌊(listBlock M : ℝ) * Real.log M⌋₊

/-- `n_l = ⌊ε T_l / 10⌋` of (25.1) [low:A:1]. -/
def listCount (ε C₁ R M : ℝ) (l : ℕ) : ℕ := ⌊ε * levelTime C₁ R M l / 10⌋₊

/-- `n_* = ⌊M D^{-.0002}/H⌋` of (25.1) [low:A:1]. -/
def lastCount (M : ℝ) : ℕ := ⌊M * dPow M (-(2 / 10000)) / (listBlock M : ℝ)⌋₊

/-- `k_l = n_l H` of (25.1) [low:A:1]. -/
def listLen (ε C₁ R M : ℝ) (l : ℕ) : ℕ := listCount ε C₁ R M l * listBlock M

/-- `k_* = n_* H` of (25.1) [low:A:1]. -/
def lastLen (M : ℝ) : ℕ := lastCount M * listBlock M

/-- `k_0 = ⌊k_*/10000⌋` of (25.1) [low:A:1]. -/
def lastLen0 (M : ℝ) : ℕ := lastLen M / 10000

/-- The weight thresholds `U_l` of (33.2) [low:I:2]. -/
def cenU (ε C₁ R M : ℝ) (l : ℕ) : ℝ :=
  (listLen ε C₁ R M l : ℝ) *
    (if levelTime C₁ R M l ≤ M ^ (4 / 10 : ℝ) then dPow M (-(6 / 10000))
      else dPow M (-(6 / 100000)))

/-- `τ_* = c_3 D^{-.00008}` of (25.1) [low:A:1]. -/
def cenTau (c₃ M : ℝ) : ℝ := c₃ * dPow M (-(8 / 100000))

/-- The scalar `R = τ_* T / 1000` of (25.1) [low:A:1]. -/
def cenR (c₃ M : ℝ) : ℝ := cenTau c₃ M * lastTime M / 1000

/-- `k_l = ⌊c_path T_l⌋` of (28.1) [low:M:1]. -/
def pathLen (cp C₁ R M : ℝ) (l : ℕ) : ℕ := ⌊cp * levelTime C₁ R M l⌋₊

/-- `U_l = D^{.00012} k_l` of (28.1) [low:M:1]. -/
def pathU (cp C₁ R M : ℝ) (l : ℕ) : ℝ := dPow M (12 / 100000) * pathLen cp C₁ R M l

/-- The terminal length `k_* = ⌊M D^{-.05}⌋` of (28.1) [low:M:1] and (34.4) [trn:rounds]. -/
def termLen (M : ℝ) : ℕ := ⌊M * dPow M (-(5 / 100))⌋₊

/-- The terminal threshold `U_* = M D^{-1.2}` of (28.1) [low:M:1]. -/
def termU (M : ℝ) : ℝ := M * dPow M (-(12 / 10))

/-- `H_act = M^{.00014} = D^{1.4}` of Proposition 20 [low:M:warm]. -/
def actCost (M : ℝ) : ℝ := dPow M (14 / 10)

/-- The rank budget `r_h = D^{-.00018} U_h` of (34.3) [trn:rank]. -/
def pathRank (cp C₁ R M : ℝ) (l : ℕ) : ℝ := dPow M (-(18 / 100000)) * pathU cp C₁ R M l

/-- The round times `t_s = T_H D^{.00006 s}` of (34.4) [trn:rounds]. -/
def roundTime (C₁ R M : ℝ) (s : ℕ) : ℝ :=
  levelTime C₁ R M (pathH C₁ R M) * dPow M (6 / 100000 * s)

/-- The weight bounds `W_s = t_s D^{.00008}` of (34.4) [trn:rounds]. -/
def roundW (C₁ R M : ℝ) (s : ℕ) : ℝ := roundTime C₁ R M s * dPow M (8 / 100000)

/-- `a_s = D^{-.00004 s}` of (34.4) [trn:rounds]. -/
def roundA (M : ℝ) (s : ℕ) : ℝ := dPow M (-(4 / 100000 * s))

/-- `R_s^test = τ_s t_s / 1000` with `τ_s = c_3 a_s` of (34.4) [trn:rounds]. -/
def roundRtest (c₃ C₁ R M : ℝ) (s : ℕ) : ℝ := c₃ * roundA M s * roundTime C₁ R M s / 1000

/-- The last return time `j = t_N`, `N = 500`, of (34.5) [trn:margins]. -/
def pathJ (C₁ R M : ℝ) : ℝ := roundTime C₁ R M 500

/-- `D^x = M^{x/10^4}` for `M > 0`, with `D = M^{10^{-4}}`. -/
private theorem schedule_dPow_eq_rpow {M : ℝ} (hM : 0 < M) (x : ℝ) :
    dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

/-- `D^x > 0` for `M > 0`. -/
private theorem schedule_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x := by
  rw [schedule_dPow_eq_rpow hM]
  exact Real.rpow_pos_of_pos hM _

/-- `D^x D^y = D^{x+y}` for `M > 0`. -/
private theorem schedule_dPow_add {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * dPow M y = dPow M (x + y) := by
  rw [schedule_dPow_eq_rpow hM, schedule_dPow_eq_rpow hM, schedule_dPow_eq_rpow hM,
    ← Real.rpow_add hM]
  congr 1
  ring

/-- `D^x` is nondecreasing in `x` for `M ≥ 1`. -/
private theorem schedule_dPow_mono {M : ℝ} (hM : 1 ≤ M) {x y : ℝ} (h : x ≤ y) :
    dPow M x ≤ dPow M y := by
  have hM0 : 0 < M := by linarith
  rw [schedule_dPow_eq_rpow hM0, schedule_dPow_eq_rpow hM0]
  exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)

/-- `D^0 = 1` for `M > 0`. -/
private theorem schedule_dPow_zero {M : ℝ} (hM : 0 < M) : dPow M 0 = 1 := by
  rw [schedule_dPow_eq_rpow hM]
  simp

/-- `D^x ≥ 1` for `x ≥ 0` and `M ≥ 1`. -/
private theorem schedule_one_le_dPow {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ dPow M x := by
  have h := schedule_dPow_mono hM hx
  rwa [schedule_dPow_zero (by linarith)] at h

/-- `D^x ≤ 1` for `x ≤ 0` and `M ≥ 1`. -/
private theorem schedule_dPow_le_one {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx : x ≤ 0) : dPow M x ≤ 1 := by
  have h := schedule_dPow_mono hM hx
  rwa [schedule_dPow_zero (by linarith)] at h

/-- `M D^x = M^{1 + x/10^4}` for `M > 0`. -/
private theorem schedule_mul_dPow_eq_rpow {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M * dPow M x = M ^ (1 + x / 10000) := by
  rw [schedule_dPow_eq_rpow hM, Real.rpow_add hM, Real.rpow_one]

/-- `D^x (M D^y) = M D^{x+y}` for `M > 0`. -/
private theorem schedule_dPow_mul_mul_dPow {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * (M * dPow M y) = M * dPow M (x + y) := by
  rw [← schedule_dPow_add hM]
  ring

/-- `⌊x⌋ ≥ x/2` once `x ≥ 1`. -/
private theorem schedule_half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx
  have h2 := Nat.lt_floor_add_one x
  by_cases h : x < 2
  · linarith
  · linarith

/-- `c log M < M^a` eventually, for `a > 0`. -/
private theorem schedule_eventually_mul_log_lt_rpow (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, c * Real.log M < M ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).def (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with M hM hpos
  have hp : 0 < M ^ a := Real.rpow_pos_of_pos hpos a
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hM
  have h1 : c * Real.log M ≤ |c| * |Real.log M| :=
    calc c * Real.log M ≤ |c * Real.log M| := le_abs_self _
      _ = |c| * |Real.log M| := abs_mul _ _
  have h2 : |c| * |Real.log M| ≤ |c| * (1 / (|c| + 1) * M ^ a) :=
    mul_le_mul_of_nonneg_left hM (abs_nonneg c)
  have h3 : |c| / (|c| + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h4 : |c| * (1 / (|c| + 1) * M ^ a) < M ^ a :=
    calc |c| * (1 / (|c| + 1) * M ^ a) = |c| / (|c| + 1) * M ^ a := by ring
      _ < 1 * M ^ a := mul_lt_mul_of_pos_right h3 hp
      _ = M ^ a := one_mul _
  linarith

/-- `c log M < M D^x` eventually, for `x > -10^4`. -/
private theorem schedule_eventually_mul_log_lt {c x : ℝ} (hx : -10000 < x) :
    ∀ᶠ M : ℝ in atTop, c * Real.log M < M * dPow M x := by
  filter_upwards [schedule_eventually_mul_log_lt_rpow c (a := 1 + x / 10000) (by linarith),
    eventually_gt_atTop (0 : ℝ)] with M h hpos
  rwa [schedule_mul_dPow_eq_rpow hpos]

/-- `b ≤ C log M` eventually, for `C > 0`. -/
private theorem schedule_eventually_le_mul_log {C : ℝ} (hC : 0 < C) (b : ℝ) :
    ∀ᶠ M : ℝ in atTop, b ≤ C * Real.log M := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (b / C)] with M h
  have := (div_le_iff₀ hC).1 h
  linarith

/-- The level `l + 2` is `R_*` times the level `l + 1`. -/
private theorem schedule_levelTime_succ_succ (C₁ R M : ℝ) (k : ℕ) :
    levelTime C₁ R M (k + 2) = R * levelTime C₁ R M (k + 1) := by
  unfold levelTime
  have : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
  rw [this, pow_succ]
  ring

/-- The first level `T_1 = C_1 Λ`. -/
private theorem schedule_levelTime_one (C₁ R M : ℝ) : levelTime C₁ R M 1 = C₁ * Real.log M := by
  simp [levelTime]

/-- `a_s² t_s = T_H D^{-.00002 s}`. -/
private theorem schedule_roundA_sq_mul_roundTime {M : ℝ} (hM : 0 < M) (C₁ R : ℝ) (s : ℕ) :
    roundA M s ^ 2 * roundTime C₁ R M s =
      levelTime C₁ R M (pathH C₁ R M) * dPow M (-(2 / 100000 * s)) := by
  unfold roundA roundTime
  have h1 : dPow M (-(4 / 100000 * (s : ℝ))) ^ 2 = dPow M (-(8 / 100000 * (s : ℝ))) := by
    rw [sq, schedule_dPow_add hM]
    congr 1
    ring
  have h2 : dPow M (-(8 / 100000 * (s : ℝ))) * dPow M (6 / 100000 * (s : ℝ)) =
      dPow M (-(2 / 100000 * (s : ℝ))) := by
    rw [schedule_dPow_add hM]
    congr 1
    ring
  rw [h1, ← h2]
  ring

/-- `a_s t_s = T_H D^{.00002 s}`. -/
private theorem schedule_roundA_mul_roundTime {M : ℝ} (hM : 0 < M) (C₁ R : ℝ) (s : ℕ) :
    roundA M s * roundTime C₁ R M s =
      levelTime C₁ R M (pathH C₁ R M) * dPow M (2 / 100000 * s) := by
  unfold roundA roundTime
  have h2 : dPow M (-(4 / 100000 * (s : ℝ))) * dPow M (6 / 100000 * (s : ℝ)) =
      dPow M (2 / 100000 * (s : ℝ)) := by
    rw [schedule_dPow_add hM]
    congr 1
    ring
  rw [← h2]
  ring

/-- `t_{s+1} / W_s = D^{-.00002}` once `T_H > 0`. -/
private theorem schedule_roundTime_succ_div {M : ℝ} (hM : 0 < M) {C₁ R : ℝ}
    (hT : 0 < levelTime C₁ R M (pathH C₁ R M)) (s : ℕ) :
    roundTime C₁ R M (s + 1) / roundW C₁ R M s = dPow M (-(2 / 100000)) := by
  unfold roundW roundTime
  have hs : dPow M (6 / 100000 * ((s + 1 : ℕ) : ℝ)) =
      dPow M (-(2 / 100000)) * (dPow M (6 / 100000 * (s : ℝ)) * dPow M (8 / 100000)) := by
    rw [schedule_dPow_add hM, schedule_dPow_add hM]
    congr 1
    push_cast
    ring
  have hd1 := schedule_dPow_pos hM (6 / 100000 * (s : ℝ))
  have hd2 := schedule_dPow_pos hM (8 / 100000)
  rw [hs, div_eq_iff (by positivity)]
  ring

/-- The first level is a level, reaches `θ`, and every earlier level is below `θ`. -/
theorem firstLevel_spec {C₁ R M θ : ℝ} (hC : 0 < C₁ * Real.log M) (hR : 1 < R) :
    1 ≤ firstLevel C₁ R M θ ∧ θ ≤ levelTime C₁ R M (firstLevel C₁ R M θ) ∧
      ∀ l : ℕ, 1 ≤ l → l < firstLevel C₁ R M θ → levelTime C₁ R M l < θ := by
  have hne : {l : ℕ | 1 ≤ l ∧ θ ≤ levelTime C₁ R M l}.Nonempty := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (θ / (C₁ * Real.log M)) hR
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    unfold levelTime
    rw [Nat.add_sub_cancel]
    have := (div_lt_iff₀ hC).1 hn
    linarith
  have hmem := Nat.sInf_mem hne
  unfold firstLevel
  refine ⟨hmem.1, hmem.2, fun l hl1 hl => ?_⟩
  by_contra hcon
  exact Nat.notMem_of_lt_sInf hl ⟨hl1, not_lt.1 hcon⟩

/-- Rows C9–C12 and the boundary cases of (25.1) [low:A:1] and Section 33.3 [inner:lists]:
`J ≥ 2`, `J ≤ 1 + Λ/log R_*`, `n_1 ≥ 1`, `T_J/T ∈ [D^{-.00126}, R_* D^{-.00126})`,
`k_J ≍ M D^{-.00001}`, `U_J = k_J D^{-.00006}`, `n_* ≍ M D^{-.00155}`. -/
theorem cen_schedule_eventually {ε C₁ R : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁) (hR : 1 < R) :
    ∀ᶠ M in atTop,
      2 ≤ cenJ C₁ R M ∧ (cenJ C₁ R M : ℝ) ≤ 1 + Real.log M / Real.log R ∧
      1 ≤ listCount ε C₁ R M 1 ∧
      dPow M (-(126 / 100000)) ≤ levelTime C₁ R M (cenJ C₁ R M) / lastTime M ∧
      levelTime C₁ R M (cenJ C₁ R M) / lastTime M < R * dPow M (-(126 / 100000)) ∧
      ε / 40 * M * dPow M (-(1 / 100000)) ≤ listLen ε C₁ R M (cenJ C₁ R M) ∧
      (listLen ε C₁ R M (cenJ C₁ R M) : ℝ) ≤ ε * R / 10 * M * dPow M (-(1 / 100000)) ∧
      cenU ε C₁ R M (cenJ C₁ R M) =
        listLen ε C₁ R M (cenJ C₁ R M) * dPow M (-(6 / 100000)) ∧
      M * dPow M (-(155 / 100000)) - 1 ≤ lastCount M ∧
      (lastCount M : ℝ) ≤ 2 * M * dPow M (-(155 / 100000)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    schedule_eventually_mul_log_lt (c := C₁) (x := -(136 / 100000)) (by norm_num),
    schedule_eventually_le_mul_log hC₁ R,
    schedule_eventually_le_mul_log hC₁ (10 / ε)] with M hM1 hB hC hD
  have hM0 : 0 < M := by linarith
  have hΛ : 0 < Real.log M := Real.log_pos hM1
  have hCΛ : 0 < C₁ * Real.log M := mul_pos hC₁ hΛ
  have h10 : 10 ≤ C₁ * Real.log M * ε := (div_le_iff₀ hε).1 hD
  have spec : 1 ≤ cenJ C₁ R M ∧
      M * dPow M (-(136 / 100000)) ≤ levelTime C₁ R M (cenJ C₁ R M) ∧
      ∀ l : ℕ, 1 ≤ l → l < cenJ C₁ R M →
        levelTime C₁ R M l < M * dPow M (-(136 / 100000)) :=
    firstLevel_spec hCΛ hR
  have hθ : M * dPow M (-(136 / 100000)) ≤ M := by
    have := schedule_dPow_le_one hM1.le (x := -(136 / 100000)) (by norm_num)
    nlinarith
  have hJ2 : 2 ≤ cenJ C₁ R M := by
    by_contra hcon
    have h1 : cenJ C₁ R M = 1 := by omega
    have := spec.2.1
    rw [h1, schedule_levelTime_one] at this
    linarith
  obtain ⟨k, hk⟩ : ∃ k, cenJ C₁ R M = k + 2 := ⟨cenJ C₁ R M - 2, by omega⟩
  obtain ⟨-, hge, hlt⟩ := spec
  rw [hk] at hge hlt ⊢
  have hlt1 := hlt (k + 1) (by omega) (by omega)
  have hT := schedule_levelTime_succ_succ C₁ R M k
  have hTlt : levelTime C₁ R M (k + 2) < R * (M * dPow M (-(136 / 100000))) := by
    rw [hT]
    exact mul_lt_mul_of_pos_left hlt1 (by linarith)
  have hLpos : 0 < lastTime M := by
    unfold lastTime
    exact mul_pos hM0 (schedule_dPow_pos hM0 _)
  have hθL : dPow M (-(126 / 100000)) * lastTime M = M * dPow M (-(136 / 100000)) := by
    unfold lastTime
    rw [schedule_dPow_mul_mul_dPow hM0]
    norm_num
  have hy1 : 1 ≤ dPow M (135 / 100000) := schedule_one_le_dPow hM1.le (by norm_num)
  have hHfl : 1 ≤ ⌊dPow M (135 / 100000)⌋₊ := (Nat.one_le_floor_iff _).2 hy1
  have hHge : 1 ≤ (listBlock M : ℝ) := by
    unfold listBlock
    exact_mod_cast hHfl
  have hHle : (listBlock M : ℝ) ≤ dPow M (135 / 100000) := by
    unfold listBlock
    exact Nat.floor_le (by linarith)
  have hHhalf : dPow M (135 / 100000) / 2 ≤ (listBlock M : ℝ) := schedule_half_le_floor hy1
  have hx1 : 1 ≤ ε * levelTime C₁ R M (k + 2) / 10 := by
    have : C₁ * Real.log M < levelTime C₁ R M (k + 2) := lt_of_lt_of_le hB hge
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hfx : ε * levelTime C₁ R M (k + 2) / 10 / 2 ≤ (listCount ε C₁ R M (k + 2) : ℝ) :=
    schedule_half_le_floor hx1
  have hfx' : (listCount ε C₁ R M (k + 2) : ℝ) ≤ ε * levelTime C₁ R M (k + 2) / 10 := by
    unfold listCount
    exact Nat.floor_le (by
      have : 0 < levelTime C₁ R M (k + 2) := by linarith [hx1, hε]
      positivity)
  have hθy : M * dPow M (-(136 / 100000)) * dPow M (135 / 100000) =
      M * dPow M (-(1 / 100000)) := by
    rw [mul_assoc, schedule_dPow_add hM0]
    norm_num
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- J ≤ 1 + Λ / log R
    have hlogR : 0 < Real.log R := Real.log_pos hR
    have h1 : levelTime C₁ R M (k + 1) < M := lt_of_lt_of_le hlt1 hθ
    have h2 : R ^ (k + 1) < M := by
      have e : levelTime C₁ R M (k + 1) = C₁ * Real.log M * R ^ k := by
        unfold levelTime
        simp
      rw [e] at h1
      have h3 : C₁ * Real.log M * R ^ (k + 1) < R * M := by
        calc C₁ * Real.log M * R ^ (k + 1) = R * (C₁ * Real.log M * R ^ k) := by ring
          _ < R * M := mul_lt_mul_of_pos_left h1 (by linarith)
      have h4 : R * M ≤ C₁ * Real.log M * M := by nlinarith
      have h5 : C₁ * Real.log M * R ^ (k + 1) < C₁ * Real.log M * M := lt_of_lt_of_le h3 h4
      exact lt_of_mul_lt_mul_left h5 hCΛ.le
    have h6 : ((k + 1 : ℕ) : ℝ) * Real.log R ≤ Real.log M := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2.le
    push_cast at h6 ⊢
    have h7 : (k : ℝ) + 1 ≤ Real.log M / Real.log R := (le_div_iff₀ hlogR).2 h6
    linarith
  · -- n_1 ≥ 1
    unfold listCount
    rw [Nat.one_le_floor_iff, schedule_levelTime_one]
    linarith
  · -- lower bound of T_J / T
    rw [le_div_iff₀ hLpos, hθL]
    exact hge
  · -- upper bound of T_J / T
    rw [div_lt_iff₀ hLpos]
    have : R * dPow M (-(126 / 100000)) * lastTime M =
        R * (dPow M (-(126 / 100000)) * lastTime M) := by ring
    rw [this, hθL]
    exact hTlt
  · -- k_J lower bound
    unfold listLen
    push_cast
    have hnn : 0 ≤ ε * levelTime C₁ R M (k + 2) / 10 / 2 := by linarith
    calc ε / 40 * M * dPow M (-(1 / 100000))
        = ε / 40 * (M * dPow M (-(136 / 100000)) * dPow M (135 / 100000)) := by rw [hθy]; ring
      _ ≤ ε / 40 * (levelTime C₁ R M (k + 2) * dPow M (135 / 100000)) := by
          have := mul_le_mul_of_nonneg_right hge (schedule_dPow_pos hM0 (135 / 100000)).le
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = (ε * levelTime C₁ R M (k + 2) / 10 / 2) * (dPow M (135 / 100000) / 2) := by ring
      _ ≤ (listCount ε C₁ R M (k + 2) : ℝ) * (listBlock M : ℝ) :=
          mul_le_mul hfx hHhalf (by positivity) (by linarith)
  · -- k_J upper bound
    unfold listLen
    push_cast
    have hxnn : 0 ≤ ε * levelTime C₁ R M (k + 2) / 10 := by linarith
    calc (listCount ε C₁ R M (k + 2) : ℝ) * (listBlock M : ℝ)
        ≤ (ε * levelTime C₁ R M (k + 2) / 10) * dPow M (135 / 100000) :=
          mul_le_mul hfx' hHle (by linarith) hxnn
      _ ≤ (ε * (R * (M * dPow M (-(136 / 100000)))) / 10) * dPow M (135 / 100000) := by
          apply mul_le_mul_of_nonneg_right _ (schedule_dPow_pos hM0 _).le
          have := mul_le_mul_of_nonneg_left hTlt.le hε.le
          linarith
      _ = ε * R / 10 * (M * dPow M (-(136 / 100000)) * dPow M (135 / 100000)) := by ring
      _ = ε * R / 10 * M * dPow M (-(1 / 100000)) := by rw [hθy]; ring
  · -- U_J
    have hne : ¬ levelTime C₁ R M (k + 2) ≤ M ^ (4 / 10 : ℝ) := by
      rw [not_le]
      calc M ^ (4 / 10 : ℝ) < M ^ (1 + (-(136 / 100000) : ℝ) / 10000) :=
            Real.rpow_lt_rpow_of_exponent_lt hM1 (by norm_num)
        _ = M * dPow M (-(136 / 100000)) := (schedule_mul_dPow_eq_rpow hM0 _).symm
        _ ≤ levelTime C₁ R M (k + 2) := hge
    unfold cenU
    simp only [hne, ↓reduceIte]
  · -- n_* lower bound
    unfold lastCount
    have hHpos : 0 < (listBlock M : ℝ) := by linarith
    have hxs : M * dPow M (-(155 / 100000)) ≤
        M * dPow M (-(2 / 10000)) / (listBlock M : ℝ) := by
      rw [le_div_iff₀ hHpos]
      have e : M * dPow M (-(2 / 10000)) =
          M * dPow M (-(155 / 100000)) * dPow M (135 / 100000) := by
        rw [mul_assoc, schedule_dPow_add hM0]
        norm_num
      rw [e]
      have hd := schedule_dPow_pos hM0 (-(155 / 100000))
      exact mul_le_mul_of_nonneg_left hHle (by positivity)
    have := Nat.lt_floor_add_one (M * dPow M (-(2 / 10000)) / (listBlock M : ℝ))
    linarith
  · -- n_* upper bound
    unfold lastCount
    have hHpos : 0 < (listBlock M : ℝ) := by linarith
    have hnn : 0 ≤ M * dPow M (-(2 / 10000)) / (listBlock M : ℝ) := by
      have := schedule_dPow_pos hM0 (-(2 / 10000))
      positivity
    refine le_trans (Nat.floor_le hnn) ?_
    rw [div_le_iff₀ hHpos]
    have e : M * dPow M (-(2 / 10000)) =
        M * dPow M (-(155 / 100000)) * dPow M (135 / 100000) := by
      rw [mul_assoc, schedule_dPow_add hM0]
      norm_num
    rw [e]
    have hd := schedule_dPow_pos hM0 (-(155 / 100000))
    nlinarith [mul_pos hM0 hd]

/-- `r_h = D^{-.00006} k_h`, the identity of (34.3) [trn:rank]. -/
theorem pathRank_eq (cp C₁ R : ℝ) {M : ℝ} (hM : 0 < M) (l : ℕ) :
    pathRank cp C₁ R M l = dPow M (-(6 / 100000)) * pathLen cp C₁ R M l := by
  unfold pathRank pathU
  rw [← mul_assoc, schedule_dPow_add hM]
  norm_num

/-- Rows S4–S6 and F2 of (34.4) [trn:rounds] and (34.5) [trn:margins]: `H ≥ 2`, `k_1 ≥ 1`,
`j = t_N ∈ [M D^{-.01}, R_* M D^{-.01})`, `a_s² t_s ≥ M D^{-.05}`,
`R_s^test ≥ (c_3/1000) D^{.01002} k_*`, and `t_{s+1}/W_s = D^{-.00002}`. -/
theorem path_schedule_eventually {cp C₁ R c₃ : ℝ} (hcp : 0 < cp) (hC₁ : 0 < C₁) (hR : 1 < R)
    (hc₃ : 0 < c₃) :
    ∀ᶠ M in atTop,
      2 ≤ pathH C₁ R M ∧ 1 ≤ pathLen cp C₁ R M 1 ∧
      M * dPow M (-(1 / 100)) ≤ pathJ C₁ R M ∧ pathJ C₁ R M < R * M * dPow M (-(1 / 100)) ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ 500 →
        M * dPow M (-(5 / 100)) ≤ roundA M s ^ 2 * roundTime C₁ R M s ∧
        c₃ / 1000 * dPow M (1002 / 100000) * termLen M ≤ roundRtest c₃ C₁ R M s) ∧
      ∀ s : ℕ, roundTime C₁ R M (s + 1) / roundW C₁ R M s = dPow M (-(2 / 100000)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    schedule_eventually_mul_log_lt (c := C₁) (x := -(4 / 100)) (by norm_num),
    schedule_eventually_le_mul_log (mul_pos hcp hC₁) 1] with M hM1 hB hD
  have hM0 : 0 < M := by linarith
  have hΛ : 0 < Real.log M := Real.log_pos hM1
  have hCΛ : 0 < C₁ * Real.log M := mul_pos hC₁ hΛ
  have spec : 1 ≤ pathH C₁ R M ∧
      M * dPow M (-(4 / 100)) ≤ levelTime C₁ R M (pathH C₁ R M) ∧
      ∀ l : ℕ, 1 ≤ l → l < pathH C₁ R M →
        levelTime C₁ R M l < M * dPow M (-(4 / 100)) :=
    firstLevel_spec hCΛ hR
  have hH2 : 2 ≤ pathH C₁ R M := by
    by_contra hcon
    have h1 : pathH C₁ R M = 1 := by omega
    have := spec.2.1
    rw [h1, schedule_levelTime_one] at this
    linarith
  obtain ⟨k, hk⟩ : ∃ k, pathH C₁ R M = k + 2 := ⟨pathH C₁ R M - 2, by omega⟩
  obtain ⟨-, hge, hlt⟩ := spec
  rw [hk] at hge hlt
  have hlt1 := hlt (k + 1) (by omega) (by omega)
  have hTlt : levelTime C₁ R M (k + 2) < R * (M * dPow M (-(4 / 100))) := by
    rw [schedule_levelTime_succ_succ]
    exact mul_lt_mul_of_pos_left hlt1 (by linarith)
  rw [← hk] at hge hTlt
  have hθpos : 0 < M * dPow M (-(4 / 100)) := mul_pos hM0 (schedule_dPow_pos hM0 _)
  have hTpos : 0 < levelTime C₁ R M (pathH C₁ R M) := lt_of_lt_of_le hθpos hge
  have hJ : pathJ C₁ R M = levelTime C₁ R M (pathH C₁ R M) * dPow M (3 / 100) := by
    unfold pathJ roundTime
    congr 2
    norm_num
  have hθ3 : M * dPow M (-(4 / 100)) * dPow M (3 / 100) = M * dPow M (-(1 / 100)) := by
    rw [mul_assoc, schedule_dPow_add hM0]
    norm_num
  have hd3 := schedule_dPow_pos hM0 (3 / 100)
  refine ⟨hH2, ?_, ?_, ?_, ?_, ?_⟩
  · -- k_1 ≥ 1
    unfold pathLen
    rw [Nat.one_le_floor_iff, schedule_levelTime_one]
    linarith
  · -- j lower bound
    rw [hJ, ← hθ3]
    exact mul_le_mul_of_nonneg_right hge hd3.le
  · -- j upper bound
    rw [hJ]
    calc levelTime C₁ R M (pathH C₁ R M) * dPow M (3 / 100)
        < R * (M * dPow M (-(4 / 100))) * dPow M (3 / 100) :=
          mul_lt_mul_of_pos_right hTlt hd3
      _ = R * M * dPow M (-(1 / 100)) := by rw [mul_assoc R, hθ3]; ring
  · intro s hs1 hs2
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hs2' : (s : ℝ) ≤ 500 := by exact_mod_cast hs2
    refine ⟨?_, ?_⟩
    · rw [schedule_roundA_sq_mul_roundTime hM0]
      calc M * dPow M (-(5 / 100))
          = M * dPow M (-(4 / 100)) * dPow M (-(1 / 100)) := by
            rw [mul_assoc, schedule_dPow_add hM0]
            norm_num
        _ ≤ levelTime C₁ R M (pathH C₁ R M) * dPow M (-(2 / 100000 * s)) :=
            mul_le_mul hge (schedule_dPow_mono hM1.le (by linarith))
              (schedule_dPow_pos hM0 _).le hTpos.le
    · have hroundR : roundRtest c₃ C₁ R M s =
          c₃ / 1000 * (levelTime C₁ R M (pathH C₁ R M) * dPow M (2 / 100000 * s)) := by
        unfold roundRtest
        rw [mul_assoc c₃, schedule_roundA_mul_roundTime hM0]
        ring
      rw [hroundR]
      have hfl : (termLen M : ℝ) ≤ M * dPow M (-(5 / 100)) := by
        unfold termLen
        exact Nat.floor_le (mul_nonneg hM0.le (schedule_dPow_pos hM0 _).le)
      have hd := schedule_dPow_pos hM0 (1002 / 100000)
      calc c₃ / 1000 * dPow M (1002 / 100000) * (termLen M : ℝ)
          ≤ c₃ / 1000 * dPow M (1002 / 100000) * (M * dPow M (-(5 / 100))) :=
            mul_le_mul_of_nonneg_left hfl (by positivity)
        _ = c₃ / 1000 * (M * dPow M (-(4 / 100)) * dPow M (2 / 100000)) := by
            have e1 : dPow M (1002 / 100000) * (M * dPow M (-(5 / 100))) =
                M * dPow M (-(3998 / 100000)) := by
              rw [schedule_dPow_mul_mul_dPow hM0]
              norm_num
            have e2 : M * dPow M (-(4 / 100)) * dPow M (2 / 100000) =
                M * dPow M (-(3998 / 100000)) := by
              rw [mul_assoc, schedule_dPow_add hM0]
              norm_num
            rw [e2, mul_assoc, e1]
        _ ≤ c₃ / 1000 * (levelTime C₁ R M (pathH C₁ R M) * dPow M (2 / 100000 * s)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hge (schedule_dPow_mono hM1.le (by linarith))
              (schedule_dPow_pos hM0 _).le hTpos.le
  · intro s
    exact schedule_roundTime_succ_div hM0 hTpos s

end Anderson2D.Sharp
