module

public import Anderson2D.Source.Defs
public import Anderson2D.Regrade.Params
public import Anderson2D.Return.ListCount
public import Anderson2D.Sharp.ScheduleRows

/-!
# The scales of the lists

(25.1) [low:A:1], (25.2) [low:A:2] for all levels and the last family, the losses of §§25.4 and
25.7 and the scales of (25.10) [low:A:10].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Lists Anderson2D.Stage Anderson2D.Regrade Anderson2D.Sharp

noncomputable section

namespace Anderson2D.RLists

/-- `h₀ = ⌊H log 𝔪⌋`; at `η_f = 0` this is `listStep`. -/
def stepM (M η : ℝ) : ℕ := ⌊(listBlock M : ℝ) * Real.log (massM M η)⌋₊

/-! ### Powers of `D` -/

/-- `D^x = M^{x/10^4}` for `M > 0`. -/
private theorem dPow_rpow {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

/-- `D^x > 0`. -/
private theorem dPow_pos' {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x := by
  rw [dPow_rpow hM]
  exact Real.rpow_pos_of_pos hM _

/-- `D^x D^y = D^{x+y}`. -/
private theorem dPow_add' {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * dPow M y = dPow M (x + y) := by
  rw [dPow_rpow hM, dPow_rpow hM, dPow_rpow hM, ← Real.rpow_add hM]
  congr 1
  ring

/-- `D^x` is nondecreasing in `x` for `M ≥ 1`. -/
private theorem dPow_mono' {M : ℝ} (hM : 1 ≤ M) {x y : ℝ} (h : x ≤ y) :
    dPow M x ≤ dPow M y := by
  have hM0 : 0 < M := by linarith
  rw [dPow_rpow hM0, dPow_rpow hM0]
  exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)

/-- `D^0 = 1`. -/
private theorem dPow_zero' {M : ℝ} (hM : 0 < M) : dPow M 0 = 1 := by
  rw [dPow_rpow hM]
  simp

/-- `M = D^{10^4}`. -/
private theorem dPow_top {M : ℝ} (hM : 0 < M) : dPow M 10000 = M := by
  rw [dPow_rpow hM]
  norm_num

/-- `D^x D^{-x} = 1`. -/
private theorem dPow_neg_mul {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M (-x) * dPow M x = 1 := by
  rw [dPow_add' hM, neg_add_cancel, dPow_zero' hM]

/-- `D^{-x} ≤ c` once `c⁻¹ ≤ D^x`, in the form `1 ≤ c D^x`. -/
private theorem dPow_neg_le {M c x : ℝ} (hM : 0 < M) (h : 1 ≤ c * dPow M x) :
    dPow M (-x) ≤ c := by
  have h1 := mul_le_mul_of_nonneg_left h (dPow_pos' hM (-x)).le
  have h2 : dPow M (-x) * (c * dPow M x) = c := by
    rw [mul_left_comm, dPow_neg_mul hM, mul_one]
  rwa [mul_one, h2] at h1

/-- The base `D` of §24 is the base of `dPow`. -/
private theorem baseD_rpow (M x : ℝ) : baseD M ^ x = dPow M x := by
  have : baseD M = Transmission.transD M := by
    unfold baseD Transmission.transD
    norm_num
  rw [this]
  rfl

/-- `c log³ M ≤ D^a` for all large `M`, `a > 0`. -/
private theorem eventually_log_cube (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in Filter.atTop, c * Real.log M ^ 3 ≤ dPow M a := by
  have hb : 0 < a / 10000 := by positivity
  have hc : 0 < 1 / (|c| + 1) := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hb).def hc
  filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with M h1 hM1
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := (Real.log_pos hM1).le
  have h3 : Real.log M ^ (3 : ℝ) = Real.log M ^ 3 := by
    exact_mod_cast Real.rpow_natCast (Real.log M) 3
  have hP : 0 < M ^ (a / 10000) := Real.rpow_pos_of_pos hM0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h3, abs_of_pos hP,
    abs_of_nonneg (pow_nonneg hΛ 3)] at h1
  have h4 : c * Real.log M ^ 3 ≤ (|c| + 1) * Real.log M ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (pow_nonneg hΛ 3)
  have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ |c| + 1 by positivity)
  have h6 : (|c| + 1) * (1 / (|c| + 1) * M ^ (a / 10000)) = M ^ (a / 10000) := by
    field_simp
  rw [dPow_rpow hM0]
  linarith

/-! ### The block length, the step and the last family -/

/-- `Λ ≥ 3` and `4 ≤ D^{.00135}` for all large `M`, with `D^{.00135}/2 ≤ H ≤ D^{.00135}`. -/
private theorem eventually_block : ∀ᶠ M : ℝ in Filter.atTop, 1 < M ∧ 3 ≤ Real.log M ∧
    4 ≤ dPow M (135 / 100000) ∧ dPow M (135 / 100000) / 2 ≤ (listBlock M : ℝ) ∧
    (listBlock M : ℝ) ≤ dPow M (135 / 100000) ∧ 2 ≤ listBlock M := by
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 3,
    eventually_log_cube 4 (a := 135 / 100000) (by norm_num)] with M hM1 hΛ h4
  have hM0 : 0 < M := by linarith
  have h4' : 4 ≤ dPow M (135 / 100000) := by
    have : (1 : ℝ) ≤ Real.log M ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have hle : (listBlock M : ℝ) ≤ dPow M (135 / 100000) :=
    Nat.floor_le (dPow_pos' hM0 _).le
  have hlt : dPow M (135 / 100000) < (listBlock M : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (2 : ℝ) ≤ listBlock M := by linarith
  exact ⟨hM1, hΛ, h4', by linarith, hle, by exact_mod_cast h2⟩

/-- `2H ≤ h ≤ H log 𝔪 ≤ HΛ` for `0 ≤ η_f ≤ M⁻¹`. -/
private theorem step_rows {M η : ℝ} (hM1 : 1 < M) (hΛ : 3 ≤ Real.log M) (h0 : 0 ≤ η)
    (h1 : η ≤ M⁻¹) :
    2 * listBlock M ≤ stepM M η ∧
      (stepM M η : ℝ) ≤ listBlock M * Real.log (massM M η) ∧
      (stepM M η : ℝ) ≤ listBlock M * Real.log M := by
  have hM0 : 0 < M := by linarith
  obtain ⟨hlo, hhi⟩ := massM_bounds hM1.le h0 h1
  have hm0 : 0 < massM M η := by linarith
  have hlogm : 2 ≤ Real.log (massM M η) := by
    have h2 := Real.log_le_log (by linarith : (0 : ℝ) < M / 2) hlo
    rw [Real.log_div hM0.ne' two_ne_zero] at h2
    have := Real.log_two_lt_d9
    linarith
  have hlogM : Real.log (massM M η) ≤ Real.log M := Real.log_le_log hm0 hhi
  have hH : (0 : ℝ) ≤ listBlock M := Nat.cast_nonneg _
  have hfl : (stepM M η : ℝ) ≤ listBlock M * Real.log (massM M η) :=
    Nat.floor_le (mul_nonneg hH (by linarith))
  refine ⟨?_, hfl, hfl.trans (mul_le_mul_of_nonneg_left hlogM hH)⟩
  refine Nat.le_floor ?_
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hlogm hH

/-- `n_* ≥ 1` and `M D^{-.0002}/2 ≤ k_* ≤ M D^{-.0002}`. -/
private theorem last_rows {M : ℝ} (hM1 : 1 < M) (h4 : 4 ≤ dPow M (135 / 100000))
    (hHlo : dPow M (135 / 100000) / 2 ≤ (listBlock M : ℝ))
    (hHhi : (listBlock M : ℝ) ≤ dPow M (135 / 100000)) :
    1 ≤ lastCount M ∧ M * dPow M (-(2 / 10000)) / 2 ≤ (lastCount M : ℝ) * listBlock M ∧
      (lastCount M : ℝ) * listBlock M ≤ M * dPow M (-(2 / 10000)) := by
  have hM0 : 0 < M := by linarith
  have hH : (0 : ℝ) < listBlock M := by linarith
  have hx : 2 * dPow M (135 / 100000) ≤ M * dPow M (-(2 / 10000)) := by
    have h1 : 2 * dPow M (135 / 100000) ≤ dPow M (135 / 100000) * dPow M (135 / 100000) :=
      mul_le_mul_of_nonneg_right (by linarith) (dPow_pos' hM0 _).le
    have h2 : M * dPow M (-(2 / 10000)) = dPow M (10000 + -(2 / 10000)) := by
      rw [← dPow_add' hM0, dPow_top hM0]
    rw [dPow_add' hM0] at h1
    rw [h2]
    exact h1.trans (dPow_mono' hM1.le (by norm_num))
  have hq : 1 ≤ M * dPow M (-(2 / 10000)) / (listBlock M : ℝ) := by
    rw [le_div_iff₀ hH]
    linarith [dPow_pos' hM0 (135 / 100000)]
  have hup : (lastCount M : ℝ) ≤ M * dPow M (-(2 / 10000)) / (listBlock M : ℝ) :=
    Nat.floor_le (le_trans zero_le_one hq)
  have hlt : M * dPow M (-(2 / 10000)) / (listBlock M : ℝ) < (lastCount M : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [le_div_iff₀ hH] at hup
  rw [div_lt_iff₀ hH] at hlt
  refine ⟨Nat.le_floor (by exact_mod_cast hq), ?_, hup⟩
  nlinarith

/-! ### The levels -/

/-- The times `T_l` of (25.1) [low:A:1] are nondecreasing in `l`. -/
private theorem time_mono {C₁ R M : ℝ} (hC : 0 ≤ C₁ * Real.log M) (hR : 1 ≤ R) {l m : ℕ}
    (h : l ≤ m) : levelTime C₁ R M l ≤ levelTime C₁ R M m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) hC

/-- `Λ ≤ T_l` for `C₁ ≥ 1`. -/
private theorem log_le_time {C₁ R M : ℝ} (hC : 1 ≤ C₁) (hR : 1 ≤ R) (hΛ : 0 ≤ Real.log M)
    (l : ℕ) : Real.log M ≤ levelTime C₁ R M l := by
  unfold levelTime
  have h1 : Real.log M ≤ C₁ * Real.log M := le_mul_of_one_le_left hΛ hC
  exact h1.trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hΛ) (one_le_pow₀ hR))

/-- `n_1 ≤ n_l ≤ n_J` for `1 ≤ l ≤ J`. -/
private theorem count_mono {ε C₁ R M : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C₁ * Real.log M) (hR : 1 ≤ R)
    {l m : ℕ} (h : l ≤ m) : listCount ε C₁ R M l ≤ listCount ε C₁ R M m := by
  unfold listCount
  exact Nat.floor_le_floor (by
    have := mul_le_mul_of_nonneg_left (time_mono hC hR h) hε
    linarith)

/-- `Σ_{l ≤ J} T_l ≤ T_J R/(R−1)` for `J ≥ 1`. -/
private theorem time_sum_le {C₁ R M : ℝ} (hC : 0 ≤ C₁ * Real.log M) (hR : 1 < R) {J : ℕ}
    (hJ : 1 ≤ J) :
    ∑ l ∈ Finset.Icc 1 J, levelTime C₁ R M l ≤ levelTime C₁ R M J * (R / (R - 1)) := by
  have hR1 : 0 < R - 1 := by linarith
  have hgeom : ∀ n : ℕ, (∑ l ∈ Finset.Icc 1 n, R ^ (l - 1)) * (R - 1) = R ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih, Nat.add_sub_cancel, pow_succ]
      ring
  have hpow : R ^ J = R ^ (J - 1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel hJ]
  have h1 : ∑ l ∈ Finset.Icc 1 J, R ^ (l - 1) ≤ R ^ (J - 1) * (R / (R - 1)) := by
    rw [mul_div_assoc', le_div_iff₀ hR1, hgeom, ← hpow]
    linarith
  unfold levelTime
  rw [← Finset.mul_sum, mul_assoc (C₁ * Real.log M)]
  exact mul_le_mul_of_nonneg_left h1 hC

/-- `U_l ≤ k_l D^{-.00006}` in both branches of (33.2) [low:I:2]. -/
private theorem cenU_le {ε C₁ R M : ℝ} (hM : 1 ≤ M) (l : ℕ) :
    cenU ε C₁ R M l ≤ (listLen ε C₁ R M l : ℝ) * dPow M (-(6 / 100000)) := by
  unfold cenU
  have h6 : dPow M (-(6 / 10000)) ≤ dPow M (-(6 / 100000)) := dPow_mono' hM (by norm_num)
  split_ifs
  · exact mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)
  · exact le_rfl

/-! ### The rows -/

/-- (25.1) [low:A:1], (25.2) [low:A:2] for every level `1 ≤ j ≤ J` and the last family: the lists
lie in the window of Proposition 12, `k_a ≤ 1000k`, `kΛ ≤ δM`, `diam ≤ Ck Λ`, the count per root,
and the block sizes that the extraction uses. -/
theorem cen_lists {ε C₁ R δ : ℝ} (hε : 0 < ε) (hC₁ : 1 < C₁) (hR : 1 < R) (hδ : 0 < δ) :
    ∀ᶠ M in Filter.atTop, ∀ η : ℝ, 0 ≤ η → η ≤ M⁻¹ → ∀ nn : ℕ,
      ((∃ j, 1 ≤ j ∧ j ≤ cenJ C₁ R M ∧ nn = listCount ε C₁ R M j) ∨ nn = lastCount M) →
      1 ≤ nn ∧ 2 ≤ listBlock M ∧ 2 * listBlock M ≤ stepM M η ∧
      Real.log (6 * (4 * ((stepM M η : ℝ) + 1) ^ 4) ^ nn) ≤ 6 * (1 + nn) * Real.log M ∧
      ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), IsListFrom root nn (stepM M η) (listBlock M) D →
        ListWin 0.0013 9e-6 (massM M η) (baseD M) nn (stepM M η) (listBlock M) D.length ∧
        nn * listBlock M ≤ 1000 * D.length ∧ D.length ≤ nn * listBlock M ∧
        D.length * Real.log M ≤ δ * M ∧
        (nn : ℝ) * (2 * stepM M η + 1) ≤ 200 * D.length * Real.log M := by
  have hC₀ : 0 < C₁ := by linarith
  filter_upwards [cen_schedule_eventually hε hC₀ hR, eventually_block,
    eventually_log_cube (ε * R / 5) (a := 1 / 1000000) (by norm_num),
    eventually_log_cube 2 (a := 191 / 1000000) (by norm_num),
    eventually_log_cube (ε * R / (10 * δ)) (a := 1 / 100000) (by norm_num),
    eventually_log_cube (1 / δ) (a := 2 / 10000) (by norm_num),
    eventually_log_cube 2 (a := 1) (by norm_num),
    eventually_log_cube 2 (a := 5 / 100000) (by norm_num)]
    with M hsched hblock hQ1 hQ2 hQ3 hQ4 hQ5 hQ6
  obtain ⟨-, -, hn1, -, -, -, hkJ, -, -, -⟩ := hsched
  obtain ⟨hM1, hΛ, h4, hHlo, hHhi, hH2⟩ := hblock
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hCΛ : 0 ≤ C₁ * Real.log M := (mul_pos hC₀ hΛ0).le
  have hΛ1 : (1 : ℝ) ≤ Real.log M ^ 3 := one_le_pow₀ (by linarith)
  have hΛ3 : Real.log M ≤ Real.log M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hR0 : 0 < R := by linarith
  have hHpos : (0 : ℝ) < listBlock M := by linarith
  -- a bound `c ≤ D^a` or `c Λ ≤ D^a` from `c Λ³ ≤ D^a`
  have hcube : ∀ c a : ℝ, 0 ≤ c → c * Real.log M ^ 3 ≤ dPow M a →
      c ≤ dPow M a ∧ c * Real.log M ≤ dPow M a := fun c a hc h =>
    ⟨(le_mul_of_one_le_right hc hΛ1).trans h, (mul_le_mul_of_nonneg_left hΛ3 hc).trans h⟩
  intro η h0 h1 nn hnn
  obtain ⟨hstep2, hstepm, hstepM⟩ := step_rows hM1 hΛ h0 h1
  obtain ⟨hlo, -⟩ := massM_bounds hM1.le h0 h1
  -- the three facts that depend on the family
  have hfam : 1 ≤ nn ∧ (nn : ℝ) * listBlock M ≤ M / 2 * dPow M (-(9 / 1000000)) ∧
      (nn : ℝ) * listBlock M * Real.log M ≤ δ * M := by
    have hd9 := dPow_pos' hM0 (-(9 / 1000000))
    rcases hnn with ⟨j, hj1, hj2, rfl⟩ | rfl
    · have hd5 := dPow_pos' hM0 (-(1 / 100000))
      have hk : (listCount ε C₁ R M j : ℝ) * listBlock M ≤
          ε * R / 10 * M * dPow M (-(1 / 100000)) := by
        refine le_trans ?_ hkJ
        unfold listLen
        push_cast
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast count_mono hε.le hCΛ hR.le hj2) hHpos.le
      refine ⟨hn1.trans (count_mono hε.le hCΛ hR.le hj1), ?_, ?_⟩
      · have h6 : ε * R / 10 * dPow M (-(1 / 1000000)) ≤ 1 / 2 := by
          have hq := (hcube _ _ (by positivity) hQ1).1
          have := mul_le_mul_of_nonneg_right hq (dPow_pos' hM0 (-(1 / 1000000))).le
          rw [mul_comm (dPow M (1 / 1000000)), dPow_neg_mul hM0] at this
          linarith
        have hsplit : dPow M (-(1 / 100000)) =
            dPow M (-(9 / 1000000)) * dPow M (-(1 / 1000000)) := by
          rw [dPow_add' hM0]
          norm_num
        calc (listCount ε C₁ R M j : ℝ) * listBlock M
            ≤ ε * R / 10 * M * dPow M (-(1 / 100000)) := hk
          _ = (ε * R / 10 * dPow M (-(1 / 1000000))) * (M * dPow M (-(9 / 1000000))) := by
              rw [hsplit]; ring
          _ ≤ 1 / 2 * (M * dPow M (-(9 / 1000000))) :=
              mul_le_mul_of_nonneg_right h6 (mul_pos hM0 hd9).le
          _ = M / 2 * dPow M (-(9 / 1000000)) := by ring
      · have h6 : ε * R / 10 * Real.log M ≤ δ * dPow M (1 / 100000) := by
          have hq := (hcube _ _ (by positivity) hQ3).2
          have e : ε * R / (10 * δ) * Real.log M = (ε * R / 10 * Real.log M) / δ := by
            field_simp
          rw [e, div_le_iff₀ hδ] at hq
          linarith
        calc (listCount ε C₁ R M j : ℝ) * listBlock M * Real.log M
            ≤ ε * R / 10 * M * dPow M (-(1 / 100000)) * Real.log M :=
              mul_le_mul_of_nonneg_right hk hΛ0.le
          _ = (ε * R / 10 * Real.log M) * (M * dPow M (-(1 / 100000))) := by ring
          _ ≤ (δ * dPow M (1 / 100000)) * (M * dPow M (-(1 / 100000))) :=
              mul_le_mul_of_nonneg_right h6 (mul_pos hM0 hd5).le
          _ = δ * M * (dPow M (-(1 / 100000)) * dPow M (1 / 100000)) := by ring
          _ = δ * M := by rw [dPow_neg_mul hM0, mul_one]
    · obtain ⟨hn, -, hk⟩ := last_rows hM1 h4 hHlo hHhi
      have hd2 := dPow_pos' hM0 (-(2 / 10000))
      refine ⟨hn, ?_, ?_⟩
      · have h6 : dPow M (-(191 / 1000000)) ≤ 1 / 2 := by
          refine dPow_neg_le hM0 ?_
          have := (hcube _ _ (by norm_num) hQ2).1
          linarith
        have hsplit : dPow M (-(2 / 10000)) =
            dPow M (-(9 / 1000000)) * dPow M (-(191 / 1000000)) := by
          rw [dPow_add' hM0]
          norm_num
        calc (lastCount M : ℝ) * listBlock M ≤ M * dPow M (-(2 / 10000)) := hk
          _ = dPow M (-(191 / 1000000)) * (M * dPow M (-(9 / 1000000))) := by
              rw [hsplit]; ring
          _ ≤ 1 / 2 * (M * dPow M (-(9 / 1000000))) :=
              mul_le_mul_of_nonneg_right h6 (mul_pos hM0 hd9).le
          _ = M / 2 * dPow M (-(9 / 1000000)) := by ring
      · have h6 : Real.log M ≤ δ * dPow M (2 / 10000) := by
          have hq := (hcube _ _ (by positivity) hQ4).2
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hδ] at hq
          linarith
        calc (lastCount M : ℝ) * listBlock M * Real.log M
            ≤ M * dPow M (-(2 / 10000)) * Real.log M := mul_le_mul_of_nonneg_right hk hΛ0.le
          _ ≤ M * dPow M (-(2 / 10000)) * (δ * dPow M (2 / 10000)) :=
              mul_le_mul_of_nonneg_left h6 (mul_pos hM0 hd2).le
          _ = δ * M * (dPow M (-(2 / 10000)) * dPow M (2 / 10000)) := by ring
          _ = δ * M := by rw [dPow_neg_mul hM0, mul_one]
  obtain ⟨hnn1, hkm, hkΛ⟩ := hfam
  have hnn0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  refine ⟨hnn1, hH2, hstep2, ?_, ?_⟩
  · -- the count per root
    have hh1 : (stepM M η : ℝ) + 1 ≤ M := by
      have hDH : 1 ≤ dPow M (135 / 100000) := by linarith
      have h2 : (stepM M η : ℝ) ≤ dPow M (135 / 100000) * Real.log M :=
        hstepM.trans (mul_le_mul_of_nonneg_right hHhi hΛ0.le)
      have h3 : Real.log M + 1 ≤ dPow M 1 := by
        have := (hcube _ _ (by norm_num) hQ5).2
        linarith
      calc (stepM M η : ℝ) + 1 ≤ dPow M (135 / 100000) * (Real.log M + 1) := by
            rw [mul_add, mul_one]; linarith
        _ ≤ dPow M (135 / 100000) * dPow M 1 :=
            mul_le_mul_of_nonneg_left h3 (dPow_pos' hM0 _).le
        _ = dPow M (135 / 100000 + 1) := dPow_add' hM0 _ _
        _ ≤ dPow M 10000 := dPow_mono' hM1.le (by norm_num)
        _ = M := dPow_top hM0
    have hh0 : (0 : ℝ) < (stepM M η : ℝ) + 1 := by positivity
    have hlh : Real.log ((stepM M η : ℝ) + 1) ≤ Real.log M := Real.log_le_log hh0 hh1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
      linarith
    have h4' : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have e : Real.log (6 * (4 * ((stepM M η : ℝ) + 1) ^ 4) ^ nn) =
        Real.log 6 + nn * (Real.log 4 + 4 * Real.log ((stepM M η : ℝ) + 1)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have h7 : (nn : ℝ) * (Real.log 4 + 4 * Real.log ((stepM M η : ℝ) + 1)) ≤
        nn * (6 * Real.log M) := mul_le_mul_of_nonneg_left (by linarith) hnn0
    rw [e]
    linarith
  · -- the rows of one list
    intro root D hD
    have hup : D.length ≤ nn * listBlock M := hD.length_le
    have hlow : nn * listBlock M ≤ 45 * D.length := hD.length_ge
    have hupR : (D.length : ℝ) ≤ nn * listBlock M := by exact_mod_cast hup
    have hlowR : (nn : ℝ) * listBlock M ≤ 45 * D.length := by exact_mod_cast hlow
    have hD0 : (0 : ℝ) ≤ D.length := Nat.cast_nonneg _
    refine ⟨⟨hnn1, ?_, hstepm, ?_⟩, by omega, hup, ?_, ?_⟩
    · -- `D^{.0013} ≤ H`
      rw [baseD_rpow]
      have e : (0.0013 : ℝ) = 13 / 10000 := by norm_num
      rw [e]
      have h5 : 2 ≤ dPow M (5 / 100000) := (hcube _ _ (by norm_num) hQ6).1
      have h2 : dPow M (13 / 10000) * dPow M (5 / 100000) = dPow M (135 / 100000) := by
        rw [dPow_add' hM0]
        norm_num
      have h3 := mul_le_mul_of_nonneg_left h5 (dPow_pos' hM0 (13 / 10000)).le
      linarith
    · -- `k ≤ 𝔪 D^{-9·10⁻⁶}`
      rw [baseD_rpow]
      have e : -(9e-6 : ℝ) = -(9 / 1000000) := by norm_num
      rw [e]
      exact (hupR.trans hkm).trans
        (mul_le_mul_of_nonneg_right hlo (dPow_pos' hM0 _).le)
    · exact (mul_le_mul_of_nonneg_right hupR hΛ0.le).trans hkΛ
    · have hHL : 1 ≤ (listBlock M : ℝ) * Real.log M := by
        have : (1 : ℝ) ≤ listBlock M := by exact_mod_cast (le_trans one_le_two hH2)
        exact one_le_mul_of_one_le_of_one_le this (by linarith)
      calc (nn : ℝ) * (2 * stepM M η + 1)
          ≤ nn * (3 * (listBlock M * Real.log M)) :=
            mul_le_mul_of_nonneg_left (by linarith) hnn0
        _ = 3 * ((nn : ℝ) * listBlock M) * Real.log M := by ring
        _ ≤ 3 * (45 * D.length) * Real.log M :=
            mul_le_mul_of_nonneg_right (by linarith) hΛ0.le
        _ ≤ 200 * D.length * Real.log M :=
            mul_le_mul_of_nonneg_right (by linarith) hΛ0.le

/-- The terminal rows of §25.4 and §25.7: the fractional loss `D^{.00005}(MD^{−.00035} +
n_*Λ)/k_*` of an eligible last list, and the rank
row `Σ_j D^{.00005}U_j ≤ δK`. -/
theorem cen_loss_rows {ε C₁ R B δ : ℝ} (hε : 0 < ε) (hC₁ : 1 < C₁) (hR : 1 < R) (hB : 0 < B)
    (hδ : 0 < δ) : ∀ᶠ M in Filter.atTop, ∀ K : ℝ, M / (2 * B * (1 + Real.log M)) ≤ K →
      dPow M (5 / 100000) * (M * dPow M (-(35 / 100000)) + lastCount M * Real.log M) / lastLen M ≤
        δ ∧
      ∑ j ∈ Finset.Icc 1 (cenJ C₁ R M), dPow M (5 / 100000) * cenU ε C₁ R M j ≤ δ * K ∧
      ∀ j, 1 ≤ j → j ≤ cenJ C₁ R M →
        dPow M (5 / 100000) * cenU ε C₁ R M j ≤ δ * listLen ε C₁ R M j := by
  have hC₀ : 0 < C₁ := by linarith
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  filter_upwards [cen_schedule_eventually hε hC₀ hR, eventually_block,
    eventually_log_cube (4 / δ) (a := 1 / 10000) (by norm_num),
    eventually_log_cube (4 / δ) (a := 13 / 10000) (by norm_num),
    eventually_log_cube (4 * B * (ε * R ^ 2 / (10 * (R - 1))) / δ) (a := 2 / 100000)
      (by norm_num),
    eventually_log_cube (1 / δ) (a := 1 / 100000) (by norm_num)]
    with M hsched hblock hQ1 hQ2 hQ3 hQ4
  obtain ⟨hJ2, -, -, -, hTJ, -, -, -, -, -⟩ := hsched
  obtain ⟨hM1, hΛ, h4, hHlo, hHhi, hH2⟩ := hblock
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hCΛ : 0 ≤ C₁ * Real.log M := (mul_pos hC₀ hΛ0).le
  have hΛ1 : (1 : ℝ) ≤ Real.log M ^ 3 := one_le_pow₀ (by linarith)
  have hΛ3 : Real.log M ≤ Real.log M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hHpos : (0 : ℝ) < listBlock M := by linarith
  have hd5 := dPow_pos' hM0 (5 / 100000)
  have h56 : dPow M (5 / 100000) * dPow M (-(6 / 100000)) = dPow M (-(1 / 100000)) := by
    rw [dPow_add' hM0]
    norm_num
  have hU : ∀ j, dPow M (5 / 100000) * cenU ε C₁ R M j ≤
      dPow M (-(1 / 100000)) * listLen ε C₁ R M j := by
    intro j
    calc dPow M (5 / 100000) * cenU ε C₁ R M j
        ≤ dPow M (5 / 100000) * ((listLen ε C₁ R M j : ℝ) * dPow M (-(6 / 100000))) :=
          mul_le_mul_of_nonneg_left (cenU_le hM1.le j) hd5.le
      _ = (dPow M (5 / 100000) * dPow M (-(6 / 100000))) * listLen ε C₁ R M j := by ring
      _ = dPow M (-(1 / 100000)) * listLen ε C₁ R M j := by rw [h56]
  intro K hK
  refine ⟨?_, ?_, ?_⟩
  · -- the terminal loss
    obtain ⟨hn1, hklo, -⟩ := last_rows hM1 h4 hHlo hHhi
    have hn0 : (0 : ℝ) < lastCount M := by exact_mod_cast hn1
    have hlen : (lastLen M : ℝ) = (lastCount M : ℝ) * listBlock M := by
      unfold lastLen
      push_cast
      ring
    have hkpos : (0 : ℝ) < (lastCount M : ℝ) * listBlock M := mul_pos hn0 hHpos
    rw [hlen, div_le_iff₀ hkpos, mul_add]
    have hfirst : dPow M (5 / 100000) * (M * dPow M (-(35 / 100000))) ≤
        δ / 2 * ((lastCount M : ℝ) * listBlock M) := by
      have h1 : dPow M (-(1 / 10000)) ≤ δ / 4 := by
        refine dPow_neg_le hM0 ?_
        have h2 := (le_mul_of_one_le_right (show (0 : ℝ) ≤ 4 / δ by positivity) hΛ1).trans hQ1
        rw [div_le_iff₀ hδ] at h2
        linarith
      have h3 : dPow M (5 / 100000) * dPow M (-(35 / 100000)) =
          dPow M (-(1 / 10000)) * dPow M (-(2 / 10000)) := by
        rw [dPow_add' hM0, dPow_add' hM0]
        norm_num
      have hx : 0 < M * dPow M (-(2 / 10000)) := mul_pos hM0 (dPow_pos' hM0 _)
      calc dPow M (5 / 100000) * (M * dPow M (-(35 / 100000)))
          = M * (dPow M (5 / 100000) * dPow M (-(35 / 100000))) := by ring
        _ = dPow M (-(1 / 10000)) * (M * dPow M (-(2 / 10000))) := by rw [h3]; ring
        _ ≤ δ / 4 * (M * dPow M (-(2 / 10000))) := mul_le_mul_of_nonneg_right h1 hx.le
        _ = δ / 2 * (M * dPow M (-(2 / 10000)) / 2) := by ring
        _ ≤ δ / 2 * ((lastCount M : ℝ) * listBlock M) :=
            mul_le_mul_of_nonneg_left hklo (by positivity)
    have hsecond : dPow M (5 / 100000) * ((lastCount M : ℝ) * Real.log M) ≤
        δ / 2 * ((lastCount M : ℝ) * listBlock M) := by
      have h1 : dPow M (5 / 100000) * Real.log M ≤ δ / 2 * (listBlock M : ℝ) := by
        have h2 : 4 / δ * Real.log M ≤ dPow M (13 / 10000) :=
          le_trans (mul_le_mul_of_nonneg_left hΛ3 (by positivity)) hQ2
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h2
        calc dPow M (5 / 100000) * Real.log M
            ≤ dPow M (5 / 100000) * (δ / 4 * dPow M (13 / 10000)) :=
              mul_le_mul_of_nonneg_left (by linarith) hd5.le
          _ = δ / 4 * (dPow M (5 / 100000) * dPow M (13 / 10000)) := by ring
          _ = δ / 4 * dPow M (135 / 100000) := by
              rw [dPow_add' hM0]
              norm_num
          _ ≤ δ / 4 * (2 * (listBlock M : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = δ / 2 * (listBlock M : ℝ) := by ring
      have h3 := mul_le_mul_of_nonneg_left h1 hn0.le
      linarith
    linarith
  · -- the rank row
    have hJ1 : 1 ≤ cenJ C₁ R M := le_trans one_le_two hJ2
    have hlast : lastTime M = M * dPow M (-(1 / 10000)) := rfl
    have hL : 0 < lastTime M := by
      rw [hlast]
      exact mul_pos hM0 (dPow_pos' hM0 _)
    have hTJ' : levelTime C₁ R M (cenJ C₁ R M) ≤ R * (M * dPow M (-(136 / 100000))) := by
      have h1 := (div_lt_iff₀ hL).1 hTJ
      have h2 : dPow M (-(126 / 100000)) * dPow M (-(1 / 10000)) =
          dPow M (-(136 / 100000)) := by
        rw [dPow_add' hM0]
        norm_num
      have h3 : R * dPow M (-(126 / 100000)) * lastTime M =
          R * (M * dPow M (-(136 / 100000))) := by
        rw [hlast, ← h2]
        ring
      linarith
    set c : ℝ := dPow M (-(1 / 100000)) * (ε / 10 * dPow M (135 / 100000)) with hc
    have hc0 : 0 ≤ c := by
      have h1 := (dPow_pos' hM0 (-(1 / 100000))).le
      have h2 := (dPow_pos' hM0 (135 / 100000)).le
      positivity
    have hterm : ∀ j, dPow M (5 / 100000) * cenU ε C₁ R M j ≤ c * levelTime C₁ R M j := by
      intro j
      have hT0 : 0 ≤ levelTime C₁ R M j := mul_nonneg hCΛ (pow_nonneg hR0.le _)
      have hn : (listCount ε C₁ R M j : ℝ) ≤ ε * levelTime C₁ R M j / 10 :=
        Nat.floor_le (div_nonneg (mul_nonneg hε.le hT0) (by norm_num))
      have hk : (listLen ε C₁ R M j : ℝ) ≤
          (ε * levelTime C₁ R M j / 10) * dPow M (135 / 100000) := by
        unfold listLen
        push_cast
        exact mul_le_mul hn hHhi hHpos.le (le_trans (Nat.cast_nonneg _) hn)
      refine (hU j).trans ?_
      refine (mul_le_mul_of_nonneg_left hk (dPow_pos' hM0 _).le).trans (le_of_eq ?_)
      rw [hc]
      ring
    have hsum : ∑ j ∈ Finset.Icc 1 (cenJ C₁ R M), dPow M (5 / 100000) * cenU ε C₁ R M j ≤
        c * (R * (M * dPow M (-(136 / 100000))) * (R / (R - 1))) := by
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      exact (time_sum_le hCΛ hR hJ1).trans
        (mul_le_mul_of_nonneg_right hTJ' (div_nonneg hR0.le hR1.le))
    have hexp : dPow M (-(1 / 100000)) * dPow M (135 / 100000) * dPow M (-(136 / 100000)) =
        dPow M (-(2 / 100000)) := by
      rw [dPow_add' hM0, dPow_add' hM0]
      norm_num
    set q : ℝ := ε * R ^ 2 / (10 * (R - 1)) with hq
    have hq0 : 0 ≤ q := by
      have := hε.le
      rw [hq]
      positivity
    have htot : c * (R * (M * dPow M (-(136 / 100000))) * (R / (R - 1))) =
        q * M * dPow M (-(2 / 100000)) := by
      rw [← hexp, hc, hq]
      field_simp
    have hA : 0 < 2 * B * (1 + Real.log M) := by positivity
    have hsmall : q * dPow M (-(2 / 100000)) * (2 * B * (1 + Real.log M)) ≤ δ := by
      have h1 : 2 * B * q * (1 + Real.log M) ≤ δ * dPow M (2 / 100000) := by
        have h2 : 4 * B * q / δ * Real.log M ≤ dPow M (2 / 100000) :=
          le_trans (mul_le_mul_of_nonneg_left hΛ3 (by positivity)) hQ3
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h2
        have h3 : 2 * B * q * (1 + Real.log M) ≤ 2 * B * q * (2 * Real.log M) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 (dPow_pos' hM0 (-(2 / 100000))).le
      have h5 : dPow M (-(2 / 100000)) * (δ * dPow M (2 / 100000)) = δ := by
        rw [mul_left_comm, dPow_neg_mul hM0, mul_one]
      linarith
    have hfin : q * M * dPow M (-(2 / 100000)) ≤ δ * (M / (2 * B * (1 + Real.log M))) := by
      rw [mul_div_assoc', le_div_iff₀ hA]
      have := mul_le_mul_of_nonneg_left hsmall hM0.le
      linarith
    exact (hsum.trans (le_of_eq htot)).trans
      (hfin.trans (mul_le_mul_of_nonneg_left hK hδ.le))
  · -- the rank row at one level
    intro j _ _
    have h1 : dPow M (-(1 / 100000)) ≤ δ := by
      refine dPow_neg_le hM0 ?_
      have h2 := (le_mul_of_one_le_right (show (0 : ℝ) ≤ 1 / δ by positivity) hΛ1).trans hQ4
      rw [div_le_iff₀ hδ] at h2
      linarith
    exact (hU j).trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))

/-- The scales of (25.10) [low:A:10]: at every level, with budget `U_j`, and at the last time. The
assigned part is `BΛM^{−.4}` per site, the later increments are at most `M^{−10}`. -/
theorem cen_diag_rows {ε C₁ R B δ : ℝ} (hε : 0 < ε) (hC₁ : 1 < C₁) (hR : 1 < R) (hB : 1 ≤ B)
    (hδ : 0 < δ) : ∀ᶠ M in Filter.atTop, ∀ η u : ℝ, 0 ≤ η → η ≤ M⁻¹ →
      |u| ≤ 3 * baseD M ^ (-(0.003 : ℝ)) →
      let h := (stepM M η : ℝ)
      (∀ j, 1 ≤ j → j ≤ cenJ C₁ R M → ∀ bZ : ℝ, 0 ≤ bZ →
        bZ ≤ Real.exp (-(levelTime C₁ R M j / 2)) →
        B * ((h + 1) ^ 2 * (Real.log M * M ^ (-(0.4 : ℝ)) + M ^ (-(10 : ℝ)) + |u| + bZ) +
          h * Real.sqrt (cenU ε C₁ R M j / (listCount ε C₁ R M j * M))) ≤ δ) ∧
      ∀ p : ℝ, 1 ≤ p → p ≤ 129 * M →
        B * ((h + 1) ^ 2 * (1 / Real.sqrt M + |u| + Real.exp (-(lastTime M / 2))) +
          h * Real.sqrt (p / (lastCount M * M))) ≤ δ := by
  have hC₀ : 0 < C₁ := by linarith
  have hB0 : 0 < B := by linarith
  filter_upwards [cen_schedule_eventually hε hC₀ hR, eventually_block,
    eventually_log_cube (25 * B / δ) (a := 3 / 10000) (by norm_num),
    eventually_log_cube 258 (a := 1) (by norm_num)]
    with M hsched hblock hQ1 hQ2
  obtain ⟨-, -, hn1, -, -, -, -, -, -, -⟩ := hsched
  obtain ⟨hM1, hΛ, h4, hHlo, hHhi, hH2⟩ := hblock
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hCΛ : 0 ≤ C₁ * Real.log M := (mul_pos hC₀ hΛ0).le
  have hΛ1 : (1 : ℝ) ≤ Real.log M ^ 3 := one_le_pow₀ (by linarith)
  have hHpos : (0 : ℝ) < listBlock M := by linarith
  have h258 : 258 ≤ dPow M 1 := (le_mul_of_one_le_right (by norm_num) hΛ1).trans hQ2
  -- the powers of `M` in the base `D`
  have hpow : ∀ a : ℝ, M ^ a = dPow M (10000 * a) := by
    intro a
    rw [dPow_rpow hM0]
    congr 1
    ring
  have hhalfexp : Real.exp (-(Real.log M / 2)) = dPow M (-5000) := by
    rw [dPow_rpow hM0, Real.rpow_def_of_pos hM0]
    congr 1
    ring
  have hexpT : ∀ T : ℝ, Real.log M ≤ T → Real.exp (-(T / 2)) ≤ dPow M (-(3 / 1000)) := by
    intro T hT
    refine (Real.exp_le_exp.2 (show -(T / 2) ≤ -(Real.log M / 2) by linarith)).trans ?_
    rw [hhalfexp]
    exact dPow_mono' hM1.le (by norm_num)
  intro η u h0 h1 hu h
  obtain ⟨-, -, hstepM⟩ := step_rows hM1 hΛ h0 h1
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  have hhle : h ≤ dPow M (135 / 100000) * Real.log M :=
    hstepM.trans (mul_le_mul_of_nonneg_right hHhi hΛ0.le)
  have hh1 : h + 1 ≤ 2 * (dPow M (135 / 100000) * Real.log M) := by
    have : 1 ≤ dPow M (135 / 100000) * Real.log M :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  have hu' : |u| ≤ 3 * dPow M (-(3 / 1000)) := by
    have e : -(0.003 : ℝ) = -(3 / 1000) := by norm_num
    rwa [baseD_rpow, e] at hu
  have hd3 := dPow_pos' hM0 (-(3 / 1000))
  have hdw := dPow_pos' hM0 (-(3 / 10000))
  -- the two kinds of terms
  have hsq : ∀ X c : ℝ, 0 ≤ X → 0 ≤ c → X ≤ c * dPow M (-(3 / 1000)) →
      (h + 1) ^ 2 * X ≤ 4 * c * Real.log M ^ 2 * dPow M (-(3 / 10000)) := by
    intro X c hX hc hXc
    have h2 : (h + 1) ^ 2 ≤ (2 * (dPow M (135 / 100000) * Real.log M)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hh1 2
    have h3 : dPow M (135 / 100000) ^ 2 * dPow M (-(3 / 1000)) = dPow M (-(3 / 10000)) := by
      rw [sq, dPow_add' hM0, dPow_add' hM0]
      norm_num
    calc (h + 1) ^ 2 * X
        ≤ (2 * (dPow M (135 / 100000) * Real.log M)) ^ 2 * (c * dPow M (-(3 / 1000))) :=
          mul_le_mul h2 hXc hX (sq_nonneg _)
      _ = 4 * c * Real.log M ^ 2 *
            (dPow M (135 / 100000) ^ 2 * dPow M (-(3 / 1000))) := by ring
      _ = 4 * c * Real.log M ^ 2 * dPow M (-(3 / 10000)) := by rw [h3]
  have hroot : ∀ y : ℝ, y ≤ dPow M (-(33 / 10000)) →
      h * Real.sqrt y ≤ Real.log M * dPow M (-(3 / 10000)) := by
    intro y hy
    have h2 : Real.sqrt y ≤ dPow M (-(165 / 100000)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨(dPow_pos' hM0 _).le, hy.trans (le_of_eq ?_)⟩
      rw [sq, dPow_add' hM0]
      norm_num
    have h3 : dPow M (135 / 100000) * dPow M (-(165 / 100000)) = dPow M (-(3 / 10000)) := by
      rw [dPow_add' hM0]
      norm_num
    calc h * Real.sqrt y
        ≤ (dPow M (135 / 100000) * Real.log M) * dPow M (-(165 / 100000)) :=
          mul_le_mul hhle h2 (Real.sqrt_nonneg _)
            (mul_nonneg (dPow_pos' hM0 _).le hΛ0.le)
      _ = Real.log M * (dPow M (135 / 100000) * dPow M (-(165 / 100000))) := by ring
      _ = Real.log M * dPow M (-(3 / 10000)) := by rw [h3]
  have hfinal : ∀ S : ℝ, S ≤ 25 * Real.log M ^ 3 * dPow M (-(3 / 10000)) → B * S ≤ δ := by
    intro S hS
    have h2 : 25 * B * Real.log M ^ 3 ≤ δ * dPow M (3 / 10000) := by
      have h3 := hQ1
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h3
      linarith
    have h4' := mul_le_mul_of_nonneg_left h2 hdw.le
    have h5 : dPow M (-(3 / 10000)) * (δ * dPow M (3 / 10000)) = δ := by
      rw [mul_left_comm, dPow_neg_mul hM0, mul_one]
    have h6 := mul_le_mul_of_nonneg_left hS hB0.le
    linarith
  have hΛ2 : Real.log M ^ 2 ≤ Real.log M ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hΛ13 : Real.log M ≤ Real.log M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨fun j hj1 _ bZ hbZ0 hbZ => ?_, fun p hp1 hp2 => ?_⟩
  · -- the ordinary levels
    have hnj : 1 ≤ listCount ε C₁ R M j := hn1.trans (count_mono hε.le hCΛ hR.le hj1)
    have hnj0 : (0 : ℝ) < listCount ε C₁ R M j := by exact_mod_cast hnj
    have hX0 : 0 ≤ Real.log M * M ^ (-(0.4 : ℝ)) + M ^ (-(10 : ℝ)) + |u| + bZ := by
      have h2 : 0 ≤ M ^ (-(0.4 : ℝ)) := (Real.rpow_pos_of_pos hM0 _).le
      have h3 : 0 ≤ M ^ (-(10 : ℝ)) := (Real.rpow_pos_of_pos hM0 _).le
      have := mul_nonneg hΛ0.le h2
      linarith [abs_nonneg u]
    have hX : Real.log M * M ^ (-(0.4 : ℝ)) + M ^ (-(10 : ℝ)) + |u| + bZ ≤
        (6 * Real.log M) * dPow M (-(3 / 1000)) := by
      have h2 : M ^ (-(0.4 : ℝ)) ≤ dPow M (-(3 / 1000)) := by
        rw [hpow]
        exact dPow_mono' hM1.le (by norm_num)
      have h3 : M ^ (-(10 : ℝ)) ≤ dPow M (-(3 / 1000)) := by
        rw [hpow]
        exact dPow_mono' hM1.le (by norm_num)
      have h5 : bZ ≤ dPow M (-(3 / 1000)) :=
        hbZ.trans (hexpT _ (log_le_time hC₁.le hR.le hΛ0.le j))
      have h6 := mul_le_mul_of_nonneg_left h2 hΛ0.le
      have h7 : (Real.log M + 5) * dPow M (-(3 / 1000)) ≤
          (6 * Real.log M) * dPow M (-(3 / 1000)) :=
        mul_le_mul_of_nonneg_right (by linarith) hd3.le
      linarith
    have hy : cenU ε C₁ R M j / (listCount ε C₁ R M j * M) ≤ dPow M (-(33 / 10000)) := by
      rw [div_le_iff₀ (mul_pos hnj0 hM0)]
      have hU := cenU_le (ε := ε) (C₁ := C₁) (R := R) hM1.le j
      have hlen : (listLen ε C₁ R M j : ℝ) = (listCount ε C₁ R M j : ℝ) * listBlock M := by
        unfold listLen
        push_cast
        ring
      have h2 : (listBlock M : ℝ) * dPow M (-(6 / 100000)) ≤ dPow M (-(33 / 10000)) * M := by
        have h3 : dPow M (135 / 100000) * dPow M (-(6 / 100000)) ≤
            dPow M (-(33 / 10000)) * dPow M 10000 := by
          rw [dPow_add' hM0, dPow_add' hM0]
          exact dPow_mono' hM1.le (by norm_num)
        rw [dPow_top hM0] at h3
        exact (mul_le_mul_of_nonneg_right hHhi (dPow_pos' hM0 _).le).trans h3
      have h4' := mul_le_mul_of_nonneg_left h2 hnj0.le
      rw [hlen] at hU
      linarith
    have hA := hsq _ (6 * Real.log M) hX0 (by positivity) hX
    have hR' := hroot _ hy
    refine hfinal _ ?_
    have h8 := mul_le_mul_of_nonneg_right hΛ13 hdw.le
    have e : 4 * (6 * Real.log M) * Real.log M ^ 2 * dPow M (-(3 / 10000)) =
        24 * (Real.log M ^ 3 * dPow M (-(3 / 10000))) := by ring
    linarith
  · -- the last time
    obtain ⟨hn, hklo, -⟩ := last_rows hM1 h4 hHlo hHhi
    have hn0 : (0 : ℝ) < lastCount M := by exact_mod_cast hn
    have hX0 : 0 ≤ 1 / Real.sqrt M + |u| + Real.exp (-(lastTime M / 2)) := by
      have h2 : 0 ≤ 1 / Real.sqrt M := one_div_nonneg.2 (Real.sqrt_nonneg _)
      linarith [abs_nonneg u, Real.exp_pos (-(lastTime M / 2))]
    have hX : 1 / Real.sqrt M + |u| + Real.exp (-(lastTime M / 2)) ≤
        5 * dPow M (-(3 / 1000)) := by
      have h2 : 1 / Real.sqrt M ≤ dPow M (-(3 / 1000)) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hM0.le, hpow]
        exact dPow_mono' hM1.le (by norm_num)
      have h3 : Real.exp (-(lastTime M / 2)) ≤ dPow M (-(3 / 1000)) := by
        refine hexpT _ ?_
        have h5 : Real.log M ≤ dPow M 1 := by
          have h6 : 258 * Real.log M ≤ dPow M 1 :=
            le_trans (mul_le_mul_of_nonneg_left hΛ13 (by norm_num)) hQ2
          linarith
        have h7 : lastTime M = dPow M (10000 + -(1 / 10000)) := by
          rw [← dPow_add' hM0, dPow_top hM0]
          rfl
        rw [h7]
        exact h5.trans (dPow_mono' hM1.le (by norm_num))
      linarith
    have hn129 : 129 ≤ dPow M (-(33 / 10000)) * lastCount M := by
      have h2 : 129 * dPow M (33 / 10000) ≤ (lastCount M : ℝ) := by
        refine le_of_mul_le_mul_right ?_ hHpos
        have h3 : 129 * dPow M (33 / 10000) * (listBlock M : ℝ) ≤
            129 * dPow M (33 / 10000) * dPow M (135 / 100000) :=
          mul_le_mul_of_nonneg_left hHhi
            (mul_nonneg (by norm_num) (dPow_pos' hM0 _).le)
        have h5 : 258 * dPow M (33 / 10000 + 135 / 100000) ≤
            M * dPow M (-(2 / 10000)) := by
          have h6 := mul_le_mul_of_nonneg_right h258
            (dPow_pos' hM0 (33 / 10000 + 135 / 100000)).le
          have h7 : M * dPow M (-(2 / 10000)) = dPow M (10000 + -(2 / 10000)) := by
            rw [← dPow_add' hM0, dPow_top hM0]
          rw [dPow_add' hM0 1] at h6
          rw [h7]
          exact h6.trans (dPow_mono' hM1.le (by norm_num))
        rw [mul_assoc 129 _ (dPow M (135 / 100000)), dPow_add' hM0] at h3
        linarith
      have h8 := mul_le_mul_of_nonneg_left h2 (dPow_pos' hM0 (-(33 / 10000))).le
      have h9 : dPow M (-(33 / 10000)) * (129 * dPow M (33 / 10000)) = 129 := by
        rw [mul_left_comm, dPow_neg_mul hM0, mul_one]
      linarith
    have hy : p / (lastCount M * M) ≤ dPow M (-(33 / 10000)) := by
      rw [div_le_iff₀ (mul_pos hn0 hM0)]
      have := mul_le_mul_of_nonneg_right hn129 hM0.le
      linarith
    have hA := hsq _ 5 hX0 (by norm_num) hX
    have hR' := hroot _ hy
    refine hfinal _ ?_
    have h8 := mul_le_mul_of_nonneg_right hΛ13 hdw.le
    have h9 := mul_le_mul_of_nonneg_right hΛ2 hdw.le
    have h10 : 0 ≤ Real.log M ^ 3 * dPow M (-(3 / 10000)) :=
      mul_nonneg (pow_nonneg hΛ0.le _) hdw.le
    linarith

end Anderson2D.RLists

end
