module

public import Anderson2D.Native.EntranceShift
public import Anderson2D.Native.History
public import Anderson2D.Sharp.ReturnTimes

/-!
# Parameter rows of the native evolution

The parameter rows of §40.1–40.3 as one eventual statement, uniform in the energy, the height
and the start time over the window of Proposition 19.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native
open Filter Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

/-- `1 + log M ≤ (1 + 1/t) M^t` for `M ≥ 1` and `t > 0`. -/
private theorem one_add_log_le_rpow_aux {M t : ℝ} (hM : 1 ≤ M) (ht : 0 < t) :
    1 + Real.log M ≤ (1 + 1 / t) * M ^ t := by
  have h1 : Real.log M ≤ M ^ t / t := Real.log_le_rpow_div (by linarith) ht
  have h2 : 1 ≤ M ^ t := Real.one_le_rpow hM ht.le
  have h3 : M ^ t / t = 1 / t * M ^ t := by ring
  nlinarith

/-- Every constant multiple of a power of `1 + log M` is eventually at most `M^a`, for `a > 0`. -/
private theorem eventually_poly_log_le (n : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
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
  have h1 := one_add_log_le_rpow_aux hM ht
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

/-- A constant multiple of a power of `1 + log M` is eventually at most `P = M^{1 - 5·10^{-9}}`. -/
private theorem eventually_poly_log_le_transP (n : ℕ) (C : ℝ) :
    ∀ᶠ M in atTop, C * (1 + Real.log M) ^ n ≤ Transmission.transP M := by
  filter_upwards [eventually_poly_log_le n (a := 1 - 5 / 10 ^ 9) (by norm_num) C,
    eventually_gt_atTop (0 : ℝ)] with M h hM
  rw [Transmission.transP_eq_rpow hM]
  exact h

/-- A constant multiple of a power of `1 + log M` is eventually at most `M`. -/
private theorem eventually_poly_log_le_self (n : ℕ) (C : ℝ) :
    ∀ᶠ M in atTop, C * (1 + Real.log M) ^ n ≤ M := by
  filter_upwards [eventually_poly_log_le n (a := 1) one_pos C] with M h
  simpa using h

/-- `A e^{-x} ≤ ε` once `A ≤ ε (1 + x)`, for `ε ≥ 0` and `x ≥ 0`. -/
private theorem mul_exp_neg_le {A ε x : ℝ} (hε : 0 ≤ ε) (hA : A ≤ ε * (1 + x)) :
    A * Real.exp (-x) ≤ ε := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : A ≤ ε * Real.exp x := hA.trans (mul_le_mul_of_nonneg_left h1 hε)
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  calc A * Real.exp (-x) ≤ ε * Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right h2 h4.le
    _ = ε * (Real.exp (-x) * Real.exp x) := by ring
    _ = ε := by rw [h3, mul_one]

/-- `e^{-x} < δ` once `1 < δ (1 + x)`, for `δ > 0`. -/
private theorem exp_neg_lt_of {δ x : ℝ} (hδ : 0 < δ) (h : 1 < δ * (1 + x)) :
    Real.exp (-x) < δ := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  have h5 : 1 < δ * Real.exp x := lt_of_lt_of_le h (mul_le_mul_of_nonneg_left h1 hδ.le)
  by_contra hcon
  have hcon := not_lt.1 hcon
  have := mul_le_mul_of_nonneg_right hcon (Real.exp_pos x).le
  nlinarith

/-- `e^{-i} = 𝔪 Y (η_f + r)` for the time `i` of (40.2) [ct:times], when `𝔪, Y > 0`. -/
private theorem exp_neg_markTime {M Y : ℝ} (hm : 0 < Transmission.trialMass M) (hY : 0 < Y) :
    Real.exp (-markTime M Y) =
      Transmission.trialMass M * Y * (Transmission.etaF M + markVar M) := by
  have hpos : 0 < Transmission.trialMass M * Y * (Transmission.etaF M + markVar M) := by
    have : 0 < Transmission.etaF M := Real.exp_pos _
    have : 0 < markVar M := Real.exp_pos _
    positivity
  unfold markTime
  rw [Real.exp_neg, Real.exp_log (by
    have := hpos
    change 0 < 1 / (Transmission.trialMass M * Y * (Transmission.etaF M + markVar M))
    positivity)]
  change (1 / (Transmission.trialMass M * Y * (Transmission.etaF M + markVar M)))⁻¹ = _
  rw [one_div, inv_inv]

/-- `e^{-T_g} = 𝔪 Y η_f` for the time `T_g` of (40.2) [ct:times], when `𝔪, Y > 0`. -/
private theorem exp_neg_obsTime {M Y : ℝ} (hm : 0 < Transmission.trialMass M) (hY : 0 < Y) :
    Real.exp (-obsTime .transmission M Y) = Transmission.trialMass M * Y * Transmission.etaF M := by
  have hpos : 0 < Transmission.trialMass M * Y * Transmission.etaF M := by
    have : 0 < Transmission.etaF M := Real.exp_pos _
    positivity
  unfold obsTime
  rw [Real.exp_neg, Real.exp_log (by
    change 0 < 1 / (Transmission.trialMass M * Y * Transmission.etaF M)
    positivity)]
  change (1 / (Transmission.trialMass M * Y * Transmission.etaF M))⁻¹ = _
  rw [one_div, inv_inv]

/-- The time `i` of (40.2) [ct:times] is at most `P/Λ = -log r`. -/
private theorem markTime_le {i u m Y η r : ℝ} (hi : Real.exp (-i) = m * Y * (η + r))
    (hr : r = Real.exp (-u)) (hη : 0 < η) (hmY : 1 ≤ m * Y) : i ≤ u := by
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have h1 : r ≤ m * Y * (η + r) := by
    have : 1 * (η + r) ≤ m * Y * (η + r) :=
      mul_le_mul_of_nonneg_right hmY (by linarith)
    linarith
  have h : Real.exp (-u) ≤ Real.exp (-i) := by
    rw [hi, ← hr]
    exact h1
  have := Real.exp_le_exp.1 h
  linarith

/-- The time `i` of (40.2) [ct:times] is at least `u / 2`, once `2 C Λ M ≤ e^{u/2}`. -/
private theorem markTime_ge {i u m Y η r M Λ Cκ : ℝ} (hi : Real.exp (-i) = m * Y * (η + r))
    (hr : r = Real.exp (-u)) (hηr : η ≤ r) (hη0 : 0 < η) (hm : m ≤ M) (hm0 : 0 < m)
    (hY0 : 0 < Y) (hY : Y ≤ Cκ * Λ) (hbig : 2 * Cκ * Λ * M ≤ Real.exp (u / 2)) : u / 2 ≤ i := by
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hmY : m * Y ≤ M * (Cκ * Λ) := mul_le_mul hm hY hY0.le (hm0.le.trans hm)
  have h1 : m * Y * (η + r) ≤ M * (Cκ * Λ) * (2 * r) :=
    mul_le_mul hmY (by linarith) (by linarith) ((mul_pos hm0 hY0).le.trans hmY)
  have h2 : M * (Cκ * Λ) * (2 * r) ≤ Real.exp (u / 2) * Real.exp (-u) := by
    have : M * (Cκ * Λ) * (2 * r) = (2 * Cκ * Λ * M) * r := by ring
    rw [this, hr]
    exact mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
  have h3 : Real.exp (-i) ≤ Real.exp (-(u / 2)) := by
    rw [hi]
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [← Real.exp_add]
    congr 1
    ring
  have := Real.exp_le_exp.1 h3
  linarith

/-- `T - i ≤ 128 P`, once `η_f + r ≤ 1`. -/
private theorem obsTime_sub_markTime_le {i T m Y η r P : ℝ}
    (hi : Real.exp (-i) = m * Y * (η + r)) (hT : Real.exp (-T) = m * Y * η)
    (hη : η = Real.exp (-128 * P)) (hmY : 0 < m * Y) (h1 : η + r ≤ 1) :
    T - i ≤ 128 * P := by
  have hη0 : 0 < η := hη ▸ Real.exp_pos _
  have h2 : η * Real.exp (128 * P) = 1 := by
    rw [hη, ← Real.exp_add]; simp
  have h3 : Real.exp (-i) ≤ Real.exp (-T + 128 * P) := by
    rw [Real.exp_add, hT, hi]
    calc m * Y * (η + r) ≤ m * Y * 1 := mul_le_mul_of_nonneg_left h1 hmY.le
      _ = m * Y * (η * Real.exp (128 * P)) := by rw [h2]
      _ = m * Y * η * Real.exp (128 * P) := by ring
  have := Real.exp_le_exp.1 h3
  linarith

/-- The remaining variance at `i` is `β_i = Y² (η_f + r)` of (40.2) [ct:times]. -/
private theorem remVar_at_markTime {i m Y η r : ℝ} (hi : Real.exp (-i) = m * Y * (η + r))
    (hm : 0 < m) : remVar (Y / m) i = Y ^ 2 * (η + r) := by
  unfold remVar
  rw [hi]
  field_simp

/-- The remaining variance at `T_g` is `β_{T_g} = Y² η_f` of (40.2) [ct:times]. -/
private theorem remVar_at_obsTime {T m Y η : ℝ} (hT : Real.exp (-T) = m * Y * η)
    (hm : 0 < m) : remVar (Y / m) T = Y ^ 2 * η := by
  unfold remVar
  rw [hT]
  field_simp

/-- With `β_i = Y² (η_f + r)` of (40.2) [ct:times]: `(min c 1)² r ≤ β_i ≤ 1` and
`r^{3/2} ≤ β_i / K`. -/
private theorem row_rem_mark {cκ Cκ Λ Y m M η r u : ℝ} (hcκ : 0 < cκ) (hY1 : cκ ≤ Y)
    (hY2 : Y ≤ Cκ * Λ) (hm0 : 0 < m) (hmM : m ≤ M) (hM : M = Real.exp Λ) (hηr : η ≤ r)
    (hη0 : 0 < η) (hr : r = Real.exp (-u)) (hu1 : 2 * (Cκ * Λ) ^ 2 ≤ u)
    (hu2 : 2 * Λ - 6 * Real.log cκ ≤ u) :
    min cκ 1 ^ 2 * r ≤ Y ^ 2 * (η + r) ∧ Y ^ 2 * (η + r) ≤ 1 ∧
      r ^ (3 / 2 : ℝ) ≤ Y ^ 2 * (η + r) / (1 / (Y / m)) := by
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hY0 : 0 < Y := lt_of_lt_of_le hcκ hY1
  have hM0 : 0 < M := hM ▸ Real.exp_pos _
  have hmin : min cκ 1 ≤ cκ := min_le_left _ _
  have hmin0 : 0 ≤ min cκ 1 := le_min hcκ.le zero_le_one
  have hYsq : cκ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hcκ.le hY1 2
  refine ⟨?_, ?_, ?_⟩
  · have h1 : min cκ 1 ^ 2 ≤ Y ^ 2 :=
      (pow_le_pow_left₀ hmin0 hmin 2).trans hYsq
    nlinarith
  · have h1 : Y ^ 2 ≤ (Cκ * Λ) ^ 2 := pow_le_pow_left₀ hY0.le hY2 2
    have h2 : Y ^ 2 * (η + r) ≤ (Cκ * Λ) ^ 2 * (2 * r) :=
      mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    have h3 : (2 * (Cκ * Λ) ^ 2) * Real.exp (-u) ≤ 1 :=
      mul_exp_neg_le zero_le_one (by linarith)
    calc Y ^ 2 * (η + r) ≤ (Cκ * Λ) ^ 2 * (2 * r) := h2
      _ = (2 * (Cκ * Λ) ^ 2) * Real.exp (-u) := by rw [hr]; ring
      _ ≤ 1 := h3
  · have e1 : Y ^ 2 * (η + r) / (1 / (Y / m)) = Y ^ 2 * (η + r) * (Y / m) := by
      rw [div_div_eq_mul_div, div_one]
    rw [e1]
    have e2 : r ^ (3 / 2 : ℝ) = r * Real.exp (-(u / 2)) := by
      rw [hr, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    have e3 : M * Real.exp (-(u / 2)) ≤ cκ ^ 3 := by
      have h1 : M * Real.exp (-(u / 2)) = Real.exp (Λ - u / 2) := by
        rw [hM, ← Real.exp_add]; ring_nf
      have h2 : cκ ^ 3 = Real.exp (3 * Real.log cκ) := by
        have := Real.exp_natCast_mul 3 (Real.log cκ)
        rw [Real.exp_log hcκ] at this
        push_cast at this
        exact this.symm
      rw [h1, h2]
      exact Real.exp_le_exp.2 (by linarith)
    have e4 : cκ / M ≤ Y / m := div_le_div₀ hY0.le hY1 hm0 hmM
    have e5 : Real.exp (-(u / 2)) ≤ cκ ^ 3 / M := by
      rw [le_div_iff₀ hM0]
      linarith
    have e6 : cκ ^ 2 * r ≤ Y ^ 2 * (η + r) :=
      mul_le_mul hYsq (by linarith) hr0.le (by positivity)
    calc r ^ (3 / 2 : ℝ) = r * Real.exp (-(u / 2)) := e2
      _ ≤ r * (cκ ^ 3 / M) := mul_le_mul_of_nonneg_left e5 hr0.le
      _ = cκ ^ 2 * r * (cκ / M) := by ring
      _ ≤ Y ^ 2 * (η + r) * (Y / m) :=
          mul_le_mul e6 e4 (by positivity) (by positivity)

/-- The field envelope is at most `e^B` once its four summands are at most `B / 4`. -/
private theorem fieldEnv_le_exp {C εi i Cs p m t B : ℝ} (hi : 0 ≤ i) (ht : 0 ≤ 1 + t)
    (h1 : |C| ≤ B / 4) (h2 : |C * εi| * i ≤ B / 4)
    (h3 : |Cs| * Real.sqrt ((1 + t) * p / m) ≤ B / 4)
    (h4 : |Cs| * ((1 + t) / Real.sqrt m) ≤ B / 4) :
    fieldEnv C εi i Cs p m t ≤ Real.exp B := by
  unfold fieldEnv
  refine Real.exp_le_exp.2 ?_
  have e1 : C * (1 + εi * i) ≤ |C| + |C * εi| * i := by
    have h5 : C * εi * i ≤ |C * εi| * i := mul_le_mul_of_nonneg_right (le_abs_self _) hi
    have h6 : C ≤ |C| := le_abs_self C
    have : C * (1 + εi * i) = C + C * εi * i := by ring
    linarith
  have hs : 0 ≤ Real.sqrt ((1 + t) * p / m) := Real.sqrt_nonneg _
  have hq : 0 ≤ (1 + t) / Real.sqrt m := div_nonneg ht (Real.sqrt_nonneg _)
  have e2 : Cs * (Real.sqrt ((1 + t) * p / m) + (1 + t) / Real.sqrt m) ≤
      |Cs| * Real.sqrt ((1 + t) * p / m) + |Cs| * ((1 + t) / Real.sqrt m) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self Cs) hs)
      (mul_le_mul_of_nonneg_right (le_abs_self Cs) hq)
  linarith

/-- The two square-root summands of the field envelope for `m = 1/g`. -/
private theorem env_sqrt_terms {g a p c Cs B : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hcs : |Cs| * c ≤ B / 4) (h1 : a * p * g ≤ c ^ 2) (h2 : a ^ 2 * g ≤ c ^ 2) :
    |Cs| * Real.sqrt (a * p / (1 / g)) ≤ B / 4 ∧ |Cs| * (a / Real.sqrt (1 / g)) ≤ B / 4 := by
  have hCs : 0 ≤ |Cs| := abs_nonneg _
  refine ⟨?_, ?_⟩
  · have e : a * p / (1 / g) = a * p * g := by
      rw [div_div_eq_mul_div, div_one]
    rw [e]
    have : Real.sqrt (a * p * g) ≤ c := (Real.sqrt_le_left hc).2 h1
    exact (mul_le_mul_of_nonneg_left this hCs).trans hcs
  · have e : a / Real.sqrt (1 / g) = a * Real.sqrt g := by
      rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
    rw [e]
    have hsq : (a * Real.sqrt g) ^ 2 = a ^ 2 * g := by
      rw [mul_pow, Real.sq_sqrt hg.le]
    have h3 : a * Real.sqrt g ≤ c := by
      have h0 : 0 ≤ a * Real.sqrt g := mul_nonneg ha (Real.sqrt_nonneg _)
      exact (sq_le_sq₀ h0 hc).1 (by rw [hsq]; exact h2)
    exact (mul_le_mul_of_nonneg_left h3 hCs).trans hcs

/-- `|Cs| · (u / (k (|Cs| + 1))) ≤ u / k` for `u ≥ 0` and `k > 0`. -/
private theorem abs_mul_div_le {Cs u k : ℝ} (hu : 0 ≤ u) (hk : 0 < k) :
    |Cs| * (u / (k * (|Cs| + 1))) ≤ u / k := by
  have h0 : 0 ≤ |Cs| := abs_nonneg _
  have hq : |Cs| / (|Cs| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc |Cs| * (u / (k * (|Cs| + 1))) = (u / k) * (|Cs| / (|Cs| + 1)) := by
        field_simp
    _ ≤ (u / k) * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = u / k := mul_one _

/-- The field envelope started at `j` and run over `[j, i]` is at most `r^{-1/10} = e^{u/10}`,
with `u = P/Λ` ((40.3) [ct:real]). -/
private theorem row_field_early {C Ce Cs j i p P u Λ g : ℝ} (hj0 : 0 ≤ j) (hji : j ≤ i)
    (hiu : i ≤ u) (hu1 : 1 ≤ u) (hP : P = u * Λ) (hΛ : 1 ≤ Λ) (hp0 : 0 ≤ p)
    (hp : p ≤ 130 * P) (hg0 : 0 < g) (hgs : g * Λ * (416000 * (|Cs| + 1) ^ 2) ≤ 1)
    (hC : |C| ≤ u / 40) (hCj : |C * Ce| * j ≤ u / 40) :
    fieldEnv C Ce j Cs p (1 / g) (i - j) ≤ Real.exp (u / 10) := by
  have hS : 0 < |Cs| + 1 := by positivity
  have hu0 : 0 ≤ u := by linarith
  have hc0 : 0 ≤ u / (40 * (|Cs| + 1)) := by positivity
  have ha : 0 ≤ 1 + (i - j) := by linarith
  have ha2 : 1 + (i - j) ≤ 2 * u := by linarith
  have hcs : |Cs| * (u / (40 * (|Cs| + 1))) ≤ (u / 10) / 4 := by
    have := abs_mul_div_le (Cs := Cs) hu0 (by norm_num : (0 : ℝ) < 40)
    linarith
  have hc2 : (u / (40 * (|Cs| + 1))) ^ 2 = u ^ 2 / (40 * (|Cs| + 1)) ^ 2 := by
    rw [div_pow]
  have hpos : 0 < (40 * (|Cs| + 1)) ^ 2 := by positivity
  have hap : (1 + (i - j)) * p ≤ (2 * u) * (130 * (u * Λ)) := by
    rw [hP] at hp
    exact mul_le_mul ha2 hp hp0 (by positivity)
  have h1 : (1 + (i - j)) * p * g ≤ (u / (40 * (|Cs| + 1))) ^ 2 := by
    rw [hc2, le_div_iff₀ hpos]
    calc (1 + (i - j)) * p * g * (40 * (|Cs| + 1)) ^ 2
        ≤ (2 * u) * (130 * (u * Λ)) * g * (40 * (|Cs| + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hap hg0.le) (sq_nonneg _)
      _ = u ^ 2 * (g * Λ * (416000 * (|Cs| + 1) ^ 2)) := by ring
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left hgs (sq_nonneg u)
      _ = u ^ 2 := mul_one _
  have h2 : (1 + (i - j)) ^ 2 * g ≤ (u / (40 * (|Cs| + 1))) ^ 2 := by
    rw [hc2, le_div_iff₀ hpos]
    have hsq : (1 + (i - j)) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ ha ha2 2
    have hk : 6400 * (|Cs| + 1) ^ 2 * g ≤ g * Λ * (416000 * (|Cs| + 1) ^ 2) := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (|Cs| + 1)) hg0.le) (sub_nonneg.2 hΛ),
        mul_nonneg (sq_nonneg (|Cs| + 1)) hg0.le]
    calc (1 + (i - j)) ^ 2 * g * (40 * (|Cs| + 1)) ^ 2
        ≤ (2 * u) ^ 2 * g * (40 * (|Cs| + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hg0.le) (sq_nonneg _)
      _ = u ^ 2 * (6400 * (|Cs| + 1) ^ 2 * g) := by ring
      _ ≤ u ^ 2 * (g * Λ * (416000 * (|Cs| + 1) ^ 2)) := mul_le_mul_of_nonneg_left hk (sq_nonneg u)
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left hgs (sq_nonneg u)
      _ = u ^ 2 := mul_one _
  obtain ⟨h3, h4⟩ := env_sqrt_terms (B := u / 10) hg0 ha hc0 hcs h1 h2
  exact fieldEnv_le_exp (B := u / 10) hj0 ha (by linarith) (by linarith) h3 h4

/-- The field envelope started at `i` and run over `[i, s]`, `i ≤ s ≤ T`, is at most
`η_f^{-1/100} / 2 = e^{1.28 P} / 2` ((40.3) [ct:real]). -/
private theorem row_field_late {C Cs i s T p P u Λ g : ℝ} (hi0 : 0 ≤ i) (his : i ≤ s)
    (hTi : T - i ≤ 128 * P) (hsT : s ≤ T) (hiu : i ≤ u) (hP : P = u * Λ) (hP4 : 4 ≤ P)
    (hp0 : 0 ≤ p) (hp : p ≤ 130 * P) (hg0 : 0 < g) (hgs : g * (300000 * (|Cs| + 1) ^ 2) ≤ 1)
    (hC : |C| ≤ P / 4) (hCΛ : 4 * |C| ≤ Λ) :
    fieldEnv C (1 / 5) i Cs p (1 / g) (s - i) ≤ Real.exp (128 / 100 * P) / 2 := by
  have hS : 0 < |Cs| + 1 := by positivity
  have hP0 : 0 ≤ P := by linarith
  have hc0 : 0 ≤ P / (4 * (|Cs| + 1)) := by positivity
  have ha : 0 ≤ 1 + (s - i) := by linarith
  have ha2 : 1 + (s - i) ≤ 130 * P := by linarith
  have hcs : |Cs| * (P / (4 * (|Cs| + 1))) ≤ P / 4 :=
    abs_mul_div_le (Cs := Cs) hP0 (by norm_num : (0 : ℝ) < 4)
  have hc2 : (P / (4 * (|Cs| + 1))) ^ 2 = P ^ 2 / (4 * (|Cs| + 1)) ^ 2 := by
    rw [div_pow]
  have hpos : 0 < (4 * (|Cs| + 1)) ^ 2 := by positivity
  have hap : (1 + (s - i)) * p ≤ (130 * P) * (130 * P) := mul_le_mul ha2 hp hp0 (by positivity)
  have hk : 270400 * (|Cs| + 1) ^ 2 * g ≤ g * (300000 * (|Cs| + 1) ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg (|Cs| + 1)) hg0.le]
  have h1 : (1 + (s - i)) * p * g ≤ (P / (4 * (|Cs| + 1))) ^ 2 := by
    rw [hc2, le_div_iff₀ hpos]
    calc (1 + (s - i)) * p * g * (4 * (|Cs| + 1)) ^ 2
        ≤ (130 * P) * (130 * P) * g * (4 * (|Cs| + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hap hg0.le) (sq_nonneg _)
      _ = P ^ 2 * (270400 * (|Cs| + 1) ^ 2 * g) := by ring
      _ ≤ P ^ 2 * (g * (300000 * (|Cs| + 1) ^ 2)) := mul_le_mul_of_nonneg_left hk (sq_nonneg P)
      _ ≤ P ^ 2 * 1 := mul_le_mul_of_nonneg_left hgs (sq_nonneg P)
      _ = P ^ 2 := mul_one _
  have h2 : (1 + (s - i)) ^ 2 * g ≤ (P / (4 * (|Cs| + 1))) ^ 2 := by
    rw [hc2, le_div_iff₀ hpos]
    have hsq : (1 + (s - i)) ^ 2 ≤ (130 * P) ^ 2 := pow_le_pow_left₀ ha ha2 2
    calc (1 + (s - i)) ^ 2 * g * (4 * (|Cs| + 1)) ^ 2
        ≤ (130 * P) ^ 2 * g * (4 * (|Cs| + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hg0.le) (sq_nonneg _)
      _ = P ^ 2 * (270400 * (|Cs| + 1) ^ 2 * g) := by ring
      _ ≤ P ^ 2 * (g * (300000 * (|Cs| + 1) ^ 2)) := mul_le_mul_of_nonneg_left hk (sq_nonneg P)
      _ ≤ P ^ 2 * 1 := mul_le_mul_of_nonneg_left hgs (sq_nonneg P)
      _ = P ^ 2 := mul_one _
  obtain ⟨h3, h4⟩ := env_sqrt_terms (Cs := Cs) (B := P) hg0 ha hc0 hcs h1 h2
  have hCi : |C * (1 / 5)| * i ≤ P / 4 := by
    have e : |C * (1 / 5)| = |C| * (1 / 5) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    rw [e]
    have hC0 := abs_nonneg C
    have : |C| * i ≤ (Λ / 4) * u := mul_le_mul (by linarith) hiu hi0 (by linarith)
    have hu0 : 0 ≤ u := hi0.trans hiu
    nlinarith
  have hfe := fieldEnv_le_exp (B := P) hi0 ha hC hCi h3 h4
  have hexp : Real.exp P * 2 ≤ Real.exp (128 / 100 * P) := by
    have : Real.exp (128 / 100 * P) = Real.exp P * Real.exp (28 / 100 * P) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have h5 : 2 ≤ Real.exp (28 / 100 * P) := by
      have := Real.add_one_le_exp (28 / 100 * P)
      linarith
    exact mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
  linarith

/-- `A e^{-x} ≤ ε` once `A ≤ ε e^{x}`. -/
private theorem mul_exp_neg_le_of {A ε x : ℝ} (hA : A ≤ ε * Real.exp x) :
    A * Real.exp (-x) ≤ ε := by
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  calc A * Real.exp (-x) ≤ ε * Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right hA h4.le
    _ = ε * (Real.exp (-x) * Real.exp x) := by ring
    _ = ε := by rw [h3, mul_one]

/-- `(1 + r) r^{-1/10} ≤ 2 e^{i/5}` once `i ≥ u / 2` ((40.3) [ct:real]). -/
private theorem row_seven {r u i : ℝ} (hr : r = Real.exp (-u)) (hr1 : r ≤ 1)
    (hui : u / 2 ≤ i) : (1 + r) * r ^ (-(1 / 10 : ℝ)) ≤ 2 * Real.exp (1 / 5 * i) := by
  have e : r ^ (-(1 / 10 : ℝ)) = Real.exp (u / 10) := by
    rw [hr, ← Real.exp_mul]; congr 1; ring
  rw [e]
  have h1 : Real.exp (u / 10) ≤ Real.exp (1 / 5 * i) := Real.exp_le_exp.2 (by linarith)
  exact mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by norm_num)

/-- `Y (σ e^{-P/2} + e^{P/8} σ) ≤ r^{100}` for `σ = e^{-P}` and `Y ≤ C Λ`. -/
private theorem row_nine {Y P u Λ Cκ r : ℝ} (hr : r = Real.exp (-u)) (hY0 : 0 < Y)
    (hY : Y ≤ Cκ * Λ) (hP : P = u * Λ) (hu0 : 0 ≤ u) (hΛ : 267 ≤ Λ)
    (hbig : 2 * (Cκ * Λ) ≤ P / 2) :
    Y * (Real.exp (-P) * Real.exp (-P + P / 2) + Real.exp (P / 8) * Real.exp (-P)) ≤
      r ^ (100 : ℕ) := by
  have hP0 : 0 ≤ P := by rw [hP]; nlinarith
  have h1 : Real.exp (-P) * Real.exp (-P + P / 2) ≤ Real.exp (-(7 * P / 8)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (P / 8) * Real.exp (-P) = Real.exp (-(7 * P / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Y * (Real.exp (-P) * Real.exp (-P + P / 2) + Real.exp (P / 8) * Real.exp (-P)) ≤
      (Cκ * Λ) * (2 * Real.exp (-(7 * P / 8))) := by
    refine mul_le_mul hY (by linarith) (by positivity) ((hY0.le.trans hY))
  have h4 : 2 * (Cκ * Λ) ≤ Real.exp (P / 2) := by
    have := Real.add_one_le_exp (P / 2)
    linarith
  have h5 : (Cκ * Λ) * (2 * Real.exp (-(7 * P / 8))) ≤ Real.exp (-(3 * P / 8)) := by
    have : (Cκ * Λ) * (2 * Real.exp (-(7 * P / 8))) =
        (2 * (Cκ * Λ)) * Real.exp (-(7 * P / 8)) := by ring
    rw [this]
    calc (2 * (Cκ * Λ)) * Real.exp (-(7 * P / 8))
        ≤ Real.exp (P / 2) * Real.exp (-(7 * P / 8)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (-(3 * P / 8)) := by rw [← Real.exp_add]; congr 1; ring
  have h6 : r ^ (100 : ℕ) = Real.exp (-(100 * u)) := by
    rw [hr, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h6]
  refine h3.trans (h5.trans (Real.exp_le_exp.2 ?_))
  rw [hP]
  nlinarith [mul_nonneg hu0 (sub_nonneg.2 hΛ)]

/-- `p ≤ r^{-1/2}` and `p ≤ η_f^{-1/2}` once `p ≤ 130 P` and `1040 Λ ≤ u`. -/
private theorem row_eleven {p P Λ u r η : ℝ} (hr : r = Real.exp (-u))
    (hη : η = Real.exp (-128 * P)) (hP : P = u * Λ) (hΛ : 1 ≤ Λ) (hu : 1040 * Λ ≤ u)
    (hp : p ≤ 130 * P) : p ≤ r ^ (-(1 / 2 : ℝ)) ∧ p ≤ η ^ (-(1 / 2 : ℝ)) := by
  have hu0 : 0 ≤ u := by linarith
  have hP0 : 0 ≤ P := by rw [hP]; nlinarith
  have e1 : r ^ (-(1 / 2 : ℝ)) = Real.exp (u / 2) := by
    rw [hr, ← Real.exp_mul]; congr 1; ring
  have e2 : η ^ (-(1 / 2 : ℝ)) = Real.exp (64 * P) := by
    rw [hη, ← Real.exp_mul]; congr 1; ring
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ u / 2)
  have h1 : p ≤ Real.exp (u / 2) := by
    have h2 : 130 * P ≤ u ^ 2 / 8 := by
      rw [hP]
      nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu)]
    nlinarith [sq_nonneg (u / 2)]
  refine ⟨by rw [e1]; exact h1, ?_⟩
  rw [e2]
  refine h1.trans (Real.exp_le_exp.2 ?_)
  rw [hP] at *
  nlinarith

/-- `q₁ + r^{80} < (1 + q₁)/2`, `r ≤ b₀` and `η_f ≤ b₀`. -/
private theorem row_twelve {q₁ b₀ u P r η : ℝ} (hq : q₁ < 1) (hb : 0 < b₀)
    (hr : r = Real.exp (-u)) (hη : η = Real.exp (-128 * P)) (hu0 : 0 ≤ u) (huP : u ≤ P)
    (hu1 : 1 < (1 - q₁) / 2 * (1 + u)) (hu2 : 1 < b₀ * (1 + u)) :
    q₁ + r ^ (80 : ℕ) < (1 + q₁) / 2 ∧ r ≤ b₀ ∧ η ≤ b₀ := by
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.exp_le_one_iff.2 (by linarith)
  have hηr : η ≤ r := by rw [hη, hr]; exact Real.exp_le_exp.2 (by linarith)
  have h1 : r < (1 - q₁) / 2 := by rw [hr]; exact exp_neg_lt_of (by linarith) hu1
  have h2 : r < b₀ := by rw [hr]; exact exp_neg_lt_of hb hu2
  have h3 : r ^ (80 : ℕ) ≤ r := pow_le_of_le_one hr0.le hr1 (by norm_num)
  refine ⟨by linarith, h2.le, by linarith⟩

/-- `Y η_f^{100 (n + 100)} ≤ η_f^{100}` for `Y ≤ C Λ`. -/
private theorem row_thirteen {Y Cκ Λ P η : ℝ} (n : ℕ) (hη : η = Real.exp (-128 * P))
    (hP0 : 0 ≤ P) (hY0 : 0 < Y) (hY : Y ≤ Cκ * Λ) (hbig : Cκ * Λ ≤ 1 * (1 + 128 * P)) :
    Y * η ^ (100 * (n + 100)) ≤ η ^ (100 : ℕ) := by
  have hη0 : 0 < η := hη ▸ Real.exp_pos _
  have hη1 : η ≤ 1 := by rw [hη]; exact Real.exp_le_one_iff.2 (by linarith)
  have e : 100 * (n + 100) = 100 + (100 * n + 9900) := by ring
  have h1 : η ^ (100 * n + 9900) ≤ η := pow_le_of_le_one hη0.le hη1 (by omega)
  have h2 : Y * η ≤ 1 := by
    have := mul_exp_neg_le (A := Cκ * Λ) (ε := 1) (x := 128 * P) zero_le_one hbig
    rw [hη]
    calc Y * Real.exp (-128 * P) ≤ (Cκ * Λ) * Real.exp (-128 * P) :=
          mul_le_mul_of_nonneg_right hY (Real.exp_pos _).le
      _ = (Cκ * Λ) * Real.exp (-(128 * P)) := by rw [neg_mul]
      _ ≤ 1 := this
  have h3 : Y * η ^ (100 * n + 9900) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 hY0.le).trans h2
  rw [e, pow_add]
  calc Y * (η ^ 100 * η ^ (100 * n + 9900)) = η ^ 100 * (Y * η ^ (100 * n + 9900)) := by ring
    _ ≤ η ^ 100 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = η ^ 100 := mul_one _

/-- `V^{-60} ≤ η_f^{40}` once `V ≥ e^{128 P}`. -/
private theorem row_negpow {V P : ℝ} (hP : 0 ≤ P) (hV : Real.exp (128 * P) ≤ V) :
    V ^ (-60 : ℝ) ≤ Real.exp (-128 * P) ^ (40 : ℕ) := by
  have hV0 : 0 < V := lt_of_lt_of_le (Real.exp_pos _) hV
  have e1 : V ^ (-60 : ℝ) = (V ^ (60 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hV0.le]
    congr 1
    exact_mod_cast Real.rpow_natCast V 60
  have e2 : Real.exp (-128 * P) ^ (40 : ℕ) = (Real.exp (5120 * P))⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1; push_cast; ring
  have h1 : Real.exp (5120 * P) ≤ V ^ (60 : ℕ) := by
    calc Real.exp (5120 * P) ≤ Real.exp (7680 * P) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (128 * P) ^ (60 : ℕ) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ V ^ (60 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hV 60
  rw [e1, e2]
  exact inv_anti₀ (Real.exp_pos _) h1

/-- `2 V e^{-M (V/Y - 12)²/4} ≤ η_f^{20}` for `Y ≤ C Λ` and `V ≥ e^{128 P}`. -/
private theorem row_gauss {V Y M Λ P Cκ : ℝ} (hY0 : 0 < Y) (hY : Y ≤ Cκ * Λ) (hCκ : 0 < Cκ)
    (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hΛP : Λ ≤ P) (hPbig : 3 * (Cκ * Λ + 1) ^ 2 ≤ P)
    (hV1 : Real.exp (128 * P) ≤ V) (hV2 : Real.log V ≤ 128 * P + 8 * Λ + 1) :
    2 * V * Real.exp (-(M * (V / Y - 12) ^ 2 / 4)) ≤ Real.exp (-128 * P) ^ (20 : ℕ) := by
  have hV0 : 0 < V := lt_of_lt_of_le (Real.exp_pos _) hV1
  have hP1 : 3 ≤ P := by nlinarith [sq_nonneg (Cκ * Λ + 1), mul_pos hCκ (by linarith : 0 < Λ)]
  have hP0 : 0 ≤ P := by linarith
  have hCΛ : 0 < Cκ * Λ := mul_pos hCκ (by linarith)
  have hexp1 : 1 + 128 * P ≤ Real.exp (128 * P) := by linarith [Real.add_one_le_exp (128 * P)]
  -- `V / Y ≥ 24`
  have hVY : 24 ≤ V / Y := by
    rw [le_div_iff₀ hY0]
    have h1 : 24 * Y ≤ 24 * (Cκ * Λ) := by linarith
    have h2 : 24 * (Cκ * Λ) ≤ 1 + 128 * P := by
      nlinarith [sq_nonneg (Cκ * Λ + 1), sq_nonneg (Cκ * Λ - 1)]
    linarith
  have hw12 : V / Y / 2 ≤ V / Y - 12 := by linarith
  have hw0 : 0 ≤ V / Y / 2 := by linarith
  -- `X ≥ V² / (16 Y²)`
  have hX : V ^ 2 / (16 * Y ^ 2) ≤ M * (V / Y - 12) ^ 2 / 4 := by
    have h1 : (V / Y / 2) ^ 2 ≤ (V / Y - 12) ^ 2 := pow_le_pow_left₀ hw0 hw12 2
    have h2 : V ^ 2 / (16 * Y ^ 2) = (V / Y / 2) ^ 2 / 4 := by
      field_simp; ring
    rw [h2]
    have h3 : (V / Y / 2) ^ 2 ≤ M * (V / Y - 12) ^ 2 := by
      nlinarith [sq_nonneg (V / Y - 12)]
    linarith
  -- `V² / (16 Y²) ≥ 3072 P`
  have hV2' : (1 + 128 * P) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) (hexp1.trans hV1) 2
  have hY2 : Y ^ 2 ≤ (Cκ * Λ + 1) ^ 2 := pow_le_pow_left₀ hY0.le (by linarith) 2
  have hX2 : 3072 * P ≤ V ^ 2 / (16 * Y ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 128 ^ 2 * P ^ 2 ≤ (1 + 128 * P) ^ 2 := by nlinarith
    have h2 : 3072 * P * (16 * Y ^ 2) ≤ 3072 * P * (16 * (Cκ * Λ + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 3072 * P * (16 * (Cκ * Λ + 1) ^ 2) ≤ 128 ^ 2 * P ^ 2 := by
      nlinarith [mul_nonneg hP0 (sub_nonneg.2 hPbig)]
    linarith
  -- assemble
  have hlog : Real.log (2 * V) ≤ 128 * P + 8 * Λ + 2 := by
    have h1 : Real.log (2 * V) = Real.log 2 + Real.log V := Real.log_mul (by norm_num) hV0.ne'
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have h2V : 2 * V = Real.exp (Real.log (2 * V)) := (Real.exp_log (by positivity)).symm
  have e20 : Real.exp (-128 * P) ^ (20 : ℕ) = Real.exp (-(2560 * P)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e20, h2V, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hXge : 3072 * P ≤ M * (V / Y - 12) ^ 2 / 4 := hX2.trans hX
  nlinarith

/-- `C Y η_f^{n} ≤ ε` for `n ≥ 1` and `Y ≤ C' Λ`. -/
private theorem row_17a {Cst Y Cκ Λ P ε η : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hη : η = Real.exp (-128 * P)) (hP0 : 0 ≤ P) (hε : 0 < ε) (hY0 : 0 < Y) (hY : Y ≤ Cκ * Λ)
    (hbig : |Cst| * (Cκ * Λ) ≤ ε * (1 + 128 * P)) : Cst * Y * η ^ n ≤ ε := by
  have hη0 : 0 < η := hη ▸ Real.exp_pos _
  have hη1 : η ≤ 1 := by rw [hη]; exact Real.exp_le_one_iff.2 (by linarith)
  have h1 : η ^ n ≤ η := pow_le_of_le_one hη0.le hη1 (by omega)
  have h2 : Cst * Y * η ^ n ≤ |Cst| * (Cκ * Λ) * η := by
    calc Cst * Y * η ^ n ≤ |Cst| * Y * η ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hY0.le)
            (by positivity)
      _ ≤ |Cst| * (Cκ * Λ) * η ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (abs_nonneg _)) (by positivity)
      _ ≤ |Cst| * (Cκ * Λ) * η :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (hY0.trans_le hY).le)
  refine h2.trans ?_
  rw [hη, show -128 * P = -(128 * P) by ring]
  exact mul_exp_neg_le hε.le hbig

/-- `Y (e^{-P} + η_f^N) ≤ Y² r^{6/5}` for `N ≥ 1` and `c ≤ Y`. -/
private theorem row_17b {Y P u Λ cκ r η : ℝ} {N : ℕ} (hN : 1 ≤ N) (hη : η = Real.exp (-128 * P))
    (hr : r = Real.exp (-u)) (hcκ : 0 < cκ) (hY : cκ ≤ Y) (hP : P = u * Λ) (hΛ : 12 / 5 ≤ Λ)
    (hu0 : 0 ≤ u) (hbig : 2 / cκ ≤ 1 + P / 2) :
    Y * (Real.exp (-P) + η ^ N) ≤ Y ^ 2 * r ^ (6 / 5 : ℝ) := by
  have hY0 : 0 < Y := hcκ.trans_le hY
  have hP0 : 0 ≤ P := by rw [hP]; nlinarith
  have hη0 : 0 < η := hη ▸ Real.exp_pos _
  have hη1 : η ≤ 1 := by rw [hη]; exact Real.exp_le_one_iff.2 (by linarith)
  have h1 : η ^ N ≤ η := pow_le_of_le_one hη0.le hη1 (by omega)
  have h2 : η ≤ Real.exp (-P) := by rw [hη]; exact Real.exp_le_exp.2 (by linarith)
  have h3 : Y * (Real.exp (-P) + η ^ N) ≤ Y * (2 * Real.exp (-P)) :=
    mul_le_mul_of_nonneg_left (by linarith) hY0.le
  have e : r ^ (6 / 5 : ℝ) = Real.exp (-(6 / 5 * u)) := by
    rw [hr, ← Real.exp_mul]; congr 1; ring
  have h4 : 2 ≤ cκ * Real.exp (P / 2) := by
    have h5 : 2 / cκ ≤ Real.exp (P / 2) := hbig.trans (by linarith [Real.add_one_le_exp (P / 2)])
    rw [div_le_iff₀ hcκ] at h5
    linarith
  have h5 : 2 * Real.exp (-P) ≤ cκ * Real.exp (-(P / 2)) := by
    have e1 : Real.exp (-P) = Real.exp (-(P / 2)) * Real.exp (-(P / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (P / 2) * Real.exp (-(P / 2)) = 1 := by rw [← Real.exp_add]; simp
    have h6 : 0 < Real.exp (-(P / 2)) := Real.exp_pos _
    calc 2 * Real.exp (-P) = (2 * Real.exp (-(P / 2))) * Real.exp (-(P / 2)) := by rw [e1]; ring
      _ ≤ (cκ * Real.exp (P / 2) * Real.exp (-(P / 2))) * Real.exp (-(P / 2)) := by
          gcongr
      _ = cκ * Real.exp (-(P / 2)) := by
          rw [mul_assoc cκ, e2, mul_one]
  have h6 : Real.exp (-(P / 2)) ≤ Real.exp (-(6 / 5 * u)) :=
    Real.exp_le_exp.2 (by rw [hP] at *; nlinarith)
  rw [e]
  calc Y * (Real.exp (-P) + η ^ N) ≤ Y * (2 * Real.exp (-P)) := h3
    _ ≤ Y * (cκ * Real.exp (-(P / 2))) := mul_le_mul_of_nonneg_left h5 hY0.le
    _ ≤ Y * (Y * Real.exp (-(6 / 5 * u))) := by
        refine mul_le_mul_of_nonneg_left ?_ hY0.le
        exact mul_le_mul hY h6 (Real.exp_pos _).le hY0.le
    _ = Y ^ 2 * Real.exp (-(6 / 5 * u)) := by ring

/-- `C (1 + P) (η_f^{20} + e^{-P/8}) ≤ ε` once `512 |C| ≤ ε P`. -/
private theorem row_17c {Cst P ε η : ℝ} (hη : η = Real.exp (-128 * P)) (hε : 0 < ε)
    (hP1 : 1 ≤ P) (hbig : 512 * |Cst| ≤ ε * P) :
    Cst * (1 + P) * (η ^ (20 : ℕ) + Real.exp (-(P / 8))) ≤ ε := by
  have hP0 : 0 ≤ P := by linarith
  have e20 : η ^ (20 : ℕ) = Real.exp (-(2560 * P)) := by
    rw [hη, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h1 : η ^ (20 : ℕ) ≤ Real.exp (-(P / 8)) := by
    rw [e20]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : Cst * (1 + P) * (η ^ (20 : ℕ) + Real.exp (-(P / 8))) ≤
      (2 * |Cst| * (1 + P)) * Real.exp (-(P / 8)) := by
    have h3 : Cst * (1 + P) ≤ |Cst| * (1 + P) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    calc Cst * (1 + P) * (η ^ (20 : ℕ) + Real.exp (-(P / 8)))
        ≤ |Cst| * (1 + P) * (η ^ (20 : ℕ) + Real.exp (-(P / 8))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ |Cst| * (1 + P) * (2 * Real.exp (-(P / 8))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * |Cst| * (1 + P)) * Real.exp (-(P / 8)) := by ring
  refine h2.trans (mul_exp_neg_le_of ?_)
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ P / 8)
  have h4 : P ^ 2 / 128 ≤ Real.exp (P / 8) := by nlinarith
  have h5 : 2 * |Cst| * (1 + P) ≤ 4 * |Cst| * P := by
    nlinarith [abs_nonneg Cst]
  have h6 : 4 * |Cst| * P ≤ ε * (P ^ 2 / 128) := by
    nlinarith [mul_nonneg hP0 (sub_nonneg.2 hbig)]
  calc 2 * |Cst| * (1 + P) ≤ 4 * |Cst| * P := h5
    _ ≤ ε * (P ^ 2 / 128) := h6
    _ ≤ ε * Real.exp (P / 8) := mul_le_mul_of_nonneg_left h4 hε.le

/-- `V (2 V^{-60} + C η_f^{20}) ≤ ε` for `e^{128 P} ≤ V ≤ e^{128 P + 8 Λ + 1}`. -/
private theorem row_17d {Cst V P Λ ε η : ℝ} (hη : η = Real.exp (-128 * P)) (hε : 0 < ε)
    (hΛP : 8 * Λ + 1 ≤ 2431 * P) (hP0 : 0 ≤ P) (hV1 : Real.exp (128 * P) ≤ V)
    (hV2 : V ≤ Real.exp (128 * P + 8 * Λ + 1)) (hbig : 2 + |Cst| ≤ ε * (1 + P)) :
    V * (2 * V ^ (-60 : ℝ) + Cst * η ^ (20 : ℕ)) ≤ ε := by
  have hV0 : 0 < V := lt_of_lt_of_le (Real.exp_pos _) hV1
  have hη0 : 0 < η := hη ▸ Real.exp_pos _
  have hη1 : η ≤ 1 := by rw [hη]; exact Real.exp_le_one_iff.2 (by linarith)
  have h1 : V ^ (-60 : ℝ) ≤ η ^ (40 : ℕ) := by rw [hη]; exact row_negpow hP0 hV1
  have h2 : η ^ (40 : ℕ) ≤ η ^ (20 : ℕ) := pow_le_pow_of_le_one hη0.le hη1 (by norm_num)
  have h3 : 2 * V ^ (-60 : ℝ) + Cst * η ^ (20 : ℕ) ≤ (2 + |Cst|) * η ^ (20 : ℕ) := by
    have : Cst * η ^ (20 : ℕ) ≤ |Cst| * η ^ (20 : ℕ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    nlinarith
  have e20 : η ^ (20 : ℕ) = Real.exp (-(2560 * P)) := by
    rw [hη, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : V * η ^ (20 : ℕ) ≤ Real.exp (-P) := by
    rw [e20]
    calc V * Real.exp (-(2560 * P)) ≤ Real.exp (128 * P + 8 * Λ + 1) * Real.exp (-(2560 * P)) :=
          mul_le_mul_of_nonneg_right hV2 (Real.exp_pos _).le
      _ = Real.exp (128 * P + 8 * Λ + 1 + -(2560 * P)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (-P) := Real.exp_le_exp.2 (by linarith)
  have h5 : V * (2 * V ^ (-60 : ℝ) + Cst * η ^ (20 : ℕ)) ≤ (2 + |Cst|) * Real.exp (-P) := by
    calc V * (2 * V ^ (-60 : ℝ) + Cst * η ^ (20 : ℕ)) ≤ V * ((2 + |Cst|) * η ^ (20 : ℕ)) :=
          mul_le_mul_of_nonneg_left h3 hV0.le
      _ = (2 + |Cst|) * (V * η ^ (20 : ℕ)) := by ring
      _ ≤ (2 + |Cst|) * Real.exp (-P) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  exact h5.trans (mul_exp_neg_le hε.le hbig)

/-- Both bounds on the host volume `V = L²` from the bounds on `p = 1 + log V`. -/
private theorem hostVol_bounds {L M P : ℝ} (hL0 : 0 < L) (hM : 0 < M)
    (h1 : 128 * P + 8 * Real.log M + 1 ≤ 1 + Real.log (L ^ 2)) :
    M ^ 8 * Real.exp (128 * P) ≤ L ^ 2 := by
  have hV0 : 0 < L ^ 2 := by positivity
  have e8 : Real.exp (8 * Real.log M) = M ^ 8 := by
    have := Real.exp_natCast_mul 8 (Real.log M)
    rw [Real.exp_log hM] at this
    push_cast at this
    exact this
  calc M ^ 8 * Real.exp (128 * P) = Real.exp (128 * P + 8 * Real.log M) := by
        rw [Real.exp_add, e8]; ring
    _ ≤ Real.exp (Real.log (L ^ 2)) := Real.exp_le_exp.2 (by linarith)
    _ = L ^ 2 := Real.exp_log hV0

/-- `V ≤ e^{128 P + 8 Λ + 1}` from `log V ≤ 128 P + 8 Λ + 1`. -/
private theorem hostVol_le {V P Λ : ℝ} (hV0 : 0 < V) (h : Real.log V ≤ 128 * P + 8 * Λ + 1) :
    V ≤ Real.exp (128 * P + 8 * Λ + 1) := by
  calc V = Real.exp (Real.log V) := (Real.exp_log hV0).symm
    _ ≤ _ := Real.exp_le_exp.2 h

/-- `K e^{T/2} ≤ L` for `K = 𝔪/Y`, `e^{-T} = 𝔪 Y η_f`, `V = L² ≥ M⁸ e^{128 P}`. -/
private theorem window_last {m Y T η P M cκ L : ℝ} (hm0 : 0 < m) (hmM : m ≤ M) (hcκ : 0 < cκ)
    (hY : cκ ≤ Y) (hT : Real.exp (-T) = m * Y * η) (hη : η = Real.exp (-128 * P))
    (hM1 : 1 ≤ M) (hMc : 1 / cκ ^ 3 ≤ M) (hV : M ^ 8 * Real.exp (128 * P) ≤ L ^ 2)
    (hL0 : 0 ≤ L) : 1 / (Y / m) * Real.exp (T / 2) ≤ L := by
  have hY0 : 0 < Y := hcκ.trans_le hY
  have hE : 0 < Real.exp (128 * P) := Real.exp_pos _
  have hexpT : Real.exp T * (m * Y) = Real.exp (128 * P) := by
    have h1 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
    have h2 : η * Real.exp (128 * P) = 1 := by rw [hη, ← Real.exp_add]; simp
    rw [hT] at h1
    calc Real.exp T * (m * Y) = Real.exp T * (m * Y) * (η * Real.exp (128 * P)) := by
          rw [h2, mul_one]
      _ = (Real.exp T * (m * Y * η)) * Real.exp (128 * P) := by ring
      _ = Real.exp (128 * P) := by rw [h1, one_mul]
  have hhalf : Real.exp (T / 2) ^ 2 = Real.exp T := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hX0 : 0 ≤ 1 / (Y / m) * Real.exp (T / 2) := by positivity
  have hsq : (1 / (Y / m) * Real.exp (T / 2)) ^ 2 * Y ^ 3 = m * Real.exp (128 * P) := by
    rw [one_div_div, mul_pow, hhalf, ← hexpT]
    field_simp
  have hY3 : 1 ≤ Y ^ 3 * M := by
    have h1 : 1 ≤ cκ ^ 3 * M := by
      rw [div_le_iff₀ (by positivity)] at hMc
      linarith
    have h2 : cκ ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hcκ.le hY 3
    nlinarith [pow_pos hcκ 3]
  have hX2 : (1 / (Y / m) * Real.exp (T / 2)) ^ 2 ≤ M ^ 8 * Real.exp (128 * P) := by
    set X := 1 / (Y / m) * Real.exp (T / 2) with hXdef
    have h1 : X ^ 2 ≤ X ^ 2 * (Y ^ 3 * M) := by
      nlinarith [sq_nonneg X]
    have h2 : X ^ 2 * (Y ^ 3 * M) = (m * Real.exp (128 * P)) * M := by
      rw [← hsq]; ring
    have h3 : m * Real.exp (128 * P) * M ≤ M * Real.exp (128 * P) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmM hE.le) (by linarith)
    have h4 : M * Real.exp (128 * P) * M ≤ M ^ 8 * Real.exp (128 * P) := by
      have : M ^ 2 ≤ M ^ 8 := pow_le_pow_right₀ hM1 (by norm_num)
      nlinarith
    linarith
  exact (sq_le_sq₀ hX0 hL0).1 (hX2.trans hV)

/-- `B log K ≤ j` for `K = 𝔪/Y ≤ M/c` and `j ≥ R Λ`. -/
private theorem row_win_a {Bw R Λ j Y m M cκ : ℝ} (hcκ : 0 < cκ) (hY : cκ ≤ Y) (hm0 : 0 < m)
    (hmM : m ≤ M) (hM : M = Real.exp Λ) (hBw : 0 ≤ Bw) (hj : R * Λ ≤ j)
    (hbig : Bw * (-Real.log cκ) ≤ (R - Bw) * Λ) : Bw * Real.log (1 / (Y / m)) ≤ j := by
  have hY0 : 0 < Y := hcκ.trans_le hY
  have hM0 : 0 < M := hM ▸ Real.exp_pos _
  have hK : 1 / (Y / m) ≤ M / cκ := by
    rw [one_div_div]
    exact div_le_div₀ hM0.le hmM hcκ hY
  have hK0 : 0 < 1 / (Y / m) := by positivity
  have h1 : Real.log (1 / (Y / m)) ≤ Λ - Real.log cκ := by
    calc Real.log (1 / (Y / m)) ≤ Real.log (M / cκ) := Real.log_le_log hK0 hK
      _ = Λ - Real.log cκ := by rw [Real.log_div hM0.ne' hcκ.ne', hM, Real.log_exp]
  have := mul_le_mul_of_nonneg_left h1 hBw
  nlinarith

/-- `e^{-j} < Y` for `j ≥ R Λ`, `c ≤ Y` and `-log c < R Λ`. -/
private theorem exp_neg_lt_Y {R Λ j Y cκ : ℝ} (hcκ : 0 < cκ) (hY : cκ ≤ Y) (hj : R * Λ ≤ j)
    (hbig : -Real.log cκ < R * Λ) : Real.exp (-j) < Y := by
  have h1 : Real.exp (-j) < Real.exp (Real.log cκ) :=
    Real.exp_lt_exp.2 (by linarith)
  rw [Real.exp_log hcκ] at h1
  linarith

/-- `j ≤ η₁ p` from `j Λ ≤ 128 η₁ P`, `Λ ≥ 1` and `128 P ≤ p`. -/
private theorem row_win_d1 {j Λ P p η₁ : ℝ} (hj0 : 0 ≤ j) (hΛ : 1 ≤ Λ) (hη : 0 < η₁)
    (hjP : j * Λ ≤ 128 * η₁ * P) (hp : 128 * P ≤ p) : j ≤ η₁ * p := by
  have h1 : j ≤ j * Λ := le_mul_of_one_le_right hj0 hΛ
  nlinarith

/-- `i ≤ η₂ p` from `i ≤ u`, `P = u Λ`, `1 ≤ 128 η₂ Λ` and `128 P ≤ p`. -/
private theorem row_win_d2 {i u Λ P p η₂ : ℝ} (hi : i ≤ u) (hP : P = u * Λ) (hη : 0 < η₂)
    (hΛ : 1 ≤ 128 * η₂ * Λ) (hu0 : 0 ≤ u) (hp : 128 * P ≤ p) : i ≤ η₂ * p := by
  have h1 : u ≤ u * (128 * η₂ * Λ) := le_mul_of_one_le_right hu0 hΛ
  have h2 : u * (128 * η₂ * Λ) = 128 * η₂ * P := by rw [hP]; ring
  nlinarith

/-- `p ≤ c / (Y / 𝔪)` from `p / (𝔪 / Y) ≤ ε ≤ c`. -/
private theorem row_five {p m Y ε c : ℝ} (hm0 : 0 < m) (hY0 : 0 < Y) (h : p / (m / Y) ≤ ε)
    (hc : ε ≤ c) : p ≤ c / (Y / m) := by
  have e : c / (Y / m) = c * (m / Y) := by field_simp
  have h1 : p ≤ ε * (m / Y) := (div_le_iff₀ (div_pos hm0 hY0)).1 h
  rw [e]
  exact h1.trans (mul_le_mul_of_nonneg_right hc (div_pos hm0 hY0).le)

/-- `(Y/𝔪) Λ D ≤ 1` for `Y ≤ C Λ`, `𝔪 ≥ M / 2` and `2 C D Λ² ≤ M`. -/
private theorem gamma_small {Y m M Cκ Λ D : ℝ} (hY0 : 0 < Y) (hY : Y ≤ Cκ * Λ)
    (hm : M / 2 ≤ m) (hM0 : 0 < M) (hD : 0 ≤ D) (hΛ : 0 ≤ Λ)
    (hbig : 2 * Cκ * D * Λ ^ 2 ≤ M) : Y / m * Λ * D ≤ 1 := by
  have hCΛ : 0 ≤ Cκ * Λ := hY0.le.trans hY
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h1 : Y / m ≤ Cκ * Λ / (M / 2) := div_le_div₀ hCΛ hY (by positivity) hm
  calc Y / m * Λ * D ≤ Cκ * Λ / (M / 2) * Λ * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hΛ) hD
    _ = (2 * Cκ * D * Λ ^ 2) / M := by field_simp
    _ ≤ 1 := (div_le_one hM0).2 hbig

/-- A constant multiple of `(1 + log M)²` is eventually at most `P/Λ`, `P = M^{1 - 5·10^{-9}}`. -/
private theorem eventually_poly_log_le_u (C : ℝ) :
    ∀ᶠ M in atTop, C * (1 + Real.log M) ^ 2 ≤ Transmission.transP M / Real.log M := by
  filter_upwards [eventually_poly_log_le_transP 3 |C|,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with M h hΛ
  have hΛ0 : 0 < Real.log M := by linarith
  rw [le_div_iff₀ hΛ0]
  have h1 : C * (1 + Real.log M) ^ 2 ≤ |C| * (1 + Real.log M) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  calc C * (1 + Real.log M) ^ 2 * Real.log M ≤ |C| * (1 + Real.log M) ^ 2 * Real.log M :=
        mul_le_mul_of_nonneg_right h1 hΛ0.le
    _ ≤ |C| * (1 + Real.log M) ^ 3 := by
        have : (1 + Real.log M) ^ 3 = (1 + Real.log M) ^ 2 * (1 + Real.log M) := by ring
        rw [this]
        nlinarith [mul_nonneg (abs_nonneg C) (sq_nonneg (1 + Real.log M))]
    _ ≤ Transmission.transP M := h

/-- Elementary comparisons of `(1 + Λ)²` with `1`, `Λ`, `Λ²`, `1 + Λ` for `Λ ≥ 0`. -/
private theorem sq_one_add_ge {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    1 ≤ (1 + Λ) ^ 2 ∧ Λ ≤ (1 + Λ) ^ 2 ∧ Λ ^ 2 ≤ (1 + Λ) ^ 2 ∧ 1 + Λ ≤ (1 + Λ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Lower bounds on `Λ = log M` for large `M`. -/
private theorem regime_log (cκ R Bw ηin₂ C₂ : ℝ) (hR : 0 < Bw ∧ Bw < R) (hη : 0 < ηin₂) :
    ∀ᶠ M in atTop, 267 ≤ Real.log M ∧ 1 ≤ 128 * ηin₂ * Real.log M ∧
      -Real.log cκ < R * Real.log M ∧ Bw * (-Real.log cκ) ≤ (R - Bw) * Real.log M ∧
      4 * |C₂| ≤ Real.log M := by
  have hRB : 0 < R - Bw := by linarith [hR.2]
  have hR0 : 0 < R := by linarith [hR.1, hR.2]
  have t1 : (0 : ℝ) ≤ 1 / (128 * ηin₂) := by positivity
  have t2 : (0 : ℝ) ≤ (|Real.log cκ| + 1) / R := by positivity
  have t3 : (0 : ℝ) ≤ Bw * |Real.log cκ| / (R - Bw) := by
    have := hR.1; positivity
  have t4 : (0 : ℝ) ≤ 4 * |C₂| := by positivity
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
    (267 + 1 / (128 * ηin₂) + (|Real.log cκ| + 1) / R + Bw * |Real.log cκ| / (R - Bw) +
      4 * |C₂|)] with M hΛ
  refine ⟨by linarith, ?_, ?_, ?_, by linarith⟩
  · have h1 : 1 / (128 * ηin₂) ≤ Real.log M := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  · have h1 : (|Real.log cκ| + 1) / R ≤ Real.log M := by linarith
    rw [div_le_iff₀ hR0] at h1
    have := neg_le_abs (Real.log cκ)
    linarith
  · have h1 : Bw * |Real.log cκ| / (R - Bw) ≤ Real.log M := by linarith
    rw [div_le_iff₀ hRB] at h1
    have h2 : Bw * (-Real.log cκ) ≤ Bw * |Real.log cκ| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) hR.1.le
    linarith

/-- Lower bounds on `M` for large `M`. -/
private theorem regime_self (cκ Cκ Cs₁ Cs₂ : ℝ) (hCκ : 0 < Cκ) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ 1 / cκ ^ 3 ≤ M ∧ 2 / cκ ≤ M ∧
      2 * Cκ * (416000 * (|Cs₁| + 1) ^ 2) * Real.log M ^ 2 ≤ M ∧
      2 * Cκ * (300000 * (|Cs₂| + 1) ^ 2) * Real.log M ^ 2 ≤ M := by
  have a1 : 0 ≤ 2 * Cκ * (416000 * (|Cs₁| + 1) ^ 2) := by positivity
  have a2 : 0 ≤ 2 * Cκ * (300000 * (|Cs₂| + 1) ^ 2) := by positivity
  filter_upwards [eventually_ge_atTop (max 1 (max (1 / cκ ^ 3) (2 / cκ))),
    eventually_poly_log_le_self 2 (2 * Cκ * (416000 * (|Cs₁| + 1) ^ 2) +
      2 * Cκ * (300000 * (|Cs₂| + 1) ^ 2)),
    Real.tendsto_log_atTop.eventually_ge_atTop (0 : ℝ)] with M hMge hMpoly hΛ0
  have hW := sq_one_add_ge hΛ0
  have hm1 := le_max_left (1 : ℝ) (max (1 / cκ ^ 3) (2 / cκ))
  have hm2 := le_max_right (1 : ℝ) (max (1 / cκ ^ 3) (2 / cκ))
  have hm3 := le_max_left (1 / cκ ^ 3) (2 / cκ)
  have hm4 := le_max_right (1 / cκ ^ 3) (2 / cκ)
  have hW0 : 0 ≤ (1 + Real.log M) ^ 2 := sq_nonneg _
  have b1 := mul_le_mul_of_nonneg_left hW.2.2.1 a1
  have b2 := mul_le_mul_of_nonneg_left hW.2.2.1 a2
  have b3 := mul_nonneg a1 hW0
  have b4 := mul_nonneg a2 hW0
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · linarith
  · linarith

/-- Lower bounds on `P` for large `M`. -/
private theorem regime_P (cκ Cκ Cst ε : ℝ) (hc : 0 < cκ) (hCκ : 0 < Cκ) (hε : 0 < ε) :
    ∀ᶠ M in atTop, 5 * (1 + Real.log M) ≤ Transmission.transP M ∧
      3 * (Cκ * Real.log M + 1) ^ 2 ≤ Transmission.transP M ∧
      |Cst| * (Cκ * Real.log M) ≤ ε * (1 + 128 * Transmission.transP M) ∧
      2 / cκ ≤ 1 + Transmission.transP M / 2 ∧
      512 * |Cst| ≤ ε * Transmission.transP M ∧
      2 + |Cst| ≤ ε * (1 + Transmission.transP M) := by
  filter_upwards [eventually_poly_log_le_transP 2 5,
    eventually_poly_log_le_transP 2 (3 * (Cκ + 1) ^ 2),
    eventually_poly_log_le_transP 2 (|Cst| * Cκ / ε),
    eventually_poly_log_le_transP 2 (4 / cκ),
    eventually_poly_log_le_transP 2 (512 * |Cst| / ε),
    eventually_poly_log_le_transP 2 ((2 + |Cst|) / ε),
    Real.tendsto_log_atTop.eventually_ge_atTop (0 : ℝ)] with M h1 h2 h3 h4 h5 h6 hΛ0
  have hW := sq_one_add_ge hΛ0
  have hW0 : 0 ≤ (1 + Real.log M) ^ 2 := sq_nonneg _
  have hP0 : 0 ≤ Transmission.transP M := by
    have : 0 ≤ 5 * (1 + Real.log M) ^ 2 := by positivity
    linarith
  refine ⟨by linarith [hW.2.2.2], ?_, ?_, ?_, ?_, ?_⟩
  · have e : (Cκ * Real.log M + 1) ≤ (Cκ + 1) * (1 + Real.log M) := by nlinarith
    have e2 : (Cκ * Real.log M + 1) ^ 2 ≤ ((Cκ + 1) * (1 + Real.log M)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) e 2
    have e3 : 3 * (Cκ * Real.log M + 1) ^ 2 ≤ 3 * (Cκ + 1) ^ 2 * (1 + Real.log M) ^ 2 := by
      rw [mul_pow] at e2; linarith
    linarith
  · have e : ε * (|Cst| * Cκ / ε * (1 + Real.log M) ^ 2) = |Cst| * Cκ * (1 + Real.log M) ^ 2 := by
      field_simp
    have e1 := mul_le_mul_of_nonneg_left h3 hε.le
    have e2 : |Cst| * Cκ * Real.log M ≤ |Cst| * Cκ * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.2.1 (by positivity)
    nlinarith
  · have e1 : 4 / cκ ≤ Transmission.transP M := by
      have : 4 / cκ * 1 ≤ 4 / cκ * (1 + Real.log M) ^ 2 :=
        mul_le_mul_of_nonneg_left hW.1 (by positivity)
      linarith
    have : 2 / cκ = 4 / cκ / 2 := by ring
    linarith
  · have e : ε * (512 * |Cst| / ε * (1 + Real.log M) ^ 2) = 512 * |Cst| * (1 + Real.log M) ^ 2 := by
      field_simp
    have e1 := mul_le_mul_of_nonneg_left h5 hε.le
    have e2 : 512 * |Cst| * 1 ≤ 512 * |Cst| * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.1 (by positivity)
    linarith
  · have e : ε * ((2 + |Cst|) / ε * (1 + Real.log M) ^ 2) = (2 + |Cst|) * (1 + Real.log M) ^ 2 := by
      field_simp
    have e1 := mul_le_mul_of_nonneg_left h6 hε.le
    have e2 : (2 + |Cst|) * 1 ≤ (2 + |Cst|) * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.1 (by positivity)
    nlinarith

/-- Lower bounds on `u = P/Λ` for large `M`. -/
private theorem regime_u (cκ Cκ C₁ q₁ b₀ : ℝ) (hCκ : 0 < Cκ) (hq : q₁ < 1) (hb : 0 < b₀) :
    ∀ᶠ M in atTop, 1 ≤ Transmission.transP M / Real.log M ∧
      4 * Real.log M + 4 * Cκ ≤ Transmission.transP M / Real.log M ∧
      2 * (Cκ * Real.log M) ^ 2 ≤ Transmission.transP M / Real.log M ∧
      2 * Real.log M - 6 * Real.log cκ ≤ Transmission.transP M / Real.log M ∧
      1040 * Real.log M ≤ Transmission.transP M / Real.log M ∧
      |C₁| ≤ Transmission.transP M / Real.log M / 40 ∧
      1 < (1 - q₁) / 2 * (1 + Transmission.transP M / Real.log M) ∧
      1 < b₀ * (1 + Transmission.transP M / Real.log M) := by
  have hδ : 0 < (1 - q₁) / 2 := by linarith
  filter_upwards [eventually_poly_log_le_u 1, eventually_poly_log_le_u (4 + 4 * Cκ),
    eventually_poly_log_le_u (2 * Cκ ^ 2), eventually_poly_log_le_u (2 + 6 * |Real.log cκ|),
    eventually_poly_log_le_u 1040, eventually_poly_log_le_u (40 * |C₁|),
    eventually_poly_log_le_u (2 / (1 - q₁)), eventually_poly_log_le_u (1 / b₀),
    Real.tendsto_log_atTop.eventually_ge_atTop (0 : ℝ)] with M h1 h2 h3 h4 h5 h6 h7 h8 hΛ0
  have hW := sq_one_add_ge hΛ0
  have hW0 : 0 ≤ (1 + Real.log M) ^ 2 := sq_nonneg _
  refine ⟨by linarith [hW.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : 4 * Cκ * 1 ≤ 4 * Cκ * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.1 (by positivity)
    nlinarith [hW.2.1]
  · have e1 : 2 * Cκ ^ 2 * Real.log M ^ 2 ≤ 2 * Cκ ^ 2 * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.2.2.1 (by positivity)
    have e2 : 2 * (Cκ * Real.log M) ^ 2 = 2 * Cκ ^ 2 * Real.log M ^ 2 := by ring
    linarith
  · have e1 : 6 * |Real.log cκ| * 1 ≤ 6 * |Real.log cκ| * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.1 (by positivity)
    have e2 := neg_le_abs (Real.log cκ)
    nlinarith [hW.2.1]
  · nlinarith [hW.2.1]
  · have e1 : 40 * |C₁| * 1 ≤ 40 * |C₁| * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.1 (by positivity)
    linarith
  · have e1 : 2 / (1 - q₁) * 1 ≤ 2 / (1 - q₁) * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.1 (by positivity)
    have e2 : (1 - q₁) / 2 * (2 / (1 - q₁)) = 1 := by field_simp
    have e3 : 2 / (1 - q₁) ≤ Transmission.transP M / Real.log M := by linarith
    have e4 := mul_le_mul_of_nonneg_left e3 hδ.le
    nlinarith
  · have e1 : 1 / b₀ * 1 ≤ 1 / b₀ * (1 + Real.log M) ^ 2 :=
      mul_le_mul_of_nonneg_left hW.1 (by positivity)
    have e2 : b₀ * (1 / b₀) = 1 := by field_simp
    have e3 : 1 / b₀ ≤ Transmission.transP M / Real.log M := by linarith
    have e4 := mul_le_mul_of_nonneg_left e3 hb.le
    nlinarith

/-- `2 C Λ M ≤ e^{u/2}` for `M = e^Λ` once `4 Λ + 4 C ≤ u`. -/
private theorem two_mul_le_exp {Cκ Λ M u : ℝ} (hCκ : 0 < Cκ) (hM : M = Real.exp Λ)
    (hu : 4 * Λ + 4 * Cκ ≤ u) : 2 * Cκ * Λ * M ≤ Real.exp (u / 2) := by
  have hM0 : 0 < M := hM ▸ Real.exp_pos _
  have h1 : Λ ≤ M := by
    have := Real.add_one_le_exp Λ
    rw [← hM] at this
    linarith
  have h2 : 2 * Cκ ≤ Real.exp (2 * Cκ) := by linarith [Real.add_one_le_exp (2 * Cκ)]
  calc 2 * Cκ * Λ * M ≤ 2 * Cκ * M * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hM0.le
    _ = (2 * Cκ) * (M * M) := by ring
    _ ≤ Real.exp (2 * Cκ) * Real.exp (2 * Λ) := by
        refine mul_le_mul h2 (le_of_eq ?_) (by positivity) (Real.exp_pos _).le
        rw [hM, ← Real.exp_add]; congr 1; ring
    _ = Real.exp (2 * Cκ + 2 * Λ) := by rw [← Real.exp_add]
    _ ≤ Real.exp (u / 2) := Real.exp_le_exp.2 (by linarith)

/-- `a j ≤ u / 40` from `j Λ ≤ P / (40 (a + 1))` and `P = u Λ`. -/
private theorem return_time_field {a j u Λ P : ℝ} (hΛ : 0 < Λ) (hP : P = u * Λ) (ha : 0 ≤ a)
    (hu0 : 0 ≤ u) (hj : j * Λ ≤ 1 / (40 * (a + 1)) * P) : a * j ≤ u / 40 := by
  have h1 : j ≤ 1 / (40 * (a + 1)) * u := by
    have : j * Λ ≤ (1 / (40 * (a + 1)) * u) * Λ := by rw [hP] at hj; linarith
    exact le_of_mul_le_mul_right this hΛ
  have hq : a / (a + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc a * j ≤ a * (1 / (40 * (a + 1)) * u) := mul_le_mul_of_nonneg_left h1 ha
    _ = (u / 40) * (a / (a + 1)) := by field_simp
    _ ≤ (u / 40) * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = u / 40 := mul_one _

/-- The parameter rows of §40.1–40.3, uniform in `E`, `Y` and `j` over the window of
Proposition 19: `γ = Y/𝔪`, `L = L_*`, `i = markTime`, `T_g = obsTime`, `r = markVar`. -/
theorem ct_rows (cκ Cκ R Bw ηin₁ ηin₂ cvol₁ cvol₂ C₁ Cs₁ Cent C₂ Cs₂ q₁ b₀ Cst ε : ℝ) (nδ : ℕ)
    (hc : 0 < cκ ∧ cκ ≤ Cκ) (hR : 0 < Bw ∧ Bw < R) (hη : 0 < ηin₁ ∧ 0 < ηin₂)
    (hv : 0 < cvol₁ ∧ 0 < cvol₂) (hq : q₁ < 1) (hb : 0 < b₀) (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ E Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M → cκ * height M E ≤ Y →
      Y ≤ Cκ * height M E → ∀ j : ℝ, R * Real.log M ≤ j → j ≤ Cκ * lastTime M →
      (0 < Y / trialMass M ∧ Y / trialMass M ≤ 1 ∧
        1 / (Y / trialMass M) ≤ ((hostSide .transmission M : ℕ) : ℝ) ^ 2) ∧
      (pVol (hostSide .transmission M) = logVol .transmission M ∧
        128 * transP M + 8 * Real.log M + 1 ≤ pVol (hostSide .transmission M) ∧
        pVol (hostSide .transmission M) ≤ 128 * transP M + 8 * Real.log M + 2) ∧
      (0 < j ∧ j < markTime M Y ∧ markTime M Y < obsTime .transmission M Y ∧
        Real.exp (-j) < Y) ∧
      Window (hostSide .transmission M) Bw ηin₁ (1 / (Y / trialMass M)) j (markTime M Y) ∧
      Window (hostSide .transmission M) Bw ηin₂ (1 / (Y / trialMass M)) (markTime M Y)
        (obsTime .transmission M Y) ∧
      (pVol (hostSide .transmission M) ≤ cvol₁ / (Y / trialMass M) ∧
        pVol (hostSide .transmission M) ≤ cvol₂ / (Y / trialMass M)) ∧
      fieldEnv C₁ Cent j Cs₁ (pVol (hostSide .transmission M)) (1 / (Y / trialMass M))
        (markTime M Y - j) ≤ markVar M ^ (-(1 / 10 : ℝ)) ∧
      (1 + markVar M) * markVar M ^ (-(1 / 10 : ℝ)) ≤ 2 * Real.exp (1 / 5 * markTime M Y) ∧
      (∀ s : ℝ, markTime M Y ≤ s → s ≤ obsTime .transmission M Y →
        fieldEnv C₂ (1 / 5) (markTime M Y) Cs₂ (pVol (hostSide .transmission M))
          (1 / (Y / trialMass M)) (s - markTime M Y) ≤ etaF M ^ (-(1 / 100 : ℝ)) / 2) ∧
      Y * (markProb M * Real.exp (-transP M + transP M / 2) +
        Real.exp (transP M / 8) * markProb M) ≤ markVar M ^ (100 : ℕ) ∧
      (min cκ 1 ^ 2 * markVar M ≤ remVar (Y / trialMass M) (markTime M Y) ∧
        remVar (Y / trialMass M) (markTime M Y) ≤ 1 ∧
        markVar M ^ (3 / 2 : ℝ) ≤
          remVar (Y / trialMass M) (markTime M Y) / (1 / (Y / trialMass M))) ∧
      (1 + Real.log (((hostSide .transmission M : ℕ) : ℝ) ^ 2) ≤ markVar M ^ (-(1 / 2 : ℝ)) ∧
        1 + Real.log (((hostSide .transmission M : ℕ) : ℝ) ^ 2) ≤ etaF M ^ (-(1 / 2 : ℝ))) ∧
      (q₁ + markVar M ^ (80 : ℕ) < (1 + q₁) / 2 ∧ markVar M ≤ b₀ ∧ etaF M ≤ b₀) ∧
      Y * etaF M ^ (100 * (nδ + 100)) ≤ etaF M ^ (100 : ℕ) ∧
      (∀ s : ℝ, markTime M Y ≤ s → s ≤ obsTime .transmission M Y →
        min cκ 1 ^ 2 * etaF M ≤ remVar (Y / trialMass M) s ∧
          remVar (Y / trialMass M) s ≤ 1) ∧
      ((((hostSide .transmission M : ℕ) : ℝ) ^ 2) ^ (-60 : ℝ) ≤ etaF M ^ (40 : ℕ) ∧
        obsTime .transmission M Y - markTime M Y ≤ 128 * transP M) ∧
      2 * ((hostSide .transmission M : ℕ) : ℝ) ^ 2 *
          Real.exp (-(M * (((hostSide .transmission M : ℕ) : ℝ) ^ 2 / Y - 12) ^ 2 / 4)) ≤
        etaF M ^ (20 : ℕ) ∧
      (Cst * Y * etaF M ^ (49 * nδ + 4989) ≤ ε ∧
        Y * (markProb M + etaF M ^ (100 * (nδ + 100))) ≤ Y ^ 2 * markVar M ^ (6 / 5 : ℝ) ∧
        Cst * (1 + transP M) * (etaF M ^ (20 : ℕ) + Real.exp (-(transP M / 8))) ≤ ε ∧
        ((hostSide .transmission M : ℕ) : ℝ) ^ 2 *
          (2 * ((((hostSide .transmission M : ℕ) : ℝ) ^ 2) ^ (-60 : ℝ)) +
            Cst * etaF M ^ (20 : ℕ)) ≤ ε) := by
  have hCκ : 0 < Cκ := lt_of_lt_of_le hc.1 hc.2
  have hBw0 : 0 < Bw := hR.1
  have hR0 : 0 < R := lt_trans hR.1 hR.2
  have hη1 : 0 < ηin₁ := hη.1
  have e_rt1 := return_time_rows (R := Cκ) (b := 1) (c := cκ) (B := Cκ) (ε := 128 * ηin₁)
    hCκ one_pos hc.1 hCκ (by positivity)
  have e_rt6 := return_time_rows (R := Cκ) (b := 1) (c := cκ) (B := Cκ)
    (ε := 1 / (40 * (|C₁ * Cent| + 1))) hCκ one_pos hc.1 hCκ (by positivity)
  have e_div := logVol_div_K_transmission (B := Cκ) (ε := min cvol₁ cvol₂) hCκ
    (lt_min hv.1 hv.2)
  filter_upwards [Transmission.gate_parameters_eventually hc.1 hCκ, logVol_bounds,
    transmission_order hCκ hc.1 hCκ, e_rt1, e_rt6, e_div,
    regime_log cκ R Bw ηin₂ C₂ hR hη.2, regime_self cκ Cκ Cs₁ Cs₂ hCκ,
    regime_P cκ Cκ Cst ε hc.1 hCκ hε, regime_u cκ Cκ C₁ q₁ b₀ hCκ hq hb]
    with M hg hlv hord hrt1 hrt6 hdiv hlog hself hP hu
  obtain ⟨a1, a2, a3, a4, a5⟩ := hlog
  obtain ⟨m1, m2, m3, m4, m5⟩ := hself
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := hu
  intro E Y hY1 hY2 hY3 hY4 j hj1 hj2
  have hM0 : 0 < M := by linarith only [m1]
  have hΛ1 : 1 ≤ Real.log M := by linarith only [a1]
  have hΛ0 : 0 < Real.log M := by linarith only [a1]
  have hY0 : 0 < Y := lt_of_lt_of_le hc.1 hY1
  obtain ⟨hm1, hm2, hΛP, hK9, hK1, -⟩ := hg Y hY1 hY2
  have hmpos : 0 < Transmission.trialMass M := by linarith only [hm1, hM0]
  have hP0 : 0 ≤ Transmission.transP M := by linarith only [hΛP, hΛ0]
  obtain ⟨hlv1, hlv2⟩ := hlv .transmission hP0
  have hlv2' : logVol .transmission M ≤ 128 * Transmission.transP M + 8 * Real.log M + 2 := hlv2
  obtain ⟨hr0, hrM, hi1, hiT, hTp⟩ := hord E Y hY1 hY4
  have hjcap : j ≤ Cκ * M * dPow M (-(1 / 10000)) := by
    have h := hj2
    unfold lastTime at h
    calc j ≤ Cκ * (M * dPow M (-(1 / 10000))) := h
      _ = Cκ * M * dPow M (-(1 / 10000)) := by ring
  have hj0 : 0 ≤ j := by
    have := mul_pos hR0 hΛ0
    linarith only [hj1, this]
  have hji : j < markTime M Y := lt_of_le_of_lt hjcap hi1
  have hr : markVar M = Real.exp (-(Transmission.transP M / Real.log M)) := rfl
  have hη' : Transmission.etaF M = Real.exp (-128 * Transmission.transP M) := rfl
  have hMexp : M = Real.exp (Real.log M) := (Real.exp_log hM0).symm
  have hu0 : 0 ≤ Transmission.transP M / Real.log M := div_nonneg hP0 hΛ0.le
  have huP : Transmission.transP M / Real.log M ≤ Transmission.transP M := div_le_self hP0 hΛ1
  have hPu : Transmission.transP M = Transmission.transP M / Real.log M * Real.log M :=
    (div_mul_cancel₀ _ hΛ0.ne').symm
  have hη0 : 0 < Transmission.etaF M := Real.exp_pos _
  have hηr : Transmission.etaF M ≤ markVar M := by
    rw [hη', hr]; exact Real.exp_le_exp.2 (by linarith only [huP, hP0])
  have hM2 : 2 ≤ M := by
    have := Real.add_one_le_exp (Real.log M)
    rw [Real.exp_log hM0] at this
    linarith only [this, a1]
  have hr1 : markVar M ≤ 1 := by
    rw [hr]; exact Real.exp_le_one_iff.2 (by linarith only [hu0])
  have hmY1 : 1 ≤ Transmission.trialMass M * Y := by
    have h1 : 2 / cκ ≤ M := m3
    rw [div_le_iff₀ hc.1] at h1
    have h2 := mul_le_mul hm1 hY1 hc.1.le hmpos.le
    linarith only [h1, h2]
  have hi := exp_neg_markTime (M := M) (Y := Y) hmpos hY0
  have hT := exp_neg_obsTime (M := M) (Y := Y) hmpos hY0
  have hi_le : markTime M Y ≤ Transmission.transP M / Real.log M := markTime_le hi hr hη0 hmY1
  have hi_ge : Transmission.transP M / Real.log M / 2 ≤ markTime M Y :=
    markTime_ge hi hr hηr hη0 hm2 hmpos hY0 hY2 (two_mul_le_exp hCκ hMexp u2)
  have hi0 : 0 ≤ markTime M Y := by linarith
  have hηr1 : Transmission.etaF M + markVar M ≤ 1 := by
    have : markVar M ≤ 1 / 2 := by
      have h1 : M⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ hM0 two_pos]; linarith only [hM2]
      linarith only [h1, hrM]
    linarith only [hηr, this]
  have hTi : obsTime .transmission M Y - markTime M Y ≤ 128 * Transmission.transP M :=
    obsTime_sub_markTime_le hi hT hη' (mul_pos hmpos hY0) hηr1
  -- host side
  have hL1 : 1 ≤ hostSide .transmission M := (hostSide_props .transmission hM0).1
  have hL0 : (0 : ℝ) < ((hostSide .transmission M : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < hostSide .transmission M)
  have hpv : pVol (hostSide .transmission M) = logVol .transmission M := by
    unfold pVol logVol hostVol
    push_cast
    rfl
  have hpv' : 1 + Real.log (((hostSide .transmission M : ℕ) : ℝ) ^ 2) =
      logVol .transmission M := hpv
  have hlvp1 : 128 * Transmission.transP M + 8 * Real.log M + 1 ≤
      pVol (hostSide .transmission M) := by rw [hpv]; exact hlv1
  have hlvp2 : pVol (hostSide .transmission M) ≤
      128 * Transmission.transP M + 8 * Real.log M + 2 := by rw [hpv]; exact hlv2
  have hV : M ^ 8 * Real.exp (128 * Transmission.transP M) ≤
      ((hostSide .transmission M : ℕ) : ℝ) ^ 2 :=
    hostVol_bounds hL0 hM0 (by rw [hpv'] ; exact hlv1)
  have hM8 : 1 ≤ M ^ 8 := one_le_pow₀ (by linarith only [m1])
  have hexp1 : 1 ≤ Real.exp (128 * Transmission.transP M) :=
    Real.one_le_exp (by linarith only [hP0])
  have hV1 : Real.exp (128 * Transmission.transP M) ≤
      ((hostSide .transmission M : ℕ) : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hM8 (Real.exp_pos (128 * Transmission.transP M)).le
    linarith only [this, hV]
  have hlogV : Real.log (((hostSide .transmission M : ℕ) : ℝ) ^ 2) ≤
      128 * Transmission.transP M + 8 * Real.log M + 1 := by linarith only [hpv', hlv2']
  have hV2 : ((hostSide .transmission M : ℕ) : ℝ) ^ 2 ≤
      Real.exp (128 * Transmission.transP M + 8 * Real.log M + 1) :=
    hostVol_le (by positivity) hlogV
  have hp130 : pVol (hostSide .transmission M) ≤ 130 * Transmission.transP M := by
    linarith only [hlvp2, p1, hΛ1, hP0]
  have hp0 : 0 ≤ pVol (hostSide .transmission M) := by linarith only [hlvp1, hP0, hΛ0]
  have hg0 : 0 < Y / Transmission.trialMass M := div_pos hY0 hmpos
  have hgs1 : Y / Transmission.trialMass M * Real.log M * (416000 * (|Cs₁| + 1) ^ 2) ≤ 1 :=
    gamma_small hY0 hY2 hm1 hM0 (by positivity) hΛ0.le m4
  have hgs2 : Y / Transmission.trialMass M * (300000 * (|Cs₂| + 1) ^ 2) ≤ 1 := by
    have h := gamma_small hY0 hY2 hm1 hM0 (by positivity) hΛ0.le m5
    have h2 : 0 ≤ Y / Transmission.trialMass M * (300000 * (|Cs₂| + 1) ^ 2) := by positivity
    have h3 := le_mul_of_one_le_right h2 hΛ1
    calc Y / Transmission.trialMass M * (300000 * (|Cs₂| + 1) ^ 2)
        ≤ Y / Transmission.trialMass M * (300000 * (|Cs₂| + 1) ^ 2) * Real.log M := h3
      _ = Y / Transmission.trialMass M * Real.log M * (300000 * (|Cs₂| + 1) ^ 2) := by ring
      _ ≤ 1 := h
  -- remaining variance
  have hrem_i : remVar (Y / Transmission.trialMass M) (markTime M Y) =
      Y ^ 2 * (Transmission.etaF M + markVar M) := remVar_at_markTime hi hmpos
  have hrem_T : remVar (Y / Transmission.trialMass M) (obsTime .transmission M Y) =
      Y ^ 2 * Transmission.etaF M := remVar_at_obsTime hT hmpos
  have hrow10 := row_rem_mark hc.1 hY1 hY2 hmpos hm2 hMexp hηr hη0 hr u3 u4
  have hwa : Bw * Real.log (1 / (Y / Transmission.trialMass M)) ≤ j :=
    row_win_a hc.1 hY1 hmpos hm2 hMexp hBw0.le hj1 a4
  have hwlast : 1 / (Y / Transmission.trialMass M) *
      Real.exp (obsTime .transmission M Y / 2) ≤ ((hostSide .transmission M : ℕ) : ℝ) :=
    window_last hmpos hm2 hc.1 hY1 hT hη' (by linarith only [m1]) m2 hV hL0.le
  have hK0 : 0 < 1 / (Y / Transmission.trialMass M) := by positivity
  have hp128 : 128 * Transmission.transP M ≤ pVol (hostSide .transmission M) := by
    linarith only [hlvp1, hΛ0]
  have hjP : j * Real.log M ≤ 128 * ηin₁ * Transmission.transP M :=
    (hrt1 .transmission trivial E Y hY1 hY4 j hj0 hjcap).1
  refine ⟨⟨hg0, ?_, ?_⟩, ⟨hpv, hlvp1, hlvp2⟩, ⟨?_, hji, hiT, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (div_le_one hmpos).2 ((one_le_div hY0).1 hK1)
  · rw [one_div_div]
    have h1 : Transmission.trialMass M / Y ≤ M / cκ := div_le_div₀ hM0.le hm2 hc.1 hY1
    have h3 : 1 / cκ ≤ M := by
      have : 1 / cκ ≤ 2 / cκ := div_le_div_of_nonneg_right (by norm_num) hc.1.le
      linarith only [this, m3]
    have h2 : M / cκ ≤ M ^ 8 := by
      calc M / cκ = M * (1 / cκ) := by ring
        _ ≤ M * M := mul_le_mul_of_nonneg_left h3 hM0.le
        _ = M ^ 2 := by ring
        _ ≤ M ^ 8 := pow_le_pow_right₀ (by linarith only [m1]) (by norm_num)
    have h4 : M ^ 8 ≤ ((hostSide .transmission M : ℕ) : ℝ) ^ 2 :=
      le_trans (le_mul_of_one_le_right (by positivity) hexp1) hV
    linarith only [h1, h2, h4]
  · have := mul_pos hR0 hΛ0
    linarith only [hj1, this]
  · exact exp_neg_lt_Y hc.1 hY1 hj1 a3
  · refine ⟨hwa, hji.le, ?_, row_win_d1 hj0 hΛ1 hη1 hjP hp128, ?_⟩
    · rw [hpv]; exact hiT.le.trans hTp
    · calc 1 / (Y / Transmission.trialMass M) * Real.exp (markTime M Y / 2)
          ≤ 1 / (Y / Transmission.trialMass M) * Real.exp (obsTime .transmission M Y / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hiT])) hK0.le
        _ ≤ _ := hwlast
  · refine ⟨hwa.trans hji.le, hiT.le, ?_, row_win_d2 hi_le hPu hη.2 a2 hu0 hp128, hwlast⟩
    rw [hpv]; exact hTp
  · rw [hpv]
    exact row_five (c := cvol₁) hmpos hY0 (hdiv E Y hY0 hY4) (min_le_left _ _)
  · rw [hpv]
    exact row_five (c := cvol₂) hmpos hY0 (hdiv E Y hY0 hY4) (min_le_right _ _)
  · have hCj : |C₁ * Cent| * j ≤ Transmission.transP M / Real.log M / 40 :=
      return_time_field hΛ0 hPu (abs_nonneg _) hu0
        (hrt6 .transmission trivial E Y hY1 hY4 j hj0 hjcap).1
    have e : markVar M ^ (-(1 / 10 : ℝ)) =
        Real.exp (Transmission.transP M / Real.log M / 10) := by
      rw [hr, ← Real.exp_mul]; congr 1; ring
    rw [e]
    exact row_field_early hj0 hji.le hi_le u1 hPu hΛ1 hp0 hp130 hg0 hgs1 u6 hCj
  · exact row_seven hr hr1 hi_ge
  · intro s his hsT
    have e : Transmission.etaF M ^ (-(1 / 100 : ℝ)) =
        Real.exp (128 / 100 * Transmission.transP M) := by
      rw [hη', ← Real.exp_mul]; congr 1; ring
    rw [e]
    have hP4 : 4 ≤ Transmission.transP M := by linarith only [p1, hΛ1]
    have hC : |C₂| ≤ Transmission.transP M / 4 := by linarith only [a5, hΛP]
    exact row_field_late hi0 his hTi hsT hi_le hPu hP4 hp0 hp130 hg0 hgs2 hC a5
  · have hbig9 : 2 * (Cκ * Real.log M) ≤ Transmission.transP M / 2 := by
      nlinarith only [p2, sq_nonneg (Cκ * Real.log M - 1), mul_pos hCκ hΛ0]
    exact row_nine hr hY0 hY2 hPu hu0 (by linarith only [a1]) hbig9
  · rw [hrem_i]; exact hrow10.1
  · rw [hrem_i]; exact hrow10.2.1
  · rw [hrem_i]; exact hrow10.2.2
  · exact (row_eleven (p := pVol (hostSide .transmission M)) hr hη' hPu hΛ1 u5 hp130).1
  · exact (row_eleven (p := pVol (hostSide .transmission M)) hr hη' hPu hΛ1 u5 hp130).2
  · exact (row_twelve hq hb hr hη' hu0 huP u7 u8).1
  · exact (row_twelve hq hb hr hη' hu0 huP u7 u8).2.1
  · exact (row_twelve hq hb hr hη' hu0 huP u7 u8).2.2
  · have hbig13 : Cκ * Real.log M ≤ 1 * (1 + 128 * Transmission.transP M) := by
      nlinarith only [p2, sq_nonneg (Cκ * Real.log M), mul_pos hCκ hΛ0, hP0]
    exact row_thirteen nδ hη' hP0 hY0 hY2 hbig13
  · intro s his hsT
    have hs1 : Real.exp (-obsTime .transmission M Y) ≤ Real.exp (-s) :=
      Real.exp_le_exp.2 (by linarith only [hsT])
    have hs2 : Real.exp (-s) ≤ Real.exp (-markTime M Y) :=
      Real.exp_le_exp.2 (by linarith only [his])
    refine ⟨?_, ?_⟩
    · have h1 : remVar (Y / Transmission.trialMass M) (obsTime .transmission M Y) ≤
          remVar (Y / Transmission.trialMass M) s := by
        unfold remVar; exact mul_le_mul_of_nonneg_left hs1 hg0.le
      rw [hrem_T] at h1
      have hmin : min cκ 1 ^ 2 ≤ Y ^ 2 :=
        pow_le_pow_left₀ (le_min hc.1.le zero_le_one) ((min_le_left _ _).trans hY1) 2
      exact (mul_le_mul_of_nonneg_right hmin hη0.le).trans h1
    · have h1 : remVar (Y / Transmission.trialMass M) s ≤
          remVar (Y / Transmission.trialMass M) (markTime M Y) := by
        unfold remVar; exact mul_le_mul_of_nonneg_left hs2 hg0.le
      rw [hrem_i] at h1
      exact h1.trans hrow10.2.1
  · exact row_negpow hP0 hV1
  · exact hTi
  · exact row_gauss hY0 hY2 hCκ hΛ1 (by linarith only [m1]) hΛP p2 hV1 hlogV
  · exact row_17a (n := 49 * nδ + 4989) (by omega) hη' hP0 hε hY0 hY2 p3
  · exact row_17b (N := 100 * (nδ + 100)) (by omega) hη' hr hc.1 hY1 hPu
      (by linarith only [a1]) hu0 p4
  · exact row_17c hη' hε (by linarith only [p1, hΛ0]) p5
  · exact row_17d hη' hε (by linarith only [p1, hP0, hΛ0]) hP0 hV1 hV2 p6

end Anderson2D.Native
