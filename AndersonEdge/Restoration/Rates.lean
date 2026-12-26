module

public import AndersonEdge.Restoration.Level
public import AndersonEdge.Response.Schedule
public import AndersonEdge.Sources.Quot

/-!
# The exponents of a return at a level

§42 [sec:restoration]: the logarithm of the entries before a return against the exponent of the
tests, the regularizer of the retained space, the discarded part, and the number of columns.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### Thresholds of `u` -/

/-- A positive power of `u` is eventually above every constant. -/
private lemma rates_const (C : ℝ) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ u : ℝ in Filter.atTop, C ≤ c * u ^ e := by
  filter_upwards [(tendsto_rpow_atTop he).eventually_ge_atTop (C / c)] with u hu
  rw [div_le_iff₀ hc] at hu
  linarith

/-- A positive power of `u` is eventually above every multiple of `log u`. -/
private lemma rates_log (C : ℝ) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ u : ℝ in Filter.atTop, C * Real.log u ≤ c * u ^ e := by
  have h := (isLittleO_log_rpow_atTop he).bound (show 0 < c / (|C| + 1) by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with u hu h1
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] at hu
  calc C * Real.log u ≤ (|C| + 1) * Real.log u :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.log_nonneg h1)
    _ ≤ (|C| + 1) * (c / (|C| + 1) * u ^ e) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = c * u ^ e := by field_simp

/-- A negative power of `u` is eventually below every positive constant, also after a factor. -/
private lemma rates_neg (C : ℝ) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ u : ℝ in Filter.atTop, C * u ^ (-e) ≤ c := by
  have h := (tendsto_rpow_neg_atTop he).const_mul C
  rw [mul_zero] at h
  exact h.eventually_le_const hc

/-! ### The scales (31.3) as powers of `u` -/

private lemma rates_slope {u : ℝ} (hu : 0 < u) (n : ℕ) :
    levelSlope u n = u ^ (-(4 / 10 ^ 9 * ((n - numOrd : ℕ) : ℝ))) := by
  unfold levelSlope
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h]
    simp
  · unfold lateSlope scaleD
    rw [← Real.rpow_mul hu.le]
    congr 1
    ring

/-- The scales of (31.3) [eq:R3] are powers `u^{e_n}` and their products with the slopes are powers
`u^{p_n}`: from one level to the next `e_n` grows by `6·10^{−9}` at least and `p_n` by `2·10^{−9}`
at least, and `p_n ≥ 0.00013`. -/
private lemma rates_exponents : ∃ e p : ℕ → ℝ,
    (∀ u : ℝ, 0 < u → ∀ n, levelScale u n = u ^ e n ∧
      levelSlope u n * levelScale u n = u ^ p n) ∧
    (∀ n, e n + 6 / 10 ^ 9 ≤ e (n + 1) ∧ p n + 2 / 10 ^ 9 ≤ p (n + 1)) ∧
    ∀ n, 1 ≤ n → 13 / 100000 ≤ p n := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun n : ℕ =>
      if n ≤ numOrd then (13 / 10 + ordRate * ((n : ℝ) - 1)) / 10000
      else 1 - 4 / 1000000 + 6 / 10 ^ 9 * ((n - numOrd : ℕ) : ℝ) := ⟨_, rfl⟩
  have hH : (numOrd : ℝ) = 100000001 := by
    unfold numOrd
    norm_num
  have h1H : 1 ≤ numOrd := by
    unfold numOrd
    omega
  have hord : ∀ n, n ≤ numOrd → e n = (13 / 10 + ordRate * ((n : ℝ) - 1)) / 10000 := by
    intro n hn
    rw [he]
    exact ite_eq_left hn
  have hlate : ∀ n, numOrd < n →
      e n = 1 - 4 / 1000000 + 6 / 10 ^ 9 * ((n - numOrd : ℕ) : ℝ) := by
    intro n hn
    rw [he]
    exact ite_eq_right (not_le.2 hn)
  have hstep : ∀ n, e n + 6 / 10 ^ 9 ≤ e (n + 1) ∧
      e n + -(4 / 10 ^ 9 * ((n - numOrd : ℕ) : ℝ)) + 2 / 10 ^ 9 ≤
        e (n + 1) + -(4 / 10 ^ 9 * ((n + 1 - numOrd : ℕ) : ℝ)) := by
    intro n
    rcases lt_trichotomy n numOrd with h | h | h
    · have h1 : n + 1 ≤ numOrd := h
      have e1 : e (n + 1) = e n + ordRate / 10000 := by
        rw [hord _ h1, hord _ h.le]
        push_cast
        ring
      have hr : (6 / 10 ^ 9 : ℝ) ≤ ordRate / 10000 := by
        unfold ordRate
        norm_num
      rw [e1, Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h.le]
      exact ⟨by linarith, by linarith⟩
    · have e1 : e n = 1 - 4 / 1000000 := by
        rw [hord _ h.le, h, hH]
        unfold ordRate
        norm_num
      have e2 : e (n + 1) = 1 - 4 / 1000000 + 6 / 10 ^ 9 := by
        rw [hlate _ (by omega), show n + 1 - numOrd = 1 by omega]
        norm_num
      rw [e1, e2, show n + 1 - numOrd = 1 by omega, show n - numOrd = 0 by omega]
      norm_num
    · have e1 : ((n + 1 - numOrd : ℕ) : ℝ) = ((n - numOrd : ℕ) : ℝ) + 1 := by
        rw [show n + 1 - numOrd = n - numOrd + 1 by omega]
        push_cast
        ring
      rw [hlate _ h, hlate _ (by omega), e1]
      exact ⟨by linarith, by linarith⟩
  have hsc : ∀ u : ℝ, 0 < u → ∀ n, levelScale u n = u ^ e n := by
    intro u hu n
    unfold levelScale
    split_ifs with h
    · rw [hord n h]
      unfold ordScale scaleD
      rw [← Real.rpow_mul hu.le]
      congr 1
      ring
    · have h1 := (schedule_exponents hu).2.2.1
      have h2 : u * u ^ (1 / 10000 * -(4 / 100) : ℝ) = u ^ (1 + 1 / 10000 * -(4 / 100) : ℝ) := by
        rw [Real.rpow_add hu, Real.rpow_one]
      rw [hlate n (not_le.1 h)]
      unfold lateScale
      rw [h1]
      unfold scaleD
      rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le, h2, ← Real.rpow_add hu]
      congr 1
      ring
  refine ⟨e, fun n => e n + -(4 / 10 ^ 9 * ((n - numOrd : ℕ) : ℝ)),
    fun u hu n => ⟨hsc u hu n, ?_⟩, hstep, fun n hn => ?_⟩
  all_goals dsimp only
  · rw [rates_slope hu, hsc u hu, ← Real.rpow_add hu, add_comm]
  · induction n, hn using Nat.le_induction with
    | base =>
      rw [hord 1 h1H, Nat.sub_eq_zero_of_le h1H]
      norm_num
    | succ n hn ih =>
      have := (hstep n).2
      linarith

private lemma rates_slope_le {u : ℝ} (hu : 1 ≤ u) (n : ℕ) : levelSlope u n ≤ 1 := by
  rw [rates_slope (zero_lt_one.trans_le hu)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hu (neg_nonpos.2 (by positivity))

private lemma rates_slope_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < levelSlope u n := by
  rw [rates_slope hu]
  exact Real.rpow_pos_of_pos hu _

/-- Up to the last level the slope is at least `D^{−0.02}`. -/
private lemma rates_slope_ge {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : n ≤ lastLevel) :
    u ^ (-(2 / 10 ^ 6) : ℝ) ≤ levelSlope u n := by
  rw [rates_slope (zero_lt_one.trans_le hu)]
  refine Real.rpow_le_rpow_of_exponent_le hu (neg_le_neg ?_)
  have h : n - numOrd ≤ 500 := by
    unfold lastLevel numLate at hn
    omega
  have h' : ((n - numOrd : ℕ) : ℝ) ≤ 500 := by exact_mod_cast h
  linarith

/-- The rounded times of a level: the time and its product with the slope are at least
`D^{1.3}`. -/
private lemma rates_time {u : ℝ} {τ : ℕ → ℝ} (hu : 1 ≤ u) (hτ : RoundedTimes u τ) {n : ℕ}
    (hn : 1 ≤ n) :
    u ^ (13 / 100000 : ℝ) ≤ levelSlope u n * τ n ∧ u ^ (13 / 100000 : ℝ) ≤ τ n := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  obtain ⟨e, p, hpow, -, hge⟩ := rates_exponents
  have h1 : u ^ (13 / 100000 : ℝ) ≤ levelSlope u n * τ n :=
    calc u ^ (13 / 100000 : ℝ) ≤ u ^ p n := Real.rpow_le_rpow_of_exponent_le hu (hge n hn)
      _ = levelSlope u n * levelScale u n := (hpow u hu0 n).2.symm
      _ ≤ levelSlope u n * τ n :=
          mul_le_mul_of_nonneg_left (hτ n).1 (rates_slope_pos hu0 n).le
  have h0 : 0 ≤ τ n := by
    refine le_trans ?_ (hτ n).1
    rw [(hpow u hu0 n).1]
    exact Real.rpow_nonneg hu0.le _
  exact ⟨h1, h1.trans (mul_le_of_le_one_left h0 (rates_slope_le hu n))⟩

/-- The ratio of consecutive times. -/
private lemma rates_prev_time {u : ℝ} {τ : ℕ → ℝ} (hu : 1 ≤ u) (hτ : RoundedTimes u τ)
    (n : ℕ) : τ n ≤ u ^ (-(6 / 10 ^ 9) : ℝ) * τ (n + 1) + 1 := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  obtain ⟨e, p, hpow, hstep, -⟩ := rates_exponents
  have h : levelScale u n ≤ u ^ (-(6 / 10 ^ 9) : ℝ) * levelScale u (n + 1) := by
    rw [(hpow u hu0 n).1, (hpow u hu0 (n + 1)).1, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith [(hstep n).1])
  have h' := mul_le_mul_of_nonneg_left (hτ (n + 1)).1
    (Real.rpow_nonneg hu0.le (-(6 / 10 ^ 9) : ℝ))
  linarith [(hτ n).2]

/-- The ratio of consecutive products of slope and time. -/
private lemma rates_prev_mul {u : ℝ} {τ : ℕ → ℝ} (hu : 1 ≤ u) (hτ : RoundedTimes u τ)
    (n : ℕ) :
    levelSlope u n * τ n ≤
      u ^ (-(2 / 10 ^ 9) : ℝ) * (levelSlope u (n + 1) * τ (n + 1)) + 1 := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  obtain ⟨e, p, hpow, hstep, -⟩ := rates_exponents
  have h : levelSlope u n * levelScale u n ≤
      u ^ (-(2 / 10 ^ 9) : ℝ) * (levelSlope u (n + 1) * levelScale u (n + 1)) := by
    rw [(hpow u hu0 n).2, (hpow u hu0 (n + 1)).2, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith [(hstep n).2])
  have h' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hτ (n + 1)).1 (rates_slope_pos hu0 (n + 1)).le)
    (Real.rpow_nonneg hu0.le (-(2 / 10 ^ 9) : ℝ))
  have h1 := mul_le_mul_of_nonneg_left (hτ n).2 (rates_slope_pos hu0 n).le
  rw [mul_add, mul_one] at h1
  linarith [rates_slope_le hu n]

/-! ### The rows -/

/-- **The logarithm before a return**: for all times rounded from the levels, the scale of (34.1)
[eq:L15] at the end of the leg from the stage `m ≥ 1` is at most `θa_nT_n/200`, and every multiple
of `log(eu)` is too. At the first late round the last ordinary time is `D^{−0.00002}` of
`a_1t_1`. -/
theorem start_row (θ Cb Cl CD M : ℝ) (hθ : 0 < θ) (hCb : 0 ≤ Cb) (hCl : 0 ≤ Cl) (hCD : 0 ≤ CD) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u : ℝ) (τ : ℕ → ℝ) (K : StageConst) (m : ℕ), u₀ ≤ u → RoundedTimes u τ →
      K.θ = θ → K.Cb = Cb → 1 ≤ m → m ≤ lastLevel → 0 ≤ K.Cl m → K.Cl m ≤ Cl → 0 ≤ K.CD m →
      K.CD m ≤ CD →
        K.bl u τ m (τ m) + 1 ≤ retT θ u m / 200 * τ m ∧
        M * Real.log (Real.exp 1 * u) ≤ retT θ u m / 200 * τ m := by
  have hκ : 0 < θ / 1200 := by positivity
  have h : ∀ᶠ u : ℝ in Filter.atTop, 1 ≤ u ∧
      Cl + Cl * Cb * (1 + θ) + 1 ≤ θ / 1200 * u ^ (13 / 100000 : ℝ) ∧
      Cl * Cb ≤ θ / 1200 * u ^ (1 / 200000 : ℝ) ∧
      Cl * Cb * Real.log u ≤ θ / 1200 * u ^ (13 / 100000 : ℝ) ∧
      Cl * Cb * θ * u ^ (-(2 / 10 ^ 9) : ℝ) ≤ θ / 1200 ∧
      2 ≤ θ / 1200 * u ^ (1 / 200000 : ℝ) ∧
      2 * CD ≤ θ / 1200 * u ^ (1 / 200000 : ℝ) ∧
      |M| ≤ θ / 1200 * u ^ (13 / 100000 : ℝ) ∧
      |M| * Real.log u ≤ θ / 1200 * u ^ (13 / 100000 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      rates_const (Cl + Cl * Cb * (1 + θ) + 1) hκ (show (0 : ℝ) < 13 / 100000 by norm_num),
      rates_const (Cl * Cb) hκ (show (0 : ℝ) < 1 / 200000 by norm_num),
      rates_log (Cl * Cb) hκ (show (0 : ℝ) < 13 / 100000 by norm_num),
      rates_neg (Cl * Cb * θ) hκ (show (0 : ℝ) < 2 / 10 ^ 9 by norm_num),
      rates_const 2 hκ (show (0 : ℝ) < 1 / 200000 by norm_num),
      rates_const (2 * CD) hκ (show (0 : ℝ) < 1 / 200000 by norm_num),
      rates_const |M| hκ (show (0 : ℝ) < 13 / 100000 by norm_num),
      rates_log |M| hκ (show (0 : ℝ) < 13 / 100000 by norm_num)] with u h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨u₀, h₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max u₀ 1, le_max_right _ _, fun u τ K m hu hτ hθ' hCb' hm1 hm2 hCl0 hCl1 hCD0 hCD1 => ?_⟩
  obtain ⟨hu1, c1, c2, c3, c4, c5, c6, c7, c8⟩ := h₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  obtain ⟨hX, hT⟩ := rates_time hu1 hτ hm1
  set X := levelSlope u m * τ m with hXdef
  have hYone : 1 ≤ u ^ (13 / 100000 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hT1 : 1 ≤ τ m := hYone.trans hT
  have hX0 : 0 ≤ X := (zero_le_one.trans hYone).trans hX
  have hR : retT θ u m / 200 * τ m = θ * X / 200 := by
    rw [retT, hXdef]
    ring
  have hκX : θ / 1200 * u ^ (13 / 100000 : ℝ) ≤ θ / 1200 * X :=
    mul_le_mul_of_nonneg_left hX hκ.le
  have hsix : θ * X / 200 = 6 * (θ / 1200 * X) := by ring
  -- the logarithm of the entries after the last change
  have hb : 0 ≤ K.b u τ m ∧ K.b u τ m ≤
      Cb * (1 + √(insertTime u) + Real.log u + θ + θ * u ^ (-(2 / 10 ^ 9) : ℝ) * X) := by
    have hs : 0 ≤ √(insertTime u) := Real.sqrt_nonneg _
    have hr : 0 ≤ θ * u ^ (-(2 / 10 ^ 9) : ℝ) * X :=
      mul_nonneg (mul_nonneg hθ.le (Real.rpow_nonneg hu0.le _)) hX0
    obtain rfl | ⟨k, rfl⟩ : m = 1 ∨ ∃ k, m = k + 2 := by
      rcases Nat.lt_or_ge m 2 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr ⟨m - 2, by omega⟩
    · simp only [StageConst.b, hCb']
      exact ⟨mul_nonneg hCb (by linarith), mul_le_mul_of_nonneg_left (by linarith) hCb⟩
    · have hprev := rates_prev_mul hu1 hτ (k + 1)
      have h0 := (rates_time hu1 hτ (show 1 ≤ k + 1 by omega)).1
      have h0' : 0 ≤ levelSlope u (k + 1) * τ (k + 1) :=
        (Real.rpow_nonneg hu0.le _).trans h0
      simp only [StageConst.b, hCb', hθ', mul_assoc θ (levelSlope u (k + 1))]
      refine ⟨mul_nonneg hCb (by linarith [mul_nonneg hθ.le h0']),
        mul_le_mul_of_nonneg_left ?_ hCb⟩
      have h1 := mul_le_mul_of_nonneg_left hprev hθ.le
      rw [show k + 1 + 1 = k + 2 from rfl, ← hXdef, mul_add, mul_one] at h1
      rw [mul_assoc θ (u ^ (-(2 / 10 ^ 9) : ℝ))]
      linarith
  -- the term with the constant of the leg
  have t1 : K.Cl m * (1 + K.b u τ m) ≤
      (Cl + Cl * Cb * (1 + θ)) + Cl * Cb * √(insertTime u) + Cl * Cb * Real.log u +
        Cl * Cb * θ * u ^ (-(2 / 10 ^ 9) : ℝ) * X := by
    refine (mul_le_mul hCl1 (add_le_add_right hb.2 1) (by linarith [hb.1]) hCl).trans
      (le_of_eq ?_)
    ring
  have t2 : Cl * Cb * √(insertTime u) ≤ θ / 1200 * X := by
    have hs : √(insertTime u) ≤ u ^ (125 / 1000000 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      unfold insertTime
      rw [← Real.rpow_mul hu0.le]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by unfold fineExp; norm_num)
    refine le_trans (mul_le_mul c2 hs (Real.sqrt_nonneg _)
      (mul_nonneg hκ.le (Real.rpow_nonneg hu0.le _))) (le_trans (le_of_eq ?_) hκX)
    rw [mul_assoc, ← Real.rpow_add hu0]
    norm_num
  have t3 : Cl * Cb * Real.log u ≤ θ / 1200 * X := c3.trans hκX
  have t4 : Cl * Cb * θ * u ^ (-(2 / 10 ^ 9) : ℝ) * X ≤ θ / 1200 * X :=
    mul_le_mul_of_nonneg_right c4 hX0
  have t0 : Cl + Cl * Cb * (1 + θ) + 1 ≤ θ / 1200 * X := c1.trans hκX
  -- the terms with the time
  have hslope := rates_slope_ge hu1 hm2
  have hsq : √(1 + τ m) ≤ θ / 1200 * X := by
    have h1 : √(1 + τ m) ≤ 2 * √(τ m) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    have h2 : u ^ (65 / 1000000 : ℝ) ≤ √(τ m) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      refine le_trans (le_of_eq ?_) hT
      norm_num
    have h3 : u ^ (1 / 200000 : ℝ) ≤ levelSlope u m * √(τ m) := by
      refine le_trans ?_ (mul_le_mul hslope h2 (Real.rpow_nonneg hu0.le _)
        (rates_slope_pos hu0 m).le)
      rw [← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have h4 : 2 ≤ θ / 1200 * (levelSlope u m * √(τ m)) :=
      c5.trans (mul_le_mul_of_nonneg_left h3 hκ.le)
    refine h1.trans ((mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
    rw [mul_assoc, mul_assoc, Real.mul_self_sqrt (by linarith)]
  have hvol : K.CD m * ((1 + τ m) / √u) ≤ θ / 1200 * X := by
    have h1 : u ^ (1 / 200000 : ℝ) ≤ levelSlope u m * √u := by
      rw [Real.sqrt_eq_rpow]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hslope (Real.rpow_nonneg hu0.le _))
      rw [← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have h2 : 2 * CD ≤ θ / 1200 * (levelSlope u m * √u) :=
      c6.trans (mul_le_mul_of_nonneg_left h1 hκ.le)
    have h3 : CD * ((1 + τ m) / √u) ≤ θ / 1200 * X := by
      rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.2 hu0)]
      have h4 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hT1)
      have h5 := mul_le_mul_of_nonneg_left (show 1 + τ m ≤ 2 * τ m by linarith) hCD
      calc CD * (1 + τ m) ≤ 2 * CD * τ m := by linarith
        _ ≤ θ / 1200 * (levelSlope u m * √u) * τ m := h4
        _ = θ / 1200 * X * √u := by
          rw [hXdef]
          ring
    exact (mul_le_mul_of_nonneg_right hCD1 (div_nonneg (by linarith) (Real.sqrt_nonneg _))).trans h3
  refine ⟨?_, ?_⟩
  · rw [hR, hsix, StageConst.bl]
    linarith
  · have h1 : Real.log (Real.exp 1 * u) = 1 + Real.log u := by
      rw [Real.log_mul (Real.exp_ne_zero _) hu0.ne', Real.log_exp]
    have h2 : M * (1 + Real.log u) ≤ |M| + |M| * Real.log u := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self M) (by linarith)).trans (le_of_eq ?_)
      ring
    have h3 := c7.trans hκX
    have h4 := c8.trans hκX
    have h5 : 0 ≤ θ / 1200 * X := mul_nonneg hκ.le hX0
    rw [h1, hR, hsix]
    linarith

/-- The exponents of a level are in the ranges `TestExp`, for `θ` below a bound that reads `b₀` and
the order. -/
theorem level_exp (k : ℕ) (b₀ : ℝ) (hb : 0 < b₀ ∧ b₀ ≤ 1 / 200) : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ u : ℝ, 1 ≤ u → ∀ m : ℕ,
      TestExp k (retB b₀ u m) (retT θ u m) (retT θ u m / 100) := by
  obtain ⟨hb0, hb1⟩ := hb
  have hk : (0 : ℝ) < 1000 * ((k : ℝ) + 15) := by positivity
  refine ⟨min (b₀ / 200) (1 / (1000 * ((k : ℝ) + 15))), lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans (by linarith), fun θ hθ hθ₀ u hu m => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 hθ₀
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have ha0 := rates_slope_pos hu0 m
  have ha1 := rates_slope_le hu m
  have hτ0 : 0 < retT θ u m := mul_pos hθ ha0
  have hτ1 : retT θ u m ≤ 1 / (1000 * ((k : ℝ) + 15)) :=
    (mul_le_of_le_one_right hθ.le ha1).trans h2
  have hreg : (0 < retB b₀ u m ∧ retB b₀ u m ≤ 1 / 200) ∧ retT θ u m ≤ retB b₀ u m / 200 := by
    unfold retB retT levelSlope
    split_ifs with h
    · exact ⟨⟨by norm_num, le_rfl⟩, by linarith⟩
    · have e : levelSlope u m = lateSlope u (m - numOrd) := by
        rw [levelSlope, ite_eq_right h]
      rw [e] at ha0 ha1
      refine ⟨⟨mul_pos hb0 ha0, (mul_le_of_le_one_right hb0.le ha1).trans hb1⟩, ?_⟩
      have := mul_le_mul_of_nonneg_right h1 ha0.le
      linarith
  exact ⟨hreg.1, ⟨hτ0, le_min hreg.2 hτ1⟩, ⟨by positivity, le_rfl⟩⟩

/-- **The regularizer of the retained space**, §42.1 [sub:restoration-1]: from the start `s` with
`δt ≤ s ≤ δt + 1` it is at most `e^{−bt}/2` at the time `t`, if `δ ≤ 1/(400(C_κ + 1))` and
`b ≤ 1/250`. -/
theorem retained_row (Cκ : ℝ) (hC : 0 ≤ Cκ) : ∃ t₀ : ℝ, ∀ δ s t X b : ℝ, 0 < δ →
    δ ≤ 1 / (400 * (Cκ + 1)) → s ≤ δ * t + 1 → t₀ ≤ t → b ≤ 1 / 250 →
      srcKap (Real.exp (Cκ * (1 + s))) (s + X) (t + X) ≤ Real.exp (-(b * t)) / 2 := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨400 * (2 * Cκ + 1 / 100 + Real.log 2), fun δ s t X b hδ hδ1 hs ht hb => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by linarith) ht
  have h1 : (Cκ + 1 / 100) * δ ≤ 1 / 400 := by
    rw [le_div_iff₀ (by positivity)] at hδ1
    linarith
  have h2 : (Cκ + 1 / 100) * s ≤ t / 400 + (Cκ + 1 / 100) := by
    have h3 := mul_le_mul_of_nonneg_left hs (show 0 ≤ Cκ + 1 / 100 by linarith)
    have h4 := mul_le_mul_of_nonneg_right h1 ht0
    linarith
  have h5 := mul_le_mul_of_nonneg_right hb ht0
  have e : Real.exp (-(b * t)) / 2 = Real.exp (-(b * t) - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log two_pos]
  rw [e, srcKap, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The discarded part against the regularizer**, (42.3) [eq:L37]: the bound of (37.6) [eq:L27]
with the rate `γ₁` against `e^{−b₀at}` for `b₀ ≤ γ₁/20`. -/
theorem discard_row (γ₁ C : ℝ) (hγ : 0 < γ₁) (hC : 0 ≤ C) : ∃ v₀ : ℝ, ∀ b₀ v ε ϖ : ℝ, 0 < b₀ →
    b₀ ≤ γ₁ / 20 → v₀ ≤ v → ε = C * Real.exp (-(γ₁ * v / 2)) → ϖ = Real.exp (-(b₀ * v)) →
      ϖ / 2 + 2 * ε ^ 2 ≤ ϖ ∧ ε ≤ ϖ ∧ ε ^ 2 ≤ ϖ := by
  refine ⟨40 * C / (9 * γ₁), fun b₀ v ε ϖ hb hb1 hv hε hϖ => ?_⟩
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have hε0 : 0 ≤ ε := by
    rw [hε]
    exact mul_nonneg hC (Real.exp_pos _).le
  have hϖ1 : ϖ ≤ 1 := by
    rw [hϖ]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb.le hv0))
  have hg : 2 * C ≤ Real.exp (9 * γ₁ * v / 20) := by
    rw [div_le_iff₀ (by positivity)] at hv
    have := Real.add_one_le_exp (9 * γ₁ * v / 20)
    linarith
  have h2 : 2 * ε ≤ ϖ := by
    have h3 : Real.exp (9 * γ₁ * v / 20) * Real.exp (-(γ₁ * v / 2)) ≤ ϖ := by
      rw [hϖ, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hb1 hv0
      linarith
    rw [hε, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le).trans h3
  have hε1 : ε ≤ ϖ := by linarith
  have h4 : ε ^ 2 ≤ ϖ := by
    rw [sq]
    exact (mul_le_of_le_one_left hε0 (hε1.trans hϖ1)).trans hε1
  have h5 : (2 * ε) ^ 2 ≤ ϖ := by
    rw [sq]
    exact (mul_le_of_le_one_left (by linarith) (h2.trans hϖ1)).trans h2
  exact ⟨by linarith, hε1, h4⟩

/-- **The number of columns** of a late component, `log n = o(a_st_s)`, §42.2 [sub:restoration-2]:
the count of the selected sites and the powers of `u` against the exponent of the level. -/
theorem columns_row (C η : ℝ) (hη : 0 < η) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u : ℝ) (τ : ℕ → ℝ) (m : ℕ),
    u₀ ≤ u → RoundedTimes u τ → numOrd < m → m ≤ lastLevel →
      C * (1 + sizeCut u + Real.log u) ≤ η * (lateSlope u (m - numOrd) * τ m) := by
  have hκ : 0 < η / 3 := by positivity
  have h : ∀ᶠ u : ℝ in Filter.atTop, 1 ≤ u ∧ |C| ≤ η / 3 * u ^ (13 / 100000 : ℝ) ∧
      |C| ≤ η / 3 * u ^ (1 / 200000 : ℝ) ∧
      |C| * Real.log u ≤ η / 3 * u ^ (13 / 100000 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      rates_const |C| hκ (show (0 : ℝ) < 13 / 100000 by norm_num),
      rates_const |C| hκ (show (0 : ℝ) < 1 / 200000 by norm_num),
      rates_log |C| hκ (show (0 : ℝ) < 13 / 100000 by norm_num)] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨u₀, h₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max u₀ 1, le_max_right _ _, fun u τ m hu hτ hm _ => ?_⟩
  obtain ⟨hu1, c1, c2, c3⟩ := h₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hX := (rates_time hu1 hτ (show 1 ≤ m by omega)).1
  have e : lateSlope u (m - numOrd) = levelSlope u m := by
    rw [levelSlope, ite_eq_right (by omega : ¬ m ≤ numOrd)]
  have hsize : sizeCut u ≤ u ^ (125 / 1000000 : ℝ) := by
    unfold sizeCut
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by unfold fineExp; norm_num)
  have hs0 : 0 ≤ sizeCut u := Real.rpow_nonneg hu0.le _
  have h2 : |C| * sizeCut u ≤ η / 3 * u ^ (13 / 100000 : ℝ) := by
    refine (mul_le_mul c2 hsize hs0 (mul_nonneg hκ.le (Real.rpow_nonneg hu0.le _))).trans
      (le_of_eq ?_)
    rw [mul_assoc, ← Real.rpow_add hu0]
    norm_num
  rw [e]
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hX hη.le)
  linarith

/-- The regularizer of the sources from the start `r` of the leg at every level: with the first
norms `u^e` it is at most `e^{−bt}/2`. -/
theorem start_kap_row (Cκ : ℝ) (e : ℕ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u : ℝ) (τ : ℕ → ℝ) (m : ℕ),
    u₀ ≤ u → RoundedTimes u τ → 1 ≤ m → m ≤ lastLevel → ∀ r X b : ℝ, 0 ≤ r →
      r ≤ (if m = 1 then insertTime u + 1 else τ (m - 1)) → b ≤ 1 / 200 →
        u ^ e * srcKap (Real.exp (Cκ * (1 + r))) (r + X) (τ m + X) ≤ Real.exp (-(b * τ m)) / 2 := by
  have hκ : (0 : ℝ) < 1 / 800 := by norm_num
  set A : ℝ := |Cκ| + 1 / 100 with hA
  have hA0 : 0 ≤ A := by positivity
  have h : ∀ᶠ u : ℝ in Filter.atTop, 1 ≤ u ∧
      |Cκ| + Real.log 2 + A ≤ 1 / 800 * u ^ (13 / 100000 : ℝ) ∧
      (e : ℝ) * Real.log u ≤ 1 / 800 * u ^ (13 / 100000 : ℝ) ∧
      A ≤ 1 / 800 * u ^ (1 / 200000 : ℝ) ∧
      A * u ^ (-(6 / 10 ^ 9) : ℝ) ≤ 1 / 800 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      rates_const (|Cκ| + Real.log 2 + A) hκ (show (0 : ℝ) < 13 / 100000 by norm_num),
      rates_log (e : ℝ) hκ (show (0 : ℝ) < 13 / 100000 by norm_num),
      rates_const A hκ (show (0 : ℝ) < 1 / 200000 by norm_num),
      rates_neg A hκ (show (0 : ℝ) < 6 / 10 ^ 9 by norm_num)] with u h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨u₀, h₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max u₀ 1, le_max_right _ _, fun u τ m hu hτ hm _ r X b hr0 hr hb => ?_⟩
  obtain ⟨hu1, c1, c2, c3, c4⟩ := h₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hT := (rates_time hu1 hτ hm).2
  have hT0 : 0 ≤ τ m := (Real.rpow_nonneg hu0.le _).trans hT
  have hρ : 0 ≤ u ^ (-(6 / 10 ^ 9) : ℝ) * τ m := mul_nonneg (Real.rpow_nonneg hu0.le _) hT0
  have hi : 0 ≤ insertTime u := Real.rpow_nonneg hu0.le _
  have hr' : r ≤ insertTime u + 1 + u ^ (-(6 / 10 ^ 9) : ℝ) * τ m := by
    split_ifs at hr with h1
    · linarith
    · have h2 := rates_prev_time hu1 hτ (m - 1)
      rw [Nat.sub_add_cancel hm] at h2
      linarith
  have hins : A * insertTime u ≤ 1 / 800 * u ^ (13 / 100000 : ℝ) := by
    have h1 : insertTime u ≤ u ^ (125 / 1000000 : ℝ) := by
      unfold insertTime
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by unfold fineExp; norm_num)
    refine (mul_le_mul c3 h1 hi (mul_nonneg hκ.le (Real.rpow_nonneg hu0.le _))).trans
      (le_of_eq ?_)
    rw [mul_assoc, ← Real.rpow_add hu0]
    norm_num
  have h1 : A * r ≤ A * insertTime u + A + A * u ^ (-(6 / 10 ^ 9) : ℝ) * τ m := by
    refine (mul_le_mul_of_nonneg_left hr' hA0).trans (le_of_eq ?_)
    ring
  have h2 := mul_le_mul_of_nonneg_right c4 hT0
  have h3 : Cκ * (1 + r) ≤ |Cκ| + |Cκ| * r := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self Cκ) (by linarith)).trans (le_of_eq ?_)
    ring
  have h4 : A * r = |Cκ| * r + r / 100 := by
    rw [hA]
    ring
  have h5 := mul_le_mul_of_nonneg_right hb hT0
  have hmain : (e : ℝ) * Real.log u + Cκ * (1 + r) + r / 100 + Real.log 2 ≤ τ m / 200 := by
    linarith
  have epow : u ^ e = Real.exp ((e : ℝ) * Real.log u) := by
    rw [Real.exp_natCast_mul, Real.exp_log hu0]
  have ehalf : Real.exp (-(b * τ m)) / 2 = Real.exp (-(b * τ m) - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log two_pos]
  rw [epow, ehalf, srcKap, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end AndersonEdge
