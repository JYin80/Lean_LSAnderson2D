module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The schedule of the returns

§25.1 [sub:common-path-1]: the clock `T = 32u^{9/10}`, the times `i = T/log u` and
`j = Tu^{−.00004}`, and the times of the returns between `u^{.00016}` and `j`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The clock `T = 32u^{9/10}` of Proposition 22 [pr:common]. -/
def upT (u : ℝ) : ℝ := 32 * u ^ (0.9 : ℝ)

/-- The time `i = T/log u` of Proposition 22 [pr:common]. -/
def markT (u : ℝ) : ℝ := upT u / Real.log u

/-- The time `j = Tu^{−.00004}` of the last return, §25.1 [sub:common-path-1]. -/
def lastT (u : ℝ) : ℝ := upT u * u ^ (-(0.00004 : ℝ))

/-- The times `t 0, …, t N` of the returns, §25.1 [sub:common-path-1]: they lie in
`s₁ + ℕ`, `s₁ = 80 log u`, the first one is `u^{.00016}` and the last one is `j`, up to one unit,
and the ratios of successive times lie in `[u^{.00001}, 2u^{.00002}]`. -/
structure IsSched (u : ℝ) (N : ℕ) (t : ℕ → ℝ) : Prop where
  /-- There are at most `50000` returns. -/
  count : 1 ≤ N ∧ N + 1 ≤ 50000
  /-- The times lie in `s₁ + ℕ`. -/
  unit : ∀ m ≤ N, ∃ a : ℕ, t m = 80 * Real.log u + a
  /-- The first return. -/
  first : u ^ (0.00016 : ℝ) ≤ t 0 ∧ t 0 ≤ u ^ (0.00016 : ℝ) + 1
  /-- The last return. -/
  last : lastT u ≤ t N ∧ t N ≤ lastT u + 1
  /-- The ratios. -/
  ratio : ∀ m < N, u ^ (0.00001 : ℝ) * t m ≤ t (m + 1) ∧
    t (m + 1) ≤ 2 * u ^ (0.00002 : ℝ) * t m

/-- The schedule of §25.1 [sub:common-path-1] exists for all large `u`, with a number of returns
that does not depend on `u`: `⌈(log_u j − .00016)/.00002⌉ = 44991`. -/
theorem sched_exists : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∃ t : ℕ → ℝ, IsSched u 44991 t := by
  have h1 : ∀ᶠ u : ℝ in Filter.atTop, (32 : ℝ) ≤ u ^ (0.000009 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h2 : ∀ᶠ u : ℝ in Filter.atTop, 80 * Real.log u ≤ u ^ (0.00016 : ℝ) := by
    have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).bound
      (show (0 : ℝ) < 1 / 80 by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with u hu h0
    rw [Real.norm_of_nonneg (Real.log_nonneg h0),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
    linarith
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    ((h1.and h2).and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hu₀ u hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog := Real.log_nonneg hu1
  -- the times are `A ρ ^ m` rounded up in `80 log u + ℕ`, with `A ρ ^ 44991 = lastT u`
  obtain ⟨A, hA⟩ : ∃ A, A = u ^ (0.00016 : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 32 * u ^ (0.8998 : ℝ) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = B ^ (1 / 44991 : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ Real.rpow_pos_of_pos hu0 _
  have hA32 : 32 ≤ A := a1.trans (hA ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
  have hρl : 2 * u ^ (0.00001 : ℝ) ≤ ρ := by
    have h3 : u ^ (0.000019 : ℝ) ≤ ρ := by
      rw [hρ, show (0.000019 : ℝ) = (0.000019 * 44991) * (1 / 44991) by norm_num,
        Real.rpow_mul hu0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      refine (Real.rpow_le_rpow_of_exponent_le hu1
        (show (0.000019 * 44991 : ℝ) ≤ 0.8998 by norm_num)).trans ?_
      rw [hB]; linarith [Real.rpow_pos_of_pos hu0 0.8998]
    refine le_trans ?_ h3
    rw [show (0.000019 : ℝ) = 0.000009 + 0.00001 by norm_num, Real.rpow_add hu0]
    gcongr; linarith
  have hρu : ρ ≤ u ^ (0.00002 : ℝ) := by
    rw [hρ, show (0.00002 : ℝ) = (0.00002 * 44991) * (1 / 44991) by norm_num,
      Real.rpow_mul hu0.le]
    refine Real.rpow_le_rpow hB0.le ?_ (by norm_num)
    rw [hB, show (0.00002 * 44991 : ℝ) = 0.000009 + 0.899811 by norm_num, Real.rpow_add hu0]
    exact mul_le_mul a1 (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)) (by positivity)
      (by positivity)
  have hu5 : 1 ≤ u ^ (0.00001 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hρ1 : 1 ≤ ρ := by linarith
  have hρN : ρ ^ 44991 = B := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; norm_num
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun m =>
    80 * Real.log u + (⌈A * ρ ^ m - 80 * Real.log u⌉₊ : ℝ) := ⟨_, rfl⟩
  have hAm : ∀ m, A ≤ A * ρ ^ m := fun m => le_mul_of_one_le_right hA0.le (one_le_pow₀ hρ1)
  have t1 : ∀ m, A * ρ ^ m ≤ t m := fun m => by
    rw [ht]; have := Nat.le_ceil (A * ρ ^ m - 80 * Real.log u); dsimp only; linarith
  have t2 : ∀ m, t m ≤ A * ρ ^ m + 1 := fun m => by
    rw [ht]
    have := (Nat.ceil_lt_add_one (show 0 ≤ A * ρ ^ m - 80 * Real.log u by
      linarith [hAm m, hA ▸ a2])).le
    dsimp only; linarith
  have hlast : A * ρ ^ 44991 = lastT u := by
    rw [hρN, hA, hB, lastT, upT, mul_left_comm, mul_assoc, ← Real.rpow_add hu0,
      ← Real.rpow_add hu0]
    norm_num
  refine ⟨t, ⟨by norm_num, fun m _ => ⟨_, by rw [ht]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    fun m _ => ⟨?_, ?_⟩⟩⟩
  · have := t1 0; rwa [pow_zero, mul_one, hA] at this
  · have := t2 0; rwa [pow_zero, mul_one, hA] at this
  · rw [← hlast]; exact t1 _
  · rw [← hlast]; exact t2 _
  · refine le_trans ?_ (t1 (m + 1))
    have h3 := t2 m
    have h4 : (1 : ℝ) ≤ A * ρ ^ m := by linarith [hAm m]
    calc u ^ (0.00001 : ℝ) * t m ≤ u ^ (0.00001 : ℝ) * (2 * (A * ρ ^ m)) := by
          gcongr; linarith
      _ = A * ρ ^ m * (2 * u ^ (0.00001 : ℝ)) := by ring
      _ ≤ A * ρ ^ m * ρ := by gcongr
      _ = _ := by ring
  · refine (t2 (m + 1)).trans ?_
    have h3 := t1 m
    have h4 : (1 : ℝ) ≤ A * ρ ^ m := by linarith [hAm m]
    have h5 : 1 ≤ u ^ (0.00002 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have h6 : 0 ≤ t m := by linarith
    have h7 := one_le_mul_of_one_le_of_one_le (h4.trans h3) h5
    calc A * ρ ^ (m + 1) + 1 = A * ρ ^ m * ρ + 1 := by ring
      _ ≤ t m * u ^ (0.00002 : ℝ) + t m * u ^ (0.00002 : ℝ) := by gcongr
      _ = _ := by ring

/-- The times of a schedule increase, and none is below `u^{.00016}` (§25.1
[sub:common-path-1]). -/
private theorem sched_mono {u : ℝ} {N : ℕ} {t : ℕ → ℝ} (hu : 1 ≤ u) (H : IsSched u N t) :
    (∀ m ≤ N, u ^ (0.00016 : ℝ) ≤ t m) ∧ ∀ a b, a ≤ b → b ≤ N → t a ≤ t b := by
  have hA : 0 ≤ u ^ (0.00016 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc : 1 ≤ u ^ (0.00001 : ℝ) := Real.one_le_rpow hu (by norm_num)
  have step : ∀ m < N, 0 ≤ t m → t m ≤ t (m + 1) := fun m hm h0 =>
    (le_mul_of_one_le_left h0 hc).trans (H.ratio m hm).1
  have low : ∀ m ≤ N, u ^ (0.00016 : ℝ) ≤ t m := fun m => by
    induction m with
    | zero => exact fun _ => H.first.1
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      exact h1.trans (step m (by omega) (hA.trans h1))
  refine ⟨low, fun a b hab => ?_⟩
  induction b, hab using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ b _ ih =>
    intro hb
    exact (ih (by omega)).trans (step b (by omega) (hA.trans (low b (by omega))))

/-- The separation of the scales of §25.1 [sub:common-path-1]: each time is at most `ε` times the
next one along `60 log u, 80 log u, t 0, …, t N, i, T`, except for the first two. -/
theorem sched_small (ε : ℝ) (hε : 0 < ε) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ (N : ℕ) (t : ℕ → ℝ), IsSched u N t →
      1 ≤ Real.log u ∧ 80 * Real.log u ≤ ε * t 0 ∧ (∀ m < N, t m ≤ ε * t (m + 1)) ∧
      (∀ m ≤ N, 80 * Real.log u ≤ ε * t m) ∧ t N ≤ ε * markT u ∧ markT u ≤ ε * upT u ∧
      upT u ≤ ε * u := by
  have logsmall : ∀ (c d : ℝ), 0 < c → 0 < d →
      ∀ᶠ u : ℝ in Filter.atTop, Real.log u ≤ d * u ^ c := fun c d hc hd => by
    filter_upwards [(isLittleO_log_rpow_atTop hc).bound hd,
      Filter.eventually_ge_atTop (1 : ℝ)] with u hu h0
    rwa [Real.norm_of_nonneg (Real.log_nonneg h0),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
  have big : ∀ (c M : ℝ), 0 < c → ∀ᶠ u : ℝ in Filter.atTop, M ≤ u ^ c := fun c M hc =>
    (tendsto_rpow_atTop hc).eventually_ge_atTop M
  have h1 := logsmall 0.00016 (ε / 80) (by norm_num) (by positivity)
  have h2 := big 0.00001 (1 / ε) (by norm_num)
  have h3 := logsmall 0.00004 (ε / 2) (by norm_num) (by positivity)
  have h4 := big 0.1 (32 / ε) (by norm_num)
  have h5 := Real.tendsto_log_atTop.eventually_ge_atTop (max (1 / ε) 1)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    (((h1.and h2).and (h3.and h4)).and (h5.and (Filter.eventually_ge_atTop (3 : ℝ))))
  refine ⟨max u₀ 3, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun u hu N t H => ?_⟩
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩ := hu₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog1 : 1 ≤ Real.log u := (le_max_right _ _).trans a5
  have hlog0 : 0 < Real.log u := by linarith
  have hlogε : 1 ≤ ε * Real.log u := by
    have h := (le_max_left _ _).trans a5
    rw [div_le_iff₀ hε] at h; linarith
  obtain ⟨low, -⟩ := sched_mono hu1 H
  have t0 : ∀ m ≤ N, 0 ≤ t m := fun m hm => (Real.rpow_nonneg hu0.le _).trans (low m hm)
  have s1 : ∀ m ≤ N, 80 * Real.log u ≤ ε * t m := fun m hm => by
    have h := mul_le_mul_of_nonneg_left (low m hm) hε.le
    linarith
  have hT0 : 0 < upT u := mul_pos (by norm_num) (Real.rpow_pos_of_pos hu0 _)
  refine ⟨hlog1, s1 0 (Nat.zero_le _), fun m hm => ?_, s1, ?_, ?_, ?_⟩
  · have h : 1 ≤ ε * u ^ (0.00001 : ℝ) := by
      rw [div_le_iff₀ hε] at a2; linarith
    calc t m ≤ ε * u ^ (0.00001 : ℝ) * t m := le_mul_of_one_le_left (t0 m hm.le) h
      _ = ε * (u ^ (0.00001 : ℝ) * t m) := by ring
      _ ≤ ε * t (m + 1) := mul_le_mul_of_nonneg_left (H.ratio m hm).1 hε.le
  · have hq : u ^ (0.00004 : ℝ) ≤ upT u := by
      have h := Real.rpow_le_rpow_of_exponent_le hu1 (show (0.00004 : ℝ) ≤ 0.9 by norm_num)
      have := Real.rpow_nonneg hu0.le (0.9 : ℝ)
      unfold upT; linarith
    have hlogT : Real.log u ≤ ε / 2 * upT u :=
      a3.trans (mul_le_mul_of_nonneg_left hq (by positivity))
    have hj : lastT u * Real.log u ≤ upT u * (ε / 2) := by
      have e : u ^ (-(0.00004 : ℝ)) * u ^ (0.00004 : ℝ) = 1 := by
        rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero]
      calc lastT u * Real.log u
          = upT u * (u ^ (-(0.00004 : ℝ)) * Real.log u) := by rw [lastT, mul_assoc]
        _ ≤ upT u * (u ^ (-(0.00004 : ℝ)) * (ε / 2 * u ^ (0.00004 : ℝ))) := by gcongr
        _ = upT u * (ε / 2) := by rw [mul_left_comm (u ^ (-(0.00004 : ℝ))), e, mul_one]
    rw [markT, mul_div_assoc', le_div_iff₀ hlog0]
    calc t N * Real.log u ≤ (lastT u + 1) * Real.log u :=
          mul_le_mul_of_nonneg_right H.last.2 hlog0.le
      _ = lastT u * Real.log u + Real.log u := by ring
      _ ≤ ε * upT u := by linarith
  · rw [markT, div_le_iff₀ hlog0]
    calc upT u ≤ (ε * Real.log u) * upT u := le_mul_of_one_le_left hT0.le hlogε
      _ = ε * upT u * Real.log u := by ring
  · have e : u ^ (0.1 : ℝ) * u ^ (0.9 : ℝ) = u := by
      rw [← Real.rpow_add hu0]; norm_num
    have h : 32 ≤ ε * u ^ (0.1 : ℝ) := by
      rw [div_le_iff₀ hε] at a4; linarith
    calc upT u = 32 * u ^ (0.9 : ℝ) := rfl
      _ ≤ (ε * u ^ (0.1 : ℝ)) * u ^ (0.9 : ℝ) :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hu0.le _)
      _ = ε * u := by rw [mul_assoc, e]

/-- The rows of §25.7 [sub:common-path-7] in the schedule, with `U_t = tu^{.00008}`:
`t_{d+1}/U_{t_d} ≤ 2u^{−.00006}`, `t_{d+1} log(2 + t_d)/t_d² ≤ u^{−.00013}`,
`t₀u^{−.00018} ≤ 2u^{−.00002}`, and `U_{t_N} ≥ Tu^{.00004}`. -/
theorem sched_rows : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ (N : ℕ) (t : ℕ → ℝ), IsSched u N t →
    (∀ m < N, t (m + 1) / (t m * u ^ (0.00008 : ℝ)) ≤ 2 * u ^ (-(0.00006 : ℝ)) ∧
      t (m + 1) * Real.log (2 + t m) / t m ^ 2 ≤ u ^ (-(0.00013 : ℝ))) ∧
    t 0 * u ^ (-(0.00018 : ℝ)) ≤ 2 * u ^ (-(0.00002 : ℝ)) ∧
    upT u * u ^ (0.00004 : ℝ) ≤ t N * u ^ (0.00008 : ℝ) := by
  have h1 : ∀ᶠ u : ℝ in Filter.atTop, Real.log u ≤ 1 / 4 * u ^ (0.00001 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.00001 by norm_num)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num), Filter.eventually_ge_atTop (1 : ℝ)] with u hu h0
    rwa [Real.norm_of_nonneg (Real.log_nonneg h0),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 (h1.and (Filter.eventually_ge_atTop (100 : ℝ)))
  refine ⟨max u₀ 100, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun u hu N t H => ?_⟩
  obtain ⟨a1, a2⟩ := hu₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  obtain ⟨low, mono⟩ := sched_mono hu1 H
  have hA1 : 1 ≤ u ^ (0.00016 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hj : lastT u ≤ 32 * u := by
    have h : u ^ (0.9 : ℝ) * u ^ (-(0.00004 : ℝ)) ≤ u := by
      rw [← Real.rpow_add hu0]
      conv_rhs => rw [← Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [lastT, upT, mul_assoc]; linarith
  refine ⟨fun m hm => ?_, ?_, ?_⟩
  · have htm : u ^ (0.00016 : ℝ) ≤ t m := low m hm.le
    have htm0 : 0 < t m := lt_of_lt_of_le (by linarith) htm
    have hr := (H.ratio m hm).2
    constructor
    · have e : u ^ (-(0.00006 : ℝ)) * u ^ (0.00008 : ℝ) = u ^ (0.00002 : ℝ) := by
        rw [← Real.rpow_add hu0]; norm_num
      rw [div_le_iff₀ (mul_pos htm0 (Real.rpow_pos_of_pos hu0 _))]
      calc t (m + 1) ≤ 2 * u ^ (0.00002 : ℝ) * t m := hr
        _ = 2 * u ^ (-(0.00006 : ℝ)) * (t m * u ^ (0.00008 : ℝ)) := by rw [← e]; ring
    · have hlog : Real.log (2 + t m) ≤ 2 * Real.log u := by
        have h3 : t m ≤ 32 * u + 1 :=
          (mono m N hm.le le_rfl).trans (H.last.2.trans (by linarith))
        have h4 : 2 + t m ≤ u ^ 2 := by nlinarith
        refine (Real.log_le_log (by linarith) h4).trans_eq ?_
        rw [Real.log_pow]; norm_num
      have hl0 : 0 ≤ Real.log (2 + t m) := Real.log_nonneg (by linarith)
      have e : u ^ (0.00002 : ℝ) * u ^ (0.00001 : ℝ)
          = u ^ (-(0.00013 : ℝ)) * u ^ (0.00016 : ℝ) := by
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; norm_num
      have key : 2 * u ^ (0.00002 : ℝ) * Real.log (2 + t m) ≤ u ^ (-(0.00013 : ℝ)) * t m :=
        calc 2 * u ^ (0.00002 : ℝ) * Real.log (2 + t m)
            ≤ 2 * u ^ (0.00002 : ℝ) * (2 * (1 / 4 * u ^ (0.00001 : ℝ))) := by
              gcongr
              linarith
          _ = u ^ (0.00002 : ℝ) * u ^ (0.00001 : ℝ) := by ring
          _ = u ^ (-(0.00013 : ℝ)) * u ^ (0.00016 : ℝ) := e
          _ ≤ u ^ (-(0.00013 : ℝ)) * t m :=
              mul_le_mul_of_nonneg_left htm (Real.rpow_nonneg hu0.le _)
      rw [div_le_iff₀ (pow_pos htm0 2)]
      calc t (m + 1) * Real.log (2 + t m)
          ≤ (2 * u ^ (0.00002 : ℝ) * t m) * Real.log (2 + t m) :=
            mul_le_mul_of_nonneg_right hr hl0
        _ = (2 * u ^ (0.00002 : ℝ) * Real.log (2 + t m)) * t m := by ring
        _ ≤ (u ^ (-(0.00013 : ℝ)) * t m) * t m := mul_le_mul_of_nonneg_right key htm0.le
        _ = u ^ (-(0.00013 : ℝ)) * t m ^ 2 := by ring
  · have e : u ^ (0.00016 : ℝ) * u ^ (-(0.00018 : ℝ)) = u ^ (-(0.00002 : ℝ)) := by
      rw [← Real.rpow_add hu0]; norm_num
    have h : t 0 ≤ 2 * u ^ (0.00016 : ℝ) := H.first.2.trans (by linarith)
    calc t 0 * u ^ (-(0.00018 : ℝ))
        ≤ 2 * u ^ (0.00016 : ℝ) * u ^ (-(0.00018 : ℝ)) :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hu0.le _)
      _ = 2 * u ^ (-(0.00002 : ℝ)) := by rw [mul_assoc, e]
  · have e : u ^ (-(0.00004 : ℝ)) * u ^ (0.00008 : ℝ) = u ^ (0.00004 : ℝ) := by
      rw [← Real.rpow_add hu0]; norm_num
    calc upT u * u ^ (0.00004 : ℝ) = lastT u * u ^ (0.00008 : ℝ) := by
          rw [lastT, mul_assoc, e]
      _ ≤ t N * u ^ (0.00008 : ℝ) :=
          mul_le_mul_of_nonneg_right H.last.1 (Real.rpow_nonneg hu0.le _)

end AndersonEdge
