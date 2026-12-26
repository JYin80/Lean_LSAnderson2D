module

public import AndersonEdge.Discard.Numbers
public import AndersonEdge.Lower.ScheduleReturns

/-!
# The observation times

The times of §38.1 [sub:growth-1]: `s_w`, `s₀ = C₀ log u`, observations with ratios in `[R, R²]` up
to `i` and from `i` to `T₁`, then the schedule (31.3) [eq:R3]; the scale `B_s`, and (38.3)
[eq:L29].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The index of the last time of the schedule when `T₁` has the index `jT`. -/
def obsLast (jT : ℕ) : ℕ := jT + Lower.lastLevel - 1

/-- The observation times of §38.1 [sub:growth-1], each rounded up by at most one unit:
`o 0 = s_w`, `o 1 = s₀`, `o jI = i`, and `o (jT + n) = τ (n + 1)` on the schedule `τ`. -/
structure ObsTimes (u C₀ R : ℝ) (τ : ℕ → ℝ) (jI jT : ℕ) (o : ℕ → ℝ) : Prop where
  /-- The end of the warm stage. -/
  warm : Lower.warmEnd u ≤ o 0 ∧ o 0 ≤ Lower.warmEnd u + 1
  /-- The first observation `s₀ = C₀ log u`. -/
  first : C₀ * Real.log u ≤ o 1 ∧ o 1 ≤ C₀ * Real.log u + 1
  /-- The insertion time `i` is an observation between `s₀` and `T₁`. -/
  insert : 1 < jI ∧ jI < jT ∧ Lower.insertTime u ≤ o jI ∧ o jI ≤ Lower.insertTime u + 1
  /-- From `T₁` on the observations are the times of the schedule. -/
  sched : ∀ n < Lower.lastLevel, o (jT + n) = τ (n + 1)
  /-- The ratios before `T₁` are in `[R, R²]`. -/
  ratio : ∀ k, 1 ≤ k → k < jT → R * o k ≤ o (k + 1) ∧ o (k + 1) ≤ R ^ 2 * o k

/-- The scale `B_s` before (38.3) [eq:L29]: `B_s = s`, except `B_i = L`. -/
def obsScale (u : ℝ) (jI : ℕ) (o : ℕ → ℝ) (k : ℕ) : ℝ := if k = jI then Lower.listCost u else o k

/-! ### Large sizes -/

/-- `K log u ≤ u^a` for large `u`. -/
private theorem times_log_le (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u : ℝ in Filter.atTop, K * Real.log u ≤ u ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with u h1 h2
  have hl := Real.log_nonneg h2
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  nlinarith [le_abs_self K]

/-- `K ≤ u^a` for large `u`. -/
private theorem times_pow_ge (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u : ℝ in Filter.atTop, K ≤ u ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop K

/-- A power of `D` as a power of `u`. -/
private theorem times_scaleD_rpow {u : ℝ} (hu : 0 ≤ u) (e : ℝ) :
    Lower.scaleD u ^ e = u ^ (1 / 10000 * e) := by
  unfold Lower.scaleD
  rw [← Real.rpow_mul hu]

/-! ### The scales of the schedule -/

private theorem times_scale_first {u : ℝ} (hu : 0 ≤ u) :
    Lower.levelScale u 1 = u ^ (13 / 100000 : ℝ) := by
  unfold Lower.levelScale
  rw [ite_eq_left (by unfold Lower.numOrd; omega : 1 ≤ Lower.numOrd)]
  unfold Lower.ordScale
  rw [times_scaleD_rpow hu]
  norm_num

private theorem times_scale_late (u : ℝ) (s : ℕ) :
    Lower.levelScale u (Lower.numOrd + s) = Lower.lateScale u s := by
  unfold Lower.levelScale
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Lower.lateScale]
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Consecutive scales of (31.3) [eq:R3] have a ratio `D^δ` with `0.00006 ≤ δ ≤ 0.0001`. -/
private theorem times_scale_step {u : ℝ} (hu : 1 ≤ u) (n : ℕ) :
    Lower.scaleD u ^ (6 / 100000 : ℝ) * Lower.levelScale u n ≤ Lower.levelScale u (n + 1) ∧
      Lower.levelScale u (n + 1) ≤ Lower.scaleD u ^ (1 / 10000 : ℝ) * Lower.levelScale u n ∧
      0 < Lower.levelScale u n := by
  have hD : 1 ≤ Lower.scaleD u := by
    unfold Lower.scaleD; exact Real.one_le_rpow hu (by norm_num)
  have hD0 : 0 < Lower.scaleD u := by linarith
  have hpos : 0 < Lower.levelScale u n := by
    unfold Lower.levelScale Lower.lateScale Lower.ordScale
    split_ifs <;> positivity
  have key : ∃ δ : ℝ, 6 / 100000 ≤ δ ∧ δ ≤ 1 / 10000 ∧
      Lower.levelScale u (n + 1) = Lower.levelScale u n * Lower.scaleD u ^ δ := by
    rcases Nat.lt_or_ge n Lower.numOrd with h | h
    · refine ⟨Lower.ordRate, by unfold Lower.ordRate; norm_num,
        by unfold Lower.ordRate; norm_num, ?_⟩
      have h1 : n + 1 ≤ Lower.numOrd := h
      unfold Lower.levelScale
      rw [ite_eq_left h1, ite_eq_left h.le]
      unfold Lower.ordScale
      rw [← Real.rpow_add hD0]
      congr 1
      push_cast
      ring
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨6 / 100000, le_rfl, by norm_num, ?_⟩
      rw [Nat.add_assoc, times_scale_late, times_scale_late]
      unfold Lower.lateScale
      rw [mul_assoc, ← Real.rpow_add hD0]
      congr 2
      push_cast
      ring
  obtain ⟨δ, h1, h2, h3⟩ := key
  rw [h3, mul_comm (Lower.levelScale u n)]
  exact ⟨mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD h1) hpos.le,
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD h2) hpos.le, hpos⟩

/-- All scales are at least `T₁ = u^{0.00013}`. -/
private theorem times_scale_ge {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    u ^ (13 / 100000 : ℝ) ≤ Lower.levelScale u n := by
  induction n, hn using Nat.le_induction with
  | base => rw [times_scale_first (by linarith)]
  | succ n _ ih =>
    obtain ⟨h1, -, h2⟩ := times_scale_step hu n
    refine ih.trans (le_trans (le_mul_of_one_le_left h2.le ?_) h1)
    unfold Lower.scaleD
    exact Real.one_le_rpow (Real.one_le_rpow hu (by norm_num)) (by norm_num)

private theorem times_scale_last {u : ℝ} (hu : 0 < u) :
    Lower.levelScale u Lower.lastLevel = u * Lower.scaleD u ^ (-(1 / 100) : ℝ) := by
  unfold Lower.lastLevel
  rw [times_scale_late]
  exact (Lower.schedule_exponents hu).2.2.2.2

/-! ### The order of the times -/

private theorem times_mono {o : ℕ → ℝ} {K : ℕ} (h : ∀ k < K, o k ≤ o (k + 1)) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ K) : o k ≤ o m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h m (by omega))

/-- The last time is `t₅₀₀` rounded, so every time is at most `uD^{−0.01} + 1`. -/
private theorem times_le_last {u C₀ R : ℝ} {τ o : ℕ → ℝ} {jI jT : ℕ} (hu : 0 < u)
    (hτ : Lower.RoundedTimes u τ) (ho : ObsTimes u C₀ R τ jI jT o)
    (hm : ∀ k < obsLast jT, o k ≤ o (k + 1)) {k : ℕ} (hk : k ≤ obsLast jT) :
    o k ≤ u * Lower.scaleD u ^ (-(1 / 100) : ℝ) + 1 := by
  have hL : 1 ≤ Lower.lastLevel := by unfold Lower.lastLevel Lower.numOrd; omega
  have h1 : o (obsLast jT) = τ Lower.lastLevel := by
    have h := ho.sched (Lower.lastLevel - 1) (by omega)
    rw [Nat.sub_add_cancel hL] at h
    rw [← h]
    unfold obsLast
    rw [Nat.add_sub_assoc hL]
  refine (times_mono hm hk le_rfl).trans ?_
  rw [h1, ← times_scale_last hu]
  exact (hτ _).2

/-- The steps of the observation times: for `C₀ ≥ 61R` every ratio of consecutive times is at
least `R`, also from `s_w` and on the schedule; the ratios after the first are at most
`R² + 2D^{0.0001}`, the times are at most `u`, and there are at most `4(1 + log u)` of them before
`T₁`, §38.1 [sub:growth-1]. -/
theorem obsTimes_steps (C₀ R : ℝ) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (τ : ℕ → ℝ) (jI jT : ℕ) (o : ℕ → ℝ), Lower.RoundedTimes u τ →
      ObsTimes u C₀ R τ jI jT o → (jT : ℝ) ≤ 4 * (1 + Real.log u) ∧
        (∀ k ≤ obsLast jT, Lower.warmEnd u ≤ o k ∧ o k ≤ u) ∧
        (∀ k < obsLast jT, R * o k ≤ o (k + 1)) ∧
        ∀ k, 1 ≤ k → k < obsLast jT →
          o (k + 1) ≤ (R ^ 2 + 2 * Lower.scaleD u ^ (1 / 10000 : ℝ)) * o k := by
  obtain ⟨u₀, h⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (2 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
    ((times_pow_ge (2 * R) (a := 6 / 1000000000) (by norm_num)).and
    (times_pow_ge 2 (a := 1 / 1000000) (by norm_num)))))
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu τ jI jT o hτ ho => ?_⟩
  obtain ⟨hu2, hl, h6, h7⟩ := h u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hX : 1 ≤ Lower.scaleD u ^ (1 / 10000 : ℝ) := by
    rw [times_scaleD_rpow hu0.le]
    exact Real.one_le_rpow hu1 (by norm_num)
  have h6' : 2 * R ≤ Lower.scaleD u ^ (6 / 100000 : ℝ) := by
    rw [times_scaleD_rpow hu0.le,
      show (1 / 10000 * (6 / 100000) : ℝ) = 6 / 1000000000 by norm_num]
    exact h6
  have h7' : Lower.scaleD u ^ (-(1 / 100) : ℝ) ≤ 1 / 2 := by
    rw [times_scaleD_rpow hu0.le,
      show (1 / 10000 * -(1 / 100) : ℝ) = -(1 / 1000000) by norm_num, Real.rpow_neg hu0.le,
      one_div (2 : ℝ)]
    exact inv_anti₀ two_pos h7
  have hS : ∀ n, 1 ≤ n → 1 ≤ Lower.levelScale u n := fun n hn =>
    (Real.one_le_rpow hu1 (by norm_num)).trans (times_scale_ge hu1 hn)
  have hτ1 : ∀ n, 1 ≤ n → 1 ≤ τ n := fun n hn => (hS n hn).trans (hτ n).1
  have hstep : ∀ n, 1 ≤ n → R * τ n ≤ τ (n + 1) ∧
      τ (n + 1) ≤ (R ^ 2 + 2 * Lower.scaleD u ^ (1 / 10000 : ℝ)) * τ n := by
    intro n hn
    obtain ⟨s1, s2, s3⟩ := times_scale_step hu1 n
    have a1 := hS n hn
    have a2 := (hτ n).1
    have a3 := (hτ n).2
    have a4 := (hτ (n + 1)).1
    have a5 := (hτ (n + 1)).2
    have a6 := hτ1 n hn
    constructor
    · calc R * τ n ≤ R * (2 * Lower.levelScale u n) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 2 * R * Lower.levelScale u n := by ring
        _ ≤ Lower.scaleD u ^ (6 / 100000 : ℝ) * Lower.levelScale u n :=
            mul_le_mul_of_nonneg_right h6' s3.le
        _ ≤ τ (n + 1) := s1.trans a4
    · have b1 : Lower.scaleD u ^ (1 / 10000 : ℝ) * Lower.levelScale u n ≤
          Lower.scaleD u ^ (1 / 10000 : ℝ) * τ n := mul_le_mul_of_nonneg_left a2 (by linarith)
      have b2 : τ n ≤ Lower.scaleD u ^ (1 / 10000 : ℝ) * τ n :=
        le_mul_of_one_le_left (by linarith) hX
      have b3 : 0 ≤ R ^ 2 * τ n := mul_nonneg (sq_nonneg _) (by linarith)
      rw [add_mul, mul_assoc]
      linarith
  have hL : 1 ≤ Lower.lastLevel := by unfold Lower.lastLevel Lower.numOrd; omega
  have hsched : ∀ k, jT ≤ k → k < obsLast jT →
      o k = τ (k - jT + 1) ∧ o (k + 1) = τ (k - jT + 1 + 1) := by
    intro k k1 k2
    unfold obsLast at k2
    have a1 := ho.sched (k - jT) (by omega)
    have a2 := ho.sched (k - jT + 1) (by omega)
    rw [show jT + (k - jT) = k by omega] at a1
    rw [show jT + (k - jT + 1) = k + 1 by omega] at a2
    exact ⟨a1, a2⟩
  have hratio : ∀ k < obsLast jT, R * o k ≤ o (k + 1) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · have a1 := ho.warm.2
      unfold Lower.warmEnd at a1
      have a2 : R * o 0 ≤ R * (61 * Real.log u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have a3 : 61 * R * Real.log u ≤ C₀ * Real.log u :=
        mul_le_mul_of_nonneg_right hC (by linarith)
      rw [zero_add]
      linarith [ho.first.1]
    · rcases Nat.lt_or_ge k jT with k2 | k2
      · exact (ho.ratio k k1 k2).1
      · obtain ⟨a1, a2⟩ := hsched k k2 hk
        rw [a1, a2]
        exact (hstep _ (by omega)).1
  have hw0 : 0 ≤ Lower.warmEnd u := by unfold Lower.warmEnd; linarith
  have hge : ∀ k ≤ obsLast jT, Lower.warmEnd u ≤ o k := by
    intro k
    induction k with
    | zero => exact fun _ => ho.warm.1
    | succ k ih =>
      intro hk
      have a1 := ih (by omega)
      exact a1.trans ((le_mul_of_one_le_left (hw0.trans a1) (by linarith)).trans
        (hratio k (by omega)))
  have hmono : ∀ k < obsLast jT, o k ≤ o (k + 1) := fun k hk =>
    (le_mul_of_one_le_left (hw0.trans (hge k hk.le)) (by linarith)).trans (hratio k hk)
  have hle : ∀ k ≤ obsLast jT, o k ≤ u := by
    intro k hk
    refine (times_le_last hu0 hτ ho hmono hk).trans ?_
    have := mul_le_mul_of_nonneg_left h7' hu0.le
    linarith
  refine ⟨?_, fun k hk => ⟨hge k hk, hle k hk⟩, hratio, fun k k1 k2 => ?_⟩
  · have hpow : ∀ k ≤ obsLast jT, 2 ^ k * o 0 ≤ o k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have a1 := ih (by omega)
        have a2 := hw0.trans (hge k (by omega))
        calc 2 ^ (k + 1) * o 0 = 2 * (2 ^ k * o 0) := by ring
          _ ≤ R * o k := mul_le_mul hR a1
              (mul_nonneg (by positivity) (hw0.trans ho.warm.1)) (by linarith)
          _ ≤ o (k + 1) := hratio k (by omega)
    have hj : jT ≤ obsLast jT := by unfold obsLast; omega
    have h0 : 1 ≤ o 0 := by
      refine le_trans ?_ ho.warm.1
      unfold Lower.warmEnd
      linarith
    have h1 : (2 : ℝ) ^ jT ≤ u :=
      (le_mul_of_one_le_right (by positivity) h0).trans ((hpow jT hj).trans (hle jT hj))
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    have h4 : (jT : ℝ) * (1 / 2) ≤ jT * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  · have a0 : 0 ≤ o k := hw0.trans (hge k k2.le)
    rcases Nat.lt_or_ge k jT with k3 | k3
    · refine (ho.ratio k k1 k3).2.trans (mul_le_mul_of_nonneg_right ?_ a0)
      linarith
    · obtain ⟨a1, a2⟩ := hsched k k3 k2
      rw [a1, a2]
      exact (hstep _ (by omega)).2

/-! ### The conditions on the scale -/

/-- `(1 + v)² ≤ e^{γB/16}` when `v ≤ R²B` and `B ≥ 2048R²/γ²`. -/
private theorem times_poly_near {R γ B v : ℝ} (hγ : 0 < γ) (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hvB : v ≤ R ^ 2 * B) (h : 2048 * R ^ 2 / γ ^ 2 ≤ B) :
    (1 + v) ^ 2 ≤ Real.exp (γ * B / 16) := by
  have h1 : 2048 * R ^ 2 ≤ B * γ ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at h
  have h2 : 1 + v ≤ Real.exp (γ * B / 32) := by
    have h3 := Real.quadratic_le_exp_of_nonneg (x := γ * B / 32) (by positivity)
    have h4 : R ^ 2 * B ≤ (γ * B / 32) ^ 2 / 2 := by
      have h5 := mul_le_mul_of_nonneg_right h1 hB
      linear_combination h5 / 2048
    have h6 : 0 ≤ γ * B / 32 := by positivity
    linarith
  have h7 : Real.exp (γ * B / 16) = Real.exp (γ * B / 32) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [h7]
  exact pow_le_pow_left₀ (by linarith) h2 2

/-- `(1 + v)² ≤ e^{γB/16}` when `v ≤ u` and `B ≥ (64/γ) log u`. -/
private theorem times_poly_far {γ B v u : ℝ} (hγ : 0 < γ) (hv : 0 ≤ v) (hu : 1 ≤ u)
    (hl : 1 ≤ Real.log u) (hvu : v ≤ u) (h : 64 / γ * Real.log u ≤ B) :
    (1 + v) ^ 2 ≤ Real.exp (γ * B / 16) := by
  have h1 : 64 * Real.log u ≤ γ * B := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h
    linarith
  have h2 : 1 + v ≤ Real.exp (2 * Real.log u) := by
    have h3 : Real.exp (2 * Real.log u) = u ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
    have h4 : 2 ≤ u := by
      have h5 := Real.add_one_le_exp (Real.log u)
      rw [Real.exp_log (by linarith)] at h5
      linarith
    rw [h3]
    nlinarith
  have h6 : Real.exp (2 * Real.log u) ^ 2 = Real.exp (4 * Real.log u) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  refine (pow_le_pow_left₀ (by linarith) h2 2).trans ?_
  rw [h6]
  exact Real.exp_le_exp.2 (by linarith)

/-- (37.3) [eq:L24] from `v ≤ MB` with `M ≤ ε₂√u` and `M ≤ ε₂B`. -/
private theorem times_start {ε₂ γ B v p u M : ℝ} (hγ : γ ≤ 1) (hB : 0 ≤ B)
    (large : 1 / ε₂ ≤ γ * B) (hv : v ≤ M * B) (h1 : M ≤ ε₂ * √u) (h2 : M ≤ ε₂ * B)
    (poly : (1 + v) ^ 2 ≤ Real.exp (γ * B / 16)) (size : B ≤ p) :
    StartRatios ε₂ γ B v p u := by
  refine ⟨large, ?_, ?_, poly, (mul_le_of_le_one_left hB hγ).trans size⟩
  · refine hv.trans ((mul_le_mul_of_nonneg_right h1 hB).trans (le_of_eq ?_))
    ring
  · refine hv.trans ((mul_le_mul_of_nonneg_right h2 hB).trans (le_of_eq ?_))
    ring

/-- (38.3) [eq:L29] and `(1 + v)² ≤ e^{γB_s/16}`: the conditions on the scale in (37.3) [eq:L24] for
`B_s`, at every observation after the first. The numbers `γ` and `ε₂`, the ratio `R`, the constant
`C₀` and then `c_*` come before the size. -/
theorem obs_ratios (C₀ R γ ε₂ cst : ℝ) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) (hγ : 0 < γ ∧ γ ≤ 1)
    (hε : 0 < ε₂) (hc : 0 < cst) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u p : ℝ, u₀ ≤ u → cst * u ≤ p →
    ∀ (τ : ℕ → ℝ) (jI jT : ℕ) (o : ℕ → ℝ), Lower.RoundedTimes u τ → ObsTimes u C₀ R τ jI jT o →
      ∀ k, 1 ≤ k → k < obsLast jT →
        StartRatios ε₂ γ (obsScale u jI o k) (o (k + 1)) p u := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hfine : (0 : ℝ) < Lower.fineExp := by unfold Lower.fineExp; norm_num
  obtain ⟨u₁, -, hs⟩ := obsTimes_steps C₀ R hR hC
  have big := (Filter.eventually_ge_atTop (1 : ℝ)).and <|
    (Real.tendsto_log_atTop.eventually_ge_atTop
      (max 1 (1 / (γ * ε₂) + 2048 * R ^ 2 / γ ^ 2 + R ^ 2 / ε₂))).and <|
    (times_pow_ge (R ^ 2 / ε₂) (a := 1 / 2) (by norm_num)).and <|
    (times_pow_ge (2 * R ^ 2 / ε₂) hfine).and <|
    (times_pow_ge (3 / ε₂) (a := 13 / 100000 - 1 / 100000000) (by norm_num)).and <|
    (times_pow_ge (3 / ε₂) (a := 1 / 2 - 1 / 100000000) (by norm_num)).and <|
    (times_log_le (64 / γ) (a := 2 * Lower.fineExp) (by positivity)).and <|
    (times_pow_ge (R ^ 2) (a := 1 / 100000000) (by norm_num)).and <|
    (times_pow_ge (2 / cst) (a := 1 / 1000000) (by norm_num)).and <|
    (Filter.eventually_ge_atTop (2 / cst)).and <|
    times_pow_ge (1 / cst) (a := 1 / 2) (by norm_num)
  obtain ⟨u₂, h⟩ := Filter.eventually_atTop.1 big
  refine ⟨max (max u₁ u₂) 1, le_max_right _ _,
    fun u p hu hp τ jI jT o hτ ho k hk1 hk2 => ?_⟩
  have hu' : max u₁ u₂ ≤ u := (le_max_left _ _).trans hu
  obtain ⟨hu1, hlog, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h u ((le_max_right _ _).trans hu')
  obtain ⟨-, hrange, hrat, hup⟩ := hs u ((le_max_left _ _).trans hu') τ jI jT o hτ ho
  have hu0 : 0 < u := by linarith
  have hl1 : 1 ≤ Real.log u := (le_max_left _ _).trans hlog
  have hlK := (le_max_right _ _).trans hlog
  have n1 : 0 ≤ 1 / (γ * ε₂) := by positivity
  have n2 : 0 ≤ 2048 * R ^ 2 / γ ^ 2 := by positivity
  have n3 : 0 ≤ R ^ 2 / ε₂ := by positivity
  have hwarm : 0 ≤ Lower.warmEnd u := by unfold Lower.warmEnd; linarith
  have hnn : ∀ j ≤ obsLast jT, 0 ≤ o j := fun j hj => hwarm.trans (hrange j hj).1
  have hmono : ∀ j < obsLast jT, o j ≤ o (j + 1) := fun j hj =>
    (le_mul_of_one_le_left (hnn j hj.le) (by linarith)).trans (hrat j hj)
  have v0 : 0 ≤ o (k + 1) := hnn _ hk2
  have vu : o (k + 1) ≤ u := (hrange _ hk2).2
  have hCl : Real.log u ≤ o k := by
    refine le_trans ?_ (times_mono hmono hk1 hk2.le)
    exact (le_mul_of_one_le_left (by linarith) (by linarith : 1 ≤ C₀)).trans ho.first.1
  -- the list cost
  have hLl : 64 / γ * Real.log u ≤ Lower.listCost u := a6
  have h64 : 1 ≤ 64 / γ := by rw [one_le_div hγ0]; linarith
  have hlL : Real.log u ≤ Lower.listCost u :=
    (le_mul_of_one_le_left (by linarith) h64).trans hLl
  have hsqrt : √u = u ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow u
  have hLs : Lower.listCost u ≤ √u := by
    rw [hsqrt]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by unfold Lower.fineExp; norm_num)
  -- the bound `γB ≥ 1/ε₂` and the size
  have large : ∀ B : ℝ, Real.log u ≤ B → 1 / ε₂ ≤ γ * B := by
    intro B hB
    have b1 : 1 / (γ * ε₂) ≤ B := by linarith
    have b2 : γ * (1 / (γ * ε₂)) = 1 / ε₂ := by field_simp
    rw [← b2]
    exact mul_le_mul_of_nonneg_left b1 hγ0.le
  have hcu : 2 ≤ cst * u := by
    rw [div_le_iff₀ hc] at a9; linarith
  have size_o : o k ≤ p := by
    refine le_trans ?_ hp
    have b1 := times_le_last hu0 hτ ho hmono hk2.le
    have b2 : Lower.scaleD u ^ (-(1 / 100) : ℝ) ≤ cst / 2 := by
      rw [times_scaleD_rpow hu0.le,
        show (1 / 10000 * -(1 / 100) : ℝ) = -(1 / 1000000) by norm_num, Real.rpow_neg hu0.le]
      refine inv_le_of_inv_le₀ (by positivity) ?_
      rwa [inv_div]
    have b3 := mul_le_mul_of_nonneg_left b2 hu0.le
    linarith
  have size_L : Lower.listCost u ≤ p := by
    refine le_trans (hLs.trans ?_) hp
    have b1 : 1 ≤ cst * √u := by
      rw [hsqrt]
      rw [div_le_iff₀ hc] at a10; linarith
    have b2 := mul_le_mul_of_nonneg_right b1 (Real.sqrt_nonneg u)
    rw [one_mul, mul_assoc, Real.mul_self_sqrt hu0.le] at b2
    exact b2
  unfold obsScale
  split_ifs with hkI
  · have hB0 : 0 ≤ Lower.listCost u := by linarith
    have b1 : o (k + 1) ≤ 2 * R ^ 2 * u ^ Lower.fineExp * Lower.listCost u := by
      subst hkI
      have c1 := (ho.ratio k hk1 ho.insert.2.1).2
      have c2 := ho.insert.2.2.2
      have c3 : 1 ≤ Lower.insertTime u := Real.one_le_rpow hu1 (by
        unfold Lower.fineExp; norm_num)
      have c4 : u ^ Lower.fineExp * Lower.listCost u = Lower.insertTime u := by
        unfold Lower.listCost Lower.insertTime
        rw [← Real.rpow_add hu0]; congr 1; ring
      calc o (k + 1) ≤ R ^ 2 * o k := c1
        _ ≤ R ^ 2 * (2 * Lower.insertTime u) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = 2 * R ^ 2 * u ^ Lower.fineExp * Lower.listCost u := by rw [← c4]; ring
    have b2 : 2 * R ^ 2 * u ^ Lower.fineExp ≤ ε₂ * Lower.listCost u := by
      have c1 : 2 * R ^ 2 ≤ ε₂ * u ^ Lower.fineExp := by
        rw [div_le_iff₀ hε] at a3; linarith
      have c2 : u ^ Lower.fineExp * u ^ Lower.fineExp = Lower.listCost u := by
        unfold Lower.listCost
        rw [← Real.rpow_add hu0, two_mul]
      have c3 := mul_le_mul_of_nonneg_right c1 (Real.rpow_nonneg hu0.le Lower.fineExp)
      rwa [mul_assoc ε₂, c2] at c3
    exact times_start hγ1 hB0 (large _ hlL) b1
      (b2.trans (mul_le_mul_of_nonneg_left hLs hε.le)) b2
      (times_poly_far hγ0 v0 hu1 hl1 vu hLl) size_L
  · have hB0 : 0 ≤ o k := hnn k hk2.le
    rcases Nat.lt_or_ge k jT with k3 | k3
    · have b1 := (ho.ratio k hk1 k3).2
      have b2 : R ^ 2 ≤ ε₂ * o k := by
        have c1 : R ^ 2 / ε₂ ≤ o k := by linarith
        rw [div_le_iff₀ hε] at c1; linarith
      have b3 : R ^ 2 ≤ ε₂ * √u := by
        rw [hsqrt]
        rw [div_le_iff₀ hε] at a2; linarith
      have b4 : 2048 * R ^ 2 / γ ^ 2 ≤ o k := by linarith
      exact times_start hγ1 hB0 (large _ hCl) b1 b3 b2
        (times_poly_near hγ0 v0 hB0 b1 b4) size_o
    · have hT : u ^ (13 / 100000 : ℝ) ≤ o k := by
        have c0 : jT ≤ obsLast jT := by omega
        refine le_trans ?_ (times_mono hmono k3 hk2.le)
        have c1 := ho.sched 0 (by unfold Lower.lastLevel Lower.numOrd; omega)
        rw [Nat.add_zero, zero_add] at c1
        rw [c1]
        exact (times_scale_ge hu1 le_rfl).trans (hτ 1).1
      have hX : Lower.scaleD u ^ (1 / 10000 : ℝ) = u ^ (1 / 100000000 : ℝ) := by
        rw [times_scaleD_rpow hu0.le]; norm_num
      have b1 : o (k + 1) ≤ 3 * u ^ (1 / 100000000 : ℝ) * o k := by
        refine (hup k hk1 hk2).trans (mul_le_mul_of_nonneg_right ?_ hB0)
        rw [hX]; linarith
      have split : ∀ e : ℝ, 3 / ε₂ ≤ u ^ (e - 1 / 100000000) →
          3 * u ^ (1 / 100000000 : ℝ) ≤ ε₂ * u ^ e := by
        intro e he
        have c1 : 3 ≤ ε₂ * u ^ (e - 1 / 100000000) := by
          rw [div_le_iff₀ hε] at he; linarith
        have c2 := mul_le_mul_of_nonneg_right c1
          (Real.rpow_nonneg hu0.le (1 / 100000000 : ℝ))
        rwa [mul_assoc, ← Real.rpow_add hu0, sub_add_cancel] at c2
      have b2 : 3 * u ^ (1 / 100000000 : ℝ) ≤ ε₂ * o k :=
        (split _ a4).trans (mul_le_mul_of_nonneg_left hT hε.le)
      have b3 : 3 * u ^ (1 / 100000000 : ℝ) ≤ ε₂ * √u := by
        rw [hsqrt]; exact split _ a5
      have b4 : 64 / γ * Real.log u ≤ o k := by
        refine hLl.trans (le_trans ?_ hT)
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by unfold Lower.fineExp; norm_num)
      exact times_start hγ1 hB0 (large _ hCl) b1 b3 b2
        (times_poly_far hγ0 v0 hu1 hl1 vu b4) size_o

/-! ### The sum of the errors -/

/-- The sum of the discarded errors in (38.6) [eq:L32]: `∑_se^{−γB_s/2} ≤ η`, and the errors
`e^{−L/40}` at `i` and `e^{−e^s/24}` at the returns have a total of at most `η`. -/
theorem obs_errors (C₀ R γ η : ℝ) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ (τ : ℕ → ℝ) (jI jT : ℕ) (o : ℕ → ℝ),
      Lower.RoundedTimes u τ → ObsTimes u C₀ R τ jI jT o →
      ∑ k ∈ Finset.Ico 1 (obsLast jT), (Real.exp (-(γ * obsScale u jI o k / 2)) +
        if k = jI then Real.exp (-(Lower.listCost u / 40)) else Real.exp (-(Real.exp (o k) / 24))) ≤
          η := by
  obtain ⟨u₁, -, hs⟩ := obsTimes_steps C₀ R hR hC
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (γ / 2) (1 / 40) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact lt_min (by linarith) (by norm_num)
  have hc1 : c ≤ γ / 2 := by rw [hc]; exact min_le_left _ _
  have hc2 : c ≤ 1 / 40 := by rw [hc]; exact min_le_right _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * (8 + Lower.lastLevel) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc0).comp Real.tendsto_log_atTop
  have big := (Filter.eventually_ge_atTop (1 : ℝ)).and <|
    (Real.tendsto_log_atTop.eventually_ge_atTop 1).and <|
    (times_log_le 1 (a := 2 * Lower.fineExp) (by unfold Lower.fineExp; norm_num)).and <|
    ht.eventually_le_const (div_pos hη hM0)
  obtain ⟨u₂, h⟩ := Filter.eventually_atTop.1 big
  refine ⟨max (max u₁ u₂) 1, le_max_right _ _, fun u hu τ jI jT o hτ ho => ?_⟩
  have hu' : max u₁ u₂ ≤ u := (le_max_left _ _).trans hu
  obtain ⟨-, hl, hL, htail⟩ := h u ((le_max_right _ _).trans hu')
  obtain ⟨hcount, hrange, hrat, -⟩ := hs u ((le_max_left _ _).trans hu') τ jI jT o hτ ho
  rw [one_mul] at hL
  have hL' : Real.log u ≤ Lower.listCost u := hL
  simp only [Function.comp_apply, Real.rpow_one] at htail
  have hwarm : 0 ≤ Lower.warmEnd u := by unfold Lower.warmEnd; linarith
  have hnn : ∀ j ≤ obsLast jT, 0 ≤ o j := fun j hj => hwarm.trans (hrange j hj).1
  have hmono : ∀ j < obsLast jT, o j ≤ o (j + 1) := fun j hj =>
    (le_mul_of_one_le_left (hnn j hj.le) (by linarith)).trans (hrat j hj)
  have hlo : ∀ k, 1 ≤ k → k < obsLast jT → Real.log u ≤ o k := fun k k1 k2 =>
    ((le_mul_of_one_le_left (by linarith) (by linarith : 1 ≤ C₀)).trans ho.first.1).trans
      (times_mono hmono k1 k2.le)
  have decay : ∀ a x : ℝ, c ≤ a → Real.log u ≤ x →
      Real.exp (-(a * x)) ≤ Real.exp (-c * Real.log u) := by
    intro a x ha hx
    refine Real.exp_le_exp.2 ?_
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul ha hx (by linarith) (by linarith))
  have term : ∀ k ∈ Finset.Ico 1 (obsLast jT), (Real.exp (-(γ * obsScale u jI o k / 2)) +
      if k = jI then Real.exp (-(Lower.listCost u / 40))
        else Real.exp (-(Real.exp (o k) / 24))) ≤ 2 * Real.exp (-c * Real.log u) := by
    intro k hk
    obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
    have hB : Real.log u ≤ obsScale u jI o k := by
      unfold obsScale
      split_ifs
      · exact hL'
      · exact hlo k k1 k2
    have e1 : Real.exp (-(γ * obsScale u jI o k / 2)) ≤ Real.exp (-c * Real.log u) := by
      rw [mul_div_right_comm]
      exact decay _ _ hc1 hB
    have e2 : (if k = jI then Real.exp (-(Lower.listCost u / 40))
        else Real.exp (-(Real.exp (o k) / 24))) ≤ Real.exp (-c * Real.log u) := by
      split_ifs
      · rw [← one_div_mul_eq_div]
        exact decay _ _ hc2 hL'
      · have h1 : Real.log u ≤ Real.exp (o k) :=
          (hlo k k1 k2).trans (by linarith [Real.add_one_le_exp (o k)])
        rw [← one_div_mul_eq_div]
        exact decay _ _ (hc2.trans (by norm_num)) h1
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ term).trans ?_
  rw [nsmul_eq_mul, Nat.card_Ico]
  have hn : ((obsLast jT - 1 : ℕ) : ℝ) ≤ (8 + Lower.lastLevel) * Real.log u := by
    have h1 : obsLast jT - 1 ≤ jT + Lower.lastLevel := by unfold obsLast; omega
    have h2 : ((obsLast jT - 1 : ℕ) : ℝ) ≤ jT + Lower.lastLevel := by exact_mod_cast h1
    have h3 : (Lower.lastLevel : ℝ) ≤ Lower.lastLevel * Real.log u :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hl
    rw [add_mul]
    linarith
  rw [le_div_iff₀ hM0] at htail
  have h4 := mul_le_mul_of_nonneg_right hn
    (mul_nonneg two_pos.le (Real.exp_pos (-c * Real.log u)).le)
  refine h4.trans (le_of_eq_of_le ?_ htail)
  rw [hM]; ring

end AndersonEdge
