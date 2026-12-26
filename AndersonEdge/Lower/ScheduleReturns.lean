module

public import AndersonEdge.Lower.CostRows
public import AndersonEdge.Lower.Family
public import AndersonEdge.Lower.Surviving

/-!
# The returns on the schedule (§§31.2–31.4)

The forest and the counts of §31 for the levels of (31.3) [eq:R3]. The times are rounded up by at
most one unit; the thresholds use the scales before rounding.
-/

@[expose] public section

open Anderson2D Anderson2D.Forest

noncomputable section

namespace AndersonEdge.Lower

/-- The scales `T_1, …, T_H, t_1, t_2, …` of (31.3) [eq:R3] in one sequence. -/
def levelScale (u : ℝ) (n : ℕ) : ℝ :=
  if n ≤ numOrd then ordScale u n else lateScale u (n - numOrd)

/-- The thresholds `U_1, …, U_H, W_1, W_2, …` of (31.3) [eq:R3] in one sequence. -/
def levelCut (u : ℝ) (n : ℕ) : ℝ := if n ≤ numOrd then ordCut u n else lateCut u (n - numOrd)

/-- The levels of (31.3) [eq:R3] with the times `τ`. -/
def schedLevels (u : ℝ) (τ : ℕ → ℝ) : LevelData := ⟨numOrd, τ, levelCut u, dropFrac u⟩

/-- The last level `H + 500`. -/
def lastLevel : ℕ := numOrd + numLate

/-- The times are the scales rounded up by at most one unit, §31.1. -/
def RoundedTimes (u : ℝ) (τ : ℕ → ℝ) : Prop :=
  ∀ n, levelScale u n ≤ τ n ∧ τ n ≤ levelScale u n + 1

/-! ### The scales in one sequence -/

private theorem schedule_scaleD_pos {u : ℝ} (hu : 0 < u) : 0 < scaleD u := by
  unfold scaleD; exact Real.rpow_pos_of_pos hu _

private theorem schedule_one_le_scaleD {u : ℝ} (hu : 1 ≤ u) : 1 ≤ scaleD u := by
  unfold scaleD; exact Real.one_le_rpow hu (by norm_num)

private theorem schedule_ordScale_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < ordScale u n := by
  unfold ordScale; exact Real.rpow_pos_of_pos (schedule_scaleD_pos hu) _

private theorem schedule_lateScale_pos {u : ℝ} (hu : 0 < u) (s : ℕ) : 0 < lateScale u s := by
  unfold lateScale
  exact mul_pos (schedule_ordScale_pos hu _) (Real.rpow_pos_of_pos (schedule_scaleD_pos hu) _)

private theorem schedule_scale_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < levelScale u n := by
  unfold levelScale
  split_ifs
  · exact schedule_ordScale_pos hu _
  · exact schedule_lateScale_pos hu _

private theorem schedule_scale_ord (u : ℝ) {n : ℕ} (hn : n ≤ numOrd) :
    levelScale u n = ordScale u n := by
  unfold levelScale; exact ite_eq_left hn

private theorem schedule_scale_late (u : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    levelScale u (numOrd + s) = lateScale u s := by
  unfold levelScale; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem schedule_cut_ord (u : ℝ) {n : ℕ} (hn : n ≤ numOrd) :
    levelCut u n = ordCut u n := by
  unfold levelCut; exact ite_eq_left hn

private theorem schedule_cut_late (u : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    levelCut u (numOrd + s) = lateCut u s := by
  unfold levelCut; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem schedule_scale_next (u : ℝ) {n : ℕ} (hn : n ≤ numOrd) :
    levelScale u (n + 1) = nextScale u n := by
  unfold nextScale
  split_ifs with h
  · exact schedule_scale_ord u h
  · have e : n = numOrd := by omega
    rw [e]; exact schedule_scale_late u le_rfl

/-- `T_n ≤ U_n` and `t_s ≤ W_s`. -/
private theorem schedule_scale_le_cut {u : ℝ} (hu : 1 ≤ u) (n : ℕ) :
    levelScale u n ≤ levelCut u n := by
  have hu0 : 0 < u := by linarith
  have hD := schedule_one_le_scaleD hu
  unfold levelScale levelCut
  split_ifs
  · unfold ordCut
    exact le_mul_of_one_le_right (schedule_ordScale_pos hu0 _).le
      (Real.one_le_rpow hD (by norm_num))
  · unfold lateCut
    exact le_mul_of_one_le_right (schedule_lateScale_pos hu0 _).le
      (Real.one_le_rpow hD (by norm_num))

private theorem schedule_ord (u : ℝ) (τ : ℕ → ℝ) : (schedLevels u τ).ord = numOrd := by
  unfold schedLevels; rfl

private theorem schedule_time (u : ℝ) (τ : ℕ → ℝ) (n : ℕ) : (schedLevels u τ).time n = τ n := by
  unfold schedLevels; rfl

private theorem schedule_cut (u : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    (schedLevels u τ).cut n = levelCut u n := by
  unfold schedLevels; rfl

private theorem schedule_drop (u : ℝ) (τ : ℕ → ℝ) : (schedLevels u τ).drop = dropFrac u := by
  unfold schedLevels; rfl

private theorem schedule_heavy_ord (u : ℝ) (τ : ℕ → ℝ) {n : ℕ} (hn : n ≤ numOrd) :
    (schedLevels u τ).heavy n = dropFrac u * ordCut u n := by
  unfold LevelData.heavy
  rw [schedule_ord, schedule_cut, schedule_drop, ite_eq_left hn, schedule_cut_ord u hn]

private theorem schedule_heavy_late (u : ℝ) (τ : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (schedLevels u τ).heavy (numOrd + s) = lateCut u s := by
  unfold LevelData.heavy
  rw [schedule_ord, schedule_cut, ite_eq_right (by omega), schedule_cut_late u hs]

private theorem schedule_cost (u : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    (schedLevels u τ).cost n = τ n ^ 2 / Real.log (2 + τ n) := by
  unfold LevelData.cost; rw [schedule_time]

/-! ### The order of the scales -/

/-- A term with a power of `log u ≥ 1` in front bounds the term. -/
private theorem schedule_drop_log {l x y : ℝ} (q : ℕ) (hl : 1 ≤ l) (hx : 0 ≤ x)
    (h : l ^ q * x ≤ y) : x ≤ y :=
  (le_mul_of_one_le_left hx (one_le_pow₀ hl)).trans h

private theorem schedule_one_le_size {u η : ℝ} {q : ℕ} (O : ScaleOrder u η q) : 1 ≤ u := by
  rw [← Real.log_nonneg_iff O.size_pos]; linarith [O.one_le_log]

/-- The ratio of consecutive scales, over all levels. -/
private theorem schedule_step {u η : ℝ} {q : ℕ} (O : ScaleOrder u η q) {n : ℕ} (h1 : 1 ≤ n)
    (h2 : n < lastLevel) : levelScale u n ≤ η * levelScale u (n + 1) := by
  refine schedule_drop_log q O.one_le_log (schedule_scale_pos O.size_pos n).le ?_
  rcases Nat.lt_or_ge numOrd n with h | h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.add_assoc numOrd s 1, Nat.add_assoc numOrd (s + 1) 1,
      schedule_scale_late u (by omega), schedule_scale_late u (by omega)]
    exact O.late_step (s + 1) (by unfold lastLevel at h2; omega)
  · rw [schedule_scale_next u h, schedule_scale_ord u h]
    exact O.ord_step n h1 h

/-- The scales are at least the first one. -/
private theorem schedule_first_le {u η : ℝ} {q : ℕ} (O : ScaleOrder u η q) (hη : η ≤ 1) {n : ℕ}
    (h1 : 1 ≤ n) (h2 : n ≤ lastLevel) : ordScale u 1 ≤ levelScale u n := by
  induction n, h1 using Nat.le_induction with
  | base => rw [schedule_scale_ord u (by unfold numOrd; omega)]
  | succ n hn ih =>
    refine (ih (by omega)).trans ((schedule_step O hn (by omega)).trans ?_)
    exact mul_le_of_le_one_left (schedule_scale_pos O.size_pos _).le hη

/-- `(log u)^q ≤ ηT₁`. -/
private theorem schedule_log_first {u η : ℝ} {q : ℕ} (O : ScaleOrder u η q) :
    Real.log u ^ q ≤ η * ordScale u 1 := by
  refine le_trans ?_ O.var_first
  refine le_mul_of_one_le_right (pow_nonneg (by linarith [O.one_le_log]) q) ?_
  unfold varCost
  exact Real.one_le_rpow (schedule_one_le_size O) (by norm_num [fineExp])

private theorem schedule_two_le {u η : ℝ} {q : ℕ} (O : ScaleOrder u η q) (hη : η ≤ 1 / 2) {n : ℕ}
    (h1 : 1 ≤ n) (h2 : n ≤ lastLevel) : 2 ≤ levelScale u n := by
  have h3 := schedule_log_first O
  have h4 : 1 ≤ Real.log u ^ q := one_le_pow₀ O.one_le_log
  have h5 := mul_le_mul_of_nonneg_right hη (schedule_ordScale_pos O.size_pos 1).le
  have h6 := schedule_first_le O (by linarith) h1 h2
  linarith

/-! ### The rounded times -/

/-- The rounding costs at most the factor two in a time and in its logarithm. -/
private theorem schedule_round {σ t : ℝ} (hσ : 2 ≤ σ) (h1 : σ ≤ t) (h2 : t ≤ σ + 1) :
    t ≤ 2 * σ ∧ 0 < Real.log (2 + t) ∧ Real.log (2 + t) ≤ 2 * Real.log (2 + σ) := by
  refine ⟨by linarith, Real.log_pos (by linarith), ?_⟩
  have h3 : Real.log (2 + t) ≤ Real.log ((2 + σ) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rwa [Real.log_pow, Nat.cast_ofNat] at h3

/-- `T_n²/log(2 + T_n) ≥ 0` at the rounded times. -/
private theorem schedule_cost_nonneg {u : ℝ} (hu : 0 < u) {τ : ℕ → ℝ} (hτ : RoundedTimes u τ)
    (n : ℕ) : 0 ≤ (schedLevels u τ).cost n := by
  have h := (schedule_scale_pos hu n).trans_le (hτ n).1
  rw [schedule_cost]
  exact div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))

private theorem schedule_failSum_nonneg {u : ℝ} (hu : 0 < u) {τ : ℕ → ℝ} (hτ : RoundedTimes u τ)
    {α : Type*} [Fintype α] (ds : α → α → ℝ) (B : α → ℝ) (r : ℕ) (S : Finset α) :
    0 ≤ failSum (schedLevels u τ) ds B r S := by
  unfold failSum
  exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (schedule_cost_nonneg hu hτ n)

/-! ### The rows of the forest -/

private theorem schedule_drop_facts {u : ℝ} (hl : 2 ≤ Real.log u) :
    0 < dropFrac u ∧ dropFrac u < 1 := by
  have h : 1 < Real.log u ^ 2 := by nlinarith
  unfold dropFrac
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ h⟩

private theorem schedule_levelSteps {u η : ℝ} {q : ℕ} (O : ScaleOrder u η q) (hη : η ≤ 1 / 3)
    (hl : 2 ≤ Real.log u) {τ : ℕ → ℝ} (hτ : RoundedTimes u τ) :
    LevelSteps (schedLevels u τ) lastLevel := by
  have hu := O.size_pos
  refine ⟨?_, ?_, fun n h1 h2 => ?_, fun n _ _ => ?_, ?_, ?_⟩
  · rw [schedule_ord]; unfold lastLevel; omega
  · rw [schedule_time]
    exact (schedule_two_le O (by linarith) le_rfl
      (by unfold lastLevel numOrd; omega)).trans (hτ 1).1
  · rw [schedule_time, schedule_time]
    have h3 := (schedule_round (schedule_two_le O (by linarith) h1 h2.le) (hτ n).1 (hτ n).2).1
    have h4 := schedule_step O h1 h2
    have h5 := mul_le_mul_of_nonneg_right hη (schedule_scale_pos hu (n + 1)).le
    have h6 := (hτ (n + 1)).1
    have h7 := schedule_scale_pos hu (n + 1)
    linarith
  · rw [schedule_cut]
    exact (schedule_scale_pos hu n).trans_le (schedule_scale_le_cut (schedule_one_le_size O) n)
  · rw [schedule_drop]; exact (schedule_drop_facts hl).1
  · rw [schedule_drop]; exact (schedule_drop_facts hl).2

/-- The sum over the levels before the last one, split at `H`. -/
private theorem schedule_sum_split (f : ℕ → ℝ) : ∑ n ∈ Finset.Ico 1 lastLevel, f n =
    (∑ n ∈ Finset.Icc 1 numOrd, f n) + ∑ s ∈ Finset.Ico 1 numLate, f (numOrd + s) := by
  have h1 : 1 ≤ numOrd + 1 := by omega
  have h2 : numOrd + 1 ≤ lastLevel := by unfold lastLevel numLate; omega
  rw [← Finset.sum_Ico_consecutive f h1 h2, Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_add f 1 numLate numOrd, Nat.add_comm 1 numOrd, Nat.add_comm numLate numOrd]
  unfold lastLevel
  rfl

private theorem schedule_rows {u η a b : ℝ} (hb : 0 < b) (O : ScaleOrder u η 0)
    (hη : η ≤ 1 / 3) (hηa : η ≤ a / 1248) (hl : 2 ≤ Real.log u) (Ea : EdgeRows u (a / 1152) 0)
    (Eb : EdgeRows u (b / 1152) 0) {τ : ℕ → ℝ} (hτ : RoundedTimes u τ) :
    ForestRows (schedLevels u τ) lastLevel a b (actFloor u) := by
  have hu := O.size_pos
  have hu1 := schedule_one_le_size O
  have hH : 0 < actFloor u := by
    unfold actFloor; exact Real.rpow_pos_of_pos (schedule_scaleD_pos hu) _
  have hr : ∀ n, 1 ≤ n → n ≤ lastLevel → τ n ≤ 2 * levelScale u n := fun n h1 h2 =>
    (schedule_round (schedule_two_le O (by linarith) h1 h2) (hτ n).1 (hτ n).2).1
  have hcut : ∀ n, 0 < levelCut u n := fun n =>
    (schedule_scale_pos hu n).trans_le (schedule_scale_le_cut hu1 n)
  have hd := (schedule_drop_facts hl).1
  refine ⟨schedule_levelSteps O hη hl hτ, hH, ?_, ?_, fun n h1 h2 h3 => ?_⟩
  · have h1 := hr 1 le_rfl (by unfold lastLevel numOrd; omega)
    rw [schedule_scale_ord u (by unfold numOrd; omega)] at h1
    have h2 := O.first_floor
    rw [pow_zero, one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right hηa hH.le
    rw [schedule_time]
    linarith
  · have h1 := Ea.sums
    rw [pow_zero, one_mul] at h1
    have h2 : ∑ n ∈ Finset.Icc 1 numOrd, (schedLevels u τ).time (n + 1) /
        (schedLevels u τ).heavy n ≤
          ∑ n ∈ Finset.Icc 1 numOrd, 2 * (nextScale u n / (dropFrac u * ordCut u n)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
      have h3 := hr (n + 1) (by omega) (by unfold lastLevel numLate; omega)
      have h4 := hcut n
      rw [schedule_scale_next u hn2] at h3
      rw [schedule_cut_ord u hn2] at h4
      rw [schedule_time, schedule_heavy_ord u τ hn2, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h3 (mul_pos hd h4).le
    have h3 : ∑ s ∈ Finset.Ico 1 numLate, (schedLevels u τ).time (numOrd + s + 1) /
        (schedLevels u τ).heavy (numOrd + s) ≤
          ∑ s ∈ Finset.Ico 1 numLate, 2 * (lateScale u (s + 1) / lateCut u s) := by
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.1 hs
      have h3 := hr (numOrd + s + 1) (by omega) (by unfold lastLevel; omega)
      have h4 := hcut (numOrd + s)
      rw [Nat.add_assoc, schedule_scale_late u (by omega)] at h3
      rw [schedule_cut_late u hs1] at h4
      rw [schedule_time, schedule_heavy_late u τ hs1, ← mul_div_assoc, Nat.add_assoc]
      exact div_le_div_of_nonneg_right h3 h4.le
    rw [← Finset.mul_sum] at h2 h3
    rw [schedule_sum_split]
    linarith
  · rw [schedule_ord] at h2
    have h4 := Eb.maxima n h1 h2
    rw [pow_zero, one_mul] at h4
    have h5 := hr (n + 1) (by omega) (by omega)
    have h6 := schedule_two_le O (by linarith) h1 h3.le
    obtain ⟨-, h7, h8⟩ := schedule_round h6 (hτ n).1 (hτ n).2
    have h9 := (hτ n).1
    rw [schedule_scale_next u h2] at h5
    rw [schedule_scale_ord u h2] at h6 h8 h9
    have h10 : 0 ≤ nextScale u n := by
      rw [← schedule_scale_next u h2]; exact (schedule_scale_pos hu _).le
    have h11 : τ (n + 1) * Real.log (2 + τ n) ≤
        2 * nextScale u n * (2 * Real.log (2 + ordScale u n)) :=
      mul_le_mul h5 h8 h7.le (by linarith)
    have h12 : ordScale u n ^ 2 ≤ τ n ^ 2 := pow_le_pow_left₀ (by linarith) h9 2
    have h13 := mul_le_mul_of_nonneg_left h12 hb.le
    rw [schedule_time, schedule_time]
    linarith

/-- One threshold on the size for the order of the scales, the rows of (31.11) [eq:R11], a lower
bound for `log u` and the rows after (31.8) [eq:R8]. -/
private theorem schedule_eventually {a b η : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ScaleOrder u η 1 ∧ LossRows u η 1 ∧ 20000 ≤ Real.log u ∧
      ∀ τ : ℕ → ℝ, RoundedTimes u τ →
        ForestRows (schedLevels u τ) lastLevel a b (actFloor u) := by
  obtain ⟨u₁, h₁⟩ := scaleOrder_eventually 1 hη
  obtain ⟨u₂, h₂⟩ := lossRows_eventually 1 hη
  obtain ⟨u₃, h₃⟩ := scaleOrder_eventually (η := min (1 / 3) (a / 1248)) 0 (by positivity)
  obtain ⟨u₄, h₄⟩ := edgeRows_eventually (η := a / 1152) 0 (by positivity)
  obtain ⟨u₅, h₅⟩ := edgeRows_eventually (η := b / 1152) 0 (by positivity)
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max u₅ (Real.exp 20000)), fun u hu => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨g₁, g₂⟩, g₃, g₄⟩, g₅, g₆⟩ := hu
  have hl : 20000 ≤ Real.log u := by
    rwa [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le g₆)]
  exact ⟨h₁ u g₁, h₂ u g₂, hl, fun τ hτ => schedule_rows hb (h₃ u g₃) (min_le_left _ _)
    (min_le_right _ _) (by linarith) (h₄ u g₄) (h₅ u g₅) hτ⟩

/-- The rows after (31.8) [eq:R8] hold on the schedule for large `u`. -/
theorem schedule_forest {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    ∀ τ : ℕ → ℝ, RoundedTimes u τ →
      ForestRows (schedLevels u τ) lastLevel a b (actFloor u) := by
  obtain ⟨u₀, h₀⟩ := schedule_eventually ha hb one_pos
  exact ⟨u₀, fun u hu => (h₀ u hu).2.2.2⟩

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- What §§31.4, 38.4, 42 and 43.5 use of an incoming late component: the setting of (31.10)
[eq:R10] on the schedule, with tiles of width at most `u^{C_w}` and `T ≤ u`. -/
structure LateComponent (u T Cw a b Γ : ℝ) (τ : ℕ → ℝ)
    (ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ) (w : ℝ) (B : TileIndex n₁ n₂ → ℝ)
    (fail : ℕ → Finset (TileIndex n₁ n₂) → Prop) (r : ℕ) (S : Finset (TileIndex n₁ n₂)) : Prop where
  /-- The times. -/
  times : RoundedTimes u τ
  /-- `1 ≤ T`. -/
  time_ge : 1 ≤ T
  /-- `T ≤ u`. -/
  time_le : T ≤ u
  /-- The distance of tiles. -/
  dist : TileDist ds w
  /-- The width of a tile is polynomial. -/
  width : w ≤ u ^ Cw
  /-- The charges are nonnegative. -/
  charge_nonneg : ∀ x, 0 ≤ B x
  /-- A positive charge is at least `H_act`. -/
  charge_floor : ∀ x, 0 < B x → actFloor u ≤ B x
  /-- The round is late. -/
  late : numOrd < r
  /-- The round is one of the schedule. -/
  round : r ≤ lastLevel
  /-- The component is incoming. -/
  incoming : Incoming (schedLevels u τ) ds B fail r S
  /-- (31.10) [eq:R10]. -/
  bounds : ForestBounds (schedLevels u τ) ds B r S a b (actFloor u) Γ T

/-! ### The bounds (31.10) [eq:R10] at a late component -/

/-- (31.10) [eq:R10] with `C_A = Γ/min(a, b)`, for the charge and the failures separately. -/
private theorem schedule_bounds {u T Cw a b Γ : ℝ} (hu : 0 < u) {τ : ℕ → ℝ}
    {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ} {w : ℝ} {B : TileIndex n₁ n₂ → ℝ}
    {fail : ℕ → Finset (TileIndex n₁ n₂) → Prop} {r : ℕ} {S : Finset (TileIndex n₁ n₂)}
    (hL : LateComponent u T Cw a b Γ τ ds w B fail r S) :
    0 ≤ ∑ x ∈ S, B x ∧ 0 ≤ failSum (schedLevels u τ) ds B r S ∧
      (∑ x ∈ S, B x) + failSum (schedLevels u τ) ds B r S ≤ Γ / min a b * T :=
  ⟨Finset.sum_nonneg fun x _ => hL.charge_nonneg x, schedule_failSum_nonneg hu hL.times ds B r S,
    hL.bounds.total⟩

/-- The condition on the diameter in §31.4: `|S|(e^{10v} + w) ≤ e^{11v}` if `v` is a large multiple
of `log u`. -/
private theorem schedule_diam {u Cw C v m w : ℝ} (hu : 1 ≤ u) (hC : 0 < C) (hw : w ≤ u ^ Cw)
    (hw0 : 0 ≤ w) (hm : m ≤ C * u) (hv : (|Cw| + |Real.log (2 * C)| + 1) * Real.log u ≤ v)
    (hl : 1 ≤ Real.log u) : m * (Real.exp (10 * v) + w) ≤ Real.exp (11 * v) := by
  have hu0 : 0 < u := by linarith
  have h1 : Cw * Real.log u ≤ |Cw| * Real.log u :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h2 : Real.log (2 * C) ≤ |Real.log (2 * C)| * Real.log u :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hl)
  have h3 : 0 ≤ |Cw| * Real.log u := mul_nonneg (abs_nonneg _) (by linarith)
  have h4 : 0 ≤ |Real.log (2 * C)| * Real.log u := mul_nonneg (abs_nonneg _) (by linarith)
  have h5 : w ≤ Real.exp (10 * v) := by
    refine hw.trans ?_
    rw [Real.rpow_def_of_pos hu0]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h6 : 2 * C * u ≤ Real.exp v := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) hu0.ne']
    nlinarith
  calc m * (Real.exp (10 * v) + w) ≤ C * u * (Real.exp (10 * v) + Real.exp (10 * v)) :=
        mul_le_mul hm (by linarith) (add_nonneg (Real.exp_pos _).le hw0) (by positivity)
    _ = 2 * C * u * Real.exp (10 * v) := by ring
    _ ≤ Real.exp v * Real.exp (10 * v) := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = Real.exp (11 * v) := by rw [← Real.exp_add]; ring_nf

/-- `(1 − δ)^{−H} ≤ 2`. -/
private theorem schedule_drop_pow {u : ℝ} (hl : 20000 ≤ Real.log u) :
    (1 - dropFrac u)⁻¹ ^ numOrd ≤ 2 := by
  obtain ⟨h1, h2⟩ := schedule_drop_facts (u := u) (by linarith)
  have h3 : 400000000 ≤ Real.log u ^ 2 := by nlinarith
  have h4 : dropFrac u ≤ 1 / 400000000 := by
    unfold dropFrac; rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
  have h5 := one_add_mul_le_pow (a := -dropFrac u) (by linarith) numOrd
  have h6 : (numOrd : ℝ) = 100000001 := by unfold numOrd; norm_num
  rw [h6, ← sub_eq_add_neg] at h5
  have h7 : 1 / 2 ≤ (1 - dropFrac u) ^ numOrd := by linarith
  rw [inv_pow]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

/-- (31.11) [eq:R11]: `B(S ∖ 𝒞) ≤ 4C_AT(log u)D^{−1.4+0.00024}`, and this is at most `uD^{−1.2}`. -/
theorem schedule_unmarked {a b Γ Cw : ℝ} (ha : 0 < a) (hb : 0 < b) (hΓ : 0 < Γ) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (T : ℝ) (τ : ℕ → ℝ)
      (ds : TileIndex m₁ m₂ → TileIndex m₁ m₂ → ℝ) (w : ℝ) (B : TileIndex m₁ m₂ → ℝ)
      (fail : ℕ → Finset (TileIndex m₁ m₂) → Prop) (r : ℕ) (S : Finset (TileIndex m₁ m₂)),
      LateComponent u T Cw a b Γ τ ds w B fail r S →
        lostCharge (schedLevels u τ) ds B numOrd S ≤
            4 * (Γ / min a b) * T * (Real.log u * scaleD u ^ (-(139976 / 100000) : ℝ)) ∧
          lostCharge (schedLevels u τ) ds B numOrd S ≤ u * scaleD u ^ (-(12 / 10) : ℝ) := by
  set C := Γ / min a b with hCdef
  have hC : 0 < C := div_pos hΓ (lt_min ha hb)
  have hK : 0 < |Cw| + |Real.log (2 * C)| + 1 := by positivity
  obtain ⟨u₀, h₀⟩ := schedule_eventually
    (η := min (1 / 2) (min (1 / (4 * C)) (1 / (|Cw| + |Real.log (2 * C)| + 1)))) ha hb
    (by positivity)
  refine ⟨u₀, fun u hu m₁ m₂ _ _ T τ ds w B fail r S hL => ?_⟩
  obtain ⟨O, R, hl, hF⟩ := h₀ u hu
  have hΛ := hF τ hL.times
  have hu0 := O.size_pos
  have hu1 := schedule_one_le_size O
  have hη1 := min_le_left (1 / 2) (min (1 / (4 * C)) (1 / (|Cw| + |Real.log (2 * C)| + 1)))
  have hη2 := (min_le_right (1 / 2)
    (min (1 / (4 * C)) (1 / (|Cw| + |Real.log (2 * C)| + 1)))).trans (min_le_left _ _)
  have hη3 := (min_le_right (1 / 2)
    (min (1 / (4 * C)) (1 / (|Cw| + |Real.log (2 * C)| + 1)))).trans (min_le_right _ _)
  set η := min (1 / 2) (min (1 / (4 * C)) (1 / (|Cw| + |Real.log (2 * C)| + 1)))
  obtain ⟨hB0, hF0, htot⟩ := schedule_bounds hu0 hL
  set X := scaleD u ^ (-(139976 / 100000) : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (schedule_scaleD_pos hu0) _
  have hr1 : 1 ≤ r := by have := hL.late; omega
  have hpos := (incoming_parts hΛ.steps ds B fail hr1 hL.round hL.incoming).2.1
  have hT0 : 0 ≤ T := by linarith [hL.time_ge]
  have hfl : 1 ≤ actFloor u := by
    unfold actFloor; exact Real.one_le_rpow (schedule_one_le_scaleD hu1) (by norm_num)
  have hcard : (S.card : ℝ) ≤ C * u :=
    hL.bounds.size.trans ((div_le_self (by positivity) hfl).trans
      (mul_le_mul_of_nonneg_left hL.time_le hC.le))
  have hdiam : ∀ n, 1 ≤ n → n ≤ (schedLevels u τ).ord →
      S.card * (Real.exp (10 * (schedLevels u τ).time n) + w) ≤
        Real.exp (11 * (schedLevels u τ).time n) := by
    intro n h1 h2
    rw [schedule_ord] at h2
    refine schedule_diam hu1 hC hL.width hL.dist.width hcard ?_ O.one_le_log
    have h3 := schedule_log_first O
    have h4 := mul_le_mul_of_nonneg_right hη3 (schedule_ordScale_pos hu0 1).le
    have h5 := schedule_first_le O (by linarith) h1 (by unfold lastLevel; omega)
    rw [pow_one] at h3
    have h6 := h3.trans h4
    rw [one_div_mul_eq_div, le_div_iff₀ hK] at h6
    rw [schedule_time]
    linarith [(hL.times n).1]
  have hμ : ∀ n, 1 ≤ n → n ≤ (schedLevels u τ).ord → eligNum (schedLevels u τ) ds B n S ≠ 0 →
      (schedLevels u τ).cut n ≤ 2 * (Real.log u * X) * (schedLevels u τ).cost n := by
    intro n h1 h2 hq
    have h3 := eligible_floor hL.charge_floor hpos hq
    rw [schedule_ord] at h2
    have h6 := schedule_two_le O (by linarith) h1 (by unfold lastLevel; omega)
    obtain ⟨-, h7, h8⟩ := schedule_round h6 (hL.times n).1 (hL.times n).2
    have h9 := (hL.times n).1
    rw [schedule_scale_ord u h2] at h6 h8 h9
    rw [schedule_cut, schedule_cut_ord u h2] at h3 ⊢
    have h10 := R.level n h1 h2 h3
    rw [← hX] at h10
    have h11 : ordCut u n * Real.log (2 + τ n) ≤ ordCut u n * (2 * Real.log (2 + ordScale u n)) :=
      mul_le_mul_of_nonneg_left h8 (by linarith)
    have h12 : ordScale u n ^ 2 ≤ τ n ^ 2 := pow_le_pow_left₀ (by linarith) h9 2
    have h13 := mul_le_mul_of_nonneg_left h12 (show 0 ≤ Real.log u * X by
      have := O.one_le_log; positivity)
    rw [schedule_cost, ← mul_div_assoc, le_div_iff₀ h7]
    linarith
  have h := unmarked_le hΛ.steps hL.dist hL.charge_nonneg (by rw [schedule_ord]; exact hL.late)
    hpos hdiam hμ
  rw [schedule_ord, schedule_drop] at h
  have hl0 : 0 < Real.log u := by linarith
  have hfirst : lostCharge (schedLevels u τ) ds B numOrd S ≤ 4 * C * T * (Real.log u * X) := by
    refine h.trans ?_
    have h1 : 2 * (Real.log u * X) * failSum (schedLevels u τ) ds B r S ≤
        2 * (Real.log u * X) * (C * T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ 2 * (2 * (Real.log u * X) * (C * T)) :=
          mul_le_mul (schedule_drop_pow hl) h1 (by positivity) (by norm_num)
      _ = _ := by ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  have h1 := R.total
  rw [pow_one, ← hX] at h1
  have hY : 0 < u * scaleD u ^ (-(12 / 10) : ℝ) :=
    mul_pos hu0 (Real.rpow_pos_of_pos (schedule_scaleD_pos hu0) _)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hη2 hY.le)
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h2
  have h3 : 4 * C * T * (Real.log u * X) ≤ 4 * C * u * (Real.log u * X) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.time_le (by positivity))
      (by positivity)
  linarith

/-! ### The number of earlier parts -/

/-- `T_n ≤ 2(log u)²δU_n` and `t_s ≤ 2(log u)²W_s` at the rounded times. -/
private theorem schedule_time_heavy {u η : ℝ} {q : ℕ} (O : ScaleOrder u η q) (hη : η ≤ 1 / 2)
    {τ : ℕ → ℝ} (hτ : RoundedTimes u τ) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ lastLevel) :
    0 < (schedLevels u τ).heavy n ∧ τ n ≤ 2 * Real.log u ^ 2 * (schedLevels u τ).heavy n := by
  have hu0 := O.size_pos
  have h3 := (schedule_round (schedule_two_le O hη h1 h2) (hτ n).1 (hτ n).2).1
  have h4 := schedule_scale_le_cut (schedule_one_le_size O) n
  have h5 := schedule_scale_pos hu0 n
  have h6 : 1 ≤ Real.log u ^ 2 := one_le_pow₀ O.one_le_log
  have h7 : 0 < levelCut u n := h5.trans_le h4
  unfold LevelData.heavy
  rw [schedule_ord, schedule_cut, schedule_drop]
  split_ifs
  · unfold dropFrac
    refine ⟨mul_pos (inv_pos.2 (by linarith)) h7, ?_⟩
    rw [mul_assoc, mul_inv_cancel_left₀ (by linarith)]
    linarith
  · refine ⟨h7, ?_⟩
    have h8 := le_mul_of_one_le_left h7.le h6
    linarith


/-- (31.12) [eq:R12]: `m(v, S) ≤ 2C_A min{T/H_act, T(log u)²/v}` at every earlier level. -/
theorem schedule_partNum {a b Γ Cw : ℝ} (ha : 0 < a) (hb : 0 < b) (hΓ : 0 < Γ) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (T : ℝ) (τ : ℕ → ℝ)
      (ds : TileIndex m₁ m₂ → TileIndex m₁ m₂ → ℝ) (w : ℝ) (B : TileIndex m₁ m₂ → ℝ)
      (fail : ℕ → Finset (TileIndex m₁ m₂) → Prop) (r : ℕ) (S : Finset (TileIndex m₁ m₂)),
      LateComponent u T Cw a b Γ τ ds w B fail r S → ∀ n, 1 ≤ n → n < r →
        (partNum (schedLevels u τ) ds B n S : ℝ) ≤
          2 * (Γ / min a b) * min (T / actFloor u) (T * Real.log u ^ 2 / τ n) := by
  set C := Γ / min a b with hCdef
  have hC : 0 < C := div_pos hΓ (lt_min ha hb)
  obtain ⟨u₀, h₀⟩ := schedule_eventually (η := 1 / 2) ha hb (by norm_num)
  refine ⟨u₀, fun u hu m₁ m₂ _ _ T τ ds w B fail r S hL n h1 h2 => ?_⟩
  obtain ⟨O, -, -, hF⟩ := h₀ u hu
  have hΛ := hF τ hL.times
  have hu0 := O.size_pos
  have hn : n ≤ lastLevel := h2.le.trans hL.round
  obtain ⟨hB0, hF0, htot⟩ := schedule_bounds hu0 hL
  obtain ⟨hp1, hp2⟩ := partNum_min hΛ.steps hL.dist.symm hL.charge_nonneg fail hL.round hL.incoming
    h1 h2
  obtain ⟨hh0, hh⟩ := schedule_time_heavy O le_rfl hL.times h1 hn
  have hσ := schedule_two_le O le_rfl h1 hn
  obtain ⟨-, hlog, -⟩ := schedule_round hσ (hL.times n).1 (hL.times n).2
  have hτ2 : 2 ≤ τ n := hσ.trans (hL.times n).1
  have hτ0 : 0 < τ n := by linarith
  have hT0 : 0 ≤ T := by linarith [hL.time_ge]
  have hl2 : 1 ≤ Real.log u ^ 2 := one_le_pow₀ O.one_le_log
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have h3 : (partNum (schedLevels u τ) ds B n S : ℝ) ≤ S.card := by exact_mod_cast hp1
    have h4 : 0 ≤ C * T / actFloor u := div_nonneg (by positivity) hΛ.floor_pos.le
    calc _ ≤ C * T / actFloor u := h3.trans hL.bounds.size
      _ ≤ 2 * (C * T / actFloor u) := by linarith
      _ = _ := by ring
  · set K := 2 * Real.log u ^ 2 / τ n with hK
    have hK0 : 0 ≤ K := by positivity
    have h3 : (∑ x ∈ S, B x) / (schedLevels u τ).heavy n ≤ (∑ x ∈ S, B x) * K := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hB0
      rw [hK, div_le_div_iff₀ hh0 hτ0, one_mul]
      exact hh
    have h4 : (if n ≤ (schedLevels u τ).ord then
        failSum (schedLevels u τ) ds B r S / (schedLevels u τ).cost n else 0) ≤
          failSum (schedLevels u τ) ds B r S * K := by
      split_ifs
      · rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ hF0
        rw [schedule_cost, one_div_div, hK, div_le_div_iff₀ (by positivity) hτ0]
        have h5 : Real.log (2 + τ n) ≤ 2 * τ n := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 2 + τ n by linarith)]
        have h6 : 2 * τ n ≤ 2 * Real.log u ^ 2 * τ n := by nlinarith
        calc Real.log (2 + τ n) * τ n ≤ 2 * Real.log u ^ 2 * τ n * τ n :=
              mul_le_mul_of_nonneg_right (h5.trans h6) hτ0.le
          _ = _ := by ring
      · exact mul_nonneg hF0 hK0
    calc _ ≤ ((∑ x ∈ S, B x) + failSum (schedLevels u τ) ds B r S) * K := by
          rw [add_mul]; exact hp2.trans (add_le_add h3 h4)
      _ ≤ C * T * K := mul_le_mul_of_nonneg_right htot hK0
      _ = _ := by rw [hK]; ring

/-- `F_r(S) < T_H²/log(2 + T_H)` for a late component, so no part is eligible at the last ordinary
level; before (31.13) [eq:R13]. -/
private theorem schedule_top {u C F t : ℝ} (hC : 0 < C) (R : LossRows u (1 / (4 * C)) 1)
    (hu : 0 < u) (hl : 1 ≤ Real.log u) (hσ : 2 ≤ ordScale u numOrd) (h1 : ordScale u numOrd ≤ t)
    (h2 : t ≤ ordScale u numOrd + 1) (hF : F ≤ C * u) : F < t ^ 2 / Real.log (2 + t) := by
  obtain ⟨-, h3, h4⟩ := schedule_round hσ h1 h2
  have h5 : 0 < Real.log (2 + ordScale u numOrd) := by linarith
  have h6 := schedule_drop_log 1 hl (by positivity) R.top
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h6
  have h7 : ordScale u numOrd ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  rw [lt_div_iff₀ h3]
  have h8 : F * Real.log (2 + t) ≤ C * u * (2 * Real.log (2 + ordScale u numOrd)) :=
    mul_le_mul hF h4 h3.le (by positivity)
  have h9 : 0 < C * (u * Real.log (2 + ordScale u numOrd)) := by positivity
  linarith


/-- (31.13) [eq:R13] for a component that is tested at the late round `s`: `B(S) ≤ W_s` for `s <
500`, and no threshold at `s = 500`. -/
theorem schedule_previous {a b Γ Cw : ℝ} (ha : 0 < a) (hb : 0 < b) (hΓ : 0 < Γ) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (T : ℝ) (τ : ℕ → ℝ)
      (ds : TileIndex m₁ m₂ → TileIndex m₁ m₂ → ℝ) (w : ℝ) (B : TileIndex m₁ m₂ → ℝ)
      (fail : ℕ → Finset (TileIndex m₁ m₂) → Prop) (s : ℕ) (S : Finset (TileIndex m₁ m₂)),
      LateComponent u T Cw a b Γ τ ds w B fail (numOrd + s) S →
      (s < numLate → ∑ x ∈ S, B x ≤ lateCut u s) →
        (partNum (schedLevels u τ) ds B (numOrd + s - 1) S : ℝ) ≤
          if s = 1 then Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ)
          else if s < numLate then scaleD u ^ (6 / 100000 : ℝ)
          else Γ / min a b * scaleD u ^ (998 / 100000 : ℝ) := by
  set C := Γ / min a b with hCdef
  have hC : 0 < C := div_pos hΓ (lt_min ha hb)
  obtain ⟨u₀, h₀⟩ := schedule_eventually (η := 1 / 2) ha hb (by norm_num)
  obtain ⟨u₁, h₁⟩ := lossRows_eventually (η := 1 / (4 * C)) 1 (by positivity)
  obtain ⟨u₂, h₂⟩ := prevRows_eventually (η := 1) 0 one_pos
  refine ⟨max u₀ (max u₁ u₂), fun u hu m₁ m₂ _ _ T τ ds w B fail s S hL hW => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨O, -, -, hF⟩ := h₀ u hu.1
  have R := h₁ u hu.2.1
  have V := h₂ u hu.2.2
  have hΛ := hF τ hL.times
  have hu0 := O.size_pos
  have hu1 := schedule_one_le_size O
  have hs1 : 1 ≤ s := by have := hL.late; omega
  have hs2 : s ≤ numLate := by have := hL.round; unfold lastLevel at this; omega
  have hord : 1 ≤ numOrd := by unfold numOrd; omega
  obtain ⟨hB0, hF0, htot⟩ := schedule_bounds hu0 hL
  have hCT : C * T ≤ C * u := mul_le_mul_of_nonneg_left hL.time_le hC.le
  have hσ := schedule_two_le O le_rfl hord (show numOrd ≤ lastLevel by unfold lastLevel; omega)
  have hτ := hL.times numOrd
  rw [schedule_scale_ord u le_rfl] at hσ hτ
  have htop : failSum (schedLevels u τ) ds B (numOrd + s) S <
      (schedLevels u τ).cost (schedLevels u τ).ord := by
    rw [schedule_ord, schedule_cost]
    exact schedule_top hC R hu0 O.one_le_log hσ hτ.1 hτ.2 (by linarith)
  have h := partNum_previous hΛ.steps (by rw [schedule_ord]; exact hord) hL.dist.symm
    hL.charge_nonneg fail (by rw [schedule_ord]; exact hL.late) hL.round hL.incoming htop
  have hcut : ∀ k, 0 < lateCut u k := fun k => by
    unfold lateCut
    exact mul_pos (schedule_lateScale_pos hu0 k) (Real.rpow_pos_of_pos (schedule_scaleD_pos hu0) _)
  refine h.trans ?_
  split_ifs with h1 h2
  · subst h1
    rw [Nat.add_sub_cancel, ← V.first]
    have h3 := (schedule_time_heavy O le_rfl hL.times hord
      (show numOrd ≤ lastLevel by unfold lastLevel; omega)).1
    rw [schedule_heavy_ord u τ le_rfl] at h3 ⊢
    exact div_le_div_of_nonneg_right (hW (by unfold numLate; omega)) h3.le
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    rw [← Nat.add_assoc, Nat.add_sub_cancel, schedule_heavy_late u τ hk, ← V.middle k hk]
    exact div_le_div_of_nonneg_right (hW h2) (hcut k).le
  · have e : s = numLate := by omega
    subst e
    rw [Nat.add_sub_assoc hs1, schedule_heavy_late u τ (by unfold numLate; omega), ← V.final,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (hcut _).le

end AndersonEdge.Lower
