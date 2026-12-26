module

public import AndersonEdge.Assembly.Constants
public import AndersonEdge.Common.Orders
public import AndersonEdge.Lower.ScheduleReturns

/-!
# The rule of the ceilings after a return

§43.1 [sub:joint-1], step 2, with §42.3 [sub:restoration-3]: after a return the low moments have new
fixed ceilings, given by a rule that reads the low data and the output of the leg before it, and the
high constant has a rule that also reads the orders and the stop. The list of the low orders gets
shorter with the number of the returns that remain. The first change, at `i`, has a small loss only.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### The low orders -/

/-- The number of returns that remain at a stage: `lastLevel` at the stages `0` and `1`, and one
less after each return, §43.1 [sub:joint-1]. -/
def returnsLeft (m : ℕ) : ℕ := lastLevel + 1 - max m 1

/-- The low orders with `n` returns remaining, §43.1 [sub:joint-1]: zero, `60`, and the order that
the sources of the next return read. -/
def lowOrders (n : ℕ) : Finset ℕ := {0, 60, 60 + 2 * n}

/-- The list is admissible for a leg. -/
theorem lowOrders_ok (n : ℕ) :
    0 ∈ lowOrders n ∧ 60 ∈ lowOrders n ∧ ∀ j ∈ lowOrders n, j = 0 ∨ 60 ≤ j := by
  refine ⟨by simp [lowOrders], by simp [lowOrders], fun j hj => ?_⟩
  simp only [lowOrders, Finset.mem_insert, Finset.mem_singleton] at hj
  omega

/-- One return, §43.1 [sub:joint-1]: the orders after it are `2i` with `i ≤ j₀ = 30 + n`, and the
order `2j₀ + 2` that (34.2) [eq:restr] reads for the sources through `j₀` is in the list before
it. -/
theorem lowOrders_step (n : ℕ) : (∀ j ∈ lowOrders n, ∃ i ≤ 30 + n, j = 2 * i) ∧
    2 * (30 + n) + 2 ∈ lowOrders (n + 1) := by
  constructor
  · intro j hj
    simp only [lowOrders, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨30, by omega, by omega⟩
    · exact ⟨30 + n, le_rfl, by omega⟩
  · simp only [lowOrders, Finset.mem_insert, Finset.mem_singleton]
    omega

/-- A return at the level `m` takes one of the remaining returns. -/
theorem returnsLeft_step {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) :
    returnsLeft m = returnsLeft (m + 1) + 1 := by
  unfold returnsLeft
  omega

/-- The change at `i` is no return, and after the last level no return remains. -/
theorem returnsLeft_ends :
    returnsLeft 0 = lastLevel ∧ returnsLeft 1 = lastLevel ∧ returnsLeft (lastLevel + 1) = 0 := by
  unfold returnsLeft
  omega

/-! ### The rule -/

/-- The rule of the ceilings after a return, §§42.3 [sub:restoration-3], 43.1 [sub:joint-1]. -/
structure LegRule where
  /-- The ceiling of the moment of order `j` after the return at the level `m`; it reads the low
  data at the start of the leg before the return and the low constants of the output of this leg. No
  high order and no high constant is among its arguments. -/
  low : (m : ℕ) → LegLow → LegOut → (j : ℕ) → ℝ
  /-- The constant of the high order after the return at the level `m`; it reads the high order
  after the return, the low data, the output, the order, the stop and the high constant of the leg
  before the return. -/
  high : (m k' : ℕ) → LegLow → LegOut → (k : ℕ) → LegStop → (Ch : ℝ) → ℝ

/-- The rule `R'` is at least `R` at all arguments. -/
def LegRule.Le (R R' : LegRule) : Prop :=
  (∀ m c O j, R.low m c O j ≤ R'.low m c O j) ∧
    ∀ m k' c O k S Ch, R.high m k' c O k S Ch ≤ R'.high m k' c O k S Ch

/-- The larger one of two rules at all arguments. -/
def LegRule.max (R R' : LegRule) : LegRule :=
  ⟨fun m c O j => Max.max (R.low m c O j) (R'.low m c O j),
    fun m k' c O k S Ch => Max.max (R.high m k' c O k S Ch) (R'.high m k' c O k S Ch)⟩

/-- The larger rule is above both. -/
theorem LegRule.le_max (R R' : LegRule) : R.Le (R.max R') ∧ R'.Le (R.max R') :=
  ⟨⟨fun _ _ _ _ => le_max_left _ _, fun _ _ _ _ _ _ _ => le_max_left _ _⟩,
    fun _ _ _ _ => le_max_right _ _, fun _ _ _ _ _ _ _ => le_max_right _ _⟩

/-- A rule is above itself, §42.3 [sub:restoration-3]. -/
theorem LegRule.Le.refl (R : LegRule) : R.Le R :=
  ⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ => le_rfl⟩

/-- The comparison of rules is transitive, §42.3 [sub:restoration-3]. -/
theorem LegRule.Le.trans {R₁ R₂ R₃ : LegRule} (h : R₁.Le R₂) (h' : R₂.Le R₃) : R₁.Le R₃ :=
  ⟨fun m c O j => (h.1 m c O j).trans (h'.1 m c O j),
    fun m k' c O k S Ch => (h.2 m k' c O k S Ch).trans (h'.2 m k' c O k S Ch)⟩

/-- The low data after the return at the level `m`, §42.3 [sub:restoration-3]: gap, form, partition,
center and sizes as after the change at `i`, the shorter list of low orders, and the ceilings of the
rule. -/
def LegRule.back (R : LegRule) (m : ℕ) (c : LegLow) (O : LegOut) : LegLow :=
  { legNext c O with low := lowOrders (returnsLeft (m + 1)), K := R.low m c O }

/-- The low data at the stage `m + 1`: after the change at `i` a small loss, after a return the
rule. -/
def LegRule.next (R : LegRule) (m : ℕ) (c : LegLow) (O : LegOut) : LegLow :=
  if m = 0 then legNext c O else R.back m c O

/-- The high constant at the stage `m + 1`, for the order `k'` there. -/
def LegRule.nextHigh (R : LegRule) (m k' : ℕ) (x : LegCore) : ℝ :=
  if m = 0 then x.O.K 0 + x.Ch + 1 else R.high m k' x.c x.O x.k x.S x.Ch

/-- The low data after a return are admissible with the gap `1/16` again, for every rule. -/
theorem LegRule.back_ok (R : LegRule) (m : ℕ) {c : LegLow} (hc : c.Ok) {O : LegOut}
    (hO : O.Holds) : (R.back m c O).Ok ∧ (R.back m c O).qin ≤ 1 / 16 := by
  obtain ⟨h, h'⟩ := legNext_ok hc hO
  exact ⟨⟨h.gap, h.side, h.form, h.part, h.center, h.lab, lowOrders_ok _⟩, h'⟩

/-- The low data at the next stage are admissible with the gap `1/16` again. -/
theorem LegRule.next_ok (R : LegRule) (m : ℕ) {c : LegLow} (hc : c.Ok) {O : LegOut}
    (hO : O.Holds) : (R.next m c O).Ok ∧ (R.next m c O).qin ≤ 1 / 16 := by
  unfold LegRule.next
  split_ifs
  · exact legNext_ok hc hO
  · exact R.back_ok m hc hO

/-- The constants that every change inherits: `C_lab` is kept and `a_H` grows by one. -/
theorem LegRule.next_room (R : LegRule) (m : ℕ) (c : LegLow) (O : LegOut) :
    (R.next m c O).Clab = c.Clab ∧ (R.next m c O).aH = c.aH + 1 := by
  unfold LegRule.next
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- The list at the next stage, if the list at the stage `m` is the one of the remaining returns. -/
theorem LegRule.next_low (R : LegRule) {m : ℕ} {c : LegLow} (O : LegOut)
    (h : c.low = lowOrders (returnsLeft m)) :
    (R.next m c O).low = lowOrders (returnsLeft (m + 1)) := by
  unfold LegRule.next
  split_ifs with h0
  · subst h0
    exact h
  · rfl

/-- Two consecutive legs, the stage `m` and the next one: the low data follow the rule, the order
`k'` after the change costs the order `up k'` before it, the high constant follows its rule, and the
empirical error grows by at most twice the tolerance, the change at the node included. -/
structure LegPar.Step (up : ℕ → ℕ) (R : LegRule) (m : ℕ) (x y : LegPar) : Prop where
  /-- The low data. -/
  low : y.c = R.next m x.c x.O
  /-- The orders. -/
  order : up y.k ≤ x.k
  /-- The high constant. -/
  high : y.Ck = R.nextHigh m y.k x.toLegCore
  /-- The empirical errors. -/
  emp : x.e + 2 * x.eM ≤ y.e

/-- A recursion from the last index to the first one. -/
theorem back_rec {β : Type*} (N : ℕ) (z : β) (f : ℕ → β → β) :
    ∃ v : ℕ → β, v N = z ∧ ∀ m < N, v m = f m (v (m + 1)) := by
  let w : ℕ → β := fun j => Nat.rec z (fun j y => f (N - (j + 1)) y) j
  have h0 : w 0 = z := rfl
  refine ⟨fun m => w (N - m), by dsimp only; rw [Nat.sub_self, h0], fun m hm => ?_⟩
  have e : N - m = (N - (m + 1)) + 1 := by omega
  have e' : N - (N - (m + 1) + 1) = m := by omega
  have h : w (N - (m + 1) + 1) = f (N - (N - (m + 1) + 1)) (w (N - (m + 1))) := rfl
  dsimp only
  rw [e, h, e']

/-- **The constants of finitely many legs exist for every rule**, §43.1 [sub:joint-1]. The number of
legs, the failure power, `C_J` and the first low data come first; then the output `O₀` of the first
leg; then the rule, which may be chosen after `O₀`; then the constants `y`: the low data forward,
the orders backward, the high constants forward. Then a bound `e₁` of all empirical errors is given,
and the errors go backward. The rule reads no empirical error, and no constant depends on `c_*`. -/
theorem legs_of_rule (up : ℕ → ℕ) (N : ℕ) (CJ D : ℝ) (hCJ : 1 ≤ CJ) (hD : 0 < D)
    (c : LegLow) (hc : c.Ok) (hq : c.qin ≤ 1 / 16) (Ck₀ : ℕ → ℝ) :
    ∃ O₀ : LegOut, O₀.Holds ∧ ∀ R : LegRule, ∃ y : ℕ → LegCore,
      (y 0).c = c ∧ (y 0).O = O₀ ∧ (y 0).Ck = Ck₀ (y 0).k ∧ ∀ e₁ : ℝ, 0 < e₁ → ∃ x : ℕ → LegPar,
        (∀ m, (x m).toLegCore = y m) ∧ (∀ m ≤ N, (x m).Ok CJ D) ∧
        (∀ m < N, (x m).Step up R m (x (m + 1))) ∧
        ∀ m ≤ N, (x m).e + 2 * (x m).eM ≤ e₁ := by
  classical
  -- the leg as functions of its data
  choose O hO kf hk h600 Sf Chf hSq hSk hSok CDf εf c₁f AFf N0f hlaw using
    fun c : {c : LegLow // c.Ok ∧ c.qin ≤ 1 / 16} => leg_rule CJ D hCJ hD c.1 c.2.1 c.2.2
  refine ⟨O ⟨c, hc, hq⟩, hO _, fun R => ?_⟩
  -- the low data, forward
  let cf : ℕ → {c : LegLow // c.Ok ∧ c.qin ≤ 1 / 16} := fun m =>
    Nat.rec ⟨c, hc, hq⟩ (fun m c => ⟨R.next m c.1 (O c), R.next_ok m c.2.1 (hO c)⟩) m
  -- the smallest orders, backward
  obtain ⟨km, -, hkm⟩ := back_rec N 0 fun m k => up (kf (cf (m + 1)) k)
  -- the high constants, forward
  let Cf : ℕ → ℝ := fun m => Nat.rec (Ck₀ (kf (cf 0) (km 0)))
    (fun m C => R.nextHigh m (kf (cf (m + 1)) (km (m + 1))) ⟨(cf m).1, O (cf m), kf (cf m) (km m),
      C, Sf (cf m) (km m) C, Chf (cf m) (km m) C⟩) m
  refine ⟨fun m => ⟨(cf m).1, O (cf m), kf (cf m) (km m), Cf m, Sf (cf m) (km m) (Cf m),
    Chf (cf m) (km m) (Cf m)⟩, rfl, rfl, rfl, fun e₁ he => ?_⟩
  -- the empirical errors, backward
  let ε : ℕ → ℝ → ℝ := fun m t => εf (cf m) (km m) (Cf m) t
  obtain ⟨t, htN, ht⟩ := back_rec N (e₁ / 4) fun m t => min (ε (m + 1) t / 2) t / 4
  have hpos : ∀ j ≤ N, 0 < t (N - j) ∧ t (N - j) ≤ e₁ / 4 := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero, htN]; exact ⟨by positivity, le_rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h5⟩ := ih (by omega)
      have h2 := ht (N - (j + 1)) (by omega)
      rw [show N - (j + 1) + 1 = N - j by omega] at h2
      have h3 : 0 < ε (N - j) (t (N - j)) := (hlaw _ _ _ _ h1).2.1
      have h4 := lt_min (half_pos h3) h1
      have h6 := min_le_right (ε (N - j) (t (N - j)) / 2) (t (N - j))
      rw [h2]
      exact ⟨by positivity, by linarith⟩
  have htp : ∀ m ≤ N, 0 < t m ∧ t m ≤ e₁ / 4 := fun m hm => by
    have h := hpos (N - m) (by omega)
    rwa [show N - (N - m) = m by omega] at h
  refine ⟨fun m => ⟨⟨(cf m).1, O (cf m), kf (cf m) (km m), Cf m, Sf (cf m) (km m) (Cf m),
    Chf (cf m) (km m) (Cf m)⟩, min (ε m (t m) / 2) (t m), t m, CDf (cf m) (km m) (Cf m) (t m),
    ε m (t m), c₁f (cf m) (km m) (Cf m) (t m), AFf (cf m) (km m) (Cf m) (t m),
    N0f (cf m) (km m) (Cf m) (t m)⟩, fun m => rfl, fun m hm => ?_,
    fun m hm => ⟨rfl, ?_, rfl, ?_⟩, fun m hm => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hlaw (cf m) (km m) (Cf m) (t m) (htp m hm).1
    exact ⟨(cf m).2.1, (cf m).2.2, hO _, ⟨hSq _ _ _, hSk _ _ _, hSok _ _ _, h600 _ _⟩,
      ⟨h1, h2, h3, (htp m hm).1⟩, ⟨lt_min (half_pos h2) (htp m hm).1, min_le_left _ _⟩, h4⟩
  · exact (hkm m hm).symm.le.trans (hk (cf m) (km m))
  · have h1 := ht m hm
    have h2 := (htp m hm.le).1
    have h3 := min_le_right (ε m (t m) / 2) (t m)
    dsimp only
    linarith
  · have h3 := min_le_right (ε m (t m) / 2) (t m)
    have h4 := (htp m hm).2
    dsimp only
    linarith

end AndersonEdge
