module

public import AndersonEdge.Assembly.Frame
public import AndersonEdge.Restoration.Guard
public import AndersonEdge.Restoration.NextRecord

/-!
# The lower bound of the rule of the ceilings

§42.3 [sub:restoration-3] with §43.1 [sub:joint-1]: the ceilings after a return from the sources and
the record after a return, at every level, in the order of the prefix.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The constants `r` fit a return at the level `m` between the leg `x` before it and the order `k'`
after it: the masses of the output, the source constants of (34.2) [eq:restr] with the first norms
at most `u^e`, the moments and the weighted cells before the return, and the power `p`. -/
structure RetFit (CV CG p : ℝ) (e m k' : ℕ) (O : LegOut) (k : ℕ) (δ Ch : ℝ) (r : RetConst) :
    Prop where
  /-- The constants are in the ranges of a return. -/
  ok : r.Ok
  /-- The order. -/
  order : r.k = k'
  /-- The masses. -/
  mass : r.clo = O.mlo ∧ r.chi = O.mhi
  /-- The sources. -/
  src : SrcConst (guardV CV O) (guardJ m O) CG (62 + 2 * returnsLeft (m + 1)) e k' k δ r.S
  /-- The gap at the end of a leg. -/
  gap : r.q = 1 / 32
  /-- The bounds before the return. -/
  before : r.Hn = 2 * |O.K 0| + |Ch| + 1 ∧ r.An = |Ch| + 1
  /-- The power of `u`. -/
  pol : r.Cpol = p

/-- What the restoration at the level `m` asks of a rule, for one leg `(c, O)` before the return:
the low ceilings are above the floor, above those of the output and above those after the return,
which are chosen before the high orders; and for all orders, every stop and every high constant
there are constants `r` of the return whose high constant is at most the one of the rule. -/
def LevelRule (CV CG p : ℝ) (e m : ℕ) (c : LegLow) (O : LegOut) (K : ℕ → ℝ)
    (Hh : ℕ → ℕ → LegStop → ℝ → ℝ) : Prop :=
  (∀ j, lowFloor m O + |O.K j| ≤ K j) ∧ ∀ (k' k : ℕ) (S : LegStop) (Ch : ℝ), 120 ≤ k' →
    30 + returnsLeft (m + 1) ≤ k' → 4 * k' + 500 ≤ k → S.k = k → 0 < S.δ →
      |O.K 0| + |Ch| + 1 ≤ Hh k' k S Ch ∧
      ∃ (r : RetConst) (K₀ : ℕ → ℝ) (Ck : ℝ), RetFit CV CG p e m k' O k S.δ Ch r ∧
        RecTail r O c.ρ₀ K₀ Ck ∧ (∀ j ∈ lowOrders (returnsLeft (m + 1)), K₀ j ≤ K j) ∧
        Ck ≤ Hh k' k S Ch

/-- The constants of a return on a partition with the gap `1/32` are in the ranges of a return,
§42.3 [sub:restoration-3]. -/
private lemma retConst_rule_ok {k : ℕ} {S : ℕ → ℝ} {clo chi Hn An p : ℝ}
    (hm : 0 < clo ∧ clo ≤ chi) (hk : 120 ≤ k) (hS : Monotone S) (hS1 : ∀ j, 1 ≤ S j)
    (hH : 0 < Hn) (hA : 0 < An) (hp : 0 < p) :
    (RetConst.mk k S clo chi (1 / 32) Hn An p).Ok :=
  ⟨⟨by norm_num, hm, hk, hS, hS1, by norm_num, hH, hp⟩, hA⟩

/-- **The lower bound of the rule exists** after `C_G` and before every rule, at each level and for
each leg before it, §43.1 [sub:joint-1]. -/
theorem level_rule (CV CG p : ℝ) (hCG : 0 ≤ CG) (hp : 0 < p) (e : ℕ) :
    ∃ R₀ : LegRule, ∀ m, 1 ≤ m → m ≤ lastLevel → ∀ (c : LegLow) (O : LegOut), c.Ok → O.Holds →
      LevelRule CV CG p e m c O (R₀.low m c O) fun k' k S Ch => R₀.high m k' c O k S Ch := by
  have key : ∀ (m : ℕ) (c : LegLow) (O : LegOut), ∃ (K : ℕ → ℝ) (Hh : ℕ → ℕ → LegStop → ℝ → ℝ),
      c.Ok → O.Holds → LevelRule CV CG p e m c O K Hh := by
    intro m c O
    by_cases h : c.Ok ∧ O.Holds
    swap
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    obtain ⟨hc, hO⟩ := h
    obtain ⟨Clow, hS⟩ := src_const (guardV CV O) (guardJ m O) CG hCG (returnsLeft (m + 1)) e
    obtain ⟨Cj, -, hT⟩ := rec_tail hO c.ρ₀ hc.side.1
    have hhigh : ∀ (k' k : ℕ) (S : LegStop) (Ch : ℝ), ∃ z : ℝ, 120 ≤ k' →
        30 + returnsLeft (m + 1) ≤ k' → 4 * k' + 500 ≤ k → S.k = k → 0 < S.δ →
        |O.K 0| + |Ch| + 1 ≤ z ∧ ∃ (r : RetConst) (K₀ : ℕ → ℝ) (Ck : ℝ),
          RetFit CV CG p e m k' O k S.δ Ch r ∧ RecTail r O c.ρ₀ K₀ Ck ∧
          (∀ j ∈ lowOrders (returnsLeft (m + 1)), K₀ j ≤ momentCeil Cj Clow j) ∧ Ck ≤ z := by
      intro k' k S Ch
      by_cases h : 120 ≤ k' ∧ 30 + returnsLeft (m + 1) ≤ k' ∧ 4 * k' + 500 ≤ k ∧ 0 < S.δ
      swap
      · exact ⟨0, fun g1 g2 g3 _ g4 => absurd ⟨g1, g2, g3, g4⟩ h⟩
      obtain ⟨g1, g2, g3, g4⟩ := h
      obtain ⟨C, hC, hlow⟩ := hS k' k S.δ g1 g2 g3 g4
      have hr := retConst_rule_ok (S := C) (Hn := 2 * |O.K 0| + |Ch| + 1) (An := |Ch| + 1)
        hO.cells g1 hC.1.1 hC.1.2 (by positivity) (by positivity) hp
      obtain ⟨Ck, hT⟩ := hT _ rfl rfl hr
      refine ⟨max (|O.K 0| + |Ch| + 1) Ck, fun _ _ _ _ _ => ⟨le_max_left _ _, _, _, Ck,
        ⟨hr, rfl, ⟨rfl, rfl⟩, hC, rfl, ⟨rfl, rfl⟩, rfl⟩, hT, fun j hj => ?_, le_max_right _ _⟩⟩
      obtain ⟨i, hi, rfl⟩ := (lowOrders_step _).1 j hj
      unfold momentCeil
      rw [Nat.mul_div_cancel_left _ two_pos]
      dsimp only
      rw [hlow i hi]
    choose Hh hHh using hhigh
    refine ⟨fun j => max (lowFloor m O + |O.K j|) (momentCeil Cj Clow j), Hh, fun _ _ =>
      ⟨fun j => le_max_left _ _, fun k' k S Ch g1 g2 g3 g4 g5 => ?_⟩⟩
    obtain ⟨a1, r, K₀, Ck, a2, a3, a4, a5⟩ := hHh k' k S Ch g1 g2 g3 g4 g5
    exact ⟨a1, r, K₀, Ck, a2, a3, fun j hj => (a4 j hj).trans (le_max_right _ _), a5⟩
  choose K Hh h using key
  exact ⟨⟨K, fun m k' c O k S Ch => Hh m c O k' k S Ch⟩, fun m _ _ c O h3 h4 => h m c O h3 h4⟩

/-- The lower bound of the rule in the prefix of the gates: it is chosen after the powers of the
path, `c₀`, `O₀` and `C_G`, and before the constants of the later legs. The order rule is
`4k + 500`. -/
theorem level_prefix (A₀ J CV : ℝ) (p CG₀ : ℝ → ℝ) (hp : ∀ κ, 0 < κ → 0 < p κ) (e : ℝ → ℕ) :
    LegsFrame A₀ J fun _ κ _ _ D up R CG y => (∀ k, 4 * k + 500 ≤ up k) ∧ A₀ + 9 ≤ D ∧
      CG₀ κ ≤ CG ∧ ∃ R₀ : LegRule, R₀.Le R ∧ ∀ m, 1 ≤ m → m ≤ lastLevel →
        LevelRule CV CG (p κ) (e κ) m (y m).c (y m).O (R₀.low m (y m).c (y m).O)
          fun k' k S Ch => R₀.high m k' (y m).c (y m).O k S Ch := by
  intro _ _
  refine ⟨A₀ + 9, fun k => 4 * k + 500, fun D up hD hup a κ 𝒞 w _ hκ _ _ c₀ O₀ _ _ =>
    ⟨max 0 (CG₀ κ), fun CG hCG => ?_⟩⟩
  obtain ⟨R₀, h⟩ := level_rule CV CG (p κ) ((le_max_left _ _).trans hCG) (hp κ hκ) (e κ)
  refine ⟨R₀, fun R hR y _ _ hy => ⟨hup, hD, (le_max_right _ _).trans hCG, R₀, hR,
    fun m h1 h2 => ?_⟩⟩
  obtain ⟨x, hx, hxy, -⟩ := hy 1 one_pos
  have h3 := (hx.2.1 m (by omega)).low
  have h4 := (hx.2.1 m (by omega)).out
  rw [hxy m] at h3 h4
  exact h m h1 h2 _ _ h3 h4

/-- The high orders of the legs are at least `600` and above half of the top low order, so that the
rule applies at every level, for the order rule `4k + 500`. -/
theorem order_room {up : ℕ → ℕ} (hup : ∀ k, 4 * k + 500 ≤ up k) {R : LegRule} {J D t : ℝ}
    {y : ℕ → LegCore} {x : ℕ → LegPar} (hx : LegsFit up R J D y t x) :
    ∀ m, 1 ≤ m → m ≤ lastLevel → 600 ≤ (y (m + 1)).k ∧ 30 + returnsLeft (m + 1) ≤ (y (m + 1)).k ∧
      4 * (y (m + 1)).k + 500 ≤ (y m).k ∧ (y m).S.k = (y m).k ∧ (y m).S.Ok (y m).c.low := by
  obtain ⟨hx, hxy, -⟩ := hx
  have hstep : ∀ m < lastLevel + 1, 4 * (y (m + 1)).k + 500 ≤ (y m).k := fun m hm => by
    have h := (hup _).trans (hx.2.2 m hm).order
    rwa [hxy m, hxy (m + 1)] at h
  have h6 : ∀ m ≤ lastLevel + 1, 600 ≤ (y m).k := fun m hm => by
    have h := (hx.2.1 m hm).stop.2.2.2
    rwa [hxy m] at h
  have hback : ∀ j m, m + j = lastLevel + 1 → 600 + j ≤ (y m).k := by
    intro j
    induction j with
    | zero => exact fun m hm => h6 m (by omega)
    | succ j ih =>
      intro m hm
      have h1 := ih (m + 1) (by omega)
      have h2 := hstep m (by omega)
      omega
  intro m h1 h2
  have h3 := (hx.2.1 m (by omega)).stop
  rw [hxy m] at h3
  refine ⟨h6 _ (by omega), ?_, hstep m (by omega), h3.2.1, h3.2.2.1⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (by omega : m + 1 ≤ lastLevel + 1)
  have h4 := hback j (m + 1) hj.symm
  have h5 : returnsLeft (m + 1) ≤ j := by
    unfold returnsLeft
    omega
  omega

end AndersonEdge
