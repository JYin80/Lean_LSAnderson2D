module

public import Anderson2D.Forest.Static
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The delayed returns as a deterministic rule (§31.2)

The static selection, the graphs of the actual process, the surviving set and the incoming
components at one realization. The levels are numbered `1, …, H` for the ordinary times and `H + 1,
…, H + 500` for the late rounds. The outcome of the tests is a predicate `fail n P`; at a late round
a process that continues has restored every tested part. The distance of two tiles is a function
`ds`, and nothing is assumed on it in the definitions.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Lower

open Anderson2D Anderson2D.Forest

/-- The data of the levels, (31.3) [eq:R3]: the number `H` of ordinary levels, the times (`T_n` for
`n ≤ H` and `t_{n−H}` after), the thresholds (`U_n`, then `W_{n−H}`) and `δ`. -/
structure LevelData where
  /-- The number `H` of ordinary levels. -/
  ord : ℕ
  /-- The times `T_1, …, T_H, t_1, …`. -/
  time : ℕ → ℝ
  /-- The thresholds `U_1, …, U_H, W_1, …`. -/
  cut : ℕ → ℝ
  /-- The fraction `δ` of the static selection. -/
  drop : ℝ

namespace LevelData

/-- The weight that a part must exceed if it is not eligible: `δU_n`, then `W_{n−H}`, (31.7)
[eq:R7]. -/
def heavy (Λ : LevelData) (n : ℕ) : ℝ := if n ≤ Λ.ord then Λ.drop * Λ.cut n else Λ.cut n

/-- The exponent `T_n²/log(2 + T_n)` of one failure, (31.6) [eq:R6]. -/
def cost (Λ : LevelData) (n : ℕ) : ℝ := Λ.time n ^ 2 / Real.log (2 + Λ.time n)

end LevelData

variable {α : Type*}

/-- The graph that joins two different tiles at distance at most `r`. -/
def distGraph (ds : α → α → ℝ) (r : ℝ) : SimpleGraph α := SimpleGraph.fromRel fun x y => ds x y ≤ r

variable [Fintype α]

/-- The static sets `𝒳_n` of §31.2: at level `n` whole components of the graph of radius `e^{11T_n}`
on `𝒳_{n−1}` of weight more than `δU_n` are kept. -/
def staticSet (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (n : ℕ) : Finset α :=
  staticSel (fun k => distGraph ds (Real.exp (11 * Λ.time k))) B (fun k => Λ.drop * Λ.cut k) n

/-- The marked set `𝒞 = 𝒳_H`, §31.2. -/
def markedTiles (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) : Finset α := staticSet Λ ds B Λ.ord

/-- The graph of the actual process at level `n`: distance at most `e^{10T_n}`, and at an ordinary
level also the static edges between marked tiles, §31.2. -/
def actGraph (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (n : ℕ) : SimpleGraph α :=
  distGraph ds (Real.exp (10 * Λ.time n)) ⊔ SimpleGraph.fromRel fun x y =>
    n ≤ Λ.ord ∧ x ∈ markedTiles Λ ds B ∧ y ∈ markedTiles Λ ds B ∧ ds x y ≤ Real.exp (11 * Λ.time n)

open Classical in
/-- The component of `x` in the graph `G` restricted to `A`. -/
def partOf (G : SimpleGraph α) (A : Finset α) (x : α) : Finset α :=
  A.filter fun y => ∃ (hx : x ∈ A) (hy : y ∈ A),
    (G.induce (A : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩

open Classical in
/-- The components of `G` restricted to `A`. -/
def partsIn (G : SimpleGraph α) (A : Finset α) : Finset (Finset α) := A.image (partOf G A)

/-- A part is eligible at an ordinary level if it does not meet `𝒞` and weighs at most `U_n`, §31.2.
-/
def Eligible (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (n : ℕ) (P : Finset α) : Prop :=
  Disjoint P (markedTiles Λ ds B) ∧ ∑ x ∈ P, B x ≤ Λ.cut n

open Classical in
/-- The surviving set after level `n` for the outcomes `fail`: at an ordinary level a part survives
unless it is eligible and does not fail; at a late round of a continuing process the parts of weight
more than `W_{n−H}` survive, §31.2. -/
def alive (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (fail : ℕ → Finset α → Prop) : ℕ → Finset α
  | 0 => Finset.univ.filter fun x => 0 < B x
  | n + 1 => (alive Λ ds B fail n).filter fun x =>
      let P := partOf (actGraph Λ ds B (n + 1)) (alive Λ ds B fail n) x
      if n + 1 ≤ Λ.ord then Eligible Λ ds B (n + 1) P → fail (n + 1) P
      else Λ.cut (n + 1) < ∑ y ∈ P, B y

/-- `S` is incoming at level `r ≥ 1`: a component of the current graph on the surviving set, before
the test, §31.3. -/
def Incoming (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (fail : ℕ → Finset α → Prop) (r : ℕ)
    (S : Finset α) : Prop :=
  S ∈ partsIn (actGraph Λ ds B r) (alive Λ ds B fail (r - 1))

/-- `m(v, S)`: the number of parts of `S` at level `n`, §31.3. -/
def partNum (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (n : ℕ) (S : Finset α) : ℕ :=
  (partsIn (actGraph Λ ds B n) S).card

open Classical in
/-- `q_n(S)`: the number of eligible parts of `S` at the ordinary level `n`, §31.3. -/
def eligNum (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (n : ℕ) (S : Finset α) : ℕ :=
  ((partsIn (actGraph Λ ds B n) S).filter fun P => Eligible Λ ds B n P).card

/-- `F_r(S) = ∑_{n ≤ H, n < r} q_n(S)T_n²/log(2 + T_n)`, §31.3. -/
def failSum (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (r : ℕ) (S : Finset α) : ℝ :=
  ∑ n ∈ Finset.Ico 1 (min r (Λ.ord + 1)), (eligNum Λ ds B n S : ℝ) * Λ.cost n

/-- The levels increase: `11T_n ≤ 10T_{n+1}` from `T_1 ≥ 2` on, the thresholds are positive and `0 <
δ < 1`; §31.2, "earlier links between surviving vertices persist". -/
structure LevelSteps (Λ : LevelData) (last : ℕ) : Prop where
  /-- The late rounds follow the ordinary levels. -/
  ord_le : Λ.ord ≤ last
  /-- The first radius. -/
  two_le : 2 ≤ Λ.time 1
  /-- The ratio of consecutive times. -/
  step : ∀ n, 1 ≤ n → n < last → 11 * Λ.time n ≤ 10 * Λ.time (n + 1)
  /-- The thresholds are positive. -/
  cut_pos : ∀ n, 1 ≤ n → n ≤ last → 0 < Λ.cut n
  /-- `δ > 0`. -/
  drop_pos : 0 < Λ.drop
  /-- `δ < 1`. -/
  drop_lt : Λ.drop < 1

/-! ### Reachability inside a set -/

omit [Fintype α] in
private theorem mem_partOf {G : SimpleGraph α} {A : Finset α} {x y : α} :
    y ∈ partOf G A x ↔ ∃ (hx : x ∈ A) (hy : y ∈ A),
      (G.induce (A : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  unfold partOf
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

omit [Fintype α] in
private theorem self_mem_partOf {G : SimpleGraph α} {A : Finset α} {x : α} (hx : x ∈ A) :
    x ∈ partOf G A x := mem_partOf.2 ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

omit [Fintype α] in
private theorem partOf_subset (G : SimpleGraph α) (A : Finset α) (x : α) : partOf G A x ⊆ A :=
  fun _ h => (mem_partOf.1 h).2.1

omit [Fintype α] in
/-- Two points of one part have the same part. -/
private theorem partOf_eq {G : SimpleGraph α} {A : Finset α} {x y : α} (h : y ∈ partOf G A x) :
    partOf G A y = partOf G A x := by
  obtain ⟨hx, hy, hxy⟩ := mem_partOf.1 h
  ext z
  rw [mem_partOf, mem_partOf]
  constructor
  · rintro ⟨_, hz, hyz⟩
    exact ⟨hx, hz, hxy.trans hyz⟩
  · rintro ⟨_, hz, hxz⟩
    exact ⟨hy, hz, hxy.symm.trans hxz⟩

omit [Fintype α] in
private theorem mem_partsIn {G : SimpleGraph α} {A P : Finset α} :
    P ∈ partsIn G A ↔ ∃ x ∈ A, partOf G A x = P := by
  classical
  unfold partsIn
  exact Finset.mem_image

omit [Fintype α] in
/-- A part of `G` on `A` that lies in `C` is contained in one part on `C` of every larger graph. -/
private theorem partOf_subset_partOf {G G' : SimpleGraph α} (h : G ≤ G') {A C : Finset α} {x : α}
    (hC : partOf G A x ⊆ C) : partOf G A x ⊆ partOf G' C x := by
  intro y hy
  obtain ⟨hx, hyA, hr⟩ := mem_partOf.1 hy
  have hwalk : ∀ b : (A : Set α),
      Relation.ReflTransGen (G.induce (A : Set α)).Adj ⟨x, hx⟩ b → (b : α) ∈ partOf G' C x := by
    intro b hb
    induction hb with
    | refl => exact self_mem_partOf (hC (self_mem_partOf hx))
    | @tail b c hb hadj ih =>
      obtain ⟨hxC, hbC, hxb⟩ := mem_partOf.1 ih
      have hcC : (c : α) ∈ C := hC (mem_partOf.2 ⟨hx, c.property,
        ((SimpleGraph.reachable_iff_reflTransGen _ _).2 hb).trans hadj.reachable⟩)
      have hbc : (G'.induce (C : Set α)).Adj ⟨b, hbC⟩ ⟨c, hcC⟩ := h hadj
      exact mem_partOf.2 ⟨hxC, hcC, hxb.trans hbc.reachable⟩
  exact hwalk ⟨y, hyA⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hr)

/-- The components of a graph restricted to `A` are a partition of `A`; their number is the number
of connected components. -/
theorem partsIn_partition (G : SimpleGraph α) (A : Finset α) :
    (∀ x, x ∈ A ↔ ∃ P ∈ partsIn G A, x ∈ P) ∧
      ((partsIn G A : Set (Finset α)).PairwiseDisjoint id) ∧ (∀ P ∈ partsIn G A, P.Nonempty) ∧
      (partsIn G A).card = Nat.card (G.induce (A : Set α)).ConnectedComponent := by
  classical
  refine ⟨fun x => ⟨fun hx => ⟨_, mem_partsIn.2 ⟨x, hx, rfl⟩, self_mem_partOf hx⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨P, hP, hxP⟩
    obtain ⟨y, -, rfl⟩ := mem_partsIn.1 hP
    exact partOf_subset G A y hxP
  · intro P hP Q hQ hPQ
    obtain ⟨x, -, rfl⟩ := mem_partsIn.1 (Finset.mem_coe.1 hP)
    obtain ⟨y, -, rfl⟩ := mem_partsIn.1 (Finset.mem_coe.1 hQ)
    refine Finset.disjoint_left.2 fun z hzx hzy => hPQ ?_
    exact (partOf_eq hzx).symm.trans (partOf_eq hzy)
  · intro P hP
    obtain ⟨x, hx, rfl⟩ := mem_partsIn.1 hP
    exact ⟨x, self_mem_partOf hx⟩
  · let f : (partsIn G A) → (G.induce (A : Set α)).ConnectedComponent := fun P =>
      (G.induce (A : Set α)).connectedComponentMk
        ⟨(mem_partsIn.1 P.property).choose, (mem_partsIn.1 P.property).choose_spec.1⟩
    have hf : Function.Bijective f := by
      constructor
      · intro P Q hPQ
        have hr := SimpleGraph.ConnectedComponent.exact hPQ
        have hP := (mem_partsIn.1 P.property).choose_spec
        have hQ := (mem_partsIn.1 Q.property).choose_spec
        apply Subtype.ext
        rw [← hP.2, ← hQ.2]
        exact (partOf_eq (mem_partOf.2 ⟨hP.1, hQ.1, hr⟩)).symm
      · intro c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          have hv : partOf G A v ∈ partsIn G A := mem_partsIn.2 ⟨v, v.property, rfl⟩
          refine ⟨⟨_, hv⟩, SimpleGraph.ConnectedComponent.sound ?_⟩
          have hs := (mem_partsIn.1 hv).choose_spec
          have hmem : (v : α) ∈ partOf G A (mem_partsIn.1 hv).choose := by
            rw [hs.2]
            exact self_mem_partOf v.property
          exact (mem_partOf.1 hmem).2.2
    rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The graphs of the process increase, including the static edges at the transition to the late
rounds, §31.2. -/
theorem actGraph_mono {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) (ds : α → α → ℝ)
    (B : α → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ last) :
    actGraph Λ ds B m ≤ actGraph Λ ds B n := by
  have hpos : ∀ k, 1 ≤ k → k ≤ last → 0 < Λ.time k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => by linarith [hΛ.two_le]
    | succ k hk ih =>
      intro hkl
      have h1 := ih (by omega)
      have h2 := hΛ.step k hk (by omega)
      linarith
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    refine (ih (by omega)).trans ?_
    have h0 := hpos n (by omega) (by omega)
    have h1 := hΛ.step n (by omega) (by omega)
    have hd : Real.exp (10 * Λ.time n) ≤ Real.exp (10 * Λ.time (n + 1)) :=
      Real.exp_le_exp.2 (by linarith)
    have hs : Real.exp (11 * Λ.time n) ≤ Real.exp (10 * Λ.time (n + 1)) := Real.exp_le_exp.2 h1
    intro x y hxy
    unfold actGraph distGraph at hxy ⊢
    rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj] at hxy
    rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
    left
    rcases hxy with ⟨hne, h | h⟩ | ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (h.trans hd)⟩
    · exact ⟨hne, Or.inr (h.trans hd)⟩
    · exact ⟨hne, Or.inl (h.2.2.2.trans hs)⟩
    · exact ⟨hne, Or.inr (h.2.2.2.trans hs)⟩

/-! ### The surviving set -/

private theorem mem_alive_succ {Λ : LevelData} {ds : α → α → ℝ} {B : α → ℝ}
    {fail : ℕ → Finset α → Prop} {n : ℕ} {x : α} :
    x ∈ alive Λ ds B fail (n + 1) ↔ x ∈ alive Λ ds B fail n ∧
      if n + 1 ≤ Λ.ord then
        Eligible Λ ds B (n + 1) (partOf (actGraph Λ ds B (n + 1)) (alive Λ ds B fail n) x) →
          fail (n + 1) (partOf (actGraph Λ ds B (n + 1)) (alive Λ ds B fail n) x)
      else Λ.cut (n + 1) <
        ∑ y ∈ partOf (actGraph Λ ds B (n + 1)) (alive Λ ds B fail n) x, B y := by
  classical
  rw [alive, Finset.mem_filter]

private theorem alive_antitone (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ)
    (fail : ℕ → Finset α → Prop) : Antitone (alive Λ ds B fail) :=
  antitone_nat_of_succ_le fun _ _ hx => (mem_alive_succ.1 hx).1

/-- All points of one part have the same fate at its level. -/
private theorem part_same_fate {Λ : LevelData} {ds : α → α → ℝ} {B : α → ℝ}
    {fail : ℕ → Finset α → Prop} {n : ℕ} {x : α} (hx : x ∈ alive Λ ds B fail (n + 1)) :
    partOf (actGraph Λ ds B (n + 1)) (alive Λ ds B fail n) x ⊆ alive Λ ds B fail (n + 1) := by
  intro y hy
  rw [mem_alive_succ, partOf_eq hy]
  exact ⟨partOf_subset _ _ _ hy, (mem_alive_succ.1 hx).2⟩

/-- Marked tiles survive every ordinary level, §31.2. -/
theorem marked_subset_alive (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ)
    (fail : ℕ → Finset α → Prop) {n : ℕ} (hn : n ≤ Λ.ord) :
    markedTiles Λ ds B ⊆ alive Λ ds B fail n := by
  classical
  have hstep : ∀ k, staticSet Λ ds B (k + 1) ⊆ staticSet Λ ds B k := by
    intro k
    unfold staticSet
    rw [staticSel]
    exact Finset.filter_subset _ _
  have hzero : ∀ k, staticSet Λ ds B k ⊆ alive Λ ds B fail 0 := by
    intro k
    induction k with
    | zero =>
      unfold staticSet
      rw [staticSel, alive]
    | succ k ih => exact (hstep k).trans ih
  induction n with
  | zero => exact hzero Λ.ord
  | succ n ih =>
    intro x hx
    have hxn := ih (by omega) hx
    rw [mem_alive_succ, ite_eq_left hn]
    exact ⟨hxn, fun he => absurd hx (Finset.disjoint_left.1 he.1 (self_mem_partOf hxn))⟩

/-- A part of level `n` with a point that is alive after level `k ≥ n` is alive after level `k`. -/
private theorem part_survives {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) (ds : α → α → ℝ)
    (B : α → ℝ) (fail : ℕ → Finset α → Prop) {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k)
    (hk : k ≤ last) {x : α} (hx : x ∈ alive Λ ds B fail k) :
    partOf (actGraph Λ ds B n) (alive Λ ds B fail (n - 1)) x ⊆ alive Λ ds B fail k := by
  induction k, hnk using Nat.le_induction with
  | base =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact part_same_fate hx
  | succ k hnk ih =>
    have h1 := ih (by omega) (alive_antitone Λ ds B fail (Nat.le_succ k) hx)
    exact (partOf_subset_partOf (actGraph_mono hΛ ds B hn (by omega) hk) h1).trans
      (part_same_fate hx)

/-- For an incoming `S` the earlier partitions restricted to `S` are the true earlier components,
and `S` is connected in the current graph, §31.3. -/
theorem incoming_parts {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) (ds : α → α → ℝ)
    (B : α → ℝ) (fail : ℕ → Finset α → Prop) {r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ last) {S : Finset α}
    (hS : Incoming Λ ds B fail r S) :
    ((actGraph Λ ds B r).induce (S : Set α)).Connected ∧ (∀ x ∈ S, 0 < B x) ∧
      ∀ n, 1 ≤ n → n < r →
        partsIn (actGraph Λ ds B n) S ⊆
          partsIn (actGraph Λ ds B n) (alive Λ ds B fail (n - 1)) := by
  obtain ⟨z, hz, rfl⟩ := mem_partsIn.1 hS
  have hSr : partOf (actGraph Λ ds B r) (alive Λ ds B fail (r - 1)) z ⊆
      alive Λ ds B fail (r - 1) := partOf_subset _ _ _
  refine ⟨?_, fun x hx => ?_, fun n hn hnr P hP => ?_⟩
  · have hne : Nonempty (partOf (actGraph Λ ds B r) (alive Λ ds B fail (r - 1)) z : Set α) :=
      ⟨⟨z, self_mem_partOf hz⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hy := y.property
    have h1 := partOf_eq (Finset.mem_coe.1 x.property)
    have h2 := partOf_subset_partOf (le_refl (actGraph Λ ds B r)) h1.subset
    exact (mem_partOf.1 (h2 (h1.symm.subset hy))).2.2
  · have h0 := alive_antitone Λ ds B fail (Nat.zero_le (r - 1)) (hSr hx)
    rw [alive, Finset.mem_filter] at h0
    exact h0.2
  · obtain ⟨x, hx, rfl⟩ := mem_partsIn.1 hP
    have hxr := hSr hx
    have hxn := alive_antitone Λ ds B fail (show n - 1 ≤ r - 1 by omega) hxr
    refine mem_partsIn.2 ⟨x, hxn, ?_⟩
    have hsurv : partOf (actGraph Λ ds B n) (alive Λ ds B fail (n - 1)) x ⊆
        alive Λ ds B fail (r - 1) :=
      part_survives hΛ ds B fail hn (by omega) (by omega) hxr
    have hin : partOf (actGraph Λ ds B n) (alive Λ ds B fail (n - 1)) x ⊆
        partOf (actGraph Λ ds B r) (alive Λ ds B fail (r - 1)) z :=
      (partOf_subset_partOf (actGraph_mono hΛ ds B hn hnr.le hrl) hsurv).trans
        (partOf_eq hx).subset
    refine Finset.Subset.antisymm (partOf_subset_partOf le_rfl hin) ?_
    exact partOf_subset_partOf le_rfl ((partOf_subset _ _ _).trans
      (hSr.trans (alive_antitone Λ ds B fail (by omega))))

/-- For an incoming `S` every eligible earlier part has failed, and every part at an earlier late
round weighs more than the threshold, §31.3. -/
theorem incoming_history {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) (ds : α → α → ℝ)
    (B : α → ℝ) (fail : ℕ → Finset α → Prop) {r : ℕ} (hrl : r ≤ last) {S : Finset α}
    (hS : Incoming Λ ds B fail r S) {n : ℕ} (hn : 1 ≤ n) (hnr : n < r) {P : Finset α}
    (hP : P ∈ partsIn (actGraph Λ ds B n) S) :
    (n ≤ Λ.ord → Eligible Λ ds B n P → fail n P) ∧ (Λ.ord < n → Λ.cut n < ∑ x ∈ P, B x) := by
  have hPn := (incoming_parts hΛ ds B fail (by omega) hrl hS).2.2 n hn hnr hP
  obtain ⟨x, hx, rfl⟩ := mem_partsIn.1 hPn
  obtain ⟨z, -, rfl⟩ := mem_partsIn.1 hS
  have hxS := ((partsIn_partition (actGraph Λ ds B n) _).1 x).2 ⟨_, hP, self_mem_partOf hx⟩
  have hxn : x ∈ alive Λ ds B fail n :=
    alive_antitone Λ ds B fail (show n ≤ r - 1 by omega) (partOf_subset _ _ _ hxS)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hfate := (mem_alive_succ.1 hxn).2
  constructor
  · intro hk
    rwa [ite_eq_left hk] at hfate
  · intro hk
    rwa [ite_eq_right (by omega)] at hfate

end AndersonEdge.Lower
