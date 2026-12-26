module

public import AndersonEdge.Lower.LevelGraph
public import Anderson2D.Forest.Levels

/-!
# The number of earlier parts (§31.3)

(31.7) [eq:R7] at one realization, and the diameter of a part.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Lower

variable {α : Type*} [Fintype α]

/-- The distance of tiles: symmetric, with a triangle inequality up to the width `w` of a tile. It
covers the distance of centres (`w = 0`) and the distance of sets. -/
structure TileDist (ds : α → α → ℝ) (w : ℝ) : Prop where
  /-- Symmetry. -/
  symm : ∀ x y, ds x y = ds y x
  /-- Nonnegative. -/
  nonneg : ∀ x y, 0 ≤ ds x y
  /-- Zero on the diagonal. -/
  self : ∀ x, ds x x = 0
  /-- The width is nonnegative. -/
  width : 0 ≤ w
  /-- The triangle inequality for sets of diameter `w`. -/
  triangle : ∀ x y z, ds x z ≤ ds x y + w + ds y z

/-! ### Static parts -/

omit [Fintype α] in
private lemma partCount_mem_iff {G : SimpleGraph α} {A : Finset α} {x y : α} :
    y ∈ partOf G A x ↔ ∃ (hx : x ∈ A) (hy : y ∈ A),
      (G.induce (A : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  unfold partOf
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

omit [Fintype α] in
/-- The part of `x` in `G` on `A` lies in the part of `x` on `C` of a graph `G'` that has all the
edges of `G` between its points, if it lies in `C`. -/
private lemma partCount_part_sub {G G' : SimpleGraph α} {A C : Finset α} {x : α} (hx : x ∈ A)
    (hC : partOf G A x ⊆ C)
    (h : ∀ u ∈ partOf G A x, ∀ v ∈ partOf G A x, G.Adj u v → G'.Adj u v) :
    partOf G A x ⊆ partOf G' C x := by
  have hxx : x ∈ partOf G A x := partCount_mem_iff.2 ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
  intro y hy
  obtain ⟨_, hyA, hr⟩ := partCount_mem_iff.1 hy
  have hwalk : ∀ b : (A : Set α),
      Relation.ReflTransGen (G.induce (A : Set α)).Adj ⟨x, hx⟩ b → (b : α) ∈ partOf G' C x := by
    intro b hb
    induction hb with
    | refl => exact partCount_mem_iff.2 ⟨hC hxx, hC hxx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hb hadj ih =>
      obtain ⟨hxC, hbC, hxb⟩ := partCount_mem_iff.1 ih
      have hrb := (SimpleGraph.reachable_iff_reflTransGen _ _).2 hb
      have hbQ : (b : α) ∈ partOf G A x := partCount_mem_iff.2 ⟨hx, b.property, hrb⟩
      have hcQ : (c : α) ∈ partOf G A x :=
        partCount_mem_iff.2 ⟨hx, c.property, hrb.trans hadj.reachable⟩
      have hbc : (G'.induce (C : Set α)).Adj ⟨b, hbC⟩ ⟨c, hC hcQ⟩ := h _ hbQ _ hcQ hadj
      exact partCount_mem_iff.2 ⟨hxC, hC hcQ, hxb.trans hbc.reachable⟩
  exact hwalk ⟨y, hyA⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hr)

private lemma partCount_weight (G : SimpleGraph α) (A : Finset α) (B : α → ℝ) (x : α) :
    Anderson2D.Forest.compWeight G A B x = ∑ y ∈ partOf G A x, B y := by
  classical
  unfold Anderson2D.Forest.compWeight partOf
  exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => by simp only

/-- The static selection up to level `n` depends only on the graphs of the levels `1, …, n`. -/
private lemma partCount_static_congr {G G' : ℕ → SimpleGraph α} (B : α → ℝ) (θ : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ n → G k = G' k) :
    Anderson2D.Forest.staticSel G B θ n = Anderson2D.Forest.staticSel G' B θ n := by
  induction n with
  | zero => simp only [Anderson2D.Forest.staticSel]
  | succ n ih =>
    simp only [Anderson2D.Forest.staticSel]
    rw [ih fun k h1 h2 => h k h1 (by omega), h (n + 1) (by omega) le_rfl]

omit [Fintype α] in
/-- The static radii, held constant after the level `last`, increase. -/
private lemma partCount_radius_mono {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last)
    (ds : α → α → ℝ) {h : ℕ} (hh : 1 ≤ h) :
    distGraph ds (Real.exp (11 * Λ.time (min h last))) ≤
      distGraph ds (Real.exp (11 * Λ.time (min (h + 1) last))) := by
  have hpos : ∀ k, 1 ≤ k → k ≤ last → 0 < Λ.time k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => by linarith [hΛ.two_le]
    | succ k hk ih =>
      intro hkl
      have h1 := ih (by omega)
      have h2 := hΛ.step k hk (by omega)
      linarith
  have hle : Λ.time (min h last) ≤ Λ.time (min (h + 1) last) := by
    rcases Nat.lt_or_ge h last with hl | hl
    · rw [min_eq_left hl.le, min_eq_left (Nat.succ_le_of_lt hl)]
      have h1 := hΛ.step h hh hl
      have h2 := hpos h hh hl.le
      linarith
    · rw [min_eq_right hl, min_eq_right (by omega)]
  have he : Real.exp (11 * Λ.time (min h last)) ≤ Real.exp (11 * Λ.time (min (h + 1) last)) :=
    Real.exp_le_exp.2 (by linarith)
  intro x y hxy
  unfold distGraph at hxy ⊢
  rw [SimpleGraph.fromRel_adj] at hxy ⊢
  exact ⟨hxy.1, hxy.2.imp (fun h => h.trans he) (fun h => h.trans he)⟩

/-! ### The weight of a part -/

/-- An actual part at an ordinary level that meets `𝒞` contains a whole static part of that level,
so it weighs more than `δU_n`, before (31.7) [eq:R7]. -/
theorem marked_part_heavy {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {ds : α → α → ℝ}
    (hds : ∀ x y, ds x y = ds y x) {B : α → ℝ} (hB : ∀ x, 0 ≤ B x) (fail : ℕ → Finset α → Prop)
    {n : ℕ} (hn : 1 ≤ n) (hno : n ≤ Λ.ord) (hnl : n ≤ last) {P : Finset α}
    (hP : P ∈ partsIn (actGraph Λ ds B n) (alive Λ ds B fail (n - 1)))
    (hm : ¬ Disjoint P (markedTiles Λ ds B)) : Λ.drop * Λ.cut n < ∑ x ∈ P, B x := by
  classical
  obtain ⟨x, hxP, hxC⟩ := Finset.not_disjoint_iff.1 hm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hP
  let G : ℕ → SimpleGraph α := fun k => distGraph ds (Real.exp (11 * Λ.time (min k last)))
  let θ : ℕ → ℝ := fun k => Λ.drop * Λ.cut k
  have hG : ∀ h, 1 ≤ h → G h ≤ G (h + 1) := fun h hh => partCount_radius_mono hΛ ds hh
  have hstat : ∀ k, k ≤ last → Anderson2D.Forest.staticSel G B θ k = staticSet Λ ds B k := by
    intro k hk
    unfold staticSet
    refine partCount_static_congr B θ k fun j _ hj => ?_
    simp only [G, min_eq_left (hj.trans hk)]
  have hol : Λ.ord ≤ last := hΛ.ord_le
  have hmark : Anderson2D.Forest.staticSel G B θ Λ.ord = markedTiles Λ ds B := hstat _ hol
  have hxord : x ∈ Anderson2D.Forest.staticSel G B θ Λ.ord := hmark.symm ▸ hxC
  have hanti : Antitone (Anderson2D.Forest.staticSel G B θ) := by
    refine antitone_nat_of_succ_le fun k => ?_
    simp only [Anderson2D.Forest.staticSel]
    exact Finset.filter_subset _ _
  have hxsucc := hanti hno hxord
  simp only [Anderson2D.Forest.staticSel, Finset.mem_filter] at hxsucc
  obtain ⟨hxm, hweight⟩ := hxsucc
  rw [partCount_weight] at hweight
  set Q := partOf (G (m + 1)) (Anderson2D.Forest.staticSel G B θ m) x with hQ
  have hQC : Q ⊆ markedTiles Λ ds B := by
    intro y hy
    obtain ⟨hx', hy', hr⟩ := partCount_mem_iff.1 hy
    rw [← hmark]
    exact (Anderson2D.Forest.staticSel_mem_iff G hG B θ m hx' hy' hr Λ.ord hno).1 hxord
  have hQA : Q ⊆ alive Λ ds B fail m :=
    hQC.trans (marked_subset_alive Λ ds B fail (by omega))
  have hQP : Q ⊆ P := by
    have h1 : Q ⊆ partOf (actGraph Λ ds B (m + 1)) (alive Λ ds B fail m) x := by
      refine partCount_part_sub hxm hQA fun u hu v hv huv => ?_
      have huC := hQC hu
      have hvC := hQC hv
      have hGm : G (m + 1) = distGraph ds (Real.exp (11 * Λ.time (m + 1))) := by
        simp only [G, min_eq_left hnl]
      rw [hGm] at huv
      unfold distGraph at huv
      rw [SimpleGraph.fromRel_adj] at huv
      obtain ⟨hne, hd⟩ := huv
      have hd' : ds u v ≤ Real.exp (11 * Λ.time (m + 1)) :=
        hd.elim id fun h => (hds u v).le.trans h
      unfold actGraph
      rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
      exact Or.inr ⟨hne, Or.inl ⟨hno, huC, hvC, hd'⟩⟩
    have h2 : partOf (actGraph Λ ds B (m + 1)) (alive Λ ds B fail m) x = P := by
      unfold partsIn at hP
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hz, hx', hzx⟩ := partCount_mem_iff.1 hxP
      ext y
      rw [partCount_mem_iff, partCount_mem_iff]
      constructor
      · rintro ⟨_, hy, hxy⟩
        exact ⟨hz, hy, hzx.trans hxy⟩
      · rintro ⟨_, hy, hzy⟩
        exact ⟨hx', hy, hzx.symm.trans hzy⟩
    exact h2 ▸ h1
  exact hweight.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hQP fun y _ _ => hB y)

/-- Every earlier part of an incoming `S` that is not eligible weighs more than `δU_n` at an
ordinary level and more than `W_{n−H}` at a late round, before (31.7) [eq:R7]. -/
theorem incoming_part_heavy {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {ds : α → α → ℝ}
    (hds : ∀ x y, ds x y = ds y x) {B : α → ℝ} (hB : ∀ x, 0 ≤ B x) (fail : ℕ → Finset α → Prop)
    {r : ℕ} (hrl : r ≤ last) {S : Finset α} (hS : Incoming Λ ds B fail r S) {n : ℕ} (hn : 1 ≤ n)
    (hnr : n < r) {P : Finset α} (hP : P ∈ partsIn (actGraph Λ ds B n) S)
    (he : n ≤ Λ.ord → ¬ Eligible Λ ds B n P) : Λ.heavy n < ∑ x ∈ P, B x := by
  unfold LevelData.heavy
  split_ifs with hno
  · have hPn := (incoming_parts hΛ ds B fail (by omega) hrl hS).2.2 n hn hnr hP
    by_cases hd : Disjoint P (markedTiles Λ ds B)
    · have hcut : Λ.cut n < ∑ x ∈ P, B x := not_le.1 fun hle => he hno ⟨hd, hle⟩
      have hpos := hΛ.cut_pos n hn (by omega)
      exact (mul_lt_of_lt_one_left hpos hΛ.drop_lt).trans hcut
    · exact marked_part_heavy hΛ hds hB fail hn hno (by omega) hPn hd
  · exact (incoming_history hΛ ds B fail hrl hS hn hnr hP).2 (by omega)

/-- (31.7) [eq:R7]: `m(T_n, S) ≤ B(S)/(δU_n) + q_n(S)` at the ordinary levels before `r` and `m(t_s,
S) ≤ B(S)/W_s` at the late rounds before `r`. -/
theorem partNum_le {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {ds : α → α → ℝ}
    (hds : ∀ x y, ds x y = ds y x) {B : α → ℝ} (hB : ∀ x, 0 ≤ B x) (fail : ℕ → Finset α → Prop)
    {r : ℕ} (hrl : r ≤ last) {S : Finset α} (hS : Incoming Λ ds B fail r S) {n : ℕ} (hn : 1 ≤ n)
    (hnr : n < r) :
    (partNum Λ ds B n S : ℝ) ≤ (∑ x ∈ S, B x) / Λ.heavy n +
      if n ≤ Λ.ord then (eligNum Λ ds B n S : ℝ) else 0 := by
  classical
  set parts := partsIn (actGraph Λ ds B n) S with hparts
  set elig := if n ≤ Λ.ord then parts.filter (fun P => Eligible Λ ds B n P) else ∅ with helig
  have hsub : ∀ P ∈ parts, P ⊆ S := fun P hP x hx =>
    ((partsIn_partition (actGraph Λ ds B n) S).1 x).2 ⟨P, hP, hx⟩
  have hθ : 0 < Λ.heavy n := by
    have hpos := hΛ.cut_pos n hn (by omega)
    unfold LevelData.heavy
    split_ifs
    exacts [mul_pos hΛ.drop_pos hpos, hpos]
  have hheavy : ∀ P ∈ parts, P ∉ elig → Λ.heavy n < ∑ x ∈ P, B x := by
    intro P hP hne
    refine incoming_part_heavy hΛ hds hB fail hrl hS hn hnr hP fun hno hE => hne ?_
    rw [helig, ite_eq_left hno, Finset.mem_filter]
    exact ⟨hP, hE⟩
  have h := Anderson2D.Forest.parts_card_le S B hB parts elig hsub
    (partsIn_partition (actGraph Λ ds B n) S).2.1 hθ hheavy
  have hcount : ((parts ∩ elig).card : ℝ) =
      if n ≤ Λ.ord then (eligNum Λ ds B n S : ℝ) else 0 := by
    rw [helig]
    split_ifs with hno
    · rw [Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
      unfold eligNum
      exact_mod_cast congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
    · rw [Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
  rw [hcount] at h
  exact h

/-! ### The diameter of a part -/

omit [Fintype α] in
/-- A walk whose edges join points at distance at most `e` joins points at distance at most its
length times `e + w`. -/
private lemma partCount_walk_dist {β : Type*} {H : SimpleGraph β} {ds : α → α → ℝ} {w e : ℝ}
    (hds : TileDist ds w) (f : β → α) (h : ∀ u v, H.Adj u v → ds (f u) (f v) ≤ e) {u v : β}
    (p : H.Walk u v) : ds (f u) (f v) ≤ p.length * (e + w) := by
  induction p with
  | nil => simp [hds.self]
  | @cons u b v hub q ih =>
    have h1 := hds.triangle (f u) (f b) (f v)
    have h2 := h _ _ hub
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

omit [Fintype α] in
/-- The diameter of a part whose edges have length at most `e`. -/
private lemma partCount_diam {G : SimpleGraph α} {ds : α → α → ℝ} {w e : ℝ} (hds : TileDist ds w)
    (he : 0 ≤ e) {A P : Finset α} (hP : P ∈ partsIn G A)
    (hedge : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → ds u v ≤ e) :
    ∀ x ∈ P, ∀ y ∈ P, ds x y ≤ P.card * (e + w) := by
  classical
  intro x hx y hy
  unfold partsIn at hP
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hP
  obtain ⟨hz, hxA, hzx⟩ := partCount_mem_iff.1 hx
  have hsame : partOf G A x = partOf G A z := by
    ext u
    rw [partCount_mem_iff, partCount_mem_iff]
    constructor
    · rintro ⟨_, hu, hxu⟩
      exact ⟨hz, hu, hzx.trans hxu⟩
    · rintro ⟨_, hu, hzu⟩
      exact ⟨hxA, hu, hzx.symm.trans hzu⟩
  rw [← hsame] at hy hedge ⊢
  have hin : partOf G A x ⊆ partOf G (partOf G A x) x :=
    partCount_part_sub hxA subset_rfl fun _ _ _ _ h => h
  obtain ⟨hxQ, hyQ, hr⟩ := partCount_mem_iff.1 (hin hy)
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hlen : p.length ≤ (partOf G A x).card :=
    (hp.length_lt.trans_eq (Fintype.card_coe (partOf G A x))).le
  refine (partCount_walk_dist (e := e) hds Subtype.val (fun u v h => ?_) p).trans ?_
  · exact hedge u.val u.property v.val v.property h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (add_nonneg he hds.width)

/-- The diameter of a part at level `n`: at most `|P|(e^{11T_n} + w)`, and `|P|(e^{10T_n} + w)` if
it does not meet `𝒞`; §31.4. -/
theorem part_diam {Λ : LevelData} {ds : α → α → ℝ} {w : ℝ} (hds : TileDist ds w) (B : α → ℝ)
    {n : ℕ} (ht : 0 ≤ Λ.time n) {A P : Finset α} (hP : P ∈ partsIn (actGraph Λ ds B n) A) :
    (∀ x ∈ P, ∀ y ∈ P, ds x y ≤ P.card * (Real.exp (11 * Λ.time n) + w)) ∧
      (Disjoint P (markedTiles Λ ds B) → ∀ x ∈ P, ∀ y ∈ P,
        ds x y ≤ P.card * (Real.exp (10 * Λ.time n) + w)) := by
  have hexp : Real.exp (10 * Λ.time n) ≤ Real.exp (11 * Λ.time n) :=
    Real.exp_le_exp.2 (by linarith)
  have hedge : ∀ u v, (actGraph Λ ds B n).Adj u v → ds u v ≤ Real.exp (10 * Λ.time n) ∨
      (u ∈ markedTiles Λ ds B ∧ ds u v ≤ Real.exp (11 * Λ.time n)) := by
    intro u v huv
    unfold actGraph distGraph at huv
    rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨-, h | h⟩ | ⟨-, h | h⟩
    · exact Or.inl h
    · exact Or.inl ((hds.symm u v).le.trans h)
    · exact Or.inr ⟨h.2.1, h.2.2.2⟩
    · exact Or.inr ⟨h.2.2.1, (hds.symm u v).le.trans h.2.2.2⟩
  refine ⟨partCount_diam hds (Real.exp_pos _).le hP fun u _ v _ huv => ?_,
    fun hd => partCount_diam hds (Real.exp_pos _).le hP fun u hu v _ huv => ?_⟩
  · exact (hedge u v huv).elim (fun h => h.trans hexp) And.right
  · exact (hedge u v huv).resolve_right fun h => Finset.disjoint_left.1 hd hu h.1

end AndersonEdge.Lower
