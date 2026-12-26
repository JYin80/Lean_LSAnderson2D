module

public import AndersonEdge.Lower.PartCount

/-!
# The unmarked charge that survives and the number of earlier parts (§31.4)

(31.11) [eq:R11] to (31.13) [eq:R13] at one realization, with the numbers of the schedule as
parameters.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Lower

variable {α : Type*} [Fintype α]

open Classical in
/-- `E_n = B(S ∖ 𝒳_n)`, §31.4. -/
def lostCharge (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (n : ℕ) (S : Finset α) : ℝ :=
  ∑ x ∈ S with x ∉ staticSet Λ ds B n, B x

/-! ### Parts of a graph -/

omit [Fintype α] in
private lemma surviving_mem_partOf {G : SimpleGraph α} {A : Finset α} {x y : α} :
    y ∈ partOf G A x ↔ ∃ (hx : x ∈ A) (hy : y ∈ A),
      (G.induce (A : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  unfold partOf
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

omit [Fintype α] in
private lemma surviving_self_mem {G : SimpleGraph α} {A : Finset α} {x : α} (hx : x ∈ A) :
    x ∈ partOf G A x :=
  surviving_mem_partOf.2 ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

omit [Fintype α] in
/-- Two points of one part have the same part. -/
private lemma surviving_partOf_eq {G : SimpleGraph α} {A : Finset α} {x y : α}
    (h : y ∈ partOf G A x) : partOf G A y = partOf G A x := by
  obtain ⟨hx, hy, hxy⟩ := surviving_mem_partOf.1 h
  ext z
  rw [surviving_mem_partOf, surviving_mem_partOf]
  constructor
  · rintro ⟨_, hz, hyz⟩
    exact ⟨hx, hz, hxy.trans hyz⟩
  · rintro ⟨_, hz, hxz⟩
    exact ⟨hy, hz, hxy.symm.trans hxz⟩

omit [Fintype α] in
/-- Two points of `A` at distance at most `r` lie in one part of the graph of radius `r`. -/
private lemma surviving_near {ds : α → α → ℝ} {r : ℝ} {A : Finset α} {x y : α} (hx : x ∈ A)
    (hy : y ∈ A) (h : ds x y ≤ r) : y ∈ partOf (distGraph ds r) A x := by
  refine surviving_mem_partOf.2 ⟨hx, hy, ?_⟩
  by_cases e : x = y
  · subst e; exact SimpleGraph.Reachable.refl _
  · have hxy : (distGraph ds r).Adj x y := by
      unfold distGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨e, Or.inl h⟩
    have hadj : ((distGraph ds r).induce (A : Set α)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact hadj.reachable

omit [Fintype α] in
/-- Let the part of `x` in `S` contain a point of `M`, with `x` outside `M`. Then the part of `x` in
`S ∖ M` has an edge to a point of `M` in the part of `x` in `S`. -/
private lemma surviving_exit {G : SimpleGraph α} {S A M : Finset α} {x y : α}
    (hA : ∀ a, a ∈ A ↔ a ∈ S ∧ a ∉ M) (hxS : x ∈ S) (hxM : x ∉ M) (hy : y ∈ partOf G S x)
    (hyM : y ∈ M) : ∃ q ∈ partOf G A x, ∃ z ∈ partOf G S x, z ∈ M ∧ G.Adj q z := by
  obtain ⟨hx, hyS, hr⟩ := surviving_mem_partOf.1 hy
  have key : ∀ b : (S : Set α),
      Relation.ReflTransGen (G.induce (S : Set α)).Adj ⟨x, hx⟩ b →
        (b : α) ∈ partOf G A x ∨
          ∃ q ∈ partOf G A x, ∃ z ∈ partOf G S x, z ∈ M ∧ G.Adj q z := by
    intro b hb
    induction hb with
    | refl => exact Or.inl (surviving_self_mem ((hA x).2 ⟨hxS, hxM⟩))
    | @tail b c hb hadj ih =>
      rcases ih with hbQ | h
      · have hcS : (c : α) ∈ partOf G S x :=
          surviving_mem_partOf.2 ⟨hx, c.property,
            ((SimpleGraph.reachable_iff_reflTransGen _ _).2 hb).trans hadj.reachable⟩
        by_cases hcM : (c : α) ∈ M
        · exact Or.inr ⟨b, hbQ, c, hcS, hcM, hadj⟩
        · obtain ⟨hxA, hbA, hxb⟩ := surviving_mem_partOf.1 hbQ
          have hcA : (c : α) ∈ A := (hA _).2 ⟨c.property, hcM⟩
          have hbc : (G.induce (A : Set α)).Adj ⟨b, hbA⟩ ⟨c, hcA⟩ := hadj
          exact Or.inl (surviving_mem_partOf.2 ⟨hxA, hcA, hxb.trans hbc.reachable⟩)
      · exact Or.inr h
  refine (key ⟨y, hyS⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hr)).resolve_left ?_
  intro h
  obtain ⟨-, hyA, -⟩ := surviving_mem_partOf.1 h
  exact ((hA y).1 hyA).2 hyM

/-! ### The static sets -/

private lemma surviving_weight (G : SimpleGraph α) (A : Finset α) (B : α → ℝ) (x : α) :
    Anderson2D.Forest.compWeight G A B x = ∑ y ∈ partOf G A x, B y := by
  classical
  unfold Anderson2D.Forest.compWeight partOf
  exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => by simp only

/-- `𝒳_{m+1}`: the points of `𝒳_m` whose static part weighs more than `δU_{m+1}`, §31.2. -/
private lemma surviving_static_succ {Λ : LevelData} {ds : α → α → ℝ} {B : α → ℝ} {m : ℕ}
    {x : α} : x ∈ staticSet Λ ds B (m + 1) ↔ x ∈ staticSet Λ ds B m ∧
      Λ.drop * Λ.cut (m + 1) < ∑ y ∈ partOf (distGraph ds (Real.exp (11 * Λ.time (m + 1))))
        (staticSet Λ ds B m) x, B y := by
  classical
  unfold staticSet
  rw [Anderson2D.Forest.staticSel, Finset.mem_filter, surviving_weight]

private lemma surviving_static_anti (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) :
    Antitone (staticSet Λ ds B) :=
  antitone_nat_of_succ_le fun _ _ h => (surviving_static_succ.1 h).1

private lemma surviving_static_zero (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) {x : α}
    (hx : 0 < B x) : x ∈ staticSet Λ ds B 0 := by
  classical
  unfold staticSet
  rw [Anderson2D.Forest.staticSel, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hx⟩

open Classical in
/-- §31.4: let `S` have at most `n₀` tiles with `n₀(e^{10T_n} + w) ≤ e^{11T_n}`. In a part of level
`n ≤ H` that is not eligible either no tile of `𝒳_{n−1}` leaves the static set, or the part weighs
more than `U_n` and its tiles in `𝒳_{n−1}` weigh at most `δU_n`. -/
theorem part_static_loss {Λ : LevelData} {ds : α → α → ℝ} {w : ℝ} (hds : TileDist ds w) {B : α → ℝ}
    (hB : ∀ x, 0 ≤ B x) {n : ℕ} (hn : 1 ≤ n) (hno : n ≤ Λ.ord)
    {S : Finset α} (hS : S.card * (Real.exp (10 * Λ.time n) + w) ≤ Real.exp (11 * Λ.time n))
    {P : Finset α} (hP : P ∈ partsIn (actGraph Λ ds B n) S) (he : ¬ Eligible Λ ds B n P) :
    (∀ x ∈ P, x ∈ staticSet Λ ds B (n - 1) → x ∈ staticSet Λ ds B n) ∨
      (Λ.cut n < ∑ x ∈ P, B x ∧
        ∑ x ∈ P with x ∈ staticSet Λ ds B (n - 1), B x ≤ Λ.drop * Λ.cut n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hP' := hP
  unfold partsIn at hP'
  obtain ⟨s, hs, hsP⟩ := Finset.mem_image.1 hP'
  have hPS : P ⊆ S := fun x hx => by
    rw [← hsP] at hx
    exact (surviving_mem_partOf.1 hx).2.1
  have hsmem : s ∈ P := hsP ▸ surviving_self_mem hs
  have he0 : 0 ≤ Real.exp (10 * Λ.time (m + 1)) + w :=
    add_nonneg (Real.exp_pos _).le hds.width
  have hcard : (1 : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
  have ht : 0 ≤ Λ.time (m + 1) := by
    have h1 : Real.exp (10 * Λ.time (m + 1)) + w ≤ Real.exp (11 * Λ.time (m + 1)) :=
      (le_mul_of_one_le_left he0 hcard).trans hS
    have h2 := Real.exp_le_exp.1 (show Real.exp (10 * Λ.time (m + 1)) ≤
      Real.exp (11 * Λ.time (m + 1)) by linarith [hds.width])
    linarith
  by_cases hd : Disjoint P (markedTiles Λ ds B)
  · have hnear : ∀ x ∈ P, ∀ y ∈ P, ds x y ≤ Real.exp (11 * Λ.time (m + 1)) := fun x hx y hy =>
      ((part_diam hds B ht hP).2 hd x hx y hy).trans
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPS) he0).trans hS)
    by_cases hall : ∀ x ∈ P, x ∈ staticSet Λ ds B m → x ∈ staticSet Λ ds B (m + 1)
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨x, hxP, hxm, hxs⟩ := hall
      refine Or.inr ⟨not_le.1 fun hle => he ⟨hd, hle⟩, ?_⟩
      have hw : ∑ y ∈ partOf (distGraph ds (Real.exp (11 * Λ.time (m + 1))))
          (staticSet Λ ds B m) x, B y ≤ Λ.drop * Λ.cut (m + 1) :=
        not_lt.1 fun h => hxs (surviving_static_succ.2 ⟨hxm, h⟩)
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hB y).trans hw
      intro y hy
      obtain ⟨hyP, hym⟩ := Finset.mem_filter.1 hy
      exact surviving_near hxm hym (hnear x hxP y hyP)
  · refine Or.inl fun x hxP hxm => ?_
    have hanti := surviving_static_anti Λ ds B
    by_cases hxM : x ∈ markedTiles Λ ds B
    · exact hanti hno hxM
    obtain ⟨y, hyP, hyM⟩ := Finset.not_disjoint_iff.1 hd
    have hPx : partOf (actGraph Λ ds B (m + 1)) S x = P := by
      rw [← hsP] at hxP ⊢
      exact surviving_partOf_eq hxP
    set A := S.filter fun a => a ∉ markedTiles Λ ds B with hAdef
    have hA : ∀ a, a ∈ A ↔ a ∈ S ∧ a ∉ markedTiles Λ ds B := fun a => by
      rw [hAdef, Finset.mem_filter]
    obtain ⟨q, hqQ, z, hzP, hzM, hqz⟩ :=
      surviving_exit (G := actGraph Λ ds B (m + 1)) hA (hPS hxP) hxM (hPx.symm ▸ hyP) hyM
    set Q := partOf (actGraph Λ ds B (m + 1)) A x with hQdef
    have hxA : x ∈ A := (hA x).2 ⟨hPS hxP, hxM⟩
    have hQA : Q ⊆ A := fun a ha => (surviving_mem_partOf.1 ha).2.1
    have hQ : Q ∈ partsIn (actGraph Λ ds B (m + 1)) A := by
      unfold partsIn
      exact Finset.mem_image.2 ⟨x, hxA, rfl⟩
    have hQM : Disjoint Q (markedTiles Λ ds B) :=
      Finset.disjoint_left.2 fun a ha => ((hA a).1 (hQA ha)).2
    have hxq : ds x q ≤ Q.card * (Real.exp (10 * Λ.time (m + 1)) + w) :=
      (part_diam hds B ht hQ).2 hQM x (surviving_self_mem hxA) q hqQ
    have hqM : q ∉ markedTiles Λ ds B := ((hA q).1 (hQA hqQ)).2
    have hqz' : ds q z ≤ Real.exp (10 * Λ.time (m + 1)) := by
      unfold actGraph distGraph at hqz
      rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj] at hqz
      rcases hqz with ⟨-, h | h⟩ | ⟨-, h | h⟩
      · exact h
      · exact (hds.symm q z).le.trans h
      · exact absurd h.2.1 hqM
      · exact absurd h.2.2.1 hqM
    have hzS : z ∈ S := by
      rw [hPx] at hzP
      exact hPS hzP
    have hQS : Q ⊆ S := fun a ha => ((hA a).1 (hQA ha)).1
    have hzQ : z ∉ Q := fun h => ((hA z).1 (hQA h)).2 hzM
    have hlt : Q.card < S.card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hQS).2 ⟨z, hzS, hzQ⟩)
    have hlt' : (Q.card : ℝ) + 1 ≤ S.card := by exact_mod_cast hlt
    have hxz : ds x z ≤ Real.exp (11 * Λ.time (m + 1)) := by
      have h1 := hds.triangle x q z
      have h2 := mul_le_mul_of_nonneg_right hlt' he0
      linarith
    have hzs : z ∈ staticSet Λ ds B (m + 1) := hanti hno hzM
    obtain ⟨hzm, hzw⟩ := surviving_static_succ.1 hzs
    refine surviving_static_succ.2 ⟨hxm, ?_⟩
    rwa [surviving_partOf_eq (surviving_near hxm hzm hxz)] at hzw

/-! ### The recursion -/

private lemma surviving_lost_eq [DecidableEq α] (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ)
    (n : ℕ) (S : Finset α) :
    lostCharge Λ ds B n S = ∑ x ∈ S with x ∉ staticSet Λ ds B n, B x := by
  unfold lostCharge
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter]

private lemma surviving_elig_eq (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (n : ℕ)
    (S : Finset α) [DecidablePred (Eligible Λ ds B n)] :
    eligNum Λ ds B n S =
      ((partsIn (actGraph Λ ds B n) S).filter fun P => Eligible Λ ds B n P).card := by
  unfold eligNum
  refine congrArg Finset.card ?_
  ext P
  simp only [Finset.mem_filter]

/-- The recursion before (31.11) [eq:R11]: `E_n ≤ (1 − δ)^{−1}E_{n−1} + q_n(S)U_n`. -/
theorem static_loss_step {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {ds : α → α → ℝ}
    {w : ℝ} (hds : TileDist ds w) {B : α → ℝ} (hB : ∀ x, 0 ≤ B x) {n : ℕ} (hn : 1 ≤ n)
    (hno : n ≤ Λ.ord)
    {S : Finset α} (hS : S.card * (Real.exp (10 * Λ.time n) + w) ≤ Real.exp (11 * Λ.time n)) :
    lostCharge Λ ds B n S ≤
      (1 - Λ.drop)⁻¹ * lostCharge Λ ds B (n - 1) S + eligNum Λ ds B n S * Λ.cut n := by
  classical
  have hX : staticSet Λ ds B n ⊆ staticSet Λ ds B (n - 1) :=
    surviving_static_anti Λ ds B (Nat.sub_le n 1)
  have hpart := partsIn_partition (actGraph Λ ds B n) S
  have hcover : (partsIn (actGraph Λ ds B n) S).biUnion id = S := by
    ext x
    rw [Finset.mem_biUnion]
    exact (hpart.1 x).symm
  have h := Anderson2D.Forest.prune_step S B hB (partsIn (actGraph Λ ds B n) S)
    ((partsIn (actGraph Λ ds B n) S).filter fun P => Eligible Λ ds B n P) hcover hpart.2.1
    (staticSet Λ ds B (n - 1)) (staticSet Λ ds B n) hX hΛ.drop_pos.le hΛ.drop_lt
    (fun P hP hne => part_static_loss hds hB hn hno hS hP fun he =>
      hne (Finset.mem_filter.2 ⟨hP, he⟩))
    (fun P _ he => (Finset.mem_filter.1 he).2.2)
  rw [Finset.inter_eq_right.2 (Finset.filter_subset _ _)] at h
  rw [surviving_lost_eq, surviving_lost_eq, surviving_elig_eq]
  exact h

/-- An eligible part contains a tile, so `H_act ≤ U_n` at a level with `q_n(S) > 0`, before (31.11)
[eq:R11]. -/
theorem eligible_floor {Λ : LevelData} {ds : α → α → ℝ} {B : α → ℝ} {h : ℝ}
    (hfloor : ∀ x, 0 < B x → h ≤ B x) {n : ℕ} {S : Finset α} (hS : ∀ x ∈ S, 0 < B x)
    (hq : eligNum Λ ds B n S ≠ 0) : h ≤ Λ.cut n := by
  classical
  unfold eligNum at hq
  obtain ⟨P, hP⟩ := Finset.card_ne_zero.1 hq
  obtain ⟨hP, he⟩ := Finset.mem_filter.1 hP
  have hpart := partsIn_partition (actGraph Λ ds B n) S
  obtain ⟨x, hx⟩ := hpart.2.2.1 P hP
  have hsub : ∀ y ∈ P, y ∈ S := fun y hy => (hpart.1 y).2 ⟨P, hP, hy⟩
  have hnn : ∀ y ∈ P, 0 ≤ B y := fun y hy => (hS y (hsub y hy)).le
  exact (hfloor x (hS x (hsub x hx))).trans ((Finset.single_le_sum hnn hx).trans he.2)

/-- `T_n²/log(2 + T_n) > 0` at the levels of the schedule. -/
private lemma surviving_cost_pos {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {n : ℕ}
    (hn : 1 ≤ n) (hnl : n ≤ last) : 0 < Λ.cost n := by
  have htime : 2 ≤ Λ.time n := by
    induction n, hn using Nat.le_induction with
    | base => exact hΛ.two_le
    | succ k hk ih =>
      have h1 := ih (by omega)
      have h2 := hΛ.step k hk (by omega)
      linarith
  unfold LevelData.cost
  exact div_pos (pow_pos (by linarith) 2) (Real.log_pos (by linarith))

/-- (31.11) [eq:R11], first line: `B(S ∖ 𝒞) ≤ (1 − δ)^{−H} μ F_r(S)` at a late round, if `U_n log(2
+ T_n)/T_n² ≤ μ` at the levels with `q_n(S) > 0`. -/
theorem unmarked_le {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {ds : α → α → ℝ} {w : ℝ}
    (hds : TileDist ds w) {B : α → ℝ} (hB : ∀ x, 0 ≤ B x) {r : ℕ} (hr : Λ.ord < r) {S : Finset α}
    (hpos : ∀ x ∈ S, 0 < B x)
    (hS : ∀ n, 1 ≤ n → n ≤ Λ.ord →
      S.card * (Real.exp (10 * Λ.time n) + w) ≤ Real.exp (11 * Λ.time n)) {μ : ℝ}
    (hμ : ∀ n, 1 ≤ n → n ≤ Λ.ord → eligNum Λ ds B n S ≠ 0 → Λ.cut n ≤ μ * Λ.cost n) :
    lostCharge Λ ds B Λ.ord S ≤ (1 - Λ.drop)⁻¹ ^ Λ.ord * (μ * failSum Λ ds B r S) := by
  classical
  have hH : Λ.ord ≤ last := hΛ.ord_le
  have hδ0 : 0 ≤ Λ.drop := hΛ.drop_pos.le
  have hδ1 : Λ.drop < 1 := hΛ.drop_lt
  have hc1 : 1 ≤ (1 - Λ.drop)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  set q : ℕ → ℝ := fun n => (eligNum Λ ds B n S : ℝ) with hq
  set a : ℕ → ℝ := fun n => if 1 ≤ n ∧ n ≤ Λ.ord then q n * Λ.cut n else 0 with hadef
  set E : ℕ → ℝ := fun n => lostCharge Λ ds B (min n Λ.ord) S with hEdef
  have hq0 : ∀ n, 0 ≤ q n := fun n => Nat.cast_nonneg _
  have hE : ∀ n, 0 ≤ E n := fun n => Finset.sum_nonneg fun x _ => hB x
  have hE0 : E 0 = 0 := by
    simp only [hEdef, Nat.zero_min]
    unfold lostCharge
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hxS, hx0⟩ := Finset.mem_filter.1 hx
    exact absurd (surviving_static_zero Λ ds B (hpos x hxS)) hx0
  have ha : ∀ n, 0 ≤ a n := fun n => by
    simp only [hadef]
    split_ifs with h
    · exact mul_nonneg (hq0 n) (hΛ.cut_pos n h.1 (h.2.trans hH)).le
    · exact le_rfl
  have hrec : ∀ n, E (n + 1) ≤ (1 - Λ.drop)⁻¹ * E n + a (n + 1) := by
    intro n
    by_cases h : n < Λ.ord
    · have h1 : n + 1 ≤ Λ.ord := h
      have h2 := static_loss_step hΛ hds hB (n := n + 1) (Nat.le_add_left 1 n) h1
        (hS _ (Nat.le_add_left 1 n) h1)
      rw [Nat.add_sub_cancel] at h2
      simp only [hEdef, hadef, min_eq_left h1, min_eq_left h.le,
        ite_eq_left (And.intro (Nat.le_add_left 1 n) h1), hq]
      exact h2
    · have h1 : Λ.ord ≤ n := not_lt.1 h
      have h2 : E (n + 1) = E n := by
        simp only [hEdef, min_eq_right h1, min_eq_right (h1.trans (Nat.le_succ n))]
      have h3 : a (n + 1) = 0 := by
        simp only [hadef]
        exact ite_eq_right (by omega)
      rw [h2, h3, add_zero]
      exact le_mul_of_one_le_left (hE n) hc1
  have h := Anderson2D.Forest.prune_iterate hδ0 hδ1 E a hE0 ha hrec Λ.ord
  have hEH : E Λ.ord = lostCharge Λ ds B Λ.ord S := by simp only [hEdef, min_self]
  have hsum : ∑ n ∈ Finset.Icc 1 Λ.ord, a n = ∑ n ∈ Finset.Icc 1 Λ.ord, q n * Λ.cut n :=
    Finset.sum_congr rfl fun n hn => by
      simp only [hadef]
      exact ite_eq_left (Finset.mem_Icc.1 hn)
  have hF : failSum Λ ds B r S = ∑ n ∈ Finset.Icc 1 Λ.ord, q n * Λ.cost n := by
    unfold failSum
    rw [min_eq_right (show Λ.ord + 1 ≤ r by omega), Finset.Ico_add_one_right_eq_Icc]
  have hmax : ∑ n ∈ Finset.Icc 1 Λ.ord, q n * Λ.cut n ≤
      μ * ∑ n ∈ Finset.Icc 1 Λ.ord, q n * Λ.cost n :=
    Anderson2D.Forest.sum_qU_le Λ.ord q Λ.cut Λ.cost μ hq0 fun n hn hne => by
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
      exact hμ n hn1 hn2 fun h0 => hne (by simp only [hq, h0, Nat.cast_zero])
  rw [← hEH]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hc1) _))
  rw [hsum, hF]
  exact hmax

/-! ### The number of earlier parts -/

/-- `q_n(S) ≤ F_r(S) log(2 + T_n)/T_n²` at an ordinary level before `r`. -/
private lemma surviving_elig_le {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last)
    (ds : α → α → ℝ) (B : α → ℝ) {r n : ℕ} (hn : 1 ≤ n) (hnr : n < r) (hno : n ≤ Λ.ord)
    (S : Finset α) : (eligNum Λ ds B n S : ℝ) ≤ failSum Λ ds B r S / Λ.cost n := by
  have hH : Λ.ord ≤ last := hΛ.ord_le
  rw [le_div_iff₀ (surviving_cost_pos hΛ hn (hno.trans hH))]
  unfold failSum
  refine Finset.single_le_sum (f := fun k => (eligNum Λ ds B k S : ℝ) * Λ.cost k)
    (fun k hk => ?_) (Finset.mem_Ico.2 ⟨hn, lt_min hnr (Nat.lt_succ_of_le hno)⟩)
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
  have hk3 := lt_of_lt_of_le hk2 (min_le_right _ _)
  exact mul_nonneg (Nat.cast_nonneg _) (surviving_cost_pos hΛ hk1 (by omega)).le

/-- (31.12) [eq:R12]: the number of parts at an earlier level is at most `|S|`, and at most
`B(S)/(δU_n) + F_r(S) log(2 + T_n)/T_n²`, or `B(S)/W_{n−H}` at a late round. -/
theorem partNum_min {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {ds : α → α → ℝ}
    (hds : ∀ x y, ds x y = ds y x) {B : α → ℝ} (hB : ∀ x, 0 ≤ B x) (fail : ℕ → Finset α → Prop)
    {r : ℕ} (hrl : r ≤ last) {S : Finset α} (hS : Incoming Λ ds B fail r S) {n : ℕ} (hn : 1 ≤ n)
    (hnr : n < r) :
    partNum Λ ds B n S ≤ S.card ∧ (partNum Λ ds B n S : ℝ) ≤ (∑ x ∈ S, B x) / Λ.heavy n +
      if n ≤ Λ.ord then failSum Λ ds B r S / Λ.cost n else 0 := by
  refine ⟨?_, ?_⟩
  · classical
    unfold partNum partsIn
    exact Finset.card_image_le
  · refine (partNum_le hΛ hds hB fail hrl hS hn hnr).trans (add_le_add le_rfl ?_)
    split_ifs with hno
    · exact surviving_elig_le hΛ ds B hn hnr hno S
    · exact le_rfl

/-- (31.13) [eq:R13] for a tested component: if no part can be eligible at the last ordinary level,
that is `F_r(S) < T_H²/log(2 + T_H)`, then the number of parts at the preceding level is at most
`B(S)/(δU_H)` at the first late round and `B(S)/W_{s−1}` at the later ones. -/
theorem partNum_previous {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) (hord : 1 ≤ Λ.ord)
    {ds : α → α → ℝ} (hds : ∀ x y, ds x y = ds y x) {B : α → ℝ} (hB : ∀ x, 0 ≤ B x)
    (fail : ℕ → Finset α → Prop) {r : ℕ} (hr : Λ.ord < r) (hrl : r ≤ last) {S : Finset α}
    (hS : Incoming Λ ds B fail r S) (hF : failSum Λ ds B r S < Λ.cost Λ.ord) :
    (partNum Λ ds B (r - 1) S : ℝ) ≤ (∑ x ∈ S, B x) / Λ.heavy (r - 1) := by
  have hr1 : 1 ≤ r - 1 := by omega
  have hrr : r - 1 < r := by omega
  have h := partNum_le hΛ hds hB fail hrl hS hr1 hrr
  split_ifs at h with hno
  · have hn : r - 1 = Λ.ord := by omega
    have hq := surviving_elig_le hΛ ds B hr1 hrr hno S
    rw [hn] at hq h ⊢
    have hc := surviving_cost_pos hΛ hord hΛ.ord_le
    have h1 : (eligNum Λ ds B Λ.ord S : ℝ) < 1 := hq.trans_lt ((div_lt_one hc).2 hF)
    have h2 : eligNum Λ ds B Λ.ord S < 1 := by exact_mod_cast h1
    rwa [Nat.lt_one_iff.1 h2, Nat.cast_zero, add_zero] at h
  · rwa [add_zero] at h

end AndersonEdge.Lower
