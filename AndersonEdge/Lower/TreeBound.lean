module

public import AndersonEdge.Lower.PartCount
public import Anderson2D.Forest.Levels

/-!
# The cost of a tree through an incoming component (§31.3)

(31.8) [eq:R8] with explicit constants: an edge at the time `v ≥ 2` costs at most `72v`. The numbers
that the schedule must satisfy are the record `ForestRows`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Lower

open Anderson2D Anderson2D.Forest

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- The rows after (31.8) [eq:R8], for `a = 1/64`, the constant `b` of (31.6) [eq:R6] and the floor
`h = H_act` of a positive charge. -/
structure ForestRows (Λ : LevelData) (last : ℕ) (a b h : ℝ) : Prop where
  /-- The order of the levels. -/
  steps : LevelSteps Λ last
  /-- The floor is positive. -/
  floor_pos : 0 < h
  /-- The coefficient of `|S|`: `T_1 = o(H_act)`. -/
  first : 624 * Λ.time 1 ≤ a * h
  /-- The coefficient of `B(S)`. -/
  sums : 576 * ∑ n ∈ Finset.Ico 1 last, Λ.time (n + 1) / Λ.heavy n ≤ a
  /-- The coefficient of `F_r(S)`. -/
  maxima : ∀ n, 1 ≤ n → n ≤ Λ.ord → n < last →
    288 * (Λ.time (n + 1) * Real.log (2 + Λ.time n)) ≤ b * Λ.time n ^ 2

/-- The cost of one edge at the time `v`: if the scaled distance of two tiles is at most `e^{11v}`,
then `6 log(1 + d_tile) ≤ 72v`, before (31.8) [eq:R8]. -/
theorem edgeCost_le_time {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ}
    (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y) {v : ℝ} (hv : 2 ≤ v) {x y : TileIndex n₁ n₂}
    (h : ds x y ≤ Real.exp (11 * v)) : edgeCost x y ≤ 72 * v := by
  have h1 : Real.exp (12 * v) = Real.exp (11 * v) * Real.exp v := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 3 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  have h3 : 23 ≤ Real.exp (11 * v) := by linarith [Real.add_one_le_exp (11 * v)]
  have h4 : 1 + (indexDist x y : ℝ) ≤ Real.exp (12 * v) := by
    have := hidx x y
    rw [h1]
    nlinarith
  have h5 : Real.log (1 + (indexDist x y : ℝ)) ≤ 12 * v :=
    (Real.log_le_iff_le_exp (by positivity)).2 h4
  unfold edgeCost
  linarith

/-- The times of the levels `1, …, last` are at least `2`. -/
private lemma treeBound_two_le_time {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {n : ℕ}
    (hn : 1 ≤ n) (hnl : n ≤ last) : 2 ≤ Λ.time n := by
  induction n, hn using Nat.le_induction with
  | base => exact hΛ.two_le
  | succ n hn ih =>
    have h1 := ih (by omega)
    have h2 := hΛ.step n hn (by omega)
    linarith

/-- An edge of the actual graph at level `n` costs at most `72T_n`. -/
private lemma treeBound_edge {Λ : LevelData} {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ}
    (hds : ∀ x y, ds x y = ds y x) (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y)
    (B : TileIndex n₁ n₂ → ℝ) {n : ℕ} (ht : 2 ≤ Λ.time n) {x y : TileIndex n₁ n₂}
    (h : (actGraph Λ ds B n).Adj x y) : edgeCost x y ≤ 72 * Λ.time n := by
  refine edgeCost_le_time hidx ht ?_
  have he : Real.exp (10 * Λ.time n) ≤ Real.exp (11 * Λ.time n) :=
    Real.exp_le_exp.2 (by linarith)
  unfold actGraph distGraph at h
  rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩
  · exact h.trans he
  · exact (hds x y).le.trans (h.trans he)
  · exact h.2.2.2
  · exact (hds x y).le.trans h.2.2.2

/-- The number of parts of the library on the actual graph is `m(T_n, S)`. -/
private lemma treeBound_partCount (Λ : LevelData) (ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ)
    (B : TileIndex n₁ n₂ → ℝ) (n : ℕ) (S : Finset (TileIndex n₁ n₂)) :
    partCount (actGraph Λ ds B n) S = partNum Λ ds B n S := by
  unfold partCount partNum
  exact (partsIn_partition _ _).2.2.2.symm

/-- A graph on `S` has at most `|S|` parts. -/
private lemma treeBound_partCount_le (G : SimpleGraph (TileIndex n₁ n₂))
    (S : Finset (TileIndex n₁ n₂)) : partCount G S ≤ S.card := by
  have h : partCount G S ≤ Nat.card (S : Set (TileIndex n₁ n₂)) :=
    Nat.card_le_card_of_surjective (G.induce (S : Set (TileIndex n₁ n₂))).connectedComponentMk
      fun c => Quot.exists_rep c
  simpa [Nat.card_eq_fintype_card] using h

/-- The first line of (31.8) [eq:R8]: `𝒟(S) ≤ 78T_1|S| + 72∑_{1 ≤ n < r} m(T_n, S)T_{n+1}`. -/
theorem treeCost_first {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last)
    {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ} (hds : ∀ x y, ds x y = ds y x)
    (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y) (B : TileIndex n₁ n₂ → ℝ)
    (fail : ℕ → Finset (TileIndex n₁ n₂) → Prop) {r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ last)
    {S : Finset (TileIndex n₁ n₂)} (hS : Incoming Λ ds B fail r S) :
    treeCost S ≤ 78 * Λ.time 1 * S.card +
      72 * ∑ n ∈ Finset.Ico 1 r, (partNum Λ ds B n S : ℝ) * Λ.time (n + 1) := by
  have hT : ∀ n, 1 ≤ n → n ≤ last → 2 ≤ Λ.time n := fun n => treeBound_two_le_time hΛ
  -- The first graph is empty; the graph `h + 1` is the actual graph at level `h`, up to `r`.
  let G : ℕ → SimpleGraph (TileIndex n₁ n₂) :=
    fun h => if h ≤ 1 then ⊥ else actGraph Λ ds B (min (h - 1) r)
  let c : ℕ → ℝ := fun h => 72 * Λ.time (max 1 (min (h - 1) r))
  have hG1 : G 1 = ⊥ := ite_eq_left le_rfl
  have hGsucc : ∀ h, 1 ≤ h → G (h + 1) = actGraph Λ ds B (min h r) := fun h hh => by
    simp only [G, ite_eq_right (show ¬ h + 1 ≤ 1 by omega), Nat.add_sub_cancel]
  have hcsucc : ∀ h, 1 ≤ h → c (h + 1) = 72 * Λ.time (min h r) := fun h hh => by
    simp only [c, Nat.add_sub_cancel]
    rw [max_eq_right (show 1 ≤ min h r by omega)]
  have hmono : ∀ h, 1 ≤ h → G h ≤ G (h + 1) := by
    intro h hh
    rcases eq_or_lt_of_le hh with rfl | h2
    · rw [hG1]; exact bot_le
    · rw [hGsucc h hh]
      simp only [G, ite_eq_right (show ¬ h ≤ 1 by omega)]
      exact actGraph_mono hΛ ds B (by omega) (by omega) (by omega)
  have hc : ∀ h, 0 ≤ c h := fun h => by
    have := hT (max 1 (min (h - 1) r)) (le_max_left _ _) (by omega)
    simp only [c]
    linarith
  have hfirst : ∀ x y, (G 1).Adj x y → indexDist x y ≤ 5 := by
    intro x y h
    rw [hG1] at h
    exact h.elim
  have hlevel : ∀ h, 1 ≤ h → ∀ x y, (G (h + 1)).Adj x y → ¬ (G h).Adj x y →
      edgeCost x y ≤ c (h + 1) := by
    intro h hh x y hxy _
    rw [hGsucc h hh] at hxy
    rw [hcsucc h hh]
    exact treeBound_edge hds hidx B (hT _ (by omega) (by omega)) hxy
  have hconn : ((G (r + 1)).induce (S : Set (TileIndex n₁ n₂))).Connected := by
    rw [hGsucc r hr, min_self]
    exact (incoming_parts hΛ ds B fail hr hrl hS).1
  have h := treeCost_le_levels S G hmono c hc hfirst hlevel (r + 1) (by omega) hconn
  have hsum : ∑ h ∈ Finset.Ico 1 (r + 1), (partCount (G h) S : ℝ) * c (h + 1) =
      (partCount (G 1) S : ℝ) * c (1 + 1) +
        72 * ∑ n ∈ Finset.Ico 1 r, (partNum Λ ds B n S : ℝ) * Λ.time (n + 1) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1),
      ← Finset.sum_Ico_add' (fun h => (partCount (G h) S : ℝ) * c (h + 1)) 1 r 1, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun n hn => ?_)
    have hn' := Finset.mem_Ico.1 hn
    rw [hGsucc n hn'.1, hcsucc (n + 1) (by omega), min_eq_left hn'.2.le,
      min_eq_left (show n + 1 ≤ r by omega), treeBound_partCount]
    ring
  rw [hsum, hcsucc 1 le_rfl, min_eq_left hr] at h
  have hT1 := hT 1 le_rfl (hr.trans hrl)
  have h0 : (partCount (G 1) S : ℝ) * (72 * Λ.time 1) ≤ (S.card : ℝ) * (72 * Λ.time 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast treeBound_partCount_le (G 1) S) (by linarith)
  have hlog : Real.log 6 ≤ 2 := by
    refine (Real.log_le_iff_le_exp (by norm_num)).2 ?_
    have h5 := Real.sum_le_exp_of_nonneg (x := 2) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h5
    linarith
  have h6 : 6 * Real.log 6 * (S.card : ℝ) ≤ 6 * Λ.time 1 * S.card :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith

/-- The sum of the eligible parts with the costs of the failures is `F_r(S)`. -/
private lemma treeBound_failSum (Λ : LevelData) (ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ)
    (B : TileIndex n₁ n₂ → ℝ) (r : ℕ) (S : Finset (TileIndex n₁ n₂)) :
    ∑ n ∈ Finset.Ico 1 r, (if n ≤ Λ.ord then (eligNum Λ ds B n S : ℝ) else 0) * Λ.cost n =
      failSum Λ ds B r S := by
  unfold failSum
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

/-- The second line of (31.8) [eq:R8], with a bound `μ` of the maximum. -/
theorem treeCost_second {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last)
    {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ} (hds : ∀ x y, ds x y = ds y x)
    (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y) {B : TileIndex n₁ n₂ → ℝ}
    (hB : ∀ x, 0 ≤ B x) (fail : ℕ → Finset (TileIndex n₁ n₂) → Prop) {r : ℕ} (hr : 1 ≤ r)
    (hrl : r ≤ last) {S : Finset (TileIndex n₁ n₂)} (hS : Incoming Λ ds B fail r S) {μ : ℝ}
    (hμ : ∀ n, 1 ≤ n → n ≤ Λ.ord → n < last →
      Λ.time (n + 1) * Real.log (2 + Λ.time n) ≤ μ * Λ.time n ^ 2) :
    treeCost S ≤ 78 * Λ.time 1 * S.card +
      72 * (∑ x ∈ S, B x) * (∑ n ∈ Finset.Ico 1 r, Λ.time (n + 1) / Λ.heavy n) +
      72 * μ * failSum Λ ds B r S := by
  have hfirst := treeCost_first hΛ hds hidx B fail hr hrl hS
  have hT : ∀ n, 1 ≤ n → n ≤ last → 2 ≤ Λ.time n := fun n => treeBound_two_le_time hΛ
  have hBS : 0 ≤ ∑ x ∈ S, B x := Finset.sum_nonneg fun x _ => hB x
  -- The sequences of `levelSum_le`, extended by constants outside `1 ≤ n < r`.
  let q : ℕ → ℝ := fun n => if n ≤ Λ.ord then (eligNum Λ ds B n S : ℝ) else 0
  let θ : ℕ → ℝ := fun n => if 1 ≤ n ∧ n < r then Λ.heavy n else 1
  let T : ℕ → ℝ := fun n => max (Λ.time n) 0
  have hθeq : ∀ n ∈ Finset.Ico 1 r, θ n = Λ.heavy n := fun n hn =>
    ite_eq_left (Finset.mem_Ico.1 hn)
  have hTeq : ∀ n ∈ Finset.Ico 1 r, T (n + 1) = Λ.time (n + 1) := fun n hn => by
    have hn' := Finset.mem_Ico.1 hn
    have := hT (n + 1) (by omega) (by omega)
    exact max_eq_left (by linarith)
  have hθ : ∀ n, 0 < θ n := by
    intro n
    simp only [θ]
    split_ifs with h
    · have hpos := hΛ.cut_pos n h.1 (by omega)
      unfold LevelData.heavy
      split_ifs
      exacts [mul_pos hΛ.drop_pos hpos, hpos]
    · exact one_pos
  have hq : ∀ n, 0 ≤ q n := fun n => by
    simp only [q]
    split_ifs
    exacts [Nat.cast_nonneg _, le_rfl]
  have hm : ∀ n ∈ Finset.Ico 1 r, (partNum Λ ds B n S : ℝ) ≤ (∑ x ∈ S, B x) / θ n + q n := by
    intro n hn
    have hn' := Finset.mem_Ico.1 hn
    rw [hθeq n hn]
    exact partNum_le hΛ hds hB fail hrl hS hn'.1 hn'.2
  have h₂ : ∀ n ∈ Finset.Ico 1 r, q n ≠ 0 → T (n + 1) ≤ μ * Λ.cost n := by
    intro n hn hqn
    have hn' := Finset.mem_Ico.1 hn
    have hno : n ≤ Λ.ord := by
      by_contra hno
      exact hqn (ite_eq_right hno)
    have hlog : 0 < Real.log (2 + Λ.time n) :=
      Real.log_pos (by have := hT n hn'.1 (by omega); linarith)
    rw [hTeq n hn]
    unfold LevelData.cost
    rw [mul_div_assoc', le_div_iff₀ hlog]
    exact hμ n hn'.1 hno (by omega)
  have h := levelSum_le r (fun n => (partNum Λ ds B n S : ℝ)) q θ T Λ.cost (∑ x ∈ S, B x) μ
    hBS hθ (fun n => le_max_right _ _) hq hm h₂
  have e1 : ∑ n ∈ Finset.Ico 1 r, (partNum Λ ds B n S : ℝ) * T (n + 1) =
      ∑ n ∈ Finset.Ico 1 r, (partNum Λ ds B n S : ℝ) * Λ.time (n + 1) :=
    Finset.sum_congr rfl fun n hn => by rw [hTeq n hn]
  have e2 : ∑ n ∈ Finset.Ico 1 r, T (n + 1) / θ n =
      ∑ n ∈ Finset.Ico 1 r, Λ.time (n + 1) / Λ.heavy n :=
    Finset.sum_congr rfl fun n hn => by rw [hTeq n hn, hθeq n hn]
  have e3 : ∑ n ∈ Finset.Ico 1 r, q n * Λ.cost n = failSum Λ ds B r S :=
    treeBound_failSum Λ ds B r S
  rw [e1, e2, e3] at h
  linarith

/-- After (31.8) [eq:R8]: `𝒟(S) ≤ A_r(S)/4` with `A_r(S) = aB(S) + bF_r(S)`. -/
theorem treeCost_quarter {Λ : LevelData} {last : ℕ} {a b h : ℝ} (hΛ : ForestRows Λ last a b h)
    {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ} (hds : ∀ x y, ds x y = ds y x)
    (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y) {B : TileIndex n₁ n₂ → ℝ}
    (hB : ∀ x, 0 ≤ B x) (hfloor : ∀ x, 0 < B x → h ≤ B x)
    (fail : ℕ → Finset (TileIndex n₁ n₂) → Prop) {r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ last)
    {S : Finset (TileIndex n₁ n₂)} (hS : Incoming Λ ds B fail r S) :
    4 * treeCost S ≤ a * (∑ x ∈ S, B x) + b * failSum Λ ds B r S := by
  have hsec := treeCost_second hΛ.steps hds hidx hB fail hr hrl hS (μ := b / 288)
    fun n h1 h2 h3 => by
      have := hΛ.maxima n h1 h2 h3
      linarith
  have hT : ∀ n, 1 ≤ n → n ≤ last → 2 ≤ Λ.time n := fun n => treeBound_two_le_time hΛ.steps
  have hBS : 0 ≤ ∑ x ∈ S, B x := Finset.sum_nonneg fun x _ => hB x
  have hfl : h * S.card ≤ ∑ x ∈ S, B x := by
    have := Finset.card_nsmul_le_sum S B h fun x hx =>
      hfloor x ((incoming_parts hΛ.steps ds B fail hr hrl hS).2.1 x hx)
    rwa [nsmul_eq_mul, mul_comm] at this
  have hT1 := hT 1 le_rfl (hr.trans hrl)
  have ha : 0 ≤ a := by
    have hah : 0 < a * h := by linarith [hΛ.first]
    exact (pos_of_mul_pos_left hah hΛ.floor_pos.le).le
  have hfirst : 624 * Λ.time 1 * S.card ≤ a * ∑ x ∈ S, B x := by
    calc 624 * Λ.time 1 * S.card ≤ a * h * S.card :=
          mul_le_mul_of_nonneg_right hΛ.first (Nat.cast_nonneg _)
      _ = a * (h * S.card) := by ring
      _ ≤ a * ∑ x ∈ S, B x := mul_le_mul_of_nonneg_left hfl ha
  have hle : ∑ n ∈ Finset.Ico 1 r, Λ.time (n + 1) / Λ.heavy n ≤
      ∑ n ∈ Finset.Ico 1 last, Λ.time (n + 1) / Λ.heavy n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hrl) fun n hn _ => ?_
    have hn' := Finset.mem_Ico.1 hn
    have ht := hT (n + 1) (by omega) (by omega)
    have hpos := hΛ.steps.cut_pos n hn'.1 (by omega)
    refine div_nonneg (by linarith) ?_
    unfold LevelData.heavy
    split_ifs
    exacts [(mul_pos hΛ.steps.drop_pos hpos).le, hpos.le]
  have hsums : (∑ x ∈ S, B x) * (576 * ∑ n ∈ Finset.Ico 1 r, Λ.time (n + 1) / Λ.heavy n) ≤
      (∑ x ∈ S, B x) * a :=
    mul_le_mul_of_nonneg_left (by linarith [hΛ.sums]) hBS
  linarith

end AndersonEdge.Lower
