module

public import Anderson2D.Forest.TreeCost
public import Mathlib.Data.Set.Card

/-!
# Counting sets of bounded tree cost

The doubled traversal of §29.3: the sets of a given size through a fixed index carry total
weight `Σ e^{-𝒟(S)} ≤ C_3^{2s}`, the count of sets of tree cost at most `c`, and the candidate
family of bounded tree cost.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Forest

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- Weight `∏ (1 + d_g)^{-3}` of the walk that starts at `x` and visits the listed indices in
order, §29.3. -/
def traversal_weight (x : TileIndex n₁ n₂) : List (TileIndex n₁ n₂) → ℝ
  | [] => 1
  | y :: l => 1 / ((1 : ℝ) + indexDist x y) ^ 3 * traversal_weight y l

/-! ### Walk weights -/

omit [NeZero n₁] [NeZero n₂] in
/-- A walk weight is nonnegative. -/
private theorem traversal_weight_nonneg (x : TileIndex n₁ n₂) (l : List (TileIndex n₁ n₂)) :
    0 ≤ traversal_weight x l := by
  induction l generalizing x with
  | nil => simp [traversal_weight]
  | cons y l ih =>
    simp only [traversal_weight]
    exact mul_nonneg (by positivity) (ih y)

omit [NeZero n₁] [NeZero n₂] in
/-- Inserting the detour `a → b → a` at a visit of `a` multiplies the walk weight by the two
step weights of the edge `{a, b}`. -/
private theorem traversal_weight_detour (a b : TileIndex n₁ n₂) (l₂ : List (TileIndex n₁ n₂))
    (x : TileIndex n₁ n₂) (l₁ : List (TileIndex n₁ n₂)) :
    traversal_weight x (l₁ ++ a :: b :: a :: l₂) =
      1 / ((1 : ℝ) + indexDist a b) ^ 3 * (1 / ((1 : ℝ) + indexDist b a) ^ 3) *
        traversal_weight x (l₁ ++ a :: l₂) := by
  induction l₁ generalizing x with
  | nil =>
    simp only [List.nil_append, traversal_weight]
    ring
  | cons y l₁ ih =>
    simp only [List.cons_append, traversal_weight]
    rw [ih]
    ring

/-- The walks of `n` steps from `x` carry total weight at most `C_3^n`, §29.3. -/
private theorem sum_traversal_weight_le (n : ℕ) (x : TileIndex n₁ n₂) :
    ∑ γ : Fin n → TileIndex n₁ n₂, traversal_weight x (List.ofFn γ) ≤ walkConst ^ n := by
  induction n generalizing x with
  | zero => simp [traversal_weight]
  | succ n ih =>
    have hC : 0 ≤ walkConst := le_trans zero_le_one walkConst_bounds.1
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => TileIndex n₁ n₂)
      (fun p => 1 / ((1 : ℝ) + indexDist x p.1) ^ 3 * traversal_weight p.1 (List.ofFn p.2)) _
      (fun p => by simp [Fin.consEquiv, List.ofFn_succ, traversal_weight])]
    rw [Fintype.sum_prod_type]
    calc ∑ y, ∑ γ : Fin n → TileIndex n₁ n₂,
          1 / ((1 : ℝ) + indexDist x y) ^ 3 * traversal_weight y (List.ofFn γ)
        = ∑ y, 1 / ((1 : ℝ) + indexDist x y) ^ 3 *
            ∑ γ : Fin n → TileIndex n₁ n₂, traversal_weight y (List.ofFn γ) :=
          Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ y, 1 / ((1 : ℝ) + indexDist x y) ^ 3 * walkConst ^ n :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (by positivity)
      _ = (∑ y, 1 / ((1 : ℝ) + indexDist x y) ^ 3) * walkConst ^ n := (Finset.sum_mul _ _ _).symm
      _ ≤ walkConst * walkConst ^ n :=
          mul_le_mul_of_nonneg_right (sum_step_weight_le x) (pow_nonneg hC n)
      _ = walkConst ^ (n + 1) := (pow_succ' _ _).symm

omit [NeZero n₁] [NeZero n₂] in
/-- Every list of length `n` is `List.ofFn γ` for some `γ : Fin n → α`. -/
private theorem mem_image_ofFn {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {l : List α}
    (h : l.length = n) : l ∈ (Finset.univ : Finset (Fin n → α)).image List.ofFn := by
  subst h
  exact Finset.mem_image.2 ⟨fun i => l[i], Finset.mem_univ _, List.ofFn_getElem⟩

/-! ### Edges of the doubled traversal -/

omit [NeZero n₁] [NeZero n₂] in
/-- `d_g` is symmetric. -/
private theorem indexDist_comm' (x y : TileIndex n₁ n₂) : indexDist x y = indexDist y x := by
  unfold indexDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

omit [NeZero n₁] [NeZero n₂] in
/-- An edge costs at least `0`. -/
private theorem edgeCost_nonneg' (u v : TileIndex n₁ n₂) : 0 ≤ edgeCost u v := by
  unfold edgeCost
  have : (0 : ℝ) ≤ Real.log (1 + (indexDist u v : ℝ)) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (indexDist u v); linarith)
  linarith

omit [NeZero n₁] [NeZero n₂] in
/-- `e^{-6 log (1 + d_g)} = (1 + d_g)^{-3} (1 + d_g)^{-3}`: crossing an edge in both directions
costs its weight `e^{-6 log (1 + d_g)}` in `𝒟`, §29.3. -/
private theorem exp_neg_edgeCost (a b : TileIndex n₁ n₂) :
    Real.exp (-edgeCost a b) =
      1 / ((1 : ℝ) + indexDist a b) ^ 3 * (1 / ((1 : ℝ) + indexDist b a) ^ 3) := by
  rw [indexDist_comm' b a, edgeCost]
  have hpos : (0 : ℝ) < 1 + indexDist a b := by positivity
  have h6 : -(6 * Real.log (1 + (indexDist a b : ℝ))) =
      -(((6 : ℕ) : ℝ) * Real.log (1 + (indexDist a b : ℝ))) := by norm_num
  rw [h6, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hpos]
  field_simp

omit [NeZero n₁] [NeZero n₂] in
/-- A spanning edge set of `S` has an edge from each `A ⊆ S` with `x ∈ A ≠ S` to `S \ A`. -/
private theorem exists_cross_edge {S A : Finset (TileIndex n₁ n₂)}
    {E : Finset (TileIndex n₁ n₂ × TileIndex n₁ n₂)} (hE : IsSpanning S E)
    {x y : TileIndex n₁ n₂} (hxS : x ∈ S) (hxA : x ∈ A) (hyS : y ∈ S) (hyA : y ∉ A) :
    ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ ∃ e ∈ E, e = (a, b) ∨ e = (b, a) := by
  obtain ⟨p⟩ := hE.2 x hxS y hyS
  suffices h : ∀ (u v : TileIndex n₁ n₂)
      (p : (SimpleGraph.fromRel fun u v => (u, v) ∈ E).Walk u v), u ∈ A → v ∉ A →
      ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ ∃ e ∈ E, e = (a, b) ∨ e = (b, a) from h x y p hxA hyA
  intro u v p
  induction p with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons u v w h p ih =>
    intro hu hw
    by_cases hv : v ∈ A
    · exact ih hv hw
    · rw [SimpleGraph.fromRel_adj] at h
      rcases h.2 with h' | h'
      · exact ⟨u, hu, v, (hE.1 _ h').2, hv, _, h', Or.inl rfl⟩
      · exact ⟨u, hu, v, (hE.1 _ h').1, hv, _, h', Or.inr rfl⟩

omit [NeZero n₁] [NeZero n₂] in
/-- The edge set `S × S` spans `S`. -/
private theorem isSpanning_prod' (S : Finset (TileIndex n₁ n₂)) : IsSpanning S (S ×ˢ S) := by
  refine ⟨fun e he => Finset.mem_product.1 he, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hxy, Or.inl (Finset.mem_product.2 ⟨hx, hy⟩)⟩

omit [NeZero n₁] [NeZero n₂] in
/-- The infimum `𝒟(S)` is attained by a spanning edge set (finitely many candidates). -/
private theorem exists_treeCost_eq (S : Finset (TileIndex n₁ n₂)) :
    ∃ E, IsSpanning S E ∧ treeCost S = ∑ e ∈ E, edgeCost e.1 e.2 := by
  classical
  have hne : {c | ∃ E, IsSpanning S E ∧ c = ∑ e ∈ E, edgeCost e.1 e.2}.Nonempty :=
    ⟨_, S ×ˢ S, isSpanning_prod' S, rfl⟩
  have hfin : {c | ∃ E, IsSpanning S E ∧ c = ∑ e ∈ E, edgeCost e.1 e.2}.Finite := by
    refine ((S ×ˢ S).powerset.image fun E => ∑ e ∈ E, edgeCost e.1 e.2).finite_toSet.subset ?_
    rintro c ⟨E, hE, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_powerset]
    exact ⟨E, fun e he => Finset.mem_product.2 (hE.1 e he), rfl⟩
  exact hne.csInf_mem hfin

omit [NeZero n₁] [NeZero n₂] in
/-- Growth of the doubled traversal: a walk from `x` of `2 (|A| - 1)` steps through `A`, with
weight at least `e^{-cost F}` for edges `F ⊆ E` inside `A`, extends to a walk of `2 (|S| - 1)`
steps through `S` with weight at least `e^{-cost E}`. -/
private theorem exists_traversal_aux (x : TileIndex n₁ n₂) (S : Finset (TileIndex n₁ n₂))
    (E : Finset (TileIndex n₁ n₂ × TileIndex n₁ n₂)) (hE : IsSpanning S E) (hxS : x ∈ S) :
    ∀ (n : ℕ) (A : Finset (TileIndex n₁ n₂)) (l : List (TileIndex n₁ n₂))
      (F : Finset (TileIndex n₁ n₂ × TileIndex n₁ n₂)),
      (S \ A).card = n → A ⊆ S → x ∈ A → l.length + 2 = 2 * A.card →
      insert x l.toFinset = A → F ⊆ E → (∀ e ∈ F, e.1 ∈ A ∧ e.2 ∈ A) →
      Real.exp (-∑ e ∈ F, edgeCost e.1 e.2) ≤ traversal_weight x l →
      ∃ l' : List (TileIndex n₁ n₂), l'.length + 2 = 2 * S.card ∧ insert x l'.toFinset = S ∧
        Real.exp (-∑ e ∈ E, edgeCost e.1 e.2) ≤ traversal_weight x l' := by
  classical
  intro n
  induction n with
  | zero =>
    intro A l F hn hAS _ hlen hlA hFE _ hw
    have hSA : S = A := by
      refine le_antisymm ?_ hAS
      intro y hy
      by_contra hyA
      have : y ∈ S \ A := Finset.mem_sdiff.2 ⟨hy, hyA⟩
      rw [Finset.card_eq_zero.1 hn] at this
      exact absurd this (Finset.notMem_empty y)
    subst hSA
    refine ⟨l, hlen, hlA, le_trans ?_ hw⟩
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg hFE fun e _ _ => edgeCost_nonneg' e.1 e.2
  | succ n ih =>
    intro A l F hn hAS hxA hlen hlA hFE hFA hw
    obtain ⟨y, hy⟩ : (S \ A).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hyS, hyA⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨a, haA, b, hbS, hbA, e, heE, he⟩ := exists_cross_edge hE hxS hxA hyS hyA
    have hce : edgeCost e.1 e.2 = edgeCost a b := by
      rcases he with rfl | rfl
      · rfl
      · simp only [edgeCost, indexDist_comm']
    have heF : e ∉ F := by
      intro heF
      rcases he with rfl | rfl
      · exact hbA (hFA _ heF).2
      · exact hbA (hFA _ heF).1
    -- the walk with the detour `a → b → a` inserted at a visit of `a`
    obtain ⟨l', hlen', hl'A, hw'⟩ : ∃ l' : List (TileIndex n₁ n₂),
        l'.length = l.length + 2 ∧ insert x l'.toFinset = insert b A ∧
        traversal_weight x l' = 1 / ((1 : ℝ) + indexDist a b) ^ 3 *
          (1 / ((1 : ℝ) + indexDist b a) ^ 3) * traversal_weight x l := by
      by_cases hax : a = x
      · subst hax
        refine ⟨b :: a :: l, by simp, ?_, ?_⟩
        · rw [← hlA]
          ext z
          simp only [List.toFinset_cons, Finset.mem_insert]
          tauto
        · simp only [traversal_weight]
          ring
      · have hal : a ∈ l := by
          rw [← hlA, Finset.mem_insert, List.mem_toFinset] at haA
          exact haA.resolve_left hax
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
        refine ⟨l₁ ++ a :: b :: a :: l₂, by simp; omega, ?_, traversal_weight_detour a b l₂ x l₁⟩
        rw [← hlA]
        ext z
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_cons]
        tauto
    refine ih (insert b A) l' (insert e F) ?_ ?_ (Finset.mem_insert_of_mem hxA) ?_ hl'A ?_ ?_ ?_
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hbS, hbA⟩), hn]
      rfl
    · exact Finset.insert_subset hbS hAS
    · rw [Finset.card_insert_of_notMem hbA, hlen']
      omega
    · exact Finset.insert_subset heE hFE
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · rcases he with rfl | rfl
        · exact ⟨Finset.mem_insert_of_mem haA, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem haA⟩
      · exact ⟨Finset.mem_insert_of_mem (hFA f hf).1, Finset.mem_insert_of_mem (hFA f hf).2⟩
    · rw [Finset.sum_insert heF, hce, neg_add, Real.exp_add, hw', exp_neg_edgeCost]
      exact mul_le_mul_of_nonneg_left hw (by positivity)

omit [NeZero n₁] [NeZero n₂] in
/-- Doubled traversal, §29.3: each set `S ∋ x` is recovered from a walk from `x` of
`2 (|S| - 1)` steps of weights `(1 + d_g)^{-3}` with total weight at least `e^{-𝒟(S)}`. -/
private theorem exists_traversal (x : TileIndex n₁ n₂) (S : Finset (TileIndex n₁ n₂))
    (hxS : x ∈ S) :
    ∃ l : List (TileIndex n₁ n₂), l.length + 2 = 2 * S.card ∧ insert x l.toFinset = S ∧
      Real.exp (-treeCost S) ≤ traversal_weight x l := by
  obtain ⟨E, hE, hcost⟩ := exists_treeCost_eq S
  rw [hcost]
  exact exists_traversal_aux x S E hE hxS _ {x} [] ∅ rfl (Finset.singleton_subset_iff.2 hxS)
    (Finset.mem_singleton_self x) (by simp) (by simp) (Finset.empty_subset _) (by simp)
    (by simp [traversal_weight])

/-- Doubled traversal, §29.3: the sets of size `s + 1` through a fixed index carry
total weight `Σ e^{-𝒟(S)} ≤ C_3^{2s}`. -/
theorem sum_exp_neg_treeCost_le (x : TileIndex n₁ n₂) (s : ℕ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => x ∈ S ∧ S.card = s + 1),
      Real.exp (-treeCost S) ≤ walkConst ^ (2 * s) := by
  classical
  set F := Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => x ∈ S ∧ S.card = s + 1)
    with hF
  have hex : ∀ S ∈ F, ∃ l : List (TileIndex n₁ n₂), l.length = 2 * s ∧
      insert x l.toFinset = S ∧ Real.exp (-treeCost S) ≤ traversal_weight x l := by
    intro S hS
    obtain ⟨hxS, hcard⟩ := (Finset.mem_filter.1 hS).2
    obtain ⟨l, hl, hlS, hw⟩ := exists_traversal x S hxS
    exact ⟨l, by omega, hlS, hw⟩
  choose! L hL using hex
  have hinj : Set.InjOn L F := by
    intro S hS S' hS' h
    rw [← (hL S hS).2.1, ← (hL S' hS').2.1, h]
  calc ∑ S ∈ F, Real.exp (-treeCost S)
      ≤ ∑ S ∈ F, traversal_weight x (L S) := Finset.sum_le_sum fun S hS => (hL S hS).2.2
    _ = ∑ l ∈ F.image L, traversal_weight x l := (Finset.sum_image hinj).symm
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin (2 * s) → TileIndex n₁ n₂)).image List.ofFn,
          traversal_weight x l := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => traversal_weight_nonneg x l
        intro l hl
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hl
        exact mem_image_ofFn (hL S hS).1
    _ = ∑ γ : Fin (2 * s) → TileIndex n₁ n₂, traversal_weight x (List.ofFn γ) :=
        Finset.sum_image fun a _ b _ h => List.ofFn_injective h
    _ ≤ walkConst ^ (2 * s) := sum_traversal_weight_le _ x

/-- Candidate count, §29.3: the nonempty sets of tree cost at most `c` number at most
`e^c n₁ n₂ (1 + c / (6 log 2)) C_3^{2 ⌊c / (6 log 2)⌋}`. -/
theorem ncard_treeCost_le (c : ℝ) (hc : 0 ≤ c) :
    ({S : Finset (TileIndex n₁ n₂) | S.Nonempty ∧ treeCost S ≤ c}.ncard : ℝ) ≤
      Real.exp c * ((n₁ : ℝ) * n₂) * (1 + c / (6 * Real.log 2)) *
        walkConst ^ (2 * ⌊c / (6 * Real.log 2)⌋₊) := by
  classical
  have hL : 0 < 6 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hC : 1 ≤ walkConst := walkConst_bounds.1
  set K := ⌊c / (6 * Real.log 2)⌋₊ with hK
  set G := Finset.univ.filter
    (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty ∧ treeCost S ≤ c) with hG
  have hset : {S : Finset (TileIndex n₁ n₂) | S.Nonempty ∧ treeCost S ≤ c} = ↑G := by
    ext S
    simp [hG]
  rw [hset, Set.ncard_coe_finset]
  -- size from cost: `|S| - 1 ≤ ⌊c / (6 log 2)⌋`
  have hsize : ∀ S ∈ G, S.card - 1 ∈ Finset.range (K + 1) := by
    intro S hS
    obtain ⟨hne, hcost⟩ := (Finset.mem_filter.1 hS).2
    have h1 : 1 ≤ S.card := Finset.card_pos.2 hne
    have h2 := (treeCost_ge S).trans hcost
    have h3 : ((S.card - 1 : ℕ) : ℝ) ≤ c / (6 * Real.log 2) := by
      rw [Nat.cast_sub h1, Nat.cast_one, le_div_iff₀ hL]
      linarith
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h3))
  -- the sets through one root
  have hroot : ∀ x : TileIndex n₁ n₂,
      ∑ S ∈ G with x ∈ S, Real.exp (-treeCost S) ≤ (K + 1) * walkConst ^ (2 * K) := by
    intro x
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => S.card - 1)
      (t := Finset.range (K + 1)) (fun S hS => hsize S (Finset.mem_filter.1 hS).1)]
    calc ∑ j ∈ Finset.range (K + 1),
          ∑ S ∈ Finset.filter (fun S => S.card - 1 = j) (Finset.filter (fun S => x ∈ S) G),
            Real.exp (-treeCost S)
        ≤ ∑ j ∈ Finset.range (K + 1), walkConst ^ (2 * K) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          refine le_trans ?_ ((sum_exp_neg_treeCost_le x j).trans
            (pow_le_pow_right₀ hC (by omega)))
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => (Real.exp_pos _).le
          intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG] at hS ⊢
          have := Finset.card_pos.2 hS.1.1.1
          exact ⟨hS.1.2, by omega⟩
      _ = (K + 1) * walkConst ^ (2 * K) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hcard : (Fintype.card (TileIndex n₁ n₂) : ℝ) = (n₁ : ℝ) * n₂ := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    ring
  have hK1 : (K : ℝ) + 1 ≤ 1 + c / (6 * Real.log 2) := by
    have := Nat.floor_le (div_nonneg hc hL.le)
    rw [← hK] at this
    linarith
  calc (G.card : ℝ) = ∑ S ∈ G, (1 : ℝ) := by simp
    _ ≤ ∑ S ∈ G, Real.exp c * Real.exp (-treeCost S) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [(Finset.mem_filter.1 hS).2.2])
    _ ≤ ∑ S ∈ G, ∑ x ∈ S, Real.exp c * Real.exp (-treeCost S) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (1 : ℝ) ≤ S.card := by
          exact_mod_cast Finset.card_pos.2 (Finset.mem_filter.1 hS).2.1
        have h0 : 0 ≤ Real.exp c * Real.exp (-treeCost S) := by positivity
        nlinarith
    _ = ∑ x : TileIndex n₁ n₂, ∑ S ∈ G with x ∈ S, Real.exp c * Real.exp (-treeCost S) :=
        Finset.sum_comm' fun S x => by simp
    _ = ∑ x : TileIndex n₁ n₂, Real.exp c * ∑ S ∈ G with x ∈ S, Real.exp (-treeCost S) :=
        Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _x : TileIndex n₁ n₂, Real.exp c * ((K + 1) * walkConst ^ (2 * K)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hroot x) (Real.exp_pos c).le
    _ = Real.exp c * ((n₁ : ℝ) * n₂) * ((K : ℝ) + 1) * walkConst ^ (2 * K) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        ring
    _ ≤ Real.exp c * ((n₁ : ℝ) * n₂) * (1 + c / (6 * Real.log 2)) * walkConst ^ (2 * K) := by
        gcongr

/-- Candidate family, §29.3: for each `C_tr ≥ 0` there is `C_F` such that, on every
grid and for every `p ≥ 1 + log (n₁ n₂)`, at most `e^{C_F p}` nonempty sets have tree cost at
most `C_tr p`. -/
theorem exists_ncard_treeCost_le (Ctr : ℝ) (hCtr : 0 ≤ Ctr) :
    ∃ CF : ℝ, ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ),
      1 + Real.log ((m₁ : ℝ) * m₂) ≤ p →
      ({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ Ctr * p}.ncard : ℝ) ≤
        Real.exp (CF * p) := by
  refine ⟨1 + Ctr * (1 + (1 + 2 * Real.log 7) / (6 * Real.log 2)), ?_⟩
  intro m₁ m₂ _ _ p hp
  have hL : 0 < 6 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hm1 : (1 : ℝ) ≤ (m₁ : ℝ) * m₂ := by
    have h1 : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.2 (NeZero.ne m₁)
    have h2 : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.2 (NeZero.ne m₂)
    have : (1 : ℝ) ≤ m₁ := by exact_mod_cast h1
    have : (1 : ℝ) ≤ m₂ := by exact_mod_cast h2
    nlinarith
  have hp1 : 1 ≤ p := by linarith [Real.log_nonneg hm1]
  have hc : 0 ≤ Ctr * p := mul_nonneg hCtr (by linarith)
  refine (ncard_treeCost_le (Ctr * p) hc).trans ?_
  have hcL : 0 ≤ Ctr * p / (6 * Real.log 2) := div_nonneg hc hL.le
  have h1 : (m₁ : ℝ) * m₂ ≤ Real.exp p := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (m₁ : ℝ) * m₂)]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : 1 + Ctr * p / (6 * Real.log 2) ≤ Real.exp (Ctr * p / (6 * Real.log 2)) := by
    linarith [Real.add_one_le_exp (Ctr * p / (6 * Real.log 2))]
  have h3 : walkConst ^ (2 * ⌊Ctr * p / (6 * Real.log 2)⌋₊) ≤
      Real.exp (2 * Real.log 7 * (Ctr * p / (6 * Real.log 2))) := by
    have hK := Nat.floor_le hcL
    have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    calc walkConst ^ (2 * ⌊Ctr * p / (6 * Real.log 2)⌋₊)
        ≤ 7 ^ (2 * ⌊Ctr * p / (6 * Real.log 2)⌋₊) :=
          pow_le_pow_left₀ (le_trans zero_le_one walkConst_bounds.1) walkConst_bounds.2 _
      _ = Real.exp (((2 * ⌊Ctr * p / (6 * Real.log 2)⌋₊ : ℕ) : ℝ) * Real.log 7) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (2 * Real.log 7 * (Ctr * p / (6 * Real.log 2))) := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          nlinarith
  calc Real.exp (Ctr * p) * ((m₁ : ℝ) * m₂) * (1 + Ctr * p / (6 * Real.log 2)) *
        walkConst ^ (2 * ⌊Ctr * p / (6 * Real.log 2)⌋₊)
      ≤ Real.exp (Ctr * p) * Real.exp p * Real.exp (Ctr * p / (6 * Real.log 2)) *
          Real.exp (2 * Real.log 7 * (Ctr * p / (6 * Real.log 2))) := by
        gcongr
        exact pow_nonneg (le_trans zero_le_one walkConst_bounds.1) _
    _ = Real.exp ((1 + Ctr * (1 + (1 + 2 * Real.log 7) / (6 * Real.log 2))) * p) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp
        ring

end Anderson2D.Forest
