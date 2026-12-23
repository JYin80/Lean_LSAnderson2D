module

public import Anderson2D.MainDefs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tree cost on the periodic grid of supertile indices

The periodic max distance between supertile indices, the cost `6 log (1 + d_g)` of a tree edge,
the tree cost `𝒟(S)` of §29.3, the step-weight constant `C_3` and its bounds, the size bound
`6 (|S| - 1) log 2 ≤ 𝒟(S)`, and the edge cost at a level of the schedule.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Forest

/-- Index of a supertile on the periodic product grid of §29.1. -/
abbrev TileIndex (n₁ n₂ : ℕ) := ZMod n₁ × ZMod n₂

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- Periodic max distance `d_g` between supertile indices, §29.1. -/
def indexDist (x y : TileIndex n₁ n₂) : ℕ :=
  max (cyclicDist x.1 y.1) (cyclicDist x.2 y.2)

/-- Cost `6 log (1 + d_g)` of one tree edge, §29.3. -/
def edgeCost (x y : TileIndex n₁ n₂) : ℝ :=
  6 * Real.log (1 + indexDist x y)

/-- `E` spans `S`: every edge has both ends in `S`, and any two points of `S` are joined by a
path of edges of `E`. -/
def IsSpanning (S : Finset (TileIndex n₁ n₂)) (E : Finset (TileIndex n₁ n₂ × TileIndex n₁ n₂)) :
    Prop :=
  (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S) ∧
    ∀ x ∈ S, ∀ y ∈ S, (SimpleGraph.fromRel fun u v => (u, v) ∈ E).Reachable x y

/-- Tree cost `𝒟(S)` of §29.3: the least total edge cost of an edge set spanning
`S`; zero on a singleton. -/
def treeCost (S : Finset (TileIndex n₁ n₂)) : ℝ :=
  sInf {c | ∃ E, IsSpanning S E ∧ c = ∑ e ∈ E, edgeCost e.1 e.2}

/-- `C_3 = Σ_{z ∈ ℤ²} (1 + |z|_∞)^{-3}`, the bound for the step weights of §29.3. -/
def walkConst : ℝ :=
  ∑' z : ℤ × ℤ, 1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3

/-! ### The lattice sum `C_3` -/

/-- The weight `(1 + |z|_∞)^{-3}` of a lattice point is nonnegative. -/
private theorem step_weight_nonneg (z : ℤ × ℤ) :
    0 ≤ 1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3 := by
  have h : (0 : ℝ) ≤ ((1 + max |z.1| |z.2| : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ 1 + max |z.1| |z.2| := by
      have := le_max_left |z.1| |z.2|
      have := abs_nonneg z.1
      omega
    exact_mod_cast this
  positivity

/-- The box `[-R, R]²` of the lattice `ℤ²` has `(2 R + 1)²` points. -/
private theorem box_card (R : ℕ) :
    ((Finset.Icc (-(R : ℤ)) R) ×ˢ (Finset.Icc (-(R : ℤ)) R)).card = (2 * R + 1) ^ 2 := by
  rw [Finset.card_product, Int.card_Icc]
  have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [this]
  ring

/-- Partial sums of the weights over the box `[-R, R]²` stay below `6 - 8 / (R + 2)`: the
shell `|z|_∞ = r` has `8 r` points of weight `(1 + r)^{-3}`, §29.3. -/
private theorem box_sum_le (R : ℕ) :
    ∑ z ∈ (Finset.Icc (-(R : ℤ)) R) ×ˢ (Finset.Icc (-(R : ℤ)) R),
      1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3 ≤ 6 - 8 / ((R : ℝ) + 2) := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    have hsub : (Finset.Icc (-(R : ℤ)) R) ×ˢ (Finset.Icc (-(R : ℤ)) R) ⊆
        (Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ)) ×ˢ
          (Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ)) := by
      intro z hz
      simp only [Finset.mem_product, Finset.mem_Icc] at hz ⊢
      push_cast
      omega
    rw [← Finset.sum_sdiff hsub]
    have hshell : ∀ z ∈ ((Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ)) ×ˢ
          (Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ))) \
          ((Finset.Icc (-(R : ℤ)) R) ×ˢ (Finset.Icc (-(R : ℤ)) R)),
        1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3 = 1 / ((R : ℝ) + 2) ^ 3 := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc] at hz
      have hm : max |z.1| |z.2| = (R : ℤ) + 1 := by
        rw [abs_eq_max_neg, abs_eq_max_neg]
        push_cast at hz
        omega
      rw [hm]
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl hshell, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((((Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ)) ×ˢ
          (Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ))) \
          ((Finset.Icc (-(R : ℤ)) R) ×ˢ (Finset.Icc (-(R : ℤ)) R))).card : ℝ) =
        8 * ((R : ℝ) + 1) := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [box_card, box_card] at h
      have h2 := Nat.eq_sub_of_add_eq h
      rw [h2]
      have h3 : (2 * (R + 1) + 1) ^ 2 - (2 * R + 1) ^ 2 = 8 * (R + 1) := by
        have : (2 * (R + 1) + 1) ^ 2 = (2 * R + 1) ^ 2 + 8 * (R + 1) := by ring
        omega
      rw [h3]
      push_cast
      ring
    rw [hcard, Nat.cast_succ]
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have key : 8 * ((R : ℝ) + 1) * (1 / ((R : ℝ) + 2) ^ 3) ≤
        8 / ((R : ℝ) + 2) - 8 / ((R : ℝ) + 1 + 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (R : ℝ), mul_nonneg hR hR, mul_nonneg hR (mul_nonneg hR hR)]
    linarith


/-- Every finite sum of the weights `(1 + |z|_∞)^{-3}` over `ℤ²` is at most `6`, §29.3. -/
private theorem finset_sum_step_weight_le (s : Finset (ℤ × ℤ)) :
    ∑ z ∈ s, 1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3 ≤ 6 := by
  set R : ℕ := s.sup (fun z => max z.1.natAbs z.2.natAbs) with hR
  have hsub : s ⊆ (Finset.Icc (-(R : ℤ)) R) ×ˢ (Finset.Icc (-(R : ℤ)) R) := by
    intro z hz
    have h1 : max z.1.natAbs z.2.natAbs ≤ R := Finset.le_sup (f := fun z : ℤ × ℤ =>
      max z.1.natAbs z.2.natAbs) hz
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  calc ∑ z ∈ s, 1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3
      ≤ ∑ z ∈ (Finset.Icc (-(R : ℤ)) R) ×ˢ (Finset.Icc (-(R : ℤ)) R),
          1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => step_weight_nonneg z)
    _ ≤ 6 - 8 / ((R : ℝ) + 2) := box_sum_le R
    _ ≤ 6 := by
        have : (0 : ℝ) ≤ 8 / ((R : ℝ) + 2) := by positivity
        linarith

/-- The weights `(1 + |z|_∞)^{-3}` are summable over `ℤ²`, §29.3. -/
private theorem summable_step_weight :
    Summable (fun z : ℤ × ℤ => 1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3) :=
  summable_of_sum_le (fun z => step_weight_nonneg z) finset_sum_step_weight_le

/-- The centered lift of `a ∈ ℤ/nℤ` has absolute value `min (a.val, (-a).val)`, the cyclic
distance of `a` from `0`. -/
private theorem natAbs_valMinAbs_eq_min {n : ℕ} [NeZero n] (a : ZMod n) :
    a.valMinAbs.natAbs = min a.val (-a).val := by
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The cyclic distance of `x` and `y` is the absolute value of the centered lift of `y - x`. -/
private theorem cyclicDist_eq_natAbs {n : ℕ} [NeZero n] (x y : ZMod n) :
    cyclicDist x y = (y - x).valMinAbs.natAbs := by
  rw [natAbs_valMinAbs_eq_min, neg_sub, cyclicDist, min_comm]

/-- The step weights `(1 + d_g)^{-3}` from one index sum to at most `C_3` on every periodic grid,
§29.3. -/
theorem sum_step_weight_le (x : TileIndex n₁ n₂) :
    ∑ y : TileIndex n₁ n₂, 1 / ((1 : ℝ) + indexDist x y) ^ 3 ≤ walkConst := by
  set f : TileIndex n₁ n₂ → ℤ × ℤ :=
    fun y => ((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs) with hf
  have hinj : Function.Injective f := by
    intro y y' h
    simp only [hf, Prod.mk.injEq, ZMod.valMinAbs_inj, sub_left_inj] at h
    exact Prod.ext h.1 h.2
  have hterm : ∀ y : TileIndex n₁ n₂, 1 / ((1 : ℝ) + indexDist x y) ^ 3 =
      1 / ((1 + max |(f y).1| |(f y).2| : ℤ) : ℝ) ^ 3 := by
    intro y
    have hm : (1 + max |(f y).1| |(f y).2| : ℤ) = ((1 + indexDist x y : ℕ) : ℤ) := by
      simp only [hf, indexDist, cyclicDist_eq_natAbs, Int.abs_eq_natAbs]
      push_cast
      rfl
    rw [hm]
    push_cast
    rfl
  calc ∑ y : TileIndex n₁ n₂, 1 / ((1 : ℝ) + indexDist x y) ^ 3
      = ∑ y : TileIndex n₁ n₂, 1 / ((1 + max |(f y).1| |(f y).2| : ℤ) : ℝ) ^ 3 :=
        Finset.sum_congr rfl (fun y _ => hterm y)
    _ = ∑ z ∈ Finset.univ.image f, 1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3 :=
        (Finset.sum_image (s := Finset.univ) (g := f)
          (f := fun z : ℤ × ℤ => 1 / ((1 + max |z.1| |z.2| : ℤ) : ℝ) ^ 3)
          (fun a _ b _ h => hinj h)).symm
    _ ≤ walkConst :=
        summable_step_weight.sum_le_tsum _ (fun z _ => step_weight_nonneg z)

/-- `1 ≤ C_3 ≤ 7`. -/
theorem walkConst_bounds : 1 ≤ walkConst ∧ walkConst ≤ 7 := by
  refine ⟨?_, ?_⟩
  · have h := summable_step_weight.le_tsum (0, 0) (fun j _ => step_weight_nonneg j)
    unfold walkConst
    simpa using h
  · unfold walkConst
    have h := Real.tsum_le_of_sum_le (fun z => step_weight_nonneg z) finset_sum_step_weight_le
    linarith


/-! ### Size from cost -/

/-- Two distinct indices are at positive distance. -/
private theorem one_le_indexDist {u v : TileIndex n₁ n₂} (h : u ≠ v) : 1 ≤ indexDist u v := by
  by_contra hlt
  have h0 : indexDist u v = 0 := by omega
  have h1 : cyclicDist u.1 v.1 = 0 := by
    have : cyclicDist u.1 v.1 ≤ indexDist u v := le_max_left _ _
    omega
  have h2 : cyclicDist u.2 v.2 = 0 := by
    have : cyclicDist u.2 v.2 ≤ indexDist u v := le_max_right _ _
    omega
  have hz : ∀ {n : ℕ} [NeZero n] (a b : ZMod n), cyclicDist a b = 0 → a = b := by
    intro n _ a b hab
    unfold cyclicDist at hab
    rcases Nat.min_eq_zero_iff.1 hab with h | h
    · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
    · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm
  exact h (Prod.ext (hz _ _ h1) (hz _ _ h2))

omit [NeZero n₁] [NeZero n₂] in
/-- A tree edge costs at least `0`, §29.3. -/
private theorem edgeCost_nonneg (u v : TileIndex n₁ n₂) : 0 ≤ edgeCost u v := by
  unfold edgeCost
  have : (0 : ℝ) ≤ Real.log (1 + (indexDist u v : ℝ)) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (indexDist u v); linarith)
  linarith

/-- A tree edge between distinct indices costs at least `6 log 2`, §29.3. -/
private theorem six_log_two_le_edgeCost {u v : TileIndex n₁ n₂} (h : u ≠ v) :
    6 * Real.log 2 ≤ edgeCost u v := by
  unfold edgeCost
  have h1 : (1 : ℝ) ≤ indexDist u v := by exact_mod_cast one_le_indexDist h
  have : Real.log 2 ≤ Real.log (1 + (indexDist u v : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith

omit [NeZero n₁] [NeZero n₂] in
/-- The edge set `S × S` spans `S`. -/
private theorem isSpanning_prod (S : Finset (TileIndex n₁ n₂)) : IsSpanning S (S ×ˢ S) := by
  refine ⟨fun e he => Finset.mem_product.1 he, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hxy, Or.inl (Finset.mem_product.2 ⟨hx, hy⟩)⟩

omit [NeZero n₁] [NeZero n₂] in
/-- A spanning edge set of `S` has at least `|S| - 1` edges between distinct ends. -/
private theorem card_le_filter_add_one (S : Finset (TileIndex n₁ n₂))
    (E : Finset (TileIndex n₁ n₂ × TileIndex n₁ n₂)) (hE : IsSpanning S E) :
    S.card ≤ (E.filter fun e => e.1 ≠ e.2).card + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set H : SimpleGraph S := SimpleGraph.fromRel fun u v : S => (u.val, v.val) ∈ E with hH
  have hwalk : ∀ (a b : TileIndex n₁ n₂)
      (p : (SimpleGraph.fromRel fun u v => (u, v) ∈ E).Walk a b) (ha : a ∈ S) (hb : b ∈ S),
      H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @cons u v w h p ih =>
      intro hu hw
      have hadj := h
      rw [SimpleGraph.fromRel_adj] at hadj
      have hv : v ∈ S := by
        rcases hadj.2 with h' | h'
        · exact (hE.1 _ h').2
        · exact (hE.1 _ h').1
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih hv hw)
      rw [hH, SimpleGraph.fromRel_adj]
      exact ⟨fun h'' => hadj.1 (congrArg Subtype.val h''), hadj.2⟩
  have : Nonempty S := hne.to_subtype
  have hconn : H.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun a b => ?_, inferInstance⟩
    obtain ⟨p⟩ := hE.2 a.val a.property b.val b.property
    exact hwalk a.val b.val p a.property b.property
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_finsetCard] at h1
  have h2 : Nat.card H.edgeSet ≤ (E.filter fun e => e.1 ≠ e.2).card := by
    rw [Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective Subtype.val_injective)]
    have hsub : (Sym2.map Subtype.val) '' H.edgeSet ⊆
        ↑((E.filter fun e => e.1 ≠ e.2).image fun e => s(e.1, e.2)) := by
      rintro _ ⟨e, he, rfl⟩
      revert he
      refine Sym2.ind (fun a b => ?_) e
      intro he
      rw [SimpleGraph.mem_edgeSet, hH, SimpleGraph.fromRel_adj] at he
      have hne' : a.val ≠ b.val := fun h' => he.1 (Subtype.ext h')
      rw [Finset.mem_coe, Finset.mem_image]
      rcases he.2 with h' | h'
      · exact ⟨(a.val, b.val), Finset.mem_filter.2 ⟨h', hne'⟩, by simp⟩
      · exact ⟨(b.val, a.val), Finset.mem_filter.2 ⟨h', hne'.symm⟩, by simp [Sym2.eq_swap]⟩
    calc (Sym2.map Subtype.val '' H.edgeSet).ncard
        ≤ (↑((E.filter fun e => e.1 ≠ e.2).image fun e => s(e.1, e.2)) :
            Set (Sym2 (TileIndex n₁ n₂))).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((E.filter fun e => e.1 ≠ e.2).image fun e => s(e.1, e.2)).card :=
          Set.ncard_coe_finset _
      _ ≤ (E.filter fun e => e.1 ≠ e.2).card := Finset.card_image_le
  omega

/-- A spanning edge set of `S` has total cost at least `6 (|S| - 1) log 2`, §29.3. -/
private theorem sum_edgeCost_ge (S : Finset (TileIndex n₁ n₂))
    (E : Finset (TileIndex n₁ n₂ × TileIndex n₁ n₂)) (hE : IsSpanning S E) :
    6 * Real.log 2 * ((S.card : ℝ) - 1) ≤ ∑ e ∈ E, edgeCost e.1 e.2 := by
  have hcard : (S.card : ℝ) - 1 ≤ ((E.filter fun e => e.1 ≠ e.2).card : ℝ) := by
    have := card_le_filter_add_one S E hE
    have h' : (S.card : ℝ) ≤ ((E.filter fun e => e.1 ≠ e.2).card : ℝ) + 1 := by
      exact_mod_cast this
    linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc 6 * Real.log 2 * ((S.card : ℝ) - 1)
      ≤ 6 * Real.log 2 * ((E.filter fun e => e.1 ≠ e.2).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ∑ _e ∈ E.filter (fun e => e.1 ≠ e.2), 6 * Real.log 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ e ∈ E.filter (fun e => e.1 ≠ e.2), edgeCost e.1 e.2 :=
        Finset.sum_le_sum (fun e he => six_log_two_le_edgeCost (Finset.mem_filter.1 he).2)
    _ ≤ ∑ e ∈ E, edgeCost e.1 e.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun e _ _ => edgeCost_nonneg e.1 e.2)

/-- Size from cost, §29.3: `6 (|S| - 1) log 2 ≤ 𝒟(S)`. -/
theorem treeCost_ge (S : Finset (TileIndex n₁ n₂)) :
    6 * Real.log 2 * ((S.card : ℝ) - 1) ≤ treeCost S := by
  unfold treeCost
  refine le_csInf ⟨_, S ×ˢ S, isSpanning_prod S, rfl⟩ ?_
  rintro c ⟨E, hE, rfl⟩
  exact sum_edgeCost_ge S E hE

end Anderson2D.Forest
