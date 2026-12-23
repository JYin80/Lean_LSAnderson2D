module

public import Anderson2D.Forest.TreeCost
public import Mathlib.Data.Set.Card

/-!
# Parts at each level and the tree estimate (29.8)

The number of parts of `S` at a level, the first line of (29.8) (a spanning tree built level
by level), the count (29.7) of parts, the second line of (29.8), and the allocation of §29.3.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Forest

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- Number of parts of `S` at one level: the connected components of `G` restricted to `S`. -/
def partCount (G : SimpleGraph (TileIndex n₁ n₂)) (S : Finset (TileIndex n₁ n₂)) : ℕ :=
  Nat.card (G.induce (S : Set (TileIndex n₁ n₂))).ConnectedComponent

/-! ### A spanning tree built level by level -/

omit [NeZero n₁] [NeZero n₂] in
/-- The index distance `d_g` is symmetric, §29.1. -/
private theorem indexDist_symm (x y : TileIndex n₁ n₂) : indexDist x y = indexDist y x := by
  unfold indexDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

omit [NeZero n₁] [NeZero n₂] in
/-- The cost of a tree edge is symmetric, §29.3. -/
private theorem edgeCost_symm (x y : TileIndex n₁ n₂) : edgeCost x y = edgeCost y x := by
  unfold edgeCost
  rw [indexDist_symm x y]

omit [NeZero n₁] [NeZero n₂] in
/-- A tree edge costs at least `0`, §29.3. -/
private theorem zero_le_edgeCost (u v : TileIndex n₁ n₂) : 0 ≤ edgeCost u v := by
  unfold edgeCost
  have : (0 : ℝ) ≤ Real.log (1 + (indexDist u v : ℝ)) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (indexDist u v); linarith)
  linarith

/-- Graphs with the same reachability relation have the same number of connected components. -/
private theorem card_connectedComponent_eq {V : Type*} {F H : SimpleGraph V}
    (h : F.Reachable = H.Reachable) :
    Nat.card F.ConnectedComponent = Nat.card H.ConnectedComponent := by
  unfold SimpleGraph.ConnectedComponent
  rw [h]

/-- A spanning forest built level by level: for increasing graphs `H h` on a finite vertex type,
there is an acyclic `F ≤ H k` with the same reachability as `H k` whose total edge weight is at
most `C₀ |V| + Σ_{1 ≤ h < k} m_h c_{h+1}`, where `m_h` is the number of components of `H h`, the
edges of `H 1` weigh at most `C₀` and the edges of `H (h + 1)` outside `H h` weigh at most
`c (h + 1)`; first line of (29.8). -/
private theorem exists_forest {V : Type*} [Finite V] (H : ℕ → SimpleGraph V)
    (hmono : ∀ h, 1 ≤ h → H h ≤ H (h + 1)) (w : Sym2 V → ℝ) (c : ℕ → ℝ) (C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hc : ∀ h, 0 ≤ c h) (hfirst : ∀ e ∈ (H 1).edgeSet, w e ≤ C₀)
    (hlevel : ∀ h, 1 ≤ h → ∀ e ∈ (H (h + 1)).edgeSet, e ∉ (H h).edgeSet → w e ≤ c (h + 1))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ F : SimpleGraph V, F ≤ H k ∧ F.IsAcyclic ∧ F.Reachable = (H k).Reachable ∧
      ∑ e ∈ (Set.toFinite F.edgeSet).toFinset, w e ≤
        C₀ * Nat.card V +
          ∑ h ∈ Finset.Ico 1 k, (Nat.card (H h).ConnectedComponent : ℝ) * c (h + 1) := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨F, hF1, hFa, hFr⟩ := (H 1).exists_isAcyclic_reachable_eq_le
    refine ⟨F, hF1, hFa, hFr, ?_⟩
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
    have hcount := hFa.ncard_edgeSet_add_card_connectedComponent
    have hle : (Set.toFinite F.edgeSet).toFinset.card ≤ Nat.card V := by
      rw [← Set.ncard_eq_toFinset_card F.edgeSet (Set.toFinite _)]
      omega
    calc ∑ e ∈ (Set.toFinite F.edgeSet).toFinset, w e
        ≤ ∑ _e ∈ (Set.toFinite F.edgeSet).toFinset, C₀ :=
          Finset.sum_le_sum fun e he =>
            hfirst e (SimpleGraph.edgeSet_mono hF1 ((Set.Finite.mem_toFinset _).1 he))
      _ = ((Set.toFinite F.edgeSet).toFinset.card : ℝ) * C₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.card V : ℝ) * C₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hC₀
      _ = C₀ * Nat.card V := by ring
  | succ k hk ih =>
    obtain ⟨F, hFle, hFa, hFr, hFcost⟩ := ih
    obtain ⟨F', hFF', hF'le, hF'a, hF'r⟩ :=
      (H (k + 1)).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
        (hFle.trans (hmono k hk)) hFa
    refine ⟨F', hF'le, hF'a, hF'r, ?_⟩
    have hsub : (Set.toFinite F.edgeSet).toFinset ⊆ (Set.toFinite F'.edgeSet).toFinset := by
      intro e he
      rw [Set.Finite.mem_toFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hFF' he
    have hnew : ∀ e ∈ (Set.toFinite F'.edgeSet).toFinset \ (Set.toFinite F.edgeSet).toFinset,
        w e ≤ c (k + 1) := by
      intro e he
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at he
      refine hlevel k hk e (SimpleGraph.edgeSet_mono hF'le he.1) ?_
      intro hmem
      revert he hmem
      refine Sym2.ind (fun u v => ?_) e
      intro he hmem
      have hadjH : (H k).Adj u v := hmem
      have hadjF' : F'.Adj u v := he.1
      have hreach : F.Reachable u v := by
        rw [hFr]
        exact hadjH.reachable
      have hle : F ≤ F'.deleteEdges {s(u, v)} := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hFF' hab, ?_⟩
        intro hmem'
        rw [Set.mem_singleton_iff] at hmem'
        apply he.2
        rw [← hmem']
        exact hab
      have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hF'a hadjF'
      exact (SimpleGraph.isBridge_iff.1 hbridge) (hreach.mono hle)
    have hcardE : (Set.toFinite F.edgeSet).toFinset.card +
        Nat.card (H k).ConnectedComponent = Nat.card V := by
      have h := hFa.ncard_edgeSet_add_card_connectedComponent
      rw [Set.ncard_eq_toFinset_card F.edgeSet (Set.toFinite _),
        card_connectedComponent_eq hFr] at h
      exact h
    have hcardE' : (Set.toFinite F'.edgeSet).toFinset.card +
        Nat.card (H (k + 1)).ConnectedComponent = Nat.card V := by
      have h := hF'a.ncard_edgeSet_add_card_connectedComponent
      rw [Set.ncard_eq_toFinset_card F'.edgeSet (Set.toFinite _),
        card_connectedComponent_eq hF'r] at h
      exact h
    have hsubcard := Finset.card_le_card hsub
    have hnewcard : ((Set.toFinite F'.edgeSet).toFinset \ (Set.toFinite F.edgeSet).toFinset).card ≤
        Nat.card (H k).ConnectedComponent := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    have hsplit : ∑ e ∈ (Set.toFinite F'.edgeSet).toFinset, w e =
        (∑ e ∈ (Set.toFinite F'.edgeSet).toFinset \ (Set.toFinite F.edgeSet).toFinset, w e) +
          ∑ e ∈ (Set.toFinite F.edgeSet).toFinset, w e :=
      (Finset.sum_sdiff hsub).symm
    have hnewsum : ∑ e ∈ (Set.toFinite F'.edgeSet).toFinset \ (Set.toFinite F.edgeSet).toFinset,
        w e ≤ (Nat.card (H k).ConnectedComponent : ℝ) * c (k + 1) := by
      calc ∑ e ∈ (Set.toFinite F'.edgeSet).toFinset \ (Set.toFinite F.edgeSet).toFinset, w e
          ≤ ∑ _e ∈ (Set.toFinite F'.edgeSet).toFinset \ (Set.toFinite F.edgeSet).toFinset,
              c (k + 1) := Finset.sum_le_sum hnew
        _ = (((Set.toFinite F'.edgeSet).toFinset \ (Set.toFinite F.edgeSet).toFinset).card : ℝ) *
              c (k + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.card (H k).ConnectedComponent : ℝ) * c (k + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnewcard) (hc _)
    rw [Finset.sum_Ico_succ_top hk, hsplit]
    linarith

/-- An edge set spanning `S`: a connected graph `F` on the vertices of `S` gives a set of ordered
pairs, one per edge of `F`, that spans `S`; its total cost is the total of the edge weights `w`,
where `w` is the cost `6 log (1 + d_g)` of an unordered pair, §29.3. -/
private theorem exists_spanning_of_forest (S : Finset (TileIndex n₁ n₂))
    (F : SimpleGraph (↥(S : Set (TileIndex n₁ n₂)))) (hF : ∀ u v, F.Reachable u v)
    (w : Sym2 (↥(S : Set (TileIndex n₁ n₂))) → ℝ)
    (hw : ∀ u v, w s(u, v) = edgeCost u.val v.val) :
    ∃ E : Finset (TileIndex n₁ n₂ × TileIndex n₁ n₂), IsSpanning S E ∧
      ∑ e ∈ E, edgeCost e.1 e.2 = ∑ e ∈ (Set.toFinite F.edgeSet).toFinset, w e := by
  classical
  let f : Sym2 (↥(S : Set (TileIndex n₁ n₂))) → TileIndex n₁ n₂ × TileIndex n₁ n₂ :=
    fun e => (e.out.1.val, e.out.2.val)
  refine ⟨(Set.toFinite F.edgeSet).toFinset.image f, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨Finset.mem_coe.1 e.out.1.property, Finset.mem_coe.1 e.out.2.property⟩
  · intro x hx y hy
    obtain ⟨p⟩ := hF ⟨x, Finset.mem_coe.2 hx⟩ ⟨y, Finset.mem_coe.2 hy⟩
    let φ : F →g SimpleGraph.fromRel
        (fun u v => (u, v) ∈ (Set.toFinite F.edgeSet).toFinset.image f) :=
      { toFun := Subtype.val
        map_rel' := by
          intro a b hab
          rw [SimpleGraph.fromRel_adj]
          refine ⟨fun h => hab.ne (Subtype.ext h), ?_⟩
          have hmem : s(a, b) ∈ (Set.toFinite F.edgeSet).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact hab
          have hout : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) :=
            Sym2.mk_fst_out_snd_out _
          rw [Sym2.eq_iff] at hout
          rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            rw [Finset.mem_image]
            refine ⟨s(a, b), hmem, ?_⟩
            simp only [f, h1, h2]
          · right
            rw [Finset.mem_image]
            refine ⟨s(a, b), hmem, ?_⟩
            simp only [f, h1, h2] }
    exact (SimpleGraph.Walk.reachable p).map φ
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      have h := hw e.out.1 e.out.2
      rw [Sym2.mk_fst_out_snd_out] at h
      rw [h]
    · intro a _ b _ hab
      have h1 : a.out = b.out :=
        Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))
      rw [← Sym2.mk_fst_out_snd_out a, ← Sym2.mk_fst_out_snd_out b, h1]

/-- First line of (29.8): if the level graphs increase, edges of level one have
`d_g ≤ 5`, every edge new at level `h + 1` costs at most `c (h + 1)`, and `S` is connected at
level `r`, then `𝒟(S) ≤ 6 log 6 · |S| + Σ_{1 ≤ h < r} m_h c_{h+1}`. -/
theorem treeCost_le_levels (S : Finset (TileIndex n₁ n₂)) (G : ℕ → SimpleGraph (TileIndex n₁ n₂))
    (hmono : ∀ h, 1 ≤ h → G h ≤ G (h + 1)) (c : ℕ → ℝ) (hc : ∀ h, 0 ≤ c h)
    (hfirst : ∀ x y, (G 1).Adj x y → indexDist x y ≤ 5)
    (hlevel : ∀ h, 1 ≤ h → ∀ x y, (G (h + 1)).Adj x y → ¬ (G h).Adj x y →
      edgeCost x y ≤ c (h + 1))
    (r : ℕ) (hr : 1 ≤ r) (hconn : ((G r).induce (S : Set (TileIndex n₁ n₂))).Connected) :
    treeCost S ≤ 6 * Real.log 6 * S.card +
      ∑ h ∈ Finset.Ico 1 r, (partCount (G h) S : ℝ) * c (h + 1) := by
  classical
  have hlog6 : 0 ≤ 6 * Real.log 6 := by
    have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    linarith
  obtain ⟨w, hw⟩ : ∃ w : Sym2 (↥(S : Set (TileIndex n₁ n₂))) → ℝ,
      ∀ u v, w s(u, v) = edgeCost u.val v.val :=
    ⟨Sym2.lift ⟨fun u v => edgeCost u.val v.val, fun _ _ => edgeCost_symm _ _⟩,
      fun _ _ => rfl⟩
  obtain ⟨F, -, -, hFr, hFcost⟩ := exists_forest
    (fun h => (G h).induce (S : Set (TileIndex n₁ n₂)))
    (fun h hh u v huv => hmono h hh huv) w c (6 * Real.log 6) hlog6 hc
    (by
      intro e he
      revert he
      refine Sym2.ind (fun u v => ?_) e
      intro he
      have hd : indexDist u.val v.val ≤ 5 := hfirst _ _ he
      rw [hw]
      unfold edgeCost
      have h5 : (indexDist u.val v.val : ℝ) ≤ 5 := by exact_mod_cast hd
      have hpos : (0 : ℝ) < 1 + (indexDist u.val v.val : ℝ) := by
        have := Nat.cast_nonneg (α := ℝ) (indexDist u.val v.val); linarith
      have : Real.log (1 + (indexDist u.val v.val : ℝ)) ≤ Real.log 6 :=
        Real.log_le_log hpos (by linarith)
      linarith)
    (by
      intro h hh e he hne
      revert he hne
      refine Sym2.ind (fun u v => ?_) e
      intro he hne
      have hadj : (G (h + 1)).Adj u.val v.val := he
      have hnadj : ¬ (G h).Adj u.val v.val := hne
      rw [hw]
      exact hlevel h hh _ _ hadj hnadj)
    r hr
  have hall : ∀ u v, F.Reachable u v := by
    intro u v
    rw [hFr]
    exact hconn.preconnected u v
  obtain ⟨E, hE, hEcost⟩ := exists_spanning_of_forest S F hall w hw
  have hcost : treeCost S ≤ ∑ e ∈ E, edgeCost e.1 e.2 := by
    unfold treeCost
    exact csInf_le
      ⟨0, by
        rintro _ ⟨E', _, rfl⟩
        exact Finset.sum_nonneg fun e _ => zero_le_edgeCost _ _⟩
      ⟨E, hE, rfl⟩
  rw [hEcost] at hcost
  have hcardV : (Nat.card (↥(S : Set (TileIndex n₁ n₂))) : ℝ) = S.card := by
    simp [Nat.card_eq_fintype_card]
  rw [hcardV] at hFcost
  exact hcost.trans hFcost

/-! ### Counting parts -/

/-- (29.7): parts of `S` that are not eligible each weigh more than `θ` (`θ = δ U_h`),
so the number of parts is at most `B(S) / θ` plus the number of eligible parts. -/
theorem parts_card_le {α : Type*} [DecidableEq α] (S : Finset α) (B : α → ℝ)
    (hB : ∀ x, 0 ≤ B x) (parts elig : Finset (Finset α)) (hsub : ∀ P ∈ parts, P ⊆ S)
    (hdisj : (parts : Set (Finset α)).PairwiseDisjoint id) {θ : ℝ} (hθ : 0 < θ)
    (hheavy : ∀ P ∈ parts, P ∉ elig → θ < ∑ x ∈ P, B x) :
    (parts.card : ℝ) ≤ (∑ x ∈ S, B x) / θ + (parts ∩ elig).card := by
  have hcard : (parts \ elig).card + (parts ∩ elig).card = parts.card :=
    Finset.card_sdiff_add_card_inter parts elig
  have hdisj' : (↑(parts \ elig) : Set (Finset α)).PairwiseDisjoint id :=
    hdisj.subset (by intro P hP; exact (Finset.mem_sdiff.1 hP).1)
  have hsum : ∑ P ∈ parts \ elig, ∑ x ∈ P, B x ≤ ∑ x ∈ S, B x := by
    have hU := Finset.sum_biUnion (f := B) hdisj'
    simp only [id] at hU
    rw [← hU]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hB x)
    intro x hx
    obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hx
    exact hsub P (Finset.mem_sdiff.1 hP).1 hxP
  have hheavy_sum : θ * ((parts \ elig).card : ℝ) ≤ ∑ x ∈ S, B x := by
    calc θ * ((parts \ elig).card : ℝ) = ∑ _P ∈ parts \ elig, θ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ P ∈ parts \ elig, ∑ x ∈ P, B x :=
          Finset.sum_le_sum fun P hP =>
            (hheavy P (Finset.mem_sdiff.1 hP).1 (Finset.mem_sdiff.1 hP).2).le
      _ ≤ ∑ x ∈ S, B x := hsum
  have hdiv : ((parts \ elig).card : ℝ) ≤ (∑ x ∈ S, B x) / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have hcard' : (parts.card : ℝ) = ((parts \ elig).card : ℝ) + ((parts ∩ elig).card : ℝ) := by
    rw [← hcard]
    push_cast
    ring
  rw [hcard']
  linarith

/-- Second line of (29.8): from `m_h ≤ B / θ_h + q_h` and `T_{h+1} ≤ θ₂ T_h k_h` on
levels with `q_h ≠ 0`, `Σ m_h T_{h+1} ≤ B Σ T_{h+1} / θ_h + θ₂ Σ q_h T_h k_h`. -/
theorem levelSum_le (r : ℕ) (m q θ T Tk : ℕ → ℝ) (B θ₂ : ℝ) (hB : 0 ≤ B)
    (hθ : ∀ h, 0 < θ h) (hT : ∀ h, 0 ≤ T h) (hq : ∀ h, 0 ≤ q h)
    (hm : ∀ h ∈ Finset.Ico 1 r, m h ≤ B / θ h + q h)
    (h₂ : ∀ h ∈ Finset.Ico 1 r, q h ≠ 0 → T (h + 1) ≤ θ₂ * Tk h) :
    ∑ h ∈ Finset.Ico 1 r, m h * T (h + 1) ≤
      B * (∑ h ∈ Finset.Ico 1 r, T (h + 1) / θ h) + θ₂ * ∑ h ∈ Finset.Ico 1 r, q h * Tk h := by
  have hterm : ∀ h ∈ Finset.Ico 1 r,
      m h * T (h + 1) ≤ B * (T (h + 1) / θ h) + θ₂ * (q h * Tk h) := by
    intro h hh
    have h1 : m h * T (h + 1) ≤ (B / θ h + q h) * T (h + 1) :=
      mul_le_mul_of_nonneg_right (hm h hh) (hT _)
    have h2 : q h * T (h + 1) ≤ θ₂ * (q h * Tk h) := by
      by_cases hq0 : q h = 0
      · simp [hq0]
      · have := mul_le_mul_of_nonneg_left (h₂ h hh hq0) (hq h)
        linarith
    have h3 : (B / θ h + q h) * T (h + 1) = B * (T (h + 1) / θ h) + q h * T (h + 1) := by
      ring
    linarith
  calc ∑ h ∈ Finset.Ico 1 r, m h * T (h + 1)
      ≤ ∑ h ∈ Finset.Ico 1 r, (B * (T (h + 1) / θ h) + θ₂ * (q h * Tk h)) :=
        Finset.sum_le_sum hterm
    _ = B * (∑ h ∈ Finset.Ico 1 r, T (h + 1) / θ h) +
          θ₂ * ∑ h ∈ Finset.Ico 1 r, q h * Tk h := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end Anderson2D.Forest
