module

public import Anderson2D.Inner.Graphs
public import Anderson2D.Inner.Scale

/-!
# The pruning of an incoming component

The pruning recursion of §33.4 and §34.3, and the last rows of (33.7) [low:I:5].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D
open Anderson2D.Sharp Anderson2D.Forest
open Anderson2D.Free

noncomputable section

namespace Anderson2D.Inner

section Graphs

variable {α : Type*} [Fintype α] (D : GraphData α)

/-- The geometric premise of the pruning recursion on `S`: at an ordinary level `2 ≤ j ≤ J` two
vertices of `S` joined in `S` by a path of ordinary edges are joined by a static edge. -/
def GeoOn (S : Finset α) : Prop :=
  ∀ j, 2 ≤ j → j ≤ D.J → ∀ x y : (S : Set α), x ≠ y →
    ((D.Ga j).induce (S : Set α)).Reachable x y → (D.Gs j).Adj x y

/-! ### Parts of a set -/

omit [Fintype α] in
open Classical in
/-- The components of `G` on `X` cover `X`. -/
private theorem prune_biUnion (G : SimpleGraph α) (X : Finset α) : (comps G X).biUnion id = X := by
  refine Finset.Subset.antisymm
    (Finset.biUnion_subset.2 fun P hP => graphs_subset hP) fun x hx => ?_
  exact Finset.mem_biUnion.2 ⟨compOf G X x, graphs_mem_comps.2 ⟨x, hx, rfl⟩, graphs_self_mem G hx⟩

omit [Fintype α] in
/-- Distinct components are disjoint. -/
private theorem prune_disjoint {G : SimpleGraph α} {X : Finset α} {F : Finset (Finset α)}
    (hF : F ⊆ comps G X) : (F : Set (Finset α)).PairwiseDisjoint id := by
  intro P hP Q hQ hne
  refine Finset.disjoint_left.2 fun x hxP hxQ => hne ?_
  exact (graphs_eq_compOf (hF hP) hxP).symm.trans (graphs_eq_compOf (hF hQ) hxQ)

omit [Fintype α] in
/-- Components that each weigh at least `c` number at most `B(X)/c`. -/
private theorem prune_card_mul_le {G : SimpleGraph α} {X : Finset α} {B : α → ℝ}
    (hB : ∀ x, 0 ≤ B x) {F : Finset (Finset α)} (hF : F ⊆ comps G X) {c : ℝ}
    (hc : ∀ P ∈ F, c ≤ ∑ x ∈ P, B x) : (F.card : ℝ) * c ≤ ∑ x ∈ X, B x := by
  classical
  have hsub : F.biUnion id ⊆ X := Finset.biUnion_subset.2 fun P hP => graphs_subset (hF hP)
  calc (F.card : ℝ) * c = ∑ _P ∈ F, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ P ∈ F, ∑ x ∈ P, B x := Finset.sum_le_sum hc
    _ = ∑ x ∈ F.biUnion id, B x := (Finset.sum_biUnion (prune_disjoint hF)).symm
    _ ≤ ∑ x ∈ X, B x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hB x

/-! ### The static selection -/

/-- The static selections of §29.1 decrease with the level. -/
private theorem prune_sel_anti {G : ℕ → SimpleGraph α} {B : α → ℝ} {θ : ℕ → ℝ} :
    Antitone (staticSel G B θ) :=
  antitone_nat_of_succ_le fun _ _ h => by
    classical
    exact (Finset.mem_filter.1 h).1

/-- The first static selection is the set of active vertices. -/
private theorem prune_sel_zero {G : ℕ → SimpleGraph α} {B : α → ℝ} {θ : ℕ → ℝ} {x : α} :
    x ∈ staticSel G B θ 0 ↔ 0 < B x := by
  classical
  simp [staticSel]

/-- A marked vertex stays outstanding through the ordinary levels. -/
private theorem prune_marked_out (fail : ℕ → Finset α → Prop) {y : α} (hy : y ∈ D.marked) {j : ℕ}
    (hj : j ≤ D.J) : y ∈ D.out fail j := by
  induction j with
  | zero =>
    exact (D.graphs_mem_out_zero fail).2 (prune_sel_zero.1 (prune_sel_anti (Nat.zero_le _) hy))
  | succ j ih =>
    have h := ih (by omega)
    exact (D.graphs_mem_out_succ fail j).2
      ⟨h, Or.inl fun hl => hl.1 hj y (graphs_self_mem _ h) hy⟩

/-- Persistence: two vertices of one static component at an ordinary level are both marked or both
unmarked. -/
private theorem prune_marked_iff (hs : ∀ j, 1 ≤ j → D.Gs j ≤ D.Gs (j + 1)) {k : ℕ}
    (hk : k + 1 ≤ D.J) {x y : α}
    (h : y ∈ compOf (D.Gs (k + 1)) (staticSel D.Gs D.B (fun j => D.δ * D.U j) k) x) :
    x ∈ D.marked ↔ y ∈ D.marked := by
  obtain ⟨hx, hy, hr⟩ := graphs_mem_compOf.1 h
  exact staticSel_mem_iff D.Gs hs D.B _ k hx hy hr D.J hk

/-- Under `GeoOn`, two vertices of `S` and of the static selection joined by ordinary edges inside
`S` lie in one static component. -/
private theorem prune_static (h1 : D.Gs 1 = D.Ga 1) {S : Finset α} (hgeo : GeoOn D S)
    (hS : ∀ x ∈ S, 0 < D.B x) {k : ℕ} (hk : k + 1 ≤ D.J) {x y : α}
    (h : y ∈ compOf (D.Ga (k + 1)) S x)
    (hx : x ∈ staticSel D.Gs D.B (fun j => D.δ * D.U j) k)
    (hy : y ∈ staticSel D.Gs D.B (fun j => D.δ * D.U j) k) :
    y ∈ compOf (D.Gs (k + 1)) (staticSel D.Gs D.B (fun j => D.δ * D.U j) k) x := by
  cases k with
  | zero => exact graphs_compOf_mono h1.ge (fun z hz => prune_sel_zero.2 (hS z hz)) x h
  | succ k =>
    obtain ⟨hxS, hyS, hr⟩ := graphs_mem_compOf.1 h
    rcases eq_or_ne x y with rfl | hne
    · exact graphs_self_mem _ hx
    · have hadj := hgeo (k + 2) (by omega) hk ⟨x, hxS⟩ ⟨y, hyS⟩ (by simpa using hne) hr
      exact graphs_mem_compOf.2 ⟨hx, hy, SimpleGraph.Adj.reachable
        (show ((D.Gs (k + 1 + 1)).induce _).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)⟩

/-- If the ordinary component of `x` in `S` has no marked vertex, it contains the component of `x`
in the actual graph. -/
private theorem prune_act_sub {j : ℕ} {S : Finset α} {x : α} (hx : x ∈ S)
    (h : ∀ y ∈ compOf (D.Ga j) S x, y ∉ D.marked) :
    compOf (D.act j) S x ⊆ compOf (D.Ga j) S x := by
  intro y hy
  obtain ⟨hxS, hyS, hr⟩ := graphs_mem_compOf.1 hy
  have hwalk : ∀ b : (S : Set α),
      Relation.ReflTransGen ((D.act j).induce (S : Set α)).Adj ⟨x, hxS⟩ b →
        (b : α) ∈ compOf (D.Ga j) S x := by
    intro b hb
    induction hb with
    | refl => exact graphs_self_mem _ hx
    | @tail b c _ hadj ih =>
      have hadj' : (D.act j).Adj b c := hadj
      rcases hadj' with h' | ⟨_, hb', _⟩
      · rw [← graphs_compOf_eq ih,
          ← graphs_compOf_adj (graphs_compOf_subset _ _ _ ih) c.property h']
        exact graphs_self_mem _ c.property
      · exact absurd hb' (h b ih)
  exact hwalk ⟨y, hyS⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hr)

open Classical in
/-- A part of `S` with a vertex `x` removed by the static selection has no marked vertex, and its
vertices selected before that level weigh at most `δ U`. -/
private theorem prune_lost (h1 : D.Gs 1 = D.Ga 1) (hs : ∀ j, 1 ≤ j → D.Gs j ≤ D.Gs (j + 1))
    {S : Finset α} (hgeo : GeoOn D S) (hS : ∀ x ∈ S, 0 < D.B x) (hB : ∀ x, 0 ≤ D.B x) {k : ℕ}
    (hk : k + 1 ≤ D.J) {x : α} (hxS : x ∈ S)
    (hx : x ∈ staticSel D.Gs D.B (fun j => D.δ * D.U j) k)
    (hx' : x ∉ staticSel D.Gs D.B (fun j => D.δ * D.U j) (k + 1)) :
    (∀ y ∈ compOf (D.act (k + 1)) S x, y ∉ D.marked) ∧
      ∑ y ∈ compOf (D.act (k + 1)) S x with y ∈ staticSel D.Gs D.B (fun j => D.δ * D.U j) k,
        D.B y ≤ D.δ * D.U (k + 1) := by
  have hxm : x ∉ D.marked := fun h => hx' (prune_sel_anti hk h)
  have hQ : ∀ w ∈ compOf (D.Ga (k + 1)) S x, w ∉ D.marked := by
    intro w hw hwm
    have hwX := prune_sel_anti (show k ≤ D.J by omega) hwm
    exact hxm ((prune_marked_iff D hs hk
      (prune_static D h1 hgeo hS hk hw hx hwX)).2 hwm)
  have hPQ := prune_act_sub D hxS hQ
  refine ⟨fun y hy => hQ y (hPQ hy), ?_⟩
  have hsub : (compOf (D.act (k + 1)) S x).filter
      (fun y => y ∈ staticSel D.Gs D.B (fun j => D.δ * D.U j) k) ⊆
        compOf (D.Gs (k + 1)) (staticSel D.Gs D.B (fun j => D.δ * D.U j) k) x := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact prune_static D h1 hgeo hS hk (hPQ hy.1) hx hy.2
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hB y).trans ?_
  by_contra hcon
  rw [not_le, ← graphs_compWeight_eq] at hcon
  exact hx' (Finset.mem_filter.2 ⟨hx, hcon⟩)

/-- At an ordinary level a part of a surviving set that is not light weighs at least `δ U`. -/
private theorem prune_heavy (hB : ∀ x, 0 ≤ D.B x)
    (hmono : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (hs : ∀ j, 1 ≤ j → D.Gs j ≤ D.Gs (j + 1)) (hδ1 : D.δ < 1) (fail : ℕ → Finset α → Prop)
    {k m : ℕ} (hkm : k < m) (hk : k + 1 ≤ D.J) (hU : 0 < D.U (k + 1)) {S : Finset α}
    (hS : S ∈ comps (D.act (m + 1)) (D.out fail m)) {P : Finset α}
    (hP : P ∈ comps (D.act (k + 1)) S) (hl : ¬ D.Light (k + 1) P) :
    D.δ * D.U (k + 1) ≤ D.wt P := by
  by_cases h : ∀ x ∈ P, x ∉ D.marked
  · have hw : D.U (k + 1) < D.wt P := not_le.1 fun hle => hl ⟨fun _ => h, hle⟩
    exact (mul_le_of_le_one_left hU.le hδ1.le).trans hw.le
  push Not at h
  obtain ⟨x, hxP, hxm⟩ := h
  have hxS := graphs_subset hP hxP
  have hX := prune_sel_anti hk hxm
  classical
  obtain ⟨hx, hw⟩ := Finset.mem_filter.1 hX
  rw [graphs_compWeight_eq] at hw
  have hxout := prune_marked_out D fail hxm (show k ≤ D.J by omega)
  have hQ : compOf (D.Gs (k + 1)) (staticSel D.Gs D.B (fun j => D.δ * D.U j) k) x ⊆
      compOf (D.act (k + 1)) (D.out fail k) x := by
    intro y hy
    obtain ⟨hxX, hyX, hr⟩ := graphs_mem_compOf.1 hy
    have hwalk : ∀ b : (staticSel D.Gs D.B (fun j => D.δ * D.U j) k : Set α),
        Relation.ReflTransGen ((D.Gs (k + 1)).induce
          (staticSel D.Gs D.B (fun j => D.δ * D.U j) k : Set α)).Adj ⟨x, hxX⟩ b →
          (b : α) ∈ D.marked ∧ (b : α) ∈ compOf (D.act (k + 1)) (D.out fail k) x := by
      intro b hb
      induction hb with
      | refl => exact ⟨hxm, graphs_self_mem _ hxout⟩
      | @tail b c hb hadj ih =>
        have hcm : (c : α) ∈ D.marked :=
          (prune_marked_iff D hs hk (graphs_mem_compOf.2 ⟨hxX, c.property,
            (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hb.tail hadj)⟩)).1 hxm
        have hcout := prune_marked_out D fail hcm (show k ≤ D.J by omega)
        have hact : (D.act (k + 1)).Adj b c := Or.inr ⟨hadj, ih.1, hcm⟩
        refine ⟨hcm, ?_⟩
        rw [← graphs_compOf_eq ih.2,
          ← graphs_compOf_adj (graphs_compOf_subset _ _ _ ih.2) hcout hact]
        exact graphs_self_mem _ hcout
    exact (hwalk ⟨y, hyX⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hr)).2
  rw [← D.graphs_part_eq hmono fail hkm hS hxS, graphs_eq_compOf hP hxP] at hQ
  exact hw.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hQ fun y _ _ => hB y)

open Classical in
/-- The pruning recursion for §§33 and 34. A cost is zero or greater than `Hact`; the ratio `U_j
≤ μT_jk_j` is asked only where `U_j > Hact`; the parts of a surviving set are counted at the
ordinary and at the diagonal levels. -/
theorem inner_prune (hB : ∀ x, 0 ≤ D.B x) (Hact : ℝ) (hH : 0 ≤ Hact)
    (hact : ∀ x, D.B x = 0 ∨ Hact < D.B x) (hδ : 0 < D.δ ∧ D.δ < 1) (hJ : D.J ≤ D.Jt)
    (hU : ∀ j, 1 ≤ j → j ≤ D.Jt → 0 < D.U j) (hmono : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (hs : ∀ j, 1 ≤ j → D.Gs j ≤ D.Gs (j + 1)) (h1 : D.Gs 1 = D.Ga 1)
    (fail : ℕ → Finset α → Prop) (Tk : ℕ → ℝ) (hTk : ∀ j, 1 ≤ j → j ≤ D.J → 0 < Tk j) (μ : ℝ)
    (hμ : ∀ j, 1 ≤ j → j ≤ D.J → Hact < D.U j → D.U j ≤ μ * Tk j) :
    ∀ r, D.J < r → r ≤ D.Jt + 1 →
      (∀ i, D.J < i → i < r → ∀ P, D.Elig fail i P → ¬ fail i P) →
    ∀ S ∈ comps (D.act r) (D.out fail (r - 1)), GeoOn D S →
      ∑ x ∈ S with x ∉ D.marked, D.B x ≤
        (1 - D.δ)⁻¹ ^ D.J * (μ * D.cost Tk (D.J + 1) S) ∧
      (∀ j, 1 ≤ j → j ≤ D.J → ((comps (D.act j) S).card : ℝ) ≤
        D.wt S / (D.δ * D.U j) + D.cost Tk (D.J + 1) S / Tk j) ∧
      ∀ j, D.J < j → j < r → ((comps (D.act j) S).card : ℝ) ≤ D.wt S / D.U j := by
  have _ := hH
  intro r hJr hrJt hfail S hS hgeo
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hS' := hS
  rw [Nat.add_sub_cancel] at hS
  have hSB : ∀ x ∈ S, 0 < D.B x := fun x hx =>
    (D.graphs_mem_out_zero fail).1 (D.graphs_out_anti fail (Nat.zero_le m) (graphs_subset hS hx))
  have hcost : D.cost Tk (D.J + 1) S = ∑ j ∈ Finset.Icc 1 D.J, (D.light j S : ℝ) * Tk j := by
    unfold GraphData.cost
    rw [min_self, Finset.Ico_add_one_right_eq_Icc]
  refine ⟨?_, fun j hj hjJ => ?_, fun j hJj hjr => ?_⟩
  · -- the unmarked weight: `E_h = B(S ∖ X_h)` with `X_h` the static selection
    let X : ℕ → Finset α := staticSel D.Gs D.B (fun j => D.δ * D.U j)
    let E : ℕ → ℝ := fun h => ∑ x ∈ S with x ∉ X (min h D.J), D.B x
    let a : ℕ → ℝ := fun h => if h ∈ Finset.Icc 1 D.J then (D.light h S : ℝ) * D.U h else 0
    have ha0 : ∀ h, 0 ≤ a h := by
      intro h
      simp only [a]
      split_ifs with hh
      · rw [Finset.mem_Icc] at hh
        exact mul_nonneg (Nat.cast_nonneg _) (hU h hh.1 (hh.2.trans hJ)).le
      · exact le_rfl
    have hE0 : E 0 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_filter, Nat.zero_min] at hx
      exact absurd (prune_sel_zero.2 (hSB x hx.1)) hx.2
    have hc : 1 ≤ (1 - D.δ)⁻¹ :=
      (one_le_inv₀ (by linarith [hδ.2])).2 (by linarith [hδ.1])
    have hrec : ∀ h, E (h + 1) ≤ (1 - D.δ)⁻¹ * E h + a (h + 1) := by
      intro h
      by_cases hk : h + 1 ≤ D.J
      · have hstep := prune_step S D.B hB (comps (D.act (h + 1)) S)
          ((comps (D.act (h + 1)) S).filter fun P => D.Light (h + 1) P) (prune_biUnion _ _)
          (prune_disjoint (Finset.Subset.refl _)) (X h) (X (h + 1))
          (prune_sel_anti (Nat.le_succ h)) (U := D.U (h + 1)) hδ.1.le hδ.2 (by
            intro P hP hel
            have hl : ¬ D.Light (h + 1) P := fun hl => hel (Finset.mem_filter.2 ⟨hP, hl⟩)
            by_cases hkeep : ∀ x ∈ P, x ∈ X h → x ∈ X (h + 1)
            · exact Or.inl hkeep
            push Not at hkeep
            obtain ⟨x, hxP, hxX, hxX'⟩ := hkeep
            obtain ⟨hnm, hle⟩ := prune_lost D h1 hs hgeo hSB hB hk (graphs_subset hP hxP) hxX hxX'
            rw [graphs_eq_compOf hP hxP] at hnm hle
            exact Or.inr ⟨not_le.1 fun hw => hl ⟨fun _ => hnm, hw⟩, hle⟩)
          (fun P _ hel => (Finset.mem_filter.1 hel).2.2)
        rw [Finset.inter_eq_right.2 (Finset.filter_subset _ _)] at hstep
        have ha : a (h + 1) = (D.light (h + 1) S : ℝ) * D.U (h + 1) :=
          ite_eq_left (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 h, hk⟩)
        have hE1 : E (h + 1) = ∑ x ∈ S with x ∉ X (h + 1), D.B x := by
          simp only [E, min_eq_left hk]
        have hE2 : E h = ∑ x ∈ S with x ∉ X h, D.B x := by
          simp only [E, min_eq_left (show h ≤ D.J by omega)]
        rw [ha, hE1, hE2]
        exact hstep
      · have ha : a (h + 1) = 0 := ite_eq_right fun hh => hk (Finset.mem_Icc.1 hh).2
        have hE : E (h + 1) = E h := by
          simp only [E, min_eq_right (show D.J ≤ h + 1 by omega),
            min_eq_right (show D.J ≤ h by omega)]
        rw [ha, hE, add_zero]
        exact le_mul_of_one_le_left (Finset.sum_nonneg fun x _ => hB x) hc
    have hit := prune_iterate hδ.1.le hδ.2 E a hE0 ha0 hrec D.J
    have hEJ : E D.J = ∑ x ∈ S with x ∉ D.marked, D.B x := by
      simp only [E, min_self]
      rfl
    have hsum : ∑ h ∈ Finset.Icc 1 D.J, a h ≤ μ * D.cost Tk (D.J + 1) S := by
      rw [hcost, Finset.sum_congr rfl fun h hh => show a h = _ from ite_eq_left hh]
      refine sum_qU_le D.J _ D.U Tk μ (fun h => Nat.cast_nonneg _) fun h hh hq => ?_
      rw [Finset.mem_Icc] at hh
      refine hμ h hh.1 hh.2 ?_
      -- a light part has a vertex of cost greater than `Hact`
      have hz : D.light h S ≠ 0 := by exact_mod_cast hq
      obtain ⟨P, hP⟩ := Finset.card_ne_zero.1 hz
      rw [Finset.mem_filter] at hP
      obtain ⟨x, hx⟩ := graphs_nonempty hP.1
      have hBx := hSB x (graphs_subset hP.1 hx)
      calc Hact < D.B x := (hact x).resolve_left hBx.ne'
        _ ≤ D.wt P := Finset.single_le_sum (fun y _ => hB y) hx
        _ ≤ D.U h := hP.2.2
    rw [← hEJ]
    exact hit.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg (zero_le_one.trans hc) _))
  · -- the parts at an ordinary level: light ones are charged, the others are heavy
    have hUj := hU j hj (hjJ.trans hJ)
    have hTj := hTk j hj hjJ
    have hlight : (D.light j S : ℝ) ≤ D.cost Tk (D.J + 1) S / Tk j := by
      rw [le_div_iff₀ hTj, hcost]
      refine Finset.single_le_sum (f := fun i => (D.light i S : ℝ) * Tk i) (fun i hi => ?_)
        (Finset.mem_Icc.2 ⟨hj, hjJ⟩)
      rw [Finset.mem_Icc] at hi
      exact mul_nonneg (Nat.cast_nonneg _) (hTk i hi.1 hi.2).le
    have hheavy : (((comps (D.act j) S).filter fun P => ¬ D.Light j P).card : ℝ) ≤
        D.wt S / (D.δ * D.U j) := by
      rw [le_div_iff₀ (mul_pos hδ.1 hUj)]
      refine prune_card_mul_le hB (Finset.filter_subset _ _) fun P hP => ?_
      rw [Finset.mem_filter] at hP
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact prune_heavy D hB hmono hs hδ.2 fail (show k < m by omega) hjJ hUj hS hP.1 hP.2
    have hsplit := Finset.card_filter_add_card_filter_not (s := comps (D.act j) S)
      (fun P => D.Light j P)
    have hcard : ((comps (D.act j) S).card : ℝ) = (D.light j S : ℝ) +
        (((comps (D.act j) S).filter fun P => ¬ D.Light j P).card : ℝ) := by
      unfold GraphData.light
      exact_mod_cast hsplit.symm
    linarith
  · -- the parts at a diagonal level: none is light
    have hjJt : j ≤ D.Jt := by omega
    have hUj := hU j (by omega) hjJt
    rw [le_div_iff₀ hUj]
    refine prune_card_mul_le hB (Finset.Subset.refl _) fun P hP => ?_
    have h2 := (inner_graphs D hmono fail).2.1 (m + 1) (by omega) hrJt S hS' j (by omega) hjr
    by_contra hlt
    have hl : D.Light j P := ⟨fun h => absurd h (by omega), (not_le.1 hlt).le⟩
    obtain ⟨hel, hf⟩ := h2.2 P hP hl
    exact hfail j hJj hjr P hel hf

end Graphs

/-! ### The last rows of (33.7) -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem prune_dPow_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `D^x > 0` for `M > 0`. -/
private theorem prune_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x := by
  rw [prune_dPow_eq hM.le]
  exact Real.rpow_pos_of_pos hM _

/-- `D^x D^y = D^{x+y}` for `M > 0`. -/
private theorem prune_dPow_add {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * dPow M y = dPow M (x + y) := by
  rw [prune_dPow_eq hM.le, prune_dPow_eq hM.le, prune_dPow_eq hM.le, ← Real.rpow_add hM]
  congr 1
  ring

/-- `D^x ≥ 1` for `x ≥ 0` and `M ≥ 1`. -/
private theorem prune_one_le_dPow {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ dPow M x := by
  rw [prune_dPow_eq (by linarith)]
  exact Real.one_le_rpow hM (by positivity)

/-- Every constant multiple of `log M` is eventually at most `D^x`, for `x > 0`. -/
private theorem prune_log_le (K : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ M in atTop, K * Real.log M ≤ dPow M x := by
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop (show 0 < x / 10000 by positivity)).bound
    (one_div_pos.2 hK), eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg h1
  have hpow : 0 ≤ M ^ (x / 10000) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hΛ, Real.norm_of_nonneg hpow, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_left (le_abs_self K) hΛ
  rw [prune_dPow_eq (by linarith)]
  nlinarith

/-- `x/2 ≤ ⌊x⌋` for `x ≥ 1`. -/
private theorem prune_half_le_floor {x : ℝ} (h : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff x).2 h
  linarith

/-- the parameters of (33.2) [low:I:2] turn `B(S) + F ≤ C p` into the last three rows of (33.7)
[low:I:5]. -/
theorem inner_prune_rows {ε C₁ Rs C : ℝ} (hε : 0 < ε) (hC₁ : 1 < C₁) (hRs : 1 < Rs) (hC : 1 ≤ C) :
    ∀ᶠ M in atTop, ∀ K p : ℝ, CenRange C M K p →
      let Tk : ℕ → ℝ := fun j => levelTime C₁ Rs M j * listLen ε C₁ Rs M j
      let U := cenU ε C₁ Rs M
      let δ := (Real.log M)⁻¹ ^ 2
      ∃ μ : ℝ, (∀ j, 1 ≤ j → j ≤ cenJ C₁ Rs M → 0 < Tk j ∧ U j ≤ μ * Tk j) ∧
        (1 - δ)⁻¹ ^ cenJ C₁ Rs M * (μ * (C * p)) ≤ M * dPow M (-(35 / 100000)) ∧
        (∀ j, 1 ≤ j → j ≤ cenJ C₁ Rs M → C * p / (δ * U j) + C * p / Tk j ≤
          M * dPow M (-(74 / 100000)) / levelTime C₁ Rs M j) ∧
        C * p / (δ * U (cenJ C₁ Rs M)) + C * p / Tk (cenJ C₁ Rs M) ≤ dPow M (73 / 1000000) := by
  have hC₀ : 0 < C₁ := by linarith
  have hC0 : 0 < C := by linarith
  have hlogR : 0 < Real.log Rs := Real.log_pos hRs
  filter_upwards [eventually_gt_atTop (1 : ℝ), cen_schedule_eventually hε hC₀ hRs,
    Real.tendsto_log_atTop.eventually_ge_atTop
      (1 + 2 * (1 + 1 / Real.log Rs) + 10 / ε + 80 * C ^ 2 / ε),
    prune_log_le (2 * C ^ 2) (x := 25 / 100000) (by norm_num),
    prune_log_le (80 * C ^ 2 / ε) (x := 1 / 100000) (by norm_num),
    prune_log_le (80 * C ^ 2 / ε) (x := 3 / 1000000) (by norm_num),
    prune_log_le C₁ (x := 1) one_pos] with M hM1 hsch hbig h25 h1 h3 hC1 K p hr
  intro Tk U δ
  obtain ⟨-, hJle, -, hTlow, -, hkJ, -, hUJ, -, -⟩ := hsch
  obtain ⟨-, -, -, hp1, hp⟩ := hr
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < 1 / Real.log Rs := one_div_pos.2 hlogR
  have h10 : 0 < 10 / ε := by positivity
  have h80 : 0 < 80 * C ^ 2 / ε := by positivity
  have hΛ1 : 1 ≤ Real.log M := by linarith
  have hΛ2 : 2 * (1 + 1 / Real.log Rs) ≤ Real.log M := by linarith
  have hΛ10 : 10 / ε ≤ Real.log M := by linarith
  have hΛ80 : 80 * C ^ 2 / ε ≤ Real.log M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hd : ∀ x, 0 < dPow M x := prune_dPow_pos hM0
  have hd1 : ∀ x, 0 ≤ x → 1 ≤ dPow M x := fun x hx => prune_one_le_dPow hM1.le hx
  have hdadd := prune_dPow_add hM0
  have hTC : ∀ j, C₁ * Real.log M ≤ levelTime C₁ Rs M j := fun j =>
    le_mul_of_one_le_right (mul_pos hC₀ hΛ0).le (one_le_pow₀ hRs.le)
  have hT : ∀ j, Real.log M ≤ levelTime C₁ Rs M j := fun j =>
    (le_mul_of_one_le_left hΛ0.le hC₁.le).trans (hTC j)
  have hT0 : ∀ j, 0 < levelTime C₁ Rs M j := fun j => hΛ0.trans_le (hT j)
  -- `k_j ≥ ε T_j D^{.00135}/40`
  have hk : ∀ j, ε * levelTime C₁ Rs M j * dPow M (135 / 100000) / 40 ≤
      (listLen ε C₁ Rs M j : ℝ) := by
    intro j
    have hx : 1 ≤ ε * levelTime C₁ Rs M j / 10 := by
      rw [le_div_iff₀ (by norm_num)]
      have := (div_le_iff₀ hε).1 (hΛ10.trans (hT j))
      linarith
    have hfx := prune_half_le_floor hx
    have hfy := prune_half_le_floor (hd1 (135 / 100000) (by norm_num))
    unfold listLen listCount listBlock
    push_cast
    calc ε * levelTime C₁ Rs M j * dPow M (135 / 100000) / 40
        = (ε * levelTime C₁ Rs M j / 10 / 2) * (dPow M (135 / 100000) / 2) := by ring
      _ ≤ _ := mul_le_mul hfx hfy (div_nonneg (hd _).le zero_le_two) (Nat.cast_nonneg _)
  have hk0 : ∀ j, (0 : ℝ) < listLen ε C₁ Rs M j := fun j =>
    lt_of_lt_of_le (div_pos (mul_pos (mul_pos hε (hT0 j)) (hd _)) (by norm_num)) (hk j)
  have hCp : C * p ≤ C ^ 2 * M / Real.log M :=
    calc C * p ≤ C * (C * (M / Real.log M)) := mul_le_mul_of_nonneg_left hp hC0.le
      _ = C ^ 2 * M / Real.log M := by ring
  have hCp0 : 0 ≤ C * p := mul_nonneg hC0.le (zero_le_one.trans hp1)
  have hδ0 : 0 < δ := pow_pos (inv_pos.2 hΛ0) 2
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 hΛ0.le) (inv_le_one_of_one_le₀ hΛ1)
  let μ : ℝ := dPow M (-(6 / 10000)) / (C₁ * Real.log M)
  have hμ0 : 0 < μ := div_pos (hd _) (mul_pos hC₀ hΛ0)
  refine ⟨μ, fun j _ _ => ⟨mul_pos (hT0 j) (hk0 j), ?_⟩, ?_, fun j _ _ => ?_, ?_⟩
  · -- `U_j ≤ μ T_j k_j`
    have hw : (if levelTime C₁ Rs M j ≤ M ^ (4 / 10 : ℝ) then dPow M (-(6 / 10000))
        else dPow M (-(6 / 100000))) ≤ μ * levelTime C₁ Rs M j := by
      rw [show μ * levelTime C₁ Rs M j =
          dPow M (-(6 / 10000)) * levelTime C₁ Rs M j / (C₁ * Real.log M) by
            simp only [μ]; ring, le_div_iff₀ (mul_pos hC₀ hΛ0)]
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hTC j) (hd _).le
      · have h4 : dPow M (1 + 54 / 100000) ≤ M ^ (4 / 10 : ℝ) := by
          rw [prune_dPow_eq hM0.le]
          exact Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)
        calc dPow M (-(6 / 100000)) * (C₁ * Real.log M)
            ≤ dPow M (-(6 / 100000)) * dPow M 1 := mul_le_mul_of_nonneg_left hC1 (hd _).le
          _ = dPow M (-(6 / 10000)) * dPow M (1 + 54 / 100000) := by
              rw [hdadd, hdadd]; norm_num
          _ ≤ dPow M (-(6 / 10000)) * levelTime C₁ Rs M j :=
              mul_le_mul_of_nonneg_left (h4.trans (not_le.1 h).le) (hd _).le
    calc U j ≤ (listLen ε C₁ Rs M j : ℝ) * (μ * levelTime C₁ Rs M j) :=
          mul_le_mul_of_nonneg_left hw (hk0 j).le
      _ = μ * Tk j := by simp only [Tk]; ring
  · -- the unmarked cost
    have hfac : (1 - δ)⁻¹ ^ cenJ C₁ Rs M ≤ 2 := by
      have hJΛ : (cenJ C₁ Rs M : ℝ) ≤ (1 + 1 / Real.log Rs) * Real.log M := by
        refine hJle.trans ?_
        rw [div_eq_mul_one_div]
        nlinarith
      have hJδ : (cenJ C₁ Rs M : ℝ) * δ ≤ 1 / 2 := by
        simp only [δ]
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hΛ0 2)]
        have := mul_le_mul_of_nonneg_right hΛ2 hΛ0.le
        nlinarith
      have hbern := one_add_mul_le_pow (a := -δ) (by linarith) (cenJ C₁ Rs M)
      rw [← sub_eq_add_neg] at hbern
      rw [inv_pow]
      refine inv_le_of_inv_le₀ two_pos (le_trans ?_ hbern)
      rw [mul_neg, ← sub_eq_add_neg, inv_eq_one_div]
      linarith
    have hμp : μ * (C * p) ≤ C ^ 2 * M * dPow M (-(6 / 10000)) :=
      calc μ * (C * p) ≤ μ * (C ^ 2 * M / Real.log M) := mul_le_mul_of_nonneg_left hCp hμ0.le
        _ = C ^ 2 * M * dPow M (-(6 / 10000)) / (C₁ * Real.log M ^ 2) := by
            simp only [μ]; field_simp
        _ ≤ C ^ 2 * M * dPow M (-(6 / 10000)) :=
            div_le_self (mul_nonneg (mul_nonneg (sq_nonneg C) hM0.le) (hd _).le)
              (one_le_mul_of_one_le_of_one_le hC₁.le (one_le_pow₀ hΛ1))
    have h2C : 2 * C ^ 2 ≤ dPow M (25 / 100000) :=
      (le_mul_of_one_le_right (mul_nonneg zero_le_two (sq_nonneg C)) hΛ1).trans h25
    calc (1 - δ)⁻¹ ^ cenJ C₁ Rs M * (μ * (C * p))
        ≤ 2 * (C ^ 2 * M * dPow M (-(6 / 10000))) :=
          mul_le_mul hfac hμp (mul_nonneg hμ0.le hCp0) zero_le_two
      _ = (2 * C ^ 2) * (M * dPow M (-(6 / 10000))) := by ring
      _ ≤ dPow M (25 / 100000) * (M * dPow M (-(6 / 10000))) :=
          mul_le_mul_of_nonneg_right h2C (mul_nonneg hM0.le (hd _).le)
      _ = M * (dPow M (25 / 100000) * dPow M (-(6 / 10000))) := by ring
      _ = M * dPow M (-(35 / 100000)) := by rw [hdadd]; norm_num
  · -- `m_j`
    have hw : dPow M (-(6 / 10000)) ≤ (if levelTime C₁ Rs M j ≤ M ^ (4 / 10 : ℝ)
        then dPow M (-(6 / 10000)) else dPow M (-(6 / 100000))) := by
      split_ifs with h
      · exact le_rfl
      · rw [prune_dPow_eq hM0.le, prune_dPow_eq hM0.le]
        exact Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)
    have hUj : ε * levelTime C₁ Rs M j * dPow M (75 / 100000) / 40 ≤ U j := by
      have h75 : dPow M (75 / 100000) = dPow M (135 / 100000) * dPow M (-(6 / 10000)) := by
        rw [hdadd]; norm_num
      calc ε * levelTime C₁ Rs M j * dPow M (75 / 100000) / 40
          = (ε * levelTime C₁ Rs M j * dPow M (135 / 100000) / 40) * dPow M (-(6 / 10000)) := by
            rw [h75]; ring
        _ ≤ U j := mul_le_mul (hk j) hw (hd _).le (hk0 j).le
    have hTj := hT0 j
    have hUj0 : 0 < U j :=
      lt_of_lt_of_le (div_pos (mul_pos (mul_pos hε hTj) (hd _)) (by norm_num)) hUj
    have hX : 0 ≤ M * dPow M (-(74 / 100000)) / levelTime C₁ Rs M j / 2 :=
      div_nonneg (div_nonneg (mul_nonneg hM0.le (hd _).le) hTj.le) zero_le_two
    have t1 : C * p / (δ * U j) ≤ M * dPow M (-(74 / 100000)) / levelTime C₁ Rs M j / 2 := by
      rw [div_le_iff₀ (mul_pos hδ0 hUj0)]
      have hbig1 : C ^ 2 * Real.log M ≤ ε * dPow M (1 / 100000) / 80 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h1
        linarith
      have h74 : dPow M (1 / 100000) = dPow M (-(74 / 100000)) * dPow M (75 / 100000) := by
        rw [hdadd]; norm_num
      calc C * p ≤ C ^ 2 * M / Real.log M := hCp
        _ = M * δ * (C ^ 2 * Real.log M) := by simp only [δ]; field_simp
        _ ≤ M * δ * (ε * dPow M (1 / 100000) / 80) :=
            mul_le_mul_of_nonneg_left hbig1 (mul_nonneg hM0.le hδ0.le)
        _ = M * dPow M (-(74 / 100000)) / levelTime C₁ Rs M j / 2 *
              (δ * (ε * levelTime C₁ Rs M j * dPow M (75 / 100000) / 40)) := by
            rw [h74]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUj hδ0.le) hX
    have t2 : C * p / Tk j ≤ M * dPow M (-(74 / 100000)) / levelTime C₁ Rs M j / 2 := by
      rw [div_le_iff₀ (show 0 < Tk j from mul_pos hTj (hk0 j))]
      have h61 : dPow M (61 / 100000) = dPow M (-(74 / 100000)) * dPow M (135 / 100000) := by
        rw [hdadd]; norm_num
      have h1T : 1 ≤ levelTime C₁ Rs M j * dPow M (61 / 100000) :=
        one_le_mul_of_one_le_of_one_le (hΛ1.trans (hT j)) (hd1 _ (by norm_num))
      have hsmall : C ^ 2 / Real.log M ≤ ε / 80 := by
        rw [div_le_iff₀ hΛ0]
        rw [div_le_iff₀ hε] at hΛ80
        linarith
      calc C * p ≤ C ^ 2 * M / Real.log M := hCp
        _ = M * (C ^ 2 / Real.log M) := by ring
        _ ≤ M * (ε / 80 * (levelTime C₁ Rs M j * dPow M (61 / 100000))) :=
            mul_le_mul_of_nonneg_left
              (hsmall.trans (le_mul_of_one_le_right (div_nonneg hε.le (by norm_num)) h1T)) hM0.le
        _ = M * dPow M (-(74 / 100000)) / levelTime C₁ Rs M j / 2 *
              (levelTime C₁ Rs M j *
                (ε * levelTime C₁ Rs M j * dPow M (135 / 100000) / 40)) := by
            rw [h61]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk j) hTj.le) hX
    linarith
  · -- `m_J`
    have hTJ : M * dPow M (-(136 / 100000)) ≤ levelTime C₁ Rs M (cenJ C₁ Rs M) := by
      have hL : 0 < lastTime M := mul_pos hM0 (hd _)
      rw [le_div_iff₀ hL] at hTlow
      refine le_trans (le_of_eq ?_) hTlow
      unfold lastTime
      rw [mul_left_comm, hdadd]
      norm_num
    have hkJ0 := hk0 (cenJ C₁ Rs M)
    have hTJ0 := hT0 (cenJ C₁ Rs M)
    have hUval : U (cenJ C₁ Rs M) =
        (listLen ε C₁ Rs M (cenJ C₁ Rs M) : ℝ) * dPow M (-(6 / 100000)) := hUJ
    have hUlow : ε * M * dPow M (-(7 / 100000)) / 40 ≤ U (cenJ C₁ Rs M) := by
      have h7 : dPow M (-(7 / 100000)) = dPow M (-(1 / 100000)) * dPow M (-(6 / 100000)) := by
        rw [hdadd]; norm_num
      rw [hUval]
      calc ε * M * dPow M (-(7 / 100000)) / 40
          = (ε / 40 * M * dPow M (-(1 / 100000))) * dPow M (-(6 / 100000)) := by rw [h7]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hkJ (hd _).le
    have hUJ0 : 0 < U (cenJ C₁ Rs M) :=
      lt_of_lt_of_le (div_pos (mul_pos (mul_pos hε hM0) (hd _)) (by norm_num)) hUlow
    have hY : 0 ≤ dPow M (73 / 1000000) / 2 := div_nonneg (hd _).le zero_le_two
    have t1 : C * p / (δ * U (cenJ C₁ Rs M)) ≤ dPow M (73 / 1000000) / 2 := by
      rw [div_le_iff₀ (mul_pos hδ0 hUJ0)]
      have hbig3 : C ^ 2 * Real.log M ≤ ε * dPow M (3 / 1000000) / 80 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h3
        linarith
      have h73 : dPow M (3 / 1000000) = dPow M (73 / 1000000) * dPow M (-(7 / 100000)) := by
        rw [hdadd]; norm_num
      calc C * p ≤ C ^ 2 * M / Real.log M := hCp
        _ = M * δ * (C ^ 2 * Real.log M) := by simp only [δ]; field_simp
        _ ≤ M * δ * (ε * dPow M (3 / 1000000) / 80) :=
            mul_le_mul_of_nonneg_left hbig3 (mul_nonneg hM0.le hδ0.le)
        _ = dPow M (73 / 1000000) / 2 * (δ * (ε * M * dPow M (-(7 / 100000)) / 40)) := by
            rw [h73]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUlow hδ0.le) hY
    have t2 : C * p / Tk (cenJ C₁ Rs M) ≤ dPow M (73 / 1000000) / 2 := by
      rw [div_le_iff₀ (show 0 < Tk (cenJ C₁ Rs M) from mul_pos hTJ0 hkJ0)]
      have hsmall : C ^ 2 / Real.log M ≤ ε / 80 := by
        rw [div_le_iff₀ hΛ0]
        rw [div_le_iff₀ hε] at hΛ80
        linarith
      have hbig4 : 1 ≤ dPow M (73 / 1000000) *
          (M * dPow M (-(136 / 100000)) * dPow M (-(1 / 100000))) := by
        have hM4 : M = dPow M 10000 := by
          rw [prune_dPow_eq hM0.le]; norm_num
        conv_rhs => enter [2, 1, 1]; rw [hM4]
        rw [hdadd, hdadd, hdadd]
        exact hd1 _ (by norm_num)
      calc C * p ≤ C ^ 2 * M / Real.log M := hCp
        _ = M * (C ^ 2 / Real.log M) := by ring
        _ ≤ M * (ε / 80) := mul_le_mul_of_nonneg_left hsmall hM0.le
        _ ≤ M * (ε / 80) * (dPow M (73 / 1000000) *
              (M * dPow M (-(136 / 100000)) * dPow M (-(1 / 100000)))) :=
            le_mul_of_one_le_right (mul_nonneg hM0.le (div_nonneg hε.le (by norm_num))) hbig4
        _ = dPow M (73 / 1000000) / 2 * ((M * dPow M (-(136 / 100000))) *
              (ε / 40 * M * dPow M (-(1 / 100000)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul hTJ hkJ (mul_nonneg (mul_nonneg (div_nonneg hε.le (by norm_num))
              hM0.le) (hd _).le) hTJ0.le) hY
    linarith

end Anderson2D.Inner
