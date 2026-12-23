module

public import Anderson2D.Forest.Static

/-!
# The two graphs of the surviving components

Static and actual components, the outstanding set and the incoming components, §33.4 and §34.2.
-/

@[expose] public section

open Anderson2D Anderson2D.Forest

noncomputable section

namespace Anderson2D.Inner

section Graphs

variable {α : Type*} [Fintype α]

open Classical in
/-- The component of `x` in `G` restricted to `X`, as a set of vertices. -/
def compOf (G : SimpleGraph α) (X : Finset α) (x : α) : Finset α :=
  X.filter fun y => ∃ (hx : x ∈ X) (hy : y ∈ X),
    (G.induce (X : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩

open Classical in
/-- The components of `G` on `X`. -/
def comps (G : SimpleGraph α) (X : Finset α) : Finset (Finset α) := X.image (compOf G X)

/-- The warm data of the two graphs of §33.4: costs, static and actual edges at each level,
thresholds `U_j`, `δ`, the number of ordinary levels and the number of all levels. In §33 every
level is ordinary; in §34 the levels `J < j ≤ Jt` are the diagonal rounds before the last one. -/
structure GraphData (α : Type*) where
  /-- The costs. -/
  B : α → ℝ
  /-- The static edges. -/
  Gs : ℕ → SimpleGraph α
  /-- The actual edges. -/
  Ga : ℕ → SimpleGraph α
  /-- The thresholds `U_j`. -/
  U : ℕ → ℝ
  /-- The ratio of the static and the actual thresholds. -/
  δ : ℝ
  /-- The number of ordinary levels. -/
  J : ℕ
  /-- The number of all levels. -/
  Jt : ℕ := J

namespace GraphData

variable (D : GraphData α)

/-- The marked set `𝒞`: the static survivors after level `J`. -/
def marked : Finset α := staticSel D.Gs D.B (fun j => D.δ * D.U j) D.J

/-- The actual graph: the edges of level `j` and the static edges between marked vertices. -/
def act (j : ℕ) : SimpleGraph α where
  Adj x y := (D.Ga j).Adj x y ∨ ((D.Gs j).Adj x y ∧ x ∈ D.marked ∧ y ∈ D.marked)
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.1.ne rfl⟩

/-- The weight of a set. -/
def wt (P : Finset α) : ℝ := ∑ x ∈ P, D.B x

/-- A set is light at level `j`: of weight at most `U_j` and, at an ordinary level, unmarked. -/
def Light (j : ℕ) (P : Finset α) : Prop :=
  (j ≤ D.J → ∀ x ∈ P, x ∉ D.marked) ∧ D.wt P ≤ D.U j

open Classical in
/-- The outstanding set after level `j` for the failure pattern `fail`. -/
def out (fail : ℕ → Finset α → Prop) : ℕ → Finset α
  | 0 => Finset.univ.filter fun x => 0 < D.B x
  | j + 1 => (out fail j).filter fun x =>
      let P := compOf (D.act (j + 1)) (out fail j) x
      ¬ D.Light (j + 1) P ∨ fail (j + 1) P

/-- The components tested at level `j ≥ 1`. -/
def Elig (fail : ℕ → Finset α → Prop) (j : ℕ) (P : Finset α) : Prop :=
  P ∈ comps (D.act j) (D.out fail (j - 1)) ∧ D.Light j P

/-- The last components: the outstanding set joined at the edges of level `Jt + 1`. -/
def last (fail : ℕ → Finset α → Prop) : Finset (Finset α) :=
  comps (D.act (D.Jt + 1)) (D.out fail D.Jt)

open Classical in
/-- `z_j(S)`: the number of light parts of `S` at level `j`. -/
def light (j : ℕ) (S : Finset α) : ℕ := ((comps (D.act j) S).filter fun P => D.Light j P).card

/-- `F_r(S) = Σ z_j(S) T_j k_j` over the ordinary levels `j < r`. -/
def cost (Tk : ℕ → ℝ) (r : ℕ) (S : Finset α) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (min r (D.J + 1)), (D.light j S : ℝ) * Tk j

end GraphData

/-! ### Components of a restricted graph -/

omit [Fintype α] in
/-- `y` lies in the component of `x` iff both lie in `X` and are joined inside `X`. -/
theorem graphs_mem_compOf {G : SimpleGraph α} {X : Finset α} {x y : α} :
    y ∈ compOf G X x ↔ ∃ (hx : x ∈ X) (hy : y ∈ X),
      (G.induce (X : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp only [compOf, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

omit [Fintype α] in
/-- A component of `G` on `X` is a subset of `X`. -/
theorem graphs_compOf_subset (G : SimpleGraph α) (X : Finset α) (x : α) : compOf G X x ⊆ X :=
  fun _ h => (graphs_mem_compOf.1 h).2.1

omit [Fintype α] in
/-- A vertex of `X` lies in its own component. -/
theorem graphs_self_mem (G : SimpleGraph α) {X : Finset α} {x : α} (hx : x ∈ X) :
    x ∈ compOf G X x :=
  graphs_mem_compOf.2 ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

omit [Fintype α] in
/-- Two points of one component have the same component. -/
theorem graphs_compOf_eq {G : SimpleGraph α} {X : Finset α} {x y : α} (h : y ∈ compOf G X x) :
    compOf G X y = compOf G X x := by
  obtain ⟨hx, hy, hr⟩ := graphs_mem_compOf.1 h
  ext z
  rw [graphs_mem_compOf, graphs_mem_compOf]
  exact ⟨fun ⟨_, hz, h'⟩ => ⟨hx, hz, hr.trans h'⟩, fun ⟨_, hz, h'⟩ => ⟨hy, hz, hr.symm.trans h'⟩⟩

omit [Fintype α] in
/-- The components are the components of the points of `X`. -/
theorem graphs_mem_comps {G : SimpleGraph α} {X P : Finset α} :
    P ∈ comps G X ↔ ∃ x ∈ X, compOf G X x = P := by
  classical
  simp only [comps, Finset.mem_image]

omit [Fintype α] in
/-- A component is the component of each of its points. -/
theorem graphs_eq_compOf {G : SimpleGraph α} {X P : Finset α} (hP : P ∈ comps G X) {x : α}
    (hx : x ∈ P) : compOf G X x = P := by
  obtain ⟨z, _, rfl⟩ := graphs_mem_comps.1 hP
  exact graphs_compOf_eq hx

omit [Fintype α] in
/-- Components are nonempty. -/
theorem graphs_nonempty {G : SimpleGraph α} {X P : Finset α} (hP : P ∈ comps G X) :
    P.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := graphs_mem_comps.1 hP
  exact ⟨z, graphs_self_mem G hz⟩

omit [Fintype α] in
/-- Members of `comps G X` are subsets of `X`. -/
theorem graphs_subset {G : SimpleGraph α} {X P : Finset α} (hP : P ∈ comps G X) : P ⊆ X := by
  obtain ⟨z, _, rfl⟩ := graphs_mem_comps.1 hP
  exact graphs_compOf_subset G X z

omit [Fintype α] in
/-- If `Y` contains the component of `x` in `G` on `X`, then the component of `x` in any larger
graph on `Y` contains it too. -/
theorem graphs_compOf_le {G G' : SimpleGraph α} (hG : G ≤ G') {X Y : Finset α} {x : α}
    (hY : compOf G X x ⊆ Y) : compOf G X x ⊆ compOf G' Y x := by
  intro y hy
  obtain ⟨hx, hyX, hr⟩ := graphs_mem_compOf.1 hy
  have hwalk : ∀ b : (X : Set α),
      Relation.ReflTransGen (G.induce (X : Set α)).Adj ⟨x, hx⟩ b → (b : α) ∈ compOf G' Y x := by
    intro b hb
    induction hb with
    | refl => exact graphs_self_mem G' (hY (graphs_self_mem G hx))
    | @tail b c hb hadj ih =>
      obtain ⟨hxY, hbY, hr'⟩ := graphs_mem_compOf.1 ih
      have hc : (c : α) ∈ Y := hY (graphs_mem_compOf.2 ⟨hx, c.property,
        ((SimpleGraph.reachable_iff_reflTransGen _ _).2 hb).trans
          (SimpleGraph.Adj.reachable hadj)⟩)
      have hadj' : (G'.induce (Y : Set α)).Adj ⟨b, hbY⟩ ⟨c, hc⟩ := hG hadj
      exact graphs_mem_compOf.2 ⟨hxY, hc, hr'.trans hadj'.reachable⟩
  exact hwalk ⟨y, hyX⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hr)

omit [Fintype α] in
/-- Components grow with the graph and with the set. -/
theorem graphs_compOf_mono {G G' : SimpleGraph α} (hG : G ≤ G') {X Y : Finset α} (hXY : X ⊆ Y)
    (x : α) : compOf G X x ⊆ compOf G' Y x :=
  graphs_compOf_le hG ((graphs_compOf_subset G X x).trans hXY)

omit [Fintype α] in
/-- Adjacent vertices of `X` have the same component. -/
theorem graphs_compOf_adj {G : SimpleGraph α} {X : Finset α} {x y : α} (hx : x ∈ X) (hy : y ∈ X)
    (h : G.Adj x y) : compOf G X y = compOf G X x :=
  graphs_compOf_eq (graphs_mem_compOf.2 ⟨hx, hy,
    SimpleGraph.Adj.reachable (show (G.induce (X : Set α)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h)⟩)

/-! ### The outstanding set -/

namespace GraphData

/-- Before the first level the outstanding vertices are the active ones. -/
theorem graphs_mem_out_zero (D : GraphData α) (fail : ℕ → Finset α → Prop) {x : α} :
    x ∈ D.out fail 0 ↔ 0 < D.B x := by
  classical
  simp [out]

/-- One level: a vertex stays if its component is not light or has failed. -/
theorem graphs_mem_out_succ (D : GraphData α) (fail : ℕ → Finset α → Prop) (j : ℕ) {x : α} :
    x ∈ D.out fail (j + 1) ↔ x ∈ D.out fail j ∧
      (¬ D.Light (j + 1) (compOf (D.act (j + 1)) (D.out fail j) x) ∨
        fail (j + 1) (compOf (D.act (j + 1)) (D.out fail j) x)) := by
  classical
  rw [out, Finset.mem_filter]

/-- The outstanding sets decrease with the level. -/
theorem graphs_out_anti (D : GraphData α) (fail : ℕ → Finset α → Prop) :
    Antitone (D.out fail) :=
  antitone_nat_of_succ_le fun j _ h => ((D.graphs_mem_out_succ fail j).1 h).1

/-- From level `1` on, the actual graphs increase. -/
theorem graphs_act_mono (D : GraphData α) (hmono : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1)) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : D.act i ≤ D.act j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (hmono j (hi.trans hj))

/-- A component tested at level `k + 1` with one point outstanding after level `i ≥ k` is wholly
outstanding after level `i`. -/
theorem graphs_persist (D : GraphData α) (hmono : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (fail : ℕ → Finset α → Prop) {k i : ℕ} (hki : k ≤ i) {x : α} (hx : x ∈ D.out fail i) :
    compOf (D.act (k + 1)) (D.out fail k) x ⊆ D.out fail i := by
  induction i, hki using Nat.le_induction with
  | base => exact graphs_compOf_subset _ _ _
  | succ i hi ih =>
    obtain ⟨hxi, hc⟩ := (D.graphs_mem_out_succ fail i).1 hx
    intro y hy
    have hy' := graphs_compOf_le (D.graphs_act_mono hmono (by omega : 1 ≤ k + 1)
      (by omega : k + 1 ≤ i + 1)) (ih hxi) hy
    rw [graphs_mem_out_succ, graphs_compOf_eq hy']
    exact ⟨ih hxi hy, hc⟩

/-- The part at level `k + 1` of a component `S` of level `m + 1 > k + 1`, at a point of `S`, is the
component that was tested at level `k + 1`. -/
theorem graphs_part_eq (D : GraphData α) (hmono : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (fail : ℕ → Finset α → Prop) {k m : ℕ} (hkm : k < m) {S : Finset α}
    (hS : S ∈ comps (D.act (m + 1)) (D.out fail m)) {x : α} (hx : x ∈ S) :
    compOf (D.act (k + 1)) S x = compOf (D.act (k + 1)) (D.out fail k) x := by
  have hSO := graphs_subset hS
  refine Finset.Subset.antisymm
    (graphs_compOf_mono le_rfl (hSO.trans (D.graphs_out_anti fail hkm.le)) x)
    (graphs_compOf_le le_rfl ?_)
  have h := graphs_compOf_le (D.graphs_act_mono hmono (by omega : 1 ≤ k + 1)
    (by omega : k + 1 ≤ m + 1)) (D.graphs_persist hmono fail hkm.le (hSO hx))
  rwa [graphs_eq_compOf hS hx] at h

end GraphData

open Classical in
/-- (i) The outstanding set after level `j` is a function of the failures at levels `≤ j`; (ii)
the earlier parts of a last component are the components of the actual graph on it, a function of
the warm data, and each light part has failed; (iii) active neighbours of an outstanding vertex at
the first edges are outstanding. -/
theorem inner_graphs (D : GraphData α) (hmono : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (fail : ℕ → Finset α → Prop) :
    (∀ (fail' : ℕ → Finset α → Prop) (j : ℕ), (∀ i ≤ j, ∀ P, fail i P ↔ fail' i P) →
      D.out fail' j = D.out fail j) ∧
    (∀ r, 1 ≤ r → r ≤ D.Jt + 1 → ∀ S ∈ comps (D.act r) (D.out fail (r - 1)), ∀ j, 1 ≤ j → j < r →
      comps (D.act j) S =
        (comps (D.act j) (D.out fail (j - 1))).filter (fun P => (P ∩ S).Nonempty) ∧
      ∀ P ∈ comps (D.act j) S, D.Light j P → D.Elig fail j P ∧ fail j P) ∧
    ∀ j ≤ D.Jt, ∀ x ∈ D.out fail j, ∀ y, 0 < D.B y → (D.act 1).Adj x y → y ∈ D.out fail j := by
  refine ⟨fun fail' j h => ?_, fun r hr _ S hS j hj hjr => ?_, fun j _ => ?_⟩
  · induction j with
    | zero => rfl
    | succ j ih =>
      ext x
      rw [D.graphs_mem_out_succ, D.graphs_mem_out_succ, ih fun i hi => h i (by omega),
        h (j + 1) le_rfl]
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hS ⊢
    have hkm : k < m := by omega
    have hSO := graphs_subset hS
    have hSk : S ⊆ D.out fail k := hSO.trans (D.graphs_out_anti fail hkm.le)
    have hpart := fun x (hx : x ∈ S) => D.graphs_part_eq hmono fail hkm hS hx
    have hmem : ∀ P ∈ comps (D.act (k + 1)) S, P ∈ comps (D.act (k + 1)) (D.out fail k) := by
      intro P hP
      obtain ⟨x, hx, rfl⟩ := graphs_mem_comps.1 hP
      exact graphs_mem_comps.2 ⟨x, hSk hx, (hpart x hx).symm⟩
    refine ⟨?_, fun P hP hl => ⟨⟨hmem P hP, hl⟩, ?_⟩⟩
    · ext P
      rw [Finset.mem_filter]
      refine ⟨fun hP => ⟨hmem P hP, ?_⟩, fun ⟨hP, x, hx⟩ => ?_⟩
      · rw [Finset.inter_eq_left.2 (graphs_subset hP)]
        exact graphs_nonempty hP
      · obtain ⟨hxP, hxS⟩ := Finset.mem_inter.1 hx
        exact graphs_mem_comps.2 ⟨x, hxS, (hpart x hxS).trans (graphs_eq_compOf hP hxP)⟩
    · obtain ⟨x, hx, rfl⟩ := graphs_mem_comps.1 hP
      have hxk := D.graphs_out_anti fail (Nat.succ_le_of_lt hkm) (hSO hx)
      have h := ((D.graphs_mem_out_succ fail k).1 hxk).2
      rw [← hpart x hx] at h
      exact h.resolve_left (not_not.2 hl)
  · induction j with
    | zero => exact fun x _ y hy _ => (D.graphs_mem_out_zero fail).2 hy
    | succ j ih =>
      intro x hx y hy hxy
      obtain ⟨hxj, hc⟩ := (D.graphs_mem_out_succ fail j).1 hx
      have hyj := ih (by omega) x hxj y hy hxy
      rw [D.graphs_mem_out_succ, graphs_compOf_adj hxj hyj
        (D.graphs_act_mono hmono le_rfl (by omega : 1 ≤ j + 1) hxy)]
      exact ⟨hyj, hc⟩

end Graphs

/-! ### Two graphs on three vertices -/

section Checks

/-- The weight of the static selection is the weight of the component. -/
theorem graphs_compWeight_eq {α : Type*} [Fintype α] (G : SimpleGraph α) (X : Finset α)
    (B : α → ℝ) (x : α) : compWeight G X B x = ∑ y ∈ compOf G X x, B y := rfl

end Checks

end Anderson2D.Inner
