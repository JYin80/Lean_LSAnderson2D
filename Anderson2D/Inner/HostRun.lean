module

public import Anderson2D.Assign.Defs
public import Anderson2D.Assign.Frame
public import Anderson2D.Assign.Moment
public import Anderson2D.Assign.Past
public import Anderson2D.Inner.HostBlock
public import Anderson2D.Trans.Host

/-!
# The data of a warm evolution before the run

The frame of the warm stage with its assignment, the clock of the run, the graphs, the reference
matrix with its default on the bad set, the measurability of the warm data and the legs of the
run, for §33 and §34.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.PathWarm Anderson2D.Stage
open Anderson2D.Assign Anderson2D.Trans
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-- The host root, its gap, its moments and its forms from the warm host data, at any accuracy; the
constants precede `B₀`, and `M₀` precedes the side. -/
theorem hostWarm_root (Mo : ℕ) (hMo : 60 ≤ Mo) (Cb Cv : ℕ → ℝ) (am ap : ℝ)
    (ha : 0 < am ∧ am ≤ ap) :
    ∃ (Cb' Cv' : ℕ → ℝ) (am' ap' : ℝ), 0 < am' ∧ am' ≤ ap' ∧
      ∀ B₀ : ℝ, 4000 < B₀ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ δ : ℝ, 0 < δ ∧ ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : ℕ) [NeZero L] (k : ℕ),
      k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k → ∀ (np : ℕ) [NeZero np],
      np = 6 * Host.tileLen L k → ∀ (K β CP : ℝ) (w : ℂ), 0 < β → β⁻¹ ≤ M ^ 100 → 1 ≤ K / β →
      K / β ≤ M ^ 100 → w.im = 1 → ∀ (H : Matrix (Site L) (Site L) ℂ)
        (Hp : Tl k → Matrix (Site np) (Site np) ℂ),
      HostWarm L k np (M ^ 100) K β w δ CP Mo Cb Cv am ap H Hp →
      ∃ ν : Site L → ℂ, IsPositiveRoot H 0 β ν ∧ (∀ x, ‖ν x - w‖ ≤ ε) ∧
        AnalyticGap (analyticQ (Host.green H β ν) β) ε ∧
        Host.SpatialBounds (Host.resp K β H ν) (Finset.range (Mo + 1)) (Finset.range (Mo + 1))
          Cb' Cv' ∧
        ∀ G : Spatial.CellGrid L, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
          Host.FormEquiv (Spatial.SpatialData.ofResp (Host.resp K β H ν)) G am' ap' := by
  obtain ⟨Cb', Cv', am', ap', h1, h2, h⟩ :=
    Host.entrance (Finset.range (Mo + 1)) (Finset.range (Mo + 1)) Cb Cv am ap ha
  refine ⟨Cb', Cv', am', ap', h1, h2, fun B₀ hB ε e1 e2 => ?_⟩
  obtain ⟨δ, hδ, M₀, hM₀, h⟩ := h B₀ hB ε e1 e2
  refine ⟨δ, hδ, M₀, hM₀, fun M hM L _ k hk hk4 np _ hnp K β CP w b1 b2 b3 b4 hw H Hp hH => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hH
  choose p1 p2 p3 ν p4 p5 p6 p7 p8 p9 using a4
  have s0 : insert 0 (insert 60 (Finset.range (Mo + 1))) ⊆ Finset.range (Mo + 1) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_range] at hb ⊢
    omega
  have s1 : insert 3 (Finset.range (Mo + 1)) ⊆ Finset.range (Mo + 1) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_range] at hb ⊢
    omega
  exact h M hM L k hk hk4 np hnp K β b1 b2 b3 b4 w hw H Hp ν a1 a2 a3
    (fun a => ⟨p1 a, p2 a, p3 a⟩) a5 fun a => ⟨p4 a, p5 a, p6 a, p7 a _ _ s0 s1, p8 a⟩

/-- The seeds: a sequence of real numbers at every node, with its Gaussian law. -/
abbrev Sd (n : ℕ) : Fin (n + 1) → Type := fun _ => ℕ → ℝ

/-- The law of the seeds. -/
def sdLaw (n : ℕ) (k : Fin (n + 1)) : Measure (Sd n k) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The law of the seeds is a probability measure. -/
instance (n : ℕ) (k : Fin (n + 1)) : IsProbabilityMeasure (sdLaw n k) := by
  unfold sdLaw; infer_instance

/-- The seeds are rich. -/
theorem sdLaw_rich {n : ℕ} (F : Fr n) (hk : StrictMono F.k) (hN : F.k F.N ≤ n) :
    SeedRich F (Sd n) (sdLaw n) := fun j hj =>
  ⟨Nat.lt_succ_of_le ((hk.monotone hj).trans hN), id, measurable_id, by
    rw [Measure.map_id]; rfl⟩

/-- A grid with cyclically ordered cells of a side comparable to `ℓ`. -/
def gridOf (L : ℕ) [NeZero L] (ℓ : ℝ) : Spatial.CellGrid L := by
  classical exact if h : 1 ≤ ℓ then (Host.grid_cyclic_exists (l := L) ℓ h).choose else .single L

/-- A grid exists at every `ℓ ≥ 1`. -/
theorem gridOf_ok (L : ℕ) [NeZero L] {ℓ κm κp : ℝ} (hℓ : 1 ≤ ℓ) (h1 : κm ≤ 1 / 4) (h2 : 4 ≤ κp) :
    (gridOf L ℓ).Comparable κm κp ℓ ∧
      (∀ t : ZMod L, ((gridOf L ℓ).cx (t + 1)).val = ((gridOf L ℓ).cx t).val ∨
        ((gridOf L ℓ).cx (t + 1)).val = (((gridOf L ℓ).cx t).val + 1) % (gridOf L ℓ).k₁) ∧
      ∀ t : ZMod L, ((gridOf L ℓ).cy (t + 1)).val = ((gridOf L ℓ).cy t).val ∨
        ((gridOf L ℓ).cy (t + 1)).val = (((gridOf L ℓ).cy t).val + 1) % (gridOf L ℓ).k₂ := by
  have h := (Host.grid_cyclic_exists (l := L) ℓ hℓ).choose_spec
  have e : gridOf L ℓ = (Host.grid_cyclic_exists (l := L) ℓ hℓ).choose := dite_eq_left hℓ
  rw [e]
  have hmono : ∀ {k : ℕ} {cz : ZMod L → Fin k}, Spatial.ArcComparable cz (1 / 3) 1 ℓ →
      Spatial.ArcComparable cz κm κp ℓ := fun hc i => by
    obtain ⟨a, len, b1, b2, b3, b4, b5⟩ := hc i
    exact ⟨a, len, b1, b2, b3, b4.imp (fun h => le_trans (by nlinarith) h) id, by nlinarith⟩
  exact ⟨⟨hmono h.1.1, hmono h.1.2⟩, h.2⟩

/-- The costs are nonnegative. -/
private theorem hostRun_BA_nonneg {n L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (F : Fr n)
    (nat : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ) {Hact : ℝ} (hH : 0 ≤ Hact) (q : ℕ)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (ω : GridSpace (Site L) n Ωs) (A : Tl q) : 0 ≤ BA F nat Hact q As ω A := by
  classical
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · refine Finset.sum_nonneg fun j _ => ?_
    unfold chg
    simp only
    split_ifs with h
    · exact hH.trans h.le
    · exact le_rfl
  · exact le_rfl

section Accept

variable {L n N₁ N₂ : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The base matrix of a leg up to the last level is the first one plus `Δ_S` for a set `S` of
supertiles disjoint from the outstanding set. -/
private theorem hostRun_accept {R : LegRun L n Ωs} (hR : R.OK)
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂}
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {θ : ℕ → ℝ} {Jt : ℕ}
    (hc : CompGen R rs gd θ Jt) (ω : GridSpace (Site L) n Ωs) :
    ∀ i ≤ Jt, ∃ S : Finset (TileIndex N₁ N₂),
      (R.leg i).H0 ω = (R.leg 0).H0 ω + (rs ω).Δ S ∧
      Disjoint S ((gd ω).out (fun i Q => ¬ Tests R rs (θ i) ω i Q) i) := by
  classical
  intro i
  induction i with
  | zero => exact fun _ => ⟨∅, by simp [Resid.Δ], Finset.disjoint_empty_left _⟩
  | succ i ih =>
    intro hi
    obtain ⟨S, h1, h2⟩ := ih (by omega)
    obtain ⟨c1, c2⟩ := hc.2.2 (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel] at c1 c2
    let fail : ℕ → Finset (TileIndex N₁ N₂) → Prop := fun i Q => ¬ Tests R rs (θ i) ω i Q
    let e := Fintype.equivFin (Finset (TileIndex N₁ N₂))
    let Q := Finset.univ.filter fun P : Finset (TileIndex N₁ N₂) =>
      R.acc i (e P) ω ∧ (gd ω).Elig fail (i + 1) P
    have hcomp : ∀ P ∈ Q, P ∈ comps ((gd ω).act (i + 1)) ((gd ω).out fail i) := fun P hP =>
      (Finset.mem_filter.1 hP).2.2.1
    have hdis : (Q : Set (Finset (TileIndex N₁ N₂))).PairwiseDisjoint id := by
      intro P hP P' hP' hne
      rw [Function.onFun, id, id, Finset.disjoint_left]
      intro x hx hx'
      exact hne ((graphs_eq_compOf (hcomp P hP) hx).symm.trans
        (graphs_eq_compOf (hcomp P' hP') hx'))
    have hsub : Q.biUnion id ⊆ (gd ω).out fail i := fun x hx => by
      obtain ⟨P, hP, hx⟩ := Finset.mem_biUnion.1 hx
      exact graphs_subset (hcomp P hP) hx
    have hacc : R.Δacc i ω = (rs ω).Δ (Q.biUnion id) := by
      rw [Resid.Δ, Finset.sum_biUnion hdis, LegRun.Δacc, Finset.sum_filter, c1,
        Finset.sum_range (fun c => if R.acc i c ω then R.comp i c ω else 0), ← e.sum_comp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      have h3 := (c2 P ω).1
      change R.comp i (e P) ω = if (gd ω).Elig fail (i + 1) P then _ else _ at h3
      rw [h3]
      by_cases ha : R.acc i (e P) ω <;> by_cases hb : (gd ω).Elig fail (i + 1) P <;>
        simp [ha, hb, Resid.Δ]
    refine ⟨S ∪ Q.biUnion id, ?_, ?_⟩
    · rw [hR.2.2.2.2.1 i ω, h1, hacc, Resid.Δ, Resid.Δ, Resid.Δ,
        Finset.sum_union (Finset.disjoint_of_subset_right hsub h2), add_assoc]
    · rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_of_subset_right ((gd ω).graphs_out_anti fail (Nat.le_succ i)) h2, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.1 hx
      have h3 := ((gd ω).graphs_mem_out_succ fail i).1 hx'
      rw [graphs_eq_compOf (hcomp P hP) hxP] at h3
      obtain ⟨-, ha, hb⟩ := Finset.mem_filter.1 hP
      obtain ⟨-, c3, c4⟩ := c2 P ω
      have h4 := (c2 P ω).1
      change R.comp i (e P) ω = if (gd ω).Elig fail (i + 1) P then _ else _ at h4
      change R.supp i (e P) ω = if (gd ω).Elig fail (i + 1) P then _ else _ at c3
      rw [ite_eq_left hb] at h4 c3
      have h5 := c4.1 ha
      change ∀ x, InverseTests _ (R.comp i (e P) ω) (R.supp i (e P) ω) x _ _ at h5
      rw [h4, c3] at h5
      rcases h3.2 with h6 | h6
      · exact h6 hb.2
      · exact h6 h5

variable {tile : Site L → TileIndex N₁ N₂} {B : TileIndex N₁ N₂ → ℝ}
  {C S : Finset (TileIndex N₁ N₂)} {D H : Matrix (Site L) (Site L) ℂ}

omit [NeZero N₁] [NeZero N₂] in
/-- An entry of `Δ_S` is an entry of the matrix or zero, by a rule that is symmetric in the two
sites. -/
private theorem hostRun_block (hD : RealSym D) (x z : Site L) : (blockResid tile B C D).Δ S x z =
    open Classical in if tile x ∈ S ∧ tile z = tile x ∧ (tile x ∈ C → x = z) then D x z else 0 := by
  classical
  have h1 : ∀ A, ((blockResid tile B C D).lr A + rdiag ((blockResid tile B C D).dg A)) x z =
      if A = tile x ∧ tile z = tile x ∧ (tile x ∈ C → x = z) then D x z else 0 := by
    intro A
    have h2 : ((D x x).re : ℂ) = D x x := Complex.ext rfl (by simp [hD.2 x x])
    simp only [blockResid, Matrix.add_apply, rdiag]
    by_cases hx : A = tile x
    · subst hx
      by_cases hA : tile x ∈ C <;> by_cases hxz : x = z
      · subst hxz; simp [hA, h2]
      · simp [hA, hxz]
      · subst hxz; simp [hA]
      · simp [hA, hxz]
    · have hx' : ¬ tile x = A := fun h => hx h.symm
      by_cases hA : A ∈ C <;> by_cases hxz : x = z
      · subst hxz; simp [hA, hx, hx']
      · simp [hA, hx, hxz]
      · subst hxz; simp [hA, hx, hx']
      · simp [hA, hx, hx', hxz]
  rw [Resid.Δ, Matrix.sum_apply]
  simp only [h1]
  by_cases hS : tile x ∈ S
  · rw [Finset.sum_eq_single (tile x) (fun A _ hA => ite_eq_right fun h => hA h.1)
      fun h => absurd hS h]
    simp [hS]
  · rw [ite_eq_right (show ¬ (tile x ∈ S ∧ tile z = tile x ∧ (tile x ∈ C → x = z)) from
      fun h => hS h.1)]
    refine Finset.sum_eq_zero fun A hA => ite_eq_right ?_
    rintro ⟨rfl, -⟩
    exact hS hA

omit [NeZero N₁] [NeZero N₂] in
/-- Symmetry, range and rows of a matrix after a change by `Δ_S`. -/
private theorem hostRun_base {Z r₁ r₂ : ℝ} (hD : RealSym D) (hH : RealSym H)
    (d1 : Host.RangeLe D Z) (h1 : Host.RangeLe H Z) (d2 : Host.RowSumLe D r₂)
    (h2 : Host.RowSumLe H r₁) : RealSym (H + (blockResid tile B C D).Δ S) ∧
      Host.RangeLe (H + (blockResid tile B C D).Δ S) Z ∧
      Host.RowSumLe (H + (blockResid tile B C D).Δ S) (r₁ + r₂) := by
  classical
  refine ⟨⟨hH.1.add (Matrix.IsHermitian.ext fun x z => ?_), fun x z => ?_⟩, fun x z hx => ?_,
    fun x => ?_⟩
  · rw [hostRun_block hD, hostRun_block hD]
    have h3 : (tile z ∈ S ∧ tile x = tile z ∧ (tile z ∈ C → z = x)) ↔
        (tile x ∈ S ∧ tile z = tile x ∧ (tile x ∈ C → x = z)) := by
      constructor <;> rintro ⟨a, b, c⟩ <;>
        exact ⟨b ▸ a, b.symm, fun h => (c (b ▸ h)).symm⟩
    simp only [h3]
    split_ifs
    · exact hD.1.apply x z
    · exact star_zero _
  · rw [Matrix.add_apply, Complex.add_im, hH.2, hostRun_block hD]
    split_ifs
    · rw [hD.2, add_zero]
    · simp
  · rw [Matrix.add_apply, h1 x z hx, hostRun_block hD, d1 x z hx, ite_self, add_zero]
  · refine le_trans ?_ (add_le_add (h2 x) (d2 x))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Matrix.add_apply]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [hostRun_block hD]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

/-- `Y(A − E)` has range one and rows at most `|Y|(4 + |E|)`. -/
private theorem hostRun_shift {Y E Z : ℝ} (hY : 0 ≤ Y) (hZ : 4 ≤ Z) :
    Host.RangeLe ((Y : ℂ) • (hopping L - (E : ℂ) • 1)) Z ∧
      Host.RowSumLe ((Y : ℂ) • (hopping L - (E : ℂ) • 1)) (Y * (4 + |E|)) := by
  have h0 := (uniform_hop_range (l := L) Z hZ).1
  have h1 : ∀ x : Site L, ∑ z, ‖hopping L x z‖ ≤ 4 := fun x => by
    have hp : ∀ (p : Site L), ∑ z, ‖(if z = p then (1 : ℂ) else 0)‖ = 1 := fun p => by
      rw [Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)]
      simp
    calc ∑ z, ‖hopping L x z‖ ≤ ∑ z, (‖(if z = x + (1, 0) then (1 : ℂ) else 0)‖ +
          ‖(if z = x - (1, 0) then (1 : ℂ) else 0)‖ + ‖(if z = x + (0, 1) then (1 : ℂ) else 0)‖ +
          ‖(if z = x - (0, 1) then (1 : ℂ) else 0)‖) := Finset.sum_le_sum fun z _ => by
            simp only [hopping, Matrix.of_apply]
            exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
              (add_le_add_left (norm_add_le _ _) _)) _)
      _ = 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hp, hp, hp,
            hp]
          norm_num
  constructor
  · intro x z hxz
    have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self] at hxz
      norm_num at hxz
      linarith
    simp [h0 x z hxz, hne]
  · intro x
    have h2 : ∑ z, ‖(((E : ℂ) • (1 : Matrix (Site L) (Site L) ℂ)) x z)‖ = |E| := by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    calc _ = ∑ z, Y * ‖hopping L x z - ((E : ℂ) • (1 : Matrix (Site L) (Site L) ℂ)) x z‖ :=
          Finset.sum_congr rfl fun z _ => by
            rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hY]
      _ ≤ ∑ z, Y * (‖hopping L x z‖ + ‖((E : ℂ) • (1 : Matrix (Site L) (Site L) ℂ)) x z‖) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (norm_sub_le _ _) hY
      _ = Y * ((∑ z, ‖hopping L x z‖) + |E|) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (h1 x) le_rfl) hY

end Accept

/-- The levels of one range: the level times, the thresholds, the ratio of the static and the
actual thresholds, the last ordinary level, the last level with components, the level of the
static edges, and the exponents of the tests. In §33 `Jt = J` and `st j = j`; in §34 `Jt = J +
499` and `st j = min j J`. -/
structure Lev where
  /-- The level times. -/
  T : ℕ → ℝ
  /-- The weight thresholds. -/
  U : ℕ → ℝ
  /-- The ratio of the static and the actual thresholds. -/
  dl : ℝ
  /-- The last ordinary level. -/
  J : ℕ
  /-- The last level with components. -/
  Jt : ℕ
  /-- The level of the static edges. -/
  st : ℕ → ℕ
  /-- The exponents of the tests. -/
  θ : ℕ → ℝ

/-- The choices of the adapter in either range: the frame of the warm stage with its assignment,
the clock `t = s − log Y` of the run, the return nodes, the nodes of the free increments, the
activation cost, the prices with their ceiling, the rate, the levels, and the first grid. -/
structure Pre where
  /-- The observation. -/
  o : Obs
  /-- The test energy. -/
  u : ℝ
  /-- The side of the torus. -/
  L : ℕ
  /-- The side is positive. -/
  [iL : NeZero L]
  /-- The number of grid intervals. -/
  n : ℕ
  /-- The number of fine tiles on an axis. -/
  k : ℕ
  /-- There is a fine tile. -/
  [ik : NeZero k]
  /-- The side of the primary square. -/
  np : ℕ
  /-- The primary square is not empty. -/
  [ip : NeZero np]
  /-- The number of supertiles on an axis. -/
  q : ℕ
  /-- There is a supertile. -/
  [iq : NeZero q]
  /-- The frame of the warm stage. -/
  F : Fr n
  /-- The labels of the auxiliary paths or lists. -/
  I : Type
  /-- There are finitely many labels. -/
  [iI : Fintype I]
  /-- The fine tile of a label. -/
  la : I → Tl k
  /-- The assignment of every mask. -/
  As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n (Sd n)) (Site L ⊕ Site np) I
  /-- The event of the assignment. -/
  Aw : Set (GridSpace (Site L) n (Sd n))
  /-- The budget in units of `K`. -/
  acap : ℝ
  /-- The parameters of the guard. -/
  gp : GuardPar
  /-- The nodes in the clock `t = s − log Y`. -/
  g : GridNodes n
  /-- The truncation level. -/
  x : ℝ
  /-- The return nodes. -/
  ret : ℕ → ℕ
  /-- The nodes of the free increments. -/
  kf : ℕ → ℕ
  /-- The activation cost. -/
  Hact : ℝ
  /-- The rank price. -/
  pu : ℝ
  /-- The second rank price. -/
  pd : ℝ
  /-- The ceiling of the second price. -/
  bmax : ℝ
  /-- The rate of the cost moments. -/
  rate : ℝ
  /-- The levels. -/
  lv : Lev
  /-- The cell grid of the start. -/
  G0 : Spatial.CellGrid L

attribute [instance] Pre.iL Pre.ik Pre.ip Pre.iq Pre.iI

namespace Pre

variable (P : Pre)

/-- The enlarged space. -/
abbrev Ω : Type := GridSpace (Site P.L) P.n (Sd P.n)

/-- `Y = Im m`. -/
def Y : ℝ := P.F.m.im

/-- The supertile of a site: the supertile of its fine tile. -/
def tile (x : Site P.L) : TileIndex P.q P.q :=
  (((Host.tileOf P.k P.q ((Host.tileOf P.L P.k x.1 : ℕ) : ZMod P.k) : ℕ) : ZMod P.q),
    ((Host.tileOf P.k P.q ((Host.tileOf P.L P.k x.2 : ℕ) : ZMod P.k) : ℕ) : ZMod P.q))

/-- A supertile index as a pair of naturals. -/
def tl (A : TileIndex P.q P.q) : Tl P.q := (⟨A.1.val, ZMod.val_lt _⟩, ⟨A.2.val, ZMod.val_lt _⟩)

/-- Different supertiles have different pairs. -/
theorem tl_inj : Function.Injective P.tl := fun A A' h => by
  have h1 := congrArg (fun p : Tl P.q => (p.1.val, p.2.val)) h
  simp only [tl, Prod.mk.injEq] at h1
  exact Prod.ext (ZMod.val_injective _ h1.1) (ZMod.val_injective _ h1.2)

/-- The budget event with the completed assignment. -/
def good : Set P.Ω := {ω | ω ∈ P.Aw ∧ ∀ A, BA P.F natD P.Hact P.q P.As ω A ≤ P.acap * P.F.K}

/-- The native potential at `s_w`. -/
def v₀ (ω : P.Ω) : Site P.L → ℝ := gridX P.F.g (1 / P.F.𝔪) (P.F.k P.F.N) ω

open Classical in
/-- The costs, `0` on the bad set. -/
def B (ω : P.Ω) (A : TileIndex P.q P.q) : ℝ :=
  if ω ∈ P.good then BA P.F natD P.Hact P.q P.As ω (P.tl A) else 0

/-- Supertiles holding two sites at distance at most `s`. -/
def Near (s : ℝ) (A A' : TileIndex P.q P.q) : Prop :=
  ∃ x z, P.tile x = A ∧ P.tile z = A' ∧ (torusDist x z : ℝ) ≤ s

/-- The edges of the two graphs; `c` is `11` or `10`. -/
def gr (c : ℝ) (j : ℕ) : SimpleGraph (TileIndex P.q P.q) where
  Adj A A' := A ≠ A' ∧ if j ≤ 1 then indexDist A A' ≤ 5 else
    P.Near (Real.exp (c * P.lv.T j)) A A'
  symm := ⟨fun A A' h => ⟨h.1.symm, by
    have h2 := h.2
    split_ifs at h2 ⊢
    · have : indexDist A' A = indexDist A A' := by
        unfold indexDist
        have hc : ∀ a b : ZMod P.q, cyclicDist a b = cyclicDist b a := fun a b => by
          unfold cyclicDist; exact min_comm _ _
        rw [hc A'.1, hc A'.2]
      omega
    · obtain ⟨x, z, hx, hz, h3⟩ := h2
      exact ⟨z, x, hz, hx, by rw [transferSquares_torusDist_comm]; exact h3⟩⟩⟩
  loopless := ⟨fun A h => h.1 rfl⟩

/-- The graph data. -/
def gd (ω : P.Ω) : GraphData (TileIndex P.q P.q) :=
  { B := P.B ω
    Gs := fun j => P.gr 11 (P.lv.st j)
    Ga := P.gr 10
    U := P.lv.U
    δ := P.lv.dl
    J := P.lv.J
    Jt := P.lv.Jt }

/-- The mask of the marked supertiles. -/
def mask (ω : P.Ω) : Finset (Tl P.k) :=
  smask P.k P.q ((P.gd ω).marked.image P.tl)

open Classical in
/-- The base matrix of the first leg: the host of the mask; `Y(A − u)` on the bad set. -/
def H₀ (ω : P.Ω) : Matrix (Site P.L) (Site P.L) ℂ :=
  if ω ∈ P.good then (P.As (P.mask ω)).host P.Y P.F ω
  else (P.Y : ℂ) • (hopping P.L - (P.F.E : ℂ) • 1)

open Classical in
/-- The start potential of the first leg: `0`; `Yv₀` on the bad set. -/
def z₀ (ω : P.Ω) (x : Site P.L) : ℝ := if ω ∈ P.good then 0 else P.Y * P.v₀ ω x

/-- Native minus reference at the start. -/
def Dm (ω : P.Ω) : Matrix (Site P.L) (Site P.L) ℂ :=
  ctNative P.Y P.F.E (P.v₀ ω) - respHam' (P.H₀ ω) (P.z₀ ω)

/-- The residuals. -/
def rs (ω : P.Ω) : Resid P.L P.q P.q :=
  blockResid P.tile (P.B ω) (P.gd ω).marked (P.Dm ω)

open Classical in
/-- The unmarked cost of the supertiles at grid distance at most one from a site of the path. -/
def pathSum (ω : P.Ω) {kk : ℕ} (p : Fin kk → Site P.L) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A => A ∉ (P.gd ω).marked ∧
    ∃ i, indexDist (P.tile (p i)) A ≤ 1), P.B ω A

/-- The first leg. -/
def r₀ : Run P.L P.n (Sd P.n) :=
  ⟨0, 1 / P.F.K, P.gp, P.g, P.x, P.ret 0, P.z₀, P.H₀⟩

/-- The evolution of a run, in either range. -/
def toCen (pr : CenPar) (R : LegRun P.L P.n (Sd P.n)) : CenHost where
  L := P.L
  n := P.n
  Ωs := Sd P.n
  P := sdLaw P.n
  R := R
  N₁ := P.q
  N₂ := P.q
  tile := P.tile
  Gs := fun j => P.gr 11 (P.lv.st j)
  Ga := P.gr 10
  rs := P.rs
  v₀ := P.v₀
  warm := P.good
  cg := fun j => gridOf P.L (Spatial.ellAt P.F.K (gridTime P.g (P.ret j)))
  G0 := P.G0
  Gl := fun i j => gridOf P.L (Spatial.ellAt P.F.K (gridTime P.g (P.ret i + j)))
  sc := fun _ => refSched (4 * pr.k) (1 / pr.H₂) pr.H₂
  m := P.F.m
  o := P.o
  u := P.u
  k₁ := P.kf 0
  k₂ := P.kf 1
  k₃ := P.kf 2

/-- What the warm stage, the clock and the choice of the constants give for one evolution, in
either range. -/
structure Facts (lo : LowPar) (pr : CenPar) (M : ℝ) : Prop where
  /-- The frame is at the test energy with the trial mass, and `K ≥ 1`. -/
  frame : P.F.E = P.u ∧ P.F.𝔪 = trialMassOf P.o M ∧ 0 < P.F.𝔪 ∧ 0 < P.Y ∧ 1 ≤ P.F.K
  /-- The base is `D`. -/
  base : P.F.𝔟 = dPow M 1 ∧ 25 ≤ M
  /-- The bounds that `legs_head` reads for the native matrix and for the norm of a base matrix.
  -/
  size : |P.u| ≤ 4 ∧ M ^ (102 : ℕ) ≤ (P.L : ℝ) ^ 2
  /-- The activation cost and the two prices of an unmarked supertile. -/
  price : 0 ≤ P.Hact ∧ 0 ≤ P.pd ∧ 0 < P.pu ∧ P.pu ≤ dPow M (5 / 100000) ∧ P.pu ≤ M
  /-- Powers of `M` (`winOK_central`, `winOK_transition`). -/
  powers : M ^ (102 : ℕ) ≤ P.F.K ^ (2 * lo.D₂) ∧ P.Y ≤ M ∧ (P.F.N : ℝ) + 2 ≤ M ∧
    ∀ j ≤ P.F.N, 0 < P.F.sig j ∧
    M ^ (-(64 : ℝ)) ≤ (P.F.clp j / P.F.sig j) ^ 2
  /-- The constants of the low data. -/
  consts : lo.a₁ = 1 / 16 ∧ lo.D₂ = 202 ∧ P.gp = lo.gp ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp ∧
    1 ≤ lo.aH
  /-- The nodes: `ret 0` is the last join, and `t = s − log Y` after it. -/
  joins : StrictMono P.F.k ∧ P.F.k P.F.N ≤ P.n ∧ StrictMono P.ret ∧ P.ret 0 = P.F.k P.F.N
  /-- The run clock is the native clock less `log Y` after the start. -/
  clock : (∀ i, P.ret 0 ≤ i → gridTime P.F.g i = gridTime P.g i + Real.log P.Y) ∧
    gridTime P.F.g (P.ret 0) = 60 * Real.log P.F.𝔪
  /-- The sizes of the grid. -/
  grid : (∃ Ng, GridSizes P.L (1 / P.F.K) P.g Ng P.x pr.N0 pr.AF lo.pow) ∧
    gridTime P.g P.n ≤ pVol P.L
  /-- The two divisions of the torus. -/
  super : 4 ≤ P.k ∧ P.k ≤ P.L ∧ P.np = 6 * Host.tileLen P.L P.k ∧
    SuperOK P.k P.q P.F.N ⌈Real.log M ^ 2⌉₊
  /-- The size of the supertiles. -/
  tiles : ∀ A A' : TileIndex P.q P.q, ∀ x z, P.tile x = A → P.tile z = A' →
    ((indexDist A A' : ℝ) - 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤ torusDist x z ∧
    (torusDist x z : ℝ) ≤ 2 * ((indexDist A A' : ℝ) + 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2)
  /-- `AsgOut`. -/
  asg : ∃ (Hrej : ℝ) (lev : P.I → ℕ) (W : HistProp P.np P.n) (Wx : P.I → HistProp P.np P.n),
    AsgOut P.F P.Hact Hrej P.la lev W Wx (sdLaw P.n) P.As P.Aw
  /-- `WarmOut.host`. -/
  host : ∀ ω ∈ P.Aw, ∀ mk, RealSym ((P.As mk).host P.Y P.F ω) ∧
    Host.RangeLe ((P.As mk).host P.Y P.F ω) (M ^ 100) ∧
    Host.RowSumLe ((P.As mk).host P.Y P.F ω) (M ^ 100)
  /-- `WarmOut.resid`, `WarmOut.site`. -/
  resid : ∀ ω ∈ P.Aw, ∀ mk, (∀ a, (P.As mk).tc P.F natD P.Hact ω a ≤ P.acap * P.F.K) →
    Residuals P.F P.Hact P.pd P.pu P.bmax P.Y M mk natD (P.As mk) ω
  /-- A nonzero diagonal residual lies above the clip level. -/
  site : ∀ ω ∈ P.Aw, ∀ mk, ∀ j ≤ P.F.N, ∀ a ∈ mk, ∀ x, InTile P.L P.k a x →
    (P.As mk).res P.F natD ω j ((P.As mk).c.cell j x) x x ≠ 0 →
      P.F.clp j < |P.F.sig j * (P.As mk).dv P.F natD ω j x|
  /-- `costs_out`. -/
  costs : CostMoment P.F P.Hact P.rate P.q (sdLaw P.n) P.As ∧
    BudgetEvent P.F P.Hact P.rate P.acap P.q (sdLaw P.n) P.As
  /-- `p ≤ c_v K` with `c_v ≤ a_cap/992`. -/
  small : ((P.q : ℝ) ^ 2 * P.rate * Real.exp (-(P.acap * P.F.K) / 16)) ≤
    ((P.L : ℝ) ^ 2) ^ (-61 : ℝ)
  /-- `hostWarm_root` at the accuracy `min(c_v, 1/32)`, for the host of every mask. -/
  low : ∀ ω ∈ P.good, ∀ mk, ∃ (ν : Site P.L → ℂ) (q : ℝ), (0 ≤ q ∧ q < 1) ∧
    IsPositiveRoot ((P.As mk).host P.Y P.F ω) 0 (P.F.bo P.Y) ν ∧
    AnalyticGap (analyticQ (Host.green ((P.As mk).host P.Y P.F ω) (P.F.bo P.Y) ν)
      (P.F.bo P.Y)) q ∧
    let d := Host.resp P.F.K (P.F.bo P.Y) ((P.As mk).host P.Y P.F ω) ν
    (∀ R, (P.toCen pr R).LowAt lo (1 / 4) pr.cv (gridTime P.g (P.ret 0)) P.G0 d) ∧
    EntranceHigh d pr.k pr.H₁ P.G0 ∧ (∀ x, ‖d.ν x - P.F.m / (P.Y : ℂ)‖ ≤ pr.cv) ∧
    LowC11 pr.H₁ d

/-- `Y(A + v − E)` is the native matrix. -/
theorem native_eq (Y E : ℝ) (v : Site P.L → ℝ) :
    ctNative Y E v = respHam' ((Y : ℂ) • (hopping P.L - (E : ℂ) • 1)) fun x => Y * v x := by
  ext x z
  have h1 : ((Sampling.torusHam P.L v).map fun t : ℝ => (t : ℂ)) x z = hopping P.L x z +
      (diagonal fun x => ((v x : ℝ) : ℂ)) x z := by
    have h2 : ((hopping P.L x z).re : ℂ) = hopping P.L x z := by
      refine Complex.ext rfl ?_
      simp only [hopping, Matrix.of_apply]
      split_ifs <;> simp
    simp only [Sampling.torusHam, Matrix.map_apply, Matrix.add_apply, Complex.ofReal_add, h2]
    by_cases h : x = z
    · subst h; simp
    · simp [h]
  simp only [ctNative, respHam', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, h1,
    smul_eq_mul]
  by_cases h : x = z
  · subst h; simp; ring
  · simp [h]

/-- `Y(A − E)` is real symmetric. -/
theorem shift_sym (Y E : ℝ) : RealSym ((Y : ℂ) • (hopping P.L - (E : ℂ) • 1)) := by
  obtain ⟨h1, h2⟩ := (realSym_hopping : RealSym (hopping P.L))
  refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
  · have h3 := h1.apply x z
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul', star_sub, h3,
      Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
    by_cases h : x = z
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.im_ofReal_mul,
      Complex.sub_im, h2, Matrix.one_apply]
    split_ifs <;> simp

/-- On the bad set the reference is the native matrix. -/
theorem Dm_bad {ω : P.Ω} (h : ω ∉ P.good) : P.Dm ω = 0 := by
  have e : P.z₀ ω = fun x => P.Y * P.v₀ ω x := by
    funext x; simp only [z₀, h, ite_false]
  rw [Dm, native_eq, e, H₀, ite_eq_right h, sub_self]

/-- The costs vanish on the bad set. -/
theorem B_bad {ω : P.Ω} (h : ω ∉ P.good) (A : TileIndex P.q P.q) : P.B ω A = 0 := by
  simp only [B, h, ite_false]

/-- The first leg starts from the response of the base matrix. -/
theorem dat_zero (R : LegRun P.L P.n (Sd P.n)) (h0 : R.leg 0 = P.r₀)
    (hK : 0 < P.F.K) {ω : P.Ω} (hω : ω ∈ P.good) (hs : RealSym (P.H₀ ω)) {ν : Site P.L → ℂ}
    {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hν : IsPositiveRoot (P.H₀ ω) 0 (remVar (1 / P.F.K) (gridTime P.g (P.ret 0))) ν)
    (hg : AnalyticGap (analyticQ (Host.green (P.H₀ ω)
      (remVar (1 / P.F.K) (gridTime P.g (P.ret 0))) ν)
      (remVar (1 / P.F.K) (gridTime P.g (P.ret 0)))) q) :
    R.datAt ω 0 (R.ret 0) = Host.resp P.F.K (remVar (1 / P.F.K) (gridTime P.g (P.ret 0)))
      (P.H₀ ω) ν := by
  have hz : P.z₀ ω = 0 := by funext x; simp only [z₀, hω, ite_true, Pi.zero_apply]
  have hH : respHam' (P.H₀ ω) (0 : Site P.L → ℝ) = P.H₀ ω := by
    ext x z; simp [respHam']
  have hroot : rootField' (P.H₀ ω) 0 (1 / P.F.K) (0, gridTime P.g (P.ret 0)) = ν := by
    have hd : ((0 : Site P.L → ℝ), gridTime P.g (P.ret 0)) ∈
        rootDomain' (P.H₀ ω) 0 (1 / P.F.K) := by
      refine ⟨ν, q, ?_⟩
      rw [hH]
      exact ⟨hν, hq.1, hq.2, hg⟩
    rw [rootField', dite_eq_left hd]
    obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hd).choose_spec
    have hβ : 0 < remVar (1 / P.F.K) (gridTime P.g (P.ret 0)) :=
      mul_pos (one_div_pos.2 hK) (Real.exp_pos _)
    have hs' := hs
    have hν' := hν
    have hg' := hg
    rw [← hH] at hs' hν'
    rw [← hH] at hg'
    exact positiveRoot_unique hs'.1 hs'.2 hβ hq hν' hg' hq'.1
  rw [LegRun.datAt, Nat.sub_self, h0]
  change stateData' (P.H₀ ω) 0 (1 / P.F.K) (P.z₀ ω, gridTime P.g (P.ret 0 + 0)) = _
  rw [hz, Nat.add_zero, stateData', stateG', hroot, hH, one_div_one_div]
  rfl

/-- After the start the native path of the run is the path of the frame. -/
theorem path_eq (hY : 0 < P.Y) (hm : 0 < P.F.𝔪)
    (hc : ∀ i, P.ret 0 ≤ i → gridTime P.F.g i = gridTime P.g i + Real.log P.Y) {i : ℕ}
    (hi : P.ret 0 ≤ i) (ω : P.Ω) (x : Site P.L) :
    gridX P.F.g (1 / P.F.𝔪) (P.ret 0) ω x + (gridX P.g (1 / P.F.K) i ω x -
      gridX P.g (1 / P.F.K) (P.ret 0) ω x) / P.Y = gridX P.F.g (1 / P.F.𝔪) i ω x := by
  have hs : ∀ j : Fin P.n, P.ret 0 ≤ (j : ℕ) →
      P.g.stepVar (1 / P.F.K) j = P.Y ^ 2 * P.F.g.stepVar (1 / P.F.𝔪) j := by
    intro j hj
    have t1 : ∀ g : GridNodes P.n, gridTime g (j : ℕ) = g.time j.castSucc := fun g => by
      unfold gridTime; congr 1; ext; simp [j.isLt.le]
    have t2 : ∀ g : GridNodes P.n, gridTime g ((j : ℕ) + 1) = g.time j.succ := fun g => by
      unfold gridTime; congr 1; ext; simp [Nat.succ_le_of_lt j.isLt]
    have e : ∀ t : ℝ, Real.exp (-(t + Real.log P.Y)) = Real.exp (-t) / P.Y := fun t => by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log P.Y), Real.exp_log hY]; rfl
    have hK : 1 / P.F.K = P.Y / P.F.𝔪 := by simp [Fr.K, Y]
    rw [GridNodes.stepVar, GridNodes.stepVar, ← t1, ← t2, ← t1, ← t2, hc _ hj, hc _ (by omega),
      remVar, remVar, remVar, remVar, e, e, hK]
    field_simp
  have hd : ∀ (g : GridNodes P.n) (γ : ℝ), gridX g γ i ω x - gridX g γ (P.ret 0) ω x =
      ∑ j : Fin P.n, if P.ret 0 ≤ (j : ℕ) ∧ (j : ℕ) < i then
        Real.sqrt (g.stepVar γ j) * ω.2.1 j x else 0 := fun g γ => by
    rw [gridX, gridX, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : (j : ℕ) < i <;> by_cases h2 : (j : ℕ) < P.ret 0
    · simp [h1, h2, not_le.2 h2]
    · simp [h1, h2, not_lt.1 h2]
    · exact absurd (h2.trans_le hi) h1
    · simp [h1, h2]
  have h1 := hd P.F.g (1 / P.F.𝔪)
  rw [hd P.g, eq_comm, ← sub_eq_iff_eq_add', h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [hs j h.1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hY.le]
    field_simp
  · simp

end Pre

namespace Pre.Facts

variable {P : Pre} {lo : LowPar} {pr : CenPar} {M : ℝ}

/-- `K` is positive. -/
theorem K_pos (hF : P.Facts lo pr M) : 0 < P.F.K := div_pos hF.frame.2.2.1 hF.frame.2.2.2.1

/-- `β(s_w)` in the two clocks. -/
theorem bo_eq (hF : P.Facts lo pr M)
    : P.F.bo P.Y = remVar (1 / P.F.K) (gridTime P.g (P.ret 0)) := by
  have hY := hF.frame.2.2.2.1
  have hm := hF.frame.2.2.1
  have h1 := hF.clock.1 _ le_rfl
  rw [hF.clock.2] at h1
  have hK : 1 / P.F.K = P.Y / P.F.𝔪 := by simp [Fr.K, Pre.Y]
  rw [Fr.bo, h1, remVar, remVar, hK, neg_add, Real.exp_add, Real.exp_neg (Real.log P.Y),
    Real.exp_log hY]
  field_simp

/-- The costs are nonnegative. -/
theorem B_nonneg (hF : P.Facts lo pr M) (ω : P.Ω) (A : TileIndex P.q P.q) : 0 ≤ P.B ω A := by
  unfold Pre.B
  split_ifs
  · exact hostRun_BA_nonneg _ _ hF.price.1 _ _ _ _
  · exact le_rfl

/-- The good set is in the past of `ret 0`. -/
theorem good_meas (hF : P.Facts lo pr M) : MeasurableSet[gridPast (P.ret 0)] P.good := by
  obtain ⟨Hrej, lev, W, Wx, ha⟩ := hF.asg
  obtain ⟨hk, hN, -, h0⟩ := hF.joins
  rw [h0]
  have h1 := fun A => cost_past P.F hk hN (sdLaw P.n) ha P.q A
  let _ : MeasurableSpace P.Ω := gridPast (P.F.k P.F.N)
  have : P.good = P.Aw ∩ ⋂ A, {ω | BA P.F natD P.Hact P.q P.As ω A ≤ P.acap * P.F.K} := by
    ext ω; simp [Pre.good]
  rw [this]
  exact ha.aw.1.inter (MeasurableSet.iInter fun A => measurableSet_le (h1 A) measurable_const)

/-- The costs are measurable in the past of `ret 0`. -/
theorem B_meas (hF : P.Facts lo pr M) (A : TileIndex P.q P.q) :
    Measurable[gridPast (P.ret 0)] fun ω => P.B ω A := by
  classical
  have hg := hF.good_meas
  obtain ⟨Hrej, lev, W, Wx, ha⟩ := hF.asg
  obtain ⟨hk, hN, -, h0⟩ := hF.joins
  have h1 := cost_past P.F hk hN (sdLaw P.n) ha P.q (P.tl A)
  rw [← h0] at h1
  let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
  unfold Pre.B
  exact Measurable.ite hg h1 measurable_const

/-- The marked set is in the past of `ret 0`. -/
theorem marked_meas (hF : P.Facts lo pr M) (s : Finset (TileIndex P.q P.q)) :
    MeasurableSet[gridPast (P.ret 0)] {ω | (P.gd ω).marked = s} := by
  have h1 := hF.B_meas
  let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
  exact staticSel_meas (fun j => P.gr 11 (P.lv.st j)) (fun j => P.lv.dl * P.lv.U j) P.B h1 P.lv.J s

/-- The base matrix is in the past of `ret 0`. -/
theorem H₀_meas (hF : P.Facts lo pr M) : Measurable[gridPast (P.ret 0)] (P.H₀) := by
  classical
  have hg := hF.good_meas
  have hm := hF.marked_meas
  obtain ⟨Hrej, lev, W, Wx, ha⟩ := hF.asg
  obtain ⟨hk, hN, -, h0⟩ := hF.joins
  have h1 := fun mk => host_past P.F hk hN (sdLaw P.n) ha P.Y mk
  rw [← h0] at h1
  let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
  have h2 := choice_meas (fun ω => (P.gd ω).marked) hm
    (fun S ω => (P.As (smask P.k P.q (S.image P.tl))).host P.Y P.F ω) fun S => h1 _
  exact Measurable.ite hg h2 measurable_const

/-- The native potential is in the past of `ret 0`. -/
theorem v₀_meas (hF : P.Facts lo pr M) : Measurable[gridPast (P.ret 0)] P.v₀ := by
  rw [hF.joins.2.2.2]
  exact path_meas _ _ _

/-- The start potential is in the past of `ret 0`. -/
theorem z₀_meas (hF : P.Facts lo pr M) : Measurable[gridPast (P.ret 0)] P.z₀ := by
  classical
  have hg := hF.good_meas
  have hv := hF.v₀_meas
  let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
  refine Measurable.of_eval fun x => ?_
  exact Measurable.ite hg measurable_const (((measurable_pi_apply x).comp hv).const_mul _)

/-- Native minus reference is in the past of `ret 0`. -/
theorem Dm_meas (hF : P.Facts lo pr M) : Measurable[gridPast (P.ret 0)] (P.Dm) := by
  have hH := hF.H₀_meas
  have hv := hF.v₀_meas
  have hz := hF.z₀_meas
  let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
  refine Measurable.of_eval_matrix _ fun x z => ?_
  have h1 : ∀ f : P.Ω → Site P.L → ℝ, Measurable f →
      Measurable fun ω => (diagonal fun x => ((f ω x : ℝ) : ℂ)) x z := fun f hf => by
    simp only [diagonal_apply]
    split_ifs
    · exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp hf)
    · exact measurable_const
  have h2 : Measurable fun ω => P.H₀ ω x z := hH.eval_matrix
  have h3 : ∀ ω, P.Dm ω x z = ((P.Y : ℂ) • (hopping P.L - (P.F.E : ℂ) • 1)) x z +
      (diagonal fun x => (((P.Y * P.v₀ ω x : ℝ)) : ℂ)) x z -
      (P.H₀ ω x z + (diagonal fun x => ((P.z₀ ω x : ℝ) : ℂ)) x z) := fun ω => by
    rw [Pre.Dm, P.native_eq]; rfl
  simp only [h3]
  exact (measurable_const.add (h1 (fun ω x => P.Y * P.v₀ ω x) (Measurable.of_eval fun x =>
    ((measurable_pi_apply x).comp hv).const_mul _))).sub (h2.add (h1 _ hz))

/-- `law`. -/
theorem law (hF : P.Facts lo pr M)
    {i : ℕ} {t : ℝ} (hi : P.ret 0 ≤ i) (hin : i ≤ P.n) (hT : gridTime P.g i = t)
    (w : P.Ω → Site P.L → ℝ) (hw : ∀ ω x, w ω x = P.v₀ ω x +
      (gridX P.g (1 / P.F.K) i ω x - gridX P.g (1 / P.F.K) (P.ret 0) ω x) / P.Y) :
    Measurable w ∧ (gridMeasure (sdLaw P.n)).map w = Measure.pi fun _ : Site P.L =>
      gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-t) / P.Y) / P.F.𝔪)) := by
  obtain ⟨-, -, hm, hY, -⟩ := hF.frame
  have h1 : w = fun ω => gridX P.F.g (1 / P.F.𝔪) i ω := by
    funext ω x
    rw [hw, ← P.path_eq hY hm hF.clock.1 hi ω x, Pre.v₀, ← hF.joins.2.2.2]
  have h2 := gridX_law (ι := Site P.L) (sdLaw P.n) P.F.g (one_div_pos.2 hm)
    ⟨i, Nat.lt_succ_of_le hin⟩
  have h3 := hF.clock.1 i hi
  have h4 : gridTime P.F.g i = P.F.g.time ⟨i, Nat.lt_succ_of_le hin⟩ := by
    unfold gridTime; congr 1; ext; simp [hin]
  rw [h1]
  refine ⟨(path_meas _ _ _).mono (gridPast_le i) le_rfl, h2.trans ?_⟩
  congr 1; funext _; congr 2
  rw [← h4, h3, hT, remVar, neg_add, Real.exp_add, Real.exp_neg (Real.log P.Y), Real.exp_log hY]
  field_simp

open Classical in
/-- On the good set: symmetry, range and rows of the host of the mask and of native minus
reference. -/
private theorem good_bounds (hF : P.Facts lo pr M) {ω : P.Ω} (hω : ω ∈ P.good) :
    RealSym (P.H₀ ω) ∧ Host.RangeLe (P.H₀ ω) (M ^ 100) ∧ Host.RowSumLe (P.H₀ ω) (M ^ 100) ∧
      RealSym (P.Dm ω) ∧ Host.RangeLe (P.Dm ω) (M ^ 100) ∧
      Host.RowSumLe (P.Dm ω) (3 * M ^ 100) := by
  have hH : P.H₀ ω = (P.As (P.mask ω)).host P.Y P.F ω := by rw [Pre.H₀, ite_eq_left hω]
  obtain ⟨h1, h2, h3⟩ := hF.host ω hω.1 (P.mask ω)
  rw [← hH] at h1 h2 h3
  have hq : 1 ≤ P.q := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hR := hF.resid ω hω.1 (P.mask ω) fun a => by
    let A : Tl P.q := (⟨_, (Host.tileOf_spec (L := P.k) hq ((a.1.val : ℕ) : ZMod P.k)).1⟩,
      ⟨_, (Host.tileOf_spec (L := P.k) hq ((a.2.val : ℕ) : ZMod P.k)).1⟩)
    exact (cost_dom P.F natD hF.price.1 P.q P.As _ A a ⟨rfl, rfl⟩ ω).trans (hω.2 A)
  have hN : natMat P.Y P.F (natD ω) = ctNative P.Y P.F.E (P.v₀ ω) := by
    rw [P.native_eq]
    ext x z
    have e : gridX P.F.g (1 / P.F.𝔪) (P.F.k P.F.N) (ptOf (natD ω)) = P.v₀ ω := rfl
    simp only [natMat, e, respHam', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      smul_eq_mul]
    by_cases h : x = z
    · subst h; simp; ring
    · simp [h]
  have hz : P.z₀ ω = 0 := by funext x; simp only [Pre.z₀, hω, ite_true, Pi.zero_apply]
  have hDm : P.Dm ω = natMat P.Y P.F (natD ω) - P.H₀ ω := by
    rw [Pre.Dm, hN, hz]
    congr 1
    ext x z; simp [respHam']
  obtain ⟨n1, n2⟩ : Host.RangeLe (natMat P.Y P.F (natD ω)) (M ^ 100) ∧
      Host.RowSumLe (natMat P.Y P.F (natD ω)) (2 * M ^ 100) := by
    unfold Residuals at hR
    obtain ⟨e1, -, -, e4⟩ := hR
    let c := (P.As (P.mask ω)).c
    let Z : Finset (ℕ × (Site P.L ⊕ Site P.np)) :=
      (Finset.range (P.F.N + 1) ×ˢ Finset.univ).filter
        fun p => p.2 ∈ Finset.univ.image (c.cell p.1)
    have h5 := e4 Z fun p hp => Nat.lt_succ_iff.1
      (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1)
    have h6 : ∑ p ∈ Z, (P.As (P.mask ω)).res P.F natD ω p.1 p.2 =
        ∑ j ∈ Finset.range (P.F.N + 1), ∑ q ∈ Finset.univ.image (c.cell j),
          (P.As (P.mask ω)).res P.F natD ω j q :=
      Finset.sum_finset_product Z _ _ fun p => by simp [Z]
    have h7 : (P.As (P.mask ω)).host P.Y P.F ω + ((P.Y / P.F.m.im : ℝ) : ℂ) •
        (∑ p ∈ Z, (P.As (P.mask ω)).res P.F natD ω p.1 p.2).map Complex.ofReal =
        natMat P.Y P.F (natD ω) := by
      rw [h6, eq_comm, ← sub_eq_iff_eq_add', e1]
      congr!
    rw [← h7]
    exact h5
  have hsN : RealSym (natMat P.Y P.F (natD ω)) := by
    rw [hN, P.native_eq]
    obtain ⟨a1, a2⟩ := P.shift_sym P.Y P.F.E
    refine ⟨a1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x =>
      Complex.conj_ofReal _)), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, a2, diagonal_apply]
    split_ifs <;> simp
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [hDm]
    exact ⟨hsN.1.sub h1.1, fun x z => by rw [Matrix.sub_apply, Complex.sub_im, hsN.2, h1.2,
      sub_zero]⟩
  · intro x z hx
    rw [hDm, Matrix.sub_apply, n1 x z hx, h2 x z hx, sub_zero]
  · intro x
    calc ∑ z, ‖P.Dm ω x z‖ ≤ ∑ z, (‖natMat P.Y P.F (natD ω) x z‖ + ‖P.H₀ ω x z‖) :=
          Finset.sum_le_sum fun z _ => by rw [hDm, Matrix.sub_apply]; exact norm_sub_le _ _
      _ ≤ 2 * M ^ 100 + M ^ 100 := by
          rw [Finset.sum_add_distrib]; exact add_le_add (n2 x) (h3 x)
      _ = _ := by ring

/-- The legs up to `Jt`: the base matrix of leg `i ≤ Jt` is the host plus `Δ_S` for the
union `S` of the accepted components, which are disjoint; its rows are at most `M^{101}`. -/
theorem legs_head (hF : P.Facts lo pr M)
    (R : LegRun P.L P.n (Sd P.n)) (hR : R.OK) (h0 : R.leg 0 = P.r₀)
    (hret : R.ret = P.ret) (hc : CompGen R P.rs P.gd P.lv.θ P.lv.Jt) :
    ∀ i ≤ P.lv.Jt, ∀ ω, BaseMat ((R.leg i).H0 ω) lo.aH ((P.L : ℝ) ^ 2) ∧
      HopRange ((R.leg i).H0 ω) (P.F.K ^ (2 * lo.D₂)) := by
  intro i hi ω
  have _ := hret
  obtain ⟨S, hS, -⟩ := hostRun_accept hR hc ω i hi
  have h00 : (R.leg 0).H0 ω = P.H₀ ω := by rw [h0]; rfl
  rw [hS, h00]
  have hM : 25 ≤ M := hF.base.2
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have h100 : (1 : ℝ) ≤ M ^ (100 : ℕ) := one_le_pow₀ hM1
  have h102 : ∀ a : ℝ, a ≤ M * M → a * M ^ (100 : ℕ) ≤ M ^ (102 : ℕ) := fun a ha => by
    rw [show M ^ (102 : ℕ) = M * M * M ^ (100 : ℕ) by ring]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbig : 4 * M ^ (100 : ℕ) ≤ M ^ (102 : ℕ) := h102 4 (by nlinarith)
  have hbig' : M * 8 ≤ M ^ (102 : ℕ) := by
    have h1 := h102 (M * 8) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h100 (by linarith : (0 : ℝ) ≤ M * 8)
    linarith
  obtain ⟨Z, r, hZ, hr, hs, hrg, hrw⟩ : ∃ Z r : ℝ, Z ≤ M ^ (102 : ℕ) ∧ r ≤ M ^ (102 : ℕ) ∧
      RealSym (P.H₀ ω + (P.rs ω).Δ S) ∧ Host.RangeLe (P.H₀ ω + (P.rs ω).Δ S) Z ∧
      Host.RowSumLe (P.H₀ ω + (P.rs ω).Δ S) r := by
    by_cases hω : ω ∈ P.good
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hF.good_bounds hω
      exact ⟨_, _, by linarith, by linarith, hostRun_base g4 g1 g5 g2 g6 g3⟩
    · have hD := P.Dm_bad hω
      have hH : P.H₀ ω = (P.Y : ℂ) • (hopping P.L - (P.F.E : ℂ) • 1) := by
        rw [Pre.H₀, ite_eq_right hω]
      have hY := hF.frame.2.2.2.1.le
      obtain ⟨a1, a2⟩ := hostRun_shift (L := P.L) (E := P.F.E) hY (by linarith : (4 : ℝ) ≤ M)
      have hD1 : RealSym (P.Dm ω) := by
        rw [hD]; exact ⟨Matrix.isHermitian_zero, fun _ _ => rfl⟩
      have hD2 : Host.RangeLe (P.Dm ω) M := by rw [hD]; exact fun _ _ _ => rfl
      have hD3 : Host.RowSumLe (P.Dm ω) 0 := by rw [hD]; exact fun _ => by simp
      have hu : |P.F.E| ≤ 4 := by rw [hF.frame.1]; exact hF.size.1
      refine ⟨_, _, ?_, ?_, hostRun_base hD1 (hH ▸ P.shift_sym _ _) hD2 (hH ▸ a1) hD3 (hH ▸ a2)⟩
      · linarith
      · have := hF.powers.2.1
        have h8 : P.Y * (4 + |P.F.E|) ≤ M * 8 := by
          refine mul_le_mul this (by linarith) (by positivity) (by linarith)
        linarith
  have hr0 : 0 ≤ r := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hrw 0)
  have hV : r ≤ ((P.L : ℝ) ^ 2) ^ lo.aH := by
    have h1 := hF.size.2
    have h2 : 1 ≤ (P.L : ℝ) ^ 2 := by linarith
    calc r ≤ (P.L : ℝ) ^ 2 := hr.trans h1
      _ = ((P.L : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2 hF.consts.2.2.2.2.2
  refine ⟨⟨hs, fun f => ?_⟩, fun x z hx => hrg x z (hZ.trans_lt (hF.powers.1.trans_lt hx)),
    fun x => ?_⟩
  · refine (transferSquares_schur _ r hr0 hrw (fun z => ?_) f).trans ?_
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hrw z)
      rw [← hs.1.apply x z, norm_star]
    · gcongr
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => norm_nonneg _).trans ((hrw x).trans (hr.trans hF.powers.1))

/-- The same for every leg: with `nc i = 0` for `i ≥ Jt` the base matrix does not change. -/
theorem legs_all (hF : P.Facts lo pr M)
    (R : LegRun P.L P.n (Sd P.n)) (hR : R.OK) (h0 : R.leg 0 = P.r₀)
    (hret : R.ret = P.ret) (hc : CompGen R P.rs P.gd P.lv.θ P.lv.Jt) (i : ℕ) (ω : P.Ω) :
    BaseMat ((R.leg i).H0 ω) lo.aH ((P.L : ℝ) ^ 2) ∧
      HopRange ((R.leg i).H0 ω) (P.F.K ^ (2 * lo.D₂)) := by
  rcases le_total i P.lv.Jt with h | h
  · exact hF.legs_head R hR h0 hret hc i h ω
  · induction i, h using Nat.le_induction with
    | base => exact hF.legs_head R hR h0 hret hc _ le_rfl ω
    | succ i hi ih =>
      have : (R.leg (i + 1)).H0 ω = (R.leg i).H0 ω := by
        rw [hR.2.2.2.2.1 i ω, LegRun.Δacc, hc.2.1 i hi]
        simp
      rw [this]
      exact ih

/-- `RunHyps` for every leg. -/
theorem hyps (hF : P.Facts lo pr M) (R : LegRun P.L P.n (Sd P.n)) (hR : R.OK) (h0 : R.leg 0 = P.r₀)
    (hret : R.ret = P.ret) (hc : CompGen R P.rs P.gd P.lv.θ P.lv.Jt) :
    ∃ Ng : ℝ, ∀ i, RunHyps (R.leg i) lo.gp lo.aH Ng pr.N0 pr.AF lo.pow := by
  classical
  obtain ⟨⟨Ng, hg⟩, hp⟩ := hF.grid
  have hall := hF.legs_all R hR h0 hret hc
  obtain ⟨-, r2, r3, r4, r5, r6⟩ := hR
  refine ⟨Ng, fun i => ?_⟩
  have hcom : (R.leg i).gp = lo.gp ∧ (∀ ω, BaseMat ((R.leg i).H0 ω) lo.aH ((P.L : ℝ) ^ 2)) ∧
      GridSizes P.L (R.leg i).γ (R.leg i).g Ng (R.leg i).x pr.N0 pr.AF lo.pow ∧
      |(R.leg i).E| ≤ 4 ∧ gridTime (R.leg i).g P.n ≤ pVol P.L := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := r3 i
    refine ⟨?_, fun ω => (hall i ω).1, ?_, ?_, ?_⟩
    · rw [a3, h0]; exact hF.consts.2.2.1
    · rw [a2, a4, a5, h0]; exact hg
    · rw [a1, h0]; simp [Pre.r₀]
    · rw [a4, h0]; exact hp
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcom
  suffices h : Measurable[gridPast (R.leg i).k₀] (R.leg i).H0 ∧
      Measurable[gridPast (R.leg i).k₀] (R.leg i).z₀ from
    ⟨c1, ⟨h.1, fun ω => (c2 ω).1⟩, h.2, c2, c3, c4, c5⟩
  clear c1 c2 c3 c4 c5
  induction i with
  | zero => rw [h0]; exact ⟨hF.H₀_meas, hF.z₀_meas⟩
  | succ i ih =>
    have hle : R.ret i ≤ R.ret (i + 1) := by
      rw [hret]; exact hF.joins.2.2.1.monotone (Nat.le_succ i)
    have hrun : RunHyps (R.leg i) lo.gp lo.aH Ng pr.N0 pr.AF lo.pow := by
      obtain ⟨a1, a2, a3, a4, a5⟩ := r3 i
      refine ⟨by rw [a3, h0]; exact hF.consts.2.2.1, ⟨ih.1, fun ω => (hall i ω).1.1⟩, ih.2,
        fun ω => (hall i ω).1, by rw [a2, a4, a5, h0]; exact hg, by rw [a1, h0]; simp [Pre.r₀],
        by rw [a4, h0]; exact hp⟩
    have hst := (run_adapted lo.gp lo.aH lo.pow P.L P.n (Sd P.n) (R.leg i) Ng pr.N0 pr.AF
      (fun _ _ => 0) (R.ret (i + 1) - R.ret i) hrun measurable_const).1
    rw [r2 i, Nat.add_sub_cancel' hle] at hst
    rw [r2 i] at ih
    rw [r2 (i + 1)]
    have e1 : (R.leg (i + 1)).z₀ = fun ω => ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 :=
      funext (r6 i)
    have e2 : (R.leg (i + 1)).H0 = fun ω => (R.leg i).H0 ω + ∑ c ∈ Finset.range (R.nc i),
        if R.acc i c ω then R.comp i c ω else 0 := by
      funext ω
      rw [r5 i ω, LegRun.Δacc, Finset.sum_filter]
    refine ⟨?_, by rw [e1]; exact hst⟩
    have h1 := ih.1.mono (gridPast_mono hle) le_rfl
    have h2 := r4 i
    rw [e2]
    let _ : MeasurableSpace P.Ω := gridPast (R.ret (i + 1))
    refine h1.add (Finset.measurable_sum _ fun c _ => ?_)
    exact Measurable.ite (h2 c).2 (h2 c).1 measurable_const

/-- On the good set the first leg starts from the response of the host of the mask at any positive
root of it, and the root has the bounds of `entrance`. -/
theorem start_state (hF : P.Facts lo pr M)
    (R : LegRun P.L P.n (Sd P.n)) (h0 : R.leg 0 = P.r₀) {ω : P.Ω}
    (hω : ω ∈ P.good) : ∃ ν : Site P.L → ℂ,
    (∀ ν', IsPositiveRoot ((P.As (P.mask ω)).host P.Y P.F ω) 0 (P.F.bo P.Y) ν' → ν' = ν) ∧
    R.datAt ω 0 (R.ret 0) = Host.resp P.F.K (P.F.bo P.Y) ((P.As (P.mask ω)).host P.Y P.F ω) ν ∧
    let d := Host.resp P.F.K (P.F.bo P.Y) ((P.As (P.mask ω)).host P.Y P.F ω) ν
    (∀ R, (P.toCen pr R).LowAt lo (1 / 4) pr.cv (gridTime P.g (P.ret 0)) P.G0 d) ∧
    EntranceHigh d pr.k pr.H₁ P.G0 ∧ (∀ x, ‖d.ν x - P.F.m / (P.Y : ℂ)‖ ≤ pr.cv) ∧
    LowC11 pr.H₁ d := by
  obtain ⟨ν, q, hq, h1, h2, h3⟩ := hF.low ω hω (P.mask ω)
  have hH : P.H₀ ω = (P.As (P.mask ω)).host P.Y P.F ω := by
    simp only [Pre.H₀, hω, ite_true]
  have hs := (hF.host ω hω.1 (P.mask ω)).1
  have hβ : 0 < P.F.bo P.Y := by
    rw [hF.bo_eq]; exact mul_pos (one_div_pos.2 hF.K_pos) (Real.exp_pos _)
  refine ⟨ν, fun ν' h => positiveRoot_unique hs.1 hs.2 hβ hq h1 h2 h, ?_, h3⟩
  rw [← hH] at h1 h2 hs ⊢
  rw [hF.bo_eq] at h1 h2 ⊢
  exact P.dat_zero R h0 hF.K_pos hω hs hq h1 h2

/-- `ℓ ≥ 1` at every node. -/
theorem ell_one (hF : P.Facts lo pr M) (i : ℕ) : 1 ≤ Spatial.ellAt P.F.K (gridTime P.g i) := by
  have h1 : 0 ≤ gridTime P.g i := by
    rw [← P.g.time_zero]; exact P.g.strictMono.monotone (Fin.zero_le _)
  have h2 := Real.one_le_exp (show 0 ≤ gridTime P.g i / 2 by linarith)
  have h3 := hF.frame.2.2.2.2
  unfold Spatial.ellAt
  nlinarith

end Pre.Facts

end Anderson2D.Inner
