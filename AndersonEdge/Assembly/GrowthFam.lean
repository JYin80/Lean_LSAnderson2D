module

public import AndersonEdge.Assembly.GrowthEvo

/-!
# The candidates of the path

§38.1 [sub:growth-1] on the path of §43 [sec:joint]: one candidate for every set of tiles of the
family after (31.10) [eq:R10], with the weights and the sites of §36 [sec:centers], and the covers
by
supertiles and by the parts of the earlier levels. They satisfy the hypotheses of Lemma 26
[lem:volume] on a candidate.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The distance on the torus is symmetric. -/
theorem torusDist_symm {l : ℕ} (x y : Site l) :
    AndersonEdge.torusDist x y = AndersonEdge.torusDist y x := by
  unfold AndersonEdge.torusDist AndersonEdge.cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

section Tiles

variable {α : Type*} [Fintype α]

open Classical in
/-- The static selection is a function of the past if the charges are. -/
theorem staticSel_meas {Ω : Type*} {m : MeasurableSpace Ω} (G : ℕ → SimpleGraph α)
    (θ : ℕ → ℝ) {B : Ω → α → ℝ} (hB : ∀ a, Measurable[m] fun ω => B ω a) (i : ℕ) :
    ∀ X : Finset α, MeasurableSet[m] {ω | staticSel G (B ω) θ i = X} := by
  -- a finite set is known when its elements are known
  have key : ∀ F : Ω → Finset α, (∀ x, MeasurableSet[m] {ω | x ∈ F ω}) →
      ∀ X : Finset α, MeasurableSet[m] {ω | F ω = X} := by
    intro F hF X
    have e : {ω | F ω = X} = ⋂ x : α, {ω | x ∈ F ω ↔ x ∈ X} := by
      ext ω; simp [Finset.ext_iff]
    rw [e]
    refine MeasurableSet.iInter fun x => ?_
    by_cases hx : x ∈ X
    · simpa [hx] using hF x
    · have h : {ω | x ∈ F ω ↔ x ∈ X} = {ω | x ∈ F ω}ᶜ := by ext ω; simp [hx]
      rw [h]; exact (hF x).compl
  induction i with
  | zero =>
    refine key _ fun x => ?_
    have h : {ω | x ∈ staticSel G (B ω) θ 0} = {ω | 0 < B ω x} := by ext ω; simp [staticSel]
    rw [h]; exact measurableSet_lt measurable_const (hB x)
  | succ i ih =>
    refine key _ fun x => ?_
    have h : {ω | x ∈ staticSel G (B ω) θ (i + 1)} = ⋃ X : Finset α,
        {ω | staticSel G (B ω) θ i = X} ∩
          {ω | x ∈ X ∧ θ (i + 1) < compWeight (G (i + 1)) X (B ω) x} := by
      ext ω; simp [staticSel]
    rw [h]
    refine MeasurableSet.iUnion fun X => (ih X).inter ?_
    by_cases hx : x ∈ X
    · have h2 : Measurable[m] fun ω => compWeight (G (i + 1)) X (B ω) x := by
        unfold compWeight
        exact Finset.measurable_sum _ fun a _ => hB a
      simpa [hx] using measurableSet_lt measurable_const h2
    · simp [hx]

/-- The graph of a level for a given marked set. -/
def markedGraph (Λ : LevelData) (ds : α → α → ℝ) (M : Finset α) (i : ℕ) : SimpleGraph α :=
  distGraph ds (Real.exp (10 * Λ.time i)) ⊔ SimpleGraph.fromRel fun x y =>
    i ≤ Λ.ord ∧ x ∈ M ∧ y ∈ M ∧ ds x y ≤ Real.exp (11 * Λ.time i)

/-- The graph of the actual process depends on the charges through the marked set only. -/
theorem markedGraph_eq (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (i : ℕ) :
    markedGraph Λ ds (markedTiles Λ ds B) i = actGraph Λ ds B i := by
  unfold markedGraph actGraph; rfl

open Classical in
/-- The cover of §38.3 [sub:growth-3] on the interval `k`: single supertiles through `T₁`, then the
parts of the previous level. -/
def tileCover (Λ : LevelData) (ds : α → α → ℝ) (M S : Finset α) (jT k : ℕ) : Finset (Finset α) :=
  if k ≤ jT then S.map ⟨fun a => {a}, Finset.singleton_injective⟩ else partsIn (markedGraph Λ ds M
    (k - jT)) S

open Classical in
/-- The member of the cover that contains a tile. -/
def coverPart (Λ : LevelData) (ds : α → α → ℝ) (M S : Finset α) (jT k : ℕ) (a : α) : Finset α :=
  if k ≤ jT then {a} else partOf (markedGraph Λ ds M (k - jT)) S a

omit [Fintype α] in
/-- A tile of the set lies in its part, and the part belongs to the cover. -/
theorem coverPart_mem (Λ : LevelData) (ds : α → α → ℝ) (M S : Finset α) (jT k : ℕ) {a : α}
    (ha : a ∈ S) : a ∈ coverPart Λ ds M S jT k a ∧
      coverPart Λ ds M S jT k a ∈ tileCover Λ ds M S jT k := by
  classical
  unfold coverPart tileCover
  split_ifs with h
  · exact ⟨Finset.mem_singleton_self a, (Finset.mem_map' _).2 ha⟩
  · refine ⟨?_, ?_⟩
    · unfold partOf
      exact Finset.mem_filter.2 ⟨ha, ha, ha, SimpleGraph.Reachable.refl _⟩
    · unfold partsIn; exact Finset.mem_image_of_mem _ ha

/-- The number of the members of the cover. -/
theorem tileCover_card {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (Λ : LevelData)
    (ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ) (B : TileIndex n₁ n₂ → ℝ)
    (S : Finset (TileIndex n₁ n₂)) (jT k : ℕ) :
    (tileCover Λ ds (markedTiles Λ ds B) S jT k).card = coverNum Λ ds B S jT k := by
  classical
  unfold tileCover coverNum
  split_ifs with h
  · exact Finset.card_map _
  · rw [markedGraph_eq]; rfl

open Classical in
/-- The number of an element of a finite set. -/
def finCode {β : Type*} (P : Finset β) (x : β) : ℕ :=
  if h : x ∈ P then (P.equivFin ⟨x, h⟩ : ℕ) else 0

/-- The numbers of the elements are below the cardinality, and they are different. -/
theorem finCode_facts {β : Type*} (P : Finset β) : (∀ x ∈ P, finCode P x < P.card) ∧
    ∀ x ∈ P, ∀ y ∈ P, finCode P x = finCode P y → x = y := by
  classical
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_⟩
  · unfold finCode; rw [dite_eq_left hx]; exact Fin.isLt _
  · unfold finCode at h
    rw [dite_eq_left hx, dite_eq_left hy] at h
    have := P.equivFin.injective (Fin.ext h)
    exact congrArg Subtype.val this

end Tiles

/-- The bound of the number of parts on the interval `k` before rounding, (31.12) [eq:R12]. -/
def partBound (CA T u : ℝ) (jT : ℕ) (o : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ jT then CA * (T / actFloor u)
  else 2 * CA * min (T / actFloor u) (T * Real.log u ^ 2 / o (k - 1))

/-- The number of parts on the interval `k`, a function of the constants only. -/
def partCap (CA T u : ℝ) (jT : ℕ) (o : ℕ → ℝ) (k : ℕ) : ℕ := max 1 ⌊partBound CA T u jT o k⌋₊

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The scalar of the path: `Re m₀` in the fine case and zero in the literal case, §38.1
[sub:growth-1]. -/
def AsmPath.gRe (Q : AsmPath l kt n Ωs) (H : HostPar) : ℝ :=
  if H.h < Real.exp (-sizeCut H.u) then Q.m₀.re else 0

/-- A tile of `S` near the nominal site of the label `j`. -/
def AsmPath.NomNear (Q : AsmPath l kt n Ωs) (H : HostPar) (κ : ℝ) (S : Finset (TileIndex kt kt))
    (j : Fin (Q.Y.num S)) (a : TileIndex kt kt) : Prop :=
  a ∈ S ∧ ∃ z ∈ Q.Fa a, H.h * torusDist (Q.Y.nom S j) z ≤ H.u ^ 2 + 2 * H.u ^ κ + 4

open Classical in
/-- The tile of a label. -/
def AsmPath.labTile (Q : AsmPath l kt n Ωs) (H : HostPar) (κ : ℝ) (S : Finset (TileIndex kt kt))
    (j : Fin (Q.Y.num S)) : TileIndex kt kt :=
  if h : ∃ a, Q.NomNear H κ S j a then h.choose else 0

/-- What a candidate keeps at `s_w`: the family of weights, the distinct nominal sites near the
tiles, the number of tiles, and the number of parts of the later covers. -/
structure AsmPath.CandStart (Q : AsmPath l kt n Ωs) (H : HostPar) (κ C₁ : ℝ) (jT N : ℕ) (m : ℕ → ℕ)
    (S : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The weights and the scalar. -/
  fam : LabelFam C₁ H.u (Q.Y.wt S ω) (Q.gRe H)
  /-- The nominal sites are distinct. -/
  inj : Function.Injective (Q.Y.nom S)
  /-- They are near the tiles. -/
  near : ∀ j, ∃ a, Q.NomNear H κ S j a
  /-- The number of tiles. -/
  size : (S.card : ℝ) ≤ H.u
  /-- The number of parts. -/
  parts : ∀ i, 1 ≤ i → i < N → (tileCover (schedLevels H.u Q.τ) Q.ds
    (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω)) S jT i).card ≤ m i

/-- What a candidate keeps from `i` on: distinct selected sites near the nominal ones. -/
def AsmPath.CandSites (Q : AsmPath l kt n Ωs) (H : HostPar) (S : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  Function.Injective (Q.Y.site S ω) ∧
    ∀ j, H.h * torusDist (Q.Y.site S ω j) (Q.Y.nom S j) ≤ 4

open Classical in
/-- **The candidate of a set `S` of tiles**, §38.1 [sub:growth-1]: the labels, the weights and the
scalar of §36 [sec:centers], the nominal sites before `i` and the selected sites from `i` on. -/
def AsmPath.cand (Q : AsmPath l kt n Ωs) (H : HostPar) (κ C₁ : ℝ) (jI jT N : ℕ) (m : ℕ → ℕ)
    (hm : ∀ k, 1 ≤ m k) (S : Finset (TileIndex kt kt)) : GrowthCand l n Ωs where
  N := Q.Y.num S
  g := Q.gRe H
  w := Q.Y.wt S
  x k ω := if k < jI then Q.Y.nom S else Q.Y.site S ω
  m := m
  pt k ω j := ⟨min (finCode (tileCover (schedLevels H.u Q.τ) Q.ds
      (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω)) S jT k)
      (coverPart (schedLevels H.u Q.τ) Q.ds
        (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω)) S jT k (Q.labTile H κ S j))) (m k - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (hm k) one_pos)⟩
  nbhd ω := Finset.univ.image (Q.Y.nom S) ∪ Finset.univ.image (Q.Y.site S ω)
  alive k := {ω | Q.CandStart H κ C₁ jT N m S ω ∧ (jI ≤ k → Q.CandSites H S ω)}

/-- The set of the weights that form a family is measurable. -/
theorem labelFam_meas (C₁ u g : ℝ) (N : ℕ) :
    MeasurableSet {v : Fin N → ℝ | LabelFam C₁ u v g} := by
  have e : {v : Fin N → ℝ | LabelFam C₁ u v g} = (⋂ j, {v | 0 < v j}) ∩
      {v | ∑ j, v j ≤ u ^ (1.1 : ℝ)} ∩ {_v | Real.log N ≤ C₁ * (Real.log u + sizeCut u)} ∩
        {_v | |g| ≤ u ^ C₁} ∩
          ((⋂ j, {v | v j ≤ u ^ C₁ * Real.exp (-listCost u)}) ∪ {_v | g = 0}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨⟨h.pos, h.total⟩, h.count⟩, h.scalar⟩, h.case⟩,
      fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine ((((MeasurableSet.iInter fun j => ?_).inter ?_).inter ?_).inter ?_).inter
    ((MeasurableSet.iInter fun j => ?_).union ?_)
  · exact measurableSet_lt measurable_const (measurable_pi_apply j)
  · exact measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
      measurable_const
  · exact MeasurableSet.const _
  · exact MeasurableSet.const _
  · exact measurableSet_le (measurable_pi_apply j) measurable_const
  · exact MeasurableSet.const _

/-- The diameter bound of §38.3 [sub:growth-3] in powers of `u`. -/
theorem diam_power {κ C₁ u v s : ℝ} (hκ : 0 ≤ κ) (hC : κ + 4 ≤ C₁) (hu : 6 ≤ u) (hv : 0 ≤ v)
    (hs : s ≤ u) :
    2 * (u ^ 2 + 2 * u ^ κ + 4) + 2 * u ^ κ + s * (Real.exp (11 * v) + u ^ κ) + 8 ≤
      u ^ C₁ * Real.exp (12 * v) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = u ^ κ := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact Real.one_le_rpow hu1 hκ
  have hq : p * u ^ 4 ≤ u ^ C₁ := by
    rw [hp, ← Real.rpow_natCast u 4, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; exact hC)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (12 * v) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  have hE2 : Real.exp (11 * v) ≤ E := by rw [hE]; exact Real.exp_le_exp.2 (by linarith)
  rw [← hp, ← hE]
  have h1 : s * (Real.exp (11 * v) + p) ≤ u * (E + p) :=
    mul_le_mul hs (by linarith) (by positivity) hu0.le
  have h2 : u * (E + p) ≤ 2 * u * (p * E) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hE1)]
  have h3 : 1 ≤ p * E := one_le_mul_of_one_le_of_one_le hp1 hE1
  have h4 : p ≤ p * E := le_mul_of_one_le_right (by linarith) hE1
  have h5 : 2 * (u ^ 2 + 2 * p + 4) + 2 * p + 8 ≤ (2 * u ^ 2 + 22) * (p * E) := by
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 h3)]
  have h6 : 2 * u ^ 2 + 22 + 2 * u ≤ u ^ 4 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2
    hu)]
  calc _ ≤ (2 * u ^ 2 + 22 + 2 * u) * (p * E) := by linarith
    _ ≤ u ^ 4 * (p * E) := mul_le_mul_of_nonneg_right h6 (by linarith)
    _ = p * u ^ 4 * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (by linarith)

/-- **The hypotheses of Lemma 26 [lem:volume] on the candidates hold on the path**: they are the
fields for charges, `tiles` and `centers` of `Ok`, and the numbers of parts are functions of the
constants. The diameter of a part contains the side of a tile, a power of `u` that is fixed with the
path. -/
theorem cand_ok {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {A₀ κ a ε N0 AF D : ℝ}
    {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hκ : 0 ≤ κ) {C₁ : ℝ} (hC : κ + 4 ≤ C₁)
    (hu : 6 ≤ H.u) {C₀ R : ℝ} {jI jT : ℕ} {ob : ℕ → ℕ} (hob : Q.ObsGrid H C₀ R jI jT ob)
    {N : ℕ} (hN : N ≤ obsLast jT) (L : ℕ → Leg l n Ωs)
    (hL : ∀ k < N, (L (obsStage jI jT k)).k₀ = Q.nd (obsStage jI jT k)) (hN0 : 0 < N)
    (ho : ∀ k ≤ obsLast jT, 0 ≤ physTime Q.g H.h (ob k)) {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k)
    (hmu : ∀ k, 1 ≤ k → k < N → (m k : ℝ) ≤ H.u) (S : Finset (TileIndex kt kt)) :
    (Q.cand H κ C₁ jI jT N m hm S).Ok (Q.evo H jI jT N ob L) C₁ H.u := by
  classical
  obtain ⟨h1, h2, -⟩ := hob.times.insert
  obtain ⟨St, hSt⟩ := hQ.centers
  -- the nodes
  have hnode : ∀ k < N, (Q.evo H jI jT N ob L).node k = ob k := by
    intro k hk
    have h3 := (obs_nodes hob (lt_of_lt_of_le hk hN)).1
    change (L (obsStage jI jT k)).k₀ + (ob k - Q.nd (obsStage jI jT k)) = ob k
    rw [hL k hk]; omega
  have hpast0 : ∀ k < N, (gridPast (Q.nd 0) : MeasurableSpace (GridSpace (Site l) n Ωs)) ≤
      gridPast ((Q.evo H jI jT N ob L).node k) := fun k hk => by
    rw [hnode k hk, ← hob.warm]
    exact gridPast_mono (hob.le (Nat.zero_le _) (hk.le.trans hN))
  have hpast1 : ∀ k < N, jI ≤ k → (gridPast (Q.nd 1) : MeasurableSpace (GridSpace (Site l) n Ωs)) ≤
      gridPast ((Q.evo H jI jT N ob L).node k) := fun k hk hk' => by
    rw [hnode k hk, ← hob.insert]
    exact gridPast_mono (hob.le hk' (hk.le.trans hN))
  -- the weights, the sites and the marked set
  have hw : Measurable[gridPast (Q.nd 0)] (Q.Y.wt S) :=
    @measurable_pi_iff _ _ _ (gridPast (Q.nd 0)) _ _ |>.2 fun j => (hSt.meas S j).2
  have hx : Measurable[gridPast (Q.nd 1)] (Q.Y.site S) :=
    @measurable_pi_iff _ _ _ (gridPast (Q.nd 1)) _ _ |>.2 fun j => (hSt.meas S j).1
  have hM : ∀ X : Finset (TileIndex kt kt), MeasurableSet[gridPast (Q.nd 0)]
      {ω | markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) = X} := by
    unfold markedTiles staticSet
    exact staticSel_meas _ _ hQ.charge.1 _
  -- a function of the marked set is known at `s_w`
  have hfac : ∀ (P : Finset (TileIndex kt kt) → Prop), MeasurableSet[gridPast (Q.nd 0)]
      {ω | P (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω))} := by
    intro P
    have e : {ω | P (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω))} =
        ⋃ X ∈ {X | P X}, {ω | markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) = X} := by
      ext ω; simp
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun X _ => hM X
  refine ⟨hw.mono (hpast0 0 hN0) le_rfl, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k _ ω hω => ⟨hω.1, fun h => hω.2 (h.trans (Nat.le_succ k))⟩, fun ω hω => hω.1.fam,
    fun k hk ω hω => ?_, fun k hk ω hω j j' hj => ?_, hmu⟩
  · -- the sites
    change Measurable[gridPast ((Q.evo H jI jT N ob L).node k)] fun ω => if k < jI then Q.Y.nom S
      else Q.Y.site S ω
    by_cases h : k < jI
    · simp only [h, ite_true]
      exact @measurable_const _ _ _ (gridPast ((Q.evo H jI jT N ob L).node k)) _
    · simp only [h, ite_false]; exact hx.mono (hpast1 k hk (Nat.not_lt.1 h)) le_rfl
  · -- the covers
    refine Measurable.mono ?_ (hpast0 k ((Nat.lt_succ_self k).trans hk)) le_rfl
    refine @measurable_pi_iff _ _ _ (gridPast (Q.nd 0)) _ _ |>.2 fun j => ?_
    refine @measurable_to_countable' _ _ _ _ (gridPast (Q.nd 0)) _ fun i => ?_
    exact hfac fun X => (⟨min (finCode (tileCover (schedLevels H.u Q.τ) Q.ds X S jT (k + 1))
      (coverPart (schedLevels H.u Q.τ) Q.ds X S jT (k + 1) (Q.labTile H κ S j))) (m (k + 1) - 1),
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (hm (k + 1)) one_pos)⟩ :
          Fin (m (k + 1))) = i
  · -- the survival
    have hA : MeasurableSet[gridPast (Q.nd 0)] {ω | Q.CandStart H κ C₁ jT N m S ω} := by
      have e : {ω | Q.CandStart H κ C₁ jT N m S ω} =
          (Q.Y.wt S ⁻¹' {v | LabelFam C₁ H.u v (Q.gRe H)}) ∩
          {_ω | Function.Injective (Q.Y.nom S) ∧ (∀ j, ∃ a, Q.NomNear H κ S j a) ∧
            (S.card : ℝ) ≤ H.u} ∩
          {ω | ∀ i, 1 ≤ i → i < N → (tileCover (schedLevels H.u Q.τ) Q.ds
            (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω)) S jT i).card ≤ m i} := by
        ext ω
        exact ⟨fun h => ⟨⟨h.fam, h.inj, h.near, h.size⟩, h.parts⟩,
          fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩⟩
      rw [e]
      exact ((hw (labelFam_meas _ _ _ _)).inter (MeasurableSet.const _)).inter
        (hfac fun X => ∀ i, 1 ≤ i → i < N → (tileCover (schedLevels H.u Q.τ) Q.ds X S jT i).card ≤
          m i)
    change MeasurableSet[gridPast ((Q.evo H jI jT N ob L).node k)] ({ω | Q.CandStart H κ C₁ jT N m
      S ω} ∩
      {ω | jI ≤ k → Q.CandSites H S ω})
    refine (hpast0 k hk _ hA).inter ?_
    by_cases h : jI ≤ k
    · simp only [h, true_imp_iff]
      refine hpast1 k hk h _ (hx (t := {x | Function.Injective x ∧
        ∀ j, H.h * torusDist (x j) (Q.Y.nom S j) ≤ 4}) ?_)
      exact (Set.to_countable _).measurableSet
    · simp only [h, false_imp_iff]; exact MeasurableSet.univ
  · -- the sites of an interval
    obtain ⟨hω1, hω2⟩ := hω
    change Function.Injective (if k < jI then Q.Y.nom S else Q.Y.site S ω) ∧
      ∀ j, (if k < jI then Q.Y.nom S else Q.Y.site S ω) j ∈
        Finset.univ.image (Q.Y.nom S) ∪ Finset.univ.image (Q.Y.site S ω)
    by_cases h : k < jI
    · rw [ite_eq_left h]
      exact ⟨hω1.inj, fun j => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ
        _))⟩
    · rw [ite_eq_right h]
      exact ⟨(hω2 (Nat.not_lt.1 h)).1,
        fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  · -- the diameter of a part
    obtain ⟨hω1, hω2⟩ := hω
    have hk1 : k < N := (Nat.lt_succ_self k).trans hk
    set M := markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) with hMd
    set P := tileCover (schedLevels H.u Q.τ) Q.ds M S jT (k + 1) with hP
    have htile : ∀ i, Q.NomNear H κ S i (Q.labTile H κ S i) := fun i => by
      unfold AsmPath.labTile
      rw [dite_eq_left (hω1.near i)]
      exact (hω1.near i).choose_spec
    have hcard : P.card ≤ m (k + 1) := hω1.parts (k + 1) (by omega) hk
    have hmk := hm (k + 1)
    have hin := fun i => coverPart_mem (schedLevels H.u Q.τ) Q.ds M S jT (k + 1) (htile i).1
    -- the two labels lie in one part
    have hpart : coverPart (schedLevels H.u Q.τ) Q.ds M S jT (k + 1) (Q.labTile H κ S j) =
        coverPart (schedLevels H.u Q.τ) Q.ds M S jT (k + 1) (Q.labTile H κ S j') := by
      have hj' := congrArg Fin.val hj
      change min (finCode P (coverPart (schedLevels H.u Q.τ) Q.ds M S jT (k + 1)
        (Q.labTile H κ S j))) (m (k + 1) - 1) = min (finCode P (coverPart (schedLevels H.u Q.τ) Q.ds
          M S jT (k + 1) (Q.labTile H κ S j'))) (m (k + 1) - 1) at hj'
      have c1 : finCode P (coverPart (schedLevels H.u Q.τ) Q.ds M S jT (k + 1) (Q.labTile H κ S j))
        <
        P.card := (finCode_facts P).1 _ (hin j).2
      have c2 : finCode P (coverPart (schedLevels H.u Q.τ) Q.ds M S jT (k + 1) (Q.labTile H κ S
        j')) <
        P.card := (finCode_facts P).1 _ (hin j').2
      rw [min_eq_left (by omega), min_eq_left (by omega)] at hj'
      exact (finCode_facts P).2 _ (hin j).2 _ (hin j').2 hj'
    -- the distance of the two tiles
    have hv := ho k (hk1.le.trans hN)
    have hds : Q.ds (Q.labTile H κ S j) (Q.labTile H κ S j') ≤
        S.card * (Real.exp (11 * physTime Q.g H.h (ob k)) + H.u ^ κ) := by
      have hpos : 0 ≤ (S.card : ℝ) * (Real.exp (11 * physTime Q.g H.h (ob k)) + H.u ^ κ) := by
        have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ H.u) κ
        positivity
      rcases Nat.lt_or_ge jT (k + 1) with h | h
      · have hn : ¬ k + 1 ≤ jT := Nat.not_le.2 h
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
        have ek : k = jT + r := by omega
        have er : k + 1 - jT = r + 1 := by omega
        have hτ : (schedLevels H.u Q.τ).time (r + 1) = physTime Q.g H.h (ob k) := by
          rw [ek]
          exact (hob.times.sched r (by unfold obsLast at hN; omega)).symm
        have h3 := (hin j).1
        have h4 := (hin j').1
        have h5 := (hin j).2
        rw [← hpart] at h4
        unfold tileCover at h5
        rw [ite_eq_right hn, er, hMd, markedGraph_eq] at h5
        have h6 := (part_diam hQ.tiles.2.1 (Q.B ω) (by rw [hτ]; exact hv) h5).1 _ h3 _ h4
        rw [hτ] at h6
        refine h6.trans (mul_le_mul_of_nonneg_right ?_ ?_)
        · exact_mod_cast Finset.card_le_card (partsIn_subset h5)
        · have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ H.u) κ
          positivity
      · unfold coverPart at hpart
        rw [ite_eq_left h, ite_eq_left h] at hpart
        rw [Finset.singleton_injective hpart, hQ.tiles.2.1.self]
        exact hpos
    -- the distance of the nominal sites
    have hh : 0 ≤ H.h := (Real.exp_pos _).le
    have htri : ∀ x y z : Site l, H.h * torusDist x z ≤ H.h * torusDist x y + H.h * torusDist y z :=
      fun x y z => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast torusDist_tri x y z) hh
    have hsym : ∀ x y : Site l, H.h * torusDist x y = H.h * torusDist y x := fun x y => by
      rw [torusDist_symm x y]
    obtain ⟨-, z, hz, hz'⟩ := htile j
    obtain ⟨-, z', hy, hy'⟩ := htile j'
    have h7 := (hQ.tiles.2.2.2.2 _ _ z hz z' hy).2
    have hnom : H.h * torusDist (Q.Y.nom S j) (Q.Y.nom S j') ≤
        2 * (H.u ^ 2 + 2 * H.u ^ κ + 4) + 2 * H.u ^ κ +
          S.card * (Real.exp (11 * physTime Q.g H.h (ob k)) + H.u ^ κ) := by
      have h8 := htri (Q.Y.nom S j) z (Q.Y.nom S j')
      have h9 := htri z z' (Q.Y.nom S j')
      rw [hsym z' (Q.Y.nom S j')] at h9
      linarith
    have hfin : H.h * torusDist ((if k < jI then Q.Y.nom S else Q.Y.site S ω) j)
        ((if k < jI then Q.Y.nom S else Q.Y.site S ω) j') ≤
        H.u ^ C₁ * Real.exp (12 * physTime Q.g H.h (ob k)) := by
      refine le_trans ?_ (diam_power hκ hC hu hv hω1.size)
      by_cases h : k < jI
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_right h]
        have h8 := (hω2 (Nat.not_lt.1 h)).2
        have h9 := htri (Q.Y.site S ω j) (Q.Y.nom S j) (Q.Y.site S ω j')
        have h10 := htri (Q.Y.nom S j) (Q.Y.nom S j') (Q.Y.site S ω j')
        rw [hsym (Q.Y.nom S j') (Q.Y.site S ω j')] at h10
        linarith [h8 j, h8 j']
    have hX : Real.exp (-(-(2 * Real.log H.h)) / 2) = H.h := by
      rw [show -(-(2 * Real.log H.h)) / 2 = Real.log H.h by ring]
      exact Real.exp_log (Real.exp_pos _)
    change Real.exp (-(-(2 * Real.log H.h)) / 2) * _ ≤ _
    rw [hX]
    exact hfin

end AndersonEdge
