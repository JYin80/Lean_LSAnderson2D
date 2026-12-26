module

public import AndersonEdge.Density.Past

/-!
# The columns of a part of the outstanding set

(42.1) [eq:L35]: the columns of a set of tiles that do not vanish, listed in an index set of a fixed
size, and one measurable family of columns for the parts that a late component is made of.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

open Classical in
/-- The columns of a matrix that are not zero. -/
def colSupp {α : Type} {N : ℕ} (W : Matrix α (Fin N) ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i => ∃ x, W x i ≠ 0

/-! ### A finite set in a list of places -/

/-- In a list of length at least `|T|` the elements of `T` take one place each: a function that
vanishes on an empty place has the same sum over the places and over `T`. -/
private theorem sum_places {β M : Type*} [AddCommMonoid M] (T : Finset β) {m : ℕ} (h : T.card ≤ m)
    (f : Option β → M) (hf : f none = 0) :
    ∑ i : Fin m, f (T.toList[(i : ℕ)]?) = ∑ j ∈ T, f (some j) := by
  have h1 : T.toList.length ≤ m := by rwa [Finset.length_toList]
  rw [Fin.sum_univ_eq_sum_range (fun i => f T.toList[i]?) m,
    ← Finset.sum_subset (Finset.range_mono h1) fun i _ hi => by
      rw [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hi)), hf],
    ← Fin.sum_univ_eq_sum_range (fun i => f T.toList[i]?) T.toList.length,
    ← Finset.sum_map_toList T fun j => f (some j), ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun i _ => by rw [List.getElem?_eq_getElem i.isLt]

/-- An occupied place holds an element of the set. -/
private theorem mem_places {β : Type*} {T : Finset β} {i : ℕ} {j : β} (h : T.toList[i]? = some j) :
    j ∈ T :=
  Finset.mem_toList.1 (List.mem_of_getElem? h)

/-! ### Choices with countably many values -/

/-- A choice among events by a choice with countably many measurable values. -/
private theorem meas_bind_set {α β : Type*} [MeasurableSpace α] [Countable β] {f : α → β}
    (hf : ∀ b, MeasurableSet {a | f a = b}) {p : β → α → Prop}
    (hp : ∀ b, MeasurableSet {a | p b a}) : MeasurableSet {a | p (f a) a} := by
  have e : {a | p (f a) a} = ⋃ b, {a | f a = b} ∩ {a | p b a} := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hp b)

/-- A choice among measurable functions by a choice with countably many measurable values. -/
private theorem meas_bind {α β γ : Type*} [MeasurableSpace α] [Countable β] [MeasurableSpace γ]
    {f : α → β} (hf : ∀ b, MeasurableSet {a | f a = b}) {g : β → α → γ}
    (hg : ∀ b, Measurable (g b)) : Measurable fun a => g (f a) a :=
  fun t ht => meas_bind_set (p := fun b a => g b a ∈ t) hf fun b => hg b ht

/-! ### The nonzero columns -/

/-- A column is in `colSupp` if and only if one of its entries is not zero. -/
private theorem mem_colSupp {α : Type} {N : ℕ} {W : Matrix α (Fin N) ℝ} {i : Fin N} :
    i ∈ colSupp W ↔ ∃ x, W x i ≠ 0 := by
  classical
  unfold colSupp
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- **The nonzero columns are listed first**, in an index set of the fixed size `n₁`, as functions
of the past: every new column is an old one or zero, and if there are at most `n₁` nonzero columns,
the product `W diag(s) Wᵗ` of (42.1) [eq:L35] and the sum of the squared first norms are kept. -/
theorem cols_list {Ω : Type} (mp : MeasurableSpace Ω) {l N : ℕ} [NeZero l] (n₁ : ℕ)
    {W : Ω → Matrix (Site l) (Fin N) ℝ} {s : Ω → Fin N → ℝ} (hW : Measurable[mp] W)
    (hs : Measurable[mp] s) :
    ∃ (W' : Ω → Matrix (Site l) (Fin n₁) ℝ) (s' : Ω → Fin n₁ → ℝ),
      (Measurable[mp] W' ∧ Measurable[mp] s') ∧ ∀ ω,
        (∀ i, (∀ x, W' ω x i = 0) ∨ ∃ j, ∀ x, W' ω x i = W ω x j) ∧
        (∀ K : ℝ, 0 ≤ K → (∀ j, |s ω j| ≤ K) → ∀ i, |s' ω i| ≤ K) ∧
        ((colSupp (W ω)).card ≤ n₁ →
          W' ω * diagonal (s' ω) * (W' ω)ᵀ = W ω * diagonal (s ω) * (W ω)ᵀ ∧
            ∑ i, (∑ x, |W' ω x i|) ^ 2 = ∑ j, (∑ x, |W ω x j|) ^ 2) := by
  classical
  let _ : MeasurableSpace Ω := mp
  have hsupp : ∀ T, MeasurableSet {ω | colSupp (W ω) = T} := fun T => by
    have e : {ω | colSupp (W ω) = T} = ⋂ i, {ω | (∃ x, W ω x i ≠ 0) ↔ i ∈ T} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_colSupp]
    rw [e]
    refine MeasurableSet.iInter fun i => ?_
    have h1 : MeasurableSet {ω | ∃ x, W ω x i ≠ 0} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun x => hW.eval_matrix (measurableSet_singleton 0).compl
    by_cases hi : i ∈ T
    · simpa [hi] using h1
    · simpa [hi, Set.compl_ofPred] using h1.compl
  refine ⟨fun ω => Matrix.of fun x i => ((colSupp (W ω)).toList[(i : ℕ)]?).elim 0 (W ω x),
    fun ω i => ((colSupp (W ω)).toList[(i : ℕ)]?).elim 0 (s ω), ⟨?_, ?_⟩,
    fun ω => ⟨fun i => ?_, fun K hK hsK i => ?_, fun hc => ?_⟩⟩
  · refine meas_bind hsupp (g := fun T ω => Matrix.of fun x (i : Fin n₁) =>
      (T.toList[(i : ℕ)]?).elim 0 (W ω x)) fun T => ?_
    refine Measurable.of_eval_matrix _ fun x i => ?_
    simp only [Matrix.of_apply]
    cases T.toList[(i : ℕ)]? with
    | none => exact measurable_const
    | some j => exact hW.eval_matrix
  · refine meas_bind hsupp (g := fun T ω (i : Fin n₁) => (T.toList[(i : ℕ)]?).elim 0 (s ω))
      fun T => measurable_pi_iff.2 fun i => ?_
    cases T.toList[(i : ℕ)]? with
    | none => exact measurable_const
    | some j => exact measurable_pi_iff.1 hs j
  · rcases h : (colSupp (W ω)).toList[(i : ℕ)]? with - | j
    · exact Or.inl fun x => by simp [h]
    · exact Or.inr ⟨j, fun x => by simp [h]⟩
  · rcases h : (colSupp (W ω)).toList[(i : ℕ)]? with - | j
    · simpa [h] using hK
    · simpa [h] using hsK j
  · have key : ∀ F : (Site l → ℝ) → ℝ → ℝ, (∀ a, F 0 a = 0) →
        ∑ i : Fin n₁, F (fun x => ((colSupp (W ω)).toList[(i : ℕ)]?).elim 0 (W ω x))
            (((colSupp (W ω)).toList[(i : ℕ)]?).elim 0 (s ω)) =
          ∑ j, F (fun x => W ω x j) (s ω j) := fun F hF => by
      rw [sum_places (colSupp (W ω)) hc (fun o => F (fun x => o.elim 0 (W ω x)) (o.elim 0 (s ω)))
        (hF 0)]
      simp only [Option.elim_some]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have h0 : (fun x => W ω x j) = 0 := funext fun x => by
        by_contra hx
        exact hj (mem_colSupp.2 ⟨x, hx⟩)
      rw [h0]
      exact hF _
    refine ⟨?_, key (fun c _ => (∑ x, |c x|) ^ 2) fun _ => by simp⟩
    ext x z
    simp only [Matrix.mul_apply (M := _ * _), Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.of_apply]
    exact key (fun c a => c x * a * c z) fun a => by simp

/-! ### The columns of a set of tiles -/

/-- What fixes the number of the columns of a set `S` of tiles: at an ordinary level no tile is
marked and every charge is small, so that the number is at most the rank `D^{−0.00018}B(S)` of
(31.2) [eq:R2]; at a late round the columns of the moved diagonal are counted by the selected sites
of §36 [sec:centers], at most `e^{C(H₀ + log u)}`. -/
def ColCount {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (H : HostPar) (κ C : ℝ) (𝒞 : SiteFam)
    (S : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) (n₁ : ℕ) : Prop :=
  ((∀ a ∈ S, a ∉ markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) ∧
      Q.B ω a ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ))) ∧
    scaleD H.u ^ (-(0.00018 : ℝ)) * ∑ a ∈ S, Q.B ω a ≤ n₁) ∨
  (Q.Good H κ 𝒞 S ω ∧ Real.exp (C * (sizeCut H.u + Real.log H.u)) ≤ n₁)

/-- The columns of the sets of tiles on every path with the power `C` of `u`: for every set `S` and
every size `n₁` there are columns and coefficients, known at `i`, supported on the tiles, with the
factorization (42.1) [eq:L35] whenever `n₁` counts them. -/
def PartList (κ C : ℝ) : Prop :=
  ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs), u₀ ≤ H.u → Q.Resid H κ →
    Q.nd 0 ≤ Q.nd 1 → (∀ ω a, 0 ≤ Q.B ω a) → ∀ (S : Finset (TileIndex kt kt)) (n₁ : ℕ),
    ∃ (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin n₁) ℝ)
      (s : GridSpace (Site l) n Ωs → Fin n₁ → ℝ),
      (Measurable[gridPast (Q.nd 1)] W ∧ Measurable[gridPast (Q.nd 1)] s) ∧ ∀ ω,
        (∀ x i, W ω x i ≠ 0 → ∃ a ∈ S, x ∈ Q.Fa a) ∧
        ((S.card : ℝ) ≤ H.u → ∑ a ∈ S, Q.B ω a ≤ H.u ^ (1.004 : ℝ) →
          (∃ 𝒞 : SiteFam, ColCount Q H κ C 𝒞 S ω n₁) →
            Factors (tilePt (Q.R 1 ω) S) (W ω) (diagonal (s ω)) (H.u ^ C))

/-- The entries of `V diag(c) Vᵗ`. -/
private theorem toC_diag_apply {l M : ℕ} (V : Matrix (Site l) (Fin M) ℝ) (c : Fin M → ℝ)
    (x z : Site l) :
    toC (V * diagonal c * Vᵀ) x z = ((∑ i, V x i * c i * V z i : ℝ) : ℂ) := by
  simp [toC, Matrix.mul_apply, Matrix.diagonal_apply]

/-- The signed columns of the blocks of a set of tiles and the columns `√|b_x| e_x` of the moved
diagonal, (42.1) [eq:L35], with the number of the columns that are not zero: at most the sum of the
numbers `r_a` of the columns of the blocks and the number of the sites of the moved diagonal. -/
private theorem tile_columns {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {H : HostPar} {κ : ℝ} (hR : Q.Resid H κ)
    (hn : Q.nd 0 ≤ Q.nd 1) (S : Finset (TileIndex kt kt)) :
    ∃ (M : ℕ) (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin M) ℝ)
      (s : GridSpace (Site l) n Ωs → Fin M → ℝ)
      (r : TileIndex kt kt → GridSpace (Site l) n Ωs → ℕ),
      (Measurable[gridPast (Q.nd 1)] W ∧ Measurable[gridPast (Q.nd 1)] s) ∧ ∀ ω,
        (∀ a, (r a ω : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * Q.B ω a ∧
          (Q.B ω a ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) →
            (r a ω : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * Q.B ω a)) ∧
        (∀ x i, W ω x i ≠ 0 → ∃ a ∈ S, x ∈ Q.Fa a) ∧
        (colSupp (W ω)).card ≤
          (∑ a ∈ S, r a ω) + (Finset.univ.filter fun x => ∑ a ∈ S, Q.Pe ω a x ≠ 0).card ∧
        tilePt (Q.R 1 ω) S = toC (W ω * diagonal (s ω) * (W ω)ᵀ) ∧
        (∀ i, |s ω i| ≤ 1) ∧
        ∑ i, (∑ x, |W ω x i|) ^ 2 ≤
          S.card * H.u ^ κ + H.u ^ (0.025 : ℝ) * ∑ a ∈ S, Q.B ω a := by
  classical
  choose N W s r hm hW using hR.factor
  obtain ⟨M, ⟨e⟩⟩ : ∃ M, Nonempty ((Σ a, Fin (N a)) ⊕ Site l ≃ Fin M) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  have hpast : (gridPast (Q.nd 0) : MeasurableSpace (GridSpace (Site l) n Ωs)) ≤
      gridPast (Q.nd 1) := Anderson2D.Grid.gridPast_mono hn
  -- the moved diagonal of the set
  obtain ⟨b, hb⟩ : ∃ b : GridSpace (Site l) n Ωs → Site l → ℝ,
      ∀ ω x, b ω x = ∑ a ∈ S, Q.Pe ω a x := ⟨_, fun _ _ => rfl⟩
  have hbm : ∀ x, Measurable[gridPast (Q.nd 1)] fun ω => b ω x := by
    intro x
    simp only [hb]
    exact AsmPath.meas_sum _ S fun a => (AsmPath.meas_entries _).1 (hR.meas.2.2 a) x
  have hsg : ∀ t : ℝ, |t| * Real.sign t = t := fun t => by
    rcases lt_trichotomy t 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hsg1 : ∀ t : ℝ, |Real.sign t| ≤ 1 := fun t => by
    rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> simp
  have hsgm : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  obtain ⟨V, hV⟩ : ∃ V : GridSpace (Site l) n Ωs → Site l → ((Σ a, Fin (N a)) ⊕ Site l) → ℝ,
      ∀ ω x, (∀ q, V ω x (Sum.inl q) = if q.1 ∈ S then W q.1 ω x q.2 else 0) ∧
        ∀ z, V ω x (Sum.inr z) = if x = z then √|b ω z| else 0 :=
    ⟨fun ω x => Sum.elim (fun q => if q.1 ∈ S then W q.1 ω x q.2 else 0)
      fun z => if x = z then √|b ω z| else 0, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨c, hc1, hc2⟩ : ∃ c : GridSpace (Site l) n Ωs → ((Σ a, Fin (N a)) ⊕ Site l) → ℝ,
      (∀ ω q, c ω (Sum.inl q) = s q.1 ω q.2) ∧ ∀ ω z, c ω (Sum.inr z) = Real.sign (b ω z) :=
    ⟨fun ω => Sum.elim (fun q => s q.1 ω q.2) fun z => Real.sign (b ω z), fun _ _ => rfl,
      fun _ _ => rfl⟩
  refine ⟨M, fun ω => Matrix.of fun x i => V ω x (e.symm i), fun ω i => c ω (e.symm i), r,
    ⟨(AsmPath.meas_matrix _).2 fun x i => ?_, (AsmPath.meas_entries _).2 fun i => ?_⟩,
    fun ω => ⟨fun a => (hW a ω).2, fun x i hx => ?_, ?_, ?_, fun i => ?_, ?_⟩⟩
  · change Measurable[gridPast (Q.nd 1)] fun ω => V ω x (e.symm i)
    rcases e.symm i with q | z
    · simp only [(hV _ _).1]
      by_cases hq : q.1 ∈ S
      · simp only [hq, ite_true]
        exact ((AsmPath.meas_matrix _).1 (hm q.1).1 x q.2).mono hpast le_rfl
      · simp only [hq, ite_false]; exact measurable_const
    · simp only [(hV _ _).2]
      by_cases hz : x = z
      · simp only [hz, ite_true]
        exact (continuous_abs.measurable.comp (hbm z)).sqrt
      · simp only [hz, ite_false]; exact measurable_const
  · rcases e.symm i with q | z
    · simp only [hc1]
      exact ((AsmPath.meas_entries _).1 (hm q.1).2.1 q.2).mono hpast le_rfl
    · simp only [hc2]; exact hsgm.comp (hbm z)
  · -- the support
    change V ω x (e.symm i) ≠ 0 at hx
    generalize e.symm i = q' at hx
    rcases q' with q | z
    · rw [(hV _ _).1] at hx
      by_cases hq : q.1 ∈ S
      · rw [ite_eq_left hq] at hx
        exact ⟨q.1, hq, (hW q.1 ω).1.supp x q.2 hx⟩
      · exact absurd (ite_eq_right hq) hx
    · rw [(hV _ _).2] at hx
      by_cases hz : x = z
      · rw [ite_eq_left hz] at hx
        have h1 : b ω x ≠ 0 := fun h => hx (by rw [← hz, h]; simp)
        rw [hb] at h1
        obtain ⟨a, ha, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        exact ⟨a, ha, (hR.supp ω a).2.1 x (Or.inr h2)⟩
      · exact absurd (ite_eq_right hz) hx
  · -- the number of the columns that are not zero
    refine le_trans (Finset.card_le_card (t :=
      (S.sigma fun a => Finset.univ.filter fun i : Fin (N a) => (i : ℕ) < r a ω).image
          (fun q => e (Sum.inl q)) ∪
        (Finset.univ.filter fun x => ∑ a ∈ S, Q.Pe ω a x ≠ 0).image fun x => e (Sum.inr x))
      fun j hj => ?_) ?_
    · obtain ⟨x, hx⟩ := mem_colSupp.1 hj
      simp only [Matrix.of_apply] at hx
      rw [← e.apply_symm_apply j]
      generalize e.symm j = q' at hx ⊢
      rcases q' with q | z
      · refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
        rw [(hV _ _).1] at hx
        by_cases hq : q.1 ∈ S
        · rw [ite_eq_left hq] at hx
          refine Finset.mem_sigma.2 ⟨hq, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          exact lt_of_not_ge fun h => hx ((hW q.1 ω).1.many q.2 h x)
        · exact absurd (ite_eq_right hq) hx
      · refine Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => hx ?_⟩))
        rw [← hb] at h0
        rw [(hV _ _).2, h0]
        simp
    · refine (Finset.card_union_le _ _).trans (add_le_add ?_ Finset.card_image_le)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_sigma]
      refine Finset.sum_le_sum fun a _ => ?_
      refine (Finset.card_le_card_of_injOn Fin.val (t := Finset.range (r a ω)) (fun i hi => ?_)
        Fin.val_injective.injOn).trans_eq (Finset.card_range _)
      exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
  · -- the factorization
    ext x z
    have e1 : tilePt (Q.R 1 ω) S x z =
        (((∑ a ∈ S, (∑ i, W a ω x i * s a ω i * W a ω z i)) +
          (if x = z then b ω x else 0) : ℝ) : ℂ) := by
      unfold tilePt
      rw [Matrix.sum_apply]
      have e2 : ∀ a, Q.R 1 ω a x z = ((∑ i, W a ω x i * s a ω i * W a ω z i : ℝ) : ℂ) +
          ((if x = z then Q.Pe ω a x else 0 : ℝ) : ℂ) := by
        intro a
        have h1 := congrFun (congrFun (hW a ω).1.eq x) z
        have h2 : Q.R 1 ω a x z = Q.Rs ω a x z +
            diagonal (fun y => ((Q.Pe ω a y : ℝ) : ℂ)) x z := by
          simp [AsmPath.R]
        rw [h2, h1, toC_diag_apply]
        by_cases hxz : x = z
        · subst hxz; simp
        · simp [hxz]
      rw [Finset.sum_congr rfl fun a _ => e2 a, Finset.sum_add_distrib, Complex.ofReal_add]
      by_cases hxz : x = z
      · simp only [hxz, ite_true, hb, Complex.ofReal_sum]
      · simp [hxz]
    rw [e1, toC_diag_apply]
    simp only [Matrix.of_apply]
    rw [Equiv.sum_comp e.symm fun q => V ω x q * c ω q * V ω z q, Fintype.sum_sum_type]
    have p1 : ∑ q, V ω x (Sum.inl q) * c ω (Sum.inl q) * V ω z (Sum.inl q) =
        ∑ a ∈ S, ∑ i, W a ω x i * s a ω i * W a ω z i := by
      rw [Fintype.sum_sigma, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun i _ => ?_
        rw [(hV ω x).1, (hV ω z).1, hc1, ite_eq_left ha, ite_eq_left ha]
      · intro a _ ha
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [(hV ω x).1, ite_eq_right ha, zero_mul, zero_mul]
    have p2 : ∑ y, V ω x (Sum.inr y) * c ω (Sum.inr y) * V ω z (Sum.inr y) =
        if x = z then b ω x else 0 := by
      have h1 : ∀ y, V ω x (Sum.inr y) * c ω (Sum.inr y) * V ω z (Sum.inr y) =
          if x = y then (if x = z then b ω x else 0) else 0 := by
        intro y
        rw [(hV ω x).2, (hV ω z).2, hc2]
        by_cases hxy : x = y
        · subst hxy
          by_cases hxz : x = z
          · subst hxz
            simp only [ite_true]
            rw [mul_right_comm, Real.mul_self_sqrt (abs_nonneg _), hsg]
          · simp [hxz, Ne.symm hxz]
        · simp [hxy]
      rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_ite_eq]
      simp
    rw [p1, p2]
  · -- the coefficients
    change |c ω (e.symm i)| ≤ 1
    rcases e.symm i with q | z
    · rw [hc1]; exact (hW q.1 ω).1.coeff q.2
    · rw [hc2]; exact hsg1 _
  · -- the first norms
    simp only [Matrix.of_apply]
    rw [Equiv.sum_comp e.symm fun q => (∑ x, |V ω x q|) ^ 2, Fintype.sum_sum_type]
    refine add_le_add ?_ ?_
    · rw [Fintype.sum_sigma, ← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun a ha => le_trans (le_of_eq ?_) (hW a ω).1.cols
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∀ x, |V ω x (Sum.inl ⟨a, i⟩)| = |W a ω x i| := fun x => by
          rw [(hV ω x).1, ite_eq_left ha]
        rw [Finset.sum_congr rfl fun x _ => h1 x]
      · intro a _ ha
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.sum_eq_zero fun x _ => by rw [(hV ω x).1, ite_eq_right ha, abs_zero],
          zero_pow two_ne_zero]
    · have h1 : ∀ z, (∑ x, |V ω x (Sum.inr z)|) ^ 2 = |b ω z| := by
        intro z
        have h2 : ∀ x, |V ω x (Sum.inr z)| = if x = z then √|b ω z| else 0 := fun x => by
          rw [(hV ω x).2]
          split_ifs
          · exact abs_of_nonneg (Real.sqrt_nonneg _)
          · exact abs_zero
        rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_ite_eq', ite_eq_left
          (Finset.mem_univ z), Real.sq_sqrt (abs_nonneg _)]
      rw [Finset.sum_congr rfl fun z _ => h1 z]
      have h3 := AsmPath.jump_mass (hR.jump ω S)
      simp only [hb]
      exact h3.trans (hR.mass ω S).1

/-- The columns of the sets of tiles exist, (42.1) [eq:L35], for every large power of `u`. -/
theorem part_list (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → PartList κ C := by
  refine ⟨max κ 2 + 2, by positivity, fun C hC => ⟨Real.exp 1, Real.one_le_exp zero_le_one,
    fun H l kt n _ _ Ωs _ Q hu hR hn hB S n₁ => ?_⟩⟩
  classical
  obtain ⟨M, W, c, r, ⟨hWm, hcm⟩, h⟩ := tile_columns hR hn S
  obtain ⟨W', s', hm', h'⟩ := cols_list (gridPast (Q.nd 1)) n₁ hWm hcm
  have hu0 : 0 < H.u := (Real.exp_pos 1).trans_le hu
  have hu1 : 1 ≤ H.u := (Real.one_le_exp zero_le_one).trans hu
  have hu2 : 2 ≤ H.u := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hu
  have hΛ : 1 ≤ Real.log H.u := (Real.le_log_iff_exp_le hu0).2 hu
  have hH0 : 0 ≤ sizeCut H.u := by unfold sizeCut; positivity
  refine ⟨W', s', hm', fun ω => ?_⟩
  obtain ⟨hr, hsupp, hcard, heq, hc1, hcols⟩ := h ω
  obtain ⟨hold, hbd, hkeep⟩ := h' ω
  refine ⟨fun x i hx => ?_, fun hS hSB ⟨𝒞, hcount⟩ => ?_⟩
  · rcases hold i with h0 | ⟨j, hj⟩
    · exact absurd (h0 x) hx
    · exact hsupp x j (by rwa [hj x] at hx)
  -- the number of the columns is at most `n₁`
  have hn₁ : (colSupp (W ω)).card ≤ n₁ := by
    rcases hcount with ⟨h1, h2⟩ | ⟨hG, h2⟩
    · have hb : (Finset.univ.filter fun x => ∑ a ∈ S, Q.Pe ω a x ≠ 0) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x _ => not_not.2 (Finset.sum_eq_zero fun a ha => ?_)
        rw [((hR.split ω a).2 (h1 a ha).1).2, Pi.zero_apply]
      have h3 : ((∑ a ∈ S, r a ω : ℕ) : ℝ) ≤ n₁ := by
        rw [Nat.cast_sum]
        refine le_trans ?_ h2
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a ha => (hr a).2 (h1 a ha).2
      rw [hb, Finset.card_empty, add_zero] at hcard
      exact hcard.trans (by exact_mod_cast h3)
    · have h3 : ((∑ a ∈ S, r a ω : ℕ) : ℝ) ≤
          Real.exp (max κ 2 * (sizeCut H.u + Real.log H.u)) := by
        have h4 : ((∑ a ∈ S, r a ω : ℕ) : ℝ) ≤ H.u ^ (2 : ℝ) := by
          rw [Nat.cast_sum]
          refine (Finset.sum_le_sum fun a _ => (hr a).1).trans ?_
          rw [← Finset.mul_sum]
          refine (mul_le_mul_of_nonneg_left hSB (Real.rpow_nonneg (by
            unfold scaleD; positivity) _)).trans ?_
          unfold scaleD
          rw [← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
          exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        refine h4.trans ?_
        rw [Real.rpow_def_of_pos hu0]
        refine Real.exp_le_exp.2 ?_
        rw [mul_comm (Real.log H.u)]
        exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left hH0) (by linarith)
          (le_trans (by norm_num) (le_max_right _ _))
      have h5 : ((Finset.univ.filter fun x => ∑ a ∈ S, Q.Pe ω a x ≠ 0).card : ℝ) ≤
          Real.exp (max κ 2 * (sizeCut H.u + Real.log H.u)) := by
        have h6 : (Finset.univ.filter fun x => ∑ a ∈ S, Q.Pe ω a x ≠ 0) ⊆
            Finset.univ.image (Q.Y.site S ω) := fun x hx => by
          obtain ⟨j, hj⟩ := hG.supp x (Finset.mem_filter.1 hx).2
          exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
        have h7 := ((Finset.card_le_card h6).trans Finset.card_image_le).trans_eq
          (Finset.card_fin _)
        refine (Nat.cast_le.2 h7).trans (hG.count.trans (Real.exp_le_exp.2 ?_))
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have h8 : ((colSupp (W ω)).card : ℝ) ≤ n₁ := by
        refine (Nat.cast_le.2 hcard).trans (le_trans ?_ h2)
        rw [Nat.cast_add]
        refine (add_le_add h3 h5).trans ?_
        have h9 : (2 : ℝ) ≤ Real.exp (2 * (sizeCut H.u + Real.log H.u)) := by
          linarith [Real.add_one_le_exp (2 * (sizeCut H.u + Real.log H.u))]
        rw [← two_mul]
        refine (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, ← add_mul, add_comm (2 : ℝ)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC (by linarith))
      exact_mod_cast h8
  obtain ⟨heqW, hsq⟩ := hkeep hn₁
  have hC2 : κ + 2 ≤ C := le_trans (add_le_add (le_max_left κ 2) le_rfl) hC
  have hC4 : 4 ≤ C := le_trans (by linarith [le_max_right κ 2]) hC
  have hK1 : 1 ≤ H.u ^ C := Real.one_le_rpow hu1 (by linarith)
  refine ⟨Matrix.isSymm_diagonal _, by rw [heq, heqW], fun v => ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hbd 1 zero_le_one hc1 i).trans hK1) 2
  · rw [hsq]
    refine hcols.trans ?_
    have h1 : (S.card : ℝ) * H.u ^ κ ≤ H.u ^ (C - 1) := by
      refine (mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hu0.le _)).trans ?_
      have e : H.u * H.u ^ κ = H.u ^ (1 + κ) := by rw [Real.rpow_add hu0, Real.rpow_one]
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h2 : H.u ^ (0.025 : ℝ) * ∑ a ∈ S, Q.B ω a ≤ H.u ^ (C - 1) := by
      refine (mul_le_mul_of_nonneg_left hSB (Real.rpow_nonneg hu0.le _)).trans ?_
      rw [← Real.rpow_add hu0]
      refine Real.rpow_le_rpow_of_exponent_le hu1 (le_trans ?_ (sub_le_sub_right hC4 1))
      norm_num
    refine (add_le_add h1 h2).trans ?_
    rw [Real.rpow_sub_one hu0.ne', ← two_mul, ← mul_div_assoc, div_le_iff₀ hu0,
      mul_comm (H.u ^ C)]
    exact mul_le_mul_of_nonneg_right hu2 (by positivity)

/-! ### The direct sum -/

/-- The coefficient of a direct sum, §42.1 [sub:restoration-1]: a factorization of each of `m₀`
matrices gives one of their sum, with the columns `W = ⊕_αW_α` in one list. -/
theorem factors_parts {l N m₀ : ℕ} [NeZero l] {Δ : Fin m₀ → Matrix (Site l) (Site l) ℂ}
    {W : Fin m₀ → Matrix (Site l) (Fin N) ℝ} {s : Fin m₀ → Fin N → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ α, Factors (Δ α) (W α) (diagonal (s α)) K) :
    Factors (∑ α, Δ α) (Matrix.of fun x (p : Fin (m₀ * N)) =>
        W (finProdFinEquiv.symm p).1 x (finProdFinEquiv.symm p).2)
      (diagonal fun p => s (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      ((m₀ + 1) * K) := by
  have hs : ∀ α i, |s α i| ≤ K := fun α i => by
    have h1 := (h α).coeff_le (Pi.single i 1)
    simp only [Matrix.mulVec_diagonal] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h1
    simp only [Pi.single_eq_same, mul_one, one_pow] at h1
    exact abs_le_of_sq_le_sq h1 hK
  have hsplit : ∀ f : Fin m₀ → Fin N → ℝ,
      ∑ p : Fin (m₀ * N), f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 =
        ∑ α, ∑ i, f α i := fun f => by
    rw [Equiv.sum_comp finProdFinEquiv.symm fun q => f q.1 q.2, Fintype.sum_prod_type]
  have hK1 : K ≤ (m₀ + 1) * K := le_mul_of_one_le_left hK (by simp)
  refine ⟨Matrix.isSymm_diagonal _, ?_, fun v => ?_, ?_⟩
  · ext x z
    rw [Matrix.sum_apply, toC_diag_apply]
    simp only [Matrix.of_apply]
    rw [hsplit fun α i => W α x i * s α i * W α z i, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [(h α).eq, toC_diag_apply]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Matrix.mulVec_diagonal, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hs _ _).trans hK1) 2
  · simp only [Matrix.of_apply]
    rw [hsplit fun α i => (∑ x, |W α x i|) ^ 2]
    refine (Finset.sum_le_sum fun α _ => (h α).cols_le).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hK

/-! ### The parts at the node of a stage -/

section Past

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
  {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam}

/-- The nodes of the stages increase, §43.4 [sub:joint-4]. -/
private theorem nodes_mono (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) : Monotone Q.nd := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases le_or_gt m lastLevel with h | h
  · exact (hQ.nodes.2.1 m h).le
  · rw [hQ.nodes.2.2.2 m h, hQ.nodes.2.2.2 (m + 1) (by omega)]

/-- A filtered finite set takes a given value on an event if every condition is an event. -/
private theorem meas_filter {α β : Type*} [MeasurableSpace α] [Finite β] (X : Finset β)
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] (hp : ∀ y, MeasurableSet {a | p a y})
    (T : Finset β) : MeasurableSet {a | X.filter (p a) = T} := by
  have e : {a | X.filter (p a) = T} = ⋂ y, {a | (y ∈ X ∧ p a y) ↔ y ∈ T} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
  rw [e]
  refine MeasurableSet.iInter fun y => ?_
  rw [measurableSet_setOfPred]
  exact (measurable_const.and (measurableSet_setOfPred.1 (hp y))).iff measurable_const

/-- The marked set of §31.2 takes a given value on an event of the charges. -/
private theorem meas_marked (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {m : ℕ} (h : Q.nd 0 ≤ Q.nd m)
    (X : Finset (TileIndex kt kt)) : MeasurableSet[gridPast (Q.nd m)]
      {ω | markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) = X} := by
  classical
  have hB : ∀ y, Measurable[gridPast (Q.nd m)] fun ω => Q.B ω y := fun y =>
    (hQ.charge.1 y).mono (gridPast_mono h) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
  unfold markedTiles staticSet
  generalize (schedLevels H.u Q.τ).ord = j
  induction j generalizing X with
  | zero =>
    simp only [staticSel]
    exact meas_filter _ _ (fun y => measurableSet_lt measurable_const (hB y)) X
  | succ j ih =>
    simp only [staticSel]
    refine meas_bind_set ih (p := fun Y ω => Y.filter (fun y =>
      (schedLevels H.u Q.τ).drop * (schedLevels H.u Q.τ).cut (j + 1) <
        compWeight (distGraph Q.ds (Real.exp (11 * (schedLevels H.u Q.τ).time (j + 1)))) Y
          (Q.B ω) y) = X) fun Y => ?_
    refine meas_filter _ _ (fun y => measurableSet_lt measurable_const ?_) X
    unfold compWeight
    exact Finset.measurable_sum _ fun z _ => hB z

/-- The graph of §31.2 at any level takes a given value on an event of the charges. -/
private theorem meas_graph (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {m : ℕ} (h : Q.nd 0 ≤ Q.nd m) (k : ℕ)
    (G : SimpleGraph (TileIndex kt kt)) : MeasurableSet[gridPast (Q.nd m)]
      {ω | actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) k = G} := by
  have hX := meas_marked hQ h
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
  unfold actGraph
  exact meas_bind_set hX (p := fun C _ =>
    distGraph Q.ds (Real.exp (10 * (schedLevels H.u Q.τ).time k)) ⊔ SimpleGraph.fromRel (fun x y =>
      k ≤ (schedLevels H.u Q.τ).ord ∧ x ∈ C ∧ y ∈ C ∧
        Q.ds x y ≤ Real.exp (11 * (schedLevels H.u Q.τ).time k)) = G)
    fun _ => MeasurableSet.const _

end Past

/-- The component of a tile in the graph of any level, among the tiles that are outstanding after
the level `m − 1`, is known at the node of the stage `m`, §31.2. -/
theorem AsmPath.part_past {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {m : ℕ}
    (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) (k : ℕ) (x : TileIndex kt kt)
    (S : Finset (TileIndex kt kt)) : MeasurableSet[gridPast (Q.nd m)]
      {ω | partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) k) (Q.out K H ω (m - 1)) x = S} := by
  have hout : ∀ A, MeasurableSet[gridPast (Q.nd m)] {ω | Q.out K H ω (m - 1) = A} := fun A => by
    have h := AsmPath.out_past hQ hu (r := m - 1) (by omega) A
    rwa [Nat.sub_add_cancel h1] at h
  have hG := meas_graph hQ (nodes_mono hQ (Nat.zero_le m)) k
  have : Finite (SimpleGraph (TileIndex kt kt)) :=
    Finite.of_injective _ SimpleGraph.adj_injective
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
  exact meas_bind_set hG (p := fun G ω => partOf G (Q.out K H ω (m - 1)) x = S) fun G =>
    meas_bind_set hout (p := fun A _ => partOf G A x = S) fun _ => MeasurableSet.const _

/-- **One family of columns for the parts of the components**, §42.1 [sub:restoration-1]: for every
tile `a` and `m₀` places, columns that are known at the node of the stage `m`, such that for the
part `P` of the current graph at `a` the places carry the parts of the level `m − 1` in `P`, each
once, and the other places are zero. -/
theorem parts_select {κ C : ℝ} (hκ : 0 < κ) (hC : PartList κ C) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt]
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
      (A₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam), u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
      ∀ m, 2 ≤ m → m ≤ lastLevel → ∀ m₀ n₁ : ℕ,
      ∃ (Sα : TileIndex kt kt → Fin m₀ → GridSpace (Site l) n Ωs → Finset (TileIndex kt kt))
        (W : TileIndex kt kt → Fin m₀ → GridSpace (Site l) n Ωs → Matrix (Site l) (Fin n₁) ℝ)
        (s : TileIndex kt kt → Fin m₀ → GridSpace (Site l) n Ωs → Fin n₁ → ℝ),
        (∀ x α, Measurable[gridPast (Q.nd m)] (W x α) ∧ Measurable[gridPast (Q.nd m)] (s x α)) ∧
        ∀ ω, ∀ x ∈ Q.out K H ω (m - 1),
          let P := partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) m) (Q.out K H ω (m - 1)) x
          (∀ α, Sα x α ω = ∅ ∨ Sα x α ω ∈
            partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1)) P) ∧
          (∀ α y i, W x α ω y i ≠ 0 → ∃ a ∈ Sα x α ω, y ∈ Q.Fa a) ∧
          (partNum (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1) P ≤ m₀ →
            tilePt (Q.R 1 ω) P = ∑ α, tilePt (Q.R 1 ω) (Sα x α ω) ∧
            ((P.card : ℝ) ≤ H.u → ∑ a ∈ P, Q.B ω a ≤ H.u ^ (1.004 : ℝ) → (∀ S ⊆ P,
                ∃ 𝒞' : SiteFam, ColCount Q H κ C 𝒞' S ω n₁) → ∀ α,
              Factors (tilePt (Q.R 1 ω) (Sα x α ω)) (W x α ω) (diagonal (s x α ω)) (H.u ^ C))) := by
  classical
  obtain ⟨u₀, hu₀, h⟩ := hC
  refine ⟨u₀, hu₀, fun H K l kt n _ _ Ωs _ Q A₀ a ε N0 AF D 𝒞 hu hQ m hm2 hm m₀ n₁ => ?_⟩
  have hu0 : 0 < H.u := by linarith
  have hm1 : 1 ≤ m := by omega
  have hnd : Q.nd 1 ≤ Q.nd m := nodes_mono hQ hm1
  -- the columns of every set of tiles
  choose W s hWm hW using fun S : Finset (TileIndex kt kt) =>
    h H l kt n Ωs Q hu hQ.resid (hQ.nodes.2.1 0 (Nat.zero_le _)).le hQ.charge.2.1 S n₁
  -- the set in a place
  obtain ⟨Sα, hSα⟩ : ∃ Sα : TileIndex kt kt → Fin m₀ → GridSpace (Site l) n Ωs →
      Finset (TileIndex kt kt), ∀ x α ω, Sα x α ω =
        ((partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1))
          (partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) m) (Q.out K H ω (m - 1)) x)).toList[
            (α : ℕ)]?).getD ∅ := ⟨_, fun _ _ _ => rfl⟩
  have hSm : ∀ x α T, MeasurableSet[gridPast (Q.nd m)] {ω | Sα x α ω = T} := fun x α T => by
    have hG := meas_graph hQ (nodes_mono hQ (Nat.zero_le m)) (m - 1)
    have hP := AsmPath.part_past hQ hu0 hm1 hm m x
    have : Finite (SimpleGraph (TileIndex kt kt)) :=
      Finite.of_injective _ SimpleGraph.adj_injective
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
    simp only [hSα]
    exact meas_bind_set hG (p := fun G ω => ((partsIn G (partOf (actGraph (schedLevels H.u Q.τ) Q.ds
        (Q.B ω) m) (Q.out K H ω (m - 1)) x)).toList[(α : ℕ)]?).getD ∅ = T) fun G =>
      meas_bind_set hP (p := fun P _ => ((partsIn G P).toList[(α : ℕ)]?).getD ∅ = T)
        fun _ => MeasurableSet.const _
  refine ⟨Sα, fun x α ω => W (Sα x α ω) ω, fun x α ω => s (Sα x α ω) ω, fun x α => ?_,
    fun ω x _ => ?_⟩
  · have hS := hSm x α
    have hWm' : ∀ T, Measurable[gridPast (Q.nd m)] (W T) ∧ Measurable[gridPast (Q.nd m)] (s T) :=
      fun T => ⟨(hWm T).1.mono (gridPast_mono hnd) le_rfl,
        (hWm T).2.mono (gridPast_mono hnd) le_rfl⟩
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
    exact ⟨meas_bind hS (g := W) fun T => (hWm' T).1, meas_bind hS (g := s) fun T => (hWm' T).2⟩
  intro P
  have hS' : ∀ α, Sα x α ω = ((partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1))
      P).toList[(α : ℕ)]?).getD ∅ := fun α => hSα x α ω
  have hmem : ∀ α, Sα x α ω = ∅ ∨ Sα x α ω ∈
      partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1)) P := fun α => by
    rw [hS']
    rcases hT : (partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1))
      P).toList[(α : ℕ)]? with - | T
    · exact Or.inl rfl
    · exact Or.inr (mem_places hT)
  refine ⟨hmem, fun α => (hW (Sα x α ω) ω).1, fun hnum => ⟨?_, fun hcard hB hcount α => ?_⟩⟩
  · have h1 := partsIn_partition (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1)) P
    have h2 : P = (partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (m - 1)) P).biUnion id := by
      ext y
      rw [Finset.mem_biUnion]
      exact h1.1 y
    have h3 : tilePt (Q.R 1 ω) P = ∑ T ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω)
        (m - 1)) P, tilePt (Q.R 1 ω) T := by
      conv_lhs => rw [h2]
      unfold tilePt
      exact Finset.sum_biUnion h1.2.1
    simp only [hS']
    rw [h3, sum_places _ hnum (fun o => tilePt (Q.R 1 ω) (o.getD ∅)) (by simp [tilePt])]
    simp only [Option.getD_some]
  · have hsub : Sα x α ω ⊆ P := by
      rcases hmem α with h0 | h0
      · rw [h0]; exact Finset.empty_subset _
      · exact partsIn_subset h0
    refine (hW (Sα x α ω) ω).2 ((Nat.cast_le.2 (Finset.card_le_card hsub)).trans hcard)
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hQ.charge.2.1 ω y).trans hB)
      (hcount _ hsub)

end AndersonEdge
