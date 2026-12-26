module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Order.Fin.Basic

/-!
# The first successful candidate

§36.1 [inw:30.1]: the choice of the first candidate without a failure as a measurable function, and
the two union bounds, for independent tests.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace AndersonEdge

variable {Ω ι : Type}

open Classical in
/-- The first candidate whose failure event `F c` does not occur, and the candidate `0` if all of
them occur, §36.1 [inw:30.1]. -/
def firstGood {k : ℕ} (F : Fin (k + 1) → Set Ω) (ω : Ω) : Fin (k + 1) :=
  if h : (univ.filter fun c => ω ∉ F c).Nonempty then (univ.filter fun c => ω ∉ F c).min' h else 0

/-- The choice of §36.1 [inw:30.1] takes the value `c` if and only if `c` is the first candidate
without a failure, or `c = 0` and every candidate fails. -/
private theorem firstGood_eq_iff {k : ℕ} (F : Fin (k + 1) → Set Ω) (ω : Ω) (c : Fin (k + 1)) :
    firstGood F ω = c ↔ (ω ∉ F c ∧ ∀ c' < c, ω ∈ F c') ∨ (c = 0 ∧ ∀ c', ω ∈ F c') := by
  classical
  by_cases h : (univ.filter fun c => ω ∉ F c).Nonempty
  · have hn : ¬∀ c', ω ∈ F c' := fun hall => by
      obtain ⟨c', hc'⟩ := h
      exact (mem_filter.1 hc').2 (hall c')
    rw [firstGood, dite_eq_left h, min'_eq_iff]
    simp only [mem_filter, mem_univ, true_and, hn, and_false, or_false]
    refine and_congr_right fun _ => ⟨fun H c' hc' => ?_, fun H c' hc' => ?_⟩
    · by_contra hF
      exact absurd (H c' hF) (not_le.2 hc')
    · exact le_of_not_gt fun hlt => hc' (H c' hlt)
  · have hall : ∀ c', ω ∈ F c' := fun c' => by
      by_contra hc'
      exact h ⟨c', mem_filter.2 ⟨mem_univ _, hc'⟩⟩
    rw [firstGood, dite_eq_right h]
    simp only [hall, not_true_eq_false, false_or, implies_true, and_true]
    exact eq_comm

/-- The choice succeeds if a candidate succeeds, and it differs from the nominal candidate `0` only
if the test of the nominal candidate fails. -/
theorem firstGood_spec {k : ℕ} (F : Fin (k + 1) → Set Ω) (ω : Ω) :
    ((∃ c, ω ∉ F c) → ω ∉ F (firstGood F ω)) ∧ (firstGood F ω ≠ 0 → ω ∈ F 0) := by
  rcases (firstGood_eq_iff F ω _).1 rfl with ⟨h, hlt⟩ | ⟨h0, hall⟩
  · exact ⟨fun _ => h, fun hne => hlt 0 (Fin.pos_iff_ne_zero.2 hne)⟩
  · exact ⟨fun ⟨c, hc⟩ => absurd (hall c) hc, fun hne => absurd h0 hne⟩

/-- The choice is measurable for every σ-algebra that contains the failure events. -/
theorem firstGood_meas {k : ℕ} {m : MeasurableSpace Ω} {F : Fin (k + 1) → Set Ω}
    (hF : ∀ c, MeasurableSet[m] (F c)) : Measurable[m] (firstGood F) := by
  refine measurable_to_countable' fun c => ?_
  have hfirst : MeasurableSet[m] ((F c)ᶜ ∩ ⋂ c' ∈ Set.Iio c, F c') :=
    (hF c).compl.inter (MeasurableSet.biInter (Set.to_countable _) fun c' _ => hF c')
  have hnone : MeasurableSet[m] ({_ω : Ω | c = 0} ∩ ⋂ c', F c') :=
    (MeasurableSet.const _).inter (MeasurableSet.iInter hF)
  have e : firstGood F ⁻¹' {c} =
      ((F c)ᶜ ∩ ⋂ c' ∈ Set.Iio c, F c') ∪ ({_ω : Ω | c = 0} ∩ ⋂ c', F c') := by
    ext ω
    simp [firstGood_eq_iff]
  rw [e]
  exact hfirst.union hnone

/-- An event that reads only the coordinates in `S` is unchanged if the coordinates outside `S` are
replaced by those of a base point, for the tests of §36.1 [inw:30.1]. -/
private theorem preimage_updateFinset {σ : Type} [DecidableEq σ] {E : σ → Type} (S : Finset σ)
    (X₀ : ∀ x, E x) {G : Set (∀ x, E x)}
    (hr : ∀ X X' : ∀ x, E x, (∀ x ∈ S, X x = X' x) → (X ∈ G ↔ X' ∈ G)) :
    (fun (X : ∀ x, E x) (x : S) => X x) ⁻¹' (Function.updateFinset X₀ S ⁻¹' G) = G := by
  ext X
  exact hr _ _ fun x hx => by simp [Function.updateFinset, hx]

/-- Tests that read disjoint sets of coordinates are independent under a product law. -/
theorem tests_indep {σ q : Type} [Fintype σ] {E : σ → Type} [∀ x, MeasurableSpace (E x)]
    (μ : ∀ x, Measure (E x)) [∀ x, IsProbabilityMeasure (μ x)] (R : q → Finset σ)
    (hR : ∀ i i', i ≠ i' → Disjoint (R i) (R i')) (F : q → Set (∀ x, E x))
    (hF : ∀ i, MeasurableSet (F i))
    (hr : ∀ i (X X' : ∀ x, E x), (∀ x ∈ R i, X x = X' x) → (X ∈ F i ↔ X' ∈ F i)) :
    iIndepSet F (Measure.pi μ) := by
  classical
  have hX : iIndepFun (fun x (X : ∀ x, E x) => X x) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ y => y) fun _ => aemeasurable_id
  have : ∀ x, Nonempty (E x) := fun x => nonempty_of_isProbabilityMeasure (μ x)
  obtain ⟨X₀⟩ : Nonempty (∀ x, E x) := inferInstance
  rw [iIndepSet_iff_meas_biInter hF]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [set_biInter_insert, prod_insert ha, ← ih]
    have hd : Disjoint (R a) (s.biUnion R) :=
      (disjoint_biUnion_right _ _ _).2 fun i hi => hR a i fun h => ha (h ▸ hi)
    have hG : MeasurableSet (⋂ i ∈ s, F i) := s.measurableSet_biInter fun i _ => hF i
    have hrG : ∀ X X' : ∀ x, E x, (∀ x ∈ s.biUnion R, X x = X' x) →
        (X ∈ ⋂ i ∈ s, F i ↔ X' ∈ ⋂ i ∈ s, F i) := fun X X' h => by
      simp only [Set.mem_iInter]
      exact forall₂_congr fun i hi => hr i X X' fun x hx => h x (mem_biUnion.2 ⟨i, hi, hx⟩)
    have key := (hX.indepFun_finset _ _ hd fun x => measurable_pi_apply x)
      |>.measure_inter_preimage_eq_mul _ _
        (measurable_updateFinset (s := R a) (x := X₀) (hF a))
        (measurable_updateFinset (s := s.biUnion R) (x := X₀) hG)
    rwa [preimage_updateFinset _ _ (hr a), preimage_updateFinset _ _ hrG] at key

/-- No success in some box, §36.1 [inw:30.1]: at most `#ι p^{k+1}`. -/
theorem no_success [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    {F : ι → Fin (k + 1) → Set Ω} (hF : ∀ j c, MeasurableSet (F j c))
    (hi : ∀ j, iIndepSet (F j) μ) {p : ENNReal} (hp : ∀ j c, μ (F j c) ≤ p) :
    μ {ω | ∃ j, ∀ c, ω ∈ F j c} ≤ Fintype.card ι * p ^ (k + 1) := by
  have e : {ω | ∃ j, ∀ c, ω ∈ F j c} = ⋃ j, ⋂ c ∈ (univ : Finset (Fin (k + 1))), F j c := by
    ext ω
    simp
  have h1 : ∀ j ∈ (univ : Finset ι),
      μ (⋂ c ∈ (univ : Finset (Fin (k + 1))), F j c) ≤ p ^ (k + 1) := fun j _ => by
    rw [(hi j).meas_biInter]
    exact (prod_le_pow_card _ _ _ fun c _ => hp j c).trans_eq (by rw [card_univ, Fintype.card_fin])
  rw [e]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (sum_le_card_nsmul _ _ _ h1).trans_eq ?_
  rw [card_univ, nsmul_eq_mul]

open Classical in
/-- At least `m` nominal failures in a set `S` of boxes, §36.1 [inw:30.1]: at most `(#S p)^m`. -/
theorem many_failures [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Finset ι)
    {F : ι → Set Ω} (hF : ∀ j, MeasurableSet (F j)) (hi : iIndepSet F μ) {p : ENNReal}
    (hp : ∀ j, μ (F j) ≤ p) (m : ℕ) :
    μ {ω | m ≤ (S.filter fun j => ω ∈ F j).card} ≤ (S.card * p) ^ m := by
  have hsub : {ω | m ≤ (S.filter fun j => ω ∈ F j).card} ⊆
      ⋃ M ∈ S.powersetCard m, ⋂ j ∈ M, F j := by
    intro ω hω
    obtain ⟨M, hM, hc⟩ := exists_subset_card_eq hω
    simp only [Set.mem_iUnion, Set.mem_iInter, mem_powersetCard, exists_prop]
    exact ⟨M, ⟨hM.trans (filter_subset _ _), hc⟩, fun j hj => (mem_filter.1 (hM hj)).2⟩
  have h1 : ∀ M ∈ S.powersetCard m, μ (⋂ j ∈ M, F j) ≤ p ^ m := fun M hM => by
    rw [hi.meas_biInter]
    exact (prod_le_pow_card _ _ _ fun j _ => hp j).trans_eq (by rw [(mem_powersetCard.1 hM).2])
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [card_powersetCard, nsmul_eq_mul, mul_pow]
  gcongr
  exact_mod_cast Nat.choose_le_pow _ _

end AndersonEdge
