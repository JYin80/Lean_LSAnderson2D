module

public import Mathlib.Data.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# F_σ sets, section counts and projections

Countable unions of closed sets, their closure properties and measurability; the number of
points of a section of an F_σ subset of `Ω × ℝ` is a measurable function; and the projection of
an F_σ set along a compact factor is F_σ.
-/

@[expose] public section

open MeasureTheory Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-- A countable union of closed sets. -/
def IsFsigma {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

/-- A closed set is F_σ. -/
theorem isFsigma_of_isClosed {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s) :
    IsFsigma s :=
  ⟨fun _ => s, fun _ => hs, (Set.iUnion_const s).symm⟩

/-- A countable union of F_σ sets is F_σ. -/
theorem IsFsigma.iUnion {X : Type*} [TopologicalSpace X] {s : ℕ → Set X}
    (hs : ∀ n, IsFsigma (s n)) : IsFsigma (⋃ n, s n) := by
  choose F hF hs using hs
  refine ⟨fun k => F k.unpair.1 k.unpair.2, fun k => hF _ _, ?_⟩
  rw [Set.iUnion_unpair F]
  exact Set.iUnion_congr hs

/-- The union of two F_σ sets is F_σ. -/
theorem IsFsigma.union {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsFsigma s)
    (ht : IsFsigma t) : IsFsigma (s ∪ t) := by
  obtain ⟨F, hF, rfl⟩ := hs
  obtain ⟨H, hH, rfl⟩ := ht
  exact ⟨fun n => F n ∪ H n, fun n => (hF n).union (hH n), (Set.iUnion_union_distrib F H).symm⟩

/-- The intersection of two F_σ sets is F_σ. -/
theorem IsFsigma.inter {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsFsigma s)
    (ht : IsFsigma t) : IsFsigma (s ∩ t) := by
  obtain ⟨F, hF, rfl⟩ := hs
  obtain ⟨H, hH, rfl⟩ := ht
  refine ⟨fun k => F k.unpair.1 ∩ H k.unpair.2, fun k => (hF _).inter (hH _), ?_⟩
  rw [Set.iUnion_unpair fun i j => F i ∩ H j, Set.iUnion_inter]
  simp_rw [Set.inter_iUnion]

/-- An F_σ set is Borel. -/
theorem IsFsigma.measurableSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {s : Set X} (hs : IsFsigma s) : MeasurableSet s := by
  obtain ⟨F, hF, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hF n).measurableSet

/-- The preimage of an F_σ set under a continuous map is F_σ. -/
private theorem isFsigma_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {s : Set Y} (hs : IsFsigma s) : IsFsigma (f ⁻¹' s) := by
  obtain ⟨F, hF, rfl⟩ := hs
  exact ⟨fun n => f ⁻¹' F n, fun n => (hF n).preimage hf, Set.preimage_iUnion⟩

/-- A finite intersection of F_σ sets is F_σ. -/
private theorem isFsigma_iInter_finite {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {s : ι → Set X} (hs : ∀ i, IsFsigma (s i)) : IsFsigma (⋂ i, s i) := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ t : Finset ι, IsFsigma (⋂ i ∈ t, s i) := by
    intro t
    induction t using Finset.induction with
    | empty => simpa using isFsigma_of_isClosed (isClosed_univ (X := X))
    | insert a t _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hs a).inter ih
  simpa using h Finset.univ

/-! ### P1, P2: section counts and projection along a compact factor -/

/-- P2: the projection of an F_σ subset of `X × V` whose second coordinates lie in a compact
set is F_σ. -/
theorem isFsigma_image_fst {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    {G : Set (X × V)} {K : Set V} (hG : IsFsigma G) (hK : IsCompact K)
    (hGK : ∀ p ∈ G, p.2 ∈ K) : IsFsigma (Prod.fst '' G) := by
  obtain ⟨F, hF, rfl⟩ := hG
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine ⟨fun n => Prod.fst '' F n, fun n => ?_, Set.image_iUnion⟩
  have hι : Continuous (Prod.map id Subtype.val : X × K → X × V) :=
    continuous_id.prodMap continuous_subtypeVal
  have himage : Prod.fst '' F n =
      Prod.fst '' ((Prod.map id Subtype.val : X × K → X × V) ⁻¹' F n) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, hGK p (Set.mem_iUnion.2 ⟨n, hp⟩)⟩), hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
  change IsClosed (Prod.fst '' F n)
  rw [himage]
  exact isClosedMap_fst_of_compactSpace _ ((hF n).preimage hι)

/-- The set of `ω` whose section has at least `n` points is F_σ: it is the projection of the
set of pairs of `ω` and an injective `n`-tuple of points of the section. -/
private theorem isFsigma_le_encard_section {Ω : Type*} [TopologicalSpace Ω] {P : Set (Ω × ℝ)}
    (hP : IsFsigma P) (n : ℕ) :
    IsFsigma {ω | (n : ℕ∞) ≤ ({t | (ω, t) ∈ P} : Set ℝ).encard} := by
  have hinj : IsFsigma {p : Ω × (Fin n → ℝ) | Function.Injective p.2} := by
    have hopen : IsOpen {t : Fin n → ℝ | Function.Injective t} := by
      have h : {t : Fin n → ℝ | Function.Injective t} = ⋂ i, ⋂ j, {t | t i = t j → i = j} := by
        ext t
        simp [Function.Injective]
      rw [h]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using isOpen_ne_fun (continuous_apply (A := fun _ : Fin n => ℝ) i)
          (continuous_apply j)
    obtain ⟨F, hF, -, hU, -⟩ := hopen.exists_iUnion_isClosed
    exact isFsigma_preimage continuous_snd ⟨F, hF, hU.symm⟩
  let G : Set (Ω × (Fin n → ℝ)) :=
    {p | Function.Injective p.2} ∩ ⋂ i, (fun p => (p.1, p.2 i)) ⁻¹' P
  have hG : IsFsigma G :=
    hinj.inter (isFsigma_iInter_finite fun i =>
      isFsigma_preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)) hP)
  have himage : {ω | (n : ℕ∞) ≤ ({t | (ω, t) ∈ P} : Set ℝ).encard} =
      ⋃ m : ℕ, Prod.fst '' (G ∩ Prod.snd ⁻¹' Metric.closedBall 0 (m : ℝ)) := by
    rw [← Set.image_iUnion, ← Set.inter_iUnion, ← Set.preimage_iUnion,
      Metric.iUnion_closedBall_nat, Set.preimage_univ, Set.inter_univ]
    ext ω
    rw [Set.mem_ofPred_eq, Set.le_encard_iff_exists_fin_injective]
    constructor
    · rintro ⟨t, ht, hti⟩
      exact ⟨(ω, t), ⟨hti, Set.mem_iInter.2 ht⟩, rfl⟩
    · rintro ⟨p, ⟨hti, ht⟩, rfl⟩
      exact ⟨p.2, Set.mem_iInter.1 ht, hti⟩
  rw [himage]
  exact IsFsigma.iUnion fun m =>
    isFsigma_image_fst
      (hG.inter (isFsigma_of_isClosed (Metric.isClosed_closedBall.preimage continuous_snd)))
      (isCompact_closedBall 0 (m : ℝ)) fun p hp => hp.2

/-- A function into `ℕ∞` whose upper level sets at the finite levels are measurable is
measurable. -/
private theorem measurable_enat_of_le {α : Type*} [MeasurableSpace α] {f : α → ℕ∞}
    (hf : ∀ n : ℕ, MeasurableSet {a | (n : ℕ∞) ≤ f a}) : Measurable f := by
  refine measurable_to_countable' fun k => ?_
  induction k using ENat.recTopCoe with
  | top =>
    have h : f ⁻¹' {⊤} = ⋂ n : ℕ, {a | (n : ℕ∞) ≤ f a} := by
      ext a
      simp [ENat.eq_top_iff_forall_ge]
    rw [h]
    exact MeasurableSet.iInter hf
  | coe k =>
    have h : f ⁻¹' {(k : ℕ∞)} =
        {a | (k : ℕ∞) ≤ f a} ∩ {a | ((k + 1 : ℕ) : ℕ∞) ≤ f a}ᶜ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      induction f a using ENat.recTopCoe with
      | top => simp
      | coe m =>
        norm_cast
        omega
    rw [h]
    exact (hf k).inter (hf (k + 1)).compl

/-- P1: the number of points of the `ω`-section of an F_σ subset of `Ω × ℝ`, read in
`[0, ∞]`, is a measurable function of `ω`. -/
theorem measurable_encard_section {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {P : Set (Ω × ℝ)} (hP : IsFsigma P) :
    Measurable fun ω => ((({t | (ω, t) ∈ P} : Set ℝ).encard : ℕ∞) : ℝ≥0∞) := by
  have hcount : Measurable fun ω => ({t | (ω, t) ∈ P} : Set ℝ).encard :=
    measurable_enat_of_le fun n => (isFsigma_le_encard_section hP n).measurableSet
  exact (measurable_of_countable ENat.toENNReal).comp hcount

end Anderson2D
