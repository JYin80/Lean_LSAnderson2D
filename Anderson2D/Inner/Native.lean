module

public import Anderson2D.Grid.Space
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The native event

The success event as a measurable set of potentials, §33.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Anderson2D

noncomputable section

namespace Anderson2D.Inner

/-- A measurable set of finite measure in a standard Borel space contains, up to a null set, a
countable union of sets whose images under a given measurable map are measurable. -/
private theorem native_exists_core {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] (μ : Measure Ω) [IsFiniteMeasure μ] {V : Ω → E}
    (hV : Measurable V) {G : Set Ω} (hG : MeasurableSet G) :
    ∃ K : ℕ → Set Ω, (∀ n, K n ⊆ G) ∧ (∀ n, MeasurableSet (V '' K n)) ∧
      μ (G \ ⋃ n, K n) = 0 := by
  let u := upgradeStandardBorel Ω
  let _ := upgradeStandardBorel E
  obtain ⟨t, hle, hc, hp⟩ := hV.exists_continuous
  have hb : @BorelSpace Ω t _ := by
    refine @BorelSpace.mk Ω t _ ?_
    rw [eq_borel_upgradeStandardBorel Ω]
    exact (borel_eq_borel_of_le hp u.toPolishSpace hle).symm
  have key : ∀ n : ℕ, ∃ K, K ⊆ G ∧ MeasurableSet (V '' K) ∧
      μ (G \ K) < ((n : ENNReal) + 1)⁻¹ := by
    intro n
    let _ := t
    obtain ⟨K, h1, h2, h3⟩ := hG.exists_isCompact_sdiff_lt (measure_ne_top μ G)
      (ε := ((n : ENNReal) + 1)⁻¹) (by simp)
    exact ⟨K, h1, (h2.image hc).measurableSet, h3⟩
  choose K h1 h2 h3 using key
  refine ⟨K, h1, h2, ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => ((n : ENNReal) + 1)⁻¹) Filter.atTop (nhds 0) := by
    simpa using (Filter.tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) zero_le
  exact (measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion K n))).trans (h3 n).le

/-- From the enlarged space to a measurable set of potentials. -/
theorem inner_native {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → E) (hV : Measurable V)
    (Good : Set Ω) (r : ENNReal) (hr : μ Goodᶜ ≤ r) (Q : E → Prop) (hQ : ∀ ω ∈ Good, Q (V ω)) :
    ∃ S : Set E, MeasurableSet S ∧ (∀ v ∈ S, Q v) ∧ (μ.map V) Sᶜ ≤ r := by
  obtain ⟨K, hK, hm, h0⟩ :=
    native_exists_core μ hV (measurableSet_toMeasurable μ Goodᶜ).compl
  have hS : MeasurableSet (⋃ n, V '' K n) := MeasurableSet.iUnion hm
  refine ⟨⋃ n, V '' K n, hS, ?_, ?_⟩
  · intro v hv
    obtain ⟨n, ω, hω, rfl⟩ := Set.mem_iUnion.1 hv
    refine hQ ω (by_contra fun h => hK n hω (subset_toMeasurable μ Goodᶜ h))
  · rw [Measure.map_apply hV hS.compl]
    have hsub : V ⁻¹' (⋃ n, V '' K n)ᶜ ⊆
        toMeasurable μ Goodᶜ ∪ ((toMeasurable μ Goodᶜ)ᶜ \ ⋃ n, K n) := by
      intro ω hω
      by_cases h : ω ∈ toMeasurable μ Goodᶜ
      · exact Or.inl h
      · refine Or.inr ⟨h, fun h' => hω ?_⟩
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h'
        exact Set.mem_iUnion.2 ⟨n, ω, hn, rfl⟩
    calc μ (V ⁻¹' (⋃ n, V '' K n)ᶜ)
        ≤ μ (toMeasurable μ Goodᶜ) + μ ((toMeasurable μ Goodᶜ)ᶜ \ ⋃ n, K n) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ Goodᶜ := by rw [h0, add_zero, measure_toMeasurable]
      _ ≤ r := hr

end Anderson2D.Inner
