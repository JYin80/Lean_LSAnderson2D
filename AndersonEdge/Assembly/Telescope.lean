module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The sum over the nodes

§43.5 [sub:joint-5]: a finite chain of reached events with joint failure probabilities, the static
event, the event of the forest and the native event, each charged once.
-/

@[expose] public section

open MeasureTheory

namespace AndersonEdge

/-- The chain of the reached events `R 0, …, R N`: a path that fails is outside the static event,
outside the event of the forest, or outside the native event, or fails at the start, or at one step,
or on the last leg. No event is required to be measurable. -/
theorem joint_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (R : ℕ → Set Ω)
    (S F W Bad : Set Ω) (N : ℕ) {δ δ₁ : ENNReal} (h0 : μ (R 0)ᶜ ≤ δ) (hS : μ Sᶜ ≤ 2 * δ)
    (hF : μ Fᶜ ≤ δ) (hW : μ Wᶜ ≤ δ)
    (h : ∀ m < N, μ (R m ∩ (R (m + 1))ᶜ ∩ S ∩ W ∩ F) ≤ δ₁) (hB : μ (R N ∩ Bad) ≤ δ) :
    μ Bad ≤ 6 * δ + N * δ₁ := by
  have hsub : Bad ⊆ Sᶜ ∪ Fᶜ ∪ Wᶜ ∪ (R 0)ᶜ ∪ (R N ∩ Bad) ∪
      ⋃ m ∈ Finset.range N, (R m ∩ (R (m + 1))ᶜ ∩ S ∩ W ∩ F) := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      Finset.mem_range, not_or, not_exists, not_and, not_not] at hc
    obtain ⟨⟨⟨⟨⟨hs, hf⟩, hw⟩, h0⟩, hl⟩, hm⟩ := hc
    have hall : ∀ m ≤ N, ω ∈ R m := by
      intro m
      induction m with
      | zero => exact fun _ => h0
      | succ m ih =>
        intro hmN
        by_contra hn
        exact hm m hmN ⟨⟨⟨ih (by omega), hn⟩, hs⟩, hw⟩ hf
    exact hl (hall N le_rfl) hω
  calc μ Bad ≤ μ (Sᶜ ∪ Fᶜ ∪ Wᶜ ∪ (R 0)ᶜ ∪ (R N ∩ Bad) ∪
        ⋃ m ∈ Finset.range N, (R m ∩ (R (m + 1))ᶜ ∩ S ∩ W ∩ F)) := measure_mono hsub
    _ ≤ μ Sᶜ + μ Fᶜ + μ Wᶜ + μ (R 0)ᶜ + μ (R N ∩ Bad) +
        ∑ m ∈ Finset.range N, μ (R m ∩ (R (m + 1))ᶜ ∩ S ∩ W ∩ F) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ (measure_biUnion_finset_le _ _))
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 2 * δ + δ + δ + δ + δ + ∑ _m ∈ Finset.range N, δ₁ := by
        refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hS hF) hW) h0) hB) ?_
        exact Finset.sum_le_sum fun m hm => h m (Finset.mem_range.1 hm)
    _ = 6 * δ + N * δ₁ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The number of terms against the reserve `5T`: with `10⁸ + 502` steps of at most ten classes each
and six further terms, `T ≥ 5` suffices. -/
theorem joint_budget {A₀ T : ℝ} (hT : 5 ≤ T) :
    6 * ENNReal.ofReal (Real.exp (-((A₀ + 5) * T))) +
      ((10 ^ 8 + 502 : ℕ) : ENNReal) * ENNReal.ofReal (10 * Real.exp (-((A₀ + 5) * T))) ≤
        ENNReal.ofReal (Real.exp (-(A₀ * T))) := by
  have h4 : (6 : ENNReal) = ENNReal.ofReal 6 := by simp
  have hn : ((10 ^ 8 + 502 : ℕ) : ENNReal) = ENNReal.ofReal (10 ^ 8 + 502) := by
    rw [← ENNReal.ofReal_natCast]; norm_num
  rw [h4, hn, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-((A₀ + 5) * T)) = Real.exp (-(A₀ * T)) * Real.exp (-(5 * T)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (2 : ℝ) ^ 32 ≤ Real.exp 25 := by
    have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (2 : ℝ) ^ 32 ≤ 2.7 ^ 25 := by norm_num
      _ ≤ Real.exp 1 ^ 25 := by gcongr
      _ = Real.exp 25 := by rw [← Real.exp_natCast_mul]; norm_num
  have h3 : Real.exp 25 ≤ Real.exp (5 * T) := Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-(5 * T)) * Real.exp (5 * T) = 1 := by rw [← Real.exp_add]; simp
  have h6 := Real.exp_pos (-(5 * T))
  have h7 : 1000005100 * Real.exp (-(5 * T)) ≤ 1 := by
    calc 1000005100 * Real.exp (-(5 * T)) ≤ Real.exp (5 * T) * Real.exp (-(5 * T)) := by
          gcongr; norm_num at h2; linarith
      _ = 1 := by rw [mul_comm]; exact h5
  rw [h1]
  nlinarith [Real.exp_pos (-(A₀ * T))]

end AndersonEdge
