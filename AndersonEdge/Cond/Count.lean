module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Random counts with few pairs

A count `N` with mean `μ` and pair mean `E N (N - 1) ≤ ε μ`: the probability of `N > 0` is `μ` up to
`ε μ / 2`, and the conditional mean of a mark is its intensity mean up to `2 ε`. This is the
argument for the smallest windows after (70.4) [disp:conditional:4], for any count.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random count: a.e. measurable with values in the natural numbers, as `N = #{j : v_j ∈ I}` of
§70 [conditional]. -/
structure IsCount (P : Measure Ω) (N : Ω → ℝ≥0∞) : Prop where
  /-- The count is a.e. measurable. -/
  meas : AEMeasurable N P
  /-- The values are natural numbers. -/
  nat : ∀ᵐ ω ∂P, ∃ k : ℕ, N ω = k

/-- The pair mean `E N (N - 1)` of (70.3) [disp:conditional:3], as an integral in `[0, ∞]`. -/
def pairMean (P : Measure Ω) (N : Ω → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ω, N ω * (N ω - 1) ∂P

variable {P : Measure Ω} {N : Ω → ℝ≥0∞}

/-- The two bounds for a mark `s ≤ k` at one natural value `k` of the count, §70.1
[ss:conditional:1]. -/
private theorem count_frac_point (k : ℕ) (s : ℝ≥0∞) (hs : s ≤ k) :
    s / k ≤ s ∧ 2 * s ≤ 2 * (s / k) + k * ((k : ℝ≥0∞) - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : s = 0 := by simpa using hs
    simp [this]
  have hk1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by positivity
  have hkt : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
  refine ⟨ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hk1), ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e1 : (((m + 1 : ℕ) : ℝ≥0∞) - 1) = m := by
    push_cast
    exact ENNReal.add_sub_cancel_right (by simp)
  rw [e1]
  set q := s / ((m + 1 : ℕ) : ℝ≥0∞) with hq
  have e2 : s = q * ((m + 1 : ℕ) : ℝ≥0∞) := (ENNReal.div_mul_cancel hk0 hkt).symm
  have hq1 : q ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
  rw [e2]
  have e3 : 2 * (q * ((m + 1 : ℕ) : ℝ≥0∞)) = 2 * q + q * (2 * m) := by push_cast; ring
  rw [e3]
  gcongr 2 * q + ?_
  calc q * (2 * m) ≤ 1 * (2 * m) := by gcongr
    _ = ((2 * m : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ ≤ (((m + 1) * m : ℕ) : ℝ≥0∞) := by
        refine Nat.cast_le.2 ?_
        rcases m with _ | m
        · simp
        · nlinarith
    _ = _ := by push_cast; ring

/-- A mark between `0` and `N`: its fraction differs from the mark itself by at most half of the
pair mean, §70.1 [ss:conditional:1]. -/
theorem count_fraction (h : IsCount P N) {S : Ω → ℝ≥0∞} (hS : AEMeasurable S P)
    (hle : ∀ᵐ ω ∂P, S ω ≤ N ω) : ∫⁻ ω, S ω / N ω ∂P ≤ ∫⁻ ω, S ω ∂P ∧
      2 * ∫⁻ ω, S ω ∂P ≤ 2 * ∫⁻ ω, S ω / N ω ∂P + pairMean P N := by
  have hk : ∀ᵐ ω ∂P, S ω / N ω ≤ S ω ∧ 2 * S ω ≤ 2 * (S ω / N ω) + N ω * (N ω - 1) := by
    filter_upwards [h.nat, hle] with ω ⟨k, hk⟩ hs
    rw [hk] at hs ⊢
    exact count_frac_point k _ hs
  refine ⟨lintegral_mono_ae (hk.mono fun ω h => h.1), ?_⟩
  have hd : AEMeasurable (fun ω => S ω / N ω) P := hS.div h.meas
  unfold pairMean
  rw [← lintegral_const_mul'' _ hS, ← lintegral_const_mul'' _ hd,
    ← lintegral_add_left' (hd.const_mul _)]
  exact lintegral_mono_ae (hk.mono fun ω h => h.2)

/-- The fraction of the count itself integrates to `P(N > 0)`, §70.1 [ss:conditional:1]. -/
private theorem count_self_fraction (h : IsCount P N) :
    ∫⁻ ω, N ω / N ω ∂P = P {ω | N ω ≠ 0} := by
  have e : (fun ω => N ω / N ω) =ᵐ[P] {ω | N ω ≠ 0}.indicator 1 := by
    filter_upwards [h.nat] with ω ⟨k, hk⟩
    by_cases h0 : N ω = 0
    · rw [Set.indicator_of_notMem (fun h => absurd h0 h), h0, ENNReal.zero_div]
    · rw [Set.indicator_of_mem (by exact h0), ENNReal.div_self h0 (by rw [hk]; simp), Pi.one_apply]
  rw [lintegral_congr_ae e, lintegral_indicator_one₀]
  exact h.meas.nullMeasurableSet_preimage (measurableSet_singleton 0).compl

/-- `P(N > 0) ≤ E N ≤ P(N > 0) + E N (N - 1) / 2`: "multiple states contribute at most the pair
expectation", §70.1 [ss:conditional:1]. -/
theorem count_prob (h : IsCount P N) :
    P {ω | N ω ≠ 0} ≤ ∫⁻ ω, N ω ∂P ∧
      2 * ∫⁻ ω, N ω ∂P ≤ 2 * P {ω | N ω ≠ 0} + pairMean P N := by
  have := count_fraction h h.meas (ae_of_all _ fun _ => le_rfl)
  rwa [count_self_fraction h] at this

/-- `P(N > 0) = (1 + O(ε)) μ` if the pair mean is at most `ε μ`, after (70.4)
[disp:conditional:4]. -/
theorem count_prob_ge (h : IsCount P N) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hμ : ∫⁻ ω, N ω ∂P ≠ ∞) (hp : pairMean P N ≤ ENNReal.ofReal ε * ∫⁻ ω, N ω ∂P) :
    ENNReal.ofReal (1 - ε / 2) * ∫⁻ ω, N ω ∂P ≤ P {ω | N ω ≠ 0} := by
  obtain ⟨h1, h2⟩ := count_prob h
  have hP : P {ω | N ω ≠ 0} ≠ ∞ := ne_top_of_le_ne_top hμ h1
  have h3 := h2.trans (add_le_add le_rfl hp)
  lift (∫⁻ ω, N ω ∂P) to NNReal using hμ with μ
  lift P {ω | N ω ≠ 0} to NNReal using hP with p
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal] at *
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end AndersonEdge
