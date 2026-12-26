module

public import AndersonEdge.Cond.Count
public import AndersonEdge.Cond.Pair
public import AndersonEdge.Cond.Rows

/-!
# The size of the mean and the smallest windows

(70.4) [disp:conditional:4] and the conditional sample mean in windows of length at most `s⁻⁴⁴`,
where `44 = P + 10` for the power `P = 34` of (70.3) [disp:conditional:3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The mean number `μ` of states of a torus with coordinate in `I`, §70 [conditional]. -/
def stateMean (l : ℕ) [NeZero l] (sg h : ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, torusSum (l := l) (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω ∂noiseLaw l

omit [NeZero l] in
/-- The area of the torus of side `l` in scaled units, `h² l² = (l h)²`, §70 [conditional]. -/
private theorem side_sq {h : ℝ} (hh : 0 < h) : ENNReal.ofReal (h ^ 2) * (l : ℝ≥0∞) ^ 2 =
    ENNReal.ofReal ((l * h) ^ 2) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_comm]

/-- The disorder `h⁻²` of a positive mesh is positive, §70 [conditional]. -/
private theorem disorder_pos {h : ℝ} (hh : 0 < h) : 0 < invDisorder h := by
  unfold invDisorder; positivity

/-- The mean count is the mean density times the number of sites, (2.4) [eq:intensity], and it is
positive and finite for a window of positive length. -/
theorem stateMean_total {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {I : Set ℝ}
    (hI : MeasurableSet I) :
    stateMean l sg h I = (l : ℝ≥0∞) ^ 2 *
        (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h I) (fun _ => 1) ∧
      stateMean l sg h I ≠ ∞ ∧ (0 < volume I → stateMean l sg h I ≠ 0) := by
  have hM : 0 < invDisorder h := disorder_pos hh
  have hl0 : (l : ℝ≥0∞) ^ 2 ≠ 0 := by
    have := NeZero.ne l; positivity
  have hlt : (l : ℝ≥0∞) ^ 2 ≠ ∞ := by finiteness
  have e : stateMean l sg h I = (l : ℝ≥0∞) ^ 2 * (Space.torus l (NeZero.pos l)).total
      (invDisorder h) (branchSet sg h I) (fun _ => 1) := by
    unfold Space.total Space.intensity stateMean
    exact (ENNReal.mul_div_cancel hl0 hlt).symm
  refine ⟨e, ?_, fun hv => ?_⟩
  · rw [e]
    exact ENNReal.mul_ne_top hlt (ne_top_of_le_ne_top ENNReal.one_ne_top
      (Space.total_le_one _ _ _))
  · rw [e]
    refine mul_ne_zero hl0 (Space.total_pos _ hM ((measurableSet_branchSet_iff hsg hh I).2 hI)
      ?_).ne'
    rw [volume_branchSet hsg hh]
    exact ENNReal.mul_pos (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) hv.ne'

/-- **The size of the mean (70.4) [disp:conditional:4]**: `s^{2-d} w ≤ μ ≤ s^{2+d} w`, for every
Borel set within two units of the center, with `|I|` in place of `w`. -/
theorem stateMean_bounds {β D d sg h u : ℝ} (hsg : IsEdgeSign sg)
    (H : SampleInputs β D d sg h u l) {I : Set ℝ} (hI : I ⊆ Set.Icc (u - 2) (u + 2))
    (hIm : MeasurableSet I) :
    ENNReal.ofReal ((l * h) ^ (2 - d)) * volume I ≤ stateMean l sg h I ∧
      stateMean l sg h I ≤ ENNReal.ofReal ((l * h) ^ (2 + d)) * volume I := by
  have hh := H.big.range.h_pos
  have hs : 0 < l * h := by have := H.big.range.R_ge; linarith
  have e2 : (l * h) ^ (2 + d) = (l * h) ^ 2 * (l * h) ^ d := by
    rw [Real.rpow_add hs]; norm_cast
  have e3 : (l * h) ^ (2 - d) = (l * h) ^ 2 * (l * h) ^ (-d) := by
    rw [sub_eq_add_neg, Real.rpow_add hs]; norm_cast
  have htot := (stateMean_total (l := l) hsg hh hIm).1
  constructor
  · rw [htot, e3]
    calc _ = (l : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (h ^ 2 * (l * h) ^ (-d)) * volume I) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ← side_sq hh]
          ring
      _ ≤ _ := by gcongr; exact H.lower I hI hIm
  · rw [htot, e2]
    calc _ ≤ (l : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (h ^ 2 * (l * h) ^ d) * volume I) := by
          gcongr; exact H.big.upper I hI hIm
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ← side_sq hh]
          ring

/-- The mean count `μ'` of the squares: at most `s^d |I|` per scaled area,
§70.2 [ss:conditional:2]. -/
theorem boxMean_le {β D d sg h u s : ℝ} (hsg : IsEdgeSign sg)
    (H : SideInputs β D d sg h u s l) {I : Set ℝ} (hI : I ⊆ Set.Icc (u - 2) (u + 2))
    (hIm : MeasurableSet I) :
    stateMean l sg h I ≤ ENNReal.ofReal ((l * h) ^ 2 * s ^ d) * volume I := by
  have hh := H.range.h_pos
  have hs : 0 ≤ s := by linarith [H.range.R_ge, H.range.R_le]
  rw [(stateMean_total (l := l) hsg hh hIm).1]
  calc _ ≤ (l : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (h ^ 2 * s ^ d) * volume I) := by
        gcongr; exact H.upper I hI hIm
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ← side_sq hh]
        ring

/-- "If `w ≤ s^{-P-10}`, (70.3) [disp:conditional:3] at `a = s` is at most `C s⁻⁸ μ`", with `P = 34`
and the constant absorbed by the size of `s`. -/
theorem small_pairs : ∃ s₀ : ℝ, 20 ≤ s₀ ∧ ∀ (β D d sg h u : ℝ) (l : ℕ) [NeZero l],
    IsEdgeSign sg → d ≤ 1 → s₀ ≤ l * h → SampleInputs β D d sg h u l → ∀ (w : ℝ) (I : Set ℝ),
    0 < w → w ≤ (l * h) ^ (-44 : ℝ) → I ⊆ Set.Icc (u - w / 2) (u + w / 2) → MeasurableSet I →
    volume I = ENNReal.ofReal w →
      pairMean (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1) ≤
        ENNReal.ofReal ((l * h) ^ (-8 : ℝ)) * stateMean l sg h I := by
  obtain ⟨C, hC, hpair⟩ := pair_bound
  refine ⟨20 + 2 * C, by linarith, ?_⟩
  intro β D d sg h u l _ hsg hd hs H w I hw hw' hI hIm hv
  have hr := H.big.range
  have hh := hr.h_pos
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = l * h := ⟨_, rfl⟩
  have hs20 : 20 ≤ s := hsdef ▸ hr.R_ge
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  rw [← hsdef] at hs hw' ⊢
  have hw1 : w ≤ 1 := hw'.trans (Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num))
  have hsub : I ⊆ Set.Icc (u - 2) (u + 2) := hI.trans (Set.Icc_subset_Icc (by linarith)
    (by linarith))
  have hp := hpair h l hh hr.h_le (hsdef ▸ hs20) sg hsg u w
    (by have := H.big.level; linarith) hw (by linarith) I hI hIm
  rw [← hsdef] at hp
  refine hp.trans ?_
  have hlow := (stateMean_bounds hsg H hsub hIm).1
  rw [← hsdef, hv, ← ENNReal.ofReal_mul (by positivity)] at hlow
  refine le_trans ?_ (mul_le_mul_right hlow _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : s ^ 34 * w ^ 2 ≤ s ^ (-10 : ℝ) * w := by
    calc s ^ 34 * w ^ 2 = s ^ 34 * w * w := by ring
      _ ≤ s ^ 34 * s ^ (-44 : ℝ) * w := by gcongr
      _ = _ := by rw [← Real.rpow_natCast s 34, ← Real.rpow_add hs0]; norm_num
  have e2 : s ^ (-20 : ℝ) * w ≤ s ^ (-10 : ℝ) * w := by
    gcongr
    norm_num
  have e3 : 2 * C * s ^ (-10 : ℝ) ≤ s ^ (-8 : ℝ) * s ^ (2 - d) := by
    calc 2 * C * s ^ (-10 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (-10 : ℝ) := by
          rw [Real.rpow_one]; gcongr; linarith
      _ = s ^ (-9 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      _ ≤ s ^ (-8 + (2 - d)) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
      _ = _ := Real.rpow_add hs0 _ _
  calc C * (s ^ 34 * w ^ 2 + s ^ (-20 : ℝ) * w) ≤ C * (s ^ (-10 : ℝ) * w + s ^ (-10 : ℝ) * w) := by
        gcongr
    _ = 2 * C * s ^ (-10 : ℝ) * w := by ring
    _ ≤ s ^ (-8 : ℝ) * s ^ (2 - d) * w := by gcongr
    _ = _ := by ring

end AndersonEdge
