module

public import Anderson2D.Count.WindowScales
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Windows inside an interval

Covers and packings of an energy interval by the windows of Theorem 1 [thm:bulk], §2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-- The height `h` of (2.3) [bulk:scale] is `M`-Lipschitz. -/
theorem windowCover_height_sub_le {M : ℝ} (hM : 0 < M) (E F : ℝ) :
    |height M E - height M F| ≤ M * |E - F| := by
  have key : ∀ x y : ℝ, |x| ≤ |y| → |height M x - height M y| ≤ M * |x - y| := by
    intro x y hxy
    have hi : 0 < M⁻¹ := inv_pos.2 hM
    have hx : 0 < |x| + M⁻¹ := by positivity
    have hy : 0 < |y| + M⁻¹ := by positivity
    have h1 : |height M x - height M y| ≤
        |Real.log (1 / (|x| + M⁻¹)) - Real.log (1 / (|y| + M⁻¹))| := by
      unfold height
      rw [add_sub_add_left_eq_sub]
      exact abs_max_sub_max_le_abs _ _ _
    refine h1.trans ?_
    rw [one_div, one_div, Real.log_inv, Real.log_inv, abs_of_nonneg (by
      have := Real.log_le_log hx (by linarith : |x| + M⁻¹ ≤ |y| + M⁻¹)
      linarith)]
    have h2 : Real.log ((|y| + M⁻¹) / (|x| + M⁻¹)) ≤ (|y| + M⁻¹) / (|x| + M⁻¹) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h2
    have h3 : (|y| + M⁻¹) / (|x| + M⁻¹) - 1 = (|y| - |x|) / (|x| + M⁻¹) := by
      rw [div_sub_one hx.ne', add_sub_add_right_eq_sub]
    have h4 : (|y| - |x|) / (|x| + M⁻¹) ≤ M * (|y| - |x|) := by
      rw [div_le_iff₀ hx]
      have : 1 ≤ M * (|x| + M⁻¹) := by
        rw [mul_add, mul_inv_cancel₀ hM.ne']
        exact le_add_of_nonneg_left (mul_nonneg hM.le (abs_nonneg x))
      nlinarith [sub_nonneg.2 hxy]
    have h5 : |y| - |x| ≤ |x - y| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub y x
    have h6 := mul_le_mul_of_nonneg_left h5 hM.le
    linarith
  rcases le_total |E| |F| with h | h
  · exact key E F h
  · rw [abs_sub_comm (height M E), abs_sub_comm E]
    exact key F E h

/-- The slopes of `E ↦ E ± a / K_E` of (2.3) [bulk:scale] lie in `[1 - a, 1 + a]`. -/
theorem windowCover_slope {M a E F : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hEF : E ≤ F) :
    ((1 - a) * (F - E) ≤ (F + a / scale M F) - (E + a / scale M E) ∧
      (F + a / scale M F) - (E + a / scale M E) ≤ (1 + a) * (F - E)) ∧
    ((1 - a) * (F - E) ≤ (F - a / scale M F) - (E - a / scale M E) ∧
      (F - a / scale M F) - (E - a / scale M E) ≤ (1 + a) * (F - E)) := by
  have h := abs_le.1 (windowCover_height_sub_le hM F E)
  rw [abs_of_nonneg (sub_nonneg.2 hEF)] at h
  have hs : ∀ v, a / scale M v = a / M * height M v := fun v => by
    unfold scale
    rw [div_div_eq_mul_div, mul_div_right_comm]
  have ham : 0 ≤ a / M := div_nonneg ha hM.le
  have h1 := mul_le_mul_of_nonneg_left h.1 ham
  have h2 := mul_le_mul_of_nonneg_left h.2 ham
  have h3 : a / M * (M * (F - E)) = a * (F - E) := by
    rw [← mul_assoc, div_mul_cancel₀ a hM.ne']
  rw [mul_neg, h3] at h1
  rw [h3] at h2
  simp only [hs]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- Away from zero the height of (2.3) [bulk:scale] is bounded uniformly in `M`. -/
theorem windowCover_height_away {M δ v : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hv : δ ≤ |v|) :
    height M v ≤ 1 + max (Real.log (1 / δ)) 0 := by
  have hi : 0 < M⁻¹ := inv_pos.2 hM
  exact add_le_add le_rfl (max_le_max (Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le hδ (by linarith))) le_rfl)

/-- The half-width `1 / (2 K_E)` is the height divided by `2 M`. -/
private theorem windowCover_halfWidth (M v : ℝ) :
    1 / 2 / scale M v = height M v / (2 * M) := by
  unfold scale
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, one_mul, div_div]

/-- The cover of `J = [α, β]` in §2 [sec:intro]: at most `M |J| + 2` windows centered in `J` and
contained in `J`, for the half-width `1 / (2 K_E)`. -/
theorem windowCover_exists {M α β : ℝ} (hM : 1 ≤ M) (hlen : height M 0 / M ≤ β - α) :
    ∃ (N : ℕ) (E : Fin N → ℝ), (N : ℝ) ≤ M * (β - α) + 2 ∧
      (∀ i, E i ∈ Set.Icc α β) ∧ (∀ i, energyWindow M (1 / 2) (E i) ⊆ Set.Icc α β) ∧
      Set.Icc α β ⊆ ⋃ i, energyWindow M (1 / 2) (E i) := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  set w : ℝ → ℝ := fun v => 1 / 2 / scale M v with hw
  set w₀ : ℝ := height M 0 / (2 * M) with hw₀
  -- bounds of the half-width
  have h0 : height M 0 = 1 + Real.log M := by
    simp [height, max_eq_left (Real.log_nonneg hM)]
  have hwle : ∀ v, w v ≤ w₀ := fun v => by
    simp only [hw, windowCover_halfWidth, hw₀, h0]
    exact div_le_div_of_nonneg_right (height_le_one_add_log hM v) (by positivity)
  have hwge : ∀ v, 1 / (2 * M) ≤ w v := fun v => by
    simp only [hw, windowCover_halfWidth]
    exact div_le_div_of_nonneg_right (one_le_height M v) (by positivity)
  have hwpos : ∀ v, 0 < w v := fun v => lt_of_lt_of_le (by positivity) (hwge v)
  have h2w₀ : 2 * w₀ ≤ β - α := by
    have : 2 * w₀ = height M 0 / M := by
      rw [hw₀, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
    rwa [this]
  have hw₀0 : 0 ≤ w₀ := (hwpos 0).le.trans (hwle 0)
  -- the two endpoint maps are continuous and increasing
  have hcont : Continuous w := by
    have hh : Continuous (height M) :=
      (LipschitzWith.of_dist_le' (K := M) fun x y => by
        rw [Real.dist_eq, Real.dist_eq]
        exact windowCover_height_sub_le hM0 x y).continuous
    have : w = fun v => height M v / (2 * M) := funext fun v => windowCover_halfWidth M v
    rw [this]
    exact hh.div_const _
  have hmono : ∀ x y, x ≤ y → x - w x ≤ y - w y ∧ x + w x ≤ y + w y := fun x y hxy => by
    have h := windowCover_slope (a := 1 / 2) hM0 (by norm_num) hxy
    have h' : 0 ≤ (1 - 1 / 2) * (y - x) := mul_nonneg (by norm_num) (sub_nonneg.2 hxy)
    exact ⟨sub_nonneg.1 (h'.trans h.2.1), sub_nonneg.1 (h'.trans h.1.1)⟩
  -- the end centres
  obtain ⟨EL, hEL, hfL⟩ : ∃ x ∈ Set.Icc α (α + w₀), x - w x = α := by
    refine intermediate_value_Icc (f := fun x => x - w x) (le_add_of_nonneg_right hw₀0)
      (continuous_id.sub hcont).continuousOn ⟨?_, ?_⟩
    · exact sub_le_self _ (hwpos α).le
    · have := hwle (α + w₀)
      change α ≤ α + w₀ - w (α + w₀)
      linarith
  obtain ⟨ER, hER, hfR⟩ : ∃ x ∈ Set.Icc (β - w₀) β, x + w x = β := by
    refine intermediate_value_Icc (f := fun x => x + w x) (sub_le_self _ hw₀0)
      (continuous_id.add hcont).continuousOn ⟨?_, ?_⟩
    · have := hwle (β - w₀)
      change β - w₀ + w (β - w₀) ≤ β
      linarith
    · exact le_add_of_nonneg_right (hwpos β).le
  have hLR : EL ≤ ER := by linarith [hEL.2, hER.1]
  -- equally spaced centres, at distance at most `1 / M`
  set n : ℕ := ⌈M * (ER - EL)⌉₊ with hn
  have hx0 : 0 ≤ M * (ER - EL) := mul_nonneg hM0.le (sub_nonneg.2 hLR)
  have hnge : M * (ER - EL) ≤ n := Nat.le_ceil _
  have hnlt : (n : ℝ) < M * (ER - EL) + 1 := Nat.ceil_lt_add_one hx0
  set d : ℝ := (ER - EL) / n with hd
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.2 hLR) (Nat.cast_nonneg _)
  have hnd : (n : ℝ) * d = ER - EL := by
    rcases eq_or_ne (n : ℝ) 0 with h | h
    · have : ER - EL ≤ 0 := nonpos_of_mul_nonpos_right (h ▸ hnge) hM0
      rw [h, zero_mul]
      linarith
    · rw [hd, mul_div_cancel₀ _ h]
  have hdM : d ≤ 1 / M := by
    rcases eq_or_ne (n : ℝ) 0 with h | h
    · rw [hd, h, div_zero]
      positivity
    · have hn0 : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg _) h.symm
      rw [hd, div_le_div_iff₀ hn0 hM0, one_mul, mul_comm]
      exact hnge
  set E : ℕ → ℝ := fun i => EL + i * d with hE
  have hEmem : ∀ i ≤ n, EL ≤ E i ∧ E i ≤ ER := fun i hi => by
    have h1 : (i : ℝ) * d ≤ n * d := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hd0
    have h2 : 0 ≤ (i : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd0
    simp only [hE]
    constructor <;> linarith
  have hwin : ∀ i ≤ n, energyWindow M (1 / 2) (E i) ⊆ Set.Icc α β := fun i hi => by
    refine Set.Icc_subset_Icc ?_ ?_
    · exact hfL.symm.le.trans (hmono _ _ (hEmem i hi).1).1
    · exact (hmono _ _ (hEmem i hi).2).2.trans hfR.le
  have hcov : ∀ k ≤ n, ∀ x, α ≤ x → x ≤ E k + w (E k) →
      ∃ i ≤ k, x ∈ energyWindow M (1 / 2) (E i) := by
    intro k
    induction k with
    | zero =>
      intro _ x hx hxk
      refine ⟨0, le_rfl, ?_, hxk⟩
      have : E 0 = EL := by simp [hE]
      change E 0 - w (E 0) ≤ x
      rw [this, hfL]
      exact hx
    | succ k ih =>
      intro hk x hx hxk
      rcases le_or_gt x (E k + w (E k)) with h | h
      · obtain ⟨i, hi, hmem⟩ := ih (Nat.le_of_succ_le hk) x hx h
        exact ⟨i, hi.trans (Nat.le_succ k), hmem⟩
      · refine ⟨k + 1, le_rfl, ?_, hxk⟩
        have hstep : E (k + 1) = E k + d := by
          simp only [hE, Nat.cast_add, Nat.cast_one]
          ring
        have h2 : 1 / M = 1 / (2 * M) + 1 / (2 * M) := by
          rw [← two_mul, mul_one_div, mul_comm 2 M, div_mul_cancel_right₀ two_ne_zero,
            one_div]
        change E (k + 1) - w (E (k + 1)) ≤ x
        linarith [hwge (E k), hwge (E (k + 1))]
  refine ⟨n + 1, fun i => E i, ?_, fun i => ?_, fun i => hwin _ (Nat.lt_succ_iff.1 i.isLt), ?_⟩
  · have h1 : M * (ER - EL) ≤ M * (β - α) :=
      mul_le_mul_of_nonneg_left (by linarith [hEL.1, hER.2]) hM0.le
    push_cast
    linarith
  · have h := hEmem i (Nat.lt_succ_iff.1 i.isLt)
    exact ⟨hEL.1.trans h.1, h.2.trans hER.2⟩
  · intro x hx
    have hEn : E n = ER := by
      simp only [hE, hnd]
      ring
    obtain ⟨i, hi, hmem⟩ := hcov n le_rfl x hx.1 (by rw [hEn, hfR]; exact hx.2)
    exact Set.mem_iUnion.2 ⟨⟨i, Nat.lt_succ_of_le hi⟩, hmem⟩

/-- The packing of §2 [sec:intro]: pairwise disjoint windows centered and contained in `[α, β]`,
when the height is at most `H` there. -/
theorem windowCover_packing {M H α β : ℝ} (hM : 0 < M) (hαβ : α ≤ β)
    (hH : ∀ v ∈ Set.Icc α β, height M v ≤ H) :
    ∃ F : Fin ⌊2 * M * (β - α) / (3 * H)⌋₊ → ℝ,
      (∀ j, F j ∈ Set.Icc α β) ∧ (∀ j, energyWindow M (1 / 2) (F j) ⊆ Set.Icc α β) ∧
      Pairwise fun i j =>
        Disjoint (energyWindow M (1 / 2) (F i)) (energyWindow M (1 / 2) (F j)) := by
  have hH1 : 1 ≤ H := (one_le_height M α).trans (hH α ⟨le_rfl, hαβ⟩)
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  set k : ℕ := ⌊2 * M * (β - α) / (3 * H)⌋₊ with hk
  set r : ℝ := H / (2 * M) with hr
  have hr0 : 0 < r := by positivity
  have hkr : (k : ℝ) * (3 * r) ≤ β - α := by
    have h1 : (k : ℝ) ≤ 2 * M * (β - α) / (3 * H) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hαβ)) (by positivity))
    have h2 : 2 * M * (β - α) / (3 * H) = (β - α) / (3 * r) := by
      rw [hr]
      field_simp
    rwa [h2, le_div_iff₀ (by positivity)] at h1
  set F : Fin k → ℝ := fun j => α + r + (j : ℕ) * (3 * r) with hF
  have hmem : ∀ j : Fin k, α + r ≤ F j ∧ F j + r ≤ β := fun j => by
    have hj : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
    have h1 := mul_le_mul_of_nonneg_right hj (by positivity : (0 : ℝ) ≤ 3 * r)
    have h2 : 0 ≤ ((j : ℕ) : ℝ) * (3 * r) := by positivity
    simp only [hF]
    constructor <;> linarith
  have hFmem : ∀ j, F j ∈ Set.Icc α β := fun j =>
    ⟨by linarith [(hmem j).1], by linarith [(hmem j).2]⟩
  have hwr : ∀ j, 1 / 2 / scale M (F j) ≤ r := fun j => by
    rw [windowCover_halfWidth]
    exact div_le_div_of_nonneg_right (hH _ (hFmem j)) (by positivity)
  have hfar : ∀ i j : Fin k, (i : ℕ) < j → F i + 3 * r ≤ F j := fun i j hij => by
    have h : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 3 * r)
    simp only [hF]
    linarith
  refine ⟨F, hFmem, fun j => ?_, fun i j hij => ?_⟩
  · refine Set.Icc_subset_Icc ?_ ?_
    · linarith [hwr j, (hmem j).1]
    · linarith [hwr j, (hmem j).2]
  · refine Set.disjoint_left.2 fun x hxi hxj => ?_
    have h1 := hwr i
    have h2 := hwr j
    obtain ⟨hi1, hi2⟩ := hxi
    obtain ⟨hj1, hj2⟩ := hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · linarith [hfar i j h]
    · linarith [hfar j i h]

end Anderson2D
