module

public import Anderson2D.Native.Defs
public import Anderson2D.Native.TerminalHG
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Sampling.Fourth
public import Anderson2D.Comparison.PassGrowth

/-!
# Finite-range variance of a box average

A box average of bounded variables that are independent beyond a fixed distance has variance
`O((D/l)²)`, and so has its positive excess over any upper bound of its mean.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native Anderson2D.Comparison

noncomputable section

namespace Anderson2D.Native

/-- The square `boxSq N l z` has at most `l²` sites. -/
private lemma boxVariance_card_boxSq_le (N : ℕ) [NeZero N] (l : ℕ) (z : Site N) :
    (boxSq N l z).card ≤ l ^ 2 := by
  unfold boxSq
  calc _ ≤ (Finset.range l ×ˢ Finset.range l).card := Finset.card_image_le
    _ = l ^ 2 := by simp [sq]

/-- A site of `ZMod N` within cyclic distance `D` of `a` is `a + k` for an integer
`k ∈ [-D, D]`. -/
private lemma boxVariance_mem_offsets (N : ℕ) [NeZero N] (D : ℕ) (a t : ZMod N)
    (h : cyclicDist a t ≤ D) :
    t ∈ (Finset.Icc (-(D : ℤ)) D).image (fun k : ℤ => a + (k : ZMod N)) := by
  unfold cyclicDist at h
  rw [Finset.mem_image]
  rcases min_le_iff.1 h with h | h
  · refine ⟨-((a - t).val : ℤ), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · simp
  · refine ⟨((t - a).val : ℤ), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · simp

/-- A site `x` has at most `(2D+1)²` sites `y` of the finite set `S` with `torusDist x y ≤ D`. -/
private lemma boxVariance_partners_card (N : ℕ) [NeZero N] (D : ℕ) (x : Site N)
    (S : Finset (Site N)) :
    (S.filter fun y => torusDist x y ≤ D).card ≤ (2 * D + 1) ^ 2 := by
  have hsub : S.filter (fun y => torusDist x y ≤ D) ⊆
      ((Finset.Icc (-(D : ℤ)) D).image (fun k : ℤ => x.1 + (k : ZMod N))) ×ˢ
        ((Finset.Icc (-(D : ℤ)) D).image (fun k : ℤ => x.2 + (k : ZMod N))) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have h := hy.2
    unfold torusDist at h
    rw [Finset.mem_product]
    exact ⟨boxVariance_mem_offsets N D x.1 y.1 ((le_max_left _ _).trans h),
      boxVariance_mem_offsets N D x.2 y.2 ((le_max_right _ _).trans h)⟩
  have hcard : ((Finset.Icc (-(D : ℤ)) D).image (fun k : ℤ => x.1 + (k : ZMod N))).card ≤
      2 * D + 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  have hcard' : ((Finset.Icc (-(D : ℤ)) D).image (fun k : ℤ => x.2 + (k : ZMod N))).card ≤
      2 * D + 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = _ := Finset.card_product _ _
    _ ≤ (2 * D + 1) * (2 * D + 1) := Nat.mul_le_mul hcard hcard'
    _ = (2 * D + 1) ^ 2 := (sq _).symm

/-- The covariance of two square-integrable variables of variance at most `v` is at most `v`. -/
private lemma boxVariance_cov_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {v : ℝ}
    (hXv : variance X μ ≤ v) (hYv : variance Y μ ≤ v) : cov[X, Y; μ] ≤ v := by
  have hXs : Integrable (fun ω => (X ω - μ[X]) ^ 2) μ :=
    (hX.sub (memLp_const _)).integrable_sq
  have hYs : Integrable (fun ω => (Y ω - μ[Y]) ^ 2) μ :=
    (hY.sub (memLp_const _)).integrable_sq
  have hXY : Integrable (fun ω => (X ω - μ[X]) * (Y ω - μ[Y])) μ :=
    (hX.sub (memLp_const _)).integrable_mul (hY.sub (memLp_const _))
  have h1 : cov[X, Y; μ] ≤ ∫ ω, ((X ω - μ[X]) ^ 2 + (Y ω - μ[Y]) ^ 2) / 2 ∂μ := by
    refine integral_mono hXY ((hXs.add hYs).div_const 2) fun ω => ?_
    nlinarith [sq_nonneg ((X ω - μ[X]) - (Y ω - μ[Y]))]
  have h2 : ∫ ω, ((X ω - μ[X]) ^ 2 + (Y ω - μ[Y]) ^ 2) / 2 ∂μ =
      (variance X μ + variance Y μ) / 2 := by
    rw [integral_div, integral_add hXs hYs, variance_eq_integral hX.aemeasurable,
      variance_eq_integral hY.aemeasurable]
  linarith

/-- A square-integrable variable satisfies `(∫ |X - ∫ X|)² ≤ ∫ (X - ∫ X)²`. -/
private lemma boxVariance_abs_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, |X ω - μ[X]| ∂μ) ^ 2 ≤ ∫ ω, (X ω - μ[X]) ^ 2 ∂μ := by
  have hY : MemLp (fun ω => |X ω - μ[X]|) 2 μ := by
    simpa [Real.norm_eq_abs] using (hX.sub (memLp_const (μ[X]))).norm
  have h := variance_nonneg (fun ω => |X ω - μ[X]|) μ
  rw [variance_eq_sub hY] at h
  have h2 : μ[(fun ω => |X ω - μ[X]|) ^ 2] = ∫ ω, (X ω - μ[X]) ^ 2 ∂μ := by
    simp [Pi.pow_apply, sq_abs]
  rw [h2] at h
  linarith

/-- A box average of `[0, B]`-valued variables, independent beyond distance `D`, has standard
deviation at most `B(2D+1)/(2l)`, and so has its positive excess over any `c ≥` its mean. -/
theorem ct_box_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} [NeZero N] (l D : ℕ) (hl : l ≤ N) (B : ℝ) (f : Site N → Ω → ℝ)
    (hf : ∀ x, Measurable (f x)) (hfB : ∀ x, ∀ᵐ ω ∂μ, 0 ≤ f x ω ∧ f x ω ≤ B)
    (hind : ∀ x y, D < torusDist x y → IndepFun (f x) (f y) μ) (z : Site N) :
    ∫ ω, (boxAvg N l (fun x => f x ω) z - ∫ ω', boxAvg N l (fun x => f x ω') z ∂μ) ^ 2 ∂μ ≤
        (B * (2 * D + 1) / (2 * l)) ^ 2 ∧
      ∀ c : ℝ, ∫ ω', boxAvg N l (fun x => f x ω') z ∂μ ≤ c →
        ∫ ω, max (boxAvg N l (fun x => f x ω) z - c) 0 ∂μ ≤ B * (2 * D + 1) / (2 * l) := by
  classical
  obtain ⟨X, hXdef⟩ : ∃ X : Ω → ℝ, X = fun ω => boxAvg N l (fun x => f x ω) z := ⟨_, rfl⟩
  have hXω : ∀ ω, boxAvg N l (fun x => f x ω) z = X ω := fun ω => by rw [hXdef]
  simp only [hXω]
  have hXF : ∀ ω, X ω = ((l : ℝ) ^ 2)⁻¹ * ∑ x ∈ boxSq N l z, f x ω := fun ω => by
    rw [← hXω]
    rfl
  have hB : 0 ≤ B := by
    obtain ⟨ω, h0, h1⟩ := (hfB 0).exists
    exact h0.trans h1
  have hmem : ∀ x, MemLp (f x) 2 μ := fun x =>
    memLp_of_bounded (a := 0) (b := B) ((hfB x).mono fun ω h => ⟨h.1, h.2⟩)
      (hf x).aestronglyMeasurable 2
  have hvar : ∀ x, variance (f x) μ ≤ (B / 2) ^ 2 := fun x => by
    have := variance_le_sq_of_bounded (μ := μ) ((hfB x).mono fun ω h => ⟨h.1, h.2⟩)
      (hf x).aemeasurable
    simpa using this
  have hcov : ∀ x y, cov[f x, f y; μ] ≤ if torusDist x y ≤ D then (B / 2) ^ 2 else 0 :=
    fun x y => by
      split_ifs with h
      · exact boxVariance_cov_le (hmem x) (hmem y) (hvar x) (hvar y)
      · exact ((hind x y (not_le.1 h)).covariance_eq_zero (hmem x) (hmem y)).le
  -- the variance of the box sum
  set S := boxSq N l z with hS
  have hFmem : MemLp (fun ω => ∑ x ∈ S, f x ω) 2 μ := memLp_finsetSum S fun x _ => hmem x
  have hXeq : X = fun ω => ((l : ℝ) ^ 2)⁻¹ * ∑ x ∈ S, f x ω := funext hXF
  have hXmem : MemLp X 2 μ := by
    rw [hXeq]
    exact hFmem.const_mul _
  have hvarF : variance (fun ω => ∑ x ∈ S, f x ω) μ ≤
      (l : ℝ) ^ 2 * ((2 * D + 1) ^ 2 * (B / 2) ^ 2) := by
    rw [← covariance_self hFmem.aemeasurable,
      covariance_fun_sum_fun_sum' (fun x _ => hmem x) (fun y _ => hmem y)]
    have hrow : ∀ x ∈ S, ∑ y ∈ S, cov[f x, f y; μ] ≤ (2 * D + 1) ^ 2 * (B / 2) ^ 2 := by
      intro x _
      calc ∑ y ∈ S, cov[f x, f y; μ]
          ≤ ∑ y ∈ S, (if torusDist x y ≤ D then (1 : ℝ) else 0) * (B / 2) ^ 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            refine (hcov x y).trans ?_
            split_ifs <;> simp
        _ = ((S.filter fun y => torusDist x y ≤ D).card : ℝ) * (B / 2) ^ 2 := by
            rw [← Finset.sum_mul, Finset.sum_boole]
        _ ≤ (2 * D + 1) ^ 2 * (B / 2) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast boxVariance_partners_card N D x S
    calc ∑ x ∈ S, ∑ y ∈ S, cov[f x, f y; μ]
        ≤ ∑ x ∈ S, ((2 * D + 1) ^ 2 * (B / 2) ^ 2 : ℝ) := Finset.sum_le_sum hrow
      _ = (S.card : ℝ) * ((2 * D + 1) ^ 2 * (B / 2) ^ 2) := by simp
      _ ≤ (l : ℝ) ^ 2 * ((2 * D + 1) ^ 2 * (B / 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast boxVariance_card_boxSq_le N l z
  have hvarX : variance X μ ≤ (B * (2 * D + 1) / (2 * l)) ^ 2 := by
    rw [hXeq, variance_const_mul]
    refine (mul_le_mul_of_nonneg_left hvarF (sq_nonneg _)).trans ?_
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      simp
    · have hlr : (0 : ℝ) < l := by exact_mod_cast hpos
      have hl2 : ((l : ℝ) ^ 2) ≠ 0 := by positivity
      have hl0 : (l : ℝ) ≠ 0 := hlr.ne'
      refine le_of_eq ?_
      field_simp
  have hvarX' : ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ = variance X μ :=
    (variance_eq_integral hXmem.aemeasurable).symm
  refine ⟨hvarX'.le.trans hvarX, fun c hc => ?_⟩
  have hXint : Integrable X μ := hXmem.integrable one_le_two
  have hδ : 0 ≤ B * (2 * D + 1) / (2 * l) := by positivity
  have h1 : ∫ ω, max (X ω - c) 0 ∂μ ≤ ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ := by
    refine integral_mono ((hXint.sub (integrable_const c)).pos_part)
      ((hXint.sub (integrable_const _)).abs) fun ω => ?_
    refine max_le ?_ (abs_nonneg _)
    calc X ω - c ≤ X ω - ∫ ω', X ω' ∂μ := by linarith
      _ ≤ |X ω - ∫ ω', X ω' ∂μ| := le_abs_self _
  have h2 := boxVariance_abs_sq_le hXmem
  rw [hvarX'] at h2
  have h3 : (∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ) ^ 2 ≤ (B * (2 * D + 1) / (2 * l)) ^ 2 :=
    h2.trans hvarX
  refine h1.trans ?_
  nlinarith [h3, hδ]

end Anderson2D.Native
