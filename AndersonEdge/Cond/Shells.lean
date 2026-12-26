module

public import AndersonEdge.Cond.Levels
public import AndersonEdge.Cuts.Operator

/-!
# The scalar in shells

For one sample of the centered field the scalar is integrated first: a pair of levels enters a
window of length `w` with probability at most `a w`, times `e^{-a² j² / 2}` in the shell of scalars
of modulus at least `j`. §70.1 [ss:conditional:1].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- "For each pair the scalar probability of inclusion is `≤ C a w`" and "`≤ C a w e^{-a²j²/2}`" in
the shell of modulus at least `j`, §70.1 [ss:conditional:1]. -/
theorem gauss_window_le {a w j : ℝ} (ha : 0 < a) (hw : 0 ≤ w) (hj : 0 ≤ j) (x u : ℝ) :
    gaussianReal 0 1 {g | j ≤ |g / a| ∧ |x - g / a - u| ≤ w / 2} ≤
      ENNReal.ofReal (a * w * Real.exp (-((a * j) ^ 2 / 2))) := by
  set A := Set.Icc (a * (x - u - w / 2)) (a * (x - u + w / 2)) with hA
  have hsub : {g | j ≤ |g / a| ∧ |x - g / a - u| ≤ w / 2} ⊆ A ∩ {g | j ≤ |g / a|} := by
    rintro g ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [abs_le] at h2
    have e : g = a * (g / a) := by field_simp
    rw [hA, e]
    constructor <;> gcongr <;> linarith
  have hm : MeasurableSet (A ∩ {g : ℝ | j ≤ |g / a|}) :=
    measurableSet_Icc.inter (measurableSet_le measurable_const (by fun_prop))
  refine (measure_mono hsub).trans ?_
  rw [gaussianReal_apply _ one_ne_zero]
  have hpdf : ∀ g ∈ A ∩ {g : ℝ | j ≤ |g / a|}, gaussianPDF 0 1 g ≤
      ENNReal.ofReal (Real.exp (-((a * j) ^ 2 / 2))) := by
    rintro g ⟨-, h1⟩
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussianPDFReal
    have h3 : (a * j) ^ 2 ≤ g ^ 2 := by
      have : j ≤ |g| / a := by
        have : |g / a| = |g| / a := by rw [abs_div, abs_of_pos ha]
        rw [← this]; exact h1
      rw [le_div_iff₀ ha] at this
      rw [← sq_abs g]
      gcongr
      linarith
    have h4 : (√(2 * Real.pi * (1 : NNReal)))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
      push_cast
      linarith [Real.pi_gt_three]
    calc (√(2 * Real.pi * (1 : NNReal)))⁻¹ * Real.exp (-(g - 0) ^ 2 / (2 * (1 : NNReal)))
        ≤ 1 * Real.exp (-((a * j) ^ 2 / 2)) := by
          gcongr
          push_cast
          linarith
      _ = _ := one_mul _
  have hfin : ENNReal.ofReal (Real.exp (-((a * j) ^ 2 / 2))) * volume A =
      ENNReal.ofReal (a * w * Real.exp (-((a * j) ^ 2 / 2))) := by
    rw [hA, Real.volume_Icc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact congrArg ENNReal.ofReal (by ring)
  calc ∫⁻ g in A ∩ {g : ℝ | j ≤ |g / a|}, gaussianPDF 0 1 g
      ≤ ∫⁻ _ in A ∩ {g : ℝ | j ≤ |g / a|}, ENNReal.ofReal (Real.exp (-((a * j) ^ 2 / 2))) :=
        setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ hpdf)
    _ ≤ ENNReal.ofReal (Real.exp (-((a * j) ^ 2 / 2))) * volume A := by
        rw [setLIntegral_const]
        gcongr
        exact Set.inter_subset_left
    _ = _ := hfin

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}

open Classical in
/-- The square of the number of levels up to `T` if there is a gap at most `w` below `T`, and zero
otherwise: "every pair that can be shifted into `I` by a scalar of modulus at most one requires such
a gap", §70.1 [ss:conditional:1]. -/
def gapPairs (hK : K.IsHermitian) (T w : ℝ) : ℝ≥0∞ :=
  if LowGap hK T w then (specCount hK T : ℝ≥0∞) ^ 2 else 0

/-- The sum over the shells of scalars of modulus at least one, with Gaussian weights and the square
of the number of levels that the shell can reach, §70.1 [ss:conditional:1]. -/
def shellPairs (hK : K.IsHermitian) (a T : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, (specCount hK (T + (j + 2)) : ℝ≥0∞) ^ 2 *
    ENNReal.ofReal (Real.exp (-((a * (j + 1)) ^ 2 / 2)))

/-- A weight summed over the ordered pairs of levels up to `T`, §70.1 [ss:conditional:1]. -/
private theorem shells_specCount_sq (hK : K.IsHermitian) (T : ℝ) (c : ℝ≥0∞) :
    ∑ p : n × n, (if hK.eigenvalues p.1 ≤ T ∧ hK.eigenvalues p.2 ≤ T then c else 0) =
      (specCount hK T : ℝ≥0∞) ^ 2 * c := by
  classical
  have hcard : (Finset.univ.filter fun p : n × n =>
      hK.eigenvalues p.1 ≤ T ∧ hK.eigenvalues p.2 ≤ T).card =
        specCount hK T * specCount hK T := by
    unfold specCount
    rw [← Finset.card_product]
    exact congrArg Finset.card (Finset.ext fun p => by simp)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, sq, Nat.cast_mul]

/-- **The scalar shells for one matrix, §70.1 [ss:conditional:1].** Scalars of modulus at most one
need a gap at most `w` below `T + 1`; for larger scalars all pairs below `T + j + 2` are counted.
Every constant is explicit, and `T` is a level above the window. -/
theorem shell_pairs (hK : K.IsHermitian) {a u w T : ℝ} (ha : 0 < a) (hw : 0 ≤ w)
    (hT : u + w / 2 ≤ T) {I : Set ℝ} (hI : I ⊆ Set.Icc (u - w / 2) (u + w / 2)) :
    ∫⁻ g, (levelPairs hK {x | x - g / a ∈ I} : ℝ≥0∞) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (a * w) * (gapPairs hK (T + 1) w + shellPairs hK a T) := by
  classical
  set γ := gaussianReal 0 1
  have hg := fun j hj x => gauss_window_le (a := a) (w := w) (j := j) ha hw hj x u
  -- one pair
  let E : n × n → Set ℝ := fun p => {g | p.1 ≠ p.2 ∧ |hK.eigenvalues p.1 - g / a - u| ≤ w / 2 ∧
    |hK.eigenvalues p.2 - g / a - u| ≤ w / 2}
  have hm : ∀ x : ℝ, MeasurableSet {g : ℝ | |x - g / a - u| ≤ w / 2} := fun x =>
    measurableSet_le (by fun_prop) measurable_const
  have hE : ∀ p, MeasurableSet (E p) := fun p =>
    (MeasurableSet.const (p.1 ≠ p.2)).inter ((hm _).inter (hm _))
  have h1 : ∀ g, (levelPairs hK {x | x - g / a ∈ I} : ℝ≥0∞) ≤
      ∑ p : n × n, (E p).indicator 1 g := by
    intro g
    unfold levelPairs
    rw [← nsmul_one, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with hp
    · rw [Set.indicator_of_mem, Pi.one_apply]
      refine ⟨hp.1, ?_, ?_⟩
      · have := hI hp.2.1
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      · have := hI hp.2.2
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
    · exact zero_le
  let c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp (-((a * (j + 1)) ^ 2 / 2)))
  have h2 : ∀ p, γ (E p) ≤ ENNReal.ofReal (a * w) *
      ((if hK.eigenvalues p.1 ≤ T + 1 ∧ hK.eigenvalues p.2 ≤ T + 1 then
          (if LowGap hK (T + 1) w then 1 else 0) else 0) +
        ∑' j : ℕ, if hK.eigenvalues p.1 ≤ T + (j + 2) ∧ hK.eigenvalues p.2 ≤ T + (j + 2) then
          c j else 0) := by
    intro p
    have hs : E p ⊆ (E p ∩ {g | |g / a| ≤ 1}) ∪
        ⋃ j : ℕ, E p ∩ {g | (j : ℝ) + 1 ≤ |g / a| ∧ |g / a| ≤ j + 2} := by
      intro g hgE
      by_cases h : |g / a| ≤ 1
      · exact Or.inl ⟨hgE, h⟩
      · refine Or.inr (Set.mem_iUnion.2 ⟨⌊|g / a|⌋₊ - 1, hgE, ?_⟩)
        push Not at h
        have k1 : 1 ≤ ⌊|g / a|⌋₊ := (Nat.one_le_floor_iff _).2 h.le
        have k2 := Nat.floor_le (abs_nonneg (g / a))
        have k3 := (Nat.lt_floor_add_one |g / a|).le
        push_cast [Nat.cast_sub k1]
        constructor <;> linarith
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
    rw [mul_add, ← ENNReal.tsum_mul_left]
    refine add_le_add ?_ ((measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_))
    · rcases (E p ∩ {g | |g / a| ≤ 1}).eq_empty_or_nonempty with h0 | ⟨g, ⟨g1, g2, g3⟩, g4⟩
      · rw [h0, measure_empty]; exact zero_le
      · have g4' := abs_le.1 (show |g / a| ≤ 1 from g4)
        rw [abs_le] at g2 g3
        rw [ite_eq_left ⟨by linarith, by linarith⟩, ite_eq_left, mul_one]
        · refine (measure_mono ?_).trans ((hg 0 le_rfl (hK.eigenvalues p.1)).trans ?_)
          · rintro g' ⟨⟨-, k, -⟩, -⟩
            exact ⟨abs_nonneg _, k⟩
          · simp
        · rcases le_total (hK.eigenvalues p.1) (hK.eigenvalues p.2) with h | h
          · exact ⟨p.1, p.2, g1, by linarith, h, by linarith⟩
          · exact ⟨p.2, p.1, g1.symm, by linarith, h, by linarith⟩
    · rcases (E p ∩ {g | (j : ℝ) + 1 ≤ |g / a| ∧ |g / a| ≤ j + 2}).eq_empty_or_nonempty with
        h0 | ⟨g, ⟨g1, g2, g3⟩, g4⟩
      · rw [h0, measure_empty]; exact zero_le
      · have g4' := abs_le.1 g4.2
        rw [abs_le] at g2 g3
        rw [ite_eq_left ⟨by linarith, by linarith⟩]
        refine (measure_mono ?_).trans ((hg (j + 1) (by positivity) (hK.eigenvalues p.1)).trans ?_)
        · rintro g' ⟨⟨-, k, -⟩, k', -⟩
          exact ⟨k', k⟩
        · rw [← ENNReal.ofReal_mul (by positivity)]
  have hgap : (specCount hK (T + 1) : ℝ≥0∞) ^ 2 * (if LowGap hK (T + 1) w then 1 else 0) =
      gapPairs hK (T + 1) w := by
    unfold gapPairs
    split_ifs <;> simp
  have hshell : ∑' j : ℕ, ∑ p : n × n,
      (if hK.eigenvalues p.1 ≤ T + (j + 2) ∧ hK.eigenvalues p.2 ≤ T + (j + 2) then c j else 0) =
        shellPairs hK a T := by
    unfold shellPairs
    exact tsum_congr fun j => shells_specCount_sq hK _ _
  calc ∫⁻ g, (levelPairs hK {x | x - g / a ∈ I} : ℝ≥0∞) ∂γ
      ≤ ∫⁻ g, ∑ p : n × n, (E p).indicator 1 g ∂γ := lintegral_mono h1
    _ = ∑ p, γ (E p) := by
        rw [lintegral_finsetSum _ fun p _ => measurable_one.indicator (hE p)]
        exact Finset.sum_congr rfl fun p _ => lintegral_indicator_one (hE p)
    _ ≤ _ := Finset.sum_le_sum fun p _ => h2 p
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, shells_specCount_sq,
          ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, hgap, hshell]

/-- The Gaussian weight against a power, §70.1 [ss:conditional:1]. -/
private theorem shells_gauss_power {y : ℝ} (hy : 1 ≤ y) :
    Real.exp (-(y ^ 2 / 2)) ≤ (Nat.factorial 14 : ℝ) * 2 ^ 14 * (y ^ 28)⁻¹ := by
  have h1 := Real.pow_div_factorial_le_exp (y ^ 2 / 2) (by positivity) 14
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _)
    (by positivity), one_mul]
  rw [div_le_iff₀ (by positivity)] at h1
  have e : (y ^ 2 / 2) ^ 14 * 2 ^ 14 = y ^ 28 := by ring
  nlinarith [h1]

/-- The shells of scalars of modulus at least one beat every power of `a`: with the weight `W` of
the counts the sum is at most `C W² a⁻²⁶` for `a ≥ 20` and `0 ≤ T ≤ a`,
§70.1 [ss:conditional:1]. -/
theorem shellPairs_le : ∃ C : ℝ, 0 < C ∧ ∀ {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) {a T : ℝ}, 20 ≤ a → 0 ≤ T → T ≤ a →
      shellPairs hK a T ≤ ENNReal.ofReal (C * opWeight hK ^ 2 * a ^ (-26 : ℝ)) := by
  set c : ℝ := (Nat.factorial 14 : ℝ) * 2 ^ 14 with hc
  have hsum : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
    simpa using this
  refine ⟨4 * c * ((∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) + 1), by positivity, ?_⟩
  intro n _ _ K hK a T ha hT hTa
  have ha0 : 0 < a := by linarith
  set W := opWeight hK
  have hW : 1 ≤ W := (opWeight_spec hK).1
  have hterm : ∀ j : ℕ, (specCount hK (T + (j + 2)) : ℝ≥0∞) ^ 2 *
      ENNReal.ofReal (Real.exp (-((a * (j + 1)) ^ 2 / 2))) ≤
        ENNReal.ofReal (4 * c * W ^ 2 * a ^ (-26 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2)) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 := (opWeight_spec hK).2.1 (T + (j + 2)) (by positivity)
    have h2 : (specCount hK (T + (j + 2)) : ℝ) ≤ W * (2 * a * (j + 1)) :=
      h1.trans (by gcongr; nlinarith)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : 1 ≤ a * ((j : ℝ) + 1) := by nlinarith
    have h3 := shells_gauss_power hy
    have e26 : a ^ (-26 : ℝ) = (a ^ 26)⁻¹ := by
      rw [Real.rpow_neg ha0.le]; norm_cast
    calc (specCount hK (T + (j + 2)) : ℝ) ^ 2 * Real.exp (-((a * (j + 1)) ^ 2 / 2))
        ≤ (W * (2 * a * (j + 1))) ^ 2 * (c * ((a * (j + 1)) ^ 28)⁻¹) := by gcongr
      _ = 4 * c * W ^ 2 * (a ^ 26)⁻¹ * (1 / ((j : ℝ) + 1) ^ 26) := by field_simp; norm_num
      _ ≤ 4 * c * W ^ 2 * a ^ (-26 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2) := by
          rw [e26]
          gcongr
          · linarith
          · norm_num
  unfold shellPairs
  refine (tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsum.mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := tsum_nonneg fun j => by positivity
  have h4 : 0 ≤ 4 * c * W ^ 2 * a ^ (-26 : ℝ) := by positivity
  refine (le_add_of_nonneg_right h4).trans (le_of_eq ?_)
  ring

end Matrix

end AndersonEdge
