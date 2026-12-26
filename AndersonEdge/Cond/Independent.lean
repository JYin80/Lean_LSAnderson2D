module

public import AndersonEdge.Cond.Count
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

/-!
# Independent counts

Finitely many independent counts `n_c` with sum `N'`: the variance of `N'`, the probability of
`N' > 0`, and the exact conditional fraction of a mark when every count is at most one,
§70.3 [ss:conditional:3].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean distance `E |X - Y|` of two variables with values in `[0, ∞]`: the form in which
§70.3 [ss:conditional:3] uses (70.5) [disp:conditional:5]. -/
def meanDist (P : Measure Ω) (X Y : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ((X ω - Y ω) + (Y ω - X ω)) ∂P

variable {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- The sum of the two truncated differences of finite values is the absolute value of the real
difference. -/
private theorem independent_tsub_symm_toReal {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    (x - y) + (y - x) = ENNReal.ofReal |x.toReal - y.toReal| := by
  lift x to NNReal using hx
  lift y to NNReal using hy
  rcases le_total x y with h | h
  · have h' : (x : ℝ) ≤ y := h
    rw [tsub_eq_zero_of_le (by exact_mod_cast h), zero_add, ENNReal.coe_toReal,
      ENNReal.coe_toReal, abs_sub_comm, abs_of_nonneg (by linarith),
      ENNReal.ofReal_sub _ x.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · have h' : (y : ℝ) ≤ x := h
    rw [tsub_eq_zero_of_le (show (y : ℝ≥0∞) ≤ x by exact_mod_cast h), add_zero,
      ENNReal.coe_toReal, ENNReal.coe_toReal, abs_of_nonneg (by linarith),
      ENNReal.ofReal_sub _ y.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- `n² = n (n - 1) + n` for a natural value. -/
private theorem independent_sq_split {k : ℝ≥0∞} (hk : ∃ n : ℕ, k = n) :
    k ^ 2 = k * (k - 1) + k := by
  obtain ⟨n, rfl⟩ := hk
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have : ((n : ℝ≥0∞) - 1) + 1 = n := tsub_add_cancel_of_le (by exact_mod_cast h)
    calc (n : ℝ≥0∞) ^ 2 = n * ((n - 1) + 1) := by rw [this, sq]
      _ = _ := by ring

/-- Cauchy–Schwarz on a probability space: the square of the mean is at most the mean square. -/
private theorem independent_sq_lintegral_le [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f P) : (∫⁻ ω, f ω ∂P) ^ 2 ≤ ∫⁻ ω, f ω ^ 2 ∂P := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  calc _ ≤ ((∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- "Independence gives `Var(N') ≤ μ' + D'`", §70.3 [ss:conditional:3], as a bound of the mean
absolute deviation; `D'` is the sum of the pair means of the counts. -/
theorem indep_deviation {n : ι → Ω → ℝ≥0∞} (hi : iIndepFun n P) (hn : ∀ c, IsCount P (n c))
    (hμ : ∀ c, ∫⁻ ω, n c ω ∂P ≠ ∞) :
    meanDist P (fun ω => ∑ c, n c ω) (fun _ => ∑ c, ∫⁻ ω, n c ω ∂P) ^ 2 ≤
      ∑ c, ∫⁻ ω, n c ω ∂P + ∑ c, pairMean P (n c) := by
  have hP := hi.isProbabilityMeasure
  by_cases hD : ∑ c, pairMean P (n c) = ∞
  · rw [hD]; simp
  have hD' : ∀ c, pairMean P (n c) ≠ ∞ := fun c h => hD (ENNReal.sum_eq_top.2 ⟨c, by simp, h⟩)
  have hfin : ∀ c, ∀ᵐ ω ∂P, n c ω ≠ ∞ := fun c => by
    filter_upwards [(hn c).nat] with ω ⟨k, hk⟩
    rw [hk]; exact ENNReal.natCast_ne_top k
  set X : ι → Ω → ℝ := fun c ω => (n c ω).toReal with hX
  have hXm : ∀ c, AEMeasurable (X c) P := fun c => (hn c).meas.ennreal_toReal
  have hsq : ∀ c, ∫⁻ ω, n c ω ^ 2 ∂P = pairMean P (n c) + ∫⁻ ω, n c ω ∂P := fun c => by
    unfold pairMean
    rw [← lintegral_add_right' _ (hn c).meas]
    refine lintegral_congr_ae ?_
    filter_upwards [(hn c).nat] with ω h using independent_sq_split h
  have hsq' : ∀ c, ∫⁻ ω, ENNReal.ofReal (X c ω ^ 2) ∂P = pairMean P (n c) + ∫⁻ ω, n c ω ∂P :=
    fun c => by
      rw [← hsq c]
      refine lintegral_congr_ae ?_
      filter_upwards [hfin c] with ω h
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h]
  have hL : ∀ c, MemLp (X c) 2 P := fun c => by
    refine (memLp_two_iff_integrable_sq (hXm c).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ((hXm c).pow_const 2).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _), hsq' c]
      exact ENNReal.add_lt_top.2 ⟨(hD' c).lt_top, (hμ c).lt_top⟩
  have hvar : ∀ c, ENNReal.ofReal (variance (X c) P) ≤ pairMean P (n c) + ∫⁻ ω, n c ω ∂P :=
    fun c => by
      rw [← hsq' c, ← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq (hXm c).aestronglyMeasurable).1 (hL c))
        (ae_of_all _ fun ω => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (variance_le_expectation_sq (hXm c).aestronglyMeasurable)
  have hpair : Set.Pairwise (↑(Finset.univ : Finset ι)) fun i j => X i ⟂ᵢ[P] X j :=
    fun i _ j _ hij =>
      (hi.indepFun hij).comp ENNReal.measurable_toReal ENNReal.measurable_toReal
  have hsum := IndepFun.variance_sum (s := Finset.univ) (fun c _ => hL c) hpair
  have hS : MemLp (∑ c, X c) 2 P := memLp_finsetSum' _ fun c _ => hL c
  have hmean : ∀ c, P[X c] = (∫⁻ ω, n c ω ∂P).toReal := fun c =>
    integral_toReal (hn c).meas ((hfin c).mono fun ω h => h.lt_top)
  have hmu : ∑ c, ∫⁻ ω, n c ω ∂P ≠ ∞ := ENNReal.sum_ne_top.2 fun c _ => hμ c
  have hE : P[∑ c, X c] = (∑ c, ∫⁻ ω, n c ω ∂P).toReal := by
    rw [ENNReal.toReal_sum fun c _ => hμ c]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun c _ => (hL c).integrable one_le_two]
    exact Finset.sum_congr rfl fun c _ => hmean c
  have hall : ∀ᵐ ω ∂P, ∀ c, n c ω ≠ ∞ := ae_all_iff.2 hfin
  unfold meanDist
  calc _ ≤ ∫⁻ ω, (((∑ c, n c ω) - ∑ c, ∫⁻ ω, n c ω ∂P) +
        ((∑ c, ∫⁻ ω, n c ω ∂P) - ∑ c, n c ω)) ^ 2 ∂P := by
        refine independent_sq_lintegral_le ?_
        have : AEMeasurable (fun ω => ∑ c, n c ω) P :=
          Finset.aemeasurable_fun_sum _ fun c _ => (hn c).meas
        exact (this.sub_const _).add (aemeasurable_const.sub this)
    _ = ∫⁻ ω, ENNReal.ofReal (((∑ c, X c) ω - P[∑ c, X c]) ^ 2) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hall] with ω h
        rw [independent_tsub_symm_toReal (ENNReal.sum_ne_top.2 fun c _ => h c) hmu,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, hE, ENNReal.toReal_sum fun c _ => h c,
          Finset.sum_apply]
    _ = ENNReal.ofReal (variance (∑ c, X c) P) := by
        rw [ofReal_variance hS, evariance_eq_lintegral_ofReal]
    _ ≤ _ := by
        rw [hsum, ENNReal.ofReal_sum_of_nonneg fun c _ => variance_nonneg _ _,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun c _ => (hvar c).trans (add_comm _ _).le

/-- "For bounded `μ` use the second moment of `N'`", §70.3 [ss:conditional:3]: independent counts
with finite means and `x ≤ μ' - D' / 2` have `P(N' > 0) ≥ 1 - e^{-x}`. -/
theorem indep_nonempty {n : ι → Ω → ℝ≥0∞} (hi : iIndepFun n P) (hn : ∀ c, IsCount P (n c))
    (hf : ∀ c, ∫⁻ ω, n c ω ∂P ≠ ∞) {x : ℝ}
    (hμ : 2 * ENNReal.ofReal x + ∑ c, pairMean P (n c) ≤ 2 * ∑ c, ∫⁻ ω, n c ω ∂P) :
    ENNReal.ofReal (1 - Real.exp (-x)) ≤ P {ω | ∑ c, n c ω ≠ 0} := by
  have hP := hi.isProbabilityMeasure
  set q : ι → ℝ := fun c => (P {ω | n c ω ≠ 0}).toReal with hq
  have hqe : ∀ c, P {ω | n c ω ≠ 0} = ENNReal.ofReal (q c) := fun c =>
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hq0 : ∀ c, 0 ≤ q c := fun c => ENNReal.toReal_nonneg
  have hq1 : ∀ c, q c ≤ 1 := fun c => by
    have := prob_le_one (μ := P) (s := {ω | n c ω ≠ 0})
    exact ENNReal.toReal_mono ENNReal.one_ne_top this
  have hms : ∀ c, NullMeasurableSet {ω | n c ω ≠ 0} P := fun c =>
    (hn c).meas.nullMeasurable (measurableSet_singleton 0).compl
  -- sum of the probabilities
  have h1 : x ≤ ∑ c, q c := by
    have h2 : 2 * ∑ c, ∫⁻ ω, n c ω ∂P ≤ 2 * ENNReal.ofReal (∑ c, q c) +
        ∑ c, pairMean P (n c) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun c _ => hq0 c, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => by rw [← hqe]; exact (count_prob (hn c)).2
    have hD : ∑ c, pairMean P (n c) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun c _ => hf c)) (le_add_self.trans hμ)
    have h3 := hμ.trans h2
    have h4 := (ENNReal.add_le_add_iff_right hD).1 h3
    have h5 := (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h4
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun c _ => hq0 c)).1 h5
  have h0 : P {ω | ∑ c, n c ω ≠ 0}ᶜ = ∏ c, ENNReal.ofReal (1 - q c) := by
    have e : {ω | ∑ c, n c ω ≠ 0}ᶜ = ⋂ c ∈ (Finset.univ : Finset ι), n c ⁻¹' {0} := by
      ext ω; simp [Finset.sum_eq_zero_iff]
    rw [e, hi.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => {0})
      fun c _ => measurableSet_singleton 0]
    refine Finset.prod_congr rfl fun c _ => ?_
    have : n c ⁻¹' {0} = {ω | n c ω ≠ 0}ᶜ := by ext ω; simp
    rw [this, prob_compl_eq_one_sub₀ (hms c), hqe c, ENNReal.ofReal_sub _ (hq0 c),
      ENNReal.ofReal_one]
  have h2 : ∏ c, ENNReal.ofReal (1 - q c) ≤ ENNReal.ofReal (Real.exp (-x)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun c _ => by linarith [hq1 c]]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∏ c, (1 - q c) ≤ ∏ c, Real.exp (-q c) :=
          Finset.prod_le_prod₀ (fun c _ => by linarith [hq1 c])
            fun c _ => Real.one_sub_le_exp_neg _
      _ = Real.exp (-∑ c, q c) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hm : NullMeasurableSet {ω | ∑ c, n c ω ≠ 0} P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun c _ => (hn c).meas).nullMeasurable
      (measurableSet_singleton 0).compl
  have h3 := prob_compl_eq_one_sub₀ hm.compl
  rw [compl_compl] at h3
  rw [h3, h0, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left h2 _

/-- **The exact conditional fraction, §70.3 [ss:conditional:3].** For independent occupancies `ξ_c`
with values zero and one and marks `T_c ≤ ξ_c` with a common ratio `θ` of the means, "their
conditional expected fraction equals their intensity fraction exactly". -/
theorem indep_ratio {ξ T : ι → Ω → ℝ≥0∞} (hi : iIndepFun (fun c ω => (ξ c ω, T c ω)) P)
    (hξ : ∀ c, AEMeasurable (ξ c) P) (hT : ∀ c, AEMeasurable (T c) P)
    (h01 : ∀ c, ∀ᵐ ω ∂P, ξ c ω = 0 ∨ ξ c ω = 1) (hle : ∀ c, ∀ᵐ ω ∂P, T c ω ≤ ξ c ω) {θ : ℝ≥0∞}
    (hθ : ∀ c, ∫⁻ ω, T c ω ∂P = θ * ∫⁻ ω, ξ c ω ∂P) :
    ∫⁻ ω, (∑ c, T c ω) / ∑ c, ξ c ω ∂P = θ * P {ω | ∑ c, ξ c ω ≠ 0} := by
  classical
  have hP := hi.isProbabilityMeasure
  have hm : ∀ c, AEMeasurable (fun ω => (ξ c ω, T c ω)) P := fun c => (hξ c).prodMk (hT c)
  set r : ι → Ω → ℝ≥0∞ := fun c ω => (1 + ∑ d ∈ Finset.univ.erase c, ξ d ω)⁻¹ with hr
  have hrm : ∀ c, AEMeasurable (r c) P := fun c =>
    (aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun d _ => hξ d)).inv
  have hind : ∀ c, (fun ω => (ξ c ω, T c ω)) ⟂ᵢ[P] r c := fun c => by
    have h1 := hi.indepFun_finset₀ {c} (Finset.univ.erase c)
      (Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)) hm
    have h2 : Measurable fun p : (({c} : Finset ι)) → ℝ≥0∞ × ℝ≥0∞ =>
      p ⟨c, Finset.mem_singleton_self c⟩ := measurable_pi_apply _
    have h3 : Measurable fun p : ((Finset.univ.erase c : Finset ι)) → ℝ≥0∞ × ℝ≥0∞ =>
      (1 + ∑ d : (Finset.univ.erase c : Finset ι), (p d).1)⁻¹ := by fun_prop
    have h4 := h1.comp h2 h3
    have e : r c = (fun p : ((Finset.univ.erase c : Finset ι)) → ℝ≥0∞ × ℝ≥0∞ =>
        (1 + ∑ d : (Finset.univ.erase c : Finset ι), (p d).1)⁻¹) ∘
        fun ω (i : (Finset.univ.erase c : Finset ι)) => (ξ i ω, T i ω) := by
      funext ω
      simp only [hr, Function.comp_apply]
      rw [← Finset.sum_coe_sort (Finset.univ.erase c) fun d => ξ d ω]
    rw [e]; exact h4
  have hall : ∀ᵐ ω ∂P, ∀ c, (ξ c ω = 0 ∨ ξ c ω = 1) ∧ T c ω ≤ ξ c ω :=
    ae_all_iff.2 fun c => (h01 c).and (hle c)
  have hsplit : ∀ ω (c : ι), ξ c ω = 1 →
      ∑ d, ξ d ω = 1 + ∑ d ∈ Finset.univ.erase c, ξ d ω :=
    fun ω c h => by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), h]
  have e1 : ∀ᵐ ω ∂P, (∑ c, T c ω) / ∑ c, ξ c ω = ∑ c, T c ω * r c ω := by
    filter_upwards [hall] with ω h
    rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases (h c).1 with h0 | h0
    · have : T c ω = 0 := by simpa [h0] using (h c).2
      simp [this]
    · rw [mul_comm, hsplit ω c h0]
  have e2 : ∀ᵐ ω ∂P, {ω | ∑ c, ξ c ω ≠ 0}.indicator 1 ω = ∑ c, ξ c ω * r c ω := by
    filter_upwards [hall] with ω h
    have h1 : ∀ c, ξ c ω * r c ω = ξ c ω * (∑ d, ξ d ω)⁻¹ := fun c => by
      rcases (h c).1 with h0 | h0
      · simp [h0]
      · rw [hsplit ω c h0]
    have hf : ∑ c, ξ c ω ≠ ∞ := ENNReal.sum_ne_top.2 fun c _ => by
      rcases (h c).1 with h0 | h0 <;> simp [h0]
    rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.sum_mul]
    by_cases h0 : ∑ c, ξ c ω = 0
    · rw [Set.indicator_of_notMem (by simpa using Finset.sum_eq_zero_iff.1 h0), h0, zero_mul]
    · have hmem : ω ∈ {ω | ∑ c, ξ c ω ≠ 0} := h0
      rw [ENNReal.mul_inv_cancel h0 hf, Set.indicator_of_mem hmem, Pi.one_apply]
  have m1 : ∀ c, ∫⁻ ω, T c ω * r c ω ∂P = (∫⁻ ω, T c ω ∂P) * ∫⁻ ω, r c ω ∂P := fun c =>
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hT c) (hrm c)
      ((hind c).comp measurable_snd measurable_id)
  have m2 : ∀ c, ∫⁻ ω, ξ c ω * r c ω ∂P = (∫⁻ ω, ξ c ω ∂P) * ∫⁻ ω, r c ω ∂P := fun c =>
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hξ c) (hrm c)
      ((hind c).comp measurable_fst measurable_id)
  have hms : NullMeasurableSet {ω | ∑ c, ξ c ω ≠ 0} P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun c _ => hξ c).nullMeasurable
      (measurableSet_singleton 0).compl
  have k1 : ∫⁻ ω, ∑ c, T c ω * r c ω ∂P = ∑ c, ∫⁻ ω, T c ω * r c ω ∂P :=
    lintegral_finsetSum' _ fun c _ => (hT c).mul (hrm c)
  have k2 : ∫⁻ ω, ∑ c, ξ c ω * r c ω ∂P = ∑ c, ∫⁻ ω, ξ c ω * r c ω ∂P :=
    lintegral_finsetSum' _ fun c _ => (hξ c).mul (hrm c)
  rw [lintegral_congr_ae e1, k1, ← lintegral_indicator_one₀ hms, lintegral_congr_ae e2, k2,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [m1, m2, hθ, mul_assoc]

end AndersonEdge
