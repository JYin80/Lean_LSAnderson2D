module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Anderson2D.Return.Lists
public import Anderson2D.Fourier.Torus
public import Anderson2D.Stage.AsmStmts

/-!
# Two stopped scalar recursions

The discrete form of the integrations behind (16.8) [pa:early] and (16.9) [pa:stage] of
Proposition 12 [pa:prop], on every past event.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The stopped scalar recursion with predictable coefficients: `E[X_{i+1}|ℱ_i] ≤ (1 + h_ia_i −
rh_i)X_i + h_ie_i` with `Σh_ia_i ≤ A` and `Σh_ie_i ≤ B` on every history gives the bounds behind
(16.8) [pa:early], on every past event. -/
theorem super_growth {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (n : ℕ) (X a e : ℕ → Ω → ℝ) (h : ℕ → ℝ) (r A B : ℝ) (hr : 0 ≤ r)
    (hh : ∀ i, 0 ≤ h i) (hX0 : ∀ i ω, 0 ≤ X i ω) (hX : ∀ i, StronglyMeasurable[ℱ i] (X i))
    (hXi : ∀ i, Integrable (X i) μ) (ha : ∀ i, StronglyMeasurable[ℱ i] (a i))
    (he : ∀ i, StronglyMeasurable[ℱ i] (e i)) (ha0 : ∀ i ω, 0 ≤ a i ω) (he0 : ∀ i ω, 0 ≤ e i ω)
    (hA : ∀ ω, ∑ i ∈ Finset.range n, h i * a i ω ≤ A)
    (hB : ∀ ω, ∑ i ∈ Finset.range n, h i * e i ω ≤ B)
    (hstep : ∀ i < n, μ[X (i + 1) | ℱ i] ≤ᵐ[μ] fun ω =>
      (1 + h i * a i ω - r * h i) * X i ω + h i * e i ω)
    (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) :
    ∫ ω in E, X n ω ∂μ + r * ∫ ω in E, ∑ i ∈ Finset.range n, h i * X i ω ∂μ ≤
      Real.exp A * (∫ ω in E, X 0 ω ∂μ + B * μ.real E) := by
  -- the predictable weight `∏_{j<i} (1 + h_ja_j)⁻¹`
  set P : ℕ → Ω → ℝ := fun i ω => ∏ j ∈ Finset.range i, (1 + h j * a j ω)⁻¹ with hPdef
  have hden : ∀ i ω, 1 ≤ 1 + h i * a i ω := fun i ω => by
    have := mul_nonneg (hh i) (ha0 i ω)
    linarith
  have hden0 : ∀ i ω, 0 < 1 + h i * a i ω := fun i ω => lt_of_lt_of_le one_pos (hden i ω)
  have hP0 : ∀ i ω, 0 ≤ P i ω := fun i ω =>
    Finset.prod_nonneg fun j _ => inv_nonneg.2 (hden0 j ω).le
  have hP1 : ∀ i ω, P i ω ≤ 1 := fun i ω =>
    Finset.prod_le_one₀ (fun j _ => inv_nonneg.2 (hden0 j ω).le)
      fun j _ => inv_le_one_of_one_le₀ (hden j ω)
  have hPsucc : ∀ i ω, P (i + 1) ω * (1 + h i * a i ω) = P i ω := fun i ω => by
    simp only [hPdef, Finset.prod_range_succ]
    rw [inv_mul_cancel_right₀ (hden0 i ω).ne']
  have hPpred : ∀ i, StronglyMeasurable[ℱ i] (P (i + 1)) := by
    intro i
    have hm : Measurable[ℱ i] (P (i + 1)) := by
      refine Finset.measurable_fun_prod _ fun j hj => ?_
      have haj : Measurable[ℱ i] (a j) :=
        (ha j).measurable.mono (ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) le_rfl
      exact ((haj.const_mul (h j)).const_add 1).inv
    exact hm.stronglyMeasurable
  have hPm : ∀ i, AEStronglyMeasurable (P i) μ := by
    intro i
    have hm : Measurable (P i) := by
      refine Finset.measurable_fun_prod _ fun j _ => ?_
      have haj : Measurable (a j) := (ha j).measurable.mono (ℱ.le j) le_rfl
      exact ((haj.const_mul (h j)).const_add 1).inv
    exact hm.aestronglyMeasurable
  have hPX : ∀ i j, Integrable (fun ω => P i ω * X j ω) μ := fun i j =>
    (hXi j).bdd_mul (c := 1) (hPm i) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hP0 i ω)]
      exact hP1 i ω)
  -- a single error term is bounded by the sum
  have heB : ∀ i < n, ∀ ω, h i * e i ω ≤ B := fun i hi ω =>
    le_trans (Finset.single_le_sum (f := fun j => h j * e j ω)
      (fun j _ => mul_nonneg (hh j) (he0 j ω)) (Finset.mem_range.2 hi)) (hB ω)
  have hPe : ∀ i < n, Integrable (fun ω => P (i + 1) ω * (h i * e i ω)) μ := by
    intro i hi
    have hem : AEStronglyMeasurable (e i) μ := ((he i).mono (ℱ.le i)).aestronglyMeasurable
    refine Integrable.of_bound ((hPm (i + 1)).mul (hem.const_mul (h i))) B
      (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ h i * e i ω := mul_nonneg (hh i) (he0 i ω)
    rw [Real.norm_of_nonneg (mul_nonneg (hP0 _ _) h0)]
    exact le_trans (mul_le_of_le_one_left h0 (hP1 _ _)) (heB i hi ω)
  -- one step of the weighted recursion
  have hstepE : ∀ i < n, ∫ ω in E, P (i + 1) ω * X (i + 1) ω ∂μ +
      r * (h i * ∫ ω in E, P (i + 1) ω * X i ω ∂μ) ≤
      ∫ ω in E, P i ω * X i ω ∂μ + ∫ ω in E, P (i + 1) ω * (h i * e i ω) ∂μ := by
    intro i hi
    have hEi : MeasurableSet[ℱ i] E := ℱ.mono (Nat.zero_le i) _ hE
    have hpull : μ[fun ω => P (i + 1) ω * X (i + 1) ω | ℱ i] =ᵐ[μ]
        fun ω => P (i + 1) ω * (μ[X (i + 1) | ℱ i]) ω :=
      condExp_mul_of_stronglyMeasurable_left (hPpred i) (hPX (i + 1) (i + 1)) (hXi (i + 1))
    have h1 : Integrable (fun ω => r * (h i * (P (i + 1) ω * X i ω))) μ :=
      ((hPX (i + 1) i).const_mul (h i)).const_mul r
    have h2 : Integrable (fun ω => P i ω * X i ω - r * (h i * (P (i + 1) ω * X i ω))) μ :=
      (hPX i i).sub h1
    have hrhs : Integrable (fun ω => P i ω * X i ω - r * (h i * (P (i + 1) ω * X i ω)) +
        P (i + 1) ω * (h i * e i ω)) μ := h2.add (hPe i hi)
    have hle : ∫ ω in E, P (i + 1) ω * X (i + 1) ω ∂μ ≤
        ∫ ω in E, (P i ω * X i ω - r * (h i * (P (i + 1) ω * X i ω)) +
          P (i + 1) ω * (h i * e i ω)) ∂μ := by
      rw [← setIntegral_condExp (ℱ.le i) (hPX (i + 1) (i + 1)) hEi]
      refine setIntegral_mono_ae integrable_condExp.integrableOn hrhs.integrableOn ?_
      filter_upwards [hpull, hstep i hi] with ω hω hs
      rw [hω]
      refine le_trans (mul_le_mul_of_nonneg_left hs (hP0 _ _)) (le_of_eq ?_)
      rw [← hPsucc i ω]
      ring
    rw [integral_add h2.integrableOn (hPe i hi).integrableOn,
      integral_sub (hPX i i).integrableOn h1.integrableOn, integral_const_mul,
      integral_const_mul] at hle
    linarith
  have hsum : ∀ m ≤ n, ∫ ω in E, P m ω * X m ω ∂μ +
      r * ∑ i ∈ Finset.range m, h i * ∫ ω in E, P (i + 1) ω * X i ω ∂μ ≤
      ∫ ω in E, X 0 ω ∂μ +
        ∑ i ∈ Finset.range m, ∫ ω in E, P (i + 1) ω * (h i * e i ω) ∂μ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [hPdef]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstepE m (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      linarith
  have herr : ∑ i ∈ Finset.range n, ∫ ω in E, P (i + 1) ω * (h i * e i ω) ∂μ ≤
      B * μ.real E := by
    have hint : ∀ i ∈ Finset.range n,
        Integrable (fun ω => P (i + 1) ω * (h i * e i ω)) (μ.restrict E) :=
      fun i hi => (hPe i (Finset.mem_range.1 hi)).integrableOn
    rw [← integral_finsetSum _ hint, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine integral_mono (integrable_finsetSum _ hint) (integrable_const _) fun ω => ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hB ω)
    exact mul_le_of_le_one_left (mul_nonneg (hh i) (he0 i ω)) (hP1 _ _)
  -- the weight is bounded below
  have hPlow : ∀ i ≤ n, ∀ ω, Real.exp (-A) ≤ P i ω := by
    intro i hi ω
    have h1 : Real.exp (-∑ j ∈ Finset.range i, h j * a j ω) ≤ P i ω := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
      rw [Real.exp_neg]
      refine inv_anti₀ (hden0 j ω) ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) h1
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      fun j _ _ => mul_nonneg (hh j) (ha0 j ω)) (hA ω)
  have hlow : ∀ i ≤ n, ∀ j, Real.exp (-A) * ∫ ω in E, X j ω ∂μ ≤
      ∫ ω in E, P i ω * X j ω ∂μ := by
    intro i hi j
    rw [← integral_const_mul]
    exact integral_mono ((hXi j).integrableOn.const_mul _) (hPX i j).integrableOn
      fun ω => mul_le_mul_of_nonneg_right (hPlow i hi ω) (hX0 j ω)
  have hmain : Real.exp (-A) * (∫ ω in E, X n ω ∂μ +
      r * ∑ i ∈ Finset.range n, h i * ∫ ω in E, X i ω ∂μ) ≤
      ∫ ω in E, X 0 ω ∂μ + B * μ.real E := by
    have h1 : ∑ i ∈ Finset.range n, h i * (Real.exp (-A) * ∫ ω in E, X i ω ∂μ) ≤
        ∑ i ∈ Finset.range n, h i * ∫ ω in E, P (i + 1) ω * X i ω ∂μ :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hlow (i + 1) (Finset.mem_range.1 hi) i) (hh i)
    have h2 : Real.exp (-A) * ∑ i ∈ Finset.range n, h i * ∫ ω in E, X i ω ∂μ =
        ∑ i ∈ Finset.range n, h i * (Real.exp (-A) * ∫ ω in E, X i ω ∂μ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 := mul_le_mul_of_nonneg_left (h2.le.trans h1) hr
    have h4 := hlow n le_rfl n
    have h5 := hsum n le_rfl
    rw [mul_add, mul_left_comm]
    linarith
  have hXsum : ∫ ω in E, ∑ i ∈ Finset.range n, h i * X i ω ∂μ =
      ∑ i ∈ Finset.range n, h i * ∫ ω in E, X i ω ∂μ := by
    rw [integral_finsetSum _ fun i _ => (hXi i).integrableOn.const_mul (h i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [hXsum]
  have h6 := mul_le_mul_of_nonneg_left hmain (Real.exp_pos A).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h6

/-- The stopped scalar recursion with constant coefficients: the first bound of (16.9) [pa:stage],
on every past event. -/
theorem super_decay {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (n : ℕ) (X : ℕ → Ω → ℝ) (h : ℕ → ℝ) (r e : ℝ) (hr : 0 ≤ r)
    (he : 0 ≤ e) (hh : ∀ i, 0 ≤ h i ∧ r * h i ≤ 1) (hX0 : ∀ i ω, 0 ≤ X i ω)
    (hX : ∀ i, StronglyMeasurable[ℱ i] (X i)) (hXi : ∀ i, Integrable (X i) μ)
    (hstep : ∀ i < n, μ[X (i + 1) | ℱ i] ≤ᵐ[μ] fun ω => (1 - r * h i) * X i ω + h i * e)
    (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) :
    ∫ ω in E, X n ω ∂μ ≤ Real.exp (-(r * ∑ i ∈ Finset.range n, h i)) * ∫ ω in E, X 0 ω ∂μ +
      e * (∑ i ∈ Finset.range n, h i) * μ.real E := by
  have hstepE : ∀ i < n, ∫ ω in E, X (i + 1) ω ∂μ ≤
      (1 - r * h i) * ∫ ω in E, X i ω ∂μ + h i * e * μ.real E := by
    intro i hi
    have hEi : MeasurableSet[ℱ i] E := ℱ.mono (Nat.zero_le i) _ hE
    have h1 : Integrable (fun ω => (1 - r * h i) * X i ω) μ := (hXi i).const_mul _
    have h2 : Integrable (fun ω => (1 - r * h i) * X i ω + h i * e) μ :=
      h1.add (integrable_const _)
    rw [← setIntegral_condExp (ℱ.le i) (hXi (i + 1)) hEi]
    refine le_trans (setIntegral_mono_ae integrable_condExp.integrableOn h2.integrableOn
      (hstep i hi)) (le_of_eq ?_)
    rw [integral_add h1.integrableOn (integrable_const _), integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_comm (μ.real E)]
  have hu0 : 0 ≤ ∫ ω in E, X 0 ω ∂μ := integral_nonneg fun ω => hX0 0 ω
  have key : ∀ m ≤ n, ∫ ω in E, X m ω ∂μ ≤
      Real.exp (-(r * ∑ i ∈ Finset.range m, h i)) * ∫ ω in E, X 0 ω ∂μ +
        e * (∑ i ∈ Finset.range m, h i) * μ.real E := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstepE m (by omega)
      have hq : 0 ≤ 1 - r * h m := sub_nonneg.2 (hh m).2
      have hq1 : 1 - r * h m ≤ 1 := by
        have := mul_nonneg hr (hh m).1
        linarith
      have hS : 0 ≤ e * (∑ i ∈ Finset.range m, h i) * μ.real E :=
        mul_nonneg (mul_nonneg he (Finset.sum_nonneg fun i _ => (hh i).1)) measureReal_nonneg
      have h3 : (1 - r * h m) * Real.exp (-(r * ∑ i ∈ Finset.range m, h i)) ≤
          Real.exp (-(r * ∑ i ∈ Finset.range (m + 1), h i)) := by
        rw [Finset.sum_range_succ, mul_add, neg_add, add_comm, Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have := Real.add_one_le_exp (-(r * h m))
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 hq
      have h5 := mul_le_mul_of_nonneg_right h3 hu0
      have h6 := mul_le_of_le_one_left hS hq1
      rw [mul_add, ← mul_assoc] at h4
      have h7 : e * (∑ i ∈ Finset.range (m + 1), h i) * μ.real E =
          e * (∑ i ∈ Finset.range m, h i) * μ.real E + h m * e * μ.real E := by
        rw [Finset.sum_range_succ]
        ring
      linarith
  exact key n le_rfl

end Anderson2D.Stage
