module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Completion on the comparison torus, §38.2.6

The tail of a sum of independent symmetric bounded shifts (38.29), conditioning a symmetric law
on a central interval, and the split of a density into the marked and unmarked parts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

/-- `cosh x - 1 ≤ (x²/2) e^{|x|}` for real `x`. -/
private theorem cosh_sub_one_le_sq_mul_exp (x : ℝ) :
    Real.cosh x - 1 ≤ x ^ 2 / 2 * Real.exp |x| := by
  rw [← Real.cosh_abs x, ← sq_abs x]
  set u := |x| with hu
  have hu0 : 0 ≤ u := abs_nonneg x
  have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h2 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  have hexp : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hpos' : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rw [Real.cosh_eq]
  -- a = e^u, b = e^{-u}, ab = 1, 1 - u ≤ b, so a - 1 ≤ u a.
  have h3 : Real.exp u - 1 ≤ u * Real.exp u := by nlinarith
  have h4 : 0 ≤ Real.exp u - 1 := by linarith
  have h5 : (Real.exp u - 1) ^ 2 ≤ (u * Real.exp u) ^ 2 := by
    apply pow_le_pow_left₀ h4 h3
  -- cosh u - 1 = (a-1)² b / 2
  have h6 : (Real.exp u + Real.exp (-u)) / 2 - 1 = (Real.exp u - 1) ^ 2 * Real.exp (-u) / 2 := by
    have : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
    rw [this]
    field_simp
    ring
  rw [h6]
  calc (Real.exp u - 1) ^ 2 * Real.exp (-u) / 2 ≤ (u * Real.exp u) ^ 2 * Real.exp (-u) / 2 := by
        gcongr
    _ = u ^ 2 / 2 * Real.exp u := by
        have : (u * Real.exp u) ^ 2 * Real.exp (-u) =
            u ^ 2 * Real.exp u * (Real.exp u * Real.exp (-u)) := by
          ring
        rw [this, hexp]
        ring

/-- A measurable real function bounded by `C` is integrable on a finite measure space. -/
private theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_mem_Icc (-C) C hf.aemeasurable (ae_of_all _ fun ω => abs_le.mp (h ω))

/-- `e^{tX}` is integrable for a measurable `X` with `|X| ≤ A`. -/
private theorem integrable_exp_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {A : ℝ} (hbd : ∀ ω, |X ω| ≤ A)
    (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) P := by
  refine integrable_of_abs_le P (by fun_prop) (C := Real.exp (|t| * A)) fun ω => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc t * X ω ≤ |t * X ω| := le_abs_self _
    _ = |t| * |X ω| := abs_mul _ _
    _ ≤ |t| * A := mul_le_mul_of_nonneg_left (hbd ω) (abs_nonneg t)

/-- For a symmetric variable `X` with `|X| ≤ A`: `E e^{tX} ≤ 1 + t² e^{|t| A} E X²`. -/
private theorem mgf_le_of_symm_bounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hsymm : P.map X = P.map (fun ω => -X ω)) {A : ℝ} (hbd : ∀ ω, |X ω| ≤ A) (t : ℝ) :
    mgf X P t ≤ 1 + t ^ 2 * Real.exp (|t| * A) * ∫ ω, X ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω => Real.exp (t * X ω)) P :=
    integrable_exp_mul_of_abs_le P hX hbd t
  have h2 : Integrable (fun ω => Real.exp (t * -X ω)) P :=
    integrable_exp_mul_of_abs_le P hX.neg (A := A) (fun ω => by simpa using hbd ω) t
  -- symmetry: the two exponential moments agree
  have hs : ∫ ω, Real.exp (t * X ω) ∂P = ∫ ω, Real.exp (t * -X ω) ∂P := by
    have hc : Continuous fun x : ℝ => Real.exp (t * x) := by fun_prop
    have e1 := integral_map (μ := P) (φ := X) hX.aemeasurable
      (f := fun x : ℝ => Real.exp (t * x)) hc.aestronglyMeasurable
    have e2 := integral_map (μ := P) (φ := fun ω => -X ω) hX.neg.aemeasurable
      (f := fun x : ℝ => Real.exp (t * x)) hc.aestronglyMeasurable
    rw [← e1, ← e2, hsymm]
  have hcosh : mgf X P t = ∫ ω, Real.cosh (t * X ω) ∂P := by
    calc mgf X P t = (∫ ω, Real.exp (t * X ω) ∂P + ∫ ω, Real.exp (t * -X ω) ∂P) / 2 := by
          rw [← hs]; unfold mgf; ring
      _ = ∫ ω, (Real.exp (t * X ω) + Real.exp (t * -X ω)) / 2 ∂P := by
          rw [integral_div, integral_add h1 h2]
      _ = ∫ ω, Real.cosh (t * X ω) ∂P := by
          congr 1; ext ω
          rw [Real.cosh_eq]; congr 3; ring
  have hX2 : Integrable (fun ω => X ω ^ 2) P :=
    integrable_of_abs_le P (by fun_prop) (C := A ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hbd ω
      calc X ω ^ 2 = |X ω| ^ 2 := (sq_abs _).symm
        _ ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  have hcint : Integrable (fun ω => Real.cosh (t * X ω)) P := by
    have : (fun ω => Real.cosh (t * X ω)) = fun ω =>
        (Real.exp (t * X ω) + Real.exp (t * -X ω)) / 2 := by
      ext ω; rw [Real.cosh_eq]; congr 3; ring
    rw [this]; exact (h1.add h2).div_const 2
  rw [hcosh]
  have hrhs : Integrable (fun ω => 1 + t ^ 2 * Real.exp (|t| * A) * X ω ^ 2) P :=
    (integrable_const 1).add (hX2.const_mul _)
  calc ∫ ω, Real.cosh (t * X ω) ∂P
      ≤ ∫ ω, (1 + t ^ 2 * Real.exp (|t| * A) * X ω ^ 2) ∂P := by
        refine integral_mono hcint hrhs fun ω => ?_
        have h := cosh_sub_one_le_sq_mul_exp (t * X ω)
        have hb : |t * X ω| ≤ |t| * A := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd ω) (abs_nonneg t)
        have h3 : Real.exp |t * X ω| ≤ Real.exp (|t| * A) := Real.exp_le_exp.mpr hb
        have h4 : (t * X ω) ^ 2 / 2 * Real.exp |t * X ω| ≤
            t ^ 2 * Real.exp (|t| * A) * X ω ^ 2 := by
          have h5 : 0 ≤ (t * X ω) ^ 2 := sq_nonneg _
          calc (t * X ω) ^ 2 / 2 * Real.exp |t * X ω|
              ≤ (t * X ω) ^ 2 / 2 * Real.exp (|t| * A) := by gcongr
            _ ≤ (t * X ω) ^ 2 * Real.exp (|t| * A) := by
                have := Real.exp_pos (|t| * A)
                nlinarith
            _ = t ^ 2 * Real.exp (|t| * A) * X ω ^ 2 := by ring
        linarith
    _ = 1 + t ^ 2 * Real.exp (|t| * A) * ∫ ω, X ω ^ 2 ∂P := by
        rw [integral_add (integrable_const 1) (hX2.const_mul _), integral_const_mul]
        simp

/-- Exponential moment of a sum of independent symmetric shifts bounded by `A`:
`E e^{tS} ≤ exp (t² e^{|t| A} ∑ E y_k²)`. -/
private theorem mgf_sum_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (y : Fin n → Ω → ℝ) (hmeas : ∀ k, Measurable (y k)) (hind : iIndepFun y P)
    (hsymm : ∀ k, P.map (y k) = P.map (fun ω => -y k ω)) {A : ℝ} (hbd : ∀ k ω, |y k ω| ≤ A)
    (t : ℝ) :
    mgf (∑ k, y k) P t ≤ Real.exp (t ^ 2 * Real.exp (|t| * A) * ∑ k, ∫ ω, y k ω ^ 2 ∂P) := by
  rw [hind.mgf_sum hmeas Finset.univ, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ => mgf_nonneg) fun k _ => ?_
  exact (mgf_le_of_symm_bounded P (hmeas k) (hsymm k) (hbd k) t).trans
    (by linarith [Real.add_one_le_exp (t ^ 2 * Real.exp (|t| * A) * ∫ ω, y k ω ^ 2 ∂P)])

/-- The exponent bookkeeping of the tail bound: with `θ = L/(2A)` and `e^{θA} = (A/σ)^{1/2}`,
`θ² e^{θA} · C σ A = C (σ/A)^{1/2} L² / 4`. -/
private theorem tail_exponent_eq {A σ C L : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    (L / (2 * A)) ^ 2 * Real.sqrt (A / σ) * (C * σ * A) = C * Real.sqrt (σ / A) * L ^ 2 / 4 := by
  set s := Real.sqrt (σ / A) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr (div_pos hσ hA)
  have hss : s ^ 2 = σ / A := Real.sq_sqrt (div_pos hσ hA).le
  have hσs : σ = s ^ 2 * A := by rw [hss]; field_simp
  have hinv : Real.sqrt (A / σ) = s⁻¹ := by
    rw [hs, ← Real.sqrt_inv, inv_div]
  rw [hinv, hσs]
  field_simp
  ring

/-- (38.29) for the exponential moments: with `θ = log(A/σ)/(2A)`, both `E e^{±θS}` are at
most `3/2`. -/
private theorem mgf_sum_le_three_halves {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (y : Fin n → Ω → ℝ) (hmeas : ∀ k, Measurable (y k))
    (hind : iIndepFun y P) (hsymm : ∀ k, P.map (y k) = P.map (fun ω => -y k ω))
    {A σ Cν : ℝ} (hσ : 0 < σ) (hσA : σ < A) (hbd : ∀ k ω, |y k ω| ≤ A)
    (hvar : ∑ k, ∫ ω, y k ω ^ 2 ∂P ≤ Cν * σ * A)
    (hsmall : Cν * Real.sqrt (σ / A) * Real.log (A / σ) ^ 2 / 4 ≤ Real.log (3 / 2))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    mgf (∑ k, y k) P (ε * (Real.log (A / σ) / (2 * A))) ≤ 3 / 2 := by
  have hA : 0 < A := hσ.trans hσA
  have hlog : 0 < Real.log (A / σ) := Real.log_pos ((one_lt_div hσ).mpr hσA)
  set θ := Real.log (A / σ) / (2 * A) with hθ
  have hθpos : 0 < θ := by positivity
  have habs : |ε * θ| = θ := by
    rcases hε with rfl | rfl <;> simp [abs_of_pos hθpos]
  have hsq : (ε * θ) ^ 2 = θ ^ 2 := by
    rcases hε with rfl | rfl <;> ring
  have hexp : Real.exp (θ * A) = Real.sqrt (A / σ) := by
    have : θ * A = Real.log (A / σ) / 2 := by rw [hθ]; field_simp
    rw [this, Real.exp_half, Real.exp_log (div_pos hA hσ)]
  refine (mgf_sum_le P y hmeas hind hsymm hbd (ε * θ)).trans ?_
  rw [habs, hsq, hexp]
  calc Real.exp (θ ^ 2 * Real.sqrt (A / σ) * ∑ k, ∫ ω, y k ω ^ 2 ∂P)
      ≤ Real.exp (θ ^ 2 * Real.sqrt (A / σ) * (Cν * σ * A)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar (by positivity))
    _ = Real.exp (Cν * Real.sqrt (σ / A) * Real.log (A / σ) ^ 2 / 4) := by
        rw [hθ, tail_exponent_eq hA hσ]
    _ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr hsmall
    _ = 3 / 2 := Real.exp_log (by norm_num)

/-- (38.29) for independent symmetric shifts bounded by `A` with total variance at
most `C_ν σ A`, under the smallness `C_ν (σ/A)^{1/2} log²(A/σ)/4 ≤ log(3/2)`. -/
theorem total_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (y : Fin n → Ω → ℝ) (hmeas : ∀ k, Measurable (y k)) (hind : iIndepFun y P)
    (hsymm : ∀ k, P.map (y k) = P.map (fun ω => -y k ω)) {A σ Cν : ℝ} (hσ : 0 < σ)
    (hσA : σ < A) (hbd : ∀ k ω, |y k ω| ≤ A)
    (hvar : ∑ k, ∫ ω, y k ω ^ 2 ∂P ≤ Cν * σ * A)
    (hsmall : Cν * Real.sqrt (σ / A) * Real.log (A / σ) ^ 2 / 4 ≤ Real.log (3 / 2))
    (dstar : ℝ) (hd : 0 < dstar) :
    P.real {ω | dstar < |∑ k, y k ω|} ≤
      3 * Real.exp (-(dstar / (2 * A) * Real.log (A / σ))) := by
  have hA : 0 < A := hσ.trans hσA
  have hlog : 0 < Real.log (A / σ) := Real.log_pos ((one_lt_div hσ).mpr hσA)
  set θ := Real.log (A / σ) / (2 * A) with hθ
  have hθpos : 0 < θ := by positivity
  have hS : Measurable (∑ k, y k) := by
    rw [show (∑ k, y k) = fun ω => ∑ k, y k ω from funext fun ω => Finset.sum_apply ω _ _]
    exact Finset.measurable_sum _ fun k _ => hmeas k
  have hSbd : ∀ ω, |(∑ k, y k) ω| ≤ n * A := fun ω => by
    rw [Finset.sum_apply]
    calc |∑ k, y k ω| ≤ ∑ k, |y k ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, A := Finset.sum_le_sum fun k _ => hbd k ω
      _ = n * A := by simp
  have hSint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * (∑ k, y k) ω)) P := fun t =>
    integrable_exp_mul_of_abs_le P hS hSbd t
  have hplus : P.real {ω | dstar ≤ (∑ k, y k) ω} ≤ Real.exp (-θ * dstar) * (3 / 2) := by
    refine (measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ k, y k) dstar hθpos.le (hSint θ)).trans ?_
    have := mgf_sum_le_three_halves P y hmeas hind hsymm hσ hσA hbd hvar hsmall 1 (Or.inl rfl)
    rw [one_mul] at this
    gcongr
  have hminus : P.real {ω | dstar ≤ (-∑ k, y k) ω} ≤ Real.exp (-θ * dstar) * (3 / 2) := by
    have hint : Integrable (fun ω => Real.exp (θ * (-∑ k, y k) ω)) P := by
      have := hSint (-θ)
      simpa [neg_mul, Pi.neg_apply, mul_neg] using this
    refine (measure_ge_le_exp_mul_mgf (μ := P) (X := -∑ k, y k) dstar hθpos.le hint).trans ?_
    rw [mgf_neg]
    have := mgf_sum_le_three_halves P y hmeas hind hsymm hσ hσA hbd hvar hsmall (-1)
      (Or.inr rfl)
    rw [neg_one_mul] at this
    gcongr
  have hsub : {ω | dstar < |∑ k, y k ω|} ⊆
      {ω | dstar ≤ (∑ k, y k) ω} ∪ {ω | dstar ≤ (-∑ k, y k) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.neg_apply] at hω ⊢
    rcases lt_abs.mp hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc P.real {ω | dstar < |∑ k, y k ω|}
      ≤ P.real ({ω | dstar ≤ (∑ k, y k) ω} ∪ {ω | dstar ≤ (-∑ k, y k) ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | dstar ≤ (∑ k, y k) ω} + P.real {ω | dstar ≤ (-∑ k, y k) ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-θ * dstar) * (3 / 2) + Real.exp (-θ * dstar) * (3 / 2) := add_le_add hplus hminus
    _ = 3 * Real.exp (-(dstar / (2 * A) * Real.log (A / σ))) := by
        have : -θ * dstar = -(dstar / (2 * A) * Real.log (A / σ)) := by
          rw [hθ]; field_simp
        rw [this]; ring

/-- The conditioned displacement of §38.2.6: conditioning a symmetric law on
`|d| ≤ d_*` keeps it symmetric and at most doubles the second moment when
`Pr(|d| ≤ d_*) ≥ 1/2`. -/
theorem cond_symm_moment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun d => -d) = ν) (dstar : ℝ)
    (hhalf : 1 / 2 ≤ ν.real {d | |d| ≤ dstar}) (hint : Integrable (fun d => d ^ 2) ν) :
    (ProbabilityTheory.cond ν {d | |d| ≤ dstar}).map (fun d => -d) =
        ProbabilityTheory.cond ν {d | |d| ≤ dstar} ∧
      ∫ d, d ^ 2 ∂ProbabilityTheory.cond ν {d | |d| ≤ dstar} ≤ 2 * ∫ d, d ^ 2 ∂ν := by
  set S : Set ℝ := {d | |d| ≤ dstar} with hS
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hSneg : (fun d : ℝ => -d) ⁻¹' S = S := by
    ext d; simp [hS]
  have hpos : 0 < ν.real S := lt_of_lt_of_le (by norm_num) hhalf
  have hne : ν S ≠ 0 := fun h => by simp [Measure.real, h] at hpos
  have hrestr : (ν.restrict S).map (fun d : ℝ => -d) = ν.restrict S := by
    have h := Measure.restrict_map (μ := ν) (measurable_neg) hSm
    rw [hsymm, hSneg] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · rw [ProbabilityTheory.cond, Measure.map_smul, hrestr]
    exact measurable_neg.aemeasurable
  · rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have h1 : ∫ d, d ^ 2 ∂ν.restrict S ≤ ∫ d, d ^ 2 ∂ν :=
      setIntegral_le_integral hint (ae_of_all _ fun d => sq_nonneg d)
    have h2 : 0 ≤ ∫ d, d ^ 2 ∂ν := integral_nonneg fun d => sq_nonneg d
    have h3 : (ν S).toReal⁻¹ ≤ 2 := by
      have : (ν S).toReal = ν.real S := rfl
      rw [this]
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    have h4 : 0 ≤ (ν S).toReal⁻¹ := by
      have : (ν S).toReal = ν.real S := rfl
      rw [this]; positivity
    calc (ν S).toReal⁻¹ * ∫ d, d ^ 2 ∂ν.restrict S
        ≤ (ν S).toReal⁻¹ * ∫ d, d ^ 2 ∂ν := mul_le_mul_of_nonneg_left h1 h4
      _ ≤ 2 * ∫ d, d ^ 2 ∂ν := mul_le_mul_of_nonneg_right h3 h2

end Anderson2D.Boundary
