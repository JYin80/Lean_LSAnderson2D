module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bounded differences

McDiarmid's inequality: if changing one of finitely many independent coordinates changes a
measurable function by at most `c i`, the function deviates from its mean by `t` with
probability at most `exp (-2 t² / ∑ c_i²)`, on each side. This is the bounded differences
inequality that Section 48 [sec:window] applies to the window counts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [DecidableEq ι] in
/-- A function whose oscillation in coordinate `i` is at most `c i` oscillates by at most
`∑ i, c i` overall. -/
theorem mcdiarmid_abs_sub_le_sum {f : (ι → ℝ) → ℝ} {c : ι → ℝ}
    (hc : ∀ (i : ι) (ω ω' : ι → ℝ), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i)
    (ω ω' : ι → ℝ) : |f ω - f ω'| ≤ ∑ i, c i := by
  classical
  have key : ∀ S : Finset ι, ∀ ω ω' : ι → ℝ, (∀ j, j ∉ S → ω j = ω' j) →
      |f ω - f ω'| ≤ ∑ i ∈ S, c i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro ω ω' h
      have : ω = ω' := funext fun j => h j (Finset.notMem_empty j)
      simp [this]
    | insert i S hi ih =>
      intro ω ω' h
      rw [Finset.sum_insert hi]
      have h1 : |f ω - f (Function.update ω i (ω' i))| ≤ c i :=
        hc i _ _ fun j hj => by simp [Function.update_of_ne hj]
      have h2 : |f (Function.update ω i (ω' i)) - f ω'| ≤ ∑ i ∈ S, c i := by
        refine ih _ _ fun j hj => ?_
        by_cases hji : j = i
        · subst hji
          simp
        · rw [Function.update_of_ne hji]
          exact h j (by simp [hji, hj])
      calc |f ω - f ω'|
          ≤ |f ω - f (Function.update ω i (ω' i))| + |f (Function.update ω i (ω' i)) - f ω'| :=
            abs_sub_le _ _ _
        _ ≤ c i + ∑ i ∈ S, c i := add_le_add h1 h2
  exact key Finset.univ ω ω' fun j hj => absurd (Finset.mem_univ j) hj

omit [DecidableEq ι] in
/-- Under the bounded-differences hypothesis every value of `f` lies within `∑ i, c i` of
`f 0`. -/
theorem mcdiarmid_mem_Icc {f : (ι → ℝ) → ℝ} {c : ι → ℝ}
    (hc : ∀ (i : ι) (ω ω' : ι → ℝ), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i)
    (ω : ι → ℝ) : f ω ∈ Set.Icc (f 0 - ∑ i, c i) (f 0 + ∑ i, c i) := by
  have := abs_le.1 (mcdiarmid_abs_sub_le_sum hc ω 0)
  constructor <;> linarith [this.1, this.2]

omit [Fintype ι] [DecidableEq ι] in
/-- A measurable function with bounded coordinate oscillations is integrable for every finite
measure. -/
theorem mcdiarmid_integrable [Finite ι] {f : (ι → ℝ) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hc : ∀ (i : ι) (ω ω' : ι → ℝ), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i)
    (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] : Integrable f μ := by
  have := Fintype.ofFinite ι
  refine Integrable.of_bound hf.aestronglyMeasurable (|f 0| + ∑ i, c i) (ae_of_all _ fun ω => ?_)
  have := mcdiarmid_mem_Icc hc ω
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2, abs_nonneg (f 0), neg_abs_le (f 0), le_abs_self (f 0)]

/-- Moment bound behind McDiarmid's inequality, on `Fin n → ℝ`:
`E exp (t (f - E f)) ≤ exp ((∑ i, c i ^ 2) / 8 * t ^ 2)`. -/
theorem mcdiarmid_integral_exp_le_fin (n : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    {c : Fin n → ℝ}
    (hc : ∀ (i : Fin n) (ω ω' : Fin n → ℝ), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i)
    (t : ℝ) :
    ∫ ω, Real.exp (t * (f ω - ∫ ω', f ω' ∂(Measure.pi fun _ : Fin n => ν)))
        ∂(Measure.pi fun _ : Fin n => ν) ≤
      Real.exp ((∑ i, c i ^ 2) / 8 * t ^ 2) := by
  induction n with
  | zero =>
    have hconst : ∀ ω, f ω = ∫ ω', f ω' ∂(Measure.pi fun _ : Fin 0 => ν) := by
      intro ω
      have : (fun ω' => f ω') = fun _ => f ω := funext fun ω' => by rw [Subsingleton.elim ω' ω]
      rw [this, integral_const]
      simp
    have h1 : (fun ω => Real.exp (t * (f ω - ∫ ω', f ω' ∂(Measure.pi fun _ : Fin 0 => ν)))) =
        fun _ => 1 := funext fun ω => by rw [← hconst ω]; simp
    rw [h1]
    simp
  | succ n ih =>
    set P := Measure.pi fun _ : Fin (n + 1) => ν with hP
    set Q := Measure.pi fun _ : Fin n => ν with hQ
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e P (ν.prod Q) := measurePreserving_piFinSuccAbove (fun _ => ν) 0
    have hes : MeasurePreserving e.symm (ν.prod Q) P := he.symm e
    have hecons : ∀ x w, e.symm (x, w) = Fin.cons x w := fun x w => by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    set F : ℝ × (Fin n → ℝ) → ℝ := fun z => f (e.symm z) with hFdef
    have hF : Measurable F := hf.comp e.symm.measurable
    have hFx : ∀ x : ℝ, Measurable fun w => F (x, w) := fun x => hF.comp measurable_prodMk_left
    have hcx : ∀ x : ℝ, ∀ (j : Fin n) (w w' : Fin n → ℝ), (∀ k, k ≠ j → w k = w' k) →
        |F (x, w) - F (x, w')| ≤ c j.succ := by
      intro x j w w' h
      simp only [hFdef, hecons]
      refine hc j.succ _ _ fun k hk => ?_
      cases k using Fin.cases with
      | zero => simp
      | succ k =>
        simp only [Fin.cons_succ]
        exact h k fun hkj => hk (by rw [hkj])
    have hc0 : ∀ x x' w, |F (x, w) - F (x', w)| ≤ c 0 := by
      intro x x' w
      simp only [hFdef, hecons]
      refine hc 0 _ _ fun k hk => ?_
      cases k using Fin.cases with
      | zero => exact absurd rfl hk
      | succ k => simp
    have hFb : ∀ z, F z ∈ Set.Icc (f 0 - ∑ i, c i) (f 0 + ∑ i, c i) :=
      fun z => mcdiarmid_mem_Icc hc _
    have hFint : Integrable F (ν.prod Q) := by
      refine Integrable.of_bound hF.aestronglyMeasurable (|f 0| + ∑ i, c i)
        (ae_of_all _ fun z => ?_)
      have := hFb z
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2, neg_abs_le (f 0), le_abs_self (f 0)]
    have hFxint : ∀ x, Integrable (fun w => F (x, w)) Q := fun x =>
      mcdiarmid_integrable (hFx x) (hcx x) Q
    set m := ∫ ω, f ω ∂P with hm
    set g : ℝ → ℝ := fun x => ∫ w, F (x, w) ∂Q with hgdef
    have hg : Measurable g := hF.stronglyMeasurable.integral_prod_right'.measurable
    have hgg : ∀ x x', |g x - g x'| ≤ c 0 := by
      intro x x'
      simp only [hgdef]
      rw [← integral_sub (hFxint x) (hFxint x')]
      have := norm_integral_le_of_norm_le_const (μ := Q)
        (f := fun w => F (x, w) - F (x', w)) (C := c 0) (ae_of_all _ fun w => hc0 x x' w)
      simpa using this
    have hgm : ∫ x, g x ∂ν = m := by
      rw [hm, ← hes.integral_comp' f]
      exact (integral_prod F hFint).symm
    set a := ⨅ x, g x with ha
    have hbdd : BddBelow (Set.range g) := ⟨g 0 - c 0, by
      rintro _ ⟨x, rfl⟩
      have := abs_le.1 (hgg 0 x)
      linarith [this.2]⟩
    have hgmem : ∀ x, g x ∈ Set.Icc a (a + c 0) := by
      intro x
      refine ⟨ciInf_le hbdd x, ?_⟩
      have : g x - c 0 ≤ a := le_ciInf fun x' => by
        have := abs_le.1 (hgg x x')
        linarith [this.2]
      linarith
    have hoeff := hasSubgaussianMGF_of_mem_Icc hg.aemeasurable (ae_of_all ν hgmem)
    have hoeff_le : mgf (fun x => g x - m) ν t ≤ Real.exp (c 0 ^ 2 / 8 * t ^ 2) := by
      have := hoeff.mgf_le t
      rw [hgm] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      push_cast
      rw [add_sub_cancel_left, Real.norm_eq_abs, div_pow, sq_abs]
      ring
    have hexpg : Integrable (fun x => Real.exp (t * (g x - m))) ν := by
      refine integrable_exp_mul_of_mem_Icc (a := a - m) (b := a + c 0 - m)
        (hg.sub_const m).aemeasurable (ae_of_all _ fun x => ?_)
      have := hgmem x
      constructor <;> linarith [this.1, this.2]
    have hexpF : Integrable (fun z => Real.exp (t * (F z - m))) (ν.prod Q) := by
      refine integrable_exp_mul_of_mem_Icc (a := f 0 - (∑ i, c i) - m) (b := f 0 + (∑ i, c i) - m)
        (hF.sub_const m).aemeasurable (ae_of_all _ fun z => ?_)
      have := hFb z
      constructor <;> linarith [this.1, this.2]
    have hsplit : ∀ x, ∫ w, Real.exp (t * (F (x, w) - m)) ∂Q =
        Real.exp (t * (g x - m)) * ∫ w, Real.exp (t * (F (x, w) - g x)) ∂Q := by
      intro x
      rw [← integral_const_mul]
      congr 1
      ext w
      rw [← Real.exp_add]
      ring_nf
    calc ∫ ω, Real.exp (t * (f ω - m)) ∂P
        = ∫ z, Real.exp (t * (F z - m)) ∂(ν.prod Q) :=
          (hes.integral_comp' (fun ω => Real.exp (t * (f ω - m)))).symm
      _ = ∫ x, ∫ w, Real.exp (t * (F (x, w) - m)) ∂Q ∂ν := integral_prod _ hexpF
      _ = ∫ x, Real.exp (t * (g x - m)) * ∫ w, Real.exp (t * (F (x, w) - g x)) ∂Q ∂ν := by
          simp_rw [hsplit]
      _ ≤ ∫ x, Real.exp (t * (g x - m)) * Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 8 * t ^ 2)
            ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hexpg.mul_const _)
            (ae_of_all _ fun x => ?_)
          · exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
          · exact mul_le_mul_of_nonneg_left (ih (hFx x) (hcx x)) (Real.exp_pos _).le
      _ = mgf (fun x => g x - m) ν t * Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 8 * t ^ 2) := by
          rw [integral_mul_const]
          rfl
      _ ≤ Real.exp (c 0 ^ 2 / 8 * t ^ 2) * Real.exp ((∑ j : Fin n, c j.succ ^ 2) / 8 * t ^ 2) :=
          mul_le_mul_of_nonneg_right hoeff_le (Real.exp_pos _).le
      _ = Real.exp ((∑ i, c i ^ 2) / 8 * t ^ 2) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]
          ring_nf

omit [DecidableEq ι] in
/-- Moment bound behind McDiarmid's inequality: under the product measure `ν^ι`,
`E exp (t (f - E f)) ≤ exp ((∑ i, c i ^ 2) / 8 * t ^ 2)`. -/
theorem mcdiarmid_integral_exp_le {f : (ι → ℝ) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hc : ∀ (i : ι) (ω ω' : ι → ℝ), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i)
    (t : ℝ) :
    ∫ ω, Real.exp (t * (f ω - ∫ ω', f ω' ∂(Measure.pi fun _ : ι => ν)))
        ∂(Measure.pi fun _ : ι => ν) ≤
      Real.exp ((∑ i, c i ^ 2) / 8 * t ^ 2) := by
  set eα : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  set Φ := MeasurableEquiv.arrowCongr' eα (MeasurableEquiv.refl ℝ)
  have hΦ : MeasurePreserving Φ (Measure.pi fun _ : Fin (Fintype.card ι) => ν)
      (Measure.pi fun _ : ι => ν) :=
    measurePreserving_arrowCongr' _ _ eα _ fun _ => MeasurePreserving.id ν
  have hΦapply : ∀ w i, Φ w i = w (eα.symm i) := fun w i => rfl
  have hc' : ∀ (j : Fin (Fintype.card ι)) (w w' : Fin (Fintype.card ι) → ℝ),
      (∀ k, k ≠ j → w k = w' k) → |f (Φ w) - f (Φ w')| ≤ c (eα j) := by
    intro j w w' h
    refine hc (eα j) _ _ fun i hi => ?_
    rw [hΦapply, hΦapply]
    exact h _ fun hij => hi (by rw [← hij, Equiv.apply_symm_apply])
  have := mcdiarmid_integral_exp_le_fin (ν := ν) (Fintype.card ι) (hf.comp Φ.measurable) hc' t
  rw [Equiv.sum_comp eα (fun i => c i ^ 2)] at this
  simp only [Function.comp_apply, hΦ.integral_comp' f] at this
  rwa [hΦ.integral_comp' (fun ω => Real.exp (t * (f ω - ∫ ω', f ω' ∂(Measure.pi fun _ : ι => ν))))]
    at this

/-- Upper tail of McDiarmid's inequality. -/
theorem mcdiarmid_upper {f : (ι → ℝ) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hc : ∀ (i : ι) (ω ω' : ι → ℝ), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => ν).real
        {ω | (∫ ω', f ω' ∂Measure.pi fun _ : ι => ν) + t ≤ f ω} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  set m := ∫ ω', f ω' ∂Measure.pi fun _ : ι => ν
  have hs : 0 ≤ (∑ i, c i ^ 2) / 4 := by positivity
  have hsub : HasSubgaussianMGF (fun ω => f ω - m) ((∑ i, c i ^ 2) / 4).toNNReal
      (Measure.pi fun _ : ι => ν) := by
    refine ⟨fun u => ?_, fun u => ?_⟩
    · refine integrable_exp_mul_of_mem_Icc (a := f 0 - (∑ i, c i) - m) (b := f 0 + (∑ i, c i) - m)
        (hf.sub_const m).aemeasurable (ae_of_all _ fun ω => ?_)
      have := mcdiarmid_mem_Icc hc ω
      constructor <;> linarith [this.1, this.2]
    · refine (mcdiarmid_integral_exp_le hf hc u).trans (le_of_eq ?_)
      rw [Real.coe_toNNReal _ hs]
      congr 1
      ring
  have hset : {ω | m + t ≤ f ω} = {ω | t ≤ f ω - m} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (hsub.measure_ge_le ht).trans (le_of_eq ?_)
  rw [Real.coe_toNNReal _ hs]
  congr 1
  rw [show 2 * ((∑ i, c i ^ 2) / 4) = (∑ i, c i ^ 2) / 2 by ring, div_div_eq_mul_div]
  ring

/-- Lower tail of McDiarmid's inequality. -/
theorem mcdiarmid_lower {f : (ι → ℝ) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hc : ∀ (i : ι) (ω ω' : ι → ℝ), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => ν).real
        {ω | f ω ≤ (∫ ω', f ω' ∂Measure.pi fun _ : ι => ν) - t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hc' : ∀ (i : ι) (ω ω' : ι → ℝ), (∀ j, j ≠ i → ω j = ω' j) →
      |(fun ω => -f ω) ω - (fun ω => -f ω) ω'| ≤ c i := by
    intro i ω ω' h
    rw [neg_sub_neg, abs_sub_comm]
    exact hc i ω ω' h
  have := mcdiarmid_upper (ν := ν) (f := fun ω => -f ω) hf.neg hc' ht
  rw [integral_neg] at this
  convert this using 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

end Anderson2D
