module

public import Anderson2D.Sampling.CellDeriv
public import Anderson2D.Sampling.Exposed
public import Anderson2D.Sampling.ReverseFlow
public import Anderson2D.Sampling.Quantile
public import Anderson2D.Sampling.OUMehler
public import Anderson2D.Boundary.Branch
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sampling the exposed law on the auxiliary torus, Lemma 24 and (39.3)

A measurable map of the native variables and coins produces the marks and a small root
correction; after a fresh Gaussian increment its law is close to the exposed law in total
variation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-! ### Total variation of products -/

section TV

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A bounded measurable function is integrable for a finite measure. -/
private theorem auxSamp_int_of_bdd {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- The measure of a set under a product, integrated over the second factor. -/
private theorem auxSamp_prod_real_left (μ : Measure α) (ρ : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ρ] {E : Set (α × β)} (hE : MeasurableSet E) :
    (μ.prod ρ).real E = ∫ y, μ.real ((fun x => (x, y)) ⁻¹' E) ∂ρ := by
  rw [measureReal_def, Measure.prod_apply_symm hE, ← integral_toReal
    (measurable_measure_prodMk_right hE).aemeasurable (ae_of_all _ fun y => measure_lt_top _ _)]
  rfl

/-- The measure of a set under a product, integrated over the first factor. -/
private theorem auxSamp_prod_real_right (μ : Measure α) (ρ : Measure β)
    [IsFiniteMeasure ρ] {E : Set (α × β)} (hE : MeasurableSet E) :
    (μ.prod ρ).real E = ∫ x, ρ.real (Prod.mk x ⁻¹' E) ∂μ := by
  rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal
    (measurable_measure_prodMk_left hE).aemeasurable (ae_of_all _ fun y => measure_lt_top _ _)]
  rfl

/-- Changing the first factor of a product changes the measure of a set by at most the
total-variation bound of the factors. -/
private theorem auxSamp_tv_left {μ μ' : Measure α} (ρ : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ρ] {ε : ℝ}
    (h : ∀ A, MeasurableSet A → |μ.real A - μ'.real A| ≤ ε) {E : Set (α × β)}
    (hE : MeasurableSet E) : |(μ.prod ρ).real E - (μ'.prod ρ).real E| ≤ ε := by
  have hi : ∀ (m : Measure α) [IsProbabilityMeasure m],
      Integrable (fun y => m.real ((fun x => (x, y)) ⁻¹' E)) ρ := fun m _ =>
    auxSamp_int_of_bdd (measurable_measure_prodMk_right hE).ennreal_toReal 1 fun y => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [auxSamp_prod_real_left μ ρ hE, auxSamp_prod_real_left μ' ρ hE, ← integral_sub (hi μ) (hi μ'),
    ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun y => ?_)) ?_
  · rw [Real.norm_eq_abs]
    exact h _ (measurable_prodMk_right hE)
  · simp

/-- Changing the second factor of a product changes the measure of a set by at most the
total-variation bound of the factors. -/
private theorem auxSamp_tv_right (μ : Measure α) {ρ ρ' : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] {ε : ℝ}
    (h : ∀ B, MeasurableSet B → |ρ.real B - ρ'.real B| ≤ ε) {E : Set (α × β)}
    (hE : MeasurableSet E) : |(μ.prod ρ).real E - (μ.prod ρ').real E| ≤ ε := by
  have hi : ∀ (m : Measure β) [IsProbabilityMeasure m],
      Integrable (fun x => m.real (Prod.mk x ⁻¹' E)) μ := fun m _ =>
    auxSamp_int_of_bdd (measurable_measure_prodMk_left hE).ennreal_toReal 1 fun y => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [auxSamp_prod_real_right μ ρ hE, auxSamp_prod_real_right μ ρ' hE,
    ← integral_sub (hi ρ) (hi ρ'), ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun y => ?_)) ?_
  · rw [Real.norm_eq_abs]
    exact h _ (measurable_prodMk_left hE)
  · simp

/-- Total variation of finite products indexed by `Fin n`: at most `n` times the bound of
the factors. -/
private theorem auxSamp_tv_pi_fin (ε : ℝ) :
    ∀ (n : ℕ) (μ ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i A, MeasurableSet A → |(μ i).real A - (ν i).real A| ≤ ε) →
      ∀ A, MeasurableSet A → |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ n * ε
  | 0, μ, ν, _, _, _, A, _ => by
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]; simp
  | n + 1, μ, ν, _, _, h, A, hA => by
    have e := (measurePreserving_piFinSuccAbove μ 0).symm
    have e' := (measurePreserving_piFinSuccAbove ν 0).symm
    have hA' : MeasurableSet ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm ⁻¹' A) :=
      (MeasurableEquiv.measurable _) hA
    rw [measureReal_def, measureReal_def, ← e.measure_preimage_equiv A,
      ← e'.measure_preimage_equiv A, ← measureReal_def, ← measureReal_def]
    have ih := auxSamp_tv_pi_fin ε n (fun j => μ (Fin.succAbove 0 j))
      (fun j => ν (Fin.succAbove 0 j)) (fun j => h _)
    have h1 := auxSamp_tv_left (Measure.pi fun j => μ (Fin.succAbove 0 j)) (h 0) hA'
    have h2 := auxSamp_tv_right (ν 0) ih hA'
    push_cast
    calc _ ≤ |((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))).real _ -
          ((ν 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))).real _| +
        |((ν 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))).real _ -
          ((ν 0).prod (Measure.pi fun j => ν (Fin.succAbove 0 j))).real _| := abs_sub_le _ _ _
      _ ≤ ε + n * ε := add_le_add h1 h2
      _ = (n + 1) * ε := by ring

/-- Total variation of finite products: at most the number of factors times the bound of the
factors. -/
private theorem auxSamp_tv_pi {ι : Type*} [Fintype ι] (μ ν : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] (ε : ℝ)
    (h : ∀ i A, MeasurableSet A → |(μ i).real A - (ν i).real A| ≤ ε) {A : Set (ι → α)}
    (hA : MeasurableSet A) :
    |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ Fintype.card ι * ε := by
  set f := (Fintype.equivFin ι).symm
  have e := measurePreserving_piCongrLeft μ f
  have e' := measurePreserving_piCongrLeft ν f
  rw [measureReal_def, measureReal_def, ← e.measure_preimage_equiv A,
    ← e'.measure_preimage_equiv A, ← measureReal_def, ← measureReal_def]
  exact auxSamp_tv_pi_fin ε _ (fun i => μ (f i)) (fun i => ν (f i)) (fun i => h _)
    _ ((MeasurableEquiv.measurable _) hA)

end TV

/-! ### The Gaussian distribution functions on a root line, §39.1.2 -/

section Quantile

private theorem auxSamp_q_Iic_add_Ioi {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ) :
    (∫ s in Set.Iic u, gaussianPDFReal 0 v s) + ∫ s in Set.Ioi u, gaussianPDFReal 0 v s = 1 := by
  rw [intervalIntegral.integral_Iic_add_Ioi (integrable_gaussianPDFReal 0 v).integrableOn
    (integrable_gaussianPDFReal 0 v).integrableOn, integral_gaussianPDFReal_eq_one 0 hv]

private theorem auxSamp_q_Iic_mono {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ s, 0 ≤ f s)
    {x y : ℝ} (hxy : x ≤ y) : ∫ s in Set.Iic x, f s ≤ ∫ s in Set.Iic y, f s :=
  setIntegral_mono_set hf.integrableOn (ae_of_all _ fun s => h0 s)
    (ae_of_all _ (Set.Iic_subset_Iic.2 hxy))

private theorem auxSamp_q_cont {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous fun x => ∫ s in Set.Iic x, f s := by
  have h : ∀ x, ∫ s in Set.Iic x, f s = (∫ s in Set.Iic 0, f s) + ∫ s in (0 : ℝ)..x, f s := by
    intro x
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    ring
  rw [show (fun x => ∫ s in Set.Iic x, f s) = fun x =>
    (∫ s in Set.Iic 0, f s) + ∫ s in (0 : ℝ)..x, f s from funext h]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0)

private theorem auxSamp_q_Phi_strictMono {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMono fun x => ∫ s in Set.Iic x, gaussianPDFReal 0 v s := by
  intro a b hab
  have hi := (integrable_gaussianPDFReal 0 v).integrableOn (s := Set.Iic a)
  have hi' := (integrable_gaussianPDFReal 0 v).integrableOn (s := Set.Iic b)
  have h := intervalIntegral.integral_Iic_sub_Iic hi hi'
  have hpos : 0 < ∫ s in a..b, gaussianPDFReal 0 v s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (integrable_gaussianPDFReal 0 v).intervalIntegrable
      (fun s _ => gaussianPDFReal_pos 0 v s hv) hab
  simp only
  linarith

private theorem auxSamp_q_Phi_pos {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < ∫ s in Set.Iic x, gaussianPDFReal 0 v s := by
  have h := auxSamp_q_Phi_strictMono hv (show x - 1 < x by linarith)
  have h0 : 0 ≤ ∫ s in Set.Iic (x - 1), gaussianPDFReal 0 v s :=
    setIntegral_nonneg measurableSet_Iic fun s _ => gaussianPDFReal_nonneg 0 v s
  simp only at h
  linarith

private theorem auxSamp_q_G_pos {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < ∫ s in Set.Ioi x, gaussianPDFReal 0 v s := by
  have h := auxSamp_q_Phi_strictMono hv (show x < x + 1 by linarith)
  have h1 := auxSamp_q_Iic_add_Ioi hv x
  have h2 := auxSamp_q_Iic_add_Ioi hv (x + 1)
  have h0 : 0 ≤ ∫ s in Set.Ioi (x + 1), gaussianPDFReal 0 v s :=
    setIntegral_nonneg measurableSet_Ioi fun s _ => gaussianPDFReal_nonneg 0 v s
  simp only at h
  linarith

private theorem auxSamp_q_Phi_eq_cdf {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    ∫ s in Set.Iic x, gaussianPDFReal 0 v s = cdf (gaussianReal 0 v) x := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun s _ => gaussianPDFReal_nonneg 0 v s)]

private theorem auxSamp_q_W_bounds {W : ℝ → ℝ} {δ : ℝ} (hWb : ∀ s, |W s - 1| ≤ δ)
    (hδ2 : δ ≤ 1 / 2) (s : ℝ) : 1 / 2 ≤ W s ∧ W s ≤ 3 / 2 := by
  have := abs_le.1 (hWb s)
  constructor <;> linarith

private theorem auxSamp_q_W_int {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    Integrable fun s => W s * gaussianPDFReal 0 v s :=
  (integrable_gaussianPDFReal 0 v).bdd_mul (c := 3 / 2) hW.aestronglyMeasurable
    (ae_of_all _ fun s => by
      have := auxSamp_q_W_bounds hWb hδ2 s
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith)

private theorem auxSamp_q_D_eq {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) (t : Set ℝ) :
    (∫ s in t, W s * gaussianPDFReal 0 v s) - ∫ s in t, gaussianPDFReal 0 v s =
      ∫ s in t, (W s - 1) * gaussianPDFReal 0 v s := by
  rw [← integral_sub (auxSamp_q_W_int hW hWb hδ2).integrableOn
    (integrable_gaussianPDFReal 0 v).integrableOn]
  congr 1
  ext s
  ring

private theorem auxSamp_q_D_le {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ}
    (hWb : ∀ s, |W s - 1| ≤ δ) (t : Set ℝ) :
    |∫ s in t, (W s - 1) * gaussianPDFReal 0 v s| ≤ δ * ∫ s in t, gaussianPDFReal 0 v s := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_gaussianPDFReal 0 v).const_mul δ).integrableOn (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v s)]
  exact mul_le_mul_of_nonneg_right (hWb s) (gaussianPDFReal_nonneg 0 v s)

private theorem auxSamp_q_D_int {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    Integrable fun s => (W s - 1) * gaussianPDFReal 0 v s := by
  have := (auxSamp_q_W_int (v := v) hW hWb hδ2).sub (integrable_gaussianPDFReal 0 v)
  refine this.congr (ae_of_all _ fun s => ?_)
  simp only [Pi.sub_apply]
  ring

private theorem auxSamp_q_left {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) (u : ℝ) :
    |(∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s) - ∫ s in Set.Iic u, gaussianPDFReal 0 v s|
      ≤ δ * ∫ s in Set.Iic u, gaussianPDFReal 0 v s := by
  rw [auxSamp_q_D_eq hW hWb hδ2]
  exact auxSamp_q_D_le hWb _

private theorem auxSamp_q_right {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hW0 : ∫ s, (W s - 1) * gaussianPDFReal 0 v s = 0) (u : ℝ) :
    |(∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s) - ∫ s in Set.Iic u, gaussianPDFReal 0 v s|
      ≤ δ * ∫ s in Set.Ioi u, gaussianPDFReal 0 v s := by
  have hi := auxSamp_q_D_int (v := v) hW hWb hδ2
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := u) hi.integrableOn hi.integrableOn
  rw [hW0] at hsplit
  rw [auxSamp_q_D_eq hW hWb hδ2, show (∫ s in Set.Iic u, (W s - 1) * gaussianPDFReal 0 v s) =
    -∫ s in Set.Ioi u, (W s - 1) * gaussianPDFReal 0 v s by linarith, abs_neg]
  exact auxSamp_q_D_le hWb _

private theorem auxSamp_q_incr {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) {x y : ℝ} (hxy : x ≤ y) :
    (∫ s in Set.Iic y, gaussianPDFReal 0 v s) - ∫ s in Set.Iic x, gaussianPDFReal 0 v s ≤
      2 * ((∫ s in Set.Iic y, W s * gaussianPDFReal 0 v s) -
        ∫ s in Set.Iic x, W s * gaussianPDFReal 0 v s) := by
  have hρ := integrable_gaussianPDFReal 0 v
  have hWi := auxSamp_q_W_int (v := v) hW hWb hδ2
  have hf : Integrable fun s => W s * gaussianPDFReal 0 v s - 2⁻¹ * gaussianPDFReal 0 v s :=
    hWi.sub (hρ.const_mul _)
  have hmono := auxSamp_q_Iic_mono hf (fun s => by
    have := auxSamp_q_W_bounds hWb hδ2 s
    have := gaussianPDFReal_nonneg 0 v s
    nlinarith) hxy
  rw [integral_sub hWi.integrableOn (hρ.const_mul _).integrableOn,
    integral_sub hWi.integrableOn (hρ.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul] at hmono
  linarith

private theorem auxSamp_q_W_strictMono {v : ℝ≥0} (hv : v ≠ 0) {W : ℝ → ℝ} {δ : ℝ}
    (hW : Measurable W) (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    StrictMono fun u => ∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s := by
  intro a b hab
  have h1 := auxSamp_q_Phi_strictMono hv hab
  have h2 := auxSamp_q_incr (v := v) hW hWb hδ2 hab.le
  simp only at h1 ⊢
  linarith

private theorem auxSamp_q_W_surj {v : ℝ≥0} (hv : v ≠ 0) {W : ℝ → ℝ} {δ : ℝ}
    (hW : Measurable W) (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hW0 : ∫ s, (W s - 1) * gaussianPDFReal 0 v s = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ y, ∫ s in Set.Iic y, W s * gaussianPDFReal 0 v s = c := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ := gaussianReal 0 v)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 2 / 3 * c by linarith))).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ := gaussianReal 0 v)).eventually
    (lt_mem_nhds (show 1 - 2 / 3 * (1 - c) < (1 : ℝ) by linarith))).exists
  rw [← auxSamp_q_Phi_eq_cdf hv] at ha hb
  have ha' := abs_le.1 (auxSamp_q_left (v := v) hW hWb hδ2 a)
  have hb' := abs_le.1 (auxSamp_q_right (v := v) hW hWb hδ2 hW0 b)
  have hΦa := auxSamp_q_Phi_pos hv a
  have hGb := auxSamp_q_G_pos hv b
  have hsum := auxSamp_q_Iic_add_Ioi hv b
  have hA : ∫ s in Set.Iic a, W s * gaussianPDFReal 0 v s ≤ c := by nlinarith
  have hB : c ≤ ∫ s in Set.Iic b, W s * gaussianPDFReal 0 v s := by nlinarith
  obtain ⟨y, hy⟩ := intermediate_value_univ a b
    (auxSamp_q_cont (auxSamp_q_W_int (v := v) hW hWb hδ2)) ⟨hA, hB⟩
  exact ⟨y, hy⟩

/-- The root transport lies below `c` exactly when the Gaussian distribution function at `x`
is at most the distribution function of `W ρ` at `c`. -/
private theorem auxSamp_q_le_iff {M : ℝ} (hM : 0 < M) {W : ℝ → ℝ} {δ : ℝ}
    (hW : Measurable W) (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hW0 : ∫ s, (W s - 1) * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0) (x c : ℝ) :
    rootTransport M W x ≤ c ↔ ∫ s in Set.Iic x, gaussianPDFReal 0 (Real.toNNReal M⁻¹) s ≤
      ∫ s in Set.Iic c, W s * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact inv_pos.2 hM
  set v := Real.toNNReal M⁻¹
  have hc0 := auxSamp_q_Phi_pos hv x
  have hc1 : ∫ s in Set.Iic x, gaussianPDFReal 0 v s < 1 := by
    linarith [auxSamp_q_G_pos hv x, auxSamp_q_Iic_add_Ioi hv x]
  obtain ⟨y, hy⟩ := auxSamp_q_W_surj hv hW hWb hδ2 hW0 hc0 hc1
  have hset : {u : ℝ | ∫ s in Set.Iic x, gaussianPDFReal 0 v s ≤
      ∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s} = Set.Ici y := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [← hy]
    exact (auxSamp_q_W_strictMono hv hW hWb hδ2).le_iff_le
  have hT : rootTransport M W x = y := by
    unfold rootTransport
    rw [hset, csInf_Ici]
  rw [hT, ← hy]
  exact (auxSamp_q_W_strictMono hv hW hWb hδ2).le_iff_le.symm

end Quantile

/-! ### The root transport on the cell coordinates, §39.1.2 -/

section Transport

variable {κ : Type*}

/-- The cell coordinates with non-root coordinates `w` and root coordinate `s`, for `p = (w, s)`. -/
def aux_join (p : (κ → ℝ) × ℝ) : Option κ → ℝ := fun i => Option.elim i p.2 p.1

/-- The root of every cell coordinate vector `x` is moved by the increasing transport of
`N(0, M⁻¹)` to the density `W ρ` on the root line through `x` (§39.1.2). -/
def aux_T [DecidableEq κ] (M : ℝ) (W : (Option κ → ℝ) → ℝ) (x : Option κ → ℝ) :
    Option κ → ℝ :=
  Function.update x none (rootTransport M (fun s => W (Function.update x none s)) (x none))

private theorem auxSamp_join_meas : Measurable (aux_join (κ := κ)) := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | none => exact measurable_snd
  | some j => exact (measurable_pi_apply j).comp measurable_fst

private theorem auxSamp_update_join [DecidableEq κ] (w : κ → ℝ) (s s' : ℝ) :
    Function.update (aux_join (w, s)) none s' = aux_join (w, s') := by
  funext i
  cases i with
  | none => simp [aux_join]
  | some j => simp [aux_join]

/-- The product of a law on the non-root coordinates and a law on the root is the product law
on the cell coordinates. -/
private theorem auxSamp_pi_join [Fintype κ] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((Measure.pi fun _ : κ => μ).prod μ).map aux_join = Measure.pi fun _ : Option κ => μ := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  rw [Measure.map_apply auxSamp_join_meas (MeasurableSet.univ_pi hA)]
  have : aux_join ⁻¹' Set.univ.pi A = (Set.univ.pi fun i => A (some i)) ×ˢ A none := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h; exact ⟨fun i => h (some i), h none⟩
    · rintro ⟨h1, h2⟩ i
      cases i with
      | none => exact h2
      | some j => exact h1 j
  rw [this, Measure.prod_prod, Measure.pi_pi, Fintype.prod_option, mul_comm]

/-- An integral over the product law of the cell coordinates, as an iterated integral over the
non-root coordinates and the root. -/
private theorem auxSamp_int_join [Fintype κ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : (Option κ → ℝ) → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂(Measure.pi fun _ : Option κ => μ) =
      ∫ w, ∫ s, f (aux_join (w, s)) ∂μ ∂(Measure.pi fun _ : κ => μ) := by
  rw [← auxSamp_pi_join, integral_map auxSamp_join_meas.aemeasurable hf.aestronglyMeasurable,
    integral_prod]
  exact auxSamp_int_of_bdd (hf.comp auxSamp_join_meas) B fun p => hB _

variable [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
/-- The value `W` stays within `δ` of `1` at every point once it does on every root line. -/
private theorem auxSamp_W_pt {W : (Option κ → ℝ) → ℝ} {δ : ℝ}
    (hWb : ∀ y s, |W (Function.update y none s) - 1| ≤ δ) (y : Option κ → ℝ) : |W y - 1| ≤ δ := by
  have := hWb y (y none)
  rwa [Function.update_eq_self] at this

omit [Fintype κ] in
/-- The root transport is a measurable map of the cell coordinates. -/
private theorem auxSamp_T_meas [Finite κ] {M δ : ℝ} (hM : 0 < M) (hδ2 : δ ≤ 1 / 2)
    {W : (Option κ → ℝ) → ℝ} (hWc : Continuous W)
    (hWb : ∀ y s, |W (Function.update y none s) - 1| ≤ δ)
    (hW0 : ∀ y, ∫ s, (W (Function.update y none s) - 1) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0) :
    Measurable (aux_T M W) := by
  have := Fintype.ofFinite κ
  set ρ := gaussianPDFReal 0 (Real.toNNReal M⁻¹)
  have hupd : ∀ y : Option κ → ℝ, Continuous fun s : ℝ => Function.update y none s :=
    fun y => continuous_const.update none continuous_id
  have hWl : ∀ y : Option κ → ℝ, Measurable fun s => W (Function.update y none s) :=
    fun y => (hWc.comp (hupd y)).measurable
  have hR : Measurable fun x : Option κ → ℝ =>
      rootTransport M (fun s => W (Function.update x none s)) (x none) := by
    refine measurable_of_Iic fun c => ?_
    have hset : (fun x : Option κ → ℝ =>
        rootTransport M (fun s => W (Function.update x none s)) (x none)) ⁻¹' Set.Iic c =
        {x | ∫ s in Set.Iic (x none), ρ s ≤
          ∫ s in Set.Iic c, W (Function.update x none s) * ρ s} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      exact auxSamp_q_le_iff hM (hWl x) (hWb x) hδ2 (hW0 x) (x none) c
    rw [hset]
    refine (isClosed_le ((auxSamp_q_cont (integrable_gaussianPDFReal 0 _)).comp
      (continuous_apply none)) ?_).measurableSet
    refine continuous_of_dominated (bound := fun s => 3 / 2 * ρ s) (fun x => ?_)
      (fun x => ae_of_all _ fun s => ?_)
      ((integrable_gaussianPDFReal 0 _).const_mul _).integrableOn
      (ae_of_all _ fun s => ?_)
    · exact ((hWc.comp (hupd x)).measurable.mul
        (measurable_gaussianPDFReal 0 _)).aestronglyMeasurable
    · have h1 := auxSamp_W_pt hWb (Function.update x none s)
      have h2 := gaussianPDFReal_nonneg 0 (Real.toNNReal M⁻¹) s
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
      refine mul_le_mul_of_nonneg_right ?_ h2
      rw [abs_le] at h1 ⊢
      constructor <;> linarith
    · exact (hWc.comp (continuous_id.update none continuous_const)).mul continuous_const
  refine Measurable.of_eval fun i => ?_
  cases i with
  | none => simpa [aux_T] using hR
  | some j => simpa [aux_T] using measurable_pi_apply (some j)

/-- Root transport on the cell coordinates: the image of `Π N(0, M⁻¹)` under `aux_T` has
density `W` with respect to `Π N(0, M⁻¹)`. -/
private theorem auxSamp_transport {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2)
    {W : (Option κ → ℝ) → ℝ} (hWc : Continuous W)
    (hWb : ∀ y s, |W (Function.update y none s) - 1| ≤ δ)
    (hW0 : ∀ y, ∫ s, (W (Function.update y none s) - 1) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0)
    {H : (Option κ → ℝ) → ℝ} (hH : Measurable H) (B : ℝ) (hB : ∀ x, |H x| ≤ B) :
    ∫ x, H (aux_T M W x) ∂(Measure.pi fun _ => gaussianReal 0 (Real.toNNReal M⁻¹)) =
      ∫ x, H x * W x ∂(Measure.pi fun _ => gaussianReal 0 (Real.toNNReal M⁻¹)) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact inv_pos.2 hM
  set ρ := gaussianPDFReal 0 (Real.toNNReal M⁻¹)
  have hTm := auxSamp_T_meas hM hδ2 hWc hWb hW0
  have hWbd : ∀ y, |W y| ≤ 3 / 2 := fun y => by
    have := abs_le.1 (auxSamp_W_pt hWb y)
    rw [abs_le]; constructor <;> linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [auxSamp_int_join (f := fun x => H (aux_T M W x)) _ (hH.comp hTm) B fun x => hB _,
    auxSamp_int_join (f := fun x => H x * W x) _ (hH.mul hWc.measurable) (B * (3 / 2)) fun x => by
      rw [abs_mul]; exact mul_le_mul (hB _) (hWbd _) (abs_nonneg _) hB0]
  congr 1
  funext w
  set Wl : ℝ → ℝ := fun s => W (aux_join (w, s))
  have hWlm : Measurable Wl := hWc.measurable.comp (auxSamp_join_meas.comp measurable_prodMk_left)
  have hWlb : ∀ s, |Wl s - 1| ≤ δ := fun s => by
    have := hWb (aux_join (w, 0)) s
    rwa [auxSamp_update_join] at this
  have hWl0 : ∫ s, (Wl s - 1) * ρ s = 0 := by
    have := hW0 (aux_join (w, 0))
    simp only [auxSamp_update_join] at this
    exact this
  have hTj : ∀ s, aux_T M W (aux_join (w, s)) =
      aux_join (w, rootTransport M Wl s) := by
    intro s
    unfold aux_T
    simp only [auxSamp_update_join]
    rfl
  obtain ⟨-, hmap⟩ := quantile_transport M δ hM hδ hδ2 Wl hWlm hWlb hWl0
  have hRm : Measurable (rootTransport M Wl) := by
    have : (rootTransport M Wl) = fun s => aux_T M W (aux_join (w, s)) none := by
      funext s; rw [hTj]; rfl
    rw [this]
    exact (measurable_pi_apply none).comp
      (hTm.comp (auxSamp_join_meas.comp measurable_prodMk_left))
  have hHj : Measurable fun s => H (aux_join (w, s)) :=
    hH.comp (auxSamp_join_meas.comp measurable_prodMk_left)
  simp_rw [hTj]
  rw [← integral_map (f := fun s => H (aux_join (w, s))) hRm.aemeasurable
    hHj.aestronglyMeasurable, hmap, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun s => ENNReal.ofReal_lt_top),
    integral_gaussianReal_eq_integral_smul hv]
  congr 1
  funext s
  have h1 : 0 ≤ Wl s * ρ s :=
    mul_nonneg (by linarith [(abs_le.1 (hWlb s)).1]) (gaussianPDFReal_nonneg 0 _ s)
  rw [ENNReal.toReal_ofReal h1, smul_eq_mul, smul_eq_mul]
  ring

end Transport

/-! ### The Gaussian product density -/

/-- The product of `N(0, M⁻¹)` laws has the density `φ_M` with respect to Lebesgue measure. -/
private theorem auxSamp_pi_gauss {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) :
    Measure.pi (fun _ : ι => gaussianReal 0 (Real.toNNReal M⁻¹)) =
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  set v := Real.toNNReal M⁻¹
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 v) (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 v)) :=
    fun i => (integrable_gaussianPDFReal 0 v).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 v) x :=
    fun i x => Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 v y) x
  simp only [gaussDens]
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply 0 hv, ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx, gaussianPDF]
  · simp [Set.indicator_of_notMem hx]

/-- `φ_M` is nonnegative. -/
private theorem auxSamp_gaussDens_nonneg {ι : Type*} [Fintype ι] (M : ℝ) (y : ι → ℝ) :
    0 ≤ gaussDens M y :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg 0 _ _

/-- An integral against `Π N(0, M⁻¹)` is the Lebesgue integral against `φ_M`. -/
private theorem auxSamp_int_gauss {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M)
    (f : (ι → ℝ) → ℝ) :
    ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal M⁻¹)) =
      ∫ y, f y * gaussDens M y := by
  have hφm : Measurable (gaussDens (ι := ι) M) :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 _).comp (measurable_pi_apply i)
  rw [auxSamp_pi_gauss hM, integral_withDensity_eq_integral_toReal_smul hφm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext y
  rw [ENNReal.toReal_ofReal (auxSamp_gaussDens_nonneg M y), smul_eq_mul, mul_comm]

/-- An indicator with values `0` and `1` is bounded by `1`. -/
private theorem auxSamp_ind_abs {X : Type*} (S : Set X) (x : X) :
    |S.indicator (1 : X → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem h]; simp

/-- `φ_M` is integrable. -/
private theorem auxSamp_gaussDens_int {ι : Type*} [Fintype ι] (M : ℝ) :
    Integrable (gaussDens (ι := ι) M) :=
  show Integrable _ (volume : Measure (ι → ℝ)) from
    Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _

/-- `φ_M` is measurable. -/
private theorem auxSamp_gaussDens_meas {ι : Type*} [Fintype ι] (M : ℝ) :
    Measurable (gaussDens (ι := ι) M) :=
  Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 _).comp (measurable_pi_apply i)

/-- `∫ φ_M = 1`. -/
private theorem auxSamp_gaussDens_one {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) :
    ∫ y, gaussDens (ι := ι) M y = 1 := by
  have h := auxSamp_int_gauss (ι := ι) hM fun _ => (1 : ℝ)
  simpa using h.symm

/-- A bounded measurable function times `φ_M` is integrable. -/
private theorem auxSamp_int_bdd_gauss {ι : Type*} [Fintype ι] (M : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    Integrable fun y => f y * gaussDens M y :=
  (auxSamp_gaussDens_int M).bdd_mul (c := C) hf.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC y)

/-- The uniform law on `[-1/2, 1/2]` is a probability measure. -/
private theorem auxSamp_unif_prob : IsProbabilityMeasure (unifLaw (1 / 2)) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> norm_num

/-- A coin `u` uniform on `[-1/2, 1/2]` satisfies `u + 1/2 < q` with probability `q`. -/
private theorem auxSamp_coin {ι : Type*} [Fintype ι] (j : ι) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (α β : ℝ) :
    ∫ u, (if u j + 1 / 2 < q then α else β) ∂(Measure.pi fun _ : ι => unifLaw (1 / 2)) =
      q * α + (1 - q) * β := by
  have := auxSamp_unif_prob
  have hf : Measurable fun x : ℝ => if x + 1 / 2 < q then α else β :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
      measurable_const
  rw [integral_comp_eval (μ := fun _ : ι => unifLaw (1 / 2)) (i := j)
    (f := fun x : ℝ => if x + 1 / 2 < q then α else β) hf.aestronglyMeasurable]
  have heq : (fun x : ℝ => if x + 1 / 2 < q then α else β) =
      fun x => β + (α - β) * (Set.Iio (q - 1 / 2)).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases hx : x + 1 / 2 < q
    · rw [ite_eq_left hx, Set.indicator_of_mem (show x ∈ Set.Iio (q - 1 / 2) by
        simp only [Set.mem_Iio]; linarith)]
      simp
    · rw [ite_eq_right hx, Set.indicator_of_notMem (show x ∉ Set.Iio (q - 1 / 2) by
        simp only [Set.mem_Iio]; linarith)]
      simp
  have hU : (unifLaw (1 / 2)).real (Set.Iio (q - 1 / 2)) = q := by
    rw [measureReal_def, unifLaw, cond_apply measurableSet_Icc, Real.volume_Icc]
    have : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∩ Set.Iio (q - 1 / 2) =
        Set.Ico (-(1 / 2)) (q - 1 / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
    rw [this, Real.volume_Ico]
    norm_num
    exact hq0
  have hI : ∫ x, (Set.Iio (q - 1 / 2)).indicator (fun _ => (1 : ℝ)) x ∂unifLaw (1 / 2) = q := by
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one, hU]
  rw [heq, integral_add (integrable_const _)
    (((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul _), integral_const,
    integral_const_mul, hI]
  simp only [probReal_univ, smul_eq_mul]
  ring

/-- Scaling the native variables of variance `M⁻¹ - r` by `a⁻¹`, `a² = 1 - M r`, gives
`N(0, M⁻¹)` coordinates. -/
private theorem auxSamp_scale {ι : Type*} [Fintype ι] {M r a : ℝ} (hM : 0 < M) (ha : 0 < a)
    (ha2 : a ^ 2 = 1 - M * r) :
    (Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).map (fun v s => v s / a) =
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal M⁻¹) := by
  rw [Measure.pi_map_pi (f := fun _ (x : ℝ) => x / a) (fun _ => by fun_prop)]
  congr 1
  funext _
  have h1 : (fun x : ℝ => x / a) = fun x => a⁻¹ * x := by funext x; ring
  rw [h1, gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal']
  have hr : M⁻¹ - r = a ^ 2 * M⁻¹ := by rw [ha2]; field_simp
  rw [hr, max_eq_left (by positivity), max_eq_left (by positivity)]
  field_simp

/-- The Mehler semigroup of a measurable function is measurable. -/
private theorem auxSamp_Pt_meas {ι : Type*} [Fintype ι] (M t : ℝ) {h : (ι → ℝ) → ℝ}
    (hh : Measurable h) : Measurable (ouSemigroup M t h) := by
  unfold ouSemigroup
  have : StronglyMeasurable (Function.uncurry fun (y z : ι → ℝ) => h (Real.exp (-t) • y + z)) :=
    (hh.comp (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right (ν := Measure.pi fun _ : ι =>
    gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * t))) / M)))).measurable

/-! ### One cell, §39.1.2 -/

/-- `W = 1 + g₁ - g_c` of §39.1.2. -/
def aux_W {ι : Type*} (g₁ gc : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := 1 + g₁ y - gc y

/-- The marking probability `(g₁)₊ / W` of §39.1.2. -/
def aux_Q {ι : Type*} (g₁ gc : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  max (g₁ y) 0 / aux_W g₁ gc y

/-- One cell of §39.1.2: from the native variables `v`, the coins `u` and the increment `z` on
the cell coordinates, the mark (coin at the root below the marking probability at `T(v/a)`) and
the corrected cell potential `a T(v/a) + z`, with the status `(1, 0)` when marked and `(0, 0)`
when not. -/
def aux_cell {κ : Type*} [DecidableEq κ] (M a : ℝ) (g₁ gc : (Option κ → ℝ) → ℝ)
    (p : ((Option κ → ℝ) × (Option κ → ℝ)) × (Option κ → ℝ)) :
    (Bool × (Option κ → ℝ)) × (ℝ × ℝ) :=
  if p.1.2 none + 1 / 2 < aux_Q g₁ gc (aux_T M (aux_W g₁ gc) fun s => p.1.1 s / a) then
    ((true, a • aux_T M (aux_W g₁ gc) (fun s => p.1.1 s / a) + p.2), (1, 0))
  else ((false, a • aux_T M (aux_W g₁ gc) (fun s => p.1.1 s / a) + p.2), (0, 0))

/-- The exposed law of one cell at time zero with its status, written with the ratios
`F₁ = p f/φ_M` on the marked branch and `1 - F_c = (φ_M - p f_c)/φ_M` on the unmarked branch
((37.8) of Lemma 24). -/
def aux_target {ι : Type*} [Fintype ι] (M : ℝ) (F₁ Fc : (ι → ℝ) → ℝ) :
    Measure ((Bool × (ι → ℝ)) × (ℝ × ℝ)) :=
  (volume.withDensity fun y => ENNReal.ofReal (F₁ y * gaussDens M y)).map
      (fun y => ((true, y), ((1 : ℝ), (0 : ℝ)))) +
    (volume.withDensity fun y => ENNReal.ofReal ((1 - Fc y) * gaussDens M y)).map
      (fun y => ((false, y), ((0 : ℝ), (0 : ℝ))))

/-! ### The generator `𝓛` on smooth functions, §39.1.2 -/

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A directional derivative of a smooth function is smooth. -/
private theorem auxSamp_pd_smooth {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (v : ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ G z v) :=
  (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- `𝓛 G = Σ_j (M⁻¹ ∂_j ∂_j G - y_j ∂_j G)` for smooth `G`. -/
private theorem auxSamp_gen_eq_pd (M : ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ouGen M G = fun y => ∑ j, (M⁻¹ * fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) y
      (Pi.single j 1) - y j * fderiv ℝ G y (Pi.single j 1)) := by
  funext y
  unfold ouGen
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  have hd : DifferentiableAt ℝ (fderiv ℝ G) y :=
    ((hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) y
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- `𝓛` keeps smoothness. -/
private theorem auxSamp_gen_smooth (M : ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (ouGen M G) := by
  rw [auxSamp_gen_eq_pd M hG]
  refine ContDiff.sum fun j _ => ?_
  exact (contDiff_const.mul (auxSamp_pd_smooth (auxSamp_pd_smooth hG _) _)).sub
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).contDiff).mul
      (auxSamp_pd_smooth hG _))

/-- The powers of `𝓛` keep smoothness. -/
private theorem auxSamp_iter_smooth (M : ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) ((ouGen M)^[j] G) := by
  induction j with
  | zero => simpa using hG
  | succ j ih => rw [Function.iterate_succ_apply']; exact auxSamp_gen_smooth M ih

/-- `𝓛 (F - G) = 𝓛 F - 𝓛 G` for smooth `F, G`. -/
private theorem auxSamp_gen_sub (M : ℝ) {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) : ouGen M (F - G) = ouGen M F - ouGen M G := by
  funext y
  simp only [ouGen, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_sub_apply (hF.of_le (by simp)).contDiffAt (hG.of_le (by simp)).contDiffAt,
    fderiv_sub ((hF.differentiable (by simp)) y) ((hG.differentiable (by simp)) y)]
  simp only [sub_apply]
  ring

/-- `𝓛^j (F - G) = 𝓛^j F - 𝓛^j G` for smooth `F, G`. -/
private theorem auxSamp_iter_sub (M : ℝ) {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (j : ℕ) :
    (ouGen M)^[j] (F - G) = (ouGen M)^[j] F - (ouGen M)^[j] G := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, auxSamp_gen_sub M (auxSamp_iter_smooth M hF j) (auxSamp_iter_smooth M hG j)]

/-- The truncated reverse series is linear: `S(F) - S(G) = S(F - G)`. -/
private theorem auxSamp_rev_sub (M t : ℝ) (J : ℕ) {F G : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (y : ι → ℝ) :
    revSeries M t J F y - revSeries M t J G y = revSeries M t J (F - G) y := by
  simp only [revSeries, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [auxSamp_iter_sub M hF hG j, Pi.sub_apply]
  ring

/-- The truncated reverse series of a smooth function is continuous. -/
private theorem auxSamp_rev_cont (M t : ℝ) (J : ℕ) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : Continuous (revSeries M t J F) := by
  unfold revSeries
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (auxSamp_iter_smooth M hF j).continuous

end Gen

/-- `P_t` is linear on bounded measurable functions: `P_t (f - h) = P_t f - P_t h`. -/
private theorem auxSamp_Pt_sub {ι : Type*} [Fintype ι] (M t : ℝ) {f h : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hh : Measurable h) (Bf Bh : ℝ) (hfb : ∀ y, |f y| ≤ Bf)
    (hhb : ∀ y, |h y| ≤ Bh) (y : ι → ℝ) :
    ouSemigroup M t (fun x => f x - h x) y = ouSemigroup M t f y - ouSemigroup M t h y := by
  unfold ouSemigroup
  have hm : Measurable fun z : ι → ℝ => Real.exp (-t) • y + z := by fun_prop
  exact integral_sub (auxSamp_int_of_bdd (hf.comp hm) Bf fun z => hfb _)
    (auxSamp_int_of_bdd (hh.comp hm) Bh fun z => hhb _)

/-- `P_t` fixes constants. -/
private theorem auxSamp_Pt_const {ι : Type*} [Fintype ι] (M t c : ℝ) (y : ι → ℝ) :
    ouSemigroup M t (fun _ => c) y = c := by
  unfold ouSemigroup
  simp

/-- `|g₊ - g| ≤ η₂` when the negative values of `g` are at most `η₂` in size. -/
private theorem auxSamp_negpart {g : ℝ} {η₂ : ℝ} (hη₂ : 0 ≤ η₂) (h2 : g < 0 → |g| ≤ η₂) :
    |max g 0 - g| ≤ η₂ := by
  rcases lt_or_ge g 0 with hx | hx
  · rw [max_eq_right hx.le, zero_sub, abs_neg]; exact h2 hx
  · rw [max_eq_left hx, sub_self, abs_zero]; exact hη₂

/-- The positive part: if `P_t g` is within `η₁` of `F` and the negative values of `g` are
at most `η₂` in size, then `P_t g₊` is within `η₁ + η₂` of `F`. -/
private theorem auxSamp_Pt_pos {ι : Type*} [Fintype ι] {M t η₁ η₂ : ℝ} (hM : 0 < M)
    (ht : 0 ≤ t) (hη₂ : 0 ≤ η₂) {g F : (ι → ℝ) → ℝ} (hg : Measurable g) (hgb : ∀ y, |g y| ≤ 1)
    (h1 : ∀ y, |ouSemigroup M t g y - F y| ≤ η₁) (h2 : ∀ y, g y < 0 → |g y| ≤ η₂)
    (y : ι → ℝ) :
    |ouSemigroup M t (fun x => max (g x) 0) y - F y| ≤ η₁ + η₂ := by
  classical
  have hpm : Measurable fun x => max (g x) 0 := hg.max measurable_const
  have hpb : ∀ x, |max (g x) 0| ≤ 1 := fun x => by
    have := abs_le.1 (hgb x)
    rw [abs_le]; constructor
    · linarith [le_max_right (g x) 0]
    · exact max_le this.2 (by norm_num)
  have hlin := auxSamp_Pt_sub M t hpm hg 1 1 hpb hgb y
  have hc := ou_contract M t η₂ hM ht (fun x => max (g x) 0 - g x)
    (fun x => auxSamp_negpart hη₂ (h2 x)) y
  rw [hlin] at hc
  calc _ = |(ouSemigroup M t g y - F y) +
        (ouSemigroup M t (fun x => max (g x) 0) y - ouSemigroup M t g y)| := by ring_nf
    _ ≤ η₁ + η₂ := (abs_add_le _ _).trans (add_le_add (h1 y) hc)

/-- The unmarked branch: `P_t (W - g₁₊) = 1 - P_t g_c - P_t (g₁₊ - g₁)` is within `η₁ + η₂`
of `1 - F_c`. -/
private theorem auxSamp_Pt_neg {ι : Type*} [Fintype ι] {M t η₁ η₂ : ℝ} (hM : 0 < M)
    (ht : 0 ≤ t) (hη₂ : 0 ≤ η₂) {g₁ gc Fc : (ι → ℝ) → ℝ} (hg₁ : Measurable g₁)
    (hgc : Measurable gc) (hgcb : ∀ y, |gc y| ≤ 1)
    (h1 : ∀ y, |ouSemigroup M t gc y - Fc y| ≤ η₁) (h2 : ∀ y, g₁ y < 0 → |g₁ y| ≤ η₂)
    (y : ι → ℝ) :
    |ouSemigroup M t (fun x => aux_W g₁ gc x - max (g₁ x) 0) y - (1 - Fc y)| ≤ η₁ + η₂ := by
  classical
  have hnm : Measurable fun x => max (g₁ x) 0 - g₁ x := (hg₁.max measurable_const).sub hg₁
  have hnb : ∀ x, |max (g₁ x) 0 - g₁ x| ≤ η₂ := fun x => auxSamp_negpart hη₂ (h2 x)
  have hcb : ∀ x, |1 - gc x| ≤ 2 := fun x => by
    have := abs_le.1 (hgcb x); rw [abs_le]; constructor <;> linarith
  have heq : (fun x => aux_W g₁ gc x - max (g₁ x) 0) =
      fun x => (1 - gc x) - (max (g₁ x) 0 - g₁ x) := by
    funext x; simp only [aux_W]; ring
  rw [heq, auxSamp_Pt_sub M t (f := fun x => 1 - gc x) (h := fun x => max (g₁ x) 0 - g₁ x)
      (measurable_const.sub hgc) hnm 2 η₂ hcb hnb,
    auxSamp_Pt_sub M t (f := fun _ => (1 : ℝ)) (h := gc) measurable_const hgc 1 1
      (fun _ => by simp) hgcb,
    auxSamp_Pt_const]
  have hc := ou_contract M t η₂ hM ht _ hnb y
  calc _ = |-(ouSemigroup M t gc y - Fc y) -
        ouSemigroup M t (fun x => max (g₁ x) 0 - g₁ x) y| := by ring_nf
    _ ≤ η₁ + η₂ := (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add (h1 y) hc)

/-- The cell law with status `(1, 0)` on the marked branch, written with the ratios `F₁` and
`F_c` of the marked and completed densities ((37.8) of Lemma 24). -/
private theorem auxSamp_target_eq {L : ℕ} {M p : ℝ} (hM : 0 < M) {f fc F₁ Fc : CellCoord L → ℝ}
    (h1 : ∀ᵐ y, F₁ y = p * f y / gaussDens M y) (hc : ∀ᵐ y, Fc y = p * fc y / gaussDens M y) :
    cellStateLaw (cellLaw M p f fc) (Measure.dirac (1, 0)) = aux_target M F₁ Fc := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact inv_pos.2 hM
  have hφ : ∀ y : CellCoord L, 0 < gaussDens M y := fun y =>
    Finset.prod_pos fun i _ => gaussianPDFReal_pos 0 _ _ hv
  have hT : MeasurableSet {q : Bool × CellCoord L | q.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hF : MeasurableSet {q : Bool × CellCoord L | q.1 = false} :=
    measurable_fst (measurableSet_singleton false)
  have hd1 : (volume.withDensity fun y => ENNReal.ofReal (p * f y)) =
      volume.withDensity fun y => ENNReal.ofReal (F₁ y * gaussDens M y) := by
    refine withDensity_congr_ae (h1.mono fun y hy => ?_)
    change ENNReal.ofReal (p * f y) = ENNReal.ofReal (F₁ y * gaussDens M y)
    rw [hy, div_mul_cancel₀ _ (hφ y).ne']
  have hd2 : (volume.withDensity fun y => ENNReal.ofReal (gaussDens M y - p * fc y)) =
      volume.withDensity fun y => ENNReal.ofReal ((1 - Fc y) * gaussDens M y) := by
    refine withDensity_congr_ae (hc.mono fun y hy => ?_)
    change ENNReal.ofReal (gaussDens M y - p * fc y) =
      ENNReal.ofReal ((1 - Fc y) * gaussDens M y)
    rw [hy, sub_mul, one_mul, div_mul_cancel₀ _ (hφ y).ne']
  unfold cellStateLaw cellLaw aux_target
  rw [Measure.restrict_add, Measure.restrict_add, Measure.dirac_prod, Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left hT, Measure.restrict_map measurable_prodMk_left hT,
    Measure.restrict_map measurable_prodMk_left hF, Measure.restrict_map measurable_prodMk_left hF]
  have e1 : (Prod.mk true ⁻¹' {q : Bool × CellCoord L | q.1 = true}) = Set.univ := by
    ext; simp
  have e2 : (Prod.mk false ⁻¹' {q : Bool × CellCoord L | q.1 = true}) = ∅ := by
    ext; simp
  have e3 : (Prod.mk true ⁻¹' {q : Bool × CellCoord L | q.1 = false}) = ∅ := by
    ext; simp
  have e4 : (Prod.mk false ⁻¹' {q : Bool × CellCoord L | q.1 = false}) = Set.univ := by
    ext; simp
  rw [e1, e2, e3, e4, Measure.restrict_univ, Measure.restrict_univ, Measure.restrict_empty,
    Measure.restrict_empty, Measure.map_zero, Measure.map_zero, add_zero, zero_add,
    Measure.prod_dirac, Measure.prod_dirac, Measure.map_map (by fun_prop) measurable_prodMk_left,
    Measure.map_map (by fun_prop) measurable_prodMk_left, hd1, hd2]
  rfl

/-- One sampled cell is a measurable function of its inputs. -/
private theorem auxSamp_cell_meas {κ : Type*} [DecidableEq κ] (M a : ℝ)
    {g₁ gc : (Option κ → ℝ) → ℝ} (hTm : Measurable (aux_T M (aux_W g₁ gc)))
    (hqm : Measurable (aux_Q g₁ gc)) : Measurable (aux_cell M a g₁ gc) := by
  have hx' : Measurable fun p : ((Option κ → ℝ) × (Option κ → ℝ)) × (Option κ → ℝ) =>
      aux_T M (aux_W g₁ gc) (fun s => p.1.1 s / a) := hTm.comp (by fun_prop)
  unfold aux_cell
  refine Measurable.ite (measurableSet_lt (by fun_prop) (hqm.comp hx')) ?_ ?_
  · exact (measurable_const.prodMk ((hx'.const_smul a).add (by fun_prop))).prodMk
      measurable_const
  · exact (measurable_const.prodMk ((hx'.const_smul a).add (by fun_prop))).prodMk
      measurable_const

section Cell

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The law of one sampled cell: the integrals of the two branch indicators against the
Mehler-smoothed ratios `P_t (g₁)₊` and `P_t (W - (g₁)₊)`, by root transport, the coin and
reversibility (§39.1.2). -/
private theorem auxSamp_cell_lhs {M r δ : ℝ} (hM : 0 < M) (hr : 0 < r) (hMr : M * r ≤ 1 / 2)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {g₁ gc : (Option κ → ℝ) → ℝ}
    (hg₁ : Continuous g₁) (hgc : Continuous gc) (hg₁b : ∀ y, |g₁ y| ≤ 1 / 4)
    (hgcb : ∀ y, |gc y| ≤ 1 / 4)
    (hWb : ∀ y s, |aux_W g₁ gc (Function.update y none s) - 1| ≤ δ)
    (hW0 : ∀ y, ∫ s, (aux_W g₁ gc (Function.update y none s) - 1) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0)
    {A : Set ((Bool × (Option κ → ℝ)) × (ℝ × ℝ))} (hA : MeasurableSet A) :
    ((((Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod
        (Measure.pi fun _ => unifLaw (1 / 2))).prod
      (Measure.pi fun _ => gaussianReal 0 (Real.toNNReal r))).map
        (aux_cell M (Real.sqrt (1 - M * r)) g₁ gc)).real A =
      (∫ y, {y | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 y *
          ouSemigroup M (-Real.log (Real.sqrt (1 - M * r))) (fun y => max (g₁ y) 0) y *
          gaussDens M y) +
        ∫ y, {y | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 y *
          ouSemigroup M (-Real.log (Real.sqrt (1 - M * r)))
            (fun y => aux_W g₁ gc y - max (g₁ y) 0) y * gaussDens M y := by
  have := auxSamp_unif_prob
  have h1Mr : 0 < 1 - M * r := by linarith
  set a := Real.sqrt (1 - M * r) with ha_def
  have ha : 0 < a := Real.sqrt_pos.2 h1Mr
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [mul_pos hM hr])
  have ha2 : a ^ 2 = 1 - M * r := Real.sq_sqrt h1Mr.le
  set t := -Real.log a with ht_def
  have ht0 : 0 ≤ t := by rw [ht_def, neg_nonneg]; exact Real.log_nonpos ha.le ha1
  have hexp : Real.exp (-t) = a := by rw [ht_def, neg_neg, Real.exp_log ha]
  have hvar : (1 - Real.exp (-(2 * t))) / M = r := by
    have : Real.exp (-(2 * t)) = a ^ 2 := by
      rw [show -(2 * t) = -t + -t by ring, Real.exp_add, hexp, sq]
    rw [this, ha2]; field_simp; ring
  set PZ := Measure.pi fun _ : Option κ => gaussianReal 0 (Real.toNNReal r) with hPZ
  set PU := Measure.pi fun _ : Option κ => unifLaw (1 / 2) with hPU
  set Pv := Measure.pi fun _ : Option κ => gaussianReal 0 (Real.toNNReal (M⁻¹ - r)) with hPv
  have hPt : ∀ (h : (Option κ → ℝ) → ℝ) y, ouSemigroup M t h y = ∫ z, h (a • y + z) ∂PZ := by
    intro h y; unfold ouSemigroup; rw [hexp, hvar]
  set W := aux_W g₁ gc with hW_def
  set q := aux_Q g₁ gc with hq_def
  have hWc : Continuous W := (continuous_const.add hg₁).sub hgc
  have hWbd : ∀ y, 1 / 2 ≤ W y ∧ W y ≤ 3 / 2 := fun y => by
    have := abs_le.1 (auxSamp_W_pt hWb y)
    constructor <;> linarith
  have hq : ∀ y, 0 ≤ q y ∧ q y ≤ 1 := by
    intro y
    have h1 := abs_le.1 (hg₁b y)
    have h2 := abs_le.1 (hgcb y)
    have hW : 0 < W y := by linarith [(hWbd y).1]
    refine ⟨div_nonneg (le_max_right _ _) hW.le, (div_le_one hW).2 ?_⟩
    rw [hW_def, aux_W]
    rcases le_total (g₁ y) 0 with hg | hg
    · rw [max_eq_right hg]; linarith
    · rw [max_eq_left hg]; linarith
  have hTm : Measurable (aux_T M W) := auxSamp_T_meas hM hδ2 hWc hWb hW0
  have hqm : Measurable q := (hg₁.measurable.max measurable_const).div hWc.measurable
  have hx' : Measurable fun p : ((Option κ → ℝ) × (Option κ → ℝ)) × (Option κ → ℝ) =>
      aux_T M W (fun s => p.1.1 s / a) := hTm.comp (by fun_prop)
  have hsampm : Measurable (aux_cell M a g₁ gc) := by
    unfold aux_cell
    refine Measurable.ite (measurableSet_lt (by fun_prop) (hqm.comp hx')) ?_ ?_
    · exact (measurable_const.prodMk ((hx'.const_smul a).add (by fun_prop))).prodMk
        measurable_const
    · exact (measurable_const.prodMk ((hx'.const_smul a).add (by fun_prop))).prodMk
        measurable_const
  set GT : (Option κ → ℝ) → ℝ := {y | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 with hGT
  set GF : (Option κ → ℝ) → ℝ := {y | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 with hGF
  have hATm : MeasurableSet {y : Option κ → ℝ | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A} :=
    (by fun_prop : Measurable fun y : Option κ → ℝ => ((true, y), ((1 : ℝ), (0 : ℝ)))) hA
  have hAFm : MeasurableSet {y : Option κ → ℝ | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A} :=
    (by fun_prop : Measurable fun y : Option κ → ℝ => ((false, y), ((0 : ℝ), (0 : ℝ)))) hA
  have hGTm : Measurable GT := measurable_const.indicator hATm
  have hGFm : Measurable GF := measurable_const.indicator hAFm
  have hGTb : ∀ y, |GT y| ≤ 1 := fun y => auxSamp_ind_abs _ y
  have hGFb : ∀ y, |GF y| ≤ 1 := fun y => auxSamp_ind_abs _ y
  set Ind : ((Option κ → ℝ) × (Option κ → ℝ)) × (Option κ → ℝ) → ℝ :=
    (aux_cell M a g₁ gc ⁻¹' A).indicator 1 with hInd
  have hind : ∀ p : ((Option κ → ℝ) × (Option κ → ℝ)) × (Option κ → ℝ),
      Ind p =
        if p.1.2 none + 1 / 2 < q (aux_T M W fun s => p.1.1 s / a) then
          GT (a • aux_T M W (fun s => p.1.1 s / a) + p.2)
        else GF (a • aux_T M W (fun s => p.1.1 s / a) + p.2) := by
    intro p
    rw [hInd]
    by_cases hc : p.1.2 none + 1 / 2 < q (aux_T M W fun s => p.1.1 s / a)
    · have he : aux_cell M a g₁ gc p =
          ((true, a • aux_T M W (fun s => p.1.1 s / a) + p.2), (1, 0)) := by
        unfold aux_cell; exact ite_eq_left_iff.2 fun h => absurd hc h
      rw [ite_eq_left_iff.2 fun h => absurd hc h, hGT]
      have hm' : aux_cell M a g₁ gc p ∈ A ↔ ((true, a • aux_T M W (fun s => p.1.1 s / a) +
          p.2), ((1 : ℝ), (0 : ℝ))) ∈ A := by rw [he]
      by_cases hm : aux_cell M a g₁ gc p ∈ A
      · rw [Set.indicator_of_mem (show p ∈ aux_cell M a g₁ gc ⁻¹' A from hm),
          Set.indicator_of_mem (show _ ∈ {y : Option κ → ℝ | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A}
            from hm'.1 hm)]
        rfl
      · rw [Set.indicator_of_notMem (show p ∉ aux_cell M a g₁ gc ⁻¹' A from hm),
          Set.indicator_of_notMem
            (show _ ∉ {y : Option κ → ℝ | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A}
            from fun h => hm (hm'.2 h))]
    · have he : aux_cell M a g₁ gc p =
          ((false, a • aux_T M W (fun s => p.1.1 s / a) + p.2), (0, 0)) := by
        unfold aux_cell; exact ite_eq_right_iff.2 fun h => absurd h hc
      rw [ite_eq_right_iff.2 fun h => absurd h hc, hGF]
      have hm' : aux_cell M a g₁ gc p ∈ A ↔ ((false, a • aux_T M W (fun s => p.1.1 s / a) +
          p.2), ((0 : ℝ), (0 : ℝ))) ∈ A := by rw [he]
      by_cases hm : aux_cell M a g₁ gc p ∈ A
      · rw [Set.indicator_of_mem (show p ∈ aux_cell M a g₁ gc ⁻¹' A from hm),
          Set.indicator_of_mem (show _ ∈ {y : Option κ → ℝ | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A}
            from hm'.1 hm)]
        rfl
      · rw [Set.indicator_of_notMem (show p ∉ aux_cell M a g₁ gc ⁻¹' A from hm),
          Set.indicator_of_notMem
            (show _ ∉ {y : Option κ → ℝ | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A}
            from fun h => hm (hm'.2 h))]
  set Hf : (Option κ → ℝ) → ℝ := fun x =>
    q x * ouSemigroup M t GT x + (1 - q x) * ouSemigroup M t GF x with hHf
  have hPGT : ∀ x, |ouSemigroup M t GT x| ≤ 1 := ou_contract M t 1 hM ht0 GT hGTb
  have hPGF : ∀ x, |ouSemigroup M t GF x| ≤ 1 := ou_contract M t 1 hM ht0 GF hGFb
  have hHfm : Measurable Hf :=
    (hqm.mul (auxSamp_Pt_meas M t hGTm)).add
      ((measurable_const.sub hqm).mul (auxSamp_Pt_meas M t hGFm))
  have hHfb : ∀ x, |Hf x| ≤ 1 := by
    intro x
    obtain ⟨hq0, hq1⟩ := hq x
    have h1 := abs_le.1 (hPGT x)
    have h2 := abs_le.1 (hPGF x)
    rw [hHf, abs_le]
    constructor <;> nlinarith
  have hstep : ∀ v : Option κ → ℝ,
      ∫ u, ∫ z, Ind ((v, u), z) ∂PZ ∂PU =
        Hf (aux_T M W fun s => v s / a) := by
    intro v
    have hz : ∀ u : Option κ → ℝ,
        ∫ z, Ind ((v, u), z) ∂PZ =
          if u none + 1 / 2 < q (aux_T M W fun s => v s / a) then
            ouSemigroup M t GT (aux_T M W fun s => v s / a)
          else ouSemigroup M t GF (aux_T M W fun s => v s / a) := by
      intro u
      simp only [hind]
      split_ifs <;> rw [hPt]
    simp only [hz]
    exact auxSamp_coin none (hq _).1 (hq _).2 _ _
  have hf : Integrable (Ind)
      ((Pv.prod PU).prod PZ) :=
    auxSamp_int_of_bdd (measurable_const.indicator (hsampm hA)) 1 fun p => auxSamp_ind_abs _ p
  rw [measureReal_def, Measure.map_apply hsampm hA, ← measureReal_def,
    ← integral_indicator_one (hsampm hA), ← hInd, integral_prod _ hf,
    integral_prod _ hf.integral_prod_left]
  simp only [hstep]
  have hmap : ∫ v, Hf (aux_T M W fun s => v s / a) ∂Pv =
      ∫ x, Hf (aux_T M W x) ∂(Pv.map fun v s => v s / a) :=
    (integral_map
      (by fun_prop : Measurable fun (v : Option κ → ℝ) (s : Option κ) => v s / a).aemeasurable
      (hHfm.comp hTm).aestronglyMeasurable).symm
  rw [hmap, auxSamp_scale hM ha ha2, auxSamp_transport hM hδ hδ2 hWc hWb hW0 hHfm 1 hHfb,
    auxSamp_int_gauss hM]
  have hsplit : ∀ x, Hf x * W x * gaussDens M x =
      ouSemigroup M t GT x * max (g₁ x) 0 * gaussDens M x +
        ouSemigroup M t GF x * (W x - max (g₁ x) 0) * gaussDens M x := by
    intro x
    have hW0' : W x ≠ 0 := by linarith [(hWbd x).1]
    simp only [hHf, hq_def, aux_Q, ← hW_def]
    field_simp
  simp only [hsplit]
  have hg₁p : Measurable fun y => max (g₁ y) 0 := hg₁.measurable.max measurable_const
  have hg₁pb : ∀ y, |max (g₁ y) 0| ≤ 1 := fun y => by
    have := abs_le.1 (hg₁b y)
    rw [abs_le]; constructor
    · linarith [le_max_right (g₁ y) 0]
    · exact max_le (by linarith) (by norm_num)
  have hWpb : ∀ y, |W y - max (g₁ y) 0| ≤ 2 := fun y => by
    have := hWbd y
    have := abs_le.1 (hg₁pb y)
    have := le_max_right (g₁ y) 0
    rw [abs_le]; constructor <;> linarith
  rw [integral_add
    (auxSamp_int_bdd_gauss M (f := fun y => ouSemigroup M t GT y * max (g₁ y) 0)
      ((auxSamp_Pt_meas M t hGTm).mul hg₁p) 1 fun y => by
      rw [abs_mul]; nlinarith [hPGT y, hg₁pb y, abs_nonneg (ouSemigroup M t GT y),
        abs_nonneg (max (g₁ y) 0)])
    (auxSamp_int_bdd_gauss M (f := fun y => ouSemigroup M t GF y * (W y - max (g₁ y) 0))
      ((auxSamp_Pt_meas M t hGFm).mul (hWc.measurable.sub hg₁p)) 2
      fun y => by
        rw [abs_mul]; nlinarith [hPGF y, hWpb y, abs_nonneg (ouSemigroup M t GF y),
          abs_nonneg (W y - max (g₁ y) 0)])]
  have r1 := ou_reversible M t hM ht0 GT (fun y => max (g₁ y) 0) hGTm hg₁p 1 1 hGTb hg₁pb
  have r2 := ou_reversible M t hM ht0 GF (fun y => W y - max (g₁ y) 0) hGFm
    (hWc.measurable.sub hg₁p) 1 2 hGFb hWpb
  rw [r1, r2]

/-- Two integrals against `φ_M` of a bounded function times uniformly close functions differ
by at most the uniform distance. -/
private theorem auxSamp_diff {ι : Type*} [Fintype ι] {M η : ℝ} (hM : 0 < M)
    {G P F : (ι → ℝ) → ℝ} (hG : Measurable G) (hGb : ∀ y, |G y| ≤ 1) (hP : Measurable P)
    (hF : Measurable F) (B : ℝ) (hPb : ∀ y, |P y| ≤ B) (hFb : ∀ y, |F y| ≤ B)
    (hPF : ∀ y, |P y - F y| ≤ η) :
    |(∫ y, G y * P y * gaussDens M y) - ∫ y, G y * F y * gaussDens M y| ≤ η := by
  have hGP : ∀ y, |G y * P y| ≤ B := fun y => by
    rw [abs_mul]; nlinarith [hGb y, hPb y, abs_nonneg (G y), abs_nonneg (P y)]
  have hGF : ∀ y, |G y * F y| ≤ B := fun y => by
    rw [abs_mul]; nlinarith [hGb y, hFb y, abs_nonneg (G y), abs_nonneg (F y)]
  rw [← integral_sub (auxSamp_int_bdd_gauss M (f := fun y => G y * P y) (hG.mul hP) B hGP)
    (auxSamp_int_bdd_gauss M (f := fun y => G y * F y) (hG.mul hF) B hGF), ← Real.norm_eq_abs]
  have hφ := auxSamp_gaussDens_nonneg (ι := ι) M
  refine (norm_integral_le_of_norm_le ((auxSamp_gaussDens_int M).const_mul η)
    (ae_of_all _ fun y => ?_)).trans ?_
  · have hb : |G y| * |P y - F y| ≤ η := by
      nlinarith [hGb y, hPF y, abs_nonneg (G y), abs_nonneg (P y - F y)]
    rw [Real.norm_eq_abs, show G y * P y * gaussDens M y - G y * F y * gaussDens M y =
      G y * (P y - F y) * gaussDens M y by ring, abs_mul, abs_mul, abs_of_nonneg (hφ y)]
    exact mul_le_mul_of_nonneg_right hb (hφ y)
  · rw [integral_const_mul, auxSamp_gaussDens_one hM, mul_one]

/-- The target law of one cell: the integrals of the two branch indicators against `F₁` and
`1 - F_c`. -/
private theorem auxSamp_target_real {ι : Type*} [Fintype ι] (M : ℝ) {F₁ Fc : (ι → ℝ) → ℝ}
    (hF₁ : Measurable F₁) (hFc : Measurable Fc) (hF₁b : ∀ y, 0 ≤ F₁ y ∧ F₁ y ≤ 1)
    (hFcb : ∀ y, 0 ≤ Fc y ∧ Fc y ≤ 1) {A : Set ((Bool × (ι → ℝ)) × (ℝ × ℝ))}
    (hA : MeasurableSet A) :
    (aux_target M F₁ Fc).real A =
      (∫ y, {y | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 y * F₁ y * gaussDens M y) +
        ∫ y, {y | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 y * (1 - Fc y) *
          gaussDens M y := by
  have hi1 : Integrable fun y => F₁ y * gaussDens M y :=
    auxSamp_int_bdd_gauss M hF₁ 1 fun y => by rw [abs_of_nonneg (hF₁b y).1]; exact (hF₁b y).2
  have hi2 : Integrable fun y => (1 - Fc y) * gaussDens M y :=
    auxSamp_int_bdd_gauss M (measurable_const.sub hFc) 1 fun y => by
      rw [abs_le]; constructor <;> linarith [hFcb y]
  have := isFiniteMeasure_withDensity_ofReal hi1.2
  have := isFiniteMeasure_withDensity_ofReal hi2.2
  have hφ := auxSamp_gaussDens_nonneg (ι := ι) M
  have hφm := auxSamp_gaussDens_meas (ι := ι) M
  have hm1 : Measurable fun y : ι → ℝ => ((true, y), ((1 : ℝ), (0 : ℝ))) := by fun_prop
  have hm2 : Measurable fun y : ι → ℝ => ((false, y), ((0 : ℝ), (0 : ℝ))) := by fun_prop
  rw [aux_target, measureReal_add_apply, map_measureReal_apply hm1 hA,
    map_measureReal_apply hm2 hA, ← integral_indicator_one (hm1 hA),
    ← integral_indicator_one (hm2 hA),
    integral_withDensity_eq_integral_toReal_smul
      (f := fun y => ENNReal.ofReal (F₁ y * gaussDens M y)) (hF₁.mul hφm).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
      (f := fun y => ENNReal.ofReal ((1 - Fc y) * gaussDens M y))
      ((measurable_const.sub hFc).mul hφm).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  · congr 1
    funext y
    rw [ENNReal.toReal_ofReal (mul_nonneg (hF₁b y).1 (hφ y)), smul_eq_mul]
    simp only [Set.preimage]
    ring
  · congr 1
    funext y
    rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [(hFcb y).2]) (hφ y)), smul_eq_mul]
    simp only [Set.preimage]
    ring

/-- The target law of one cell is a probability measure when `F₁ - F_c` has zero root
marginals. -/
private theorem auxSamp_target_prob {κ : Type*} [Fintype κ] [DecidableEq κ] {M : ℝ}
    (hM : 0 < M) {F₁ Fc : (Option κ → ℝ) → ℝ} (hF₁ : Measurable F₁) (hFc : Measurable Fc)
    (hF₁b : ∀ y, 0 ≤ F₁ y ∧ F₁ y ≤ 1) (hFcb : ∀ y, 0 ≤ Fc y ∧ Fc y ≤ 1)
    (h0 : ∀ y, ∫ s, (F₁ (Function.update y none s) - Fc (Function.update y none s)) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0) :
    IsProbabilityMeasure (aux_target M F₁ Fc) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact inv_pos.2 hM
  have hi1 : Integrable fun y => F₁ y * gaussDens M y :=
    auxSamp_int_bdd_gauss M hF₁ 1 fun y => by rw [abs_of_nonneg (hF₁b y).1]; exact (hF₁b y).2
  have hi3 : Integrable fun y => Fc y * gaussDens M y :=
    auxSamp_int_bdd_gauss M hFc 1 fun y => by rw [abs_of_nonneg (hFcb y).1]; exact (hFcb y).2
  have hi2 : Integrable fun y => (1 - Fc y) * gaussDens M y :=
    auxSamp_int_bdd_gauss M (measurable_const.sub hFc) 1 fun y => by
      rw [abs_le]; constructor <;> linarith [hFcb y]
  have := isFiniteMeasure_withDensity_ofReal hi1.2
  have := isFiniteMeasure_withDensity_ofReal hi2.2
  have hreal := auxSamp_target_real M hF₁ hFc hF₁b hFcb MeasurableSet.univ
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, Pi.one_apply, one_mul] at hreal
  have hzero : ∫ y, (F₁ y - Fc y) * gaussDens M y = 0 := by
    rw [← auxSamp_int_gauss hM, auxSamp_int_join _ (f := fun y => F₁ y - Fc y) (hF₁.sub hFc) 1
      fun y => by rw [abs_le]; constructor <;> linarith [hF₁b y, hFcb y]]
    refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
    have h := h0 (aux_join (w, 0))
    simp only [auxSamp_update_join] at h
    change ∫ s, (F₁ (aux_join (w, s)) - Fc (aux_join (w, s))) ∂gaussianReal 0 _ = 0
    rw [integral_gaussianReal_eq_integral_smul hv]
    refine Eq.trans ?_ h
    congr 1
    funext s
    rw [smul_eq_mul]
    ring
  have hsplit : ∫ y, (1 - Fc y) * gaussDens M y =
      (∫ y, gaussDens (ι := Option κ) M y) - ∫ y, Fc y * gaussDens M y := by
    rw [← integral_sub (auxSamp_gaussDens_int M) hi3]
    congr 1; funext y; ring
  have hdiff : ∫ y, (F₁ y - Fc y) * gaussDens M y =
      (∫ y, F₁ y * gaussDens M y) - ∫ y, Fc y * gaussDens M y := by
    rw [← integral_sub hi1 hi3]
    congr 1; funext y; ring
  rw [hsplit, auxSamp_gaussDens_one hM] at hreal
  have : IsFiniteMeasure (aux_target M F₁ Fc) := by unfold aux_target; infer_instance
  constructor
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hreal]
  rw [ENNReal.ofReal_eq_one]
  linarith

/-- One cell of §39.1.2 in total variation: the sampled cell law is within `2η` of the target
cell law when the smoothed ratios are within `η` of `F₁` and `1 - F_c`. -/
private theorem auxSamp_cell_tv {κ : Type*} [Fintype κ] [DecidableEq κ] {M r δ η : ℝ}
    (hM : 0 < M) (hr : 0 < r) (hMr : M * r ≤ 1 / 2)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {F₁ Fc g₁ gc : (Option κ → ℝ) → ℝ}
    (hF₁ : Measurable F₁) (hFc : Measurable Fc) (hF₁b : ∀ y, 0 ≤ F₁ y ∧ F₁ y ≤ 1)
    (hFcb : ∀ y, 0 ≤ Fc y ∧ Fc y ≤ 1)
    (hg₁ : Continuous g₁) (hgc : Continuous gc) (hg₁b : ∀ y, |g₁ y| ≤ 1 / 4)
    (hgcb : ∀ y, |gc y| ≤ 1 / 4)
    (hWb : ∀ y s, |aux_W g₁ gc (Function.update y none s) - 1| ≤ δ)
    (hW0 : ∀ y, ∫ s, (aux_W g₁ gc (Function.update y none s) - 1) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0)
    (hT1 : ∀ y, |ouSemigroup M (-Real.log (Real.sqrt (1 - M * r))) (fun y => max (g₁ y) 0) y -
      F₁ y| ≤ η)
    (hT2 : ∀ y, |ouSemigroup M (-Real.log (Real.sqrt (1 - M * r)))
      (fun y => aux_W g₁ gc y - max (g₁ y) 0) y - (1 - Fc y)| ≤ η)
    {A : Set ((Bool × (Option κ → ℝ)) × (ℝ × ℝ))} (hA : MeasurableSet A) :
    |((((Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod
        (Measure.pi fun _ => unifLaw (1 / 2))).prod
      (Measure.pi fun _ => gaussianReal 0 (Real.toNNReal r))).map
        (aux_cell M (Real.sqrt (1 - M * r)) g₁ gc)).real A -
      (aux_target M F₁ Fc).real A| ≤ 2 * η := by
  have h1Mr : 0 < 1 - M * r := by linarith
  have ht0 : 0 ≤ -Real.log (Real.sqrt (1 - M * r)) := by
    rw [neg_nonneg]
    exact Real.log_nonpos (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr (by nlinarith [mul_pos hM hr]))
  rw [auxSamp_cell_lhs hM hr hMr hδ hδ2 hg₁ hgc hg₁b hgcb hWb hW0 hA,
    auxSamp_target_real M hF₁ hFc hF₁b hFcb hA]
  set t := -Real.log (Real.sqrt (1 - M * r))
  have hATm : MeasurableSet {y : Option κ → ℝ | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A} :=
    (by fun_prop : Measurable fun y : Option κ → ℝ => ((true, y), ((1 : ℝ), (0 : ℝ)))) hA
  have hAFm : MeasurableSet {y : Option κ → ℝ | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A} :=
    (by fun_prop : Measurable fun y : Option κ → ℝ => ((false, y), ((0 : ℝ), (0 : ℝ)))) hA
  have hg₁p : Measurable fun y => max (g₁ y) 0 := hg₁.measurable.max measurable_const
  have hWm : Measurable (aux_W g₁ gc) :=
    ((continuous_const.add hg₁).sub hgc).measurable
  have hg₁pb : ∀ y, |max (g₁ y) 0| ≤ 2 := fun y => by
    have := abs_le.1 (hg₁b y)
    rw [abs_le]; constructor
    · linarith [le_max_right (g₁ y) 0]
    · exact max_le (by linarith) (by norm_num)
  have hWpb : ∀ y, |aux_W g₁ gc y - max (g₁ y) 0| ≤ 2 := fun y => by
    have := abs_le.1 (hg₁b y)
    have := abs_le.1 (hgcb y)
    have := le_max_right (g₁ y) 0
    have := max_le_iff.2 (⟨by linarith, by norm_num⟩ : g₁ y ≤ 1 / 4 ∧ (0 : ℝ) ≤ 1 / 4)
    rw [abs_le, aux_W]; constructor <;> linarith
  have d1 := auxSamp_diff hM (measurable_const.indicator hATm) (auxSamp_ind_abs _)
    (auxSamp_Pt_meas M t hg₁p) hF₁ 2 (ou_contract M t 2 hM ht0 _ hg₁pb)
    (fun y => by rw [abs_of_nonneg (hF₁b y).1]; linarith [(hF₁b y).2]) hT1
  have d2 := auxSamp_diff hM (measurable_const.indicator hAFm) (auxSamp_ind_abs _)
    (auxSamp_Pt_meas M t (hWm.sub hg₁p)) (measurable_const.sub hFc) 2
    (ou_contract M t 2 hM ht0 _ hWpb)
    (fun y => show |1 - Fc y| ≤ 2 by rw [abs_le]; constructor <;> linarith [hFcb y]) hT2
  calc _ = |((∫ y, {y | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 y *
          ouSemigroup M t (fun y => max (g₁ y) 0) y * gaussDens M y) -
        ∫ y, {y | ((true, y), ((1 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 y * F₁ y * gaussDens M y) +
      ((∫ y, {y | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 y *
          ouSemigroup M t (fun y => aux_W g₁ gc y - max (g₁ y) 0) y * gaussDens M y) -
        ∫ y, {y | ((false, y), ((0 : ℝ), (0 : ℝ))) ∈ A}.indicator 1 y * (1 - Fc y) *
          gaussDens M y)| := by congr 1; ring
    _ ≤ η + η := (abs_add_le _ _).trans (add_le_add d1 d2)
    _ = 2 * η := by ring

end Cell

/-! ### Cells and streets on the torus, §39.1.2 -/

/-- A configuration on the torus reassembled from its values `w.1 c s` at the cell sites
`e c s` and its values `w.2` off the cells. -/
def aux_rebuild {X N S α : Type*} (e : N → S → X)
    (w : (N → S → α) × ({x : X // ¬∃ p : N × S, e p.1 p.2 = x} → α)) : X → α := by
  classical
  exact fun x => if h : ∃ p : N × S, e p.1 p.2 = x then w.1 h.choose.1 h.choose.2 else w.2 ⟨x, h⟩

section Rebuild

variable {X N S α : Type*} {e : N → S → X}

/-- For an injective placement the chosen preimage of a cell site is its index. -/
private theorem auxSamp_choose (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t') (c : N)
    (t : S) (h : ∃ p : N × S, e p.1 p.2 = e c t) : h.choose = (c, t) := by
  obtain ⟨h1, h2⟩ := hinj _ _ _ _ h.choose_spec
  exact Prod.ext h1 h2

/-- The reassembled configuration at a cell site. -/
private theorem auxSamp_rebuild_emb (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t')
    (B : N → S → α) (o : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} → α) (c : N) (t : S) :
    aux_rebuild e (B, o) (e c t) = B c t := by
  have h : ∃ p : N × S, e p.1 p.2 = e c t := ⟨(c, t), rfl⟩
  unfold aux_rebuild
  rw [dite_eq_left h, auxSamp_choose hinj c t h]

/-- The reassembled configuration off the cells. -/
private theorem auxSamp_rebuild_off (B : N → S → α)
    (o : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} → α) (x : X)
    (h : ¬∃ p : N × S, e p.1 p.2 = x) : aux_rebuild e (B, o) x = o ⟨x, h⟩ := by
  unfold aux_rebuild
  rw [dite_eq_right h]

/-- Reassembling is measurable. -/
private theorem auxSamp_rebuild_meas [MeasurableSpace α] :
    Measurable (aux_rebuild (α := α) e) := by
  classical
  refine Measurable.of_eval fun x => ?_
  unfold aux_rebuild
  by_cases h : ∃ p : N × S, e p.1 p.2 = x
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_snd

/-- The product law on the torus is the image of the product laws on the cells and off the
cells under reassembling. -/
private theorem auxSamp_rebuild_pi [MeasurableSpace α] [Fintype N] [Fintype S] [Fintype X]
    [DecidableEq X] (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t') (μ : Measure α)
    [SigmaFinite μ] :
    Measure.pi (fun _ : X => μ) =
      ((Measure.pi fun _ : N => Measure.pi fun _ : S => μ).prod
        (Measure.pi fun _ : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} => μ)).map
        (aux_rebuild e) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply auxSamp_rebuild_meas (MeasurableSet.univ_pi hs)]
  have hpre : aux_rebuild e ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun c => Set.univ.pi fun t => s (e c t)) ×ˢ
        (Set.univ.pi fun o : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} => s o.val) := by
    ext ⟨B, o⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro hx
      refine ⟨fun c t => ?_, fun o' => ?_⟩
      · have := hx (e c t); rwa [auxSamp_rebuild_emb hinj] at this
      · have := hx o'.val; rwa [auxSamp_rebuild_off B o o'.val o'.property] at this
    · rintro ⟨h1, h2⟩ x
      by_cases h : ∃ p : N × S, e p.1 p.2 = x
      · obtain ⟨⟨c, t⟩, rfl⟩ := h
        rw [auxSamp_rebuild_emb hinj]; exact h1 c t
      · rw [auxSamp_rebuild_off B o x h]; exact h2 ⟨x, h⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun x => ∃ p : N × S, e p.1 p.2 = x)
    (fun x => μ (s x))]
  congr 1
  have hbij : Function.Bijective
      (fun p : N × S => (⟨e p.1 p.2, p, rfl⟩ : {x : X // ∃ p : N × S, e p.1 p.2 = x})) := by
    refine ⟨fun p q hpq => ?_, fun ⟨x, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ (congrArg Subtype.val hpq)
    exact Prod.ext h1 h2
  rw [← Fintype.prod_prod_type (fun p : N × S => μ (s (e p.1 p.2)))]
  exact Fintype.prod_equiv (Equiv.ofBijective _ hbij) _ _ fun _ => rfl

/-- Splitting a law on the torus along the cells: if `G ∘ reassemble = K ∘ (cells, streets)`,
the image of the product law under `G` is the image under `K` of the product of the cell
laws and the street law. -/
private theorem auxSamp_law_split [MeasurableSpace α] [Fintype N] [Fintype S] [Fintype X]
    [DecidableEq X] (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t') (μ : Measure α)
    [IsProbabilityMeasure μ] {β γ Y : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace Y] {G : (X → α) → Y} {Hc : (S → α) → β}
    {Ho : ({x : X // ¬∃ p : N × S, e p.1 p.2 = x} → α) → γ} {K : (N → β) × γ → Y}
    (hGm : Measurable G) (hHc : Measurable Hc) (hHo : Measurable Ho) (hK : Measurable K)
    (hpt : ∀ B o, G (aux_rebuild e (B, o)) = K (fun c => Hc (B c), Ho o)) :
    (Measure.pi fun _ : X => μ).map G =
      ((Measure.pi fun _ : N => (Measure.pi fun _ : S => μ).map Hc).prod
        ((Measure.pi fun _ : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} => μ).map Ho)).map K := by
  have hG : G ∘ aux_rebuild e = K ∘ Prod.map (fun B c => Hc (B c)) Ho := by
    funext ⟨B, o⟩; exact hpt B o
  have hcell : Measurable fun (B : N → S → α) (c : N) => Hc (B c) :=
    Measurable.of_eval fun c => hHc.comp (measurable_pi_apply c)
  rw [auxSamp_rebuild_pi hinj μ, Measure.map_map hGm auxSamp_rebuild_meas, hG,
    ← Measure.map_map hK (hcell.prodMap hHo), ← Measure.map_prod_map _ _ hcell hHo,
    Measure.pi_map_pi (f := fun _ => Hc) (fun _ => hHc.aemeasurable)]
/-- Only the values off the cells matter: if `K (C, ·)` reads its second argument only off the
cells, the product law on the torus may be replaced by the product law off the cells. -/
private theorem auxSamp_marg [MeasurableSpace α] [Fintype N] [Fintype S] [Fintype X]
    [DecidableEq X] [Zero α] (hinj : ∀ c t c' t', e c t = e c' t' → c = c' ∧ t = t')
    (ν : Measure α) [IsProbabilityMeasure ν] {β Y : Type*} [MeasurableSpace β]
    [MeasurableSpace Y] (P : Measure β) {K : β × (X → α) → Y} (hK : Measurable K)
    (hpt : ∀ C B o, K (C, aux_rebuild e (B, o)) = K (C, aux_rebuild e (fun _ _ => 0, o))) :
    (P.prod (Measure.pi fun _ : X => ν)).map K =
      (P.prod ((Measure.pi fun _ : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} => ν).map
        fun o => aux_rebuild e (fun _ _ => 0, o))).map K := by
  have hR := auxSamp_rebuild_meas (α := α) (e := e)
  have hR0 : Measurable fun o : {x : X // ¬∃ p : N × S, e p.1 p.2 = x} → α =>
      aux_rebuild e (fun _ _ => 0, o) := hR.comp (measurable_const.prodMk measurable_id)
  have hfun : K ∘ Prod.map id (aux_rebuild e) =
      K ∘ Prod.map id ((fun o => aux_rebuild e (fun _ _ => 0, o)) ∘ Prod.snd) := by
    funext ⟨C, B, o⟩; exact hpt C B o
  rw [auxSamp_rebuild_pi hinj ν]
  conv_lhs => rw [← Measure.map_id (μ := P)]
  rw [Measure.map_prod_map _ _ measurable_id hR, Measure.map_map hK (measurable_id.prodMap hR),
    hfun, ← Measure.map_map hK (measurable_id.prodMap (hR0.comp measurable_snd)),
    ← Measure.map_prod_map _ _ measurable_id (hR0.comp measurable_snd), Measure.map_id,
    ← Measure.map_map hR0 measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

end Rebuild

/-- The triple product law on the torus, split into its three coordinates. -/
private theorem auxSamp_split3 {X : Type*} [Fintype X] (ν₁ ν₂ ν₃ : Measure ℝ) [SigmaFinite ν₁]
    [SigmaFinite ν₂] [SigmaFinite ν₃] :
    (Measure.pi fun _ : X => (ν₁.prod ν₂).prod ν₃).map
        (fun w => ((fun x => (w x).1.1, fun x => (w x).1.2), fun x => (w x).2)) =
      ((Measure.pi fun _ : X => ν₁).prod (Measure.pi fun _ : X => ν₂)).prod
        (Measure.pi fun _ : X => ν₃) := by
  have e1 := measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) ℝ X (fun _ => ν₁.prod ν₂)
    (fun _ => ν₃)
  have e2 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ X (fun _ => ν₁) (fun _ => ν₂)
  have hf : (fun w : X → (ℝ × ℝ) × ℝ =>
      ((fun x => (w x).1.1, fun x => (w x).1.2), fun x => (w x).2)) =
      Prod.map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ X) id ∘
        MeasurableEquiv.arrowProdEquivProdArrow (ℝ × ℝ) ℝ X := rfl
  rw [hf, ← Measure.map_map ((MeasurableEquiv.measurable _).prodMap measurable_id)
    (MeasurableEquiv.measurable _), e1.map_eq, ← Measure.map_prod_map _ _
    (MeasurableEquiv.measurable _) measurable_id, e2.map_eq, Measure.map_id]

/-- `N(0, M⁻¹ - r) * N(0, r) = N(0, M⁻¹)`: the street value `v + z`. -/
private theorem auxSamp_conv {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r) (hMr : M * r ≤ 1)
    (U : Measure ℝ) [IsProbabilityMeasure U] :
    (((gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod U).prod
        (gaussianReal 0 (Real.toNNReal r))).map (fun p => p.1.1 + p.2) =
      gaussianReal 0 (Real.toNNReal M⁻¹) := by
  have hf : (fun p : (ℝ × ℝ) × ℝ => p.1.1 + p.2) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map Prod.fst id := rfl
  rw [hf, ← Measure.map_map (by fun_prop) (measurable_fst.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_fst_prod, measure_univ,
    one_smul, Measure.map_id]
  have hc := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
    (v₁ := Real.toNNReal (M⁻¹ - r)) (v₂ := Real.toNNReal r)
  unfold Measure.conv at hc
  rw [hc, add_zero]
  congr 1
  have hrM : r ≤ M⁻¹ := by
    rw [← one_div, le_div_iff₀ hM]
    linarith
  rw [← Real.toNNReal_add (by linarith) hr, sub_add_cancel]

/-! ### The placement of the cells on the torus, §39.1.2 -/

/-- The cell slots lie within `10 L_c + 1` of the root in both coordinates. -/
private theorem auxSamp_slot_bd {Lc : ℕ} (hLc : 1 ≤ Lc) (t : CellSlot Lc) :
    |(slotPlane Lc t).1| ≤ 10 * Lc + 1 ∧ |(slotPlane Lc t).2| ≤ 10 * Lc + 1 := by
  rcases t with _ | x | q
  · simp only [slotPlane, Prod.fst_zero, Prod.snd_zero, abs_zero]
    constructor <;> positivity
  · have hx : (x : Plane) ∈ cellSet Lc := Finset.mem_of_mem_erase x.property
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [slotPlane]
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith [hx.1.1.1, hx.1.1.2, hx.1.2.1, hx.1.2.2]
  · have hq : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    obtain ⟨_, x, hx, hadj⟩ := hq
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [planeAdj] at hadj
    simp only [slotPlane]
    constructor <;> rw [abs_le] <;> constructor <;> omega

/-- The root lies in the cell `Ω`. -/
private theorem auxSamp_zero_mem {Lc : ℕ} (hLc : 1 ≤ Lc) : (0 : Plane) ∈ cellSet Lc := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp; omega

/-- Distinct cell slots sit at distinct lattice points. -/
private theorem auxSamp_slot_inj {Lc : ℕ} (hLc : 1 ≤ Lc) : Function.Injective (slotPlane Lc) := by
  have hJ : ∀ x : punctSet Lc, (x : Plane) ∈ cellSet Lc ∧ (x : Plane) ≠ 0 := fun x =>
    ⟨Finset.mem_of_mem_erase x.property, Finset.ne_of_mem_erase x.property⟩
  have hQ : ∀ q, layerSite Lc q ∉ cellSet Lc := fun q => by
    have hq : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    exact hq.1
  have h0 := auxSamp_zero_mem hLc
  rintro (_ | x | q) (_ | x' | q') h <;> simp only [slotPlane] at h
  · rfl
  · exact absurd h.symm (hJ x').2
  · exact absurd (h ▸ h0) (hQ q')
  · exact absurd h (hJ x).2
  · rw [Subtype.ext h]
  · exact absurd (h ▸ (hJ x).1) (hQ q')
  · exact absurd (h ▸ h0) (hQ q)
  · exact absurd (h ▸ (hJ x').1) (hQ q)
  · rw [(layerSite_spec Lc hLc).1 h]

/-- Two integers within `10 L_c + 1` of zero that agree modulo `P = 100 L_c` are equal. -/
private theorem auxSamp_int_eq {Lc P : ℕ} (hP : P = 100 * Lc) {a b : ℤ}
    (ha : |a| ≤ 10 * Lc + 1) (hb : |b| ≤ 10 * Lc + 1) (hLc : 1 ≤ Lc)
    (hab : (a : ZMod P) = (b : ZMod P)) : a = b := by
  have hd : (P : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).mp hab
  have h0 : b - a = 0 := by
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_
    rw [Int.natAbs_natCast, hP]
    have := abs_le.1 ha
    have := abs_le.1 hb
    omega
  omega

/-- The cells about distinct candidates are disjoint and each is embedded injectively:
`(c, s) ↦ c + s` is injective on candidates and cell slots when `P_* = 100 L_c` divides `L`. -/
private theorem auxSamp_place_inj {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc) (hP : P = 100 * Lc)
    (hPL : P ∣ L) (c₀ : Site L) (c : candSet L P c₀) (t : CellSlot Lc) (c' : candSet L P c₀)
    (t' : CellSlot Lc) (h : cellEmb L c.val (slotPlane Lc t) = cellEmb L c'.val (slotPlane Lc t')) :
    c = c' ∧ t = t' := by
  have hP0 : NeZero P := ⟨by rw [hP]; omega⟩
  set φ := ZMod.castHom hPL (ZMod P)
  have hc : ∀ d : candSet L P c₀, φ d.val.1 = φ c₀.1 ∧ φ d.val.2 = φ c₀.2 := by
    intro d
    have hd := d.property
    simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have key : ∀ z : ZMod L, P ∣ z.val → φ z = 0 := fun z hz => by
      rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]; exact hz
    exact ⟨sub_eq_zero.1 (by rw [← map_sub]; exact key _ hd.1),
      sub_eq_zero.1 (by rw [← map_sub]; exact key _ hd.2)⟩
  have h1 := congrArg (fun z : Site L => φ z.1) h
  have h2 := congrArg (fun z : Site L => φ z.2) h
  simp only [cellEmb, Prod.fst_add, Prod.snd_add, map_add, map_intCast, (hc c).1, (hc c').1,
    (hc c).2, (hc c').2, add_right_inj] at h1 h2
  have hb := auxSamp_slot_bd hLc t
  have hb' := auxSamp_slot_bd hLc t'
  have e1 := auxSamp_int_eq hP hb.1 hb'.1 hLc h1
  have e2 := auxSamp_int_eq hP hb.2 hb'.2 hLc h2
  have ht : t = t' := auxSamp_slot_inj hLc (Prod.ext e1 e2)
  subst ht
  refine ⟨Subtype.ext ?_, rfl⟩
  simpa [cellEmb] using h

/-- The map `Φ` of Lemma 24, item 1 (§39.1.2): at a candidate `z`, the root correction
`Δ_z = a T(v/a)_root - v_z` from the root transport `T` of the cell about `z`, and the strength
`σ` when the coin `u_z` lies below the marking probability `(g₁)₊/W` at `T(v/a)`; zero off the
candidates. -/
def aux_phi (L Lc P : ℕ) [NeZero L] (c₀ : Site L) (M a σ : ℝ) (g₁ gc : CellCoord Lc → ℝ)
    (w : (Site L → ℝ) × (Site L → ℝ)) : (Site L → ℝ) × (Site L → ℝ) :=
  (fun z => if z ∈ candSet L P c₀ then
      a * aux_T M (aux_W g₁ gc) (fun s => w.1 (cellEmb L z (slotPlane Lc s)) / a) none -
        w.1 z else 0,
    fun z => if z ∈ candSet L P c₀ then
      (if w.2 z + 1 / 2 < aux_Q g₁ gc
          (aux_T M (aux_W g₁ gc) fun s => w.1 (cellEmb L z (slotPlane Lc s)) / a) then σ
        else 0) else 0)

/-- The potential of one sampled cell is `a T(v/a) + z` on both branches. -/
private theorem auxSamp_cell_pot {κ : Type*} [DecidableEq κ] (M a : ℝ)
    (g₁ gc : (Option κ → ℝ) → ℝ) (p : ((Option κ → ℝ) × (Option κ → ℝ)) × (Option κ → ℝ)) :
    (aux_cell M a g₁ gc p).1.2 =
      a • aux_T M (aux_W g₁ gc) (fun s => p.1.1 s / a) + p.2 := by
  unfold aux_cell; split_ifs <;> rfl

/-- The used root shift of one sampled cell is zero. -/
private theorem auxSamp_cell_shift {κ : Type*} [DecidableEq κ] (M a : ℝ)
    (g₁ gc : (Option κ → ℝ) → ℝ) (p : ((Option κ → ℝ) × (Option κ → ℝ)) × (Option κ → ℝ)) :
    (aux_cell M a g₁ gc p).2.2 = 0 := by
  unfold aux_cell; split_ifs <;> rfl

/-- The root of a cell is its candidate. -/
private theorem auxSamp_emb_root {L Lc : ℕ} [NeZero L] (z : Site L) :
    cellEmb L z (slotPlane Lc none) = z := by
  simp [cellEmb, slotPlane]

/-- The exposed placement reads the street values only off the cells. -/
private theorem auxSamp_exp_off {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (σ : ℝ)
    (C : candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ))
    (B : candSet L P c₀ → CellSlot Lc → ℝ)
    (o : {x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L p.1.val (slotPlane Lc p.2) = x} → ℝ) :
    exposedMap L Lc P c₀ σ
        (C, aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
          (B, o)) =
      exposedMap L Lc P c₀ σ
        (C, aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
          (fun _ _ => 0, o)) := by
  unfold exposedMap
  congr 1
  funext z
  by_cases h : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L p.1.val (slotPlane Lc p.2) = z
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]
    exact (auxSamp_rebuild_off (e := fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
      B o z h).trans (auxSamp_rebuild_off
        (e := fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t)) _ o z h).symm

/-- The pointwise identity of §39.1.2: the sampled pair `(v + Δ + z, strengths)` built from a
reassembled input is the exposed placement of the sampled cells and of the street values
`v + z` off the cells. -/
private theorem auxSamp_pt {L Lc P : ℕ} [NeZero L] {c₀ : Site L}
    (hinj : ∀ (c : candSet L P c₀) (t : CellSlot Lc) c' t',
      cellEmb L c.val (slotPlane Lc t) = cellEmb L c'.val (slotPlane Lc t') → c = c' ∧ t = t')
    {M a σ : ℝ} (ha : a ≠ 0) (g₁ gc : CellCoord Lc → ℝ)
    (B : candSet L P c₀ → CellSlot Lc → (ℝ × ℝ) × ℝ)
    (o : {x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L p.1.val (slotPlane Lc p.2) = x} → (ℝ × ℝ) × ℝ) :
    ((fun x => (aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
          (B, o) x).1.1) +
        (aux_phi L Lc P c₀ M a σ g₁ gc
          (fun x => (aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
            (B, o) x).1.1,
          fun x => (aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
            (B, o) x).1.2)).1 +
        (fun x => (aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
          (B, o) x).2),
      (aux_phi L Lc P c₀ M a σ g₁ gc
          (fun x => (aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
            (B, o) x).1.1,
          fun x => (aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
            (B, o) x).1.2)).2) =
      exposedMap L Lc P c₀ σ
        (fun c => aux_cell M a g₁ gc
          ((fun s => (B c s).1.1, fun s => (B c s).1.2), fun s => (B c s).2),
        aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
          (fun _ _ => 0, fun i => (o i).1.1 + (o i).2)) := by
  set R := aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t)) (B, o)
    with hRdef
  have hR : ∀ c s, R (cellEmb L c.val (slotPlane Lc s)) = B c s := fun c s =>
    auxSamp_rebuild_emb (e := fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
      hinj B o c s
  have hroot : ∀ c : candSet L P c₀, cellEmb L c.val (slotPlane Lc none) = c.val := fun c =>
    auxSamp_emb_root c.val
  have hxc : ∀ c : candSet L P c₀, (fun s => (R (cellEmb L c.val (slotPlane Lc s))).1.1 / a) =
      fun s => (B c s).1.1 / a := fun c => funext fun s => by rw [hR]
  have hnotN : ∀ (c : candSet L P c₀) (t : CellSlot Lc), t ≠ none →
      cellEmb L c.val (slotPlane Lc t) ∉ candSet L P c₀ := by
    intro c t ht hmem
    have h := hinj ⟨_, hmem⟩ none c t (by rw [hroot])
    exact ht h.2.symm
  unfold exposedMap aux_phi
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · simp only [Pi.add_apply]
    by_cases h : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L p.1.val (slotPlane Lc p.2) = z
    · have h' := h
      obtain ⟨⟨c, t⟩, hct⟩ := h'
      subst hct
      rw [dite_eq_left h, auxSamp_choose
        (e := fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t)) hinj c t h]
      simp only [auxSamp_cell_shift, ite_self, add_zero, auxSamp_cell_pot, hR]
      rcases t with _ | t
      · simp only [hroot, hR, ite_eq_left c.property, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · have hn := hnotN c (some t) (by simp)
        simp only [ite_eq_right hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_T,
          Function.update_of_ne (show (some t : CellSlot Lc) ≠ none by simp)]
        field_simp
        ring
    · have hz : z ∉ candSet L P c₀ := fun hz => h ⟨(⟨z, hz⟩, none), hroot ⟨z, hz⟩⟩
      rw [dite_eq_right h, ite_eq_right hz,
        auxSamp_rebuild_off (e := fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
          _ _ z h]
      have := auxSamp_rebuild_off
        (e := fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t)) B o z h
      simp only [hRdef, this, add_zero]
  · dsimp only
    by_cases hz : z ∈ candSet L P c₀
    · rw [ite_eq_left hz, dite_eq_left hz]
      set c : candSet L P c₀ := ⟨z, hz⟩
      have hzc : z = cellEmb L c.val (slotPlane Lc none) := (hroot c).symm
      have hu : (R z).1.2 = (B c none).1.2 := by rw [hzc, hR]
      simp only [hu, show (fun s => (R (cellEmb L z (slotPlane Lc s))).1.1 / a) =
        fun s => (B c s).1.1 / a from hxc c]
      unfold aux_cell
      split_ifs <;> simp_all
    · rw [ite_eq_right hz, dite_eq_right hz]

/-- `Φ` is measurable. -/
private theorem auxSamp_phi_meas {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M a σ : ℝ)
    {g₁ gc : CellCoord Lc → ℝ} (hTm : Measurable (aux_T M (aux_W g₁ gc)))
    (hqm : Measurable (aux_Q g₁ gc)) :
    Measurable (aux_phi L Lc P c₀ M a σ g₁ gc) := by
  have hx : ∀ z : Site L, Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      aux_T M (aux_W g₁ gc) fun s => w.1 (cellEmb L z (slotPlane Lc s)) / a := fun z =>
    hTm.comp (Measurable.of_eval fun s => by fun_prop)
  unfold aux_phi
  refine Measurable.prodMk (Measurable.of_eval fun z => ?_) (Measurable.of_eval fun z => ?_)
  · by_cases hz : z ∈ candSet L P c₀
    · simp only [hz, ↓reduceIte]
      exact (((measurable_pi_apply none).comp (hx z)).const_mul a).sub
        ((measurable_pi_apply z).comp measurable_fst)
    · simp only [hz, ↓reduceIte]
      exact measurable_const
  · by_cases hz : z ∈ candSet L P c₀
    · simp only [hz, ↓reduceIte]
      exact Measurable.ite (measurableSet_lt (((measurable_pi_apply z).comp measurable_snd).add
        measurable_const) (hqm.comp (hx z))) measurable_const measurable_const
    · simp only [hz, ↓reduceIte]
      exact measurable_const

/-- The truncated reverse series of a function with zero root marginals has zero root
marginals. -/
private theorem auxSamp_rev_root {κ : Type*} [Fintype κ] [DecidableEq κ] {M : ℝ} (hM : 0 < M)
    (t : ℝ) (J : ℕ) {G : (Option κ → ℝ) → ℝ} (hG : ∀ n : ℕ, ContDiff ℝ n G)
    (hcs : HasCompactSupport G)
    (h0 : ∀ y, ∫ s, G (Function.update y none s) * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0)
    (B : ℝ) (hB : ∀ j ≤ J, ∀ y, |(ouGen M)^[j] G y| ≤ B) (y : Option κ → ℝ) :
    ∫ s, revSeries M t J G (Function.update y none s) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0 := by
  have hG' : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_infty.mpr hG
  unfold revSeries
  simp only [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp only [mul_assoc]
    rw [integral_const_mul, ou_root_ibp M hM G hG hcs h0 j y, mul_zero]
  · intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hc : Continuous fun s : ℝ => (ouGen M)^[j] G (Function.update y none s) :=
      (auxSamp_iter_smooth M hG' j).continuous.comp (continuous_const.update none continuous_id)
    refine ((integrable_gaussianPDFReal 0 _).bdd_mul (c := |(-t) ^ j / (j.factorial : ℝ)| * B)
      (continuous_const.mul hc).aestronglyMeasurable (ae_of_all _ fun s => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB j hjJ _) (abs_nonneg _)

/-- The total-variation comparison of §39.1.2: the law of `(v + Δ + z, strengths)` and the
exposed law with status `(1, 0)` differ on every measurable set by at most the number of
candidates times the total-variation distance `2η` of one cell. -/
private theorem auxSamp_assemble {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc) (hP : P = 100 * Lc)
    (hPL : P ∣ L) (c₀ : Site L) {M r a σ η p : ℝ} (hM : 0 < M) (hr : 0 ≤ r) (hMr : M * r ≤ 1)
    (ha : a ≠ 0) {g₁ gc F₁ Fc f fc : CellCoord Lc → ℝ}
    (hTm : Measurable (aux_T M (aux_W g₁ gc))) (hqm : Measurable (aux_Q g₁ gc))
    [IsProbabilityMeasure (aux_target M F₁ Fc)]
    (h1 : ∀ᵐ y, F₁ y = p * f y / gaussDens M y) (hc : ∀ᵐ y, Fc y = p * fc y / gaussDens M y)
    (hcell : ∀ A, MeasurableSet A →
      |((((Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod
          (Measure.pi fun _ : CellSlot Lc => unifLaw (1 / 2))).prod
        (Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal r))).map
          (aux_cell M a g₁ gc)).real A - (aux_target M F₁ Fc).real A| ≤ 2 * η)
    {S : Set ((Site L → ℝ) × (Site L → ℝ))} (hS : MeasurableSet S) :
    |((((Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod
          (Measure.pi fun _ : Site L => unifLaw (1 / 2))).prod
        (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal r))).map
        (fun w => (w.1.1 + (aux_phi L Lc P c₀ M a σ g₁ gc w.1).1 + w.2,
          (aux_phi L Lc P c₀ M a σ g₁ gc w.1).2))).real S -
      (exposedLaw L Lc P c₀ M σ (cellLaw M p f fc) fun _ => Measure.dirac (1, 0)).real S| ≤
      Fintype.card (candSet L P c₀) * (2 * η) := by
  have := auxSamp_unif_prob
  have hinj : ∀ (c : candSet L P c₀) (t : CellSlot Lc) c' t',
      cellEmb L c.val (slotPlane Lc t) = cellEmb L c'.val (slotPlane Lc t') → c = c' ∧ t = t' :=
    auxSamp_place_inj hLc hP hPL c₀
  have hΦ : Measurable (aux_phi L Lc P c₀ M a σ g₁ gc) := auxSamp_phi_meas c₀ M a σ hTm hqm
  have hFm : Measurable fun w : ((Site L → ℝ) × (Site L → ℝ)) × (Site L → ℝ) =>
      (w.1.1 + (aux_phi L Lc P c₀ M a σ g₁ gc w.1).1 + w.2,
        (aux_phi L Lc P c₀ M a σ g₁ gc w.1).2) :=
    (((measurable_fst.comp measurable_fst).add (measurable_fst.comp (hΦ.comp measurable_fst))).add
      measurable_snd).prodMk (measurable_snd.comp (hΦ.comp measurable_fst))
  have hE₀ : Measurable fun w : Site L → (ℝ × ℝ) × ℝ =>
      ((fun x => (w x).1.1, fun x => (w x).1.2), fun x => (w x).2) := by fun_prop
  have hE₀S : Measurable fun w : CellSlot Lc → (ℝ × ℝ) × ℝ =>
      ((fun x => (w x).1.1, fun x => (w x).1.2), fun x => (w x).2) := by fun_prop
  have hcm := auxSamp_cell_meas M a hTm hqm
  have hHc : Measurable fun b : CellSlot Lc → (ℝ × ℝ) × ℝ =>
      aux_cell M a g₁ gc ((fun s => (b s).1.1, fun s => (b s).1.2), fun s => (b s).2) :=
    hcm.comp hE₀S
  have hR0 : Measurable fun o : {x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L p.1.val (slotPlane Lc p.2) = x} → ℝ =>
      aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
        (fun _ _ => 0, o) :=
    auxSamp_rebuild_meas.comp (measurable_const.prodMk measurable_id)
  have hsum : Measurable fun (o : {x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L p.1.val (slotPlane Lc p.2) = x} → (ℝ × ℝ) × ℝ) i => (o i).1.1 + (o i).2 := by
    fun_prop
  have hlaw := auxSamp_law_split
    (e := fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
    hinj (((gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod (unifLaw (1 / 2))).prod
      (gaussianReal 0 (Real.toNNReal r))) (hFm.comp hE₀) hHc (hR0.comp hsum)
    (exposedMap_measurable L Lc P c₀ σ) (fun B o => auxSamp_pt hinj ha g₁ gc B o)
  rw [← Measure.map_map hFm hE₀, auxSamp_split3] at hlaw
  have hX : (Measure.pi fun _ : CellSlot Lc =>
      ((gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod (unifLaw (1 / 2))).prod
        (gaussianReal 0 (Real.toNNReal r))).map
        (fun b : CellSlot Lc → (ℝ × ℝ) × ℝ =>
          aux_cell M a g₁ gc ((fun s => (b s).1.1, fun s => (b s).1.2), fun s => (b s).2)) =
      (((Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod
          (Measure.pi fun _ : CellSlot Lc => unifLaw (1 / 2))).prod
        (Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal r))).map
          (aux_cell M a g₁ gc) := by
    rw [← auxSamp_split3, Measure.map_map hcm hE₀S]
    rfl
  have hΛ : (Measure.pi fun _ : {x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L p.1.val (slotPlane Lc p.2) = x} =>
      ((gaussianReal 0 (Real.toNNReal (M⁻¹ - r))).prod (unifLaw (1 / 2))).prod
        (gaussianReal 0 (Real.toNNReal r))).map
      ((fun o => aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
        (fun _ _ => 0, o)) ∘ fun o i => (o i).1.1 + (o i).2) =
      (Measure.pi fun _ : {x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc,
        cellEmb L p.1.val (slotPlane Lc p.2) = x} => gaussianReal 0 (Real.toNNReal M⁻¹)).map
        fun o => aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
          (fun _ _ => 0, o) := by
    rw [← Measure.map_map hR0 hsum, Measure.pi_map_pi (f := fun _ (q : (ℝ × ℝ) × ℝ) => q.1.1 + q.2)
      (fun _ => by fun_prop), auxSamp_conv hM hr hMr]
  rw [hX, hΛ] at hlaw
  have htarget : exposedLaw L Lc P c₀ M σ (cellLaw M p f fc) (fun _ => Measure.dirac (1, 0)) =
      ((Measure.pi fun _ : candSet L P c₀ => aux_target M F₁ Fc).prod
        ((Measure.pi fun _ : {x : Site L // ¬∃ p : candSet L P c₀ × CellSlot Lc,
          cellEmb L p.1.val (slotPlane Lc p.2) = x} => gaussianReal 0 (Real.toNNReal M⁻¹)).map
          fun o => aux_rebuild (fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t))
            (fun _ _ => 0, o))).map (exposedMap L Lc P c₀ σ) := by
    unfold exposedLaw
    simp only [auxSamp_target_eq hM h1 hc]
    exact auxSamp_marg
      (e := fun (c : candSet L P c₀) t => cellEmb L c.val (slotPlane Lc t)) hinj _ _
      (exposedMap_measurable L Lc P c₀ σ) fun C B o => auxSamp_exp_off c₀ σ C B o
  rw [hlaw, htarget, map_measureReal_apply (exposedMap_measurable L Lc P c₀ σ) hS,
    map_measureReal_apply (exposedMap_measurable L Lc P c₀ σ) hS]
  exact auxSamp_tv_left _ (fun A hA => auxSamp_tv_pi _ _ _ (fun _ A hA => hcell A hA) hA)
    (exposedMap_measurable L Lc P c₀ σ hS)

/-- The reverse-flow estimates of §39.1.2 for one cell: with `g_l = S(F_l)` the truncated
reverse series, `|g_l| ≤ 1/4`, `|W - 1| ≤ e^t B_d` with zero root marginals, and the smoothed
ratios `P_t (g₁)₊`, `P_t (W - (g₁)₊)` are within the truncation error plus the negative-part
error of `F₁` and `1 - F_c`. -/
private theorem auxSamp_cell_bounds {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M t θ H₀ Babs Bd : ℝ} {J : ℕ} (hM : 0 < M) (ht : 0 ≤ t) (het : Real.exp t ≤ 3)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hH : 0 ≤ H₀) {F₁ Fc : (Option κ → ℝ) → ℝ}
    (hF₁ : ∀ n : ℕ, ContDiff ℝ n F₁) (hFc : ∀ n : ℕ, ContDiff ℝ n Fc)
    (hcs₁ : HasCompactSupport F₁) (hcsc : HasCompactSupport Fc) (hF₁0 : ∀ y, 0 ≤ F₁ y)
    (hFc0 : ∀ y, 0 ≤ Fc y)
    (h0 : ∀ y, ∫ s, (F₁ (Function.update y none s) - Fc (Function.update y none s)) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0)
    (hA₁ : ∀ j ≤ J + 1, ∀ y, |(ouGen M)^[j] F₁ y| ≤ Babs)
    (hAc : ∀ j ≤ J + 1, ∀ y, |(ouGen M)^[j] Fc y| ≤ Babs)
    (hR₁ : ∀ j, 1 ≤ j → j ≤ J → ∀ y, |(ouGen M)^[j] F₁ y| ≤ H₀ * F₁ y ^ (1 - θ))
    (hRc : ∀ j, 1 ≤ j → j ≤ J → ∀ y, |(ouGen M)^[j] Fc y| ≤ H₀ * Fc y ^ (1 - θ))
    (hD : ∀ j ≤ J, ∀ y, |(ouGen M)^[j] (F₁ - Fc) y| ≤ Bd) (hBabs : 3 * Babs ≤ 1 / 4) :
    Continuous (revSeries M t J F₁) ∧ Continuous (revSeries M t J Fc) ∧
      (∀ y, |revSeries M t J F₁ y| ≤ 1 / 4) ∧ (∀ y, |revSeries M t J Fc y| ≤ 1 / 4) ∧
      (∀ y s, |aux_W (revSeries M t J F₁) (revSeries M t J Fc) (Function.update y none s) - 1|
        ≤ Real.exp t * Bd) ∧
      (∀ y, ∫ s, (aux_W (revSeries M t J F₁) (revSeries M t J Fc)
        (Function.update y none s) - 1) * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0) ∧
      (∀ y, |ouSemigroup M t (fun y => max (revSeries M t J F₁ y) 0) y - F₁ y| ≤
        t ^ (J + 1) / ((J + 1).factorial : ℝ) * Babs + (t * Real.exp t * H₀) ^ θ⁻¹) ∧
      ∀ y, |ouSemigroup M t (fun y => aux_W (revSeries M t J F₁) (revSeries M t J Fc) y -
        max (revSeries M t J F₁ y) 0) y - (1 - Fc y)| ≤
        t ^ (J + 1) / ((J + 1).factorial : ℝ) * Babs + (t * Real.exp t * H₀) ^ θ⁻¹ := by
  have hF₁' : ContDiff ℝ (⊤ : ℕ∞) F₁ := contDiff_infty.mpr hF₁
  have hFc' : ContDiff ℝ (⊤ : ℕ∞) Fc := contDiff_infty.mpr hFc
  have hBabs0 : 0 ≤ Babs := (abs_nonneg _).trans (hA₁ 0 (by omega) 0)
  have hc₁ := auxSamp_rev_cont M t J hF₁'
  have hcc := auxSamp_rev_cont M t J hFc'
  have hb : ∀ {F : (Option κ → ℝ) → ℝ}, (∀ j ≤ J + 1, ∀ y, |(ouGen M)^[j] F y| ≤ Babs) →
      ∀ y, |revSeries M t J F y| ≤ 1 / 4 := fun hA y => by
    have := rev_series_abs M t Babs J ht _ (fun j hj y => hA j (by omega) y) y
    nlinarith
  have hW : ∀ z, aux_W (revSeries M t J F₁) (revSeries M t J Fc) z - 1 =
      revSeries M t J (F₁ - Fc) z := fun z => by
    rw [← auxSamp_rev_sub M t J hF₁' hFc' z, aux_W]; ring
  have hη₂ : 0 ≤ (t * Real.exp t * H₀) ^ θ⁻¹ :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg ht (Real.exp_pos t).le) hH) _
  obtain ⟨r1, -, r3⟩ := rev_flow M t θ H₀ Babs J hM ht hθ hθ1 hH F₁ hF₁ hcs₁ hF₁0
    (hA₁ (J + 1) le_rfl) hR₁
  obtain ⟨rc1, -, -⟩ := rev_flow M t θ H₀ Babs J hM ht hθ hθ1 hH Fc hFc hcsc hFc0
    (hAc (J + 1) le_rfl) hRc
  have hg1 : ∀ y, |revSeries M t J F₁ y| ≤ 1 := fun y => by linarith [hb hA₁ y]
  have hgc1 : ∀ y, |revSeries M t J Fc y| ≤ 1 := fun y => by linarith [hb hAc y]
  refine ⟨hc₁, hcc, hb hA₁, hb hAc, fun y s => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [hW]; exact rev_series_abs M t Bd J ht _ hD _
  · simp only [hW]
    exact auxSamp_rev_root hM t J (fun n => (hF₁ n).sub (hFc n)) (hcs₁.sub hcsc) h0 Bd hD y
  · exact auxSamp_Pt_pos hM ht hη₂ hc₁.measurable hg1 r1 (fun y hy => (r3 y hy).2) y
  · exact auxSamp_Pt_neg hM ht hη₂ hc₁.measurable hcc.measurable hgc1 rc1
      (fun y hy => (r3 y hy).2) y

/-! ### The constants of §39.1.1–§39.1.2 -/

/-- The factor of the generator bound for `j ≤ J + 1` is at most `K^{J+1}`,
`K = C' (d + 1) (J + 2)²`. -/
private theorem auxSamp_pow_le {Cg C' d : ℝ} {j J : ℕ} (hj : j ≤ J + 1) (hCg : 0 < Cg)
    (hC' : Cg ≤ C') (h1 : 1 ≤ C') (hd : 0 ≤ d) :
    (Cg * (d + 1) * (1 + (j : ℝ)) ^ 2) ^ j ≤ (C' * (d + 1) * ((J : ℝ) + 2) ^ 2) ^ (J + 1) := by
  have hjJ : (1 + (j : ℝ)) ≤ (J : ℝ) + 2 := by
    have : (j : ℝ) ≤ J + 1 := by exact_mod_cast hj
    linarith
  have hbase : Cg * (d + 1) * (1 + (j : ℝ)) ^ 2 ≤ C' * (d + 1) * ((J : ℝ) + 2) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hC' (by linarith))
      (pow_le_pow_left₀ (by positivity) hjJ 2) (by positivity) (by positivity)
  have hK1 : 1 ≤ C' * (d + 1) * ((J : ℝ) + 2) ^ 2 := by
    have h2 : (1 : ℝ) ≤ ((J : ℝ) + 2) ^ 2 := by nlinarith [(J.cast_nonneg : (0 : ℝ) ≤ J)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (by linarith)) h2
  exact (pow_le_pow_left₀ (by positivity) hbase j).trans (pow_le_pow_right₀ hK1 hj)

/-- `K^{J+1} ≤ e^{ε₁ P/Λ}` for `K = C' (d + 1) (J + 2)²`, `d ≤ 522 L_c²`, `J ≤ 30000 Λ + 1`,
`Λ = log M`, once `375025 L_c² Λ ≤ ε₁ P/Λ` and `C' · 2089 · 30003² ≤ M`. -/
private theorem auxSamp_K_bound {M C' d Lc Λ ε₁ P : ℝ} {J : ℕ} (hM : 1 ≤ M) (hC' : 1 ≤ C')
    (hMC : C' * 2089 * 30003 ^ 2 ≤ M) (hd0 : 0 ≤ d) (hd : d ≤ 522 * Lc ^ 2) (hLc0 : 0 ≤ Lc)
    (hLc : Lc ≤ 2 * M) (hΛ : Λ = Real.log M) (hΛ1 : 1 ≤ Λ) (hΛM : Λ ≤ M)
    (hΛL : Λ ≤ 5 / 2 * Lc ^ 2) (hJ : (J : ℝ) ≤ 30000 * Λ + 1)
    (hc : 375025 * Lc ^ 2 * Λ ≤ ε₁ * P / Λ) :
    (C' * (d + 1) * ((J : ℝ) + 2) ^ 2) ^ (J + 1) ≤ Real.exp (ε₁ * P / Λ) := by
  have hM0 : 0 < M := by linarith
  have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
  have hd1 : d + 1 ≤ 2089 * M ^ 2 := by nlinarith
  have hJ2 : (J : ℝ) + 2 ≤ 30003 * M := by nlinarith
  have hK : C' * (d + 1) * ((J : ℝ) + 2) ^ 2 ≤ M ^ 5 := by
    calc C' * (d + 1) * ((J : ℝ) + 2) ^ 2 ≤ C' * (2089 * M ^ 2) * (30003 * M) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd1 (by linarith))
            (pow_le_pow_left₀ (by positivity) hJ2 2) (by positivity) (by positivity)
      _ = (C' * 2089 * 30003 ^ 2) * M ^ 4 := by ring
      _ ≤ M * M ^ 4 := mul_le_mul_of_nonneg_right hMC (by positivity)
      _ = M ^ 5 := by ring
  have hM5 : (M ^ 5) ^ (J + 1) = Real.exp (((5 * (J + 1) : ℕ) : ℝ) * Λ) := by
    rw [Real.exp_natCast_mul, hΛ, Real.exp_log hM0, ← pow_mul]
  have hexp : ((5 * (J + 1) : ℕ) : ℝ) * Λ ≤ ε₁ * P / Λ := by
    push_cast
    nlinarith
  calc (C' * (d + 1) * ((J : ℝ) + 2) ^ 2) ^ (J + 1) ≤ (M ^ 5) ^ (J + 1) :=
        pow_le_pow_left₀ (by positivity) hK _
    _ = _ := hM5
    _ ≤ Real.exp (ε₁ * P / Λ) := Real.exp_le_exp.2 hexp

/-- The constants and the reverse-flow estimates of §39.1.1–§39.1.2 for one cell at a large
`M`: the transport defect `δ` and the per-cell error `η` with `6δ ≤ σ e^{-P+εP}`,
`2η ≤ 4 e^{-20000P}`, and the bounds on `g_l = S(F_l)` that the cell comparison needs. -/
private theorem auxSamp_package {ε ε₁ Cg M : ℝ} (hε : 0 < ε) (hε₁0 : 0 < ε₁)
    (hε₁ε : ε₁ ≤ ε / 4) (hε₁s : ε₁ ≤ 1 / 40) (hCg : 0 < Cg)
    (hgen : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℝ), 1 ≤ M →
      ∀ F : (ι → ℝ) → ℝ, (∀ n : ℕ, ContDiff ℝ n F) → tsupport F ⊆ {y | ∀ i, |y i| ≤ 1} →
      ∀ (j : ℕ) (y : ι → ℝ) (B : ℝ), (∀ k ≤ 2 * j, ‖iteratedFDeriv ℝ k F y‖ ≤ B) →
        |(ouGen M)^[j] F y| ≤ (Cg * (Fintype.card ι + 1) * (1 + j) ^ 2) ^ j * B)
    (hM144 : 144 ≤ M) (hMeps : (12 / ε) ^ 2 ≤ M) (hMC : max Cg 1 * 2089 * 30003 ^ 2 ≤ M)
    {F₁ Fc : CellCoord (cellSide M) → ℝ} (hF₁s : ∀ n : ℕ, ContDiff ℝ n F₁)
    (hFcs : ∀ n : ℕ, ContDiff ℝ n Fc) (hF₁supp : tsupport F₁ ⊆ {y | ∀ s, |y s| ≤ 1})
    (hFcsupp : tsupport Fc ⊆ {y | ∀ s, |y s| ≤ 1}) (hF₁0 : ∀ y, 0 ≤ F₁ y)
    (hFcb : ∀ y, 0 ≤ Fc y ∧ Fc y ≤ 1 / 2)
    (hroot0 : ∀ y, ∫ s, (F₁ (Function.update y none s) - Fc (Function.update y none s)) *
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0)
    (hder : ∀ k : ℕ, k ≤ derivOrder M → ∀ y,
      ‖iteratedFDeriv ℝ k F₁ y‖ ≤ Real.exp (-transP M + ε₁ * transP M) ∧
      ‖iteratedFDeriv ℝ k Fc y‖ ≤ Real.exp (-transP M + ε₁ * transP M) ∧
      ‖iteratedFDeriv ℝ k (F₁ - Fc) y‖ ≤ markProb M * Real.exp (-transP M + ε₁ * transP M) ∧
      ‖iteratedFDeriv ℝ k F₁ y‖ ≤
        Real.exp (ε₁ * transP M / Real.log M) * F₁ y ^ (1 - powerLoss M) ∧
      ‖iteratedFDeriv ℝ k Fc y‖ ≤
        Real.exp (ε₁ * transP M / Real.log M) * Fc y ^ (1 - powerLoss M))
    (hMr : M * reserveVar M ≤ 1 / 2) (ht0 : 0 < revTime M)
    (htMr : revTime M ≤ M * reserveVar M)
    (htrunc : revTime M ^ (revOrder M + 1) / ((revOrder M + 1).factorial : ℝ) *
      Real.exp (1 / 10 * transP M) ≤ Real.exp (-(20000 * transP M)))
    (hneg : (revTime M * Real.exp (revTime M) * Real.exp (1 / 10 * transP M / Real.log M)) ^
      (powerLoss M)⁻¹ ≤ Real.exp (-(40000 * transP M)))
    (hΛc : 375025 * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤
      ε₁ * transP M / Real.log M) :
    ∃ δ η : ℝ, 12 ≤ transP M ∧ 0 ≤ δ ∧ δ ≤ 1 / 2 ∧
      6 * δ ≤ markProb M * Real.exp (-transP M + ε * transP M) ∧
      2 * η ≤ 4 * Real.exp (-(20000 * transP M)) ∧
      Continuous (revSeries M (revTime M) (revOrder M) F₁) ∧
      Continuous (revSeries M (revTime M) (revOrder M) Fc) ∧
      (∀ y, |revSeries M (revTime M) (revOrder M) F₁ y| ≤ 1 / 4) ∧
      (∀ y, |revSeries M (revTime M) (revOrder M) Fc y| ≤ 1 / 4) ∧
      (∀ y s, |aux_W (revSeries M (revTime M) (revOrder M) F₁)
        (revSeries M (revTime M) (revOrder M) Fc) (Function.update y none s) - 1| ≤ δ) ∧
      (∀ y, ∫ s, (aux_W (revSeries M (revTime M) (revOrder M) F₁)
        (revSeries M (revTime M) (revOrder M) Fc) (Function.update y none s) - 1) *
          gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0) ∧
      (∀ y, |ouSemigroup M (revTime M)
        (fun y => max (revSeries M (revTime M) (revOrder M) F₁ y) 0) y - F₁ y| ≤ η) ∧
      (∀ y, |ouSemigroup M (revTime M)
        (fun y => aux_W (revSeries M (revTime M) (revOrder M) F₁)
          (revSeries M (revTime M) (revOrder M) Fc) y -
          max (revSeries M (revTime M) (revOrder M) F₁ y) 0) y - (1 - Fc y)| ≤ η) ∧
      ∀ y, 0 ≤ F₁ y ∧ F₁ y ≤ 1 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hC'1 : 1 ≤ max Cg 1 := le_max_right _ _
  -- the scales
  have hsqrtP : Real.sqrt M ≤ transP M := by
    rw [transP_eq_rpow hM0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hP12 : 12 ≤ transP M := by
    refine le_trans ?_ hsqrtP
    rw [show (12 : ℝ) = Real.sqrt (12 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hPε : 12 / ε ≤ transP M := by
    refine le_trans ?_ hsqrtP
    rw [← Real.sqrt_sq (div_pos (by norm_num : (0 : ℝ) < 12) hε).le]
    exact Real.sqrt_le_sqrt hMeps
  have hεP : 12 ≤ ε * transP M := by
    have := mul_le_mul_of_nonneg_left hPε hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hP0 : 0 < transP M := by linarith
  have hΛ1 : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]; linarith [Real.exp_one_lt_d9]
  have hΛM : Real.log M ≤ M := by linarith [Real.log_le_sub_one_of_pos hM0]
  have hθ0 : 0 < powerLoss M := by unfold powerLoss; positivity
  have hθ1 : powerLoss M < 1 := by
    unfold powerLoss; rw [inv_lt_one₀ (by positivity)]; linarith
  have hσ0 : 0 < markProb M := Real.exp_pos _
  have hσ1 : markProb M ≤ 1 := by unfold markProb; rw [Real.exp_le_one_iff]; linarith
  have hr0 : 0 < reserveVar M := Real.exp_pos _
  have het : Real.exp (revTime M) ≤ 3 :=
    (Real.exp_le_exp.2 (by linarith : revTime M ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have hLc : 1 ≤ cellSide M :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)).ne'
  have hLcM : (cellSide M : ℝ) ≤ 2 * M := by
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le (1 / 5 : ℝ))
    have h2 : M ^ (1 / 5 : ℝ) ≤ M := by
      calc M ^ (1 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        _ = M := Real.rpow_one M
    unfold cellSide; linarith
  obtain ⟨-, -, hd⟩ := cellDeriv_card_bounds (cellSide M) hLc
  have hJ : (revOrder M : ℝ) ≤ 30000 * Real.log M + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hKJ := auxSamp_K_bound (J := revOrder M) (ε₁ := ε₁) (P := transP M) hM1 hC'1 hMC
    (Nat.cast_nonneg _) hd (Nat.cast_nonneg _) hLcM rfl hΛ1 hΛM (cellDeriv_log_le_L2 hM0) hJ (by
      have h1 : 0 ≤ (cellSide M : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h2 : 0 ≤ (cellSide M : ℝ) ^ 2 * (cellSide M : ℝ) ^ (1 / 10 : ℝ) :=
        mul_nonneg (sq_nonneg _) h1
      nlinarith)
  set K := max Cg 1 * ((Fintype.card (CellSlot (cellSide M)) : ℝ) + 1) *
    ((revOrder M : ℝ) + 2) ^ 2 with hKdef
  have hK0 : 0 ≤ K ^ (revOrder M + 1) := by positivity
  -- supports and generator bounds
  have hbox : IsCompact {y : CellCoord (cellSide M) | ∀ s, |y s| ≤ 1} := by
    have : {y : CellCoord (cellSide M) | ∀ s, |y s| ≤ 1} =
        Set.univ.pi fun _ => Set.Icc (-1) 1 := by
      ext y
      simp only [Set.mem_univ_pi, Set.mem_Icc]
      exact ⟨fun h s => abs_le.1 (h s), fun h s => abs_le.2 (h s)⟩
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hcs₁ : HasCompactSupport F₁ := hbox.of_isClosed_subset (isClosed_tsupport _) hF₁supp
  have hcsc : HasCompactSupport Fc := hbox.of_isClosed_subset (isClosed_tsupport _) hFcsupp
  have hsuppD : tsupport (F₁ - Fc) ⊆ {y | ∀ s, |y s| ≤ 1} :=
    (tsupport_sub F₁ Fc).trans (Set.union_subset hF₁supp hFcsupp)
  have hsD : ∀ n : ℕ, ContDiff ℝ n (F₁ - Fc) := fun n => (hF₁s n).sub (hFcs n)
  have hgenK : ∀ {F : CellCoord (cellSide M) → ℝ}, (∀ n : ℕ, ContDiff ℝ n F) →
      tsupport F ⊆ {y | ∀ s, |y s| ≤ 1} → ∀ j ≤ revOrder M + 1, ∀ y (B : ℝ), 0 ≤ B →
      (∀ k ≤ derivOrder M, ‖iteratedFDeriv ℝ k F y‖ ≤ B) →
      |(ouGen M)^[j] F y| ≤ K ^ (revOrder M + 1) * B := by
    intro F hF hsupp j hj y B hB0 hB
    have := hgen (CellSlot (cellSide M)) M hM1 F hF hsupp j y B
      (fun k hk => hB k (by unfold derivOrder; omega))
    exact this.trans (mul_le_mul_of_nonneg_right
      (auxSamp_pow_le hj hCg (le_max_left _ _) hC'1 (Nat.cast_nonneg _)) hB0)
  have hA₁ : ∀ j ≤ revOrder M + 1, ∀ y, |(ouGen M)^[j] F₁ y| ≤
      K ^ (revOrder M + 1) * Real.exp (-transP M + ε₁ * transP M) := fun j hj y =>
    hgenK hF₁s hF₁supp j hj y _ (Real.exp_pos _).le fun k hk => (hder k hk y).1
  have hAc : ∀ j ≤ revOrder M + 1, ∀ y, |(ouGen M)^[j] Fc y| ≤
      K ^ (revOrder M + 1) * Real.exp (-transP M + ε₁ * transP M) := fun j hj y =>
    hgenK hFcs hFcsupp j hj y _ (Real.exp_pos _).le fun k hk => (hder k hk y).2.1
  have hR₁ : ∀ j, 1 ≤ j → j ≤ revOrder M → ∀ y, |(ouGen M)^[j] F₁ y| ≤
      K ^ (revOrder M + 1) * Real.exp (ε₁ * transP M / Real.log M) *
        F₁ y ^ (1 - powerLoss M) := fun j _ hj y =>
    (hgenK hF₁s hF₁supp j (by omega) y _
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hF₁0 y) _))
      fun k hk => (hder k hk y).2.2.2.1).trans (le_of_eq (by ring))
  have hRc : ∀ j, 1 ≤ j → j ≤ revOrder M → ∀ y, |(ouGen M)^[j] Fc y| ≤
      K ^ (revOrder M + 1) * Real.exp (ε₁ * transP M / Real.log M) *
        Fc y ^ (1 - powerLoss M) := fun j _ hj y =>
    (hgenK hFcs hFcsupp j (by omega) y _
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hFcb y).1 _))
      fun k hk => (hder k hk y).2.2.2.2).trans (le_of_eq (by ring))
  have hD : ∀ j ≤ revOrder M, ∀ y, |(ouGen M)^[j] (F₁ - Fc) y| ≤
      K ^ (revOrder M + 1) * (markProb M * Real.exp (-transP M + ε₁ * transP M)) :=
    fun j hj y => hgenK hsD hsuppD j (by omega) y _ (by positivity)
      fun k hk => (hder k hk y).2.2.1
  -- numerical bounds
  have hε₁Λ : ε₁ * transP M / Real.log M ≤ ε₁ * transP M :=
    div_le_self (by positivity) hΛ1
  have hexp6 : (25 : ℝ) ≤ Real.exp 6 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num); linarith
  have hhalf : Real.exp (-(transP M / 2)) ≤ 1 / 12 := by
    have h1 : Real.exp (-(transP M / 2)) * Real.exp (transP M / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp 6 ≤ Real.exp (transP M / 2) := Real.exp_le_exp.2 (by linarith)
    have h3 := Real.exp_pos (-(transP M / 2))
    nlinarith
  have hBabs : K ^ (revOrder M + 1) * Real.exp (-transP M + ε₁ * transP M) ≤
      Real.exp (-(transP M / 2)) := by
    calc K ^ (revOrder M + 1) * Real.exp (-transP M + ε₁ * transP M) ≤
        Real.exp (ε₁ * transP M / Real.log M) * Real.exp (-transP M + ε₁ * transP M) :=
          mul_le_mul_of_nonneg_right hKJ (Real.exp_pos _).le
      _ = Real.exp (ε₁ * transP M / Real.log M + (-transP M + ε₁ * transP M)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(transP M / 2)) := by
          have := mul_le_mul_of_nonneg_right hε₁s hP0.le
          exact Real.exp_le_exp.2 (by linarith)
  have hH0 : 0 ≤ K ^ (revOrder M + 1) * Real.exp (ε₁ * transP M / Real.log M) := by positivity
  have h3B : 3 * (K ^ (revOrder M + 1) * Real.exp (-transP M + ε₁ * transP M)) ≤ 1 / 4 := by
    linarith
  obtain ⟨hg₁c, hgcc, hg₁b, hgcb, hWb, hW0, hT1, hT2⟩ :=
    auxSamp_cell_bounds (κ := ↥(punctSet (cellSide M)) ⊕ LayerIdx (80 * cellSide M - 12))
      (M := M) (t := revTime M) (θ := powerLoss M)
      (H₀ := K ^ (revOrder M + 1) * Real.exp (ε₁ * transP M / Real.log M))
      (Babs := K ^ (revOrder M + 1) * Real.exp (-transP M + ε₁ * transP M))
      (Bd := K ^ (revOrder M + 1) * (markProb M * Real.exp (-transP M + ε₁ * transP M)))
      (J := revOrder M) (F₁ := F₁) (Fc := Fc) hM0 ht0.le het hθ0 hθ1 hH0 hF₁s hFcs hcs₁ hcsc
      hF₁0 (fun y => (hFcb y).1) hroot0 hA₁ hAc hR₁ hRc hD h3B
  set g₁ := revSeries M (revTime M) (revOrder M) F₁ with hg₁def
  set gc := revSeries M (revTime M) (revOrder M) Fc with hgcdef
  -- the root transport
  have hBdB : K ^ (revOrder M + 1) * (markProb M * Real.exp (-transP M + ε₁ * transP M)) ≤
      K ^ (revOrder M + 1) * Real.exp (-transP M + ε₁ * transP M) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le hσ1) hK0
  have hδ0 : 0 ≤ Real.exp (revTime M) *
      (K ^ (revOrder M + 1) * (markProb M * Real.exp (-transP M + ε₁ * transP M))) := by
    positivity
  have hδ2 : Real.exp (revTime M) *
      (K ^ (revOrder M + 1) * (markProb M * Real.exp (-transP M + ε₁ * transP M))) ≤ 1 / 2 := by
    have := mul_le_mul het hBdB (by positivity) (by norm_num)
    linarith
  have hWc : Continuous (aux_W g₁ gc) := (continuous_const.add hg₁c).sub hgcc
  have hTm := auxSamp_T_meas hM0 hδ2 hWc hWb hW0
  have hqm : Measurable (aux_Q g₁ gc) :=
    (hg₁c.measurable.max measurable_const).div hWc.measurable
  have hΔ : 6 * (Real.exp (revTime M) *
      (K ^ (revOrder M + 1) * (markProb M * Real.exp (-transP M + ε₁ * transP M)))) ≤
      markProb M * Real.exp (-transP M + ε * transP M) := by
    have hK' : K ^ (revOrder M + 1) ≤ Real.exp (ε₁ * transP M) :=
      hKJ.trans (Real.exp_le_exp.2 hε₁Λ)
    have e1 : Real.exp (ε₁ * transP M) * Real.exp (-transP M + ε₁ * transP M) =
        Real.exp (-transP M + 2 * ε₁ * transP M) := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-transP M + ε * transP M) =
        Real.exp (-transP M + 2 * ε₁ * transP M) * Real.exp ((ε - 2 * ε₁) * transP M) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp 6 ≤ Real.exp ((ε - 2 * ε₁) * transP M) := by
      have := mul_le_mul_of_nonneg_right hε₁ε hP0.le
      exact Real.exp_le_exp.2 (by linarith)
    have hE0 := Real.exp_pos (-transP M + 2 * ε₁ * transP M)
    calc 6 * (Real.exp (revTime M) *
          (K ^ (revOrder M + 1) * (markProb M * Real.exp (-transP M + ε₁ * transP M)))) ≤
        6 * (3 * (Real.exp (ε₁ * transP M) *
          (markProb M * Real.exp (-transP M + ε₁ * transP M)))) := by gcongr
      _ = 18 * markProb M * (Real.exp (ε₁ * transP M) *
          Real.exp (-transP M + ε₁ * transP M)) := by ring
      _ = 18 * markProb M * Real.exp (-transP M + 2 * ε₁ * transP M) := by rw [e1]
      _ ≤ markProb M * (Real.exp (-transP M + 2 * ε₁ * transP M) *
          Real.exp ((ε - 2 * ε₁) * transP M)) := by
          have h18 : (18 : ℝ) ≤ Real.exp ((ε - 2 * ε₁) * transP M) := by linarith
          have := mul_le_mul_of_nonneg_left h18 (mul_nonneg hσ0.le hE0.le)
          linarith
      _ = markProb M * Real.exp (-transP M + ε * transP M) := by rw [e2]
  -- the error terms
  have hη₁ : revTime M ^ (revOrder M + 1) / ((revOrder M + 1).factorial : ℝ) *
      (K ^ (revOrder M + 1) * Real.exp (-transP M + ε₁ * transP M)) ≤
      Real.exp (-(20000 * transP M)) :=
    le_trans (mul_le_mul_of_nonneg_left (hBabs.trans (Real.exp_le_exp.2 (by linarith)))
      (div_nonneg (pow_nonneg ht0.le _) (Nat.cast_nonneg _))) htrunc
  have hH0le : K ^ (revOrder M + 1) * Real.exp (ε₁ * transP M / Real.log M) ≤
      Real.exp (1 / 10 * transP M / Real.log M) := by
    have hPΛ : 0 ≤ transP M / Real.log M := by positivity
    calc K ^ (revOrder M + 1) * Real.exp (ε₁ * transP M / Real.log M) ≤
        Real.exp (ε₁ * transP M / Real.log M) * Real.exp (ε₁ * transP M / Real.log M) :=
          mul_le_mul_of_nonneg_right hKJ (Real.exp_pos _).le
      _ = Real.exp (2 * ε₁ * (transP M / Real.log M)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (1 / 10 * transP M / Real.log M) := by
          rw [mul_div_assoc]
          have := mul_le_mul_of_nonneg_right (by linarith : 2 * ε₁ ≤ 1 / 10) hPΛ
          exact Real.exp_le_exp.2 (by linarith)
  have hη₂ : (revTime M * Real.exp (revTime M) *
      (K ^ (revOrder M + 1) * Real.exp (ε₁ * transP M / Real.log M))) ^ (powerLoss M)⁻¹ ≤
      Real.exp (-(40000 * transP M)) :=
    le_trans (Real.rpow_le_rpow (mul_nonneg (mul_nonneg ht0.le (Real.exp_pos _).le) hH0)
      (mul_le_mul_of_nonneg_left hH0le (mul_nonneg ht0.le (Real.exp_pos _).le))
      (inv_nonneg.2 hθ0.le)) hneg
  have hF₁b : ∀ y, 0 ≤ F₁ y ∧ F₁ y ≤ 1 := fun y => by
    have h := (hder 0 (Nat.zero_le _) y).1
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have h1 : Real.exp (-transP M + ε₁ * transP M) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hε₁s hP0.le
      rw [Real.exp_le_one_iff]; linarith
    exact ⟨hF₁0 y, (le_abs_self _).trans (h.trans h1)⟩
  have h40 : Real.exp (-(40000 * transP M)) ≤ Real.exp (-(20000 * transP M)) :=
    Real.exp_le_exp.2 (by linarith)
  refine ⟨_, _, hP12, hδ0, hδ2, hΔ, ?_, hg₁c, hgcc, hg₁b, hgcb, hWb, hW0, hT1, hT2, hF₁b⟩
  linarith

/-- Lemma 24, item 1, with (39.3): on the auxiliary torus a measurable map of
the native variables (variance `M⁻¹ - r`) and coins gives a root correction `Δ` with
`‖Δ‖ ≤ σ e^{-P+εP}` on every input and strengths `σ 1_{marked}`; after a fresh increment of
variance `r` the law is within `V_* e^{-10000P}` of the exposed law at time zero, in total
variation. -/
theorem aux_sampling {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc → ∀ (L : ℕ) [NeZero L], L = auxSide M → ∀ c₀ : Site L,
      ∃ Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ), Measurable Φ ∧
        (∀ w z, (Φ w).1 z ≠ 0 → z ∈ candSet L (candPeriod M) c₀) ∧
        (∀ w z, |(Φ w).1 z| ≤ markProb M * Real.exp (-transP M + ε * transP M)) ∧
        (∀ w z, (Φ w).2 z = 0 ∨ (z ∈ candSet L (candPeriod M) c₀ ∧ (Φ w).2 z = markProb M)) ∧
        ∀ S : Set ((Site L → ℝ) × (Site L → ℝ)), MeasurableSet S →
          |((((Measure.pi fun _ : Site L =>
                  gaussianReal 0 (Real.toNNReal (M⁻¹ - reserveVar M))).prod
                (Measure.pi fun _ : Site L => unifLaw (1 / 2))).prod
              (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal (reserveVar M)))).map
              (fun p => (p.1.1 + (Φ p.1).1 + p.2, (Φ p.1).2))).real S -
            (stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac (1, 0)).real S| ≤
          (auxSide M : ℝ) ^ 2 * Real.exp (-(10000 * transP M)) := by
  intro ε hε
  obtain ⟨ε₁, hε₁⟩ : ∃ x : ℝ, x = min ε (1 / 10) / 4 := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; exact div_pos (lt_min hε (by norm_num)) (by norm_num)
  have hε₁ε : ε₁ ≤ ε / 4 := by rw [hε₁]; linarith [min_le_left ε (1 / 10)]
  have hε₁s : ε₁ ≤ 1 / 40 := by rw [hε₁]; linarith [min_le_right ε (1 / 10)]
  obtain ⟨M₁, hM₁⟩ := branch_smooth hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb ε₁ hε₁0
  obtain ⟨Cg, hCg, hgen⟩ := gen_iter_bound
  obtain ⟨M₂, hM₂⟩ := scales_eventually 1 one_pos (1 / 10) (by norm_num) le_rfl
  obtain ⟨M₃, hM₃⟩ := scales_eventually 375025 (by norm_num) ε₁ hε₁0 (by linarith)
  refine ⟨max (max M₁ M₂) (max M₃ ((12 / ε) ^ 2 + 144 + max Cg 1 * 2089 * 30003 ^ 2)), ?_⟩
  intro M hM cc hcc L _ hL c₀
  have hMM₁ : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMM₂ : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMM₃ : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMbig : (12 / ε) ^ 2 + 144 + max Cg 1 * 2089 * 30003 ^ 2 ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hC'1 : 1 ≤ max Cg 1 := le_max_right _ _
  have hC'0 : 0 ≤ max Cg 1 * 2089 * 30003 ^ 2 := by positivity
  have hsq0 : 0 ≤ (12 / ε) ^ 2 := sq_nonneg _
  have hM144 : 144 ≤ M := by linarith
  have hMeps : (12 / ε) ^ 2 ≤ M := by linarith
  have hMC : max Cg 1 * 2089 * 30003 ^ 2 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨F₁, Fc, hF₁s, hFcs, hF₁ae, hFcae, hF₁supp, hFcsupp, hF₁0, hFcb, hroot0, hder⟩ :=
    hM₁ M hMM₁ cc hcc
  obtain ⟨-, hMr, ht0, htMr, -, hPL, -, -, -, htrunc, hneg⟩ := hM₂ M hMM₂
  obtain ⟨-, -, -, -, -, -, -, -, hΛc, -, -⟩ := hM₃ M hMM₃
  obtain ⟨δ, η, hP12, hδ0, hδ2, hΔ, hη, hg₁c, hgcc, hg₁b, hgcb, hWb, hW0, hT1, hT2, hF₁b⟩ :=
    auxSamp_package hε hε₁0 hε₁ε hε₁s hCg hgen hM144 hMeps hMC hF₁s hFcs hF₁supp hFcsupp hF₁0
      hFcb hroot0 hder hMr ht0 htMr htrunc hneg hΛc
  have hP0 : 0 < transP M := by linarith
  have hr0 : 0 < reserveVar M := Real.exp_pos _
  have hLc : 1 ≤ cellSide M :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)).ne'
  set g₁ := revSeries M (revTime M) (revOrder M) F₁ with hg₁def
  set gc := revSeries M (revTime M) (revOrder M) Fc with hgcdef
  have hWc : Continuous (aux_W g₁ gc) := (continuous_const.add hg₁c).sub hgcc
  have hTm := auxSamp_T_meas hM0 hδ2 hWc hWb hW0
  have hqm : Measurable (aux_Q g₁ gc) :=
    (hg₁c.measurable.max measurable_const).div hWc.measurable
  -- one cell
  have hF₁m : Measurable F₁ := (hF₁s 0).continuous.measurable
  have hFcm : Measurable Fc := (hFcs 0).continuous.measurable
  have hFcb' : ∀ y, 0 ≤ Fc y ∧ Fc y ≤ 1 := fun y => ⟨(hFcb y).1, by linarith [(hFcb y).2]⟩
  have hcell := fun A (hA : MeasurableSet A) => auxSamp_cell_tv hM0 hr0 hMr hδ0 hδ2 hF₁m hFcm
    hF₁b hFcb' hg₁c hgcc hg₁b hgcb hWb hW0 hT1 hT2 hA
  have := auxSamp_target_prob hM0 hF₁m hFcm hF₁b hFcb' hroot0
  have ha : Real.sqrt (1 - M * reserveVar M) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hPL' : candPeriod M ∣ L := by rw [hL]; exact hPL
  refine ⟨aux_phi L (cellSide M) (candPeriod M) c₀ M (Real.sqrt (1 - M * reserveVar M))
    (markProb M) g₁ gc, auxSamp_phi_meas c₀ M _ _ hTm hqm, ?_, ?_, ?_, ?_⟩
  · intro w z hz
    unfold aux_phi at hz
    by_contra h
    exact hz (by simp only [h, ↓reduceIte])
  · intro w z
    unfold aux_phi
    dsimp only
    split_ifs with hz
    · have ha0 : 0 < Real.sqrt (1 - M * reserveVar M) := Real.sqrt_pos.2 (by linarith)
      have ha1 : Real.sqrt (1 - M * reserveVar M) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith [mul_pos hM0 hr0])
      set a := Real.sqrt (1 - M * reserveVar M) with hadef
      set x : CellCoord (cellSide M) := fun s => w.1 (cellEmb L z (slotPlane (cellSide M) s)) / a
        with hx
      have hx0 : x none = w.1 z / a := by simp only [hx, auxSamp_emb_root]
      have hT : aux_T M (aux_W g₁ gc) x none =
          rootTransport M (fun s => aux_W g₁ gc (Function.update x none s)) (x none) := by
        unfold aux_T; rw [Function.update_self]
      have hq := (quantile_transport M _ hM0 hδ0 hδ2
        (fun s => aux_W g₁ gc (Function.update x none s))
        (hWc.comp (continuous_const.update none continuous_id)).measurable (hWb x) (hW0 x)).1
        (x none)
      have hπ : 4 * Real.sqrt (Real.pi / 2) ≤ 6 := by
        have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
        have h2 := Real.sqrt_nonneg (Real.pi / 2)
        nlinarith [Real.pi_le_four]
      have hsM : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
      rw [hT, show w.1 z = a * x none by rw [hx0]; field_simp, ← mul_sub, abs_mul,
        abs_of_pos ha0]
      refine le_trans (mul_le_mul ha1 hq (abs_nonneg _) zero_le_one) (le_trans ?_ hΔ)
      rw [one_mul]
      calc 4 * Real.sqrt (Real.pi / 2) * δ / Real.sqrt M ≤ 4 * Real.sqrt (Real.pi / 2) * δ :=
          div_le_self (mul_nonneg (by positivity) hδ0) hsM
        _ ≤ _ := mul_le_mul_of_nonneg_right hπ hδ0
    · rw [abs_zero]; unfold markProb; positivity
  · intro w z
    unfold aux_phi
    dsimp only
    split_ifs with h1 h2
    · exact Or.inr ⟨h1, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
  · intro S hS
    have h := auxSamp_assemble (L := L) (Lc := cellSide M) (P := candPeriod M) (σ := markProb M)
      hLc rfl hPL' c₀ hM0 hr0.le (by linarith) ha hTm hqm hF₁ae hFcae hcell hS
    have hcard : (Fintype.card (candSet L (candPeriod M) c₀) : ℝ) ≤ (auxSide M : ℝ) ^ 2 := by
      rw [Fintype.card_coe, ← hL]
      have h1 : (candSet L (candPeriod M) c₀).card ≤ L * L := by
        have := Finset.card_le_univ (candSet L (candPeriod M) c₀)
        rwa [Fintype.card_prod, ZMod.card] at this
      have h2 : ((candSet L (candPeriod M) c₀).card : ℝ) ≤ ((L * L : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [Nat.cast_mul] at h2
      nlinarith
    have h4 : 4 * Real.exp (-(20000 * transP M)) ≤ Real.exp (-(10000 * transP M)) := by
      have e : Real.exp (-(10000 * transP M)) =
          Real.exp (10000 * transP M) * Real.exp (-(20000 * transP M)) := by
        rw [← Real.exp_add]; ring_nf
      have h5 := Real.add_one_le_exp (10000 * transP M)
      have hE := Real.exp_pos (-(20000 * transP M))
      have h6 := mul_le_mul_of_nonneg_right h5 hE.le
      have h7 : 0 ≤ (10000 * transP M - 3) * Real.exp (-(20000 * transP M)) :=
        mul_nonneg (by linarith) hE.le
      rw [e]
      nlinarith [h6, h7]
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (hT1 0)
    refine h.trans (mul_le_mul hcard ?_ (by positivity) (by positivity))
    linarith

end Anderson2D.Sampling
