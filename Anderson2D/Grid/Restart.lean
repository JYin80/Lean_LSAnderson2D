module

public import Anderson2D.Grid.Freeze
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Restart of the node grid

Given the past at node `k`, the draws of the next `r` steps are i.i.d. standard Gaussian and
independent of the past; and the product bound for exponential moments along node blocks.
The product bound is the backward conditioning of Section 6.2.5 [sc-A16-4].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem restart_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- If `G` is independent of `X`, then the conditional expectation of `H (X, G)` given the
σ-algebra of `X` is the integral of `H (X, ·)` against the law of `G`. -/
private theorem restart_condExp_comap {Ω δ W : Type*} [MeasurableSpace Ω] [mδ : MeasurableSpace δ]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → δ} (hX : Measurable X) {G : Ω → W} (hG : Measurable G)
    (hind : Indep (mδ.comap X) (MeasurableSpace.comap G inferInstance) μ) (H : δ × W → ℝ)
    (hH : Measurable H) (hint : Integrable (fun ω => H (X ω, G ω)) μ) :
    μ[fun ω => H (X ω, G ω) | mδ.comap X] =ᵐ[μ] fun ω => ∫ w, H (X ω, w) ∂(μ.map G) := by
  have hκ : condDistrib G X μ =ᵐ[μ.map X] Kernel.const δ (μ.map G) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hG.aemeasurable ?_
    rw [Measure.compProd_const]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hG.aemeasurable).1
      ((IndepFun_iff_Indep X G μ).2 hind)
  refine (condExp_prod_ae_eq_integral_condDistrib hX hG.aemeasurable hH.stronglyMeasurable
    hint).trans ?_
  filter_upwards [ae_of_ae_map hX.aemeasurable hκ] with ω hω
  rw [hω, Kernel.const_apply]

/-- Multi-step freeze: given the past at node `k`, the draws of steps `k, …, k + r − 1` are
i.i.d. standard Gaussian and independent of the past. -/
theorem grid_restart (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k r : ℕ)
    (hkr : k + r ≤ n) {β : Type*} [MeasurableSpace β] (Y : GridSpace ι n Ωs → β)
    (hY : Measurable[gridPast k] Y) (f : β → (Fin r → ι → ℝ) → ℝ)
    (hf : Measurable (Function.uncurry f))
    (hint : Integrable (fun ω => f (Y ω) (fun i => drawAt ω (k + i))) (gridMeasure P)) :
    (gridMeasure P)[fun ω => f (Y ω) (fun i => drawAt ω (k + i)) | gridPast k] =ᵐ[gridMeasure P]
      fun ω => ∫ w, f (Y ω) w ∂(Measure.pi fun _ : Fin r => stdGauss ι) := by
  have : IsProbabilityMeasure (stdGauss ι) := restart_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have he : ∀ i : Fin r, k + (i : ℕ) < n := fun i => by omega
  set e : Fin r → Fin n := fun i => ⟨k + i, he i⟩ with hedef
  have heinj : Function.Injective e := fun i j h => by
    simp only [hedef, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  set G : GridSpace ι n Ωs → Fin r → ι → ℝ := fun ω i => drawAt ω (k + i) with hGdef
  have hGe : G = fun ω i => ω.2.1 (e i) := by
    funext ω i
    simp [hGdef, hedef, drawAt, he i]
  have hdraws : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 :=
    measurable_fst.comp measurable_snd
  have hres : Measurable fun (x : Fin n → ι → ℝ) (i : Fin r) => x (e i) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hG : Measurable G := by
    rw [hGe]
    exact hres.comp hdraws
  have hfut : Measurable[gridFuture k] G := by
    rw [hGe]
    refine @Measurable.of_eval _ _ _ (gridFuture k) _ _ fun i => ?_
    have h : MeasurableSpace.comap (fun ω : GridSpace ι n Ωs => ω.2.1 (e i)) inferInstance ≤
        gridFuture k :=
      le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le (e i) (Nat.le_add_right _ _) le_rfl))
    exact (comap_measurable _).mono h le_rfl
  have hind := indep_of_indep_of_le_right (gridFuture_indep P k) hfut.comap_le
  -- The block of draws has the product law.
  have hlaw : (gridMeasure P).map G = Measure.pi fun _ : Fin r => stdGauss ι := by
    have hfull : MeasurePreserving (fun ω : GridSpace ι n Ωs => ω.2.1) (gridMeasure P)
        (Measure.pi fun _ : Fin n => stdGauss ι) :=
      measurePreserving_fst.comp measurePreserving_snd
    have hcoord : iIndepFun (fun (j : Fin n) (x : Fin n → ι → ℝ) => x j)
        (Measure.pi fun _ : Fin n => stdGauss ι) :=
      iIndepFun_pi (μ := fun _ : Fin n => stdGauss ι) (X := fun _ x => x)
        fun _ => aemeasurable_id
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map
      fun i => (measurable_pi_apply (e i)).aemeasurable).1 (hcoord.precomp heinj)
    have heval : ∀ i, (Measure.pi fun _ : Fin n => stdGauss ι).map (fun x => x (e i)) =
        stdGauss ι := fun i => (measurePreserving_eval (fun _ : Fin n => stdGauss ι) (e i)).map_eq
    simp only [heval] at hmap
    rw [hGe, ← hmap, ← hfull.map_eq, Measure.map_map hres hdraws]
    rfl
  have hH : @Measurable (GridSpace ι n Ωs × (Fin r → ι → ℝ)) ℝ
      ((gridPast k).prod inferInstance) _ fun p => f (Y p.1) p.2 :=
    hf.comp ((hY.comp (@measurable_fst _ _ (gridPast k) _)).prodMk measurable_snd)
  have h := restart_condExp_comap (mδ := gridPast k) (X := id) (μ := gridMeasure P)
    (measurable_id'' (gridPast_le k)) hG (by rwa [MeasurableSpace.comap_id])
    (fun p => f (Y p.1) p.2) hH hint
  rw [MeasurableSpace.comap_id, hlaw] at h
  exact h

/-- If `Z ≥ 0` is integrable with `E[Z | m] ≤ 2`, then `∫ M Z ≤ 2 ∫ M` for every `m`-measurable
`M ≥ 0`. -/
private theorem restart_lintegral_mul_le {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ : Integrable Z μ)
    (h2 : μ[Z | m] ≤ᵐ[μ] fun _ => 2) {M : Ω → ℝ≥0∞} (hM : Measurable[m] M) :
    ∫⁻ ω, M ω * ENNReal.ofReal (Z ω) ∂μ ≤ 2 * ∫⁻ ω, M ω ∂μ := by
  have htrim : (μ.withDensity fun ω => ENNReal.ofReal (Z ω)).trim hm ≤ (2 : ℝ≥0∞) • μ.trim hm := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [trim_measurableSet_eq hm hs, smul_apply, trim_measurableSet_eq hm hs,
      withDensity_apply _ (hm s hs), smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal hZ.integrableOn (ae_of_all _ hZ0),
      ← setIntegral_condExp hm hZ hs]
    have h : ∫ ω in s, (μ[Z | m]) ω ∂μ ≤ ∫ _ in s, (2 : ℝ) ∂μ :=
      setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn h2
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
      ENNReal.ofReal_ofNat, mul_comm]
  have hM0 : Measurable M := hM.mono hm le_rfl
  calc ∫⁻ ω, M ω * ENNReal.ofReal (Z ω) ∂μ
      = ∫⁻ ω, M ω ∂(μ.withDensity fun ω => ENNReal.ofReal (Z ω)) := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hZ.aemeasurable.ennreal_ofReal
          hM0.aemeasurable]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, M ω ∂(μ.withDensity fun ω => ENNReal.ofReal (Z ω)).trim hm :=
        (lintegral_trim hm hM).symm
    _ ≤ ∫⁻ ω, M ω ∂((2 : ℝ≥0∞) • μ.trim hm) := lintegral_mono' htrim le_rfl
    _ = 2 * ∫⁻ ω, M ω ∂μ := by rw [lintegral_smul_measure, lintegral_trim hm hM, smul_eq_mul]

/-- Backward conditioning along node blocks `u₀ ≤ u₁ ≤ ⋯`: if `Y_i` is measurable for the past
at `u_{i+1}` and `E[e^{Y_i} | ℱ_{u_i}] ≤ 2`, then `E[e^{∑_{i<N} Y_i}] ≤ 2^N`. -/
theorem grid_expMoment_chain (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (u : ℕ → ℕ) (hu : Monotone u) (N : ℕ) (Y : ℕ → GridSpace ι n Ωs → ℝ)
    (hY : ∀ i, Measurable[gridPast (u (i + 1))] (Y i))
    (hint : ∀ i, Integrable (fun ω => Real.exp (Y i ω)) (gridMeasure P))
    (hmom : ∀ i < N, (gridMeasure P)[fun ω => Real.exp (Y i ω) | gridPast (u i)]
      ≤ᵐ[gridMeasure P] fun _ => 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, Y i ω)) ∂(gridMeasure P) ≤ 2 ^ N := by
  have : IsProbabilityMeasure (stdGauss ι) := restart_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  induction N with
  | zero => simp
  | succ N ih =>
    have hS : Measurable[gridPast (u N)] fun ω : GridSpace ι n Ωs =>
        ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, Y i ω)) := by
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
      refine Finset.measurable_sum _ fun i hi => ?_
      exact (hY i).mono (gridPast_mono (hu (Finset.mem_range.1 hi))) le_rfl
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range (N + 1), Y i ω)) ∂(gridMeasure P)
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, Y i ω)) *
            ENNReal.ofReal (Real.exp (Y N ω)) ∂(gridMeasure P) := by
          simp only [Finset.sum_range_succ, Real.exp_add,
            ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, Y i ω)) ∂(gridMeasure P) :=
          restart_lintegral_mul_le (gridPast_le (u N)) (fun _ => Real.exp_nonneg _) (hint N)
            (hmom N (Nat.lt_succ_self N)) hS
      _ ≤ 2 * 2 ^ N := by gcongr; exact ih fun i hi => hmom i (Nat.lt_succ_of_lt hi)
      _ = 2 ^ (N + 1) := (pow_succ' 2 N).symm

end Anderson2D.Grid
