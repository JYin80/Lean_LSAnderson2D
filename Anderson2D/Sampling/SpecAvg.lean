module

public import Anderson2D.Sampling.Exposed
public import Anderson2D.Scatter.Physical
public import Anderson2D.Scatter.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Spectral averaging, (37.9)

Domination of a law at one site by an independent Gaussian coordinate, the Poisson-integral
bound on the diagonal resolvent, the Hilbert–Schmidt bound for the regularized scattering matrix,
and (37.9) for the exposed law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

section MeasureFacts

/-- A product measure is monotone in its first factor. -/
private theorem sa_prod_le_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ μ' : Measure α} [SFinite μ] [SFinite μ'] (ν : Measure β) [SFinite ν] (h : μ ≤ μ') :
    μ.prod ν ≤ μ'.prod ν := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.prod_apply_symm hs, Measure.prod_apply_symm hs]
  exact lintegral_mono fun y => h _

/-- A product measure is monotone in its second factor. -/
private theorem sa_prod_le_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {ν ν' : Measure β} [SFinite ν] [SFinite ν'] (h : ν ≤ ν') :
    μ.prod ν ≤ μ.prod ν' := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.prod_apply hs, Measure.prod_apply hs]
  exact lintegral_mono fun x => h _

/-- Exchange of the last two factors of a triple product. -/
private theorem sa_prod_right_comm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν]
    [SFinite τ] :
    ((μ.prod ν).prod τ).map (fun p => ((p.1.1, p.2), p.1.2)) = (μ.prod τ).prod ν := by
  have h1 := measurePreserving_prodAssoc μ ν τ
  have h2 : MeasurePreserving (Prod.map id Prod.swap) (μ.prod (ν.prod τ)) (μ.prod (τ.prod ν)) :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have h3 := (measurePreserving_prodAssoc μ τ ν).symm
  have h := (h3.comp h2).comp h1
  rw [← h.map_eq]
  rfl

/-- The `lmarginal` over a set of indices depends only on the measures at those indices. -/
private theorem sa_lmarginal_congr {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    {μ ν : ι → Measure X} (s : Finset ι) (h : ∀ i ∈ s, μ i = ν i) (f : (ι → X) → ℝ≥0∞) :
    (∫⋯∫⁻_s, f ∂μ) = ∫⋯∫⁻_s, f ∂ν := by
  funext x
  simp only [lmarginal]
  congr 2
  funext i
  exact h i i.property

/-- A product measure is monotone in its factors. -/
private theorem sa_pi_le_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ ν : ι → Measure X} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  classical
  rcases isEmpty_or_nonempty (ι → X) with hE | ⟨⟨x₀⟩⟩
  · rw [Measure.le_iff]
    intro s _
    simp [Set.eq_empty_of_isEmpty s]
  have key : ∀ (S : Finset ι) (f : (ι → X) → ℝ≥0∞), Measurable f → ∀ x,
      (∫⋯∫⁻_S, f ∂μ) x ≤ (∫⋯∫⁻_S, f ∂ν) x := by
    intro S
    induction S using Finset.induction with
    | empty => intro f _ x; simp
    | insert i S hi ih =>
      intro f hf x
      rw [lmarginal_insert _ hf hi, lmarginal_insert _ hf hi]
      calc ∫⁻ xᵢ, (∫⋯∫⁻_S, f ∂μ) (Function.update x i xᵢ) ∂μ i
          ≤ ∫⁻ xᵢ, (∫⋯∫⁻_S, f ∂ν) (Function.update x i xᵢ) ∂μ i :=
            lintegral_mono fun y => ih f hf _
        _ ≤ ∫⁻ xᵢ, (∫⋯∫⁻_S, f ∂ν) (Function.update x i xᵢ) ∂ν i :=
            lintegral_mono' (h i) le_rfl
  rw [Measure.le_iff]
  intro s hs
  have hf : Measurable (s.indicator fun _ : ι → X => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_eq_lmarginal_univ x₀, lintegral_eq_lmarginal_univ x₀]
  exact key _ _ hf x₀

/-- Domination of one factor of a product measure by the image of `κ ⊗ g` under `j` gives a
domination of the product by the image of `(Π μ_{c ↦ κ}) ⊗ g` under the update of coordinate
`c`. -/
private theorem sa_pi_le_resample {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] (c : ι) (κ : Measure X)
    [SigmaFinite κ] (g : Measure Y) [SFinite g] {j : X × Y → X} (hj : Measurable j)
    (h : μ c ≤ (κ.prod g).map j) :
    Measure.pi μ ≤ ((Measure.pi (Function.update μ c κ)).prod g).map
      fun p => Function.update p.1 c (j (p.1 c, p.2)) := by
  have hupd : ∀ i, SigmaFinite (Function.update μ c κ i) := by
    intro i
    by_cases hi : i = c
    · subst hi; simp only [Function.update_self]; infer_instance
    · simp only [Function.update_of_ne hi]; infer_instance
  rcases isEmpty_or_nonempty (ι → X) with hE | ⟨⟨x₀⟩⟩
  · rw [Measure.le_iff]
    intro s _
    simp [Set.eq_empty_of_isEmpty s]
  have hΦ : Measurable fun p : (ι → X) × Y => Function.update p.1 c (j (p.1 c, p.2)) := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i = c
    · subst hi
      simp only [Function.update_self]
      exact hj.comp ((measurable_pi_apply i).comp measurable_fst |>.prodMk measurable_snd)
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst
  rw [Measure.le_iff]
  intro s hs
  have hpre : MeasurableSet ((fun p : (ι → X) × Y => Function.update p.1 c (j (p.1 c, p.2))) ⁻¹'
      s) := hΦ hs
  rw [Measure.map_apply hΦ hs, Measure.prod_apply hpre]
  have hfm : Measurable fun F => g (Prod.mk F ⁻¹' ((fun p : (ι → X) × Y =>
      Function.update p.1 c (j (p.1 c, p.2))) ⁻¹' s)) := measurable_measure_prodMk_left hpre
  have h1 : Measurable (s.indicator (1 : (ι → X) → ℝ≥0∞)) :=
    measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, lintegral_eq_lmarginal_univ x₀,
    lintegral_eq_lmarginal_univ x₀, lmarginal_erase' _ h1 (Finset.mem_univ c),
    lmarginal_erase' _ hfm (Finset.mem_univ c)]
  rw [sa_lmarginal_congr (μ := Function.update μ c κ) (ν := μ) _ (fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])]
  refine lmarginal_mono (fun x => ?_) x₀
  simp only [Function.update_self]
  have hupd_m : Measurable fun y : X => Function.update x c y := measurable_update x
  calc ∫⁻ y, s.indicator 1 (Function.update x c y) ∂μ c
      = μ c ((fun y => Function.update x c y) ⁻¹' s) := by
        rw [← lintegral_indicator_one (hupd_m hs)]
        rfl
    _ ≤ ((κ.prod g).map j) ((fun y => Function.update x c y) ⁻¹' s) := h _
    _ = (κ.prod g) ((fun p => Function.update x c (j p)) ⁻¹' s) := by
        rw [Measure.map_apply hj (hupd_m hs)]
        rfl
    _ = ∫⁻ y, g (Prod.mk y ⁻¹' ((fun p => Function.update x c (j p)) ⁻¹' s)) ∂κ :=
        Measure.prod_apply ((hupd_m.comp hj) hs)
    _ = ∫⁻ y, g (Prod.mk (Function.update x c y) ⁻¹' ((fun p : (ι → X) × Y =>
          Function.update p.1 c (j (p.1 c, p.2))) ⁻¹' s)) ∂κ := by
        refine lintegral_congr fun y => ?_
        congr 1
        ext r
        simp only [Set.mem_preimage, Function.update_idem, Function.update_self]

end MeasureFacts


section Poisson

/-- The `N(0, M⁻¹)` density is at most `√(M / 2π)`. -/
private theorem sa_gaussPDF_le {M : ℝ} (hM : 0 < M) (t : ℝ) :
    gaussianPDF 0 (Real.toNNReal M⁻¹) t ≤ ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi))) := by
  rw [gaussianPDF]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal, Real.coe_toNNReal _ (inv_nonneg.2 hM.le)]
  have he : Real.exp (-(t - 0) ^ 2 / (2 * M⁻¹)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < 2 * M⁻¹ := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (t - 0)]) this.le
  have hs : (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ = Real.sqrt (M / (2 * Real.pi)) := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
  rw [← hs]
  have : 0 ≤ (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  nlinarith

/-- `√(M / 2π) · π = √(π M / 2)`. -/
private theorem sa_sqrt_pi {M : ℝ} (hM : 0 < M) :
    Real.sqrt (M / (2 * Real.pi)) * Real.pi = Real.sqrt (Real.pi * M / 2) := by
  have hπ := Real.pi_pos
  rw [show Real.pi * M / 2 = M / (2 * Real.pi) * Real.pi ^ 2 by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hπ.le]

/-- The Poisson integral (§39.1): for complex `β, d` and a real shift `s`, the Gaussian average
of `Im β / (d + (t + s) β)` over `t ~ N(0, M⁻¹)` is at most `π ‖ρ_λ‖_∞ = √(π M / 2)`. -/
private theorem sa_poisson {M : ℝ} (hM : 0 < M) (β d : ℂ) (s : ℝ) :
    ∫⁻ t, ENNReal.ofReal ((β / (d + ((t + s : ℝ) : ℂ) * β)).im)
        ∂gaussianReal 0 (Real.toNNReal M⁻¹) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi * M / 2)) := by
  rcases eq_or_ne β 0 with hβ | hβ
  · simp [hβ]
  set w : ℂ := d / β with hw
  have hform : ∀ t : ℝ, β / (d + ((t + s : ℝ) : ℂ) * β) = (((t + s : ℝ) : ℂ) + w)⁻¹ := by
    intro t
    rw [show d + ((t + s : ℝ) : ℂ) * β = β * (((t + s : ℝ) : ℂ) + w) by
      rw [hw]; field_simp; ring]
    exact div_mul_cancel_left₀ hβ _
  have him : ∀ t : ℝ, ((((t + s : ℝ) : ℂ) + w)⁻¹).im =
      -w.im / ((t + s + w.re) ^ 2 + w.im ^ 2) := by
    intro t
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    ring_nf
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  rw [gaussianReal_of_var_ne_zero 0 hv]
  refine (lintegral_withDensity_le_lintegral_mul _ (measurable_gaussianPDF 0 _) _).trans ?_
  simp only [Pi.mul_apply, hform, him]
  rcases le_or_gt 0 w.im with hwi | hwi
  · have h0 : ∀ t : ℝ, ENNReal.ofReal (-w.im / ((t + s + w.re) ^ 2 + w.im ^ 2)) = 0 := by
      intro t
      rw [ENNReal.ofReal_eq_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp [h0]
  set η : ℝ≥0 := Real.toNNReal (-w.im) with hη
  have hη0 : (η : ℝ) = -w.im := Real.coe_toNNReal _ (by linarith)
  have hηne : η ≠ 0 := by
    rw [hη, Ne, Real.toNNReal_eq_zero, not_le]; linarith
  have hcp : ∀ t : ℝ, -w.im / ((t + s + w.re) ^ 2 + w.im ^ 2) =
      Real.pi * cauchyPDFReal (-(s + w.re)) η t := by
    intro t
    rw [cauchyPDFReal_def, hη0]
    have hπ := Real.pi_pos
    have hpos : 0 < (t - -(s + w.re)) ^ 2 + (-w.im) ^ 2 := by nlinarith
    field_simp
    ring
  simp only [hcp]
  calc ∫⁻ t, gaussianPDF 0 (Real.toNNReal M⁻¹) t *
        ENNReal.ofReal (Real.pi * cauchyPDFReal (-(s + w.re)) η t)
      ≤ ∫⁻ t, ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi))) *
          (ENNReal.ofReal Real.pi * cauchyPDF (-(s + w.re)) η t) := by
        refine lintegral_mono fun t => ?_
        rw [cauchyPDF_def, ← ENNReal.ofReal_mul Real.pi_pos.le]
        gcongr
        exact sa_gaussPDF_le hM t
    _ = ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi))) * ENNReal.ofReal Real.pi := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_cauchyPDF_eq_one _ hηne,
          mul_one]
    _ = ENNReal.ofReal (Real.sqrt (Real.pi * M / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), sa_sqrt_pi hM]

end Poisson

section RankOne

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal entry of the inverse of `A + u e_x e_xᵀ` (Cramer's rule): the cofactor
`det (A with row x replaced by e_x)` over `det A + u` times that cofactor. -/
private theorem sa_inv_rank_one (A : Matrix n n ℂ) (x : n) (u : ℂ) :
    (A + Matrix.diagonal (Pi.single x u))⁻¹ x x =
      (A.updateRow x (Pi.single x 1)).det /
        (A.det + u * (A.updateRow x (Pi.single x 1)).det) := by
  have hA : A + Matrix.diagonal (Pi.single x u) = A.updateRow x (A x + u • Pi.single x 1) := by
    ext i j
    by_cases hi : i = x
    · subst hi
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · simp [Matrix.updateRow_apply, hi, Matrix.diagonal_apply]
  have hdet : (A + Matrix.diagonal (Pi.single x u)).det =
      A.det + u * (A.updateRow x (Pi.single x 1)).det := by
    rw [hA, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, hdet, hA, Matrix.updateRow_idem,
    Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]

end RankOne

section SiteAverage

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Changing the potential at `x` adds a diagonal entry at `x` to the argument of `G_ξ`. -/
private theorem sa_scatArg_update (H : Matrix (Site N) (Site N) ℝ) (v : Site N → ℝ) (x : Site N)
    (u : ℝ) (a : Site N → ℝ) (E ξ : ℝ) :
    scatArg (H + Matrix.diagonal (Function.update v x u)) a E ξ =
      scatArg (H + Matrix.diagonal (Function.update v x 0)) a E ξ +
        Matrix.diagonal (Pi.single x (u : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = x
    · subst hi; simp [scatArg]; ring
    · simp [scatArg, hi]
  · simp [scatArg, hij]

/-- Domination at a site `x`: the joint law of (potential, other data) is at most a measure of
mass `K` under which the coordinate at `x` is an independent `N(0, M⁻¹)` variable plus a
translation drawn with the other data. -/
def SiteDominated {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] (μ : Measure ((ι → ℝ) × α))
    (M K : ℝ) (x : ι) : Prop :=
  ∃ ν : Measure (((ι → ℝ) × α) × ℝ), IsFiniteMeasure ν ∧ ν Set.univ ≤ ENNReal.ofReal K ∧
    μ ≤ (ν.prod (gaussianReal 0 (Real.toNNReal M⁻¹))).map
      fun p => (Function.update p.1.1.1 x (p.2 + p.1.2), p.1.1.2)

/-- The Poisson integral bound of §39.1 for an arbitrary real matrix, damping and `ξ`. -/
private theorem sa_site_average {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]
    (H₀ : Matrix (Site N) (Site N) ℝ) (dmp : α → Site N → ℝ) (E ξ M K : ℝ) (hM : 0 < M)
    (μ : Measure ((Site N → ℝ) × α)) (x : Site N) (hdom : SiteDominated μ M K x) :
    ∫⁻ w, ENNReal.ofReal ((scatResolvent (H₀ + Matrix.diagonal w.1) (dmp w.2) E ξ x x).im) ∂μ ≤
      ENNReal.ofReal (K * Real.sqrt (Real.pi * M / 2)) := by
  obtain ⟨ν, -, hmass, hle⟩ := hdom
  have hT : Measurable fun p : (((Site N → ℝ) × α) × ℝ) × ℝ =>
      (Function.update p.1.1.1 x (p.2 + p.1.2), p.1.1.2) := by
    refine Measurable.prodMk ?_ (measurable_snd.comp (measurable_fst.comp measurable_fst))
    refine Measurable.of_eval fun z => ?_
    by_cases hz : z = x
    · subst hz
      simp only [Function.update_self]
      exact measurable_snd.add (measurable_snd.comp measurable_fst)
    · simp only [Function.update_of_ne hz]
      exact (measurable_pi_apply z).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  set F : (Site N → ℝ) × α → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((scatResolvent (H₀ + Matrix.diagonal w.1) (dmp w.2) E ξ x x).im) with hF
  have inner : ∀ q : ((Site N → ℝ) × α) × ℝ,
      ∫⁻ r, F (Function.update q.1.1 x (r + q.2), q.1.2) ∂gaussianReal 0 (Real.toNNReal M⁻¹) ≤
        ENNReal.ofReal (Real.sqrt (Real.pi * M / 2)) := by
    intro q
    set A₀ := scatArg (H₀ + Matrix.diagonal (Function.update q.1.1 x 0)) (dmp q.1.2) E ξ
    have hval : ∀ r : ℝ, F (Function.update q.1.1 x (r + q.2), q.1.2) =
        ENNReal.ofReal (((A₀.updateRow x (Pi.single x 1)).det /
          (A₀.det + ((r + q.2 : ℝ) : ℂ) * (A₀.updateRow x (Pi.single x 1)).det)).im) := by
      intro r
      simp only [hF, scatResolvent_eq, sa_scatArg_update H₀ q.1.1 x (r + q.2), sa_inv_rank_one]
      rfl
    simp only [hval]
    exact sa_poisson hM _ _ q.2
  calc ∫⁻ w, F w ∂μ
      ≤ ∫⁻ w, F w ∂((ν.prod (gaussianReal 0 (Real.toNNReal M⁻¹))).map
          fun p => (Function.update p.1.1.1 x (p.2 + p.1.2), p.1.1.2)) :=
        lintegral_mono' hle le_rfl
    _ ≤ ∫⁻ p, F (Function.update p.1.1.1 x (p.2 + p.1.2), p.1.1.2)
          ∂(ν.prod (gaussianReal 0 (Real.toNNReal M⁻¹))) := lintegral_map_le _ hT.aemeasurable
    _ ≤ ∫⁻ q, ∫⁻ r, F (Function.update q.1.1 x (r + q.2), q.1.2)
          ∂gaussianReal 0 (Real.toNNReal M⁻¹) ∂ν := lintegral_prod_le _
    _ ≤ ∫⁻ _q, ENNReal.ofReal (Real.sqrt (Real.pi * M / 2)) ∂ν := lintegral_mono inner
    _ = ENNReal.ofReal (Real.sqrt (Real.pi * M / 2)) * ν Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi * M / 2)) * ENNReal.ofReal K := by gcongr
    _ = ENNReal.ofReal (K * Real.sqrt (Real.pi * M / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]

/-- The Poisson integral of §39.1 behind (37.9): under domination of mass `K` at
`x`, `E (Im G_ξ)_{xx} ≤ K π ‖ρ_λ‖_∞ = K √(π M/2)` for every damping, `ξ ≥ 0`. -/
theorem site_average {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]
    (H₀ : Matrix (Site N) (Site N) ℝ) (hH : H₀ᵀ = H₀) (dmp : α → Site N → ℝ)
    (hdmp : ∀ a i, 0 ≤ dmp a i) (E ξ M K : ℝ) (hξ : 0 ≤ ξ) (hM : 0 < M)
    (μ : Measure ((Site N → ℝ) × α)) (x : Site N) (hdom : SiteDominated μ M K x) :
    ∫⁻ w, ENNReal.ofReal ((scatResolvent (H₀ + Matrix.diagonal w.1) (dmp w.2) E ξ x x).im) ∂μ ≤
      ENNReal.ofReal (K * Real.sqrt (Real.pi * M / 2)) := by
  have _ := hH
  have _ := hdmp
  have _ := hξ
  exact sa_site_average H₀ dmp E ξ M K hM μ x hdom

end SiteAverage

section HS

variable {N : ℕ} [NeZero N]

/-- The imaginary part of the quadratic form of `Ĥ − E − iD − iξ` with `Ĥ` real symmetric:
`Im ⟨u, A u⟩ = −Σ_k (a_k + ξ) |u_k|²`. -/
private theorem sa_im_quad {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E ξ : ℝ) (u : Site N → ℂ) :
    (star u ⬝ᵥ (scatArg H a E ξ *ᵥ u)).im = -∑ k, (a k + ξ) * ‖u k‖ ^ 2 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have := congrFun (congrFun hH j) i
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star u ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ u).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm u u)
  have hs : star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star u ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ u) =
      ((∑ x, a x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hs, ht]
  simp only [Complex.sub_im, him', smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `Im G_{ii} = Σ_k (a_k + ξ) |G_{ki}|²` (Section 37.2.1, `Im G = G*(D + ξ)G`). -/
private theorem sa_im_diag {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E ξ : ℝ) (hU : IsUnit (scatArg H a E ξ).det) (i : Site N) :
    (scatResolvent H a E ξ i i).im = ∑ k, (a k + ξ) * ‖scatResolvent H a E ξ k i‖ ^ 2 := by
  set G := scatResolvent H a E ξ
  have hAG : scatArg H a E ξ * G = 1 := Matrix.mul_nonsing_inv _ hU
  have hcol : scatArg H a E ξ *ᵥ (fun k => G k i) = Pi.single i 1 := by
    funext j
    have := congrFun (congrFun hAG j) i
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.mulVec, dotProduct, this, Pi.single_apply]
  have h := sa_im_quad hH a E ξ (fun k => G k i)
  rw [hcol, dotProduct_single, mul_one, Pi.star_apply, Complex.star_def, Complex.conj_im] at h
  linarith

/-- `‖U G_δ w‖² ≤ (4δ)⁻¹ ‖w‖²` for `δ > 0`, from `Im ⟨u, A_δ u⟩ = −Σ (a_k + δ)|u_k|²`. -/
private theorem sa_col_bound {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ k, 0 ≤ a k) (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (w : Site N → ℂ) :
    ∑ k, a k * ‖(scatResolvent H a E δ *ᵥ w) k‖ ^ 2 ≤ (4 * δ)⁻¹ * ∑ k, ‖w k‖ ^ 2 := by
  set u := scatResolvent H a E δ *ᵥ w
  have hAG : scatArg H a E δ * scatResolvent H a E δ = 1 :=
    Matrix.mul_nonsing_inv _ (scatArg_isUnit hH ha E hδ)
  have hAu : scatArg H a E δ *ᵥ u = w := by
    simp only [u, Matrix.mulVec_mulVec, hAG, Matrix.one_mulVec]
  have h := sa_im_quad hH a E δ u
  rw [hAu] at h
  have h1 : -(star u ⬝ᵥ w).im ≤ ∑ k, ‖u k‖ * ‖w k‖ := by
    refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply, norm_mul, norm_star]
  have h2 : ∀ k, ‖u k‖ * ‖w k‖ ≤ δ * ‖u k‖ ^ 2 + (4 * δ)⁻¹ * ‖w k‖ ^ 2 := by
    intro k
    have h4 : 0 < 4 * δ := by positivity
    have := sq_nonneg (2 * δ * ‖u k‖ - ‖w k‖)
    rw [← sub_nonneg]
    have e : δ * ‖u k‖ ^ 2 + (4 * δ)⁻¹ * ‖w k‖ ^ 2 - ‖u k‖ * ‖w k‖ =
        (2 * δ * ‖u k‖ - ‖w k‖) ^ 2 / (4 * δ) := by
      field_simp; ring
    rw [e]; positivity
  have h3 : ∑ k, (a k + δ) * ‖u k‖ ^ 2 ≤ ∑ k, (δ * ‖u k‖ ^ 2 + (4 * δ)⁻¹ * ‖w k‖ ^ 2) := by
    linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  linarith

/-- The second bound of (37.9) pointwise: `‖S_δ - S_0‖²_HS ≤ 4 δ Tr Im G_0`. -/
theorem hs_regularizer {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ) (hH : Hᵀ = H)
    (a : Site N → ℝ) (ha : ∀ i, 0 ≤ a i) (E δ : ℝ) (hδ : 0 < δ)
    (hU : IsUnit (scatArg H a E 0).det) :
    ∑ i, ∑ j, ‖(scatMatrix H a E δ - scatMatrix H a E 0) i j‖ ^ 2 ≤
      4 * δ * ∑ i, (scatResolvent H a E 0 i i).im := by
  set G₀ := scatResolvent H a E 0 with hG₀
  set Gδ := scatResolvent H a E δ with hGδ
  have hA0 : scatArg H a E 0 * G₀ = 1 := Matrix.mul_nonsing_inv _ hU
  have hAδ : Gδ * scatArg H a E δ = 1 := Matrix.nonsing_inv_mul _ (scatArg_isUnit hH ha E hδ)
  have hdiff : scatArg H a E 0 = scatArg H a E δ + (Complex.I * δ) • 1 := by
    simp only [scatArg]; push_cast; module
  have hres : Gδ - G₀ = (Complex.I * δ) • (Gδ * G₀) := by
    have e1 : Gδ = Gδ * scatArg H a E 0 * G₀ := by rw [Matrix.mul_assoc, hA0, Matrix.mul_one]
    have e2 : G₀ = Gδ * scatArg H a E δ * G₀ := by rw [hAδ, Matrix.one_mul]
    calc Gδ - G₀ = Gδ * scatArg H a E 0 * G₀ - Gδ * scatArg H a E δ * G₀ := by
          rw [← e1, ← e2]
      _ = _ := by
          rw [hdiff, Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one]
  -- the symmetry of `G₀`
  have hA0t : (scatArg H a E 0)ᵀ = scatArg H a E 0 := by
    simp only [scatArg, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.diagonal_transpose, ← Matrix.transpose_map, hH]
  have hG₀t : ∀ i j, G₀ i j = G₀ j i := by
    intro i j
    have : G₀ᵀ = G₀ := by rw [hG₀, scatResolvent_eq, Matrix.transpose_nonsing_inv, hA0t]
    exact (congrFun (congrFun this j) i)
  set w : Site N → Site N → ℂ := fun j k => G₀ k j * ((Real.sqrt (a j) : ℝ) : ℂ) with hw
  have hentry : ∀ i j, ‖(scatMatrix H a E δ - scatMatrix H a E 0) i j‖ ^ 2 =
      4 * δ ^ 2 * (a i * ‖(Gδ *ᵥ w j) i‖ ^ 2) := by
    intro i j
    have e : (scatMatrix H a E δ - scatMatrix H a E 0) i j =
        (-(2 * δ : ℝ) : ℂ) * ((Real.sqrt (a i) : ℝ) : ℂ) * (Gδ *ᵥ w j) i := by
      have hd : scatMatrix H a E δ - scatMatrix H a E 0 = (2 * Complex.I) •
          (Matrix.diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) * (Gδ - G₀) *
            Matrix.diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ))) := by
        simp only [scatMatrix, ← hG₀, ← hGδ, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
        abel
      rw [hd, hres, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.smul_apply, Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, hw, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      linear_combination (2 * (Real.sqrt (a i) : ℂ) * (δ : ℂ) * Gδ i k * G₀ k j *
        (Real.sqrt (a j) : ℂ)) * Complex.I_mul_I
    rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < 2 * δ),
      mul_pow, mul_pow, Real.sq_sqrt (ha i)]
    ring
  have hcol : ∀ j, ∑ i, ‖(scatMatrix H a E δ - scatMatrix H a E 0) i j‖ ^ 2 ≤
      δ * ∑ k, a j * ‖G₀ j k‖ ^ 2 := by
    intro j
    have hb := sa_col_bound hH ha E hδ (w j)
    have hw2 : ∑ k, ‖w j k‖ ^ 2 = ∑ k, a j * ‖G₀ j k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw]
      simp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (ha j), hG₀t]
      ring
    rw [hw2] at hb
    calc ∑ i, ‖(scatMatrix H a E δ - scatMatrix H a E 0) i j‖ ^ 2
        = 4 * δ ^ 2 * ∑ i, a i * ‖(Gδ *ᵥ w j) i‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hentry i j
      _ ≤ 4 * δ ^ 2 * ((4 * δ)⁻¹ * ∑ k, a j * ‖G₀ j k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = δ * ∑ k, a j * ‖G₀ j k‖ ^ 2 := by field_simp
  have htr : ∑ i, (G₀ i i).im = ∑ j, ∑ k, a j * ‖G₀ j k‖ ^ 2 := by
    simp only [hG₀, sa_im_diag hH a E 0 hU, add_zero]
    rw [Finset.sum_comm]
  have hnn : 0 ≤ ∑ i, (G₀ i i).im := by
    rw [htr]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (ha j) (sq_nonneg _)
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, ‖(scatMatrix H a E δ - scatMatrix H a E 0) i j‖ ^ 2
      ≤ ∑ j, δ * ∑ k, a j * ‖G₀ j k‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = δ * ∑ i, (G₀ i i).im := by rw [htr, Finset.mul_sum]
    _ ≤ 4 * δ * ∑ i, (G₀ i i).im := by nlinarith

end HS

section CellLaw

/-- The product of `N(0, M⁻¹)` laws has the density `φ_M` with respect to Lebesgue measure. -/
private theorem sa_pi_gauss {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) :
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

variable {χ : ℝ → ℝ}

/-- A shift cutoff of (37.3) takes values in `[0, 1]`. -/
private theorem sa_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem sa_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) with cutoff `A > 0` is a probability measure. -/
private theorem sa_shiftLaw_prob (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact sa_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sa_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- The conditioned total shift of (37.3) is a probability measure once `C σ / d ≤ 1/2`, with
`C` the constant of (38.26). -/
private theorem sa_totalShift_prob (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (b : Fin n → ℝ≥0) (σ A d : ℝ), 0 < A → 0 < d →
      (∑ k, (b k : ℝ)) ≤ σ → σ ≤ A → C * (σ / d) ≤ 1 / 2 →
      IsProbabilityMeasure (totalShiftLaw χ A d b) := by
  obtain ⟨C, hC, H⟩ := shift_sum_tail hχ
  refine ⟨C, hC, fun n b σ A d hA hd hsum hσA hsmall => ?_⟩
  have := fun k => sa_shiftLaw_prob hχ hA (b k)
  have hmeas : Measurable fun y : Fin n → ℝ => ∑ k, y k :=
    Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  set ν := (Measure.pi fun k => shiftLaw χ A (b k)).map fun y => ∑ k, y k with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  obtain ⟨htail, -⟩ := H n b σ A d hA hsum hσA hd Finset.univ
  set S : Set ℝ := {x | |x| ≤ d} with hS
  have hSm : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have hhalf : 1 / 2 ≤ ν.real S := by
    have hc : ν.real Sᶜ ≤ 1 / 2 := by
      have : ν.real Sᶜ =
          (Measure.pi fun k => shiftLaw χ A (b k)).real {y | d < |∑ k ∈ Finset.univ, y k|} := by
        unfold Measure.real
        congr 1
        rw [hν, Measure.map_apply hmeas hSm.compl]
        congr 1
        ext y
        simp [hS]
      rw [this]
      exact htail.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans hsmall)
    rw [probReal_compl_eq_one_sub hSm] at hc
    linarith
  have hpos : ν S ≠ 0 := by
    intro h0
    have : ν.real S = 0 := by simp [Measure.real, h0]
    linarith
  exact cond_isProbabilityMeasure_of_finite hpos (measure_ne_top _ _)

/-- `C σ / d_* ≤ 1/2` and `σ ≤ A_*` for large `M`. -/
private theorem sa_scales {C : ℝ} (hC : 0 < C) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → 1 ≤ M ∧ markProb M ≤ shiftCut M ∧
      C * (markProb M / totalCut M) ≤ 1 / 2 := by
  obtain ⟨Ms, hMs⟩ := scales_eventually 1 one_pos (1 / 10) (by norm_num) le_rfl
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2 * C ≤ M ^ (9 / 20 : ℝ) ∧ 1 ≤ M ∧ Ms ≤ M :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_ge_atTop (2 * C)).and
      ((Filter.eventually_ge_atTop (1 : ℝ)).and (Filter.eventually_ge_atTop Ms))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hM₁ M hM
  refine ⟨h2, (hMs M h3).1, ?_⟩
  have hM0 : 0 < M := by linarith
  have hP : M ^ (1 / 2 : ℝ) ≤ transP M := by
    rw [transP_eq_rpow hM0]
    exact Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
  have hP0 : 0 < M ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have h1' : markProb M ≤ (M ^ (1 / 2 : ℝ))⁻¹ := by
    unfold markProb
    rw [Real.exp_neg]
    refine inv_anti₀ hP0 ?_
    linarith [Real.add_one_le_exp (transP M)]
  have h2' : (M ^ (1 / 2 : ℝ))⁻¹ / totalCut M = (M ^ (9 / 20 : ℝ))⁻¹ := by
    unfold totalCut
    rw [Real.rpow_neg hM0.le, div_inv_eq_mul, ← Real.rpow_neg hM0.le,
      ← Real.rpow_add hM0]
    norm_num
    exact Real.rpow_neg hM0.le _
  have hcut : 0 < totalCut M := Real.rpow_pos_of_pos hM0 _
  have h9 : 0 < M ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hM0 _
  calc C * (markProb M / totalCut M) ≤ C * ((M ^ (1 / 2 : ℝ))⁻¹ / totalCut M) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1' hcut.le) hC.le
    _ = C * (M ^ (9 / 20 : ℝ))⁻¹ := by rw [h2']
    _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ h9]; linarith

/-- For large `M` and every admitted cell choice, both branch subdensities of the cell law are
at most `φ_M` (37.8), and the cell law has mass at most one (the completion clause of Lemma 24). -/
private theorem sa_cell_bounds (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      0 < M ∧
      volume.withDensity (fun y => ENNReal.ofReal
          (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) ≤
        Measure.pi (fun _ : CellSlot (cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹)) ∧
      volume.withDensity (fun y => ENNReal.ofReal (gaussDens M y -
          markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ≤
        Measure.pi (fun _ : CellSlot (cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹)) ∧
      stdCellLaw χ M D₁ D₂ Db cc Set.univ ≤ 1 := by
  obtain ⟨M₁, h₁⟩ := density_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb (1 / 2)
    (by norm_num)
  obtain ⟨M₂, h₂⟩ := completion_recovers hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨Ct, hCt, hT⟩ := sa_totalShift_prob hχ
  obtain ⟨M₃, h₃⟩ := sa_scales hCt
  refine ⟨max M₁ (max M₂ M₃), fun M hM cc hadm => ?_⟩
  obtain ⟨hM1, hσA, hσd⟩ := h₃ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hM0 : 0 < M := by linarith
  obtain ⟨-, -, hae⟩ := h₁ M ((le_max_left _ _).trans hM) cc hadm
  have hrec := h₂ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) cc hadm
  have hP : 0 ≤ transP M := by rw [transP_eq_rpow hM0]; exact Real.rpow_nonneg hM0.le _
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  have hG := sa_pi_gauss (ι := CellSlot (cellSide M)) hM0
  refine ⟨hM0, ?_, ?_, ?_⟩
  · rw [hG]
    refine withDensity_mono ?_
    filter_upwards [hae] with y hy
    refine ENNReal.ofReal_le_ofReal (hy.2.2.2.trans ?_)
    have hφ : 0 ≤ gaussDens M y := Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
    have : Real.exp (-transP M + 1 / 2 * transP M) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    nlinarith
  · rw [hG]
    refine withDensity_mono (Filter.Eventually.of_forall fun y => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
      mul_nonneg hσ0 ENNReal.toReal_nonneg
    linarith
  · have hTp : IsProbabilityMeasure (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b) :=
      hT cc.n cc.b (markProb M) (shiftCut M) (totalCut M) (Real.rpow_pos_of_pos hM0 _)
        (Real.rpow_pos_of_pos hM0 _) hadm.strengths.le hσA hσd
    have hcm : cellCompleted (cellSide M) χ M D₁ D₂ Db cc Set.univ =
        cellMarked (cellSide M) D₁ D₂ Db cc Set.univ := by
      rw [cellCompleted, Measure.map_apply (density_rootShift_meas _) MeasurableSet.univ,
        Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
        measure_univ (μ := totalShiftLaw χ (shiftCut M) (totalCut M) cc.b), mul_one]
    have h1 : volume.withDensity (fun y => ENNReal.ofReal
        (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) Set.univ ≤
        ENNReal.ofReal (markProb M) * cellMarked (cellSide M) D₁ D₂ Db cc Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp only [ENNReal.ofReal_mul hσ0]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact (lintegral_mono fun y => ENNReal.ofReal_toReal_le).trans Measure.lintegral_rnDeriv_le
    have h2 := congrArg (fun m : Measure (CellCoord (cellSide M)) => m Set.univ) hrec
    simp only [add_apply, smul_apply, smul_eq_mul, hcm] at h2
    rw [← hG, Measure.pi_univ] at h2
    simp only [measure_univ, Finset.prod_const_one] at h2
    rw [stdCellLaw, cellLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod,
      Measure.prod_prod]
    simp only [measure_univ, one_mul]
    calc _ ≤ ENNReal.ofReal (markProb M) * cellMarked (cellSide M) D₁ D₂ Db cc Set.univ +
          volume.withDensity (fun y => ENNReal.ofReal (gaussDens M y -
            markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) Set.univ := by gcongr
      _ = 1 := h2

end CellLaw

section CellState

variable {X : Type*} [MeasurableSpace X]

/-- The restriction of a branch law `δ_b ⊗ m` to the branch `b'`. -/
private theorem sa_restrict_mk (m : Measure X) (b b' : Bool) :
    (m.map (Prod.mk b)).restrict {p : Bool × X | p.1 = b'} =
      if b = b' then m.map (Prod.mk b) else 0 := by
  have hs : MeasurableSet {p : Bool × X | p.1 = b'} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [Measure.restrict_map measurable_prodMk_left hs]
  by_cases h : b = b'
  · subst h
    have : Prod.mk b ⁻¹' {p : Bool × X | p.1 = b} = Set.univ := by ext; simp
    rw [this, Measure.restrict_univ]; simp
  · have : Prod.mk b ⁻¹' {p : Bool × X | p.1 = b'} = ∅ := by ext; simp [h]
    rw [this, Measure.restrict_empty, Measure.map_zero]; simp [h]

variable {Lc : ℕ}

/-- The law of a cell with its status, for a cell law with branch subdensities `m₁, m₂`. -/
private theorem sa_cellState_eq (m₁ m₂ : Measure (CellCoord Lc)) (st : Measure (ℝ × ℝ)) :
    cellStateLaw (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st =
      (m₁.map (Prod.mk true)).prod st + (m₂.map (Prod.mk false)).prod (Measure.dirac (0, 0)) := by
  rw [cellStateLaw, Measure.restrict_add, Measure.restrict_add, sa_restrict_mk, sa_restrict_mk,
    sa_restrict_mk, sa_restrict_mk]
  simp

/-- The dominating law of a cell with its status: both branches with the Gaussian product `G`. -/
private theorem sa_cellState_le {m₁ m₂ G : Measure (CellCoord Lc)} [SFinite m₁] [SFinite m₂]
    [SFinite G] (h₁ : m₁ ≤ G) (h₂ : m₂ ≤ G) (st : Measure (ℝ × ℝ)) [SFinite st] :
    cellStateLaw (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st ≤
      (G.map (Prod.mk true)).prod st + (G.map (Prod.mk false)).prod (Measure.dirac (0, 0)) := by
  rw [sa_cellState_eq]
  exact add_le_add (sa_prod_le_left _ (Measure.map_mono h₁ measurable_prodMk_left))
    (sa_prod_le_left _ (Measure.map_mono h₂ measurable_prodMk_left))

/-- The mass of the law of a cell with its status is the mass of the cell law. -/
private theorem sa_cellState_univ (μ : Measure (Bool × CellCoord Lc)) (st : Measure (ℝ × ℝ))
    [IsProbabilityMeasure st] : cellStateLaw μ st Set.univ = μ Set.univ := by
  have ht : MeasurableSet {p : Bool × CellCoord Lc | p.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hf : MeasurableSet {p : Bool × CellCoord Lc | p.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hd : Disjoint {p : Bool × CellCoord Lc | p.1 = true} {p | p.1 = false} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp_all
  have hu : {p : Bool × CellCoord Lc | p.1 = true} ∪ {p | p.1 = false} = Set.univ := by
    ext p; cases p.1 <;> simp
  rw [cellStateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ]
  rw [← measure_union hd hf, hu]

/-- The branch-and-status law `δ_true ⊗ st + δ_false ⊗ δ_(0,0)`. -/
private theorem sa_branch_prob_univ (st : Measure (ℝ × ℝ)) [IsProbabilityMeasure st] :
    (st.map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)) Set.univ =
      2 := by
  rw [add_apply, Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ]
  norm_num

/-- `(δ_b ⊗ X) ⊗ G` rearranged is `(δ_b ⊗ G) ⊗ X`. -/
private theorem sa_mk_prod_swap {Y : Type*} [MeasurableSpace Y] (X' : Measure Y) [SFinite X']
    (G : Measure (CellCoord Lc)) [SFinite G] (b : Bool) :
    ((X'.map (Prod.mk b)).prod G).map (fun p => ((p.1.1, p.2), p.1.2)) =
      (G.map (Prod.mk b)).prod X' := by
  have e1 : (X'.map (Prod.mk b)).prod G = (X'.prod G).map (Prod.map (Prod.mk b) id) := by
    conv_lhs => rw [← Measure.map_id (μ := G)]
    exact Measure.map_prod_map _ _ measurable_prodMk_left measurable_id
  have e2 : (G.map (Prod.mk b)).prod X' = (G.prod X').map (Prod.map (Prod.mk b) id) := by
    conv_lhs => rw [← Measure.map_id (μ := X')]
    exact Measure.map_prod_map _ _ measurable_prodMk_left measurable_id
  have hm : Measurable fun p : (Bool × Y) × CellCoord Lc => ((p.1.1, p.2), p.1.2) := by fun_prop
  rw [e1, e2, ← Measure.prod_swap, Measure.map_map hm (by fun_prop),
    Measure.map_map (by fun_prop) measurable_swap]
  rfl

/-- The dominating cell law is the image of (branch and status) ⊗ `G`. -/
private theorem sa_Kc_eq (G : Measure (CellCoord Lc)) [SFinite G] (st : Measure (ℝ × ℝ))
    [SFinite st] :
    (G.map (Prod.mk true)).prod st + (G.map (Prod.mk false)).prod (Measure.dirac (0, 0)) =
      ((st.map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        G).map (fun p => ((p.1.1, p.2), p.1.2)) := by
  rw [Measure.add_prod, Measure.map_add _ _ (by fun_prop), sa_mk_prod_swap, sa_mk_prod_swap]

/-- Resampling coordinate `s₀` of the Gaussian product `G = Π_s N(0, M⁻¹)` inside the dominating
cell law: the law is at most its image under the update of coordinate `s₀` by a fresh variable. -/
private theorem sa_Kc_resample (g : Measure ℝ) [IsProbabilityMeasure g] (st : Measure (ℝ × ℝ))
    [IsProbabilityMeasure st] (s₀ : CellSlot Lc) :
    ((Measure.pi fun _ : CellSlot Lc => g).map (Prod.mk true)).prod st +
        ((Measure.pi fun _ : CellSlot Lc => g).map (Prod.mk false)).prod (Measure.dirac (0, 0)) ≤
      ((((Measure.pi fun _ : CellSlot Lc => g).map (Prod.mk true)).prod st +
        ((Measure.pi fun _ : CellSlot Lc => g).map (Prod.mk false)).prod
          (Measure.dirac (0, 0))).prod g).map
        fun p : ((Bool × CellCoord Lc) × (ℝ × ℝ)) × ℝ =>
          ((p.1.1.1, Function.update p.1.1.2 s₀ p.2), p.1.2) := by
  set G := Measure.pi fun _ : CellSlot Lc => g with hGdef
  set D := st.map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false) with hD
  have : IsFiniteMeasure D := ⟨by rw [hD, sa_branch_prob_univ]; simp⟩
  have hu : Measurable fun p : CellCoord Lc × ℝ => Function.update p.1 s₀ p.2 := measurable_update'
  have hG : G ≤ (G.prod g).map fun p => Function.update p.1 s₀ p.2 := by
    have h := sa_pi_le_resample (fun _ : CellSlot Lc => g) s₀ g g measurable_snd
      (by rw [Measure.map_snd_prod, measure_univ, one_smul])
    have e : Function.update (fun _ : CellSlot Lc => g) s₀ g = fun _ => g := by
      funext i; by_cases hi : i = s₀ <;> simp [hi]
    rw [e] at h
    exact h
  have hζ : Measurable fun p : (Bool × (ℝ × ℝ)) × CellCoord Lc => ((p.1.1, p.2), p.1.2) := by
    fun_prop
  have hj : Measurable fun p : ((Bool × CellCoord Lc) × (ℝ × ℝ)) × ℝ =>
      ((p.1.1.1, Function.update p.1.1.2 s₀ p.2), p.1.2) := by
    refine Measurable.prodMk (Measurable.prodMk (by fun_prop) ?_) (by fun_prop)
    exact hu.comp (Measurable.prodMk (by fun_prop) measurable_snd)
  rw [sa_Kc_eq]
  have e1 : D.prod ((G.prod g).map fun p => Function.update p.1 s₀ p.2) =
      (D.prod (G.prod g)).map (Prod.map id fun p => Function.update p.1 s₀ p.2) := by
    conv_lhs => rw [← Measure.map_id (μ := D)]
    exact Measure.map_prod_map _ _ measurable_id hu
  have e2 : D.prod (G.prod g) = ((D.prod G).prod g).map MeasurableEquiv.prodAssoc :=
    (measurePreserving_prodAssoc D G g).map_eq.symm
  have e3 : (((D.prod G).map fun p => ((p.1.1, p.2), p.1.2)).prod g) =
      ((D.prod G).prod g).map (Prod.map (fun p : (Bool × (ℝ × ℝ)) × CellCoord Lc =>
        ((p.1.1, p.2), p.1.2)) id) := by
    conv_lhs => rw [← Measure.map_id (μ := g)]
    exact Measure.map_prod_map _ _ hζ measurable_id
  calc ((D.prod G).map fun p => ((p.1.1, p.2), p.1.2))
      ≤ (D.prod ((G.prod g).map fun p => Function.update p.1 s₀ p.2)).map
          fun p => ((p.1.1, p.2), p.1.2) := Measure.map_mono (sa_prod_le_right D hG) hζ
    _ = _ := by
        rw [e1, e2, e3, Measure.map_map (measurable_id.prodMap hu)
          MeasurableEquiv.prodAssoc.measurable, Measure.map_map hζ
          ((measurable_id.prodMap hu).comp MeasurableEquiv.prodAssoc.measurable),
          Measure.map_map hj (hζ.prodMap measurable_id)]
        rfl

end CellState

section Domination

/-- A law that is at most the image of `ρh ⊗ N(0, M⁻¹)` under a resampling map `Ψ`, along which
the read-out `F` changes only the coordinate at `x`, by the fresh variable plus a translation, is
dominated at `x` with the mass of `ρh`. -/
private theorem sa_siteDom_of {Ω ι α : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    [MeasurableSpace α] {ρ ρh : Measure Ω} [IsFiniteMeasure ρh] {F : Ω → (ι → ℝ) × α}
    (hF : Measurable F) {Ψ : Ω × ℝ → Ω} (hΨ : Measurable Ψ) {Φ : Ω → ((ι → ℝ) × α) × ℝ}
    (hΦ : Measurable Φ) (M K : ℝ) (x : ι)
    (hle : ρ ≤ (ρh.prod (gaussianReal 0 (Real.toNNReal M⁻¹))).map Ψ)
    (hcomm : ∀ ω r, F (Ψ (ω, r)) = (Function.update (Φ ω).1.1 x (r + (Φ ω).2), (Φ ω).1.2))
    (hmass : ρh Set.univ ≤ ENNReal.ofReal K) : SiteDominated (ρ.map F) M K x := by
  set g := gaussianReal 0 (Real.toNNReal M⁻¹)
  have hT : Measurable fun p : (((ι → ℝ) × α) × ℝ) × ℝ =>
      (Function.update p.1.1.1 x (p.2 + p.1.2), p.1.1.2) := by
    refine Measurable.prodMk ?_ (measurable_snd.comp (measurable_fst.comp measurable_fst))
    refine Measurable.of_eval fun z => ?_
    by_cases hz : z = x
    · subst hz
      simp only [Function.update_self]
      exact measurable_snd.add (measurable_snd.comp measurable_fst)
    · simp only [Function.update_of_ne hz]
      exact (measurable_pi_apply z).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  refine ⟨ρh.map Φ, inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ]
    exact hmass
  · have e : ((ρh.map Φ).prod g) = (ρh.prod g).map (Prod.map Φ id) := by
      conv_lhs => rw [← Measure.map_id (μ := g)]
      exact Measure.map_prod_map _ _ hΦ measurable_id
    rw [e, Measure.map_map hT (hΦ.prodMap measurable_id)]
    calc ρ.map F ≤ ((ρh.prod g).map Ψ).map F := Measure.map_mono hle hF
      _ = (ρh.prod g).map (F ∘ Ψ) := Measure.map_map hF hΨ
      _ = _ := by
          congr 1
          funext p
          exact hcomm p.1 p.2

variable {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- Resampling the coordinate read by a cell site `x` changes the potential only at `x`: the
fresh value plus the used root shift when `x` is a marked root. -/
private theorem sa_exposedMap_cell (σ : ℝ) (x : Site L)
    (hx : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = x)
    (ω : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) (r : ℝ) :
    exposedMap L Lc P c₀ σ (Function.update ω.1 hx.choose.1
        (((ω.1 hx.choose.1).1.1, Function.update (ω.1 hx.choose.1).1.2 hx.choose.2 r),
          (ω.1 hx.choose.1).2), ω.2) =
      (Function.update (exposedMap L Lc P c₀ σ ω).1 x
        (r + if hx.choose.2 = none ∧ (ω.1 hx.choose.1).1.1 = true then
          (ω.1 hx.choose.1).2.2 else 0),
        (exposedMap L Lc P c₀ σ ω).2) := by
  have hqx := hx.choose_spec
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · dsimp only
    by_cases hzx : z = x
    · subst hzx
      rw [Function.update_self]
      simp only [exposedMap]
      rw [dite_eq_left hx]
      simp only [Function.update_self]
    · rw [Function.update_of_ne hzx]
      simp only [exposedMap]
      by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
          (slotPlane Lc p.2) = z
      · rw [dite_eq_left hz, dite_eq_left hz]
        have hne : hz.choose ≠ hx.choose := fun h => hzx (by
          rw [← hz.choose_spec, h, hqx])
        by_cases hc : hz.choose.1 = hx.choose.1
        · have hs : hz.choose.2 ≠ hx.choose.2 := fun h => hne (Prod.ext hc h)
          rw [hc, Function.update_self]
          simp only [Function.update_of_ne hs]
        · simp only [Function.update_of_ne hc]
      · rw [dite_eq_right hz, dite_eq_right hz]
  · dsimp only
    simp only [exposedMap]
    by_cases hz : z ∈ candSet L P c₀
    · rw [dite_eq_left hz, dite_eq_left hz]
      by_cases hc : (⟨z, hz⟩ : candSet L P c₀) = hx.choose.1
      · rw [hc, Function.update_self]
      · simp only [Function.update_of_ne hc]
    · rw [dite_eq_right hz, dite_eq_right hz]

/-- Resampling the street value at a street site `x` changes the potential only at `x`. -/
private theorem sa_exposedMap_street (σ : ℝ) (x : Site L)
    (hx : ¬∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = x)
    (ω : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) (r : ℝ) :
    exposedMap L Lc P c₀ σ (ω.1, Function.update ω.2 x r) =
      (Function.update (exposedMap L Lc P c₀ σ ω).1 x (r + 0), (exposedMap L Lc P c₀ σ ω).2) := by
  refine Prod.ext (funext fun z => ?_) rfl
  dsimp only
  by_cases hzx : z = x
  · subst hzx
    rw [Function.update_self]
    simp only [exposedMap]
    rw [dite_eq_right hx, Function.update_self, add_zero]
  · rw [Function.update_of_ne hzx]
    simp only [exposedMap]
    by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z
    · rw [dite_eq_left hz, dite_eq_left hz]
    · rw [dite_eq_right hz, dite_eq_right hz, Function.update_of_ne hzx]

/-- Domination of the exposed law at every site with mass `2`, for a cell law with branch
subdensities `m₁, m₂ ≤ G = Π N(0, M⁻¹)` and mass at most one: the cell containing the site is
replaced by both branches with `G` (mass `2`), every other cell and street keeps its law. -/
private theorem sa_exposed_siteDom (σ M : ℝ) {m₁ m₂ : Measure (CellCoord Lc)}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h₁ : m₁ ≤ Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal M⁻¹))
    (h₂ : m₂ ≤ Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal M⁻¹))
    (hmass : (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) Set.univ ≤ 1)
    (st : Site L → Measure (ℝ × ℝ)) (hst : ∀ z, IsProbabilityMeasure (st z)) (x : Site L) :
    SiteDominated (exposedLaw L Lc P c₀ M σ (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st)
      M 2 x := by
  have := hst
  set g := gaussianReal 0 (Real.toNNReal M⁻¹) with hg
  set G := Measure.pi fun _ : CellSlot Lc => g with hG
  set lc := m₁.map (Prod.mk true) + m₂.map (Prod.mk false) with hlc
  set κ : candSet L P c₀ → Measure ((Bool × CellCoord Lc) × (ℝ × ℝ)) :=
    fun c => cellStateLaw lc (st c) with hκ
  have hκfin : ∀ c, IsFiniteMeasure (κ c) := fun c =>
    ⟨by rw [hκ]; simp only; rw [sa_cellState_univ]; exact hmass.trans_lt ENNReal.one_lt_top⟩
  have hκ1 : ∀ c, κ c Set.univ ≤ 1 := fun c => by
    rw [hκ]; simp only; rw [sa_cellState_univ]; exact hmass
  set Kc : candSet L P c₀ → Measure ((Bool × CellCoord Lc) × (ℝ × ℝ)) := fun c =>
    (G.map (Prod.mk true)).prod (st c) + (G.map (Prod.mk false)).prod (Measure.dirac (0, 0))
    with hKc
  have hKc2 : ∀ c, Kc c Set.univ = 2 := fun c => by
    rw [hKc]
    simp only
    rw [sa_Kc_eq, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, sa_branch_prob_univ, measure_univ, mul_one]
  have hKcfin : ∀ c, IsFiniteMeasure (Kc c) := fun c => ⟨by rw [hKc2]; simp⟩
  have hκK : ∀ c, κ c ≤ Kc c := fun c => sa_cellState_le h₁ h₂ (st c)
  have hexp : exposedLaw L Lc P c₀ M σ lc st =
      ((Measure.pi κ).prod (Measure.pi fun _ : Site L => g)).map (exposedMap L Lc P c₀ σ) := rfl
  rw [hexp]
  have hE := exposedMap_measurable L Lc P c₀ σ
  by_cases hx : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = x
  · set q := hx.choose with hq
    set j : ((Bool × CellCoord Lc) × (ℝ × ℝ)) × ℝ → (Bool × CellCoord Lc) × (ℝ × ℝ) :=
      fun p => ((p.1.1.1, Function.update p.1.1.2 q.2 p.2), p.1.2) with hj
    have hjm : Measurable j := by
      refine Measurable.prodMk (Measurable.prodMk (by fun_prop) ?_) (by fun_prop)
      exact measurable_update'.comp (Measurable.prodMk (by fun_prop) measurable_snd)
    have hcell : κ q.1 ≤ ((Kc q.1).prod g).map j :=
      (hκK q.1).trans (sa_Kc_resample g (st q.1) q.2)
    have hupd : ∀ i, SigmaFinite (Function.update κ q.1 (Kc q.1) i) := by
      intro i
      by_cases hi : i = q.1
      · subst hi; simp only [Function.update_self]; infer_instance
      · simp only [Function.update_of_ne hi]; infer_instance
    have hpi := sa_pi_le_resample κ q.1 (Kc q.1) g hjm hcell
    set Φ : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × ℝ →
        (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) :=
      fun p => Function.update p.1 q.1 (j (p.1 q.1, p.2)) with hΦ
    have hΦm : Measurable Φ := by
      refine Measurable.of_eval fun i => ?_
      by_cases hi : i = q.1
      · subst hi
        simp only [hΦ, Function.update_self]
        exact hjm.comp ((measurable_pi_apply _).comp measurable_fst |>.prodMk measurable_snd)
      · simp only [hΦ, Function.update_of_ne hi]
        exact (measurable_pi_apply i).comp measurable_fst
    set Xh := Measure.pi (Function.update κ q.1 (Kc q.1)) with hXh
    have hXmass : Xh Set.univ ≤ 2 := by
      have e : ∀ i, (Function.update κ q.1 (Kc q.1) i) Set.univ =
          Function.update (fun i => κ i Set.univ) q.1 2 i := by
        intro i
        by_cases hi : i = q.1
        · subst hi; simp [hKc2]
        · simp [hi]
      rw [hXh, Measure.pi_univ, Finset.prod_congr rfl fun i _ => e i,
        Finset.prod_update_of_mem (Finset.mem_univ _)]
      calc 2 * ∏ i ∈ Finset.univ \ {q.1}, κ i Set.univ ≤ 2 * 1 := by
            gcongr
            exact Finset.prod_le_one fun i _ => hκ1 i
        _ = 2 := mul_one 2
    have hXfin : IsFiniteMeasure Xh := ⟨hXmass.trans_lt (by simp)⟩
    set Ψ : ((candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) × ℝ →
        (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ) :=
      fun p => (Φ (p.1.1, p.2), p.1.2) with hΨ
    have hΨm : Measurable Ψ :=
      (hΦm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)
    refine sa_siteDom_of (ρh := Xh.prod (Measure.pi fun _ : Site L => g)) hE hΨm
      (Φ := fun ω => (exposedMap L Lc P c₀ σ ω,
        if q.2 = none ∧ (ω.1 q.1).1.1 = true then (ω.1 q.1).2.2 else 0)) ?_ M 2 x ?_ ?_ ?_
    · refine hE.prodMk ?_
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (MeasurableSet.const (q.2 = none)).inter
          (measurableSet_eq_fun (by fun_prop) measurable_const)
      · fun_prop
    · calc (Measure.pi κ).prod (Measure.pi fun _ : Site L => g)
          ≤ ((Xh.prod g).map Φ).prod (Measure.pi fun _ : Site L => g) := sa_prod_le_left _ hpi
        _ = ((Xh.prod g).prod (Measure.pi fun _ : Site L => g)).map (Prod.map Φ id) := by
            conv_lhs => rw [← Measure.map_id (μ := Measure.pi fun _ : Site L => g)]
            exact Measure.map_prod_map _ _ hΦm measurable_id
        _ = (((Xh.prod (Measure.pi fun _ : Site L => g)).prod g).map
              (fun p => ((p.1.1, p.2), p.1.2))).map (Prod.map Φ id) := by
            rw [sa_prod_right_comm]
        _ = _ := by
            rw [Measure.map_map (hΦm.prodMap measurable_id) (by fun_prop)]
            rfl
    · intro ω r
      exact sa_exposedMap_cell σ x hx ω r
    · rw [← Set.univ_prod_univ, Measure.prod_prod,
        measure_univ (μ := Measure.pi fun _ : Site L => g), mul_one, ENNReal.ofReal_ofNat]
      exact hXmass
  · have hstreet : (Measure.pi fun _ : Site L => g) ≤
        ((Measure.pi fun _ : Site L => g).prod g).map fun p => Function.update p.1 x p.2 := by
      have h := sa_pi_le_resample (fun _ : Site L => g) x g g measurable_snd
        (by rw [Measure.map_snd_prod, measure_univ, one_smul])
      have e : Function.update (fun _ : Site L => g) x g = fun _ => g := by
        funext i; by_cases hi : i = x <;> simp [hi]
      rw [e] at h
      exact h
    have hu : Measurable fun p : (Site L → ℝ) × ℝ => Function.update p.1 x p.2 :=
      measurable_update'
    have hpimass : Measure.pi κ Set.univ ≤ 1 := by
      rw [Measure.pi_univ]
      exact Finset.prod_le_one fun i _ => hκ1 i
    refine sa_siteDom_of (ρh := (Measure.pi κ).prod (Measure.pi fun _ : Site L => g)) hE
      (Ψ := fun p => (p.1.1, Function.update p.1.2 x p.2)) (by fun_prop)
      (Φ := fun ω => (exposedMap L Lc P c₀ σ ω, 0)) (hE.prodMk measurable_const) M 2 x ?_ ?_ ?_
    · calc (Measure.pi κ).prod (Measure.pi fun _ : Site L => g)
          ≤ (Measure.pi κ).prod (((Measure.pi fun _ : Site L => g).prod g).map
              fun p => Function.update p.1 x p.2) := sa_prod_le_right _ hstreet
        _ = ((Measure.pi κ).prod ((Measure.pi fun _ : Site L => g).prod g)).map
              (Prod.map id fun p => Function.update p.1 x p.2) := by
            conv_lhs => rw [← Measure.map_id (μ := Measure.pi κ)]
            exact Measure.map_prod_map _ _ measurable_id hu
        _ = (((Measure.pi κ).prod (Measure.pi fun _ : Site L => g)).prod g).map
              ((Prod.map id fun p => Function.update p.1 x p.2) ∘ MeasurableEquiv.prodAssoc) := by
            rw [← (measurePreserving_prodAssoc (Measure.pi κ) (Measure.pi fun _ : Site L => g)
              g).map_eq, Measure.map_map (measurable_id.prodMap hu)
                MeasurableEquiv.prodAssoc.measurable]
        _ = _ := rfl
    · intro ω r
      exact sa_exposedMap_street σ x hx ω r
    · rw [← Set.univ_prod_univ, Measure.prod_prod,
        measure_univ (μ := Measure.pi fun _ : Site L => g), mul_one, ENNReal.ofReal_ofNat]
      exact hpimass.trans (by norm_num)

end Domination

section Representation

/-- The potential read off independent Gaussian coordinates of the cells and the streets: a site
covered by a cell reads the cell coordinate that the exposed law places there, every other site
its street value. -/
def specAvg_sel (L Lc P : ℕ) [NeZero L] (c₀ : Site L)
    (γ : (candSet L P c₀ → CellCoord Lc) × (Site L → ℝ)) : Site L → ℝ := by
  classical
  exact fun z => if h : ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z then γ.1 h.choose.1 h.choose.2 else γ.2 z

/-- The used root shifts at the sites, from the branches and the statuses of the cells: a marked
root receives the used shift, every other site zero. -/
def specAvg_shift (L Lc P : ℕ) [NeZero L] (c₀ : Site L)
    (ξ : candSet L P c₀ → Bool × (ℝ × ℝ)) : Site L → ℝ := by
  classical
  exact fun z => if h : ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z then
    (if h.choose.2 = none ∧ (ξ h.choose.1).1 = true then (ξ h.choose.1).2.2 else 0) else 0

/-- The strengths at the sites: `σ t` at a marked root, zero elsewhere. -/
def specAvg_strength (L P : ℕ) [NeZero L] (c₀ : Site L) (σ : ℝ)
    (ξ : candSet L P c₀ → Bool × (ℝ × ℝ)) : Site L → ℝ := by
  classical
  exact fun z => if h : z ∈ candSet L P c₀ then
    (if (ξ ⟨z, h⟩).1 = true then σ * (ξ ⟨z, h⟩).2.1 else 0) else 0

variable {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- The exposed placement of cells assembled from (branch, status) data `ξ` and Gaussian cell
coordinates `Y` is the selected potential plus the used shifts, with the strengths of `ξ`. -/
private theorem sa_exposedMap_rep (σ : ℝ) (ξ : candSet L P c₀ → Bool × (ℝ × ℝ))
    (Y : candSet L P c₀ → CellCoord Lc) (W : Site L → ℝ) :
    exposedMap L Lc P c₀ σ (fun c => (((ξ c).1, Y c), (ξ c).2), W) =
      (specAvg_sel L Lc P c₀ (Y, W) + specAvg_shift L Lc P c₀ ξ,
        specAvg_strength L P c₀ σ ξ) := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · simp only [exposedMap, specAvg_sel, specAvg_shift, Pi.add_apply]
    by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z
    · rw [dite_eq_left hz, dite_eq_left hz, dite_eq_left hz]
    · rw [dite_eq_right hz, dite_eq_right hz, dite_eq_right hz, add_zero]
  · simp only [exposedMap, specAvg_strength]

/-- The selection map is measurable. -/
private theorem sa_sel_meas : Measurable (specAvg_sel L Lc P c₀) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_sel]
  by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z
  · simp only [dite_eq_left hz]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [dite_eq_right hz]
    exact (measurable_pi_apply z).comp measurable_snd

/-- The shift map is measurable. -/
private theorem sa_shift_meas : Measurable (specAvg_shift L Lc P c₀) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_shift]
  by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z
  · simp only [dite_eq_left hz]
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  · simp only [dite_eq_right hz]
    exact measurable_const

/-- The strength map is measurable. -/
private theorem sa_strength_meas (σ : ℝ) : Measurable (specAvg_strength L P c₀ σ) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_strength]
  by_cases hz : z ∈ candSet L P c₀
  · simp only [dite_eq_left hz]
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop)
      measurable_const
  · simp only [dite_eq_right hz]
    exact measurable_const

/-- Independent Gaussian cell coordinates and streets, read off by the selection map, give
independent Gaussian coordinates at the sites: distinct sites read distinct coordinates. -/
private theorem sa_sel_map (g : Measure ℝ) [IsProbabilityMeasure g] :
    ((Measure.pi fun _ : candSet L P c₀ => Measure.pi fun _ : CellSlot Lc => g).prod
        (Measure.pi fun _ : Site L => g)).map (specAvg_sel L Lc P c₀) =
      Measure.pi fun _ : Site L => g := by
  classical
  refine (Measure.pi_eq (μ := fun _ : Site L => g) fun s hs => ?_).symm
  rw [Measure.map_apply sa_sel_meas (MeasurableSet.univ_pi hs)]
  -- the sets read by each cell coordinate and each street value
  set S : candSet L P c₀ → CellSlot Lc → Set ℝ := fun c t =>
    {r | ∀ z (h : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z), h.choose = (c, t) → r ∈ s z} with hS
  set S' : Site L → Set ℝ := fun z =>
    {r | (¬∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z) → r ∈ s z} with hS'
  have hpre : specAvg_sel L Lc P c₀ ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun c => Set.univ.pi fun t => S c t) ×ˢ Set.univ.pi S' := by
    ext ⟨Y, W⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, hS, hS',
      Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun c t z hz hch => ?_, fun z hz => ?_⟩
      · have := h z
        simp only [specAvg_sel, dite_eq_left hz, hch] at this
        exact this
      · have := h z
        simp only [specAvg_sel, dite_eq_right hz] at this
        exact this
    · rintro ⟨h1, h2⟩ z
      by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
          (slotPlane Lc p.2) = z
      · simp only [specAvg_sel, dite_eq_left hz]
        exact h1 hz.choose.1 hz.choose.2 z hz rfl
      · simp only [specAvg_sel, dite_eq_right hz]
        exact h2 z hz
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.pi_pi]
  -- the street factor
  have hst : ∀ z, g (S' z) = if (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z) then 1 else g (s z) := by
    intro z
    by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z
    · rw [ite_eq_left hz]
      have : S' z = Set.univ := by
        ext r
        simp only [hS', Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h
        exact absurd hz h
      rw [this, measure_univ]
    · rw [ite_eq_right hz]
      have : S' z = s z := by
        ext r
        simp only [hS', Set.mem_ofPred_eq]
        exact ⟨fun h => h hz, fun h _ => h⟩
      rw [this]
  -- the cell factor
  have hcell : ∀ c t, g (S c t) =
      if (∃ h : (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = cellEmb L (c : Site L) (slotPlane Lc t)), h.choose = (c, t)) then
        g (s (cellEmb L (c : Site L) (slotPlane Lc t))) else 1 := by
    intro c t
    have key : ∀ z (h : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z), h.choose = (c, t) → z = cellEmb L (c : Site L) (slotPlane Lc t) :=
      fun z h hch => by rw [← h.choose_spec, hch]
    by_cases hc : ∃ h : (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = cellEmb L (c : Site L) (slotPlane Lc t)), h.choose = (c, t)
    · rw [ite_eq_left hc]
      congr 1
      ext r
      simp only [hS, Set.mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨h0, hch⟩ := hc
        exact h _ h0 hch
      · intro hr z h hch
        have := key z h hch
        subst this
        exact hr
    · rw [ite_eq_right hc]
      have : S c t = Set.univ := by
        ext r
        simp only [hS, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro z h hch
        have := key z h hch
        subst this
        exact absurd ⟨h, hch⟩ hc
      rw [this, measure_univ]
  simp only [hst, hcell]
  rw [← Fintype.prod_prod_type (f := fun p : candSet L P c₀ × CellSlot Lc =>
    if (∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
        (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p) then
      g (s (cellEmb L (p.1 : Site L) (slotPlane Lc p.2))) else 1)]
  have hreindex : (∏ p : candSet L P c₀ × CellSlot Lc,
      if (∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
        (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p) then
        g (s (cellEmb L (p.1 : Site L) (slotPlane Lc p.2))) else 1) =
      ∏ z : Site L, if (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z) then g (s z) else 1 := by
    refine Finset.prod_bij_ne_one (fun p _ _ => cellEmb L (p.1 : Site L) (slotPlane Lc p.2))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ hp₁ p₂ _ hp₂ heq
      have h₁ : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p₁.1 : Site L) (slotPlane Lc p₁.2)), h.choose = p₁ := by
        by_contra hn; exact hp₁ (ite_eq_right hn)
      have h₂ : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p₂.1 : Site L) (slotPlane Lc p₂.2)), h.choose = p₂ := by
        by_contra hn; exact hp₂ (ite_eq_right hn)
      obtain ⟨e₁, hc₁⟩ := h₁
      obtain ⟨e₂, hc₂⟩ := h₂
      rw [← hc₁, ← hc₂]
      congr 1
      rw [heq]
    · intro z _ hz
      have hz' : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
          (slotPlane Lc p.2) = z := by by_contra hn; exact hz (ite_eq_right hn)
      refine ⟨hz'.choose, Finset.mem_univ _, ?_, hz'.choose_spec⟩
      have hc : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (hz'.choose.1 : Site L) (slotPlane Lc hz'.choose.2)),
          h.choose = hz'.choose := by
        rw [hz'.choose_spec]; exact ⟨hz', rfl⟩
      rw [ite_eq_left hc, hz'.choose_spec]
      rw [ite_eq_left hz'] at hz
      exact hz
    · intro p _ hp
      have hc : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p := by
        by_contra hn; exact hp (ite_eq_right hn)
      rw [ite_eq_left hc, ite_eq_left hc.1]
  rw [hreindex, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- The exposed law with branch subdensities `m₁, m₂ ≤ Π N(0, M⁻¹)` is at most the image of
(branch and status data) ⊗ (independent `N(0, M⁻¹)` sites) under
`(ξ, v) ↦ (v + shift ξ, strength ξ)`. -/
private theorem sa_exposed_rep (σ M : ℝ) {m₁ m₂ : Measure (CellCoord Lc)}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h₁ : m₁ ≤ Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal M⁻¹))
    (h₂ : m₂ ≤ Measure.pi fun _ : CellSlot Lc => gaussianReal 0 (Real.toNNReal M⁻¹))
    (hmass : (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) Set.univ ≤ 1)
    (st : Site L → Measure (ℝ × ℝ)) (hst : ∀ z, IsProbabilityMeasure (st z)) :
    exposedLaw L Lc P c₀ M σ (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st ≤
      ((Measure.pi fun c : candSet L P c₀ =>
          (st c).map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        fun p => (p.2 + specAvg_shift L Lc P c₀ p.1, specAvg_strength L P c₀ σ p.1) := by
  have := hst
  set g := gaussianReal 0 (Real.toNNReal M⁻¹) with hg
  set G := Measure.pi fun _ : CellSlot Lc => g with hG
  set lc := m₁.map (Prod.mk true) + m₂.map (Prod.mk false) with hlc
  set κ : candSet L P c₀ → Measure ((Bool × CellCoord Lc) × (ℝ × ℝ)) :=
    fun c => cellStateLaw lc (st c) with hκ
  have hκfin : ∀ c, IsFiniteMeasure (κ c) := fun c =>
    ⟨by rw [hκ]; simp only; rw [sa_cellState_univ]; exact hmass.trans_lt ENNReal.one_lt_top⟩
  set D : candSet L P c₀ → Measure (Bool × (ℝ × ℝ)) := fun c =>
    (st c).map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false) with hD
  have hDfin : ∀ c, IsFiniteMeasure (D c) := fun c =>
    ⟨by rw [hD]; simp only; rw [sa_branch_prob_univ]; simp⟩
  set ζ : (Bool × (ℝ × ℝ)) × CellCoord Lc → (Bool × CellCoord Lc) × (ℝ × ℝ) :=
    fun p => ((p.1.1, p.2), p.1.2) with hζ
  have hζm : Measurable ζ := by fun_prop
  have hKfin : ∀ c, SigmaFinite (((D c).prod G).map ζ) := fun c => by
    have : IsFiniteMeasure (((D c).prod G).map ζ) := inferInstance
    infer_instance
  have hκK : ∀ c, κ c ≤ ((D c).prod G).map ζ := fun c => by
    rw [hD, hζ]; simp only; rw [← sa_Kc_eq]; exact sa_cellState_le h₁ h₂ (st c)
  have hpi : Measure.pi κ ≤ ((Measure.pi D).prod (Measure.pi fun _ : candSet L P c₀ => G)).map
      fun q c => (((q.1 c).1, q.2 c), (q.1 c).2) := by
    refine (sa_pi_le_pi hκK).trans (le_of_eq ?_)
    rw [← Measure.pi_map_pi (fun c => hζm.aemeasurable),
      ← (measurePreserving_arrowProdEquivProdArrow _ _ _ D (fun _ => G)).symm.map_eq,
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    rfl
  have hR : Measurable fun q : (candSet L P c₀ → Bool × (ℝ × ℝ)) ×
      (candSet L P c₀ → CellCoord Lc) => fun c => (((q.1 c).1, q.2 c), (q.1 c).2) := by
    fun_prop
  have hsel := sa_sel_map (L := L) (Lc := Lc) (P := P) (c₀ := c₀) g
  set Gs := Measure.pi fun _ : Site L => g with hGs
  have hE := exposedMap_measurable L Lc P c₀ σ
  have hΛ : Measurable fun p : (candSet L P c₀ → Bool × (ℝ × ℝ)) × (Site L → ℝ) =>
      (p.2 + specAvg_shift L Lc P c₀ p.1, specAvg_strength L P c₀ σ p.1) :=
    (measurable_snd.add (sa_shift_meas.comp measurable_fst)).prodMk
      ((sa_strength_meas σ).comp measurable_fst)
  calc exposedLaw L Lc P c₀ M σ lc st = ((Measure.pi κ).prod Gs).map (exposedMap L Lc P c₀ σ) :=
        rfl
    _ ≤ ((((Measure.pi D).prod (Measure.pi fun _ : candSet L P c₀ => G)).map
          fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)).prod Gs).map (exposedMap L Lc P c₀ σ) :=
        Measure.map_mono (sa_prod_le_left _ hpi) hE
    _ = ((Measure.pi D).prod ((Measure.pi fun _ : candSet L P c₀ => G).prod Gs)).map
          (fun p => (specAvg_sel L Lc P c₀ p.2 + specAvg_shift L Lc P c₀ p.1,
            specAvg_strength L P c₀ σ p.1)) := by
        have e1 : (((Measure.pi D).prod (Measure.pi fun _ : candSet L P c₀ => G)).map
            fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)).prod Gs =
            (((Measure.pi D).prod (Measure.pi fun _ : candSet L P c₀ => G)).prod Gs).map
              (Prod.map (fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)) id) := by
          conv_lhs => rw [← Measure.map_id (μ := Gs)]
          exact Measure.map_prod_map _ _ hR measurable_id
        rw [e1, ← (measurePreserving_prodAssoc (Measure.pi D)
          (Measure.pi fun _ : candSet L P c₀ => G) Gs).symm.map_eq,
          Measure.map_map (hR.prodMap measurable_id) (MeasurableEquiv.measurable _),
          Measure.map_map hE ((hR.prodMap measurable_id).comp (MeasurableEquiv.measurable _))]
        congr 1
        funext p
        exact sa_exposedMap_rep σ p.1 p.2.1 p.2.2
    _ = ((Measure.pi D).prod Gs).map
          fun p => (p.2 + specAvg_shift L Lc P c₀ p.1, specAvg_strength L P c₀ σ p.1) := by
        conv_rhs => rw [← hsel]
        have e2 : (Measure.pi D).prod (((Measure.pi fun _ : candSet L P c₀ => G).prod Gs).map
            (specAvg_sel L Lc P c₀)) = ((Measure.pi D).prod
              ((Measure.pi fun _ : candSet L P c₀ => G).prod Gs)).map
                (Prod.map id (specAvg_sel L Lc P c₀)) := by
          conv_lhs => rw [← Measure.map_id (μ := Measure.pi D)]
          exact Measure.map_prod_map _ _ measurable_id sa_sel_meas
        rw [e2, Measure.map_map hΛ (measurable_id.prodMap sa_sel_meas)]
        rfl

end Representation

section ExposedLaw

variable {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- A translate of a law that is absolutely continuous, by a vector drawn with other data, is
absolutely continuous. -/
private theorem sa_shift_ac {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ)
    {ν : Measure (Site L → ℝ)} [SFinite ν] (hν : ν ≪ volume) {f : Ξ → Site L → ℝ}
    (hf : Measurable f) : (ρ.prod ν).map (fun p => p.2 + f p.1) ≪ volume := by
  have hm : Measurable fun p : Ξ × (Site L → ℝ) => p.2 + f p.1 :=
    measurable_snd.add (hf.comp measurable_fst)
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ξ => hν ?_)
  change volume ((fun v => v + f ξ) ⁻¹' s) = 0
  rw [measure_preimage_add_right]
  exact h0

/-- The data of the exposed law at the scales of (37.1): positivity of `M`, the domination by
the representation of `sa_exposed_rep`, and the domination at every site with mass `2`. -/
private theorem sa_std {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      0 < M ∧ ∀ (L : ℕ) [NeZero L] (c₀ : Site L) (st : Site L → Measure (ℝ × ℝ)),
      (∀ z, IsProbabilityMeasure (st z)) →
        stdExposed χ M D₁ D₂ Db cc L c₀ st ≤
          ((Measure.pi fun c : candSet L (candPeriod M) c₀ =>
              (st c).map (Prod.mk true) +
                (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
            (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))).map
            (fun p => (p.2 + specAvg_shift L (cellSide M) (candPeriod M) c₀ p.1,
              specAvg_strength L (candPeriod M) c₀ (markProb M) p.1)) ∧
        ∀ x, SiteDominated (stdExposed χ M D₁ D₂ Db cc L c₀ st) M 2 x := by
  obtain ⟨M₀, h⟩ := sa_cell_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨M₀, fun M hM cc hadm => ?_⟩
  obtain ⟨hM0, h₁, h₂, hmass⟩ := h M hM cc hadm
  refine ⟨hM0, fun L _ c₀ st hst => ?_⟩
  set m₁ := volume.withDensity (fun y => ENNReal.ofReal
    (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) with hm₁
  set m₂ := volume.withDensity (fun y => ENNReal.ofReal (gaussDens M y -
    markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) with hm₂
  have : IsFiniteMeasure m₁ := isFiniteMeasure_of_le _ h₁
  have : IsFiniteMeasure m₂ := isFiniteMeasure_of_le _ h₂
  have hcell : stdCellLaw χ M D₁ D₂ Db cc = m₁.map (Prod.mk true) + m₂.map (Prod.mk false) := by
    simp only [stdCellLaw, cellLaw, Measure.dirac_prod, hm₁, hm₂]
  have hstd : stdExposed χ M D₁ D₂ Db cc L c₀ st = exposedLaw L (cellSide M) (candPeriod M) c₀
      M (markProb M) (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st := by
    rw [← hcell]; rfl
  rw [hcell] at hmass
  rw [hstd]
  exact ⟨sa_exposed_rep (markProb M) M h₁ h₂ hmass st hst,
    fun x => sa_exposed_siteDom (markProb M) M h₁ h₂ hmass st hst x⟩

/-- The exposed law at any status pattern is absolutely continuous in the potential and
dominated with mass `2` at every site (both branches of the cell containing it). -/
theorem exposed_dominated {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      ∀ (L : ℕ) [NeZero L], candPeriod M ∣ L → ∀ (c₀ : Site L) (st : Site L → Measure (ℝ × ℝ)),
      (∀ z, IsProbabilityMeasure (st z)) →
        (stdExposed χ M D₁ D₂ Db cc L c₀ st).map Prod.fst ≪ volume ∧
        ∀ x, SiteDominated (stdExposed χ M D₁ D₂ Db cc L c₀ st) M 2 x := by
  obtain ⟨M₀, h⟩ := sa_std hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨M₀, fun M hM cc hadm L _ hL c₀ st hst => ?_⟩
  have _ := hL
  obtain ⟨hM0, hrep⟩ := h M hM cc hadm
  obtain ⟨hle, hdom⟩ := hrep L c₀ st hst
  refine ⟨?_, hdom⟩
  have hst' := hst
  set D : candSet L (candPeriod M) c₀ → Measure (Bool × (ℝ × ℝ)) := fun c =>
    (st c).map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false) with hD
  have hDfin : ∀ c, IsFiniteMeasure (D c) := fun c =>
    ⟨by rw [hD]; simp only; rw [sa_branch_prob_univ]; simp⟩
  have hΛ : Measurable fun p : (candSet L (candPeriod M) c₀ → Bool × (ℝ × ℝ)) × (Site L → ℝ) =>
      (p.2 + specAvg_shift L (cellSide M) (candPeriod M) c₀ p.1,
        specAvg_strength L (candPeriod M) c₀ (markProb M) p.1) :=
    (measurable_snd.add (sa_shift_meas.comp measurable_fst)).prodMk
      ((sa_strength_meas _).comp measurable_fst)
  refine (Measure.absolutelyContinuous_of_le (Measure.map_mono hle measurable_fst)).trans ?_
  rw [Measure.map_map measurable_fst hΛ]
  refine sa_shift_ac (Measure.pi D) ?_ sa_shift_meas
  rw [sa_pi_gauss hM0]
  exact withDensity_absolutelyContinuous _ _

end ExposedLaw

section Average

variable {L : ℕ} [NeZero L]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem sa_hop_transpose : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian is symmetric. -/
private theorem sa_torusHam_transpose (v : Site L → ℝ) : (torusHam L v)ᵀ = torusHam L v := by
  simp only [torusHam, Matrix.transpose_add, sa_hop_transpose, Matrix.diagonal_transpose]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem sa_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem sa_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (sa_meas_det hA).inv.mul (sa_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem sa_scatArg_meas (γ : Site L → ℝ) (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of `Ĥ - E - iD - iξ` are measurable in the potential. -/
private theorem sa_scatArg_meas_pot (a : Site L → ℝ) (E ξ : ℝ) (i j : Site L) :
    Measurable fun v : Site L → ℝ => scatArg (torusHam L v) a E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> fun_prop

/-- The entries of `G_ξ` are measurable in (potential, strength). -/
private theorem sa_scatResolvent_meas (γ : Site L → ℝ) (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatResolvent (torusHam L w.1) (w.2 + γ) E ξ i j :=
  sa_meas_inv (sa_scatArg_meas γ E ξ) i j

/-- A translate of an absolutely continuous law is absolutely continuous. -/
private theorem sa_translate_ac {ν : Measure (Site L → ℝ)} (hν : ν ≪ volume) (a : Site L → ℝ) :
    ν.map (fun v => v + a) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply (measurable_add_const a) hs]
  refine hν ?_
  rw [measure_preimage_add_right]
  exact h0

/-- `2 √(π M / 2) ≤ 3 √M`. -/
private theorem sa_const {M : ℝ} (hM : 0 < M) :
    2 * Real.sqrt (Real.pi * M / 2) ≤ 3 * Real.sqrt M := by
  have h1 : 0 ≤ Real.pi * M / 2 := by positivity
  have hs1 := Real.sq_sqrt h1
  have hs2 := Real.sq_sqrt hM.le
  have := Real.pi_le_four
  nlinarith [Real.sqrt_nonneg (Real.pi * M / 2), Real.sqrt_nonneg M]

/-- Under the representation of `sa_exposed_rep`, with nonnegative relative strengths and
`σ ≥ 0`, almost surely the strengths are nonnegative and `Ĥ - E - i(D + diag γ)` is invertible. -/
private theorem sa_rep_ae {Lc P : ℕ} {c₀ : Site L} {M σ : ℝ} (hM : 0 < M) (hσ : 0 ≤ σ)
    (st : Site L → Measure (ℝ × ℝ)) (hst : ∀ z, IsProbabilityMeasure (st z))
    (hst0 : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) (γ : Site L → ℝ) (E : ℝ) :
    ∀ᵐ w ∂((Measure.pi fun c : candSet L P c₀ =>
          (st c).map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (fun p => (p.2 + specAvg_shift L Lc P c₀ p.1, specAvg_strength L P c₀ σ p.1)),
      (∀ z, 0 ≤ w.2 z) ∧ (scatArg (torusHam L w.1) (w.2 + γ) E 0).det ≠ 0 := by
  have := hst
  set D : candSet L P c₀ → Measure (Bool × (ℝ × ℝ)) := fun c =>
    (st c).map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false) with hD
  have hDfin : ∀ c, IsFiniteMeasure (D c) := fun c =>
    ⟨by rw [hD]; simp only; rw [sa_branch_prob_univ]; simp⟩
  set Gs := Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹) with hGs
  have hGsac : Gs ≪ volume := by
    rw [hGs, sa_pi_gauss hM]; exact withDensity_absolutelyContinuous _ _
  have hΛ : Measurable fun p : (candSet L P c₀ → Bool × (ℝ × ℝ)) × (Site L → ℝ) =>
      (p.2 + specAvg_shift L Lc P c₀ p.1, specAvg_strength L P c₀ σ p.1) :=
    (measurable_snd.add (sa_shift_meas.comp measurable_fst)).prodMk
      ((sa_strength_meas σ).comp measurable_fst)
  have hdet : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      (scatArg (torusHam L w.1) (w.2 + γ) E 0).det := sa_meas_det (sa_scatArg_meas γ E 0)
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) |
      (∀ z, 0 ≤ w.2 z) ∧ (scatArg (torusHam L w.1) (w.2 + γ) E 0).det ≠ 0} := by
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun z =>
        measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)
    · exact (measurableSet_eq_fun hdet measurable_const).compl
  rw [ae_map_iff hΛ.aemeasurable hS]
  refine (Measure.ae_prod_iff_ae_ae (hΛ hS)).2 ?_
  have hq : MeasurableSet {q : Bool × (ℝ × ℝ) | 0 ≤ q.2.1} :=
    measurableSet_le measurable_const (by fun_prop)
  have hDc : ∀ c, ∀ᵐ q ∂D c, 0 ≤ q.2.1 := fun c => by
    rw [hD]
    simp only
    rw [ae_add_measure_iff, ae_map_iff measurable_prodMk_left.aemeasurable hq,
      ae_map_iff measurable_prodMk_left.aemeasurable hq]
    exact ⟨hst0 c, (ae_dirac_iff (measurableSet_le measurable_const (by fun_prop))).2 le_rfl⟩
  have hξ : ∀ᵐ ξ ∂Measure.pi D, ∀ c, 0 ≤ (ξ c).2.1 :=
    ae_all_iff.2 fun c => (Measure.tendsto_eval_ae_ae (i := c)).eventually (hDc c)
  filter_upwards [hξ] with ξ hξ
  have hU := scatArg_ae_isUnit ((hopping L).map Complex.re)
    (specAvg_strength L P c₀ σ ξ + γ) E (sa_translate_ac hGsac (specAvg_shift L Lc P c₀ ξ))
  have hmv : Measurable fun v : Site L → ℝ =>
      (scatArg (torusHam L v) (specAvg_strength L P c₀ σ ξ + γ) E 0).det :=
    sa_meas_det (sa_scatArg_meas_pot _ E 0)
  rw [ae_map_iff (measurable_add_const _).aemeasurable] at hU
  · filter_upwards [hU] with v hv
    refine ⟨fun z => ?_, isUnit_iff_ne_zero.1 hv⟩
    simp only [specAvg_strength]
    split_ifs with h1 h2
    · exact mul_nonneg hσ (hξ _)
    · exact le_rfl
    · exact le_rfl
  · simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun hmv measurable_const).compl

/-- (37.9) on every torus with `P_* ∣ L`, for every status and completion pattern
(per-candidate laws of strength and used shift), every probe vector `γ ≥ 0` and every energy:
`E (Im G_ξ)_{xx} ≤ 3 √M` and `E ‖S_δ - S_0‖²_HS ≤ 12 √M L² δ`. -/
theorem exposed_average {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
      ∀ (L : ℕ) [NeZero L], candPeriod M ∣ L → ∀ (c₀ : Site L) (st : Site L → Measure (ℝ × ℝ)),
      (∀ z, IsProbabilityMeasure (st z)) → (∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) →
      ∀ γ : Site L → ℝ, (∀ z, 0 ≤ γ z) → ∀ E ξ δ : ℝ, 0 ≤ ξ → 0 < δ →
        (∀ x, ∫⁻ w, ENNReal.ofReal
            ((scatResolvent (torusHam L w.1) (w.2 + γ) E ξ x x).im)
              ∂stdExposed χ M D₁ D₂ Db cc L c₀ st ≤ ENNReal.ofReal (3 * Real.sqrt M)) ∧
        ∫⁻ w, ENNReal.ofReal (∑ i, ∑ j, ‖(scatMatrix (torusHam L w.1) (w.2 + γ) E δ -
            scatMatrix (torusHam L w.1) (w.2 + γ) E 0) i j‖ ^ 2)
              ∂stdExposed χ M D₁ D₂ Db cc L c₀ st ≤
          ENNReal.ofReal (12 * Real.sqrt M * (L : ℝ) ^ 2 * δ) := by
  obtain ⟨M₀, h⟩ := sa_std hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨M₀, fun M hM cc hadm L _ hL c₀ st hst hst0 γ hγ E ξ δ hξ hδ => ?_⟩
  have _ := hL
  have _ := hξ
  obtain ⟨hM0, hrep⟩ := h M hM cc hadm
  obtain ⟨hle, hdom⟩ := hrep L c₀ st hst
  set μ := stdExposed χ M D₁ D₂ Db cc L c₀ st with hμ
  have hfirst : ∀ (ξ' : ℝ) (x : Site L), ∫⁻ w, ENNReal.ofReal
      ((scatResolvent (torusHam L w.1) (w.2 + γ) E ξ' x x).im) ∂μ ≤
        ENNReal.ofReal (3 * Real.sqrt M) := fun ξ' x =>
    (sa_site_average ((hopping L).map Complex.re) (fun a => a + γ) E ξ' M 2 hM0 μ x
      (hdom x)).trans (ENNReal.ofReal_le_ofReal (sa_const hM0))
  refine ⟨fun x => hfirst ξ x, ?_⟩
  have hσ : 0 ≤ markProb M := (Real.exp_pos _).le
  have hae : ∀ᵐ w ∂μ, (∀ z, 0 ≤ w.2 z) ∧
      (scatArg (torusHam L w.1) (w.2 + γ) E 0).det ≠ 0 :=
    ae_mono hle (sa_rep_ae (Lc := cellSide M) (P := candPeriod M) (c₀ := c₀)
      hM0 hσ st hst hst0 γ E)
  calc ∫⁻ w, ENNReal.ofReal (∑ i, ∑ j, ‖(scatMatrix (torusHam L w.1) (w.2 + γ) E δ -
            scatMatrix (torusHam L w.1) (w.2 + γ) E 0) i j‖ ^ 2) ∂μ
      ≤ ∫⁻ w, ENNReal.ofReal (4 * δ) * ∑ x, ENNReal.ofReal
          ((scatResolvent (torusHam L w.1) (w.2 + γ) E 0 x x).im) ∂μ := by
        refine lintegral_mono_ae (hae.mono fun w hw => ?_)
        obtain ⟨hnn, hU⟩ := hw
        have hU' := isUnit_iff_ne_zero.2 hU
        have ha : ∀ i, 0 ≤ (w.2 + γ) i := fun i => add_nonneg (hnn i) (hγ i)
        have hb := hs_regularizer (torusHam L w.1) (sa_torusHam_transpose _) (w.2 + γ) ha E δ hδ
          hU'
        have him : ∀ i, 0 ≤ (scatResolvent (torusHam L w.1) (w.2 + γ) E 0 i i).im := fun i => by
          rw [sa_im_diag (sa_torusHam_transpose _) _ E 0 hU' i]
          exact Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [ha k]) (by positivity)
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => him i, ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hb
    _ = ENNReal.ofReal (4 * δ) * ∑ x, ∫⁻ w, ENNReal.ofReal
          ((scatResolvent (torusHam L w.1) (w.2 + γ) E 0 x x).im) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_finsetSum' _ fun x _ =>
          (ENNReal.measurable_ofReal.comp
            (Complex.measurable_im.comp (sa_scatResolvent_meas γ E 0 x x))).aemeasurable
    _ ≤ ENNReal.ofReal (4 * δ) * ∑ _x : Site L, ENNReal.ofReal (3 * Real.sqrt M) := by
        gcongr with x
        exact hfirst 0 x
    _ = ENNReal.ofReal (12 * Real.sqrt M * (L : ℝ) ^ 2 * δ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
        ring

end Average

end Anderson2D.Sampling
