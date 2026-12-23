module

public import Anderson2D.Grid.GaussConc
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The cost of one proposal

The Euclidean distance to the support of a sub-Gaussian measure, the cost `b(z) = (1 + dist)²`
of §17.1, the bound (17.1) at mass `p₀` with `c₀ = 1/8` in every dimension, and the joint
measurability of the distance for a finite kernel.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid

noncomputable section

namespace Anderson2D.Host

/-- The Euclidean distance `|x − y|` on `ℝ^ι`. -/
def eDist {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ := Real.sqrt (∑ i, (x i - y i) ^ 2)

/-- `dist(z, supp σ)` for the Euclidean distance (Section 17.1; `0` for the zero measure). -/
def suppDist {ι : Type*} [Fintype ι] (σ : Measure (ι → ℝ)) (z : ι → ℝ) : ℝ :=
  sInf ((fun y => eDist z y) '' σ.support)

/-- The cost `b(z) = (1 + dist(z, supp σ))²` of Section 17.1. -/
def cost {ι : Type*} [Fintype ι] (σ : Measure (ι → ℝ)) (z : ι → ℝ) : ℝ :=
  (1 + suppDist σ z) ^ 2

/-- `C₀(p₀) = 2 exp((1 + √(2 log(1/p₀)))²/4)`, the constant of (17.1) at mass `p₀`. -/
def costConst (p₀ : ℝ) : ℝ := 2 * Real.exp ((1 + Real.sqrt (2 * Real.log (1 / p₀))) ^ 2 / 4)

section Helpers

variable {ι : Type*} [Fintype ι]

/-- `eDist` is nonnegative. -/
private lemma eDist_nonneg (x y : ι → ℝ) : 0 ≤ eDist x y := Real.sqrt_nonneg _

/-- `eDist` is the distance of `EuclideanSpace ℝ ι`. -/
private lemma eDist_eq_dist (x y : ι → ℝ) :
    eDist x y = dist (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.dist_eq]
  simp [eDist, Real.dist_eq, sq_abs]

/-- `eDist x x = 0`. -/
private lemma eDist_self (x : ι → ℝ) : eDist x x = 0 := by simp [eDist]

/-- `eDist` is symmetric. -/
private lemma eDist_comm (x y : ι → ℝ) : eDist x y = eDist y x := by
  rw [eDist_eq_dist, eDist_eq_dist, dist_comm]

/-- The triangle inequality for `eDist`. -/
private lemma eDist_triangle (x y w : ι → ℝ) : eDist x w ≤ eDist x y + eDist y w := by
  simpa only [eDist_eq_dist] using dist_triangle (WithLp.toLp 2 x : EuclideanSpace ℝ ι) _ _

/-- `eDist` is continuous on pairs. -/
private lemma continuous_eDist : Continuous (fun q : (ι → ℝ) × (ι → ℝ) => eDist q.1 q.2) := by
  unfold eDist
  fun_prop

/-- `suppDist` is nonnegative. -/
private lemma suppDist_nonneg (σ : Measure (ι → ℝ)) (z : ι → ℝ) : 0 ≤ suppDist σ z :=
  Real.sInf_nonneg (by rintro _ ⟨y, -, rfl⟩; exact eDist_nonneg _ _)

/-- The set of distances is bounded below. -/
private lemma bddBelow_eDist_image (σ : Measure (ι → ℝ)) (z : ι → ℝ) :
    BddBelow ((fun y => eDist z y) '' σ.support) :=
  ⟨0, by rintro _ ⟨y, -, rfl⟩; exact eDist_nonneg _ _⟩

/-- `suppDist σ z` is at most the distance to any point of the support. -/
private lemma suppDist_le_eDist (σ : Measure (ι → ℝ)) (z y : ι → ℝ) (hy : y ∈ σ.support) :
    suppDist σ z ≤ eDist z y :=
  csInf_le (bddBelow_eDist_image σ z) ⟨y, hy, rfl⟩

/-- `suppDist σ` vanishes on the support. -/
private lemma suppDist_eq_zero_of_mem (σ : Measure (ι → ℝ)) {z : ι → ℝ} (hz : z ∈ σ.support) :
    suppDist σ z = 0 :=
  le_antisymm (by simpa [eDist_self] using suppDist_le_eDist σ z z hz) (suppDist_nonneg σ z)

/-- `suppDist σ` is `1`-Lipschitz for `eDist` when the support is nonempty (one direction). -/
private lemma suppDist_sub_le (σ : Measure (ι → ℝ)) (hne : σ.support.Nonempty) (x y : ι → ℝ) :
    suppDist σ x - suppDist σ y ≤ eDist x y := by
  have h : suppDist σ x - eDist x y ≤ suppDist σ y := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 := suppDist_le_eDist σ x w hw
    have h2 := eDist_triangle x y w
    linarith
  linarith

/-- `suppDist σ` is `1`-Lipschitz for `eDist` when the support is nonempty. -/
private lemma suppDist_abs_sub_le (σ : Measure (ι → ℝ)) (hne : σ.support.Nonempty)
    (x y : ι → ℝ) : |suppDist σ x - suppDist σ y| ≤ eDist x y := by
  refine abs_sub_le_iff.2 ⟨suppDist_sub_le σ hne x y, ?_⟩
  rw [eDist_comm]
  exact suppDist_sub_le σ hne y x

/-- `suppDist σ` is continuous when the support is nonempty. -/
private lemma continuous_suppDist (σ : Measure (ι → ℝ)) (hne : σ.support.Nonempty) :
    Continuous (suppDist σ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous fun y : ι → ℝ => eDist y x :=
    continuous_eDist.comp (continuous_id.prodMk continuous_const)
  have h0 : Filter.Tendsto (fun y => eDist y x) (nhds x) (nhds 0) := by
    simpa [eDist_self] using hc.tendsto x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun y => dist_nonneg) (fun y => by
    rw [Real.dist_eq]; exact suppDist_abs_sub_le σ hne y x) h0

/-- For a Gaussian `g`, `∫ exp (g²/4) ≤ 2`; in fact the integral is `√2`. -/
private lemma lintegral_exp_sq_gaussianReal :
    ∫⁻ g, ENNReal.ofReal (Real.exp (g ^ 2 / 4)) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal 2 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hfun : ∀ g : ℝ, (gaussianPDF 0 1 * fun g => ENNReal.ofReal (Real.exp (g ^ 2 / 4))) g =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * g ^ 2)) := by
    intro g
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    all_goals simp only [NNReal.coe_one, sub_zero, mul_one]
    ring
  simp_rw [hfun]
  have hint : Integrable (fun g : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * g ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun g => by positivity),
    integral_const_mul, integral_gaussian]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : √(Real.pi / (1 / 4)) = √2 * √(2 * Real.pi) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  rw [h2, ← mul_assoc, mul_comm _ (√2), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- A measurable `Y` whose exponential moments satisfy `E e^{tY} ≤ e^{t²/2}` has
`E e^{Y²/4} ≤ 2`. -/
private lemma lintegral_exp_sq_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (Y : α → ℝ) (hY : Measurable Y)
    (hint : ∀ t, Integrable (fun x => Real.exp (t * Y x)) ν)
    (hmgf : ∀ t, ∫ x, Real.exp (t * Y x) ∂ν ≤ Real.exp (t ^ 2 / 2)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (Y x ^ 2 / 4)) ∂ν ≤ ENNReal.ofReal 2 := by
  have hsq : ∀ y : ℝ, (y / √2) ^ 2 / 2 = y ^ 2 / 4 := fun y => by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hrep : ∀ y : ℝ, ENNReal.ofReal (Real.exp (y ^ 2 / 4)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (g * (y / √2))) ∂(gaussianReal 0 1) := by
    intro y
    have hm : ∫ g, Real.exp ((y / √2) * g) ∂(gaussianReal 0 1) = Real.exp ((y / √2) ^ 2 / 2) := by
      have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (y / √2)
      simpa [mgf] using this
    have hI : Integrable (fun g : ℝ => Real.exp (g * (y / √2))) (gaussianReal 0 1) := by
      simpa [mul_comm] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (y / √2)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun g => (Real.exp_pos _).le)]
    simp_rw [mul_comm _ (y / √2)]
    rw [hm, hsq]
  have hmeas : Measurable (Function.uncurry fun (x : α) (g : ℝ) =>
      ENNReal.ofReal (Real.exp (g * (Y x / √2)))) := by
    have : Measurable fun q : α × ℝ => q.2 * (Y q.1 / √2) :=
      measurable_snd.mul ((hY.comp measurable_fst).div_const _)
    exact (Real.measurable_exp.comp this).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (Y x ^ 2 / 4)) ∂ν
      = ∫⁻ x, ∫⁻ g, ENNReal.ofReal (Real.exp (g * (Y x / √2))) ∂(gaussianReal 0 1) ∂ν :=
        lintegral_congr fun x => hrep (Y x)
    _ = ∫⁻ g, ∫⁻ x, ENNReal.ofReal (Real.exp (g * (Y x / √2))) ∂ν ∂(gaussianReal 0 1) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (g ^ 2 / 4)) ∂(gaussianReal 0 1) := by
        refine lintegral_mono fun g => ?_
        have h1 : ∀ x, g * (Y x / √2) = (g / √2) * Y x := fun x => by ring
        simp_rw [h1]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint _)
          (ae_of_all _ fun x => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal ((hmgf _).trans (le_of_eq (by rw [hsq])))
    _ ≤ ENNReal.ofReal 2 := lintegral_exp_sq_gaussianReal

end Helpers

/-- (17.1) at mass `p₀` with `c₀ = 1/8`: for `σ ≤ γ` of mass at least `p₀`, the mean of
`dist(·, supp σ)` is at most `√(2 log(1/p₀))` and `∫ e^{b/8} dγ ≤ C₀(p₀)`, in every dimension. -/
theorem gaussCost_bound {ι : Type*} [Fintype ι] (σ : Measure (ι → ℝ)) (hσ : σ ≤ stdGauss ι)
    (p₀ : ℝ) (hp₀ : 0 < p₀ ∧ p₀ ≤ 1) (hmass : ENNReal.ofReal p₀ ≤ σ Set.univ) :
    Integrable (suppDist σ) (stdGauss ι) ∧
      ∫ z, suppDist σ z ∂stdGauss ι ≤ Real.sqrt (2 * Real.log (1 / p₀)) ∧
      Integrable (fun z => Real.exp (cost σ z / 8)) (stdGauss ι) ∧
      ∫ z, Real.exp (cost σ z / 8) ∂stdGauss ι ≤ costConst p₀ := by
  have hγprob : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  obtain ⟨hp0, hp1⟩ := hp₀
  have hσne : σ ≠ 0 := by
    rintro rfl
    simp at hmass
    linarith
  have hne := Measure.nonempty_support hσne
  have hlip : ∀ x y, |suppDist σ x - suppDist σ y| ≤ 1 * Real.sqrt (∑ i, (x i - y i) ^ 2) :=
    fun x y => by
      rw [one_mul]
      exact suppDist_abs_sub_le σ hne x y
  have hFint : Integrable (suppDist σ) (stdGauss ι) := (gauss_conc _ 1 0 zero_le_one hlip).1
  have hY : ∀ t : ℝ,
      Integrable (fun x => Real.exp (t * (suppDist σ x - ∫ y, suppDist σ y ∂stdGauss ι)))
          (stdGauss ι) ∧
        ∫ x, Real.exp (t * (suppDist σ x - ∫ y, suppDist σ y ∂stdGauss ι)) ∂stdGauss ι ≤
          Real.exp (t ^ 2 / 2) := fun t => by
    obtain ⟨-, h1, h2⟩ := gauss_conc _ 1 t zero_le_one hlip
    exact ⟨h1, by simpa using h2⟩
  set μ := ∫ y, suppDist σ y ∂stdGauss ι with hμ
  have hμnn : 0 ≤ μ := integral_nonneg (suppDist_nonneg σ)
  -- the mass of the zero set of the distance
  have hmassF : ENNReal.ofReal p₀ ≤ stdGauss ι {x | suppDist σ x = 0} := by
    have hu : σ Set.univ = σ σ.support := by
      have h := measure_add_measure_compl (μ := σ) (Measure.isClosed_support (μ := σ)).measurableSet
      rw [Measure.measure_compl_support, add_zero] at h
      exact h.symm
    calc ENNReal.ofReal p₀ ≤ σ Set.univ := hmass
      _ = σ σ.support := hu
      _ ≤ stdGauss ι σ.support := Measure.le_iff'.1 hσ _
      _ ≤ stdGauss ι {x | suppDist σ x = 0} :=
        measure_mono fun z hz => suppDist_eq_zero_of_mem σ hz
  have hmassR : p₀ ≤ (stdGauss ι).real {x | suppDist σ x = 0} := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hmassF
  -- the lower tail
  have hlog : ∀ s : ℝ, 0 < s → Real.log p₀ + s * μ ≤ s ^ 2 / 2 := by
    intro s hs
    obtain ⟨hint, hle⟩ := hY (-s)
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := stdGauss ι)
      (ae_of_all _ fun x => (Real.exp_pos _).le) hint (Real.exp (s * μ))
    have hsub : {x | suppDist σ x = 0} ⊆
        {x | Real.exp (s * μ) ≤ Real.exp (-s * (suppDist σ x - μ))} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hx]
      exact Real.exp_le_exp.2 (by linarith)
    have h1 : p₀ * Real.exp (s * μ) ≤ Real.exp (s ^ 2 / 2) := by
      calc p₀ * Real.exp (s * μ) ≤ (stdGauss ι).real {x | suppDist σ x = 0} * Real.exp (s * μ) := by
            gcongr
        _ ≤ (stdGauss ι).real {x | Real.exp (s * μ) ≤ Real.exp (-s * (suppDist σ x - μ))} *
              Real.exp (s * μ) :=
            mul_le_mul_of_nonneg_right (measureReal_mono hsub (measure_ne_top _ _))
              (Real.exp_pos _).le
        _ = Real.exp (s * μ) *
              (stdGauss ι).real {x | Real.exp (s * μ) ≤ Real.exp (-s * (suppDist σ x - μ))} :=
            mul_comm _ _
        _ ≤ _ := hmk
        _ ≤ Real.exp ((-s) ^ 2 / 2) := hle
        _ = Real.exp (s ^ 2 / 2) := by rw [neg_sq]
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul hp0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h2
  set m := Real.sqrt (2 * Real.log (1 / p₀)) with hm
  have hL : 0 ≤ Real.log (1 / p₀) :=
    Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmsq : m ^ 2 = 2 * Real.log (1 / p₀) := Real.sq_sqrt (by linarith)
  have hlogp : Real.log (1 / p₀) = -Real.log p₀ := by rw [one_div, Real.log_inv]
  have hmean : μ ≤ m := by
    by_contra h
    replace h := not_le.1 h
    have hμpos : 0 < μ := lt_of_le_of_lt hm0 h
    have h3 := hlog μ hμpos
    nlinarith [mul_pos (sub_pos.2 h) (add_pos_of_pos_of_nonneg hμpos hm0)]
  -- the exponential moment
  have hFcont : Continuous (suppDist σ) := continuous_suppDist σ hne
  have hlin := lintegral_exp_sq_le (stdGauss ι) (fun x => suppDist σ x - μ)
    (hFcont.sub continuous_const).measurable (fun t => (hY t).1) (fun t => (hY t).2)
  have hptw : ∀ z, Real.exp (cost σ z / 8) ≤
      Real.exp ((1 + m) ^ 2 / 4) * Real.exp ((suppDist σ z - μ) ^ 2 / 4) := by
    intro z
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (1 + μ) ^ 2 ≤ (1 + m) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    unfold cost
    nlinarith [sq_nonneg (1 + 2 * μ - suppDist σ z)]
  have hlint : ∫⁻ z, ENNReal.ofReal (Real.exp (cost σ z / 8)) ∂stdGauss ι ≤
      ENNReal.ofReal (costConst p₀) := by
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (cost σ z / 8)) ∂stdGauss ι
        ≤ ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + m) ^ 2 / 4)) *
            ENNReal.ofReal (Real.exp ((suppDist σ z - μ) ^ 2 / 4)) ∂stdGauss ι := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (hptw z)
      _ = ENNReal.ofReal (Real.exp ((1 + m) ^ 2 / 4)) *
            ∫⁻ z, ENNReal.ofReal (Real.exp ((suppDist σ z - μ) ^ 2 / 4)) ∂stdGauss ι :=
          lintegral_const_mul _
            (((hFcont.sub continuous_const).pow 2).div_const 4 |>.rexp.measurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal (Real.exp ((1 + m) ^ 2 / 4)) * ENNReal.ofReal 2 := by
          gcongr
      _ = ENNReal.ofReal (costConst p₀) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          unfold costConst
          rw [← hm]
          congr 1
          ring
  have hcont : Continuous fun z => Real.exp (cost σ z / 8) := by
    unfold cost
    fun_prop
  have hnn : 0 ≤ᵐ[stdGauss ι] fun z => Real.exp (cost σ z / 8) :=
    ae_of_all _ fun z => (Real.exp_pos _).le
  refine ⟨hFint, hmean, ⟨hcont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2
    (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hcont.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by unfold costConst; positivity) hlint

end Anderson2D.Host
