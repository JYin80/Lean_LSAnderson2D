module

public import Anderson2D.Plane.Construct
public import Anderson2D.Plane.Atom
public import Anderson2D.Plane.Column
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Parseval for the spectral kernel

The norm of the column of a bounded Borel function of the plane operator, and the atoms at a simple
eigenvalue, §3 [sec:spectral].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

open scoped ComplexConjugate

/-! ### Complex measures with a density -/

/-- The integral of a bounded Borel function against `h ν` is `∫ f h dν`. -/
private theorem parseval_integral_withDensityᵥ (ν : Measure ℝ) [IsFiniteMeasure ν] {h : ℝ → ℂ}
    (hh : Integrable h ν) {f : ℝ → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ v, ‖f v‖ ≤ B) :
    (ν.withDensityᵥ h).integral f (ContinuousLinearMap.mul ℝ ℂ) = ∫ v, f v * h v ∂ν := by
  have := ComplexMeasure.isFiniteMeasure_variation (ν.withDensityᵥ h)
  have hsimple : ∀ s : SimpleFunc ℝ ℂ, (ν.withDensityᵥ h).integral s
      (ContinuousLinearMap.mul ℝ ℂ) = ∫ v, s v * h v ∂ν := fun s => by
    have hint : ∀ s : SimpleFunc ℝ ℂ, Integrable (fun v => s v * h v) ν := fun s => by
      obtain ⟨C, hC⟩ := s.exists_forall_norm_le
      exact hh.bdd_mul s.aestronglyMeasurable (Eventually.of_forall hC)
    induction s using SimpleFunc.induction with
    | const c hs =>
      rename_i s
      have e : (⇑(SimpleFunc.piecewise s hs (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0))) =
          s.indicator fun _ => c := by
        ext v; by_cases hv : v ∈ s <;> simp [hv]
      rw [e, VectorMeasure.integral_indicator_const c hs, withDensityᵥ_apply hh hs,
        ContinuousLinearMap.mul_apply', ← integral_const_mul, ← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      by_cases hv : v ∈ s <;> simp [hv]
    | add _ h1 h2 =>
      rename_i s t _
      have e1 : ∀ s : SimpleFunc ℝ ℂ, Integrable s (ν.withDensityᵥ h).variation :=
        fun s => s.integrable_of_isFiniteMeasure
      rw [FunLike.coe_add, VectorMeasure.integral_add (e1 s) (e1 t), h1, h2,
        ← integral_add (hint s) (hint t)]
      simp only [Pi.add_apply, add_mul]
  have hfs := hf.stronglyMeasurable
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hlim : ∀ v, Tendsto (fun n => hfs.approxBounded B n v) atTop (𝓝 (f v)) := fun v =>
    hfs.tendsto_approxBounded_of_norm_le (hB v)
  have hbd : ∀ n v, ‖hfs.approxBounded B n v‖ ≤ B := fun n v => hfs.norm_approxBounded_le hB0 n v
  have h1 : Tendsto (fun n => (ν.withDensityᵥ h).integral (hfs.approxBounded B n)
      (ContinuousLinearMap.mul ℝ ℂ)) atTop
      (𝓝 ((ν.withDensityᵥ h).integral f (ContinuousLinearMap.mul ℝ ℂ))) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hfs.approxBounded B n).aestronglyMeasurable) (integrable_const B)
      (fun n => Eventually.of_forall (hbd n)) (Eventually.of_forall hlim)
  have h2 : Tendsto (fun n => ∫ v, hfs.approxBounded B n v * h v ∂ν) atTop
      (𝓝 (∫ v, f v * h v ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => B * ‖h v‖)
      (fun n => (hfs.approxBounded B n).aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (hh.norm.const_mul B) (fun n => Eventually.of_forall fun v => ?_)
      (Eventually.of_forall fun v => (hlim v).mul_const _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd n v) (norm_nonneg _)
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hsimple _).symm)

/-- `v − z ≠ 0` for real `v` and nonreal `z`. -/
private theorem parseval_sub_ne {z : ℂ} (hz : z.im ≠ 0) (v : ℝ) : (v : ℂ) - z ≠ 0 := fun h =>
  hz (by simpa using congrArg Complex.im h)

/-- The Stieltjes integrand is continuous at nonreal `z`. -/
private theorem parseval_continuous {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun v : ℝ => ((v : ℂ) - z)⁻¹ :=
  (Complex.continuous_ofReal.sub continuous_const).inv₀ (parseval_sub_ne hz)

/-- `|(v − z)⁻¹| ≤ 1/|Im z|` for real `v`. -/
private theorem parseval_norm_inv_le {z : ℂ} (hz : z.im ≠ 0) (v : ℝ) :
    ‖((v : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  have h1 : |z.im| ≤ ‖(v : ℂ) - z‖ := by simpa using Complex.abs_im_le_norm ((v : ℂ) - z)
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.2 hz) h1

/-- A finite measure as a complex measure with density one. -/
private theorem parseval_integral_diag (M : ℝ) (ω : Plane → ℝ) (x : Plane) {f : ℝ → ℂ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ v, ‖f v‖ ≤ B) :
    (spectralKernel M ω x x).integral f (ContinuousLinearMap.mul ℝ ℂ) =
      ∫ v, f v ∂(spectralKernel M ω x x).variation := by
  have := ComplexMeasure.isFiniteMeasure_variation (spectralKernel M ω x x)
  have h : spectralKernel M ω x x =
      (spectralKernel M ω x x).variation.withDensityᵥ fun _ => (1 : ℂ) := by
    refine VectorMeasure.ext fun s hs => ?_
    rw [withDensityᵥ_apply (integrable_const _) hs, (spectralKernel_diag M ω x).2 s hs,
      setIntegral_const]
    simp [Measure.real]
  conv_lhs => rw [h]
  rw [parseval_integral_withDensityᵥ _ (integrable_const _) hf hB]
  simp

/-! ### The Ward identity for two spectral parameters -/

/-- Squared norms of an `ℓ²` function are summable. -/
private theorem parseval_summable_sq {f : Plane → ℂ} (hf : Memℓp f 2) :
    Summable fun y => ‖f y‖ ^ 2 := by
  simpa using hf.summable (by norm_num)

/-- The pairing of two `ℓ²` functions converges absolutely. -/
private theorem parseval_summable_mul {f g : Plane → ℂ} (hf : Summable fun y => ‖f y‖ ^ 2)
    (hg : Summable fun y => ‖g y‖ ^ 2) : Summable fun y => conj (f y) * g y := by
  refine Summable.of_norm_bounded (hf.add hg) fun y => ?_
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖f y‖ - ‖g y‖), norm_nonneg (f y), norm_nonneg (g y)]

/-- A shift moves to the other entry of the pairing by reindexing the plane. -/
private theorem parseval_shift {f g : Plane → ℂ} (hf : Summable fun y => ‖f y‖ ^ 2)
    (hg : Summable fun y => ‖g y‖ ^ 2) (a : Plane) :
    HasSum (fun y => conj (f y) * g (y + a) - conj (f (y - a)) * g y) 0 := by
  have hs : ∀ {f : Plane → ℂ}, (Summable fun y => ‖f y‖ ^ 2) → ∀ a : Plane,
      Summable fun y => ‖f (y + a)‖ ^ 2 := fun hf a => hf.comp_injective (add_left_injective a)
  have h1 := parseval_summable_mul hf (hs hg a)
  have h2 : Summable fun y => conj (f (y - a)) * g y := by
    refine parseval_summable_mul ?_ hg
    simpa only [sub_eq_add_neg] using hs hf (-a)
  have h3 : ∑' y, conj (f y) * g (y + a) = ∑' y, conj (f (y - a)) * g y := by
    rw [← (Equiv.addRight a).tsum_eq fun y => conj (f (y - a)) * g y]
    simp
  simpa [h3] using h1.hasSum.sub h2.hasSum

/-- `(z − w̄)⟨k, g⟩ = g(x) − conj k(x)` for the columns `g` at `z` and `k` at `w` of the
operator of (2.1) [eq:model]. -/
private theorem parseval_ward {M : ℝ} {ω : Plane → ℝ} {z w : ℂ} {x : Plane} {g k : Plane → ℂ}
    (hg : IsResolventColumn M ω z x g) (hk : IsResolventColumn M ω w x k) :
    (z - conj w) * ∑' y, conj (k y) * g y = g x - conj (k x) := by
  have hgs := parseval_summable_sq hg.1
  have hks := parseval_summable_sq hk.1
  have h2 := (((parseval_shift hks hgs (1, 0)).add (parseval_shift hks hgs (-(1, 0)))).add
    (parseval_shift hks hgs (0, 1))).add (parseval_shift hks hgs (-(0, 1)))
  simp only [add_zero, sub_neg_eq_add, ← sub_eq_add_neg] at h2
  have h1 := ((parseval_summable_mul hks hgs).hasSum.mul_left (z - conj w)).add
    ((hasSum_ite_eq x (conj (k x))).sub (hasSum_ite_eq x (g x)))
  have h3 := h1.unique (h2.congr_fun fun y => ?_)
  · linear_combination h3
  · have e1 := hg.2 y
    have e2 := congrArg conj (hk.2 y)
    simp only [planeApply, map_add, map_sub, map_mul, Complex.conj_ofReal] at e1 e2
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, map_one] at e1 e2 ⊢
      linear_combination (-conj (k y)) * e1 + g y * e2
    · simp only [ite_eq_right hy, map_zero] at e1 e2 ⊢
      linear_combination (-conj (k y)) * e1 + g y * e2

/-- `⟨g^w, g^z⟩ = ∫ conj (v − w)⁻¹ (v − z)⁻¹ dμ_xx(v)` when `z ≠ w̄`. -/
private theorem parseval_pair_of_ne {M : ℝ} {ω : Plane → ℝ} {z w : ℂ} (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) (hne : z ≠ conj w) (x : Plane) :
    ∑' y, conj ((spectralKernel M ω y x).integral (fun v : ℝ => ((v : ℂ) - w)⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ)) *
      (spectralKernel M ω y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ) =
      ∫ v : ℝ, conj ((v : ℂ) - w)⁻¹ * ((v : ℂ) - z)⁻¹
        ∂(spectralKernel M ω x x).variation := by
  have := ComplexMeasure.isFiniteMeasure_variation (spectralKernel M ω x x)
  have hker := isSpectralKernel_spectralKernel M ω
  have key := parseval_ward (hker x z hz) (hker x w hw)
  have hi : ∀ {z : ℂ}, z.im ≠ 0 → Integrable (fun v : ℝ => ((v : ℂ) - z)⁻¹)
      (spectralKernel M ω x x).variation := fun hz =>
    Integrable.of_bound (parseval_continuous hz).aestronglyMeasurable _
      (Eventually.of_forall (parseval_norm_inv_le hz))
  rw [parseval_integral_diag M ω x (parseval_continuous hz).measurable (parseval_norm_inv_le hz),
    parseval_integral_diag M ω x (parseval_continuous hw).measurable (parseval_norm_inv_le hw),
    ← integral_conj] at key
  have hiw : Integrable (fun v : ℝ => conj ((v : ℂ) - w)⁻¹)
      (spectralKernel M ω x x).variation := by
    refine Integrable.of_bound
      (Complex.continuous_conj.comp (parseval_continuous hw)).aestronglyMeasurable (|w.im|⁻¹)
      (Eventually.of_forall fun v => ?_)
    rw [RCLike.norm_conj]
    exact parseval_norm_inv_le hw v
  rw [← integral_sub (hi hz) hiw] at key
  have hd : z - conj w ≠ 0 := sub_ne_zero.2 hne
  refine mul_left_cancel₀ hd (key.trans ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h1 := parseval_sub_ne hz v
  have h2 : (v : ℂ) - conj w ≠ 0 := parseval_sub_ne (by simpa using hw) v
  simp only [map_inv₀, map_sub, Complex.conj_ofReal]
  field_simp
  ring

/-- `⟨g^w, g^z⟩ = ∫ conj (v − w)⁻¹ (v − z)⁻¹ dμ_xx(v)` for all nonreal `z, w`. -/
private theorem parseval_pair (M : ℝ) (ω : Plane → ℝ) {z w : ℂ} (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) (x : Plane) :
    ∑' y, conj ((spectralKernel M ω y x).integral (fun v : ℝ => ((v : ℂ) - w)⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ)) *
      (spectralKernel M ω y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ) =
      ∫ v : ℝ, conj ((v : ℂ) - w)⁻¹ * ((v : ℂ) - z)⁻¹
        ∂(spectralKernel M ω x x).variation := by
  by_cases hne : z = conj w
  swap
  · exact parseval_pair_of_ne hz hw hne x
  have := ComplexMeasure.isFiniteMeasure_variation (spectralKernel M ω x x)
  have hker := isSpectralKernel_spectralKernel M ω
  -- approximate `z` by `z + i Im z / (n + 1)`
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : ∀ n, 0 < t n := fun n => by positivity
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set u : ℕ → ℂ := fun n => z + ((z.im * t n : ℝ) : ℂ) * Complex.I
  have hu : ∀ n, (u n).im = z.im * (1 + t n) := fun n => by simp [u]; ring
  have hu0 : ∀ n, (u n).im ≠ 0 := fun n => by
    rw [hu]; exact mul_ne_zero hz (by linarith [ht n])
  have hune : ∀ n, u n ≠ conj w := fun n h => by
    rw [← hne] at h
    have h' := congrArg Complex.im h
    rw [hu] at h'
    exact mul_ne_zero hz (ht n).ne' (by linarith)
  have habs : ∀ n, |z.im| ≤ |(u n).im| := fun n => by
    rw [hu, abs_mul]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rw [abs_of_pos (by linarith [ht n])]
    linarith [ht n]
  have hbd : ∀ n (v : ℝ), ‖((v : ℂ) - u n)⁻¹‖ ≤ |z.im|⁻¹ := fun n v =>
    (parseval_norm_inv_le (hu0 n) v).trans (inv_anti₀ (abs_pos.2 hz) (habs n))
  have hulim : Tendsto u atTop (𝓝 z) := by
    have h := ((Complex.continuous_ofReal.tendsto _).comp (ht0.const_mul z.im)).mul_const Complex.I
    simpa [u, Function.comp_def] using h.const_add z
  have hlim : ∀ v : ℝ, Tendsto (fun n => ((v : ℂ) - u n)⁻¹) atTop (𝓝 ((v : ℂ) - z)⁻¹) := fun v =>
    (hulim.const_sub _).inv₀ (parseval_sub_ne hz v)
  have hcol : ∀ y, Tendsto (fun n => (spectralKernel M ω y x).integral
      (fun v : ℝ => ((v : ℂ) - u n)⁻¹) (ContinuousLinearMap.mul ℝ ℂ)) atTop
      (𝓝 ((spectralKernel M ω y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ))) := fun y => by
    have := ComplexMeasure.isFiniteMeasure_variation (spectralKernel M ω y x)
    exact VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => |z.im|⁻¹)
      (fun n => (parseval_continuous (hu0 n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hbd n)) (Eventually.of_forall hlim)
  have hL := tendsto_tsum_conj_mul (C := 1 / z.im ^ 2) (hker x w hw).1
    (fun n => (hker x (u n) (hu0 n)).1) (fun n => ?_) hcol
  · have hR : Tendsto (fun n => ∫ v : ℝ, conj ((v : ℂ) - w)⁻¹ * ((v : ℂ) - u n)⁻¹
        ∂(spectralKernel M ω x x).variation) atTop
        (𝓝 (∫ v : ℝ, conj ((v : ℂ) - w)⁻¹ * ((v : ℂ) - z)⁻¹
          ∂(spectralKernel M ω x x).variation)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => |w.im|⁻¹ * |z.im|⁻¹)
        (fun n => ((Complex.continuous_conj.comp (parseval_continuous hw)).mul
          (parseval_continuous (hu0 n))).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun v => ?_)
        (Eventually.of_forall fun v => (hlim v).const_mul _)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (parseval_norm_inv_le hw v) (hbd n v) (norm_nonneg _) (by positivity)
    exact tendsto_nhds_unique hL
      (hR.congr fun n => (parseval_pair_of_ne (hu0 n) hw (hune n) x).symm)
  · refine ((hker x (u n) (hu0 n)).tsum_le (hu0 n)).trans ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← sq_abs z.im, ← sq_abs (u n).im]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs n) 2

/-! ### The isometry -/

/-- The Stieltjes integrands at nonreal points span a dense subspace of `L²` of a finite
measure. -/
private theorem parseval_dense (ν : Measure ℝ) [IsFiniteMeasure ν]
    {r : {z : ℂ // z.im ≠ 0} → Lp ℂ 2 ν}
    (hr : ∀ z, r z =ᵐ[ν] fun v : ℝ => ((v : ℂ) - z)⁻¹) :
    DenseRange (Finsupp.linearCombination ℂ r) := by
  have h : (Submodule.span ℂ (Set.range r)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro h hh
    have hint : Integrable h ν := (Lp.memLp h).integrable (by norm_num)
    have h0 : ν.withDensityᵥ h = 0 := by
      refine ComplexMeasure.ext_of_stieltjes fun z hz => ?_
      rw [parseval_integral_withDensityᵥ ν hint (parseval_continuous hz).measurable
        (parseval_norm_inv_le hz), VectorMeasure.integral_zero_vectorMeasure]
      have hz' : (conj z).im ≠ 0 := by simpa using hz
      have h1 := (Submodule.mem_orthogonal _ _).1 hh (r ⟨conj z, hz'⟩)
        (Submodule.subset_span ⟨_, rfl⟩)
      rw [L2.inner_def] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [hr ⟨conj z, hz'⟩] with v hv
      rw [hv, RCLike.inner_apply]
      simp [mul_comm]
    have h2 : h =ᵐ[ν] (0 : ℝ → ℂ) :=
      hint.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _) (by rw [h0, withDensityᵥ_zero])
    exact (Lp.eq_zero_iff_ae_eq_zero).2 h2
  have h' := (Submodule.dense_iff_topologicalClosure_eq_top).2 h
  rw [← Finsupp.range_linearCombination] at h'
  exact h'

/-- Parseval for a bounded Borel `f`: `∑_y |∫ f dμ_yx|² = ∫ |f|² dμ_xx`. -/
theorem spectralKernel_parseval (M : ℝ) (ω : Plane → ℝ) {f : ℝ → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ v, ‖f v‖ ≤ B) (x : Plane) :
    HasSum (fun y => ‖(spectralKernel M ω y x).integral f (ContinuousLinearMap.mul ℝ ℂ)‖ ^ 2)
      (∫ v, ‖f v‖ ^ 2 ∂(spectralKernel M ω x x).variation) := by
  have := ComplexMeasure.isFiniteMeasure_variation (spectralKernel M ω x x)
  set ν := (spectralKernel M ω x x).variation with hν
  have hker := isSpectralKernel_spectralKernel M ω
  have hmem : ∀ {f : ℝ → ℂ} {B : ℝ}, Measurable f → (∀ v, ‖f v‖ ≤ B) → MemLp f 2 ν :=
    fun hf hB => MemLp.of_bound hf.aestronglyMeasurable _ (Eventually.of_forall hB)
  let r : {z : ℂ // z.im ≠ 0} → Lp ℂ 2 ν := fun z =>
    (hmem (parseval_continuous z.property).measurable (parseval_norm_inv_le z.property)).toLp _
  have hr : ∀ z, r z =ᵐ[ν] fun v : ℝ => ((v : ℂ) - z)⁻¹ := fun z => MemLp.coeFn_toLp _
  let c : {z : ℂ // z.im ≠ 0} → lp (fun _ : Plane => ℂ) 2 := fun z => ⟨_, (hker x z z.property).1⟩
  have hc : ∀ z y, c z y = (spectralKernel M ω y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹)
    (ContinuousLinearMap.mul ℝ ℂ) := fun _ _ => rfl
  have hrc : ∀ z w, inner ℂ (c w) (c z) = inner ℂ (r w) (r z) := fun z w => by
    rw [lp.inner_eq_tsum, L2.inner_def]
    simp only [RCLike.inner_apply', hc]
    refine (parseval_pair M ω z.property w.property x).trans (integral_congr_ae ?_)
    filter_upwards [hr z, hr w] with v h1 h2
    rw [h1, h2]
  have hnorm : ∀ a, ‖Finsupp.linearCombination ℂ c a‖ = ‖Finsupp.linearCombination ℂ r a‖ := by
    intro a
    have h : (inner ℂ (Finsupp.linearCombination ℂ c a) (Finsupp.linearCombination ℂ c a) : ℂ) =
        inner ℂ (Finsupp.linearCombination ℂ r a) (Finsupp.linearCombination ℂ r a) := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
        inner_smul_left, inner_smul_right, hrc]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _
      (Finsupp.linearCombination ℂ r a), h]
  have hdense := parseval_dense ν hr
  let V : Lp ℂ 2 ν →ₗᵢ[ℂ] lp (fun _ : Plane => ℂ) 2 :=
    (Finsupp.linearCombination ℂ c).extendOfIsometry hdense hnorm
  have hVr : ∀ z, V (r z) = c z := fun z => by
    have h := (Finsupp.linearCombination ℂ c).extendOfIsometry_eq hdense hnorm (Finsupp.single z 1)
    simpa using h
  -- each entry of the isometry is the integral against a density
  have hent : ∀ {f : ℝ → ℂ} {B : ℝ} (hf : Measurable f) (hB : ∀ v, ‖f v‖ ≤ B) (y : Plane),
      V ((hmem hf hB).toLp f) y =
        (spectralKernel M ω y x).integral f (ContinuousLinearMap.mul ℝ ℂ) := by
    intro f B hf hB y
    set h : Lp ℂ 2 ν := ContinuousLinearMap.adjoint V.toContinuousLinearMap (lp.single 2 y (1 : ℂ))
    have hV : ∀ F : Lp ℂ 2 ν, V F y = ∫ v, F v * conj (h v) ∂ν := fun F => by
      have h1 : inner ℂ h F = V F y := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        change inner ℂ (lp.single 2 y (1 : ℂ)) (V F) = V F y
        rw [lp.inner_single_left]
        simp
      rw [← h1, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp [RCLike.inner_apply])
    have hint : Integrable (fun v => conj (h v)) ν := by
      have h1 : Integrable h ν := (Lp.memLp h).integrable (by norm_num)
      exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp h1)
    have hdens : ∀ {f : ℝ → ℂ} {B : ℝ} (hf : Measurable f) (hB : ∀ v, ‖f v‖ ≤ B),
        V ((hmem hf hB).toLp f) y = (ν.withDensityᵥ fun v => conj (h v)).integral f
          (ContinuousLinearMap.mul ℝ ℂ) := fun {f B} hf hB => by
      rw [hV, parseval_integral_withDensityᵥ ν hint hf hB]
      refine integral_congr_ae ?_
      filter_upwards [(hmem hf hB).coeFn_toLp] with v hv
      rw [hv]
    have hμ : (ν.withDensityᵥ fun v => conj (h v)) = spectralKernel M ω y x := by
      refine ComplexMeasure.ext_of_stieltjes fun z hz => ?_
      rw [← hdens (parseval_continuous hz).measurable (parseval_norm_inv_le hz)]
      exact (congrFun (congrArg _ (hVr ⟨z, hz⟩)) y)
    rw [hdens hf hB, hμ]
  set F : Lp ℂ 2 ν := (hmem hf hB).toLp f
  have h1 : HasSum (fun y => ‖V F y‖ ^ 2) (‖V F‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (V F)
  have h2 : ‖V F‖ ^ 2 = ∫ v, ‖f v‖ ^ 2 ∂ν := by
    rw [V.norm_map, @norm_sq_eq_re_inner ℂ, L2.inner_def]
    have e : ∫ v, inner ℂ (F v) (F v) ∂ν = ((∫ v, ‖f v‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [(hmem hf hB).coeFn_toLp] with v hv
      rw [hv, inner_self_eq_norm_sq_to_K]
      simp
    rw [e]
    simp
  rw [h2] at h1
  exact h1.congr_fun fun y => by rw [hent hf hB y]

/-! ### Atoms at a simple eigenvalue -/

/-- `⟨ψ, 1_{e}(H) δ_x⟩ = conj ψ(x)` for an eigenvector `ψ` at `e`. -/
private theorem parseval_atom_pair {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ : Plane → ℂ}
    (hψ : IsPlaneEigen M ω e ψ) (x : Plane) :
    ∑' y, conj (ψ y) * spectralKernel M ω y x {e} = conj (ψ x) := by
  have h := isSpectralKernel_spectralKernel M ω
  set η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη : ∀ n, 0 < η n := fun n => by positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hN := fun n => normalized_column h x e (hη n)
  have hlim := tendsto_tsum_conj_mul hψ.1 (fun n => (hN n).1) (fun n => (hN n).2.2.1)
    fun y => ComplexMeasure.tendsto_resolvent_atom (spectralKernel M ω y x) e hη hη0
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ?_)
  set z : ℂ := (e : ℂ) + (η n : ℂ) * Complex.I
  have hz : z.im ≠ 0 := by simp [z, (hη n).ne']
  have hne : (η n : ℂ) ≠ 0 := by exact_mod_cast (hη n).ne'
  have hd : (e : ℂ) - z = -((η n : ℂ) * Complex.I) := by simp only [z]; ring
  symm
  calc _ = -(Complex.I * (η n : ℂ)) * ∑' y, conj (ψ y) * (spectralKernel M ω y x).integral
          (fun v : ℝ => ((v : ℂ) - z)⁻¹) (ContinuousLinearMap.mul ℝ ℂ) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun y => by ring
    _ = conj (ψ x) := by
        rw [(h x z hz).tsum_conj_mul hz hψ, hd]
        field_simp

/-- At a simple eigenvalue the atoms are `μ_yx({e}) = ψ(y) conj ψ(x)` for a unit eigenvector. -/
theorem spectralKernel_atom_eq {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ : Plane → ℂ}
    (hS : SimpleOn M ω {e}) (hψ : IsPlaneEigen M ω e ψ) (hu : IsUnitVec ψ) (x y : Plane) :
    spectralKernel M ω y x {e} = ψ y * star (ψ x) := by
  have hpair := parseval_atom_pair hψ x
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ∀ y, spectralKernel M ω y x {e} = s * ψ y := by
    by_cases h0 : spectralKernel M ω x x {e} = 0
    · refine ⟨0, fun y => ?_⟩
      -- Parseval at the indicator of the point `e`
      have hP := spectralKernel_parseval M ω (f := ({e} : Set ℝ).indicator fun _ => (1 : ℂ))
        (measurable_const.indicator (measurableSet_singleton e)) (B := 1)
        (fun v => (norm_indicator_le_norm_self _ _).trans (by simp)) x
      have hzero : ∫ v, ‖({e} : Set ℝ).indicator (fun _ => (1 : ℂ)) v‖ ^ 2
          ∂(spectralKernel M ω x x).variation = 0 := by
        have h1 := (spectralKernel_diag M ω x).2 {e} (measurableSet_singleton e)
        rw [h0] at h1
        have h2 : (fun v => ‖({e} : Set ℝ).indicator (fun _ => (1 : ℂ)) v‖ ^ 2) =
            ({e} : Set ℝ).indicator fun _ => (1 : ℝ) := by
          ext v; by_cases hv : v = e <;> simp [hv]
        rw [h2, integral_indicator_const _ (measurableSet_singleton e), Measure.real,
          Complex.ofReal_eq_zero.1 h1.symm, zero_smul]
      rw [hzero] at hP
      have h3 := (hasSum_zero_iff_of_nonneg fun _ => sq_nonneg _).1 hP
      have h4 := congrFun h3 y
      have := ComplexMeasure.isFiniteMeasure_variation (spectralKernel M ω y x)
      rw [VectorMeasure.integral_indicator_const (1 : ℂ) (measurableSet_singleton e)] at h4
      simpa using h4
    · obtain ⟨s, hs⟩ := hS e rfl ψ _ hψ
        (isPlaneEigen_of_atom (isSpectralKernel_spectralKernel M ω) h0)
      exact ⟨s, fun y => congrFun hs y⟩
  have hsval : s = conj (ψ x) := by
    rw [← hpair]
    have h1 : ∀ y, conj (ψ y) * spectralKernel M ω y x {e} = s * ((‖ψ y‖ ^ 2 : ℝ) : ℂ) :=
      fun y => by rw [hs y, Complex.ofReal_pow, ← Complex.conj_mul']; ring
    rw [tsum_congr h1, tsum_mul_left, ← Complex.ofReal_tsum, hu.2]
    simp
  rw [hs y, hsval, mul_comm]
  rfl

end Anderson2D
