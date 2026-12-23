module

public import Anderson2D.Plane.Column
public import Anderson2D.Plane.Stieltjes
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Atoms of the spectral kernel and eigenvectors

An atom of the diagonal spectral measure at `e` gives an `ℓ²` eigenvector at `e`, and an
eigenvector at `e` that does not vanish at `x` gives an atom of `μ_xx` at `e`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace Anderson2D

/-- A complex constant factor on the left comes out of the integral against a complex measure. -/
private theorem atom_integral_const_mul (ν : ComplexMeasure ℝ) (c : ℂ) (f : ℝ → ℂ) :
    ν.integral (fun v => c * f v) (ContinuousLinearMap.mul ℝ ℂ) =
      c * ν.integral f (ContinuousLinearMap.mul ℝ ℂ) := by
  have h : ∀ (a : ℂ) (s : Set ℝ) (x : ℂ),
      VectorMeasure.transpose ν (ContinuousLinearMap.mul ℝ ℂ) s (a • x) =
        a • VectorMeasure.transpose ν (ContinuousLinearMap.mul ℝ ℂ) s x := fun a s x => by
    change (a * x) * ν s = a * (x * ν s)
    ring
  rw [VectorMeasure.integral_eq_setToFun, VectorMeasure.integral_eq_setToFun]
  exact setToFun_smul (𝕜 := ℂ)
    (dominatedFinMeasAdditive_cbmApplyMeasure ν _) h c f

/-- `−iη ∫ (v − e − iη)⁻¹ dν → ν({e})` along any `η_n → 0⁺`. -/
theorem ComplexMeasure.tendsto_resolvent_atom (ν : ComplexMeasure ℝ) (e : ℝ) {η : ℕ → ℝ}
    (hη : ∀ n, 0 < η n) (hη0 : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => -(Complex.I * (η n : ℂ)) *
      ν.integral (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η n : ℂ) * Complex.I))⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ)) atTop (𝓝 (ν {e})) := by
  set z : ℕ → ℂ := fun n => (e : ℂ) + (η n : ℂ) * Complex.I with hz
  have hzim : ∀ n, (z n).im = η n := fun n => by simp [z]
  have hne : ∀ n (v : ℝ), (v : ℂ) - z n ≠ 0 := fun n v h => by
    have h' := congrArg Complex.im h
    rw [Complex.sub_im, Complex.ofReal_im, hzim, Complex.zero_im, zero_sub, neg_eq_zero] at h'
    exact (hη n).ne' h'
  have hbound : ∀ n (v : ℝ), ‖-(Complex.I * (η n : ℂ)) * ((v : ℂ) - z n)⁻¹‖ ≤ 1 := fun n v => by
    have h1 : η n ≤ ‖(v : ℂ) - z n‖ := by
      have := Complex.abs_im_le_norm ((v : ℂ) - z n)
      simpa [hzim, abs_of_pos (hη n)] using this
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (hη n).le, norm_inv, ← div_eq_mul_inv]
    exact (div_le_one ((hη n).trans_le h1)).2 h1
  have hηc : Tendsto (fun n => (η n : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hη0
    simpa [Function.comp_def] using this
  have hlim : ∀ v : ℝ, Tendsto (fun n => -(Complex.I * (η n : ℂ)) * ((v : ℂ) - z n)⁻¹) atTop
      (𝓝 (({e} : Set ℝ).indicator (fun _ => (1 : ℂ)) v)) := fun v => by
    by_cases hv : v = e
    · rw [Set.indicator_of_mem (by simpa using hv)]
      refine tendsto_const_nhds.congr fun n => ?_
      have h : (v : ℂ) - z n = -(Complex.I * (η n : ℂ)) := by
        rw [hv]; simp only [z]; ring
      rw [← h, mul_inv_cancel₀ (hne n v)]
    · rw [Set.indicator_of_notMem (by simpa using hv)]
      have hne0 : (v : ℂ) - e ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hv)
      have h1 : Tendsto (fun n => (v : ℂ) - z n) atTop (𝓝 ((v : ℂ) - e)) := by
        have h := (tendsto_const_nhds (x := (v : ℂ)) (f := atTop (α := ℕ))).sub
          ((tendsto_const_nhds (x := (e : ℂ))).add (hηc.mul_const Complex.I))
        simpa [z] using h
      simpa using ((hηc.const_mul Complex.I).neg).mul (h1.inv₀ hne0)
  have hD : Tendsto (fun n => ν.integral
      (fun v : ℝ => -(Complex.I * (η n : ℂ)) * ((v : ℂ) - z n)⁻¹) (ContinuousLinearMap.mul ℝ ℂ))
      atTop (𝓝 (ν.integral (({e} : Set ℝ).indicator fun _ => (1 : ℂ))
        (ContinuousLinearMap.mul ℝ ℂ))) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).inv₀
        (hne n))).aestronglyMeasurable)
      (integrable_const 1) (fun n => Eventually.of_forall (hbound n))
      (Eventually.of_forall hlim)
  rw [VectorMeasure.integral_indicator_const (1 : ℂ) (measurableSet_singleton e),
    ContinuousLinearMap.mul_apply', one_mul] at hD
  exact hD.congr fun n => atom_integral_const_mul ν _ _

/-- Fatou for `ℓ²(ℤ²)`: a pointwise limit of vectors with `‖g_n‖² ≤ a_n → A` is in
`ℓ²` with `‖f‖² ≤ A`. -/
theorem memℓp_two_of_tendsto {g : ℕ → Plane → ℂ} {f : Plane → ℂ} {a : ℕ → ℝ} {A : ℝ}
    (hg : ∀ n, Memℓp (g n) 2) (hb : ∀ n, ∑' y, ‖g n y‖ ^ 2 ≤ a n)
    (ha : Tendsto a atTop (𝓝 A)) (hf : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (f y))) :
    Memℓp f 2 ∧ ∑' y, ‖f y‖ ^ 2 ≤ A := by
  have hsg : ∀ n, Summable fun y => ‖g n y‖ ^ 2 := fun n => by
    simpa using (hg n).summable (by norm_num)
  have hF : ∀ F : Finset Plane, ∑ y ∈ F, ‖f y‖ ^ 2 ≤ A := fun F =>
    le_of_tendsto_of_tendsto' (tendsto_finsetSum F fun y _ => (hf y).norm.pow 2) ha fun n =>
      ((hsg n).sum_le_tsum F fun _ _ => sq_nonneg _).trans (hb n)
  have hsf : Summable fun y => ‖f y‖ ^ 2 := summable_of_sum_le (fun _ => sq_nonneg _) hF
  exact ⟨memℓp_gen (by simpa using hsf), Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hF⟩

/-- The product of the norms of two functions with summable squared norms is summable. -/
private theorem atom_summable_norm_mul {u v : Plane → ℂ} (hu : Summable fun y => ‖u y‖ ^ 2)
    (hv : Summable fun y => ‖v y‖ ^ 2) : Summable fun y => ‖u y‖ * ‖v y‖ := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun y => ?_) (hu.add hv)
  nlinarith [sq_nonneg (‖u y‖ - ‖v y‖), norm_nonneg (u y), norm_nonneg (v y)]

/-- Bounded pointwise convergence in `ℓ²(ℤ²)` gives weak convergence. -/
theorem tendsto_tsum_conj_mul {ψ f : Plane → ℂ} {g : ℕ → Plane → ℂ} {C : ℝ}
    (hψ : Memℓp ψ 2) (hg : ∀ n, Memℓp (g n) 2) (hb : ∀ n, ∑' y, ‖g n y‖ ^ 2 ≤ C)
    (hf : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (f y))) :
    Tendsto (fun n => ∑' y, conj (ψ y) * g n y) atTop (𝓝 (∑' y, conj (ψ y) * f y)) := by
  have hsψ : Summable fun y => ‖ψ y‖ ^ 2 := by simpa using hψ.summable (by norm_num)
  obtain ⟨hmf, hfC⟩ := memℓp_two_of_tendsto hg hb tendsto_const_nhds hf
  have hsf : Summable fun y => ‖f y‖ ^ 2 := by simpa using hmf.summable (by norm_num)
  have hsg : ∀ n, Summable fun y => ‖g n y‖ ^ 2 := fun n => by
    simpa using (hg n).summable (by norm_num)
  have hC : 0 ≤ C := (tsum_nonneg fun _ => sq_nonneg _).trans (hb 0)
  have hsq : ∀ n y, ‖g n y - f y‖ ^ 2 ≤ 2 * (‖g n y‖ ^ 2 + ‖f y‖ ^ 2) := fun n y => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g n y) (f y)) 2
    nlinarith [sq_nonneg (‖g n y‖ - ‖f y‖)]
  have hsd : ∀ n, Summable fun y => ‖g n y - f y‖ ^ 2 := fun n =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hsq n) (((hsg n).add hsf).mul_left 2)
  have hdC : ∀ n, ∑' y, ‖g n y - f y‖ ^ 2 ≤ 4 * C := fun n => by
    refine ((hsd n).tsum_le_tsum (hsq n) (((hsg n).add hsf).mul_left 2)).trans ?_
    rw [tsum_mul_left, (hsg n).tsum_add hsf]
    linarith [hb n]
  have hpair : ∀ u : Plane → ℂ, (Summable fun y => ‖u y‖ ^ 2) →
      Summable fun y => conj (ψ y) * u y := fun u hu =>
    Summable.of_norm (by simpa only [norm_mul, RCLike.norm_conj] using
      atom_summable_norm_mul hsψ hu)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set t : ℝ := ε / (4 * C + 1) with ht
  have htpos : 0 < t := by positivity
  -- a finite set outside of which `ψ` has a small squared norm
  obtain ⟨F, hF⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero fun y => ‖ψ y‖ ^ 2)).2
    (t * ε / 2) (by positivity)).exists
  have hfin : Tendsto (fun n => ∑ y ∈ F, ‖ψ y‖ * ‖g n y - f y‖) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∑ y ∈ F, ‖ψ y‖ * ‖g n y - f y‖) atTop
        (𝓝 (∑ y ∈ F, ‖ψ y‖ * ‖f y - f y‖)) :=
      tendsto_finsetSum F fun y _ => (((hf y).sub_const (f y)).norm).const_mul _
    simpa using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hfin).2 (ε / 4) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← (hpair _ (hsg n)).tsum_sub (hpair _ hsf)]
  have hm := atom_summable_norm_mul hsψ (hsd n)
  have hbd : ‖∑' y, (conj (ψ y) * g n y - conj (ψ y) * f y)‖ ≤
      ∑' y, ‖ψ y‖ * ‖g n y - f y‖ := by
    have e : ∀ y, ‖conj (ψ y) * g n y - conj (ψ y) * f y‖ = ‖ψ y‖ * ‖g n y - f y‖ :=
      fun y => by rw [← mul_sub, norm_mul, RCLike.norm_conj]
    refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr e)
    simpa only [e] using hm
  have h1 : Summable fun y : {y // y ∉ F} => ‖ψ y‖ ^ 2 := hsψ.subtype _
  have h2 : Summable fun y : {y // y ∉ F} => ‖g n y - f y‖ ^ 2 := (hsd n).subtype _
  have h3 : ∑' y : {y // y ∉ F}, ‖g n y - f y‖ ^ 2 ≤ 4 * C :=
    ((hsd n).tsum_subtype_le _ {y | y ∉ F} fun _ => sq_nonneg _).trans (hdC n)
  -- the tail, by `a b ≤ a² / (2t) + t b² / 2`
  have htl : ∑' y : {y // y ∉ F}, ‖ψ y‖ * ‖g n y - f y‖ ≤
      1 / (2 * t) * (∑' y : {y // y ∉ F}, ‖ψ y‖ ^ 2) + t / 2 * (4 * C) := by
    have hpt : ∀ a b : ℝ, a * b ≤ 1 / (2 * t) * a ^ 2 + t / 2 * b ^ 2 := fun a b => by
      have key : a * b = 1 / (2 * t) * a ^ 2 + t / 2 * b ^ 2 - (a - t * b) ^ 2 / (2 * t) := by
        field_simp
        ring
      rw [key]
      exact sub_le_self _ (by positivity)
    calc ∑' y : {y // y ∉ F}, ‖ψ y‖ * ‖g n y - f y‖
        ≤ ∑' y : {y // y ∉ F}, (1 / (2 * t) * ‖ψ y‖ ^ 2 + t / 2 * ‖g n y - f y‖ ^ 2) :=
          (hm.subtype _).tsum_le_tsum (fun y => hpt _ _) ((h1.mul_left _).add (h2.mul_left _))
      _ = 1 / (2 * t) * (∑' y : {y // y ∉ F}, ‖ψ y‖ ^ 2) +
            t / 2 * ∑' y : {y // y ∉ F}, ‖g n y - f y‖ ^ 2 := by
          rw [(h1.mul_left _).tsum_add (h2.mul_left _), tsum_mul_left, tsum_mul_left]
      _ ≤ _ := by
          gcongr
  have ha : 1 / (2 * t) * (∑' y : {y // y ∉ F}, ‖ψ y‖ ^ 2) ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left hF.le (by positivity)).trans_eq ?_
    field_simp
    ring
  have hc : t / 2 * (4 * C) < ε / 2 := by
    have h4 : t * (4 * C + 1) = ε := by rw [ht]; field_simp
    nlinarith
  have hsplit := hm.sum_add_tsum_subtype_compl F
  have hf0 := hN n hn
  linarith

/-- The column at `e + iη`, normalized by `−iη`. -/
theorem normalized_column {M : ℝ} {ω : Plane → ℝ} {μ : Plane → Plane → ComplexMeasure ℝ}
    (h : IsSpectralKernel M ω μ) (x : Plane) (e : ℝ) {η : ℝ} (hη : 0 < η) :
    Memℓp (fun y => -(Complex.I * (η : ℂ)) * (μ y x).integral
      (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η : ℂ) * Complex.I))⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ)) 2 ∧
    ∑' y, ‖-(Complex.I * (η : ℂ)) * (μ y x).integral
      (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η : ℂ) * Complex.I))⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ)‖ ^ 2 =
      (-(Complex.I * (η : ℂ)) * (μ x x).integral
        (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η : ℂ) * Complex.I))⁻¹)
          (ContinuousLinearMap.mul ℝ ℂ)).re ∧
    ∑' y, ‖-(Complex.I * (η : ℂ)) * (μ y x).integral
      (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η : ℂ) * Complex.I))⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ)‖ ^ 2 ≤ 1 ∧
    ∀ y, planeApply M ω (fun y => -(Complex.I * (η : ℂ)) * (μ y x).integral
      (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η : ℂ) * Complex.I))⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ)) y =
      ((e : ℂ) + (η : ℂ) * Complex.I) * (-(Complex.I * (η : ℂ)) * (μ y x).integral
        (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η : ℂ) * Complex.I))⁻¹)
          (ContinuousLinearMap.mul ℝ ℂ)) +
        -(Complex.I * (η : ℂ)) * (if y = x then 1 else 0) := by
  set z : ℂ := (e : ℂ) + (η : ℂ) * Complex.I
  have hz : z.im = η := by simp [z]
  have hcol := h x z (by rw [hz]; exact hη.ne')
  set col : Plane → ℂ := fun y => (μ y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹)
    (ContinuousLinearMap.mul ℝ ℂ)
  set c : ℂ := -(Complex.I * (η : ℂ))
  have hn : ‖c‖ ^ 2 = η ^ 2 := by
    simp [c, Complex.norm_real, abs_of_pos hη]
  have hsplit : ∑' y, ‖c * col y‖ ^ 2 = ‖c‖ ^ 2 * ∑' y, ‖col y‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow]; exact tsum_mul_left
  refine ⟨hcol.1.const_mul c, ?_, ?_, fun y => ?_⟩
  · have hid := hcol.im_mul_tsum
    rw [hz] at hid
    calc ∑' y, ‖c * col y‖ ^ 2 = ‖c‖ ^ 2 * ∑' y, ‖col y‖ ^ 2 := hsplit
      _ = η * (η * ∑' y, ‖col y‖ ^ 2) := by rw [hn]; ring
      _ = η * (col x).im := by rw [hid]
      _ = (c * col x).re := by simp [c]
  · have hb := hcol.tsum_le (by rw [hz]; exact hη.ne')
    rw [hz] at hb
    rw [hsplit, hn]
    calc η ^ 2 * ∑' y, ‖col y‖ ^ 2 ≤ η ^ 2 * (1 / η ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 := by field_simp
  · have hy := hcol.2 y
    have hlin : planeApply M ω (fun y => c * col y) y = c * planeApply M ω col y := by
      simp only [planeApply]; ring
    rw [hlin, ← hy]; ring

/-- (2b) An atom of `μ_xx` at `e` gives the eigenvector `y ↦ μ_yx({e})` at `e`. -/
theorem isPlaneEigen_of_atom {M : ℝ} {ω : Plane → ℝ} {μ : Plane → Plane → ComplexMeasure ℝ}
    (h : IsSpectralKernel M ω μ) {x : Plane} {e : ℝ} (he : μ x x {e} ≠ 0) :
    IsPlaneEigen M ω e fun y => μ y x {e} := by
  set η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη : ∀ n, 0 < η n := fun n => by positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set g : ℕ → Plane → ℂ := fun n y => -(Complex.I * (η n : ℂ)) * (μ y x).integral
    (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η n : ℂ) * Complex.I))⁻¹)
      (ContinuousLinearMap.mul ℝ ℂ)
  have hf : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (μ y x {e})) := fun y =>
    ComplexMeasure.tendsto_resolvent_atom (μ y x) e hη hη0
  have hN := fun n => normalized_column h x e (hη n)
  have hxlim : Tendsto (fun n => (g n x).re) atTop (𝓝 (μ x x {e}).re) :=
    (Complex.continuous_re.tendsto _).comp (hf x)
  obtain ⟨hmem, -⟩ := memℓp_two_of_tendsto (fun n => (hN n).1) (fun n => (hN n).2.1.le)
    hxlim hf
  refine ⟨hmem, fun h0 => he (congrFun h0 x), fun y => ?_⟩
  have hP : Tendsto (fun n => planeApply M ω (g n) y) atTop
      (𝓝 (planeApply M ω (fun y => μ y x {e}) y)) := by
    simp only [planeApply]
    exact ((((hf _).add (hf _)).add (hf _)).add (hf _)).add ((hf y).const_mul _)
  have hηc : Tendsto (fun n => (η n : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hη0
    simpa [Function.comp_def] using this
  have hR : Tendsto (fun n => ((e : ℂ) + (η n : ℂ) * Complex.I) * g n y +
      -(Complex.I * (η n : ℂ)) * (if y = x then 1 else 0)) atTop
      (𝓝 (((e : ℂ) + 0 * Complex.I) * μ y x {e} + -(Complex.I * 0) * (if y = x then 1 else 0)))
      := by
    exact ((tendsto_const_nhds.add (hηc.mul_const _)).mul (hf y)).add
      ((hηc.const_mul _).neg.mul_const _)
  have hEq : (fun n => planeApply M ω (g n) y) = fun n => ((e : ℂ) + (η n : ℂ) * Complex.I) *
      g n y + -(Complex.I * (η n : ℂ)) * (if y = x then 1 else 0) :=
    funext fun n => (hN n).2.2.2 y
  rw [hEq] at hP
  have := tendsto_nhds_unique hP hR
  rw [this]; simp

/-- (2b), converse: an eigenvector at `e` that does not vanish at `x` gives an atom of `μ_xx`
at `e`. -/
theorem atom_ne_zero_of_isPlaneEigen {M : ℝ} {ω : Plane → ℝ}
    {μ : Plane → Plane → ComplexMeasure ℝ} (h : IsSpectralKernel M ω μ) {e : ℝ}
    {ψ : Plane → ℂ} (hψ : IsPlaneEigen M ω e ψ) {x : Plane} (hx : ψ x ≠ 0) :
    μ x x {e} ≠ 0 := by
  intro h0
  set η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη : ∀ n, 0 < η n := fun n => by positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set g : ℕ → Plane → ℂ := fun n y => -(Complex.I * (η n : ℂ)) * (μ y x).integral
    (fun v : ℝ => ((v : ℂ) - ((e : ℂ) + (η n : ℂ) * Complex.I))⁻¹)
      (ContinuousLinearMap.mul ℝ ℂ)
  have hf : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (μ y x {e})) := fun y =>
    ComplexMeasure.tendsto_resolvent_atom (μ y x) e hη hη0
  have hN := fun n => normalized_column h x e (hη n)
  have hxlim : Tendsto (fun n => (g n x).re) atTop (𝓝 (μ x x {e}).re) :=
    (Complex.continuous_re.tendsto _).comp (hf x)
  obtain ⟨hmem, hle⟩ := memℓp_two_of_tendsto (fun n => (hN n).1) (fun n => (hN n).2.1.le)
    hxlim hf
  rw [h0, Complex.zero_re] at hle
  have hsum : Summable fun y => ‖μ y x {e}‖ ^ 2 := by
    simpa using hmem.summable (by norm_num)
  have hzero : (fun y => μ y x {e}) = 0 := by
    funext y
    have h1 : ‖μ y x {e}‖ ^ 2 ≤ 0 :=
      (hsum.le_tsum y fun _ _ => by positivity).trans hle
    simpa using h1
  -- the pairing `⟨ψ, g_n⟩` equals `conj ψ(x)` for every `n`
  have hpair : ∀ n, ∑' y, conj (ψ y) * g n y = conj (ψ x) := by
    intro n
    set z : ℂ := (e : ℂ) + (η n : ℂ) * Complex.I
    have hz : z.im ≠ 0 := by simp [z, (hη n).ne']
    have hcol := h x z hz
    have hdual := hcol.tsum_conj_mul hz hψ
    have hne : (η n : ℂ) ≠ 0 := by exact_mod_cast (hη n).ne'
    calc ∑' y, conj (ψ y) * g n y
        = -(Complex.I * (η n : ℂ)) * ∑' y, conj (ψ y) * (μ y x).integral
            (fun v : ℝ => ((v : ℂ) - z)⁻¹) (ContinuousLinearMap.mul ℝ ℂ) := by
          rw [← tsum_mul_left]; congr 1; funext y; simp only [g, z]; ring
      _ = conj (ψ x) := by
          rw [hdual]
          have : (e : ℂ) - z = -((η n : ℂ) * Complex.I) := by simp only [z]; ring
          rw [this]; field_simp
  have hlim := tendsto_tsum_conj_mul hψ.1 (fun n => (hN n).1) (fun n => (hN n).2.2.1) hf
  have hlim' : Tendsto (fun _ : ℕ => conj (ψ x)) atTop
      (𝓝 (∑' y, conj (ψ y) * μ y x {e})) := hlim.congr fun n => hpair n
  have hc := tendsto_nhds_unique tendsto_const_nhds hlim'
  have h2 : ∑' y, conj (ψ y) * μ y x {e} = 0 := by
    have h3 : ∀ y, μ y x {e} = 0 := fun y => congrFun hzero y
    simp [h3]
  rw [h2] at hc
  exact hx (by simpa using hc)

end Anderson2D
