module

public import AndersonEdge.Density.FlowRate
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# A Gaussian projection along a curve

§39.1 [inw:33.1]: the supremum of `Z'·b_z` along a Lipschitz curve `b_z` of coefficient vectors, by
a moment of order `q` of the value at zero and of the derivative. The pair `(X', Z')` is a
rotation of `(X, Z)`, so `Z'` is independent of `X'`, and the bound holds under the unrestricted law
of the pair, before anything is conditioned on `X`.
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Grid
open AndersonEdge.Chart
open ProbabilityTheory Filter Topology

noncomputable section

namespace AndersonEdge

variable {κ : Type} [Fintype κ]

/-! ### The moment of one linear form, §39.1 [inw:33.1] -/

private lemma curveSup_prob (κ : Type) [Fintype κ] : IsProbabilityMeasure (stdGauss κ) := by
  unfold stdGauss; infer_instance

/-- `w·g` is a standard Gaussian variable for a unit vector `w`. -/
private lemma curveSup_law {w : κ → ℝ} (hw : ∑ i, w i ^ 2 = 1) :
    MeasurePreserving (fun g : κ → ℝ => w ⬝ᵥ g) (stdGauss κ) (gaussianReal 0 1) := by
  have := curveSup_prob κ
  have hm : Measurable fun g : κ → ℝ => w ⬝ᵥ g := by unfold dotProduct; fun_prop
  refine ⟨hm, ?_⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 : ∀ g : κ → ℝ, Complex.exp ((t : ℂ) * ((w ⬝ᵥ g : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp (((t * w i : ℝ) : ℂ) * (g i : ℂ) * Complex.I) := fun g => by
    rw [← Complex.exp_sum]
    refine congrArg _ ?_
    unfold dotProduct
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ i, ∫ x, Complex.exp (((t * w i : ℝ) : ℂ) * (x : ℂ) * Complex.I)
      ∂gaussianReal 0 1 = Complex.exp (-(((t * w i : ℝ) : ℂ) ^ 2) / 2) := fun i => by
    rw [← charFun_apply_real, charFun_gaussianReal]
    refine congrArg _ ?_
    push_cast
    ring
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  simp_rw [h1]
  unfold stdGauss
  rw [integral_fintype_prod_eq_prod
    (fun i (x : ℝ) => Complex.exp (((t * w i : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  simp_rw [h2]
  rw [← Complex.exp_sum]
  refine congrArg _ ?_
  have h3 : ∑ i, ((w i : ℂ)) ^ 2 = 1 := by exact_mod_cast hw
  push_cast
  simp_rw [mul_pow]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum, h3]
  ring

/-- `E e^{x²/3} = √3` for a standard Gaussian variable `x`. -/
private lemma curveSup_exp_sq :
    ∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 2 / 3)) ∂gaussianReal 0 1 = ENNReal.ofReal √3 := by
  have h : (fun x => gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 3)) =
      fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 6) * x ^ 2) := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    refine congrArg _ (congrArg _ ?_)
    ring
  have hint : ∫ x, Real.exp (x ^ 2 / 3) ∂gaussianReal 0 1 = √3 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, h, integral_const_mul,
      integral_gaussian, show Real.pi / (1 / 6) = 3 * (2 * Real.pi) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (2 * Real.pi)]
    have : √(2 * Real.pi) ≠ 0 := by positivity
    field_simp
  rw [← hint, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_integral_ne_zero ?_
    rw [hint]
    positivity
  · exact ae_of_all _ fun x => (Real.exp_pos _).le

/-- `|x|^q ≤ (3q/(2e))^{q/2} e^{x²/3}`. -/
private lemma curveSup_point {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q ≤ (3 * q / (2 * Real.exp 1)) ^ (q / 2) * Real.exp (x ^ 2 / 3) := by
  have hc : 0 < 3 * q / (2 * Real.exp 1) := by positivity
  have h1 : x ^ 2 ≤ 3 * q / (2 * Real.exp 1) * Real.exp (2 * x ^ 2 / (3 * q)) := by
    have h2 := Real.add_one_le_exp (2 * x ^ 2 / (3 * q) - 1)
    rw [sub_add_cancel, Real.exp_sub] at h2
    calc x ^ 2 = 3 * q / 2 * (2 * x ^ 2 / (3 * q)) := by field_simp
      _ ≤ 3 * q / 2 * (Real.exp (2 * x ^ 2 / (3 * q)) / Real.exp 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  have h3 : |x| ^ q = (x ^ 2) ^ (q / 2) := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg x)]
    refine congrArg _ ?_
    push_cast
    ring
  rw [h3]
  refine (Real.rpow_le_rpow (sq_nonneg x) h1 (by positivity)).trans (le_of_eq ?_)
  have h4 : 2 * x ^ 2 / (3 * q) * (q / 2) = x ^ 2 / 3 := by field_simp
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul, h4]

/-- `E|x|^q ≤ q^{q/2}` for a standard Gaussian variable `x` and `q ≥ 2`. -/
private lemma curveSup_abs_moment {q : ℝ} (hq : 2 ≤ q) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (√q ^ q) := by
  have hq0 : 0 < q := by linarith
  have hc : 0 ≤ (3 * q / (2 * Real.exp 1)) ^ (q / 2) := Real.rpow_nonneg (by positivity) _
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (curveSup_point hq0 x)).trans ?_
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ (by fun_prop), curveSup_exp_sq, ← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : √q ^ q = q ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]
    refine congrArg _ ?_
    ring
  have h2 : 3 * q / (2 * Real.exp 1) = 3 / (2 * Real.exp 1) * q := by ring
  rw [h1, h2, Real.mul_rpow (by positivity) hq0.le, mul_right_comm]
  refine mul_le_of_le_one_left (Real.rpow_nonneg hq0.le _) ?_
  have he := Real.exp_one_gt_d9
  have h3 : 3 / (2 * Real.exp 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h4 : (3 / (2 * Real.exp 1)) ^ (q / 2) ≤ 3 / (2 * Real.exp 1) := by
    have h := Real.rpow_le_rpow_of_exponent_ge (x := 3 / (2 * Real.exp 1)) (y := q / 2) (z := 1)
      (by positivity) h3 (by linarith)
    rwa [Real.rpow_one] at h
  have h5 : √3 ≤ 1.7321 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  refine (mul_le_mul h4 h5 (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith

/-- The moment of a linear form of a standard Gaussian vector: `E|v·g|^q ≤ (√q|v|)^q` for `q ≥ 2`,
§39.1 [inw:33.1]. -/
theorem gauss_form_moment (v : κ → ℝ) {q : ℝ} (hq : 2 ≤ q) :
    ∫⁻ g, ENNReal.ofReal (|v ⬝ᵥ g| ^ q) ∂stdGauss κ ≤ ENNReal.ofReal ((√q * vlen v) ^ q) := by
  have hq0 : 0 < q := by linarith
  have hS : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv : vlen v = √(∑ i, v i ^ 2) := by
    unfold vlen
    simp only [Real.norm_eq_abs, sq_abs]
  rcases hS.eq_or_lt with h0 | h0
  · have h1 : v = 0 := by
      funext i
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).1 h0.symm i
          (Finset.mem_univ i))
    simp [h1, Real.zero_rpow hq0.ne']
  · have hr : 0 < vlen v := by rw [hv]; exact Real.sqrt_pos.2 h0
    obtain ⟨w, hw⟩ : ∃ w : κ → ℝ, w = (vlen v)⁻¹ • v := ⟨_, rfl⟩
    have h1 : ∑ i, w i ^ 2 = 1 := by
      simp only [hw, Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, inv_pow, hv, Real.sq_sqrt hS, inv_mul_cancel₀ h0.ne']
    have h2 : ∀ g : κ → ℝ, ENNReal.ofReal (|v ⬝ᵥ g| ^ q) =
        ENNReal.ofReal (vlen v ^ q) * ENNReal.ofReal (|w ⬝ᵥ g| ^ q) := by
      intro g
      have h3 : v ⬝ᵥ g = vlen v * (w ⬝ᵥ g) := by
        rw [hw, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
      rw [h3, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    have h4 : Measurable fun x : ℝ => ENNReal.ofReal (|x| ^ q) := by fun_prop
    have h5 : Measurable fun g : κ → ℝ => ENNReal.ofReal (|w ⬝ᵥ g| ^ q) := by
      unfold dotProduct; fun_prop
    simp_rw [h2]
    rw [lintegral_const_mul _ h5, (curveSup_law h1).lintegral_comp h4, mul_comm (√q),
      Real.mul_rpow hr.le (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    exact mul_le_mul_right (curveSup_abs_moment hq) _

/-! ### The supremum along a curve, §39.1 [inw:33.1] -/

private lemma curveSup_meas (v : κ → ℝ) :
    Measurable fun g : κ → ℝ => ENNReal.ofReal |v ⬝ᵥ g| := by
  unfold dotProduct; fun_prop

/-- The `L^q` norm of one projection. -/
private lemma curveSup_norm (v : κ → ℝ) {q : ℝ} (hq : 2 ≤ q) :
    (∫⁻ g, ENNReal.ofReal |v ⬝ᵥ g| ^ q ∂stdGauss κ) ^ (1 / q) ≤
      ENNReal.ofReal (√q * vlen v) := by
  have hq0 : 0 < q := by linarith
  have h0 : 0 ≤ √q * vlen v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [one_div, ENNReal.rpow_inv_le_iff hq0, ENNReal.ofReal_rpow_of_nonneg h0 hq0.le]
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  exact gauss_form_moment v hq

/-- Minkowski's inequality for a finite sum. -/
private lemma curveSup_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ} (hq : 1 ≤ q)
    (s : Finset ι) {f : ι → α → ENNReal} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ a, (∑ i ∈ s, f i a) ^ q ∂μ) ^ (1 / q) ≤
      ∑ i ∈ s, (∫⁻ a, f i a ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  induction s using Finset.induction with
  | empty => simp [hq0]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := ENNReal.lintegral_Lp_add_le (μ := μ) (p := q) (f := f i)
      (g := fun a => ∑ j ∈ s, f j a) (hf i).aemeasurable
      (Finset.measurable_sum s fun j _ => hf j).aemeasurable hq
    simp only [Pi.add_apply] at h1
    exact h1.trans (add_le_add le_rfl ih)

/-- The `L^q` norm of the variation of `c_k·g` over `m` steps of length at most `δ`. -/
private lemma curveSup_var (c : ℕ → κ → ℝ) {m : ℕ} {δ q : ℝ} (hq : 2 ≤ q)
    (hc : ∀ k < m, vlen (c (k + 1) - c k) ≤ δ) :
    (∫⁻ g, (∑ k ∈ Finset.range m, ENNReal.ofReal |(c (k + 1) - c k) ⬝ᵥ g|) ^ q
        ∂stdGauss κ) ^ (1 / q) ≤ ENNReal.ofReal (√q * (m * δ)) := by
  refine (curveSup_sum (by linarith) _ fun k => curveSup_meas _).trans ?_
  have h1 : ∀ k ∈ Finset.range m,
      (∫⁻ g, ENNReal.ofReal |(c (k + 1) - c k) ⬝ᵥ g| ^ q ∂stdGauss κ) ^ (1 / q) ≤
        ENNReal.ofReal (√q * δ) := fun k hk =>
    (curveSup_norm _ hq).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hc k (Finset.mem_range.1 hk)) (Real.sqrt_nonneg _)))
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine congrArg _ ?_
  ring

/-- `|c_k·g|` is at most `|c_0·g|` plus the variation over `m ≥ k` steps. -/
private lemma curveSup_tel (c : ℕ → κ → ℝ) {k m : ℕ} (hk : k ≤ m) (g : κ → ℝ) :
    ENNReal.ofReal |c k ⬝ᵥ g| ≤ ENNReal.ofReal |c 0 ⬝ᵥ g| +
      ∑ j ∈ Finset.range m, ENNReal.ofReal |(c (j + 1) - c j) ⬝ᵥ g| := by
  have h1 : c k ⬝ᵥ g = c 0 ⬝ᵥ g + ∑ j ∈ Finset.range k, (c (j + 1) - c j) ⬝ᵥ g := by
    simp_rw [sub_dotProduct]
    rw [Finset.sum_range_sub (fun j => c j ⬝ᵥ g), add_sub_cancel]
  rw [h1]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine add_le_add le_rfl ?_
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)

/-- The dyadic points of `[0, ρ]`. -/
private lemma curveSup_grid {ρ : ℝ} (hρ : 0 ≤ ρ) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    |(k : ℝ) * ρ / 2 ^ n| ≤ ρ := by
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), mul_comm ρ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hρ

/-- The supremum over `[−ρ, ρ]` is at most the supremum over the dyadic points, by continuity of
the curve. -/
private lemma curveSup_dense {b : ℝ → κ → ℝ} {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hL : ∀ s t : ℝ, |s| ≤ ρ → |t| ≤ ρ → vlen (b t - b s) ≤ K * |t - s|) (g : κ → ℝ) :
    ⨆ t ∈ Set.Icc (-ρ) ρ, ENNReal.ofReal |b t ⬝ᵥ g| ≤
      ⨆ n : ℕ, ⨆ k : Fin (2 ^ n + 1),
        max (ENNReal.ofReal |b ((k : ℕ) * ρ / 2 ^ n) ⬝ᵥ g|)
          (ENNReal.ofReal |b (-((k : ℕ) * ρ / 2 ^ n)) ⬝ᵥ g|) := by
  refine iSup₂_le fun t ht => ?_
  have htρ : |t| ≤ ρ := abs_le.2 ht
  -- the dyadic points below `|t|`
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℕ, k = fun n => ⌊|t| * 2 ^ n / ρ⌋₊ := ⟨_, rfl⟩
  have hkle : ∀ n, k n ≤ 2 ^ n := by
    intro n
    rw [hk]
    refine Nat.floor_le_of_le ?_
    push_cast
    exact div_le_of_le_mul₀ hρ (by positivity)
      (by rw [mul_comm ((2 : ℝ) ^ n)]; gcongr)
  have hnear : ∀ n, |(k n : ℝ) * ρ / 2 ^ n - (|t|)| ≤ ρ / 2 ^ n := by
    intro n
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rcases hρ.eq_or_lt with h0 | h0
    · have h1 : |t| = 0 := le_antisymm (h0 ▸ htρ) (abs_nonneg _)
      simp [h1, ← h0]
    · have h3 : (k n : ℝ) ≤ |t| * 2 ^ n / ρ := by rw [hk]; exact Nat.floor_le (by positivity)
      have h4 : |t| * 2 ^ n / ρ < k n + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
      rw [le_div_iff₀ h0] at h3
      rw [div_lt_iff₀ h0] at h4
      have h5 : (k n : ℝ) * ρ / 2 ^ n ≤ |t| := (div_le_iff₀ h2).2 h3
      have h6 : |t| ≤ (k n : ℝ) * ρ / 2 ^ n + ρ / 2 ^ n := by
        rw [← add_div, le_div_iff₀ h2]
        linarith
      rw [abs_le]
      constructor <;> linarith [div_nonneg hρ h2.le]
  -- the same points with the sign of `t`
  obtain ⟨r, hr, hrρ, hrle⟩ : ∃ r : ℕ → ℝ, (∀ n, |r n - t| ≤ ρ / 2 ^ n) ∧ (∀ n, |r n| ≤ ρ) ∧
      ∀ n, ENNReal.ofReal |b (r n) ⬝ᵥ g| ≤ ⨆ k : Fin (2 ^ n + 1),
        max (ENNReal.ofReal |b ((k : ℕ) * ρ / 2 ^ n) ⬝ᵥ g|)
          (ENNReal.ofReal |b (-((k : ℕ) * ρ / 2 ^ n)) ⬝ᵥ g|) := by
    rcases le_total 0 t with h0 | h0
    · refine ⟨fun n => (k n : ℝ) * ρ / 2 ^ n, fun n => ?_,
        fun n => curveSup_grid hρ (hkle n), fun n => ?_⟩
      · simpa only [abs_of_nonneg h0] using hnear n
      · exact le_iSup_of_le ⟨k n, Nat.lt_succ_of_le (hkle n)⟩ (le_max_left _ _)
    · refine ⟨fun n => -((k n : ℝ) * ρ / 2 ^ n), fun n => ?_,
        fun n => (abs_neg _).trans_le (curveSup_grid hρ (hkle n)), fun n => ?_⟩
      · have h1 := hnear n
        rw [abs_of_nonpos h0, sub_neg_eq_add] at h1
        rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm]
      · exact le_iSup_of_le ⟨k n, Nat.lt_succ_of_le (hkle n)⟩ (le_max_right _ _)
  have h0 : Tendsto (fun n : ℕ => K * (ρ / 2 ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ρ / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using h1.const_mul K
  have hb : ∀ i, Tendsto (fun n => b (r n) i) atTop (𝓝 (b t i)) := by
    intro i
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0)
    have h1 : ‖(b (r n) - b t) i‖ ≤ vlen (b (r n) - b t) :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖(b (r n) - b t) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (h1.trans (hL t (r n) htρ (hrρ n))).trans (mul_le_mul_of_nonneg_left (hr n) hK)
  have hf : Tendsto (fun n => ENNReal.ofReal |b (r n) ⬝ᵥ g|) atTop
      (𝓝 (ENNReal.ofReal |b t ⬝ᵥ g|)) :=
    ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun i _ => (hb i).mul_const (g i)).abs
  exact le_of_tendsto' hf fun n => le_iSup_of_le n (hrle n)

/-- The moment of the supremum of a Gaussian projection along a curve with `|b_0| ≤ B` and the
Lipschitz constant `K` on `[−ρ, ρ]`, §39.1 [inw:33.1]: Minkowski for the value at zero and the
derivative. -/
theorem gauss_curve_moment {b : ℝ → κ → ℝ} {ρ B K q : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (h0 : vlen (b 0) ≤ B)
    (hL : ∀ s t : ℝ, |s| ≤ ρ → |t| ≤ ρ → vlen (b t - b s) ≤ K * |t - s|) (hq : 2 ≤ q) :
    ∫⁻ g, (⨆ t ∈ Set.Icc (-ρ) ρ, ENNReal.ofReal |b t ⬝ᵥ g|) ^ q ∂stdGauss κ ≤
      ENNReal.ofReal ((√q * (B + 2 * ρ * K)) ^ q) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans h0
  obtain ⟨M, hM⟩ : ∃ M : ℕ → (κ → ℝ) → ENNReal, M = fun n g => ⨆ k : Fin (2 ^ n + 1),
      max (ENNReal.ofReal |b ((k : ℕ) * ρ / 2 ^ n) ⬝ᵥ g|)
        (ENNReal.ofReal |b (-((k : ℕ) * ρ / 2 ^ n)) ⬝ᵥ g|) := ⟨_, rfl⟩
  have hMm : ∀ n, Measurable (M n) := fun n => by
    rw [hM]
    exact Measurable.iSup fun k => (curveSup_meas _).max (curveSup_meas _)
  have hMmono : Monotone M := by
    refine monotone_nat_of_le_succ fun n g => ?_
    rw [hM]
    refine iSup_le fun k => ?_
    have h1 : 2 * (k : ℕ) < 2 ^ (n + 1) + 1 := by
      have := k.isLt
      rw [pow_succ]
      lia
    refine le_iSup_of_le ⟨2 * (k : ℕ), h1⟩ (le_of_eq ?_)
    have h2 : ((2 * (k : ℕ) : ℕ) : ℝ) * ρ / 2 ^ (n + 1) = (k : ℕ) * ρ / 2 ^ n := by
      push_cast
      rw [pow_succ]
      field_simp
    simp only [h2]
  have hbound : ∀ n, ∫⁻ g, M n g ^ q ∂stdGauss κ ≤
      ENNReal.ofReal ((√q * (B + 2 * ρ * K)) ^ q) := by
    intro n
    -- the two halves of the curve, at the dyadic points
    obtain ⟨cp, hcp⟩ : ∃ c : ℕ → κ → ℝ, c = fun j : ℕ => b (j * ρ / 2 ^ n) := ⟨_, rfl⟩
    obtain ⟨cm, hcm⟩ : ∃ c : ℕ → κ → ℝ, c = fun j : ℕ => b (-(j * ρ / 2 ^ n)) := ⟨_, rfl⟩
    have hcp0 : cp 0 = b 0 := by simp [hcp]
    have hcm0 : cm 0 = b 0 := by simp [hcm]
    have hdiff : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * ρ / 2 ^ n - (j : ℝ) * ρ / 2 ^ n = ρ / 2 ^ n := by
      intro j
      push_cast
      ring
    have hstep : ∀ j < 2 ^ n, vlen (cp (j + 1) - cp j) ≤ K * (ρ / 2 ^ n) := by
      intro j hj
      rw [hcp]
      refine (hL _ _ (curveSup_grid hρ hj.le) (curveSup_grid hρ hj)).trans (le_of_eq ?_)
      rw [hdiff, abs_of_nonneg (by positivity)]
    have hstem : ∀ j < 2 ^ n, vlen (cm (j + 1) - cm j) ≤ K * (ρ / 2 ^ n) := by
      intro j hj
      rw [hcm]
      refine (hL _ _ ((abs_neg _).trans_le (curveSup_grid hρ hj.le))
        ((abs_neg _).trans_le (curveSup_grid hρ hj))).trans (le_of_eq ?_)
      rw [neg_sub_neg, abs_sub_comm, hdiff, abs_of_nonneg (by positivity)]
    have hlen : ((2 ^ n : ℕ) : ℝ) * (K * (ρ / 2 ^ n)) = K * ρ := by
      push_cast
      field_simp
    have hvp := curveSup_var cp hq hstep
    have hvm := curveSup_var cm hq hstem
    rw [hlen] at hvp hvm
    obtain ⟨Vp, hVp⟩ : ∃ V : (κ → ℝ) → ENNReal, V = fun g =>
        ∑ j ∈ Finset.range (2 ^ n), ENNReal.ofReal |(cp (j + 1) - cp j) ⬝ᵥ g| := ⟨_, rfl⟩
    obtain ⟨Vm, hVm⟩ : ∃ V : (κ → ℝ) → ENNReal, V = fun g =>
        ∑ j ∈ Finset.range (2 ^ n), ENNReal.ofReal |(cm (j + 1) - cm j) ⬝ᵥ g| := ⟨_, rfl⟩
    have hVpm : Measurable Vp := by
      rw [hVp]
      exact Finset.measurable_sum _ fun j _ => curveSup_meas _
    have hVmm : Measurable Vm := by
      rw [hVm]
      exact Finset.measurable_sum _ fun j _ => curveSup_meas _
    have hpt : ∀ g, M n g ≤ ENNReal.ofReal |b 0 ⬝ᵥ g| + (Vp g + Vm g) := by
      intro g
      rw [hM]
      refine iSup_le fun k => max_le ?_ ?_
      · have h1 := curveSup_tel cp (Nat.lt_succ_iff.1 k.isLt) g
        rw [hcp0] at h1
        simp only [hcp] at h1
        refine h1.trans (add_le_add le_rfl ?_)
        simp only [hVp, hcp]
        exact le_self_add
      · have h1 := curveSup_tel cm (Nat.lt_succ_iff.1 k.isLt) g
        rw [hcm0] at h1
        simp only [hcm] at h1
        refine h1.trans (add_le_add le_rfl ?_)
        simp only [hVm, hcm]
        exact le_add_self
    have hA : (∫⁻ g, (ENNReal.ofReal |b 0 ⬝ᵥ g| + (Vp g + Vm g)) ^ q ∂stdGauss κ) ^ (1 / q) ≤
        ENNReal.ofReal (√q * (B + 2 * ρ * K)) := by
      have h1 := ENNReal.lintegral_Lp_add_le (μ := stdGauss κ) (p := q)
        (curveSup_meas (b 0)).aemeasurable (hVpm.add hVmm).aemeasurable hq1
      have h2 := ENNReal.lintegral_Lp_add_le (μ := stdGauss κ) (p := q)
        hVpm.aemeasurable hVmm.aemeasurable hq1
      simp only [Pi.add_apply] at h1 h2
      have h3 := (curveSup_norm (b 0) hq).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)))
      have h4 : (∫⁻ g, Vp g ^ q ∂stdGauss κ) ^ (1 / q) ≤ ENNReal.ofReal (√q * (K * ρ)) := by
        rw [hVp]
        exact hvp
      have h5 : (∫⁻ g, Vm g ^ q ∂stdGauss κ) ^ (1 / q) ≤ ENNReal.ofReal (√q * (K * ρ)) := by
        rw [hVm]
        exact hvm
      refine (h1.trans (add_le_add h3 (h2.trans (add_le_add h4 h5)))).trans (le_of_eq ?_)
      have h6 : 0 ≤ √q * (K * ρ) := by positivity
      rw [← ENNReal.ofReal_add h6 h6, ← ENNReal.ofReal_add (by positivity) (add_nonneg h6 h6)]
      refine congrArg _ ?_
      ring
    rw [one_div, ENNReal.rpow_inv_le_iff hq0,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le] at hA
    exact (lintegral_mono fun g => ENNReal.rpow_le_rpow (hpt g) hq0.le).trans hA
  calc ∫⁻ g, (⨆ t ∈ Set.Icc (-ρ) ρ, ENNReal.ofReal |b t ⬝ᵥ g|) ^ q ∂stdGauss κ
      ≤ ∫⁻ g, ⨆ n, M n g ^ q ∂stdGauss κ := by
        refine lintegral_mono fun g => ?_
        have h1 : (⨆ t ∈ Set.Icc (-ρ) ρ, ENNReal.ofReal |b t ⬝ᵥ g|) ≤ ⨆ n, M n g := by
          rw [hM]
          exact curveSup_dense hρ hK hL g
        refine (ENNReal.rpow_le_rpow h1 hq0.le).trans (le_of_eq ?_)
        exact (ENNReal.orderIsoRpow q hq0).map_iSup fun n => M n g
    _ = ⨆ n, ∫⁻ g, M n g ^ q ∂stdGauss κ :=
        lintegral_iSup (fun n => (hMm n).pow_const q)
          fun m n h g => ENNReal.rpow_le_rpow (hMmono h g) hq0.le
    _ ≤ _ := iSup_le hbound

/-- The tail at the level `e√q(B + 2ρK)`: the projection exceeds it somewhere on the curve with
probability at most `e^{−q}`, §39.1 [inw:33.1]. -/
theorem gauss_curve_tail {b : ℝ → κ → ℝ} {ρ B K q : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (h0 : vlen (b 0) ≤ B)
    (hL : ∀ s t : ℝ, |s| ≤ ρ → |t| ≤ ρ → vlen (b t - b s) ≤ K * |t - s|) (hq : 2 ≤ q) :
    stdGauss κ {g | ∃ t : ℝ, |t| ≤ ρ ∧ Real.exp 1 * √q * (B + 2 * ρ * K) < |b t ⬝ᵥ g|} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
  have hm := gauss_curve_moment hρ hK h0 hL hq
  have hq0 : 0 < q := by linarith
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans h0
  obtain ⟨f, hf⟩ : ∃ f : (κ → ℝ) → ENNReal,
      f = fun g => ⨆ t ∈ Set.Icc (-ρ) ρ, ENNReal.ofReal |b t ⬝ᵥ g| := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun t _ => ?_)
    refine Continuous.lowerSemicontinuous (ENNReal.continuous_ofReal.comp (continuous_abs.comp ?_))
    unfold dotProduct
    fun_prop
  have hle : ∀ g t, |t| ≤ ρ → ENNReal.ofReal |b t ⬝ᵥ g| ≤ f g := fun g t ht => by
    rw [hf]
    exact le_iSup₂ (f := fun t _ => ENNReal.ofReal |b t ⬝ᵥ g|) t (abs_le.1 ht)
  have hm' : ∫⁻ g, f g ^ q ∂stdGauss κ ≤ ENNReal.ofReal ((√q * (B + 2 * ρ * K)) ^ q) := by
    rw [hf]
    exact hm
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = √q * (B + 2 * ρ * K) := ⟨_, rfl⟩
  rw [← hA] at hm'
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hlev : Real.exp 1 * √q * (B + 2 * ρ * K) = Real.exp 1 * A := by rw [hA, mul_assoc]
  rw [hlev]
  rcases hA0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hq0.ne', ENNReal.ofReal_zero, nonpos_iff_eq_zero,
      lintegral_eq_zero_iff (hfm.pow_const q)] at hm'
    refine le_trans (le_of_eq ?_) (zero_le (a := ENNReal.ofReal (Real.exp (-q))))
    refine measure_mono_null ?_ (ae_iff.1 hm')
    rintro g ⟨t, ht, h2⟩ h3
    simp only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff, hq0, and_true, hq0.not_gt, and_false,
      or_false] at h3
    have h4 := hle g t ht
    rw [h3, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h4
    rw [← h, mul_zero] at h2
    linarith
  · have h1 := mul_meas_ge_le_lintegral (μ := stdGauss κ) (hfm.pow_const q)
      (ENNReal.ofReal ((Real.exp 1 * A) ^ q))
    have h2 : 0 < (Real.exp 1 * A) ^ q := by positivity
    have h3 : stdGauss κ {g | ENNReal.ofReal ((Real.exp 1 * A) ^ q) ≤ f g ^ q} ≤
        ENNReal.ofReal (Real.exp (-q)) := by
      have h4 := h1.trans hm'
      generalize stdGauss κ _ = m at h4 ⊢
      rw [Real.mul_rpow (Real.exp_pos 1).le h.le, ENNReal.ofReal_mul (by positivity)] at h4
      have h5 : 0 < A ^ q := by positivity
      have h6 : ENNReal.ofReal (A ^ q) ≠ 0 := by simpa using h5
      have h7 : Real.exp (-q) * Real.exp 1 ^ q = 1 := by
        rw [Real.exp_one_rpow, ← Real.exp_add]; simp
      rw [mul_right_comm] at h4
      have h8 : ENNReal.ofReal (Real.exp 1 ^ q) * m ≤ 1 := by
        by_contra hc
        push Not at hc
        have := (ENNReal.mul_lt_mul_iff_left h6 ENNReal.ofReal_ne_top).2 hc
        rw [one_mul] at this
        exact absurd h4 (not_le.2 this)
      calc m = ENNReal.ofReal (Real.exp (-q)) * (ENNReal.ofReal (Real.exp 1 ^ q) * m) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h7]; simp
        _ ≤ ENNReal.ofReal (Real.exp (-q)) * 1 := by gcongr
        _ = _ := mul_one _
    refine (measure_mono ?_).trans h3
    rintro g ⟨t, ht, h4⟩
    have h5 : ENNReal.ofReal (Real.exp 1 * A) ≤ f g :=
      (ENNReal.ofReal_le_ofReal h4.le).trans (hle g t ht)
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
    exact ENNReal.rpow_le_rpow h5 hq0.le

/-! ### The pair `(X', Z')` and the test at the outputs, §39.1 [inw:33.1] -/

/-- The pair `(X', Z')` has the law of `(X, Z)`, and `Z' = (aX' − X)/s`, §39.1 [inw:33.1]. -/
theorem rotate_pair {a s : ℝ} (has : a ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    MeasurePreserving (fun p : (κ → ℝ) × (κ → ℝ) =>
        (a • p.1 + s • p.2, backNoise a s p.1 (a • p.1 + s • p.2)))
      ((stdGauss κ).prod (stdGauss κ)) ((stdGauss κ).prod (stdGauss κ)) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.arccos a := ⟨_, rfl⟩
  have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hcos : Real.cos θ = a := by
    rw [hθ, Real.cos_arccos (by nlinarith) (by nlinarith)]
  have hsin : Real.sin θ = s := by
    rw [hθ, Real.sin_arccos, show 1 - a ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs.le]
  have h1 : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) θ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨(ContinuousLinearMap.rotation (E := ℝ) θ).continuous.measurable,
      IsGaussian.map_rotation_eq_self (by simp) θ⟩
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ κ (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)
  have h3 := measurePreserving_pi (fun _ : κ => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ : κ => (gaussianReal 0 1).prod (gaussianReal 0 1)) (fun _ => h1)
  have h4 : MeasurePreserving _ ((stdGauss κ).prod (stdGauss κ))
      ((stdGauss κ).prod (stdGauss κ)) := h2.comp (h3.comp (h2.symm _))
  convert h4 using 1
  funext p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change a * p.1 i + s * p.2 i = Real.cos θ • p.1 i + Real.sin θ • p.2 i
    rw [hcos, hsin, smul_eq_mul, smul_eq_mul]
  · change s⁻¹ * (a * (a * p.1 i + s * p.2 i) - p.1 i) =
      -Real.sin θ • p.1 i + Real.cos θ • p.2 i
    rw [hcos, hsin, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination (p.1 i) * has

/-- **The test `|Z'·b_z| ≤ W` at the outputs in the domain**, §39.1 [inw:33.1], under the
unrestricted law of `(X, Z)`: with `W ≥ e√q(1 + 2ρ)Λ` it fails with probability at most `e^{−q}`. -/
theorem goodOut_tail [DecidableEq κ] {ρ Λ a s q W : ℝ} {Dom : Set (κ → ℝ)}
    {b : (κ → ℝ) → κ → ℝ} {Φ : ℝ → (κ → ℝ) → κ → ℝ} (h : FlowOk ρ Λ Dom b Φ)
    (has : a ^ 2 + s ^ 2 = 1) (hs : 0 < s) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hq : 2 ≤ q)
    (hW : Real.exp 1 * √q * ((1 + 2 * ρ) * Λ) ≤ W) :
    ((stdGauss κ).prod (stdGauss κ)) {p | a • p.1 + s • p.2 ∈ Dom ∧
        a • p.1 + s • p.2 ∉ goodOut a s ρ W Dom b Φ p.1} ≤ ENNReal.ofReal (Real.exp (-q)) := by
  have := curveSup_prob κ
  -- the event in the variables `(X', Z')`
  obtain ⟨T, hT⟩ : ∃ T : Set ((κ → ℝ) × (κ → ℝ)), T = {p | p.1 ∈ Dom ∧
      ¬ ∀ t : ℝ, |t| ≤ ρ → |p.2 ⬝ᵥ b (Φ t p.1)| ≤ W} := ⟨_, rfl⟩
  have hTm : MeasurableSet T := by
    have h1 : Measurable fun p : (κ → ℝ) × (κ → ℝ) => (a • p.1 - s • p.2, p.1) := by fun_prop
    have h2 : T = Prod.fst ⁻¹' Dom ∩
        ((fun p : (κ → ℝ) × (κ → ℝ) => (a • p.1 - s • p.2, p.1)) ⁻¹'
          {p | p.2 ∈ goodOut a s ρ W Dom b Φ p.1})ᶜ := by
      ext p
      have h3 : backNoise a s (a • p.1 - s • p.2) p.1 = p.2 := by
        unfold backNoise
        rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      simp only [hT, goodOut, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff, h3, not_and]
      tauto
    rw [h2]
    exact (measurable_fst h.meas_dom).inter (h1 (goodOut_meas h a s W)).compl
  have h1 := (rotate_pair (κ := κ) has hs).measure_preimage hTm.nullMeasurableSet
  refine (le_of_eq (congrArg _ ?_)).trans (h1.trans_le ?_)
  · ext p
    simp only [hT, goodOut, Set.mem_ofPred_eq, Set.mem_preimage, not_and]
    tauto
  · rw [Measure.prod_apply hTm]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (-q))) fun Y => ?_).trans
      (by simp)
    by_cases hY : Y ∈ Dom
    · have h2 := gauss_curve_tail (b := fun t => b (Φ t Y)) (B := Λ) (K := Λ) hρ hΛ
        ((h.flow Y hY 0 (by simpa using hρ)).2.1) (fun r t hr ht => h.lip Y hY r t hr ht) hq
      refine (measure_mono ?_).trans h2
      rw [hT]
      rintro g ⟨-, hg⟩
      push Not at hg
      obtain ⟨t, ht, hg⟩ := hg
      refine ⟨t, ht, lt_of_le_of_lt ?_ (by rwa [dotProduct_comm] at hg)⟩
      exact le_trans (le_of_eq (by ring)) hW
    · have h3 : Prod.mk Y ⁻¹' T = ∅ := by
        ext g; simp [hT, hY]
      rw [h3, measure_empty]
      exact zero_le

end AndersonEdge
