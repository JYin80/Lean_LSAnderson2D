module

public import Anderson2D.Grid.Space
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Taylor

/-!
# One frozen Gaussian step

A second-order Taylor expansion for one Gaussian step `b ↦ b + √v g`, with the step frozen
outside the box `{|g_y| ≤ x}`: the expected change is `(v/2) ΔF(b)` up to an explicit third-order
and Gaussian-tail remainder. On the grid this replaces Itô's formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι]

/-- Gaussian tail moment bound `d (x + 1 + d) e^{−x²/2}`. -/
def gaussTail (d x : ℝ) : ℝ := d * (x + 1 + d) * Real.exp (-x ^ 2 / 2)

/-- One-step Taylor error `½ d^{3/2} v^{3/2} + (√v/x + v/2) · gaussTail d x`. -/
def taylorErr (d v x : ℝ) : ℝ :=
  d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + (Real.sqrt v / x + v / 2) * gaussTail d x

/-- The symmetric freeze set `{w : |w_y| ≤ x for all y}`. -/
def gaussFreezeSet (x : ℝ) : Set (ι → ℝ) := {w | ∀ y, |w y| ≤ x}

/-- Laplacian `∑_y ∂²_{yy} F(b)`. -/
def laplacianAt (F : (ι → ℝ) → ℝ) (b : ι → ℝ) : ℝ :=
  ∑ y, iteratedFDeriv ℝ 2 F b (fun _ => Pi.single y 1)

/-! ### One-dimensional Gaussian moments -/

/-- The standard Gaussian density is `(2π)^{-1/2} e^{-t²/2}`. -/
private theorem taylor_pdf (t : ℝ) :
    gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [gaussianPDFReal_def]

/-- A half-line expectation of the standard Gaussian law as a Lebesgue integral. -/
private theorem taylor_gauss_Ioi (h : ℝ → ℝ) (a : ℝ) :
    ∫ t, (Set.Ioi a).indicator h t ∂gaussianReal 0 1 =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi a, h t * Real.exp (-t ^ 2 / 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun t => gaussianPDFReal 0 1 t • (Set.Ioi a).indicator h t) =
      (Set.Ioi a).indicator
        (fun t => (Real.sqrt (2 * Real.pi))⁻¹ * (h t * Real.exp (-t ^ 2 / 2))) := by
    funext t
    by_cases ht : t ∈ Set.Ioi a
    · simp only [Set.indicator_of_mem ht, smul_eq_mul, taylor_pdf]
      ring
    · simp [Set.indicator_of_notMem ht]
  rw [e, integral_indicator measurableSet_Ioi, integral_const_mul]

/-- The standard Gaussian law is invariant under `t ↦ -t`. -/
private theorem taylor_gauss_neg (f : ℝ → ℝ) :
    ∫ t, f (-t) ∂gaussianReal 0 1 = ∫ t, f t ∂gaussianReal 0 1 := by
  have hneg : (gaussianReal 0 1).map (fun t => -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  conv_rhs => rw [← hneg]
  exact (integral_map_equiv (MeasurableEquiv.neg ℝ) f).symm

/-- Integrability is preserved by `t ↦ -t` under the standard Gaussian law. -/
private theorem taylor_gauss_integrable_neg {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun t => f (-t)) (gaussianReal 0 1) := by
  have hneg : (gaussianReal 0 1).map (fun t => -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  rw [← hneg] at hf
  exact hf.comp_measurable measurable_neg

/-- `t^n e^{-t²/2} → 0` as `t → ∞`. -/
private theorem taylor_pow_exp_tendsto (n : ℕ) :
    Filter.Tendsto (fun t : ℝ => t ^ n * Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr fun x => by
        simp only [Function.comp_apply, id]
        ring_nf
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / 2) (by norm_num)
    (n : ℝ)).trans_tendsto hexp
  refine h.congr fun t => ?_
  simp only [Real.rpow_natCast]
  congr 2
  ring

/-- Half-line integral of a nonnegative derivative `f e^{-t²/2} = G'` with `G → 0` at `∞`. -/
private theorem taylor_Ioi_deriv {G f : ℝ → ℝ} (a : ℝ)
    (hG : ∀ t, HasDerivAt G (f t * Real.exp (-t ^ 2 / 2)) t)
    (hf : ∀ t ∈ Set.Ioi a, 0 ≤ f t) (hlim : Filter.Tendsto G Filter.atTop (nhds 0)) :
    IntegrableOn (fun t => f t * Real.exp (-t ^ 2 / 2)) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, f t * Real.exp (-t ^ 2 / 2) = -G a := by
  have hc : ContinuousWithinAt G (Set.Ici a) a := (hG a).continuousAt.continuousWithinAt
  have hpos : ∀ t ∈ Set.Ioi a, 0 ≤ f t * Real.exp (-t ^ 2 / 2) :=
    fun t ht => mul_nonneg (hf t ht) (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc (fun t _ => hG t) hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc (fun t _ => hG t) hpos hlim]
  ring

/-- Derivative of `e^{-t²/2}`. -/
private theorem taylor_hasDerivAt_exp (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
  have h : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t :=
    (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
  exact h.exp.congr_deriv (by ring)

/-- `(2π)^{-1/2} ≤ 1/2`. -/
private theorem taylor_inv_sqrt_two_pi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.two_le_pi]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

/-- Splitting an even integrand into two half-line parts: the integral is twice one part. -/
private theorem taylor_gauss_even (h : ℝ → ℝ) (a : ℝ)
    (hint : Integrable ((Set.Ioi a).indicator h) (gaussianReal 0 1)) :
    Integrable (fun t => (Set.Ioi a).indicator h t + (Set.Ioi a).indicator h (-t))
        (gaussianReal 0 1) ∧
      ∫ t, ((Set.Ioi a).indicator h t + (Set.Ioi a).indicator h (-t)) ∂gaussianReal 0 1 =
        2 * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi a, h t * Real.exp (-t ^ 2 / 2)) := by
  have hint' := taylor_gauss_integrable_neg hint
  refine ⟨hint.add hint', ?_⟩
  rw [integral_add hint hint', taylor_gauss_neg ((Set.Ioi a).indicator h), taylor_gauss_Ioi]
  ring

/-- The one-coordinate tail `t² 1_{|t| > x}`. -/
def taylor_tail (x t : ℝ) : ℝ := {t : ℝ | x < |t|}.indicator (fun t => t ^ 2) t

/-- The tail `t² 1_{|t|>x}` splits into the two half-lines. -/
private theorem taylor_tail_eq {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    taylor_tail x t =
      (Set.Ioi x).indicator (fun t => t ^ 2) t + (Set.Ioi x).indicator (fun t => t ^ 2) (-t) := by
  simp only [taylor_tail, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi, lt_abs]
  by_cases h1 : x < t
  · have h2 : ¬ x < -t := by linarith
    simp [h1, h2]
  · by_cases h2 : x < -t
    · simp [h1, h2]
    · simp [h1, h2]

/-- Tail moment `E[g² 1_{|g|>x}] ≤ (x + 1) e^{-x²/2}` for `x ≥ 1`, with integrability. -/
private theorem taylor_tail_le {x : ℝ} (hx : 1 ≤ x) :
    Integrable (taylor_tail x) (gaussianReal 0 1) ∧
      ∫ t, taylor_tail x t ∂gaussianReal 0 1 ≤ (x + 1) * Real.exp (-x ^ 2 / 2) := by
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    simpa using h
  obtain ⟨hi, he⟩ := taylor_gauss_even (fun t => t ^ 2) x (hsq.indicator measurableSet_Ioi)
  have heq : taylor_tail x = fun t =>
      (Set.Ioi x).indicator (fun t => t ^ 2) t + (Set.Ioi x).indicator (fun t => t ^ 2) (-t) :=
    funext (taylor_tail_eq (by linarith))
  rw [heq]
  refine ⟨hi, ?_⟩
  rw [he]
  have hG : ∀ t, HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t ^ 2 / 2))
      ((t ^ 2 + t - 1) * Real.exp (-t ^ 2 / 2)) t := fun t =>
    (((hasDerivAt_id' t).add_const 1).neg.mul (taylor_hasDerivAt_exp t)).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hlim : Filter.Tendsto (fun t : ℝ => -(t + 1) * Real.exp (-t ^ 2 / 2)) Filter.atTop
      (nhds 0) := by
    have h := ((taylor_pow_exp_tendsto 1).add (taylor_pow_exp_tendsto 0)).neg
    simp only [add_zero, neg_zero] at h
    refine h.congr fun t => ?_
    ring
  obtain ⟨hint, hval⟩ := taylor_Ioi_deriv x hG (fun t ht => by
    have : x < t := ht
    nlinarith) hlim
  have hint2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2)) (Set.Ioi x) := by
    refine hint.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have : x < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have hle : ∫ t in Set.Ioi x, t ^ 2 * Real.exp (-t ^ 2 / 2) ≤ (x + 1) * Real.exp (-x ^ 2 / 2) := by
    refine (setIntegral_mono_on hint2 hint measurableSet_Ioi fun t ht => ?_).trans (by
      rw [hval]; ring_nf; rfl)
    have : x < t := ht
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have h0 : 0 ≤ ∫ t in Set.Ioi x, t ^ 2 * Real.exp (-t ^ 2 / 2) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  have hc := taylor_inv_sqrt_two_pi
  have hc0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hpos : 0 ≤ (x + 1) * Real.exp (-x ^ 2 / 2) := by
    have := Real.exp_pos (-x ^ 2 / 2)
    nlinarith
  nlinarith [mul_le_mul hc hle h0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Third absolute moment `E|g|³ ≤ 2`, with integrability. -/
private theorem taylor_abs_cube :
    Integrable (fun t : ℝ => |t| ^ 3) (gaussianReal 0 1) ∧
      ∫ t, |t| ^ 3 ∂gaussianReal 0 1 ≤ 2 := by
  have habs : Integrable (fun t : ℝ => |t| ^ 3) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 3).integrable_norm_pow
      (p := 3) (by norm_num)
    simpa using h
  have hcube : Integrable (fun t : ℝ => t ^ 3) (gaussianReal 0 1) :=
    habs.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_pow])
  refine ⟨habs, ?_⟩
  obtain ⟨_, he⟩ := taylor_gauss_even (fun t => t ^ 3) 0 (hcube.indicator measurableSet_Ioi)
  have heq : (fun t : ℝ => |t| ^ 3) = fun t =>
      (Set.Ioi 0).indicator (fun t => t ^ 3) t + (Set.Ioi 0).indicator (fun t => t ^ 3) (-t) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ioi]
    rcases lt_trichotomy t 0 with h | h | h
    · have h' : ¬ (0 : ℝ) < t := by linarith
      have h'' : (0 : ℝ) < -t := by linarith
      simp only [h', h'', ite_true, ite_false, zero_add, abs_of_neg h]
    · subst h
      simp
    · have h' : ¬ (0 : ℝ) < -t := by linarith
      simp only [h, h', ite_true, ite_false, add_zero, abs_of_pos h]
  rw [heq, he]
  have hG : ∀ t, HasDerivAt (fun t : ℝ => -(t ^ 2 + 2) * Real.exp (-t ^ 2 / 2))
      (t ^ 3 * Real.exp (-t ^ 2 / 2)) t := fun t =>
    ((((hasDerivAt_pow 2 t).add_const 2).neg).mul (taylor_hasDerivAt_exp t)).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hlim : Filter.Tendsto (fun t : ℝ => -(t ^ 2 + 2) * Real.exp (-t ^ 2 / 2)) Filter.atTop
      (nhds 0) := by
    have h := ((taylor_pow_exp_tendsto 2).add ((taylor_pow_exp_tendsto 0).const_mul 2)).neg
    simp only [mul_zero, add_zero, neg_zero] at h
    refine h.congr fun t => ?_
    ring
  obtain ⟨_, hval⟩ := taylor_Ioi_deriv 0 hG (fun t ht => by
    have : (0 : ℝ) < t := ht
    positivity) hlim
  have h2 : -(-((0 : ℝ) ^ 2 + 2) * Real.exp (-(0 : ℝ) ^ 2 / 2)) = 2 := by norm_num
  rw [hval, h2]
  linarith [taylor_inv_sqrt_two_pi]

/-! ### Moments of the standard Gaussian law on `ℝ^ι` -/

/-- `stdGauss ι` is a probability measure. -/
private theorem taylor_isProb : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- Each coordinate of a `stdGauss ι` vector is standard Gaussian. -/
private theorem taylor_eval (z : ι) :
    MeasurePreserving (fun w : ι → ℝ => w z) (stdGauss ι) (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : ι => gaussianReal 0 1) z

/-- Integrability and integral of a function of one coordinate. -/
private theorem taylor_coord {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1)) (z : ι) :
    Integrable (fun w : ι → ℝ => h (w z)) (stdGauss ι) ∧
      ∫ w, h (w z) ∂stdGauss ι = ∫ t, h t ∂gaussianReal 0 1 := by
  have hm := taylor_eval (ι := ι) z
  refine ⟨(hm.integrable_comp hh.aestronglyMeasurable).2 hh, ?_⟩
  have h1 := integral_map (μ := stdGauss ι) hm.measurable.aemeasurable
    (hm.map_eq ▸ hh.aestronglyMeasurable)
  rw [hm.map_eq] at h1
  exact h1.symm

/-- Second moments `E g_i g_j = δ_ij` of `stdGauss ι`, with integrability. -/
private theorem taylor_gauss_pair (i j : ι) :
    Integrable (fun g : ι → ℝ => g i * g j) (stdGauss ι) ∧
      ∫ g, g i * g j ∂stdGauss ι = if i = j then 1 else 0 := by
  set f : ι → ℝ → ℝ := fun k y => (if k = i then y else 1) * (if k = j then y else 1) with hf
  have hprod : (fun g : ι → ℝ => g i * g j) = fun g => ∏ k, f k (g k) := by
    funext g
    simp only [hf]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsq : Integrable (fun y : ℝ => y * y) (gaussianReal 0 1) := by
    simpa [sq] using (memLp_id_gaussianReal 2).integrable_sq
  have hint : ∀ k, Integrable (f k) (gaussianReal 0 1) := by
    intro k
    simp only [hf]
    split_ifs
    · exact hsq
    · simpa using hid
    · simpa using hid
    · simp
  have h2 : ∫ y, y * y ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at hv
    simpa [sq] using hv.symm
  unfold stdGauss
  refine ⟨hprod ▸ Integrable.fintype_prod hint, ?_⟩
  rw [hprod, integral_fintype_prod_eq_prod]
  by_cases hij : i = j
  · subst hij
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [hf, hk]) (by simp)]
    simpa [hf] using h2
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hf, hij, integral_id_gaussianReal])]
    simp [hij]

/-- An odd function integrates to `0` over a symmetric set under `stdGauss ι`. -/
private theorem taylor_odd_zero (f : (ι → ℝ) → ℝ) (A : Set (ι → ℝ)) (hA : MeasurableSet A)
    (hAs : ∀ g, g ∈ A ↔ -g ∈ A) (hf : ∀ g, f (-g) = -f g) :
    ∫ g in A, f g ∂stdGauss ι = 0 := by
  have hneg : (stdGauss ι).map (fun g => -g) = stdGauss ι := by
    have h1 : (fun g : ι → ℝ => -g) = fun g i => (fun (_ : ι) (y : ℝ) => -y) i (g i) := rfl
    rw [stdGauss, h1, Measure.pi_map_pi (fun _ => by fun_prop)]
    congr 1
    funext i
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  rw [← integral_indicator hA]
  set F : (ι → ℝ) → ℝ := A.indicator f with hF
  have hFodd : ∀ g, F (-g) = -F g := by
    intro g
    by_cases hg : g ∈ A
    · have : -g ∈ A := (hAs g).mp hg
      simp [hF, Set.indicator_of_mem hg, Set.indicator_of_mem this, hf]
    · have : -g ∉ A := fun h => hg ((hAs g).mpr h)
      simp [hF, Set.indicator_of_notMem hg, Set.indicator_of_notMem this]
  have key : ∫ g, F g ∂stdGauss ι = ∫ g, F (-g) ∂stdGauss ι := by
    conv_lhs => rw [← hneg]
    exact integral_map_equiv (MeasurableEquiv.neg (ι → ℝ)) F
  simp only [hFodd, integral_neg] at key
  linarith

/-- A continuous bilinear form in coordinates: `D w w = ∑_{i,j} w_i w_j D(e_i, e_j)`. -/
private theorem taylor_bilin_expand (D : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (w : ι → ℝ) :
    D w w = ∑ i, ∑ j, w i * w j * D (Pi.single i 1) (Pi.single j 1) := by
  have hw : w = ∑ i, w i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `E D(g, g) = ∑_i D(e_i, e_i)` under `stdGauss ι`, with integrability. -/
private theorem taylor_bilin_moment (D : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) :
    Integrable (fun w => D w w) (stdGauss ι) ∧
      ∫ w, D w w ∂stdGauss ι = ∑ i, D (Pi.single i 1) (Pi.single i 1) := by
  have hexp : (fun w => D w w) =
      fun w => ∑ i, ∑ j, D (Pi.single i 1) (Pi.single j 1) * (w i * w j) := by
    funext w
    rw [taylor_bilin_expand]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ i j, Integrable (fun w : ι → ℝ =>
      D (Pi.single i 1) (Pi.single j 1) * (w i * w j)) (stdGauss ι) :=
    fun i j => (taylor_gauss_pair i j).1.const_mul _
  rw [hexp]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, integral_const_mul,
    (taylor_gauss_pair _ _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- The sup norm is attained at a coordinate. -/
private theorem taylor_norm_le_coord [Nonempty ι] (w : ι → ℝ) : ∃ z, ‖w‖ ≤ |w z| ∧
    ∀ y, |w y| ≤ |w z| := by
  obtain ⟨z, hz⟩ := Finite.exists_max fun y => |w y|
  exact ⟨z, (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun y => by
    rw [Real.norm_eq_abs]
    exact hz y, hz⟩

/-- `‖w‖_∞³ ≤ ∑_z |w_z|³`. -/
private theorem taylor_norm_cube_le (w : ι → ℝ) : ‖w‖ ^ 3 ≤ ∑ z, |w z| ^ 3 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim w 0, norm_zero]
    simp
  · obtain ⟨z, hz, -⟩ := taylor_norm_le_coord w
    calc ‖w‖ ^ 3 ≤ |w z| ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz 3
      _ ≤ ∑ z, |w z| ^ 3 :=
        Finset.single_le_sum (f := fun z => |w z| ^ 3) (fun _ _ => by positivity)
          (Finset.mem_univ z)

/-- Off the freeze set, `‖w‖_∞² ≤ ∑_z w_z² 1_{|w_z| > x}`. -/
private theorem taylor_norm_sq_tail_le {x : ℝ} {w : ι → ℝ} (hw : w ∉ gaussFreezeSet x) :
    ‖w‖ ^ 2 ≤ ∑ z, taylor_tail x (w z) := by
  simp only [gaussFreezeSet, Set.mem_ofPred_eq, not_forall, not_le] at hw
  obtain ⟨z₁, hz₁⟩ := hw
  have : Nonempty ι := ⟨z₁⟩
  obtain ⟨z, hz, hmax⟩ := taylor_norm_le_coord w
  have hxz : x < |w z| := hz₁.trans_le (hmax z₁)
  have hnn : ∀ y, 0 ≤ taylor_tail x (w y) := fun y =>
    Set.indicator_nonneg (fun t _ => sq_nonneg t) _
  calc ‖w‖ ^ 2 ≤ |w z| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    _ = taylor_tail x (w z) := by
      simp [taylor_tail, Set.indicator_of_mem (show w z ∈ {t : ℝ | x < |t|} from hxz), sq_abs]
    _ ≤ ∑ y, taylor_tail x (w y) :=
      Finset.single_le_sum (f := fun y => taylor_tail x (w y)) (fun y _ => hnn y)
        (Finset.mem_univ z)

/-! ### Taylor expansion on a segment -/

/-- Derivatives of `f` along the line `t ↦ x + t y` inside an open set. -/
private theorem taylor_line_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (s : Set E) (hso : IsOpen s) (hf : ContDiffOn ℝ 3 f s) (x y : E) (t : ℝ)
    (ht : x + t • y ∈ s) (i : ℕ) (hi : i ≤ 3) :
    iteratedDeriv i (fun u : ℝ => f (x + u • y)) t =
      iteratedFDeriv ℝ i f (x + t • y) (fun _ => y) := by
  set ℓ : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) y with hℓ
  have hℓa : ∀ u, ℓ u = u • y := fun u => by simp [hℓ]
  set s₁ : Set E := (fun z => x + z) ⁻¹' s with hs₁
  have hs₁o : IsOpen s₁ := hso.preimage (by fun_prop)
  have hf₁ : ContDiffOn ℝ 3 (fun z => f (x + z)) s₁ :=
    hf.comp (by fun_prop) (fun z hz => hz)
  set O : Set ℝ := ℓ ⁻¹' s₁ with hO
  have hOo : IsOpen O := hs₁o.preimage ℓ.continuous
  have htO : t ∈ O := by simpa [hO, hs₁, hℓa] using ht
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right ℓ hf₁ hs₁o.uniqueDiffOn
    hOo.uniqueDiffOn htO (i := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hOo htO, iteratedFDerivWithin_of_isOpen i hs₁o htO]
    at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hg : (fun u : ℝ => f (x + u • y)) = (fun z => f (x + z)) ∘ ℓ := by
    funext u
    simp [hℓa]
  rw [hg, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left]
  simp [hℓa]

/-- Second-order Taylor remainder for a `C³` function on an open set containing the segment
`[x, x + y]`, with `‖D³f‖ ≤ K` on the segment. -/
private theorem taylor_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (s : Set E) (hso : IsOpen s) (hf : ContDiffOn ℝ 3 f s) (K : ℝ) (x y : E)
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, x + u • y ∈ s)
    (hK : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + u • y)‖ ≤ K) :
    |f (x + y) - f x - fderiv ℝ f x y - (1 / 2) * iteratedFDeriv ℝ 2 f x ![y, y]| ≤
      K * ‖y‖ ^ 3 / 6 := by
  set g : ℝ → ℝ := fun u => f (x + u • y) with hg
  set O : Set ℝ := {u | x + u • y ∈ s} with hO
  have hOo : IsOpen O := hso.preimage (by fun_prop)
  have hsegO : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∈ O := hseg
  have hgO : ContDiffOn ℝ 3 g O := hf.comp (by fun_prop) (fun u hu => hu)
  have hgat : ∀ u ∈ O, ContDiffAt ℝ 3 g u := fun u hu => hgO.contDiffAt (hOo.mem_nhds hu)
  have hI : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hwithin : ∀ k : ℕ, k ≤ 3 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k g (Set.Icc 0 1) u =
        iteratedFDeriv ℝ k f (x + u • y) (fun _ => y) := by
    intro k hk u hu
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hgat u (hsegO u hu)).of_le (by exact_mod_cast hk)) hu]
    exact taylor_line_iteratedDeriv f s hso hf x y u (hseg u hu) k hk
  have hcd : ContDiffOn ℝ 2 g (Set.uIcc 0 1) := by
    rw [hI]
    exact (hgO.mono fun u hu => hsegO u hu).of_le (by norm_num)
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 2 g (Set.uIcc 0 1)) (Set.uIoo 0 1) := by
    rw [hI]
    have h3 : ContDiffOn ℝ 3 g (Set.Icc 0 1) := hgO.mono fun u hu => hsegO u hu
    exact (h3.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)).mono (Set.uIoo_subset_uIcc_self.trans hI.le)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange (n := 2) (x₀ := 0) (x := 1)
    zero_ne_one hcd hdiff
  have hξI : ξ ∈ Set.Icc (0 : ℝ) 1 := (Set.uIoo_subset_uIcc_self.trans hI.le) hξ
  rw [hI, taylor_within_apply] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, one_pow,
    mul_one, smul_eq_mul] at hrem
  rw [hwithin 0 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩, hwithin 1 (by norm_num) 0
    ⟨le_rfl, zero_le_one⟩, hwithin 2 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
    hwithin 3 le_rfl ξ hξI] at hrem
  simp only [zero_smul, add_zero, one_smul, hg, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply] at hrem
  have h2 : iteratedFDeriv ℝ 2 f x (fun _ => y) = iteratedFDeriv ℝ 2 f x ![y, y] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hbound : |iteratedFDeriv ℝ 3 f (x + ξ • y) (fun _ => y)| ≤ K * ‖y‖ ^ 3 := by
    have h1 := (iteratedFDeriv ℝ 3 f (x + ξ • y)).le_opNorm (fun _ => y)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [← Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_right (hK ξ hξI) (by positivity))
  rw [h2] at hrem
  have e : f (x + y) - f x - fderiv ℝ f x y - 1 / 2 * iteratedFDeriv ℝ 2 f x ![y, y] =
      iteratedFDeriv ℝ 3 f (x + ξ • y) (fun _ => y) / 6 := by
    norm_num [Nat.factorial] at hrem
    linear_combination hrem
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right hbound (by norm_num)

/-! ### The frozen Gaussian step -/

/-- One frozen Gaussian step in place of Itô's formula, with explicit remainder; the
derivative bound `K` holds on the closed sup-ball of radius `√v · x` only. -/
theorem gaussStep_taylor {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 3 F U) (b : ι → ℝ) {v x K : ℝ} (hv : 0 ≤ v) (hx : 1 ≤ x)
    (hball : Metric.closedBall b (Real.sqrt v * x) ⊆ U)
    (hK : ∀ z ∈ Metric.closedBall b (Real.sqrt v * x), ∀ j ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ j F z‖ ≤ K) :
    |(∫ w, (if w ∈ gaussFreezeSet x then F (b + Real.sqrt v • w) else F b) ∂stdGauss ι) -
        F b - v / 2 * laplacianAt F b| ≤ K * taylorErr (Fintype.card ι) v x := by
  have := taylor_isProb (ι := ι)
  set s := Real.sqrt v with hs
  set B : Set (ι → ℝ) := gaussFreezeSet x with hBdef
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg v
  have hss : s ^ 2 = v := Real.sq_sqrt hv
  have hBpi : B = Set.univ.pi fun _ => Set.Icc (-x) x := by
    ext w
    simp only [hBdef, gaussFreezeSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
  have hBc : IsCompact B := hBpi ▸ isCompact_univ_pi fun _ => isCompact_Icc
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have hnormB : ∀ w ∈ B, ‖w‖ ≤ x := fun w hw =>
    (pi_norm_le_iff_of_nonneg hx0).2 fun y => by
      rw [Real.norm_eq_abs]
      exact hw y
  have hseg : ∀ w ∈ B, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      b + u • (s • w) ∈ Metric.closedBall b (s * x) := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1, abs_of_nonneg hs0]
    calc u * (s * ‖w‖) ≤ 1 * (s * x) :=
          mul_le_mul hu.2 (mul_le_mul_of_nonneg_left (hnormB w hw) hs0) (by positivity)
            zero_le_one
      _ = s * x := one_mul _
  have hbball : b ∈ Metric.closedBall b (s * x) := Metric.mem_closedBall_self (by positivity)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK b hbball 1 (by simp))
  have hQ : ‖iteratedFDeriv ℝ 2 F b‖ ≤ K := hK b hbball 2 (by simp)
  set D2 := fderiv ℝ (fderiv ℝ F) b with hD2
  set L := fderiv ℝ F b with hL
  have hQD : ∀ u u', iteratedFDeriv ℝ 2 F b ![u, u'] = D2 u u' := fun u u' => by
    rw [iteratedFDeriv_two_apply]
    rfl
  set g : (ι → ℝ) → ℝ := fun w => F (b + s • w) - F b with hg
  set R : (ι → ℝ) → ℝ := fun w => g w - s * L w - v / 2 * D2 w w with hR
  have hgcont : ContinuousOn g B := by
    refine (hF.continuousOn.comp (by fun_prop) fun w hw => hball ?_).sub continuousOn_const
    simpa using hseg w hw 1 ⟨zero_le_one, le_rfl⟩
  have hRcont : ContinuousOn R B :=
    (hgcont.sub (by fun_prop)).sub (by fun_prop)
  have hRb : ∀ w ∈ B, |R w| ≤ K * s ^ 3 / 6 * ‖w‖ ^ 3 := by
    intro w hw
    have h := taylor_segment F U hU hF K b (s • w) (fun u hu => hball (hseg w hw u hu))
      (fun u hu => hK _ (hseg w hw u hu) 3 (by simp))
    have e1 : fderiv ℝ F b (s • w) = s * L w := by
      rw [map_smul, smul_eq_mul]
    have e2 : iteratedFDeriv ℝ 2 F b ![s • w, s • w] = v * D2 w w := by
      rw [hQD, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        ← hss]
      ring
    rw [e1, e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0] at h
    have e : R w = F (b + s • w) - F b - s * L w - 1 / 2 * (v * D2 w w) := by
      simp only [hR, hg]
      ring
    rw [e]
    refine h.trans (le_of_eq ?_)
    ring
  obtain ⟨hD2int, hD2mom⟩ := taylor_bilin_moment (ι := ι) D2
  have hLint : IntegrableOn (fun w => L w) B (stdGauss ι) :=
    ContinuousOn.integrableOn_compact hBc (by fun_prop)
  have hgint : IntegrableOn g B (stdGauss ι) := ContinuousOn.integrableOn_compact hBc hgcont
  have hRint : IntegrableOn R B (stdGauss ι) := ContinuousOn.integrableOn_compact hBc hRcont
  have hFt : (fun w => if w ∈ B then F (b + s • w) else F b) = fun w => B.indicator g w + F b := by
    funext w
    by_cases hw : w ∈ B <;> simp [hw, hg]
  have hI1 : ∫ w, (if w ∈ B then F (b + s • w) else F b) ∂stdGauss ι =
      ∫ w in B, g w ∂stdGauss ι + F b := by
    rw [hFt, integral_add ((integrable_indicator_iff hBm).2 hgint) (integrable_const _),
      integral_indicator hBm, integral_const]
    simp
  have hsplit : ∫ w in B, g w ∂stdGauss ι = s * ∫ w in B, L w ∂stdGauss ι +
      v / 2 * ∫ w in B, D2 w w ∂stdGauss ι + ∫ w in B, R w ∂stdGauss ι := by
    have e : ∀ w, g w = s * L w + v / 2 * D2 w w + R w := fun w => by
      simp only [hR]
      ring
    rw [setIntegral_congr_fun hBm (fun w _ => e w),
      integral_add (f := fun w => s * L w + v / 2 * D2 w w) (g := R)
        ((hLint.const_mul s).add (hD2int.integrableOn.const_mul (v / 2))) hRint,
      integral_add (f := fun w => s * L w) (g := fun w => v / 2 * D2 w w) (hLint.const_mul s)
        (hD2int.integrableOn.const_mul (v / 2)),
      integral_const_mul, integral_const_mul]
  have hodd : ∫ w in B, L w ∂stdGauss ι = 0 :=
    taylor_odd_zero (fun w => L w) B hBm (fun w => by simp [hBdef, gaussFreezeSet, abs_neg])
      (fun w => by simp)
  have hcompl := integral_add_compl hBm hD2int
  have hlap : laplacianAt F b = ∑ i, D2 (Pi.single i 1) (Pi.single i 1) := by
    simp only [laplacianAt, iteratedFDeriv_two_apply]
    rfl
  -- the off-box second-order term
  have hC : |∫ w in Bᶜ, D2 w w ∂stdGauss ι| ≤ K * (d * ((x + 1) * Real.exp (-x ^ 2 / 2))) := by
    obtain ⟨htint, htle⟩ := taylor_tail_le hx
    have hsumint : Integrable (fun w : ι → ℝ => K * ∑ z, taylor_tail x (w z)) (stdGauss ι) :=
      (integrable_finsetSum _ fun z _ => (taylor_coord htint z).1).const_mul K
    have hpt : ∀ w, Bᶜ.indicator (fun w => |D2 w w|) w ≤ K * ∑ z, taylor_tail x (w z) := by
      intro w
      have hnn : 0 ≤ K * ∑ z, taylor_tail x (w z) :=
        mul_nonneg hK0 (Finset.sum_nonneg fun y _ =>
          Set.indicator_nonneg (fun t _ => sq_nonneg t) _)
      by_cases hw : w ∈ Bᶜ
      · rw [Set.indicator_of_mem hw]
        have h1 : |D2 w w| ≤ K * ‖w‖ ^ 2 := by
          rw [← hQD, ← Real.norm_eq_abs]
          refine ((iteratedFDeriv ℝ 2 F b).le_opNorm _).trans ?_
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← sq]
          exact mul_le_mul_of_nonneg_right hQ (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left (taylor_norm_sq_tail_le hw) hK0)
      · rw [Set.indicator_of_notMem hw]
        exact hnn
    calc |∫ w in Bᶜ, D2 w w ∂stdGauss ι| ≤ ∫ w in Bᶜ, |D2 w w| ∂stdGauss ι :=
          abs_integral_le_integral_abs
      _ = ∫ w, Bᶜ.indicator (fun w => |D2 w w|) w ∂stdGauss ι :=
          (integral_indicator hBm.compl).symm
      _ ≤ ∫ w, K * ∑ z, taylor_tail x (w z) ∂stdGauss ι :=
          integral_mono ((integrable_indicator_iff hBm.compl).2 hD2int.abs.integrableOn)
            hsumint hpt
      _ = K * ∑ z : ι, ∫ t, taylor_tail x t ∂gaussianReal 0 1 := by
          rw [integral_const_mul, integral_finsetSum _ fun z _ => (taylor_coord htint z).1]
          simp only [fun z => (taylor_coord (ι := ι) htint z).2]
      _ ≤ K * (d * ((x + 1) * Real.exp (-x ^ 2 / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hK0
          refine (Finset.sum_le_sum fun z _ => htle).trans (le_of_eq ?_)
          simp [hd]
  -- the third-order remainder
  have hRI : |∫ w in B, R w ∂stdGauss ι| ≤ K * s ^ 3 / 6 * (d * 2) := by
    obtain ⟨hcint, hcle⟩ := taylor_abs_cube
    have hc0 : 0 ≤ K * s ^ 3 / 6 := by positivity
    have hsumint : Integrable (fun w : ι → ℝ => K * s ^ 3 / 6 * ∑ z, |w z| ^ 3) (stdGauss ι) :=
      (integrable_finsetSum _ fun z _ => (taylor_coord hcint z).1).const_mul _
    have hpt : ∀ w, B.indicator (fun w => |R w|) w ≤ K * s ^ 3 / 6 * ∑ z, |w z| ^ 3 := by
      intro w
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw]
        exact (hRb w hw).trans (mul_le_mul_of_nonneg_left (taylor_norm_cube_le w) hc0)
      · rw [Set.indicator_of_notMem hw]
        exact mul_nonneg hc0 (Finset.sum_nonneg fun y _ => by positivity)
    calc |∫ w in B, R w ∂stdGauss ι| ≤ ∫ w in B, |R w| ∂stdGauss ι :=
          abs_integral_le_integral_abs
      _ = ∫ w, B.indicator (fun w => |R w|) w ∂stdGauss ι := (integral_indicator hBm).symm
      _ ≤ ∫ w, K * s ^ 3 / 6 * ∑ z, |w z| ^ 3 ∂stdGauss ι :=
          integral_mono ((integrable_indicator_iff hBm).2 hRint.abs) hsumint hpt
      _ = K * s ^ 3 / 6 * ∑ z : ι, ∫ t, |t| ^ 3 ∂gaussianReal 0 1 := by
          rw [integral_const_mul, integral_finsetSum _ fun z _ => (taylor_coord hcint z).1]
          simp only [fun z => (taylor_coord (ι := ι) hcint z).2]
      _ ≤ K * s ^ 3 / 6 * (d * 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          refine (Finset.sum_le_sum fun z _ => hcle).trans (le_of_eq ?_)
          simp [hd]
  -- assembling
  have hv32 : v ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hd32 : d ≤ d ^ (3 / 2 : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · simp [hd, h0]
    · have h1 : (1 : ℝ) ≤ d := by
        rw [hd]
        exact_mod_cast h0
      calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
        _ ≤ d ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hE0 : 0 ≤ Real.exp (-x ^ 2 / 2) := (Real.exp_pos _).le
  have heq : (∫ w, (if w ∈ B then F (b + s • w) else F b) ∂stdGauss ι) - F b -
      v / 2 * laplacianAt F b =
      -(v / 2 * ∫ w in Bᶜ, D2 w w ∂stdGauss ι) + ∫ w in B, R w ∂stdGauss ι := by
    rw [hI1, hsplit, hodd, hlap, ← hD2mom, ← hcompl]
    ring
  rw [heq]
  have habs : |-(v / 2 * ∫ w in Bᶜ, D2 w w ∂stdGauss ι) + ∫ w in B, R w ∂stdGauss ι| ≤
      v / 2 * (K * (d * ((x + 1) * Real.exp (-x ^ 2 / 2)))) + K * s ^ 3 / 6 * (d * 2) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hRI)
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ v / 2)]
    exact mul_le_mul_of_nonneg_left hC (by positivity)
  refine habs.trans ?_
  have h1 : K * s ^ 3 / 6 * (d * 2) ≤ K * (d ^ (3 / 2 : ℝ) * s ^ 3 / 2) := by
    have h := mul_le_mul_of_nonneg_left hd32 (mul_nonneg hK0 (pow_nonneg hs0 3))
    nlinarith [mul_nonneg (mul_nonneg hK0 (pow_nonneg hs0 3)) hd0]
  have h2 : v / 2 * (K * (d * ((x + 1) * Real.exp (-x ^ 2 / 2)))) ≤
      K * (v / 2 * gaussTail d x) := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg hK0 (by positivity : 0 ≤ v / 2)) hd0)
      (mul_nonneg hd0 hE0)
    simp only [gaussTail]
    nlinarith
  have h3 : 0 ≤ K * (s / x * gaussTail d x) := by
    simp only [gaussTail]
    positivity
  simp only [taylorErr, ← hs, hv32]
  nlinarith

end Anderson2D.Grid
