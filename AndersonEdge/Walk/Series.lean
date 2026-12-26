module

public import AndersonEdge.Walk.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed

/-!
# The jump series of the matrix exponential

`exp(T (A + D))` for the hopping matrix `A` of a torus and a real diagonal matrix `D` as an integral
over the walk of §9 [density]: conditioning on the number, the times and the steps of the jumps,
§9.2 [ss:density:2].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The term with `k` jumps of the expansion of `exp(T (A + D))` in `A`, by the last jump time. -/
def dysonTerm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (D : n → ℝ) :
    ℕ → ℝ → Matrix n n ℂ
  | 0, T => Matrix.diagonal fun x => ((Real.exp (T * D x) : ℝ) : ℂ)
  | k + 1, T => Matrix.of fun x y =>
      ∫ s in (0 : ℝ)..T, (dysonTerm A D k s * A) x y * ((Real.exp ((T - s) * D y) : ℝ) : ℂ)

/-! ### The expansion -/

section Expansion

variable {n : Type*} [Fintype n]

/-- One step of the recursion for the expansion of `exp(T (A + D))`, applied to a matrix function of
the time; §9.2 [ss:density:2]. -/
def series_step (A : Matrix n n ℂ) (D : n → ℝ) (F : ℝ → Matrix n n ℂ) (T : ℝ) : Matrix n n ℂ :=
  Matrix.of fun x y =>
    ∫ s in (0 : ℝ)..T, (F s * A) x y * ((Real.exp ((T - s) * D y) : ℝ) : ℂ)

/-- The recursion step with the free factor split at the final time. -/
private lemma step_split (A : Matrix n n ℂ) (D : n → ℝ) (F : ℝ → Matrix n n ℂ) (T : ℝ) (x y : n) :
    series_step A D F T x y = ((Real.exp (T * D y) : ℝ) : ℂ) *
      ∫ s in (0 : ℝ)..T, (F s * A) x y * ((Real.exp (-(s * D y)) : ℝ) : ℂ) := by
  rw [series_step, Matrix.of_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [show (T - s) * D y = T * D y + -(s * D y) by ring, Real.exp_add]
  push_cast
  ring

/-- The recursion step keeps continuity. -/
private lemma step_cont (A : Matrix n n ℂ) (D : n → ℝ) {F : ℝ → Matrix n n ℂ}
    (hF : Continuous F) : Continuous (series_step A D F) := by
  refine continuous_matrix fun x y => ?_
  simp only [step_split]
  refine Continuous.mul (by fun_prop) ?_
  refine intervalIntegral.continuous_primitive (fun a b => ?_) 0
  exact Continuous.intervalIntegrable (by fun_prop) a b

/-- The iterates of the recursion step keep continuity. -/
private lemma iter_cont (A : Matrix n n ℂ) (D : n → ℝ) {F : ℝ → Matrix n n ℂ}
    (hF : Continuous F) (k : ℕ) : Continuous ((series_step A D)^[k] F) := by
  induction k with
  | zero => exact hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_cont A D ih

/-- The factorial bound of the iterates on a bounded time interval. -/
private lemma iter_bound (A : Matrix n n ℂ) (D : n → ℝ) {F : ℝ → Matrix n n ℂ}
    {T₀ C : ℝ} (hC : ∀ s ∈ Set.Icc 0 T₀, ∀ x y, ‖F s x y‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, ∀ T ∈ Set.Icc 0 T₀, ∀ x y,
      ‖(series_step A D)^[k] F T x y‖ ≤ C * ((K * T) ^ k / k.factorial) := by
  let a : ℝ := ∑ z, ∑ y, ‖A z y‖
  let m : ℝ := ∑ y, |D y|
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hm : ∀ y, |D y| ≤ m := fun y =>
    Finset.single_le_sum (f := fun y => |D y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
  have hK : 0 ≤ a * Real.exp (T₀ * m) := by positivity
  refine ⟨a * Real.exp (T₀ * m), hK, fun k => ?_⟩
  induction k with
  | zero => intro T hT x y; simpa using hC T hT x y
  | succ k ih =>
    intro T hT x y
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC T hT x y)
    rw [Function.iterate_succ_apply', series_step, Matrix.of_apply]
    let K := a * Real.exp (T₀ * m)
    have hpt : ∀ s ∈ Set.Ioc 0 T, ‖((series_step A D)^[k] F s * A) x y *
        ((Real.exp ((T - s) * D y) : ℝ) : ℂ)‖ ≤ C * (K ^ (k + 1) / k.factorial) * s ^ k := by
      intro s hs
      have hs0 : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans hT.2⟩
      have h1 : ‖((series_step A D)^[k] F s * A) x y‖ ≤ C * ((K * s) ^ k / k.factorial) * a := by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_mul]
        refine mul_le_mul (ih s hs0 x z) ?_ (norm_nonneg _) ?_
        · exact Finset.single_le_sum (f := fun y => ‖A z y‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ y)
        · have := hs.1.le
          positivity
      have h2 : ‖((Real.exp ((T - s) * D y) : ℝ) : ℂ)‖ ≤ Real.exp (T₀ * m) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.2 ?_
        have h3 : 0 ≤ T - s := sub_nonneg.2 hs.2
        have h4 : T - s ≤ T₀ := by linarith [hs.1, hT.2]
        calc (T - s) * D y ≤ (T - s) * m :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hm y)) h3
          _ ≤ T₀ * m := mul_le_mul_of_nonneg_right h4 ((abs_nonneg _).trans (hm y))
      rw [norm_mul]
      have h5 : 0 ≤ C * ((K * s) ^ k / k.factorial) * a := (norm_nonneg _).trans h1
      refine (mul_le_mul h1 h2 (norm_nonneg _) h5).trans (le_of_eq ?_)
      rw [show K = a * Real.exp (T₀ * m) from rfl]
      ring
    have hi : IntervalIntegrable (fun s : ℝ => C * (K ^ (k + 1) / k.factorial) * s ^ k)
        volume 0 T := Continuous.intervalIntegrable (by fun_prop) _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le hT.1 (ae_of_all _ hpt) hi).trans
      (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    rw [show a * Real.exp (T₀ * m) = K from rfl]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [zero_pow (Nat.succ_ne_zero k)]
    ring

/-- The recursion step is additive on continuous functions. -/
private lemma step_add (A : Matrix n n ℂ) (D : n → ℝ) {F G : ℝ → Matrix n n ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    series_step A D (F + G) = series_step A D F + series_step A D G := by
  funext T
  ext x y
  rw [Pi.add_apply, Matrix.add_apply, series_step, series_step, series_step, Matrix.of_apply,
    Matrix.of_apply, Matrix.of_apply, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [Pi.add_apply]
  rw [add_mul, Matrix.add_apply, add_mul]

omit [Fintype n] in
/-- A continuous matrix function is bounded on a compact time interval. -/
private lemma entry_bound [Finite n] {F : ℝ → Matrix n n ℂ} (hF : Continuous F) (T : ℝ) :
    ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ x y, ‖F s x y‖ ≤ C := by
  cases nonempty_fintype n
  have h : ContinuousOn (fun s => ∑ x, ∑ y, ‖F s x y‖) (Set.Icc 0 T) :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image h
  refine ⟨C, fun s hs x y => le_trans ?_ (hC ⟨s, hs, rfl⟩)⟩
  refine (Finset.single_le_sum (f := fun y => ‖F s x y‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ y)).trans ?_
  exact Finset.single_le_sum (f := fun x => ∑ y, ‖F s x y‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ x)

variable [DecidableEq n]

/-- The terms are the iterates of the recursion step on the term without jumps. -/
private lemma dyson_iter (A : Matrix n n ℂ) (D : n → ℝ) (k : ℕ) :
    dysonTerm A D k = (series_step A D)^[k] (dysonTerm A D 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext T
    rw [dysonTerm, series_step]

/-- The matrix exponential as a function of the time. -/
def series_exp (A : Matrix n n ℂ) (D : n → ℝ) (T : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((T : ℂ) • (A + Matrix.diagonal fun z => ((D z : ℝ) : ℂ)))

open scoped Matrix.Norms.Operator in
/-- The derivative of an entry of the matrix exponential. -/
private lemma exp_deriv (A : Matrix n n ℂ) (D : n → ℝ) (T : ℝ) (x y : n) :
    HasDerivAt (fun s => series_exp A D s x y)
      ((series_exp A D T * A) x y + series_exp A D T x y * (D y : ℂ)) T := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) (A + Matrix.diagonal fun z => ((D z : ℝ) : ℂ))
    (T : ℂ)
  have h1 := (Matrix.entryLinearMap ℂ ℂ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (T : ℂ) h
  have h2 := h1.comp_ofReal
  refine h2.congr_deriv ?_
  change (NormedSpace.exp ((T : ℂ) • (A + Matrix.diagonal fun z => ((D z : ℝ) : ℂ))) *
    (A + Matrix.diagonal fun z => ((D z : ℝ) : ℂ))) x y = _
  rw [mul_add, Matrix.add_apply, Matrix.mul_diagonal, series_exp]

/-- The matrix exponential is continuous in the time. -/
private lemma exp_cont (A : Matrix n n ℂ) (D : n → ℝ) : Continuous (series_exp A D) :=
  continuous_matrix fun x y =>
    continuous_iff_continuousAt.2 fun T => (exp_deriv A D T x y).continuousAt

/-- The formula of Duhamel for the matrix exponential. -/
private lemma exp_duhamel (A : Matrix n n ℂ) (D : n → ℝ) (T : ℝ) :
    series_exp A D T = dysonTerm A D 0 T + series_step A D (series_exp A D) T := by
  ext x y
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s => series_exp A D s x y * ((Real.exp (-(s * D y)) : ℝ) : ℂ))
      ((series_exp A D s * A) x y * ((Real.exp (-(s * D y)) : ℝ) : ℂ)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(s * D y)))
        (Real.exp (-(s * D y)) * (-(1 * D y))) s :=
      (((hasDerivAt_id s).mul_const (D y)).neg).exp
    refine ((exp_deriv A D s x y).mul h1.ofReal_comp).congr_deriv ?_
    push_cast
    ring
  have hc := exp_cont A D
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun s _ => hd s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Matrix.add_apply, step_split, hint, dysonTerm]
  have h0 : series_exp A D 0 x y = (1 : Matrix n n ℂ) x y := by
    rw [series_exp, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  have he : ((Real.exp (T * D y) : ℝ) : ℂ) * ((Real.exp (-(T * D y)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [h0, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one, mul_sub,
    mul_left_comm, he, mul_one]
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    ring
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    ring

/-- The matrix exponential is a partial sum of the expansion and an iterate of the recursion. -/
private lemma exp_partial (A : Matrix n n ℂ) (D : n → ℝ) (k : ℕ) :
    series_exp A D = (∑ j ∈ Finset.range k, dysonTerm A D j) +
      (series_step A D)^[k] (series_exp A D) := by
  induction k with
  | zero => rw [Finset.sum_range_zero, zero_add, Function.iterate_zero, id]
  | succ k ih =>
    have h0 : Continuous (dysonTerm A D 0) := by
      refine continuous_matrix fun x y => ?_
      simp only [dysonTerm, Matrix.diagonal_apply]
      split_ifs <;> fun_prop
    have h1 : series_exp A D = dysonTerm A D 0 + series_step A D (series_exp A D) :=
      funext (exp_duhamel A D)
    have h2 : ∀ j : ℕ, (series_step A D)^[j] (series_exp A D) =
        dysonTerm A D j + (series_step A D)^[j + 1] (series_exp A D) := by
      intro j
      induction j with
      | zero => simpa using h1
      | succ j hj =>
        rw [Function.iterate_succ_apply', hj, step_add A D
          (by rw [dyson_iter]; exact iter_cont A D h0 j) (iter_cont A D (exp_cont A D) _),
          ← Function.iterate_succ_apply' (series_step A D) (j + 1), dyson_iter A D j,
          ← Function.iterate_succ_apply' (series_step A D) j, ← dyson_iter]
    rw [Finset.sum_range_succ, add_assoc, ← h2 k]
    exact ih

end Expansion

/-- The expansion of `exp(T (A + D))` in `A`, §9.2 [ss:density:2]. -/
theorem dyson_hasSum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (D : n → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (x y : n) : HasSum (fun k => dysonTerm A D k T x y)
      (NormedSpace.exp ((T : ℂ) • (A + Matrix.diagonal fun z => ((D z : ℝ) : ℂ))) x y) := by
  have h0 : Continuous (dysonTerm A D 0) := by
    refine continuous_matrix fun x y => ?_
    simp only [dysonTerm, Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have hT' : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨C, hC⟩ := entry_bound h0 T
  obtain ⟨K, -, hK⟩ := iter_bound A D hC
  obtain ⟨C', hC'⟩ := entry_bound (exp_cont A D) T
  obtain ⟨K', -, hK'⟩ := iter_bound A D hC'
  have hs : Summable fun k => dysonTerm A D k T x y := by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (K * T)).mul_left C)
      fun k => ?_
    rw [dyson_iter]
    exact hK k T hT' x y
  rw [hs.hasSum_iff_tendsto_nat]
  have hr : Filter.Tendsto (fun k => (series_step A D)^[k] (series_exp A D) T x y) Filter.atTop
      (nhds 0) := by
    refine squeeze_zero_norm (fun k => hK' k T hT' x y) ?_
    simpa using ((Real.summable_pow_div_factorial (K' * T)).tendsto_atTop_zero).const_mul C'
  have he : ∀ k, ∑ j ∈ Finset.range k, dysonTerm A D j T x y =
      series_exp A D T x y - (series_step A D)^[k] (series_exp A D) T x y := by
    intro k
    have h1 := congrFun (congrFun (congrFun (exp_partial A D k) T) x) y
    rw [Pi.add_apply, Matrix.add_apply, Finset.sum_apply, Matrix.sum_apply] at h1
    rw [h1, add_sub_cancel_right]
  simp only [he]
  simpa [series_exp] using hr.const_sub (series_exp A D T x y)

/-- The trace of the exponential of a self-adjoint matrix is the sum over its eigenvalues. -/
theorem trace_exp_eigen {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • K)).trace =
      ((∑ i, Real.exp (-(t * hK.eigenvalues i)) : ℝ) : ℂ) := by
  let U : (Matrix n n ℂ)ˣ := Unitary.toUnits hK.eigenvectorUnitary
  have h : (-(t : ℂ)) • K = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((-(t * hK.eigenvalues i) : ℝ) : ℂ)) *
        ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    conv_lhs => rw [hK.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    refine congrArg₂ _ (congrArg _ (congrArg _ (funext fun i => ?_))) rfl
    simp
  rw [h, Matrix.exp_units_conj, Matrix.trace_units_conj, Matrix.exp_diagonal,
    Matrix.trace_diagonal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- The site of the torus reached from `x` by a displacement of the lifted walk. -/
def walkSite {l : ℕ} (x : Site l) (y : Plane) : Site l :=
  (x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l))

/-! ### The last jump -/

section LastJump

open scoped Pointwise in
/-- The part of `[0, 1]` below `v` is the image of `[0, 1]` under multiplication by `v`. -/
private lemma unit_scale (v : unitInterval) {s : Set unitInterval} (hs : MeasurableSet s) :
    volume (s ∩ Set.Iic v) = ENNReal.ofReal (v : ℝ) * volume {u : unitInterval | v * u ∈ s} := by
  have hm : MeasurableSet {u : unitInterval | v * u ∈ s} :=
    (measurable_const.mul measurable_id : Measurable fun u : unitInterval => v * u) hs
  have hv : ∀ t : Set unitInterval, volume t = volume (Subtype.val '' t) := fun t => by
    rw [unitInterval.volume_def, (MeasurableEmbedding.subtypeVal
      measurableSet_Icc).comap_apply]
  have h : (Subtype.val '' (s ∩ Set.Iic v) : Set ℝ) =
      (v : ℝ) • (Subtype.val '' {u : unitInterval | v * u ∈ s} : Set ℝ) := by
    ext r
    simp only [Set.mem_smul_set, Set.mem_image, Set.mem_inter_iff, Set.mem_Iic,
      Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨a, ⟨ha, hav⟩, rfl⟩
      have hav' : (a : ℝ) ≤ v := hav
      rcases (unitInterval.nonneg v).eq_or_lt with h0 | h0
      · have ha0 : a = v := le_antisymm hav (by
          rw [← Subtype.coe_le_coe, ← h0]; exact unitInterval.nonneg a)
        exact ⟨1, ⟨1, by rwa [mul_one, ← ha0], rfl⟩, by rw [mul_one, ha0]⟩
      · have e : v * (⟨(a : ℝ) / v, div_nonneg (unitInterval.nonneg a) h0.le,
            (div_le_one h0).2 hav'⟩ : unitInterval) = a := Subtype.ext (mul_div_cancel₀ _ h0.ne')
        exact ⟨_, ⟨_, by rw [e]; exact ha, rfl⟩, mul_div_cancel₀ _ h0.ne'⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨v * u, ⟨hu, by
        rw [← Subtype.coe_le_coe]; exact mul_le_of_le_one_right (unitInterval.nonneg v)
          (unitInterval.le_one u)⟩, rfl⟩
  rw [hv, hv {u | v * u ∈ s}, h, Measure.addHaar_smul, Module.finrank_self, pow_one,
    abs_of_nonneg (unitInterval.nonneg v)]

/-- The integral over the times below `v` is a multiple of the integral over all times. -/
private lemma cube_scale {k : ℕ} (v : unitInterval) {g : (Fin k → unitInterval) → ℝ}
    (hg : Measurable g) : ∫ u in {u : Fin k → unitInterval | ∀ j, u j ≤ v}, g u =
      (v : ℝ) ^ k * ∫ u : Fin k → unitInterval, g fun j => v * u j := by
  have hs : {u : Fin k → unitInterval | ∀ j, u j ≤ v} = Set.univ.pi fun _ => Set.Iic v := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic]
  have hm : Measurable fun u : Fin k → unitInterval => fun j => v * u j := by fun_prop
  have h : (volume : Measure (Fin k → unitInterval)).restrict
      {u : Fin k → unitInterval | ∀ j, u j ≤ v} =
      ENNReal.ofReal ((v : ℝ) ^ k) • (volume : Measure (Fin k → unitInterval)).map
        (fun u j => v * u j) := by
    rw [hs, volume_pi, Measure.restrict_pi_pi]
    refine Measure.pi_eq fun s hs => ?_
    have hp : (fun u : Fin k → unitInterval => fun j => v * u j) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun j => {u : unitInterval | v * u ∈ s j} := by
      ext u; simp
    rw [smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi hs), hp, Measure.pi_pi,
      smul_eq_mul, ENNReal.ofReal_pow (unitInterval.nonneg v)]
    simp only [Measure.restrict_apply (hs _), unit_scale v (hs _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h, integral_smul_measure, integral_map hm.aemeasurable hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal (pow_nonneg (unitInterval.nonneg v) k), smul_eq_mul]

/-- Two jump times are different almost surely. -/
private lemma tie_null {k : ℕ} {i j : Fin (k + 1)} (h : i ≠ j) :
    volume {u : Fin (k + 1) → unitInterval | u i = u j} = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h.symm
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => (volume : Measure unitInterval)) i
  have hm : MeasurableSet {p : unitInterval × (Fin k → unitInterval) | p.1 = p.2 j} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h1 := hmp.measure_preimage hm.nullMeasurableSet
  rw [Measure.prod_apply_symm hm] at h1
  have h2 : ∀ u : Fin k → unitInterval, (volume : Measure unitInterval)
      ((fun v => (v, u)) ⁻¹' {p : unitInterval × (Fin k → unitInterval) | p.1 = p.2 j}) = 0 :=
    fun u => measure_singleton (u j)
  simp only [h2, lintegral_zero] at h1
  exact h1

/-- An integral over the jump times, by the index and the time of the last jump. -/
private lemma max_split {k : ℕ} {f : (Fin (k + 1) → unitInterval) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ u, ‖f u‖ ≤ C) :
    ∫ u, f u = ∑ i : Fin (k + 1), ∫ v : unitInterval,
      (v : ℝ) ^ k * ∫ u : Fin k → unitInterval, f (i.insertNth v fun j => v * u j) := by
  let E : Fin (k + 1) → Set (Fin (k + 1) → unitInterval) := fun i => {u | ∀ j, u j ≤ u i}
  have hE : ∀ i, MeasurableSet (E i) := fun i => by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  have hU : ⋃ i, E i = Set.univ :=
    Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 (Finite.exists_max u)
  have hd : Pairwise (Function.onFun (AEDisjoint volume) E) := fun i j hij =>
    measure_mono_null (fun u hu => le_antisymm (hu.2 i) (hu.1 j)) (tie_null hij)
  have hfi : Integrable f := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have h1 := integral_iUnion_ae (fun i => (hE i).nullMeasurableSet) hd (f := f)
    hfi.integrableOn
  rw [hU, setIntegral_univ, tsum_fintype] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => (volume : Measure unitInterval)) i).symm
  have h2 := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f (E i)
  have hins : Measurable fun p : unitInterval × (Fin k → unitInterval) =>
      (i.insertNth p.1 p.2 : Fin (k + 1) → unitInterval) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => unitInterval) i).symm.measurable
  have hset : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => unitInterval) i).symm) ⁻¹'
      E i = {p : unitInterval × (Fin k → unitInterval) | ∀ j, p.2 j ≤ p.1} := by
    ext p
    change (∀ j, (i.insertNth p.1 p.2 : Fin (k + 1) → unitInterval) j ≤
      (i.insertNth p.1 p.2 : Fin (k + 1) → unitInterval) i) ↔ ∀ j, p.2 j ≤ p.1
    rw [Fin.insertNth_apply_same, Fin.forall_iff_succAbove i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, le_refl, true_and]
  have hS : MeasurableSet {p : unitInterval × (Fin k → unitInterval) | ∀ j, p.2 j ≤ p.1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  rw [hset] at h2
  refine h2.symm.trans ?_
  change ∫ p in {p : unitInterval × (Fin k → unitInterval) | ∀ j, p.2 j ≤ p.1},
    f (i.insertNth p.1 p.2) ∂((volume : Measure unitInterval).prod
      (volume : Measure (Fin k → unitInterval))) = _
  rw [← integral_indicator hS, integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have h3 : (fun u : Fin k → unitInterval => {p : unitInterval × (Fin k → unitInterval) |
        ∀ j, p.2 j ≤ p.1}.indicator (fun p => f (i.insertNth p.1 p.2)) (v, u)) =
        {u : Fin k → unitInterval | ∀ j, u j ≤ v}.indicator fun u => f (i.insertNth v u) := by
      funext u
      by_cases h : ∀ j, u j ≤ v
      · rw [Set.indicator_of_mem (show (v, u) ∈ _ from h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (show (v, u) ∉ _ from h), Set.indicator_of_notMem h]
    have hSv : MeasurableSet {u : Fin k → unitInterval | ∀ j, u j ≤ v} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
    simp only
    rw [h3, integral_indicator hSv]
    exact cube_scale v (g := fun u => f (i.insertNth v u))
      ((hf.comp hins).comp measurable_prodMk_left)
  · exact (Integrable.of_bound (hf.comp hins).aestronglyMeasurable C
      (ae_of_all _ fun p => hC _)).indicator hS

end LastJump

/-! ### The path in unit time -/

section Path

variable {l : ℕ}

/-- The displacements of the lifted walk act on the torus additively. -/
private lemma site_add (x : Site l) (p q : Plane) :
    walkSite (walkSite x p) q = walkSite x (p + q) := by
  simp only [walkSite, Prod.fst_add, Prod.snd_add, Int.cast_add, add_assoc]

/-- The integral of `D` along the path from `x` with jump times `u` and steps `ξ` in unit time,
§9.2 [ss:density:2]. -/
def series_occ {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin k → Fin 4)
    (u : Fin k → unitInterval) : ℝ :=
  ∫ r in (0 : ℝ)..1, D (walkSite x (∑ j, if (u j : ℝ) ≤ r then unitStep (ξ j) else 0))

/-- The integral of `D` along the path up to time `T` is `T` times the integral in unit time. -/
private lemma occ_scale {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin k → Fin 4)
    (u : Fin k → unitInterval) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, D (walkSite x (∑ j, if T * (u j : ℝ) ≤ s then unitStep (ξ j) else 0)) =
      T * series_occ x D ξ u := by
  rcases hT.eq_or_lt with h | h
  · rw [← h, intervalIntegral.integral_same, zero_mul]
  · have h1 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := fun s : ℝ =>
      D (walkSite x (∑ j, if T * (u j : ℝ) ≤ s then unitStep (ξ j) else 0))) T
    rw [mul_zero, mul_one] at h1
    rw [← h1, series_occ]
    simp only [mul_le_mul_iff_right₀ h]

/-- The path is jointly measurable in the jump times and the time. -/
private lemma path_meas {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin k → Fin 4) :
    Measurable fun p : (Fin k → unitInterval) × ℝ =>
      D (walkSite x (∑ j, if (p.1 j : ℝ) ≤ p.2 then unitStep (ξ j) else 0)) := by
  have h : Measurable fun p : (Fin k → unitInterval) × ℝ =>
      ∑ j, if (p.1 j : ℝ) ≤ p.2 then unitStep (ξ j) else 0 :=
    Finset.measurable_fun_sum _ fun j _ =>
      Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const
        measurable_const
  exact (measurable_of_countable fun y : Plane => D (walkSite x y)).comp h

/-- The integral along the path is measurable in the jump times. -/
private lemma occ_meas {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin k → Fin 4) :
    Measurable (series_occ x D ξ) := by
  have h : series_occ x D ξ = fun u => ∫ r, D (walkSite x (∑ j, if (u j : ℝ) ≤ r
      then unitStep (ξ j) else 0)) ∂volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    funext u
    rw [series_occ, intervalIntegral.integral_of_le zero_le_one]
  rw [h]
  exact (path_meas x D ξ).stronglyMeasurable.integral_prod_right'.measurable

/-- The mean of the weight of a path with given steps over the jump times, §9.2 [ss:density:2]. -/
def series_mean {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin k → Fin 4) (T : ℝ) : ℝ :=
  ∫ u : Fin k → unitInterval, Real.exp (T * series_occ x D ξ u)

/-- The sum over the paths from `x` to `y` with `k` jumps of the mean of the weight over the jump
times, §9.2 [ss:density:2]. -/
def series_paths (D : Site l → ℝ) (k : ℕ) (T : ℝ) (x y : Site l) : ℝ :=
  ∑ ξ : Fin k → Fin 4,
    if walkSite x (∑ j, unitStep (ξ j)) = y then series_mean x D ξ T else 0

variable [NeZero l]

/-- A function on the torus is bounded by the sum of its absolute values. -/
private lemma site_bound (D : Site l → ℝ) (z : Site l) : |D z| ≤ ∑ z, |D z| :=
  Finset.single_le_sum (f := fun z => |D z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)

/-- The integral along the path in unit time is bounded. -/
private lemma occ_bound {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin k → Fin 4)
    (u : Fin k → unitInterval) : |series_occ x D ξ u| ≤ ∑ z, |D z| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun r : ℝ => D (walkSite x (∑ j, if (u j : ℝ) ≤ r then unitStep (ξ j) else 0)))
    (C := ∑ z, |D z|) fun r _ => site_bound D _
  simpa [series_occ] using h

/-- The weight of a path is bounded. -/
private lemma weight_bound {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin k → Fin 4)
    (u : Fin k → unitInterval) (T : ℝ) :
    ‖Real.exp (T * series_occ x D ξ u)‖ ≤ Real.exp (|T| * ∑ z, |D z|) := by
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (occ_bound x D ξ u) (abs_nonneg T)

/-- The integral along a path whose last jump is the jump `i` at time `v`: the path before the
last jump is a path with one jump less, §9.2 [ss:density:2]. -/
private lemma occ_last {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin (k + 1) → Fin 4)
    (i : Fin (k + 1)) (v : unitInterval) (u : Fin k → unitInterval) :
    series_occ x D ξ (i.insertNth v fun j => v * u j) =
      v * series_occ x D (fun j => ξ (i.succAbove j)) u +
        (1 - v) * D (walkSite x (∑ j, unitStep (ξ j))) := by
  obtain ⟨w, e⟩ : ∃ w : Fin (k + 1) → unitInterval, w = i.insertNth v fun j => v * u j :=
    ⟨_, rfl⟩
  rw [← e]
  let f : ℝ → ℝ := fun r => D (walkSite x (∑ j, if (w j : ℝ) ≤ r then unitStep (ξ j) else 0))
  have hw : ∀ r : ℝ, (∑ j, if (w j : ℝ) ≤ r then unitStep (ξ j) else 0) =
      (if (v : ℝ) ≤ r then unitStep (ξ i) else 0) +
        ∑ j, if (v : ℝ) * (u j : ℝ) ≤ r then unitStep (ξ (i.succAbove j)) else 0 := by
    intro r
    rw [Fin.sum_univ_succAbove _ i]
    simp only [e, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Set.Icc.coe_mul]
  have hm : Measurable f :=
    (path_meas x D ξ).comp (f := fun r : ℝ => (w, r)) (by fun_prop)
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    (intervalIntegrable_const (c := ∑ z, |D z|)).mono_fun' hm.aestronglyMeasurable
      (ae_of_all _ fun r => site_bound D _)
  have h0 : series_occ x D ξ w = ∫ r in (0 : ℝ)..1, f r := by rw [series_occ]
  rw [h0, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 v) (hi v 1),
    ← occ_scale x D (fun j => ξ (i.succAbove j)) u (unitInterval.nonneg v)]
  refine congrArg₂ (· + ·) (intervalIntegral.integral_congr_ae ?_) ?_
  · filter_upwards [Measure.ae_ne volume (v : ℝ)] with r hr hr'
    rw [Set.uIoc_of_le (unitInterval.nonneg v)] at hr'
    have h1 : ¬ (v : ℝ) ≤ r := not_le.2 (lt_of_le_of_ne hr'.2 hr)
    simp only [f, hw, ite_eq_right h1, zero_add]
  · have h2 : ∫ r in (v : ℝ)..1, f r =
        ∫ _ in (v : ℝ)..1, D (walkSite x (∑ j, unitStep (ξ j))) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le (unitInterval.le_one v)] at hr
      have h3 : ∀ j, (v : ℝ) * (u j : ℝ) ≤ r := fun j =>
        (mul_le_of_le_one_right (unitInterval.nonneg v) (unitInterval.le_one (u j))).trans hr.1
      simp only [f, hw, h3, hr.1, ite_true]
      rw [← Fin.sum_univ_succAbove (fun j => unitStep (ξ j)) i]
    rw [h2, intervalIntegral.integral_const, smul_eq_mul]

/-- The mean of the weight is integrable over bounded time intervals, also with a continuous
factor. -/
private lemma mean_int {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin k → Fin 4) {g : ℝ → ℝ}
    (hg : Continuous g) (T : ℝ) :
    IntervalIntegrable (fun s => g s * series_mean x D ξ s) volume 0 T := by
  have hm : Measurable (series_mean x D ξ) := by
    have h : Measurable fun p : ℝ × (Fin k → unitInterval) =>
        Real.exp (p.1 * series_occ x D ξ p.2) :=
      (measurable_fst.mul ((occ_meas x D ξ).comp measurable_snd)).exp
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Continuous fun s : ℝ => |g s| * Real.exp (|s| * ∑ z, |D z|) := by fun_prop
  refine (hc.intervalIntegrable 0 T).mono_fun' (hg.measurable.mul hm).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  simp only
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun u =>
    weight_bound x D ξ u s)).trans ?_
  rw [probReal_univ, mul_one]

/-- The mean of the weight by the last jump and its time `s`, §9.2 [ss:density:2]. -/
private lemma mean_last {k : ℕ} (x : Site l) (D : Site l → ℝ) (ξ : Fin (k + 1) → Fin 4) (T : ℝ) :
    T ^ (k + 1) * series_mean x D ξ T = ∑ i : Fin (k + 1), ∫ s in (0 : ℝ)..T,
      s ^ k * Real.exp ((T - s) * D (walkSite x (∑ j, unitStep (ξ j)))) *
        series_mean x D (fun j => ξ (i.succAbove j)) s := by
  have h1 := max_split (f := fun u => Real.exp (T * series_occ x D ξ u))
    ((measurable_const.mul (occ_meas x D ξ)).exp) fun u => weight_bound x D ξ u T
  rw [series_mean, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let F : ℝ → ℝ := fun s => s ^ k *
    Real.exp ((T - s) * D (walkSite x (∑ j, unitStep (ξ j)))) *
      series_mean x D (fun j => ξ (i.succAbove j)) s
  have h2 : ∀ v : unitInterval, T ^ k * ((v : ℝ) ^ k * ∫ u : Fin k → unitInterval,
      Real.exp (T * series_occ x D ξ (i.insertNth v fun j => v * u j))) = F (T * v) := by
    intro v
    have h3 : ∀ u : Fin k → unitInterval,
        Real.exp (T * series_occ x D ξ (i.insertNth v fun j => v * u j)) =
          Real.exp ((T - T * v) * D (walkSite x (∑ j, unitStep (ξ j)))) *
            Real.exp (T * v * series_occ x D (fun j => ξ (i.succAbove j)) u) := fun u => by
      rw [occ_last, ← Real.exp_add]
      ring_nf
    simp only [h3, F, series_mean]
    rw [integral_const_mul, mul_pow]
    ring
  rw [pow_succ', mul_assoc, ← integral_const_mul]
  simp only [h2]
  have h4 := unitInterval.measurePreserving_subtypeVal.integral_comp
    (MeasurableEmbedding.subtypeVal measurableSet_Icc) fun v : ℝ => F (T * v)
  rw [h4, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one]

end Path

/-! ### The terms of the expansion on the torus -/

section Terms

variable {l : ℕ} [NeZero l]

/-- The hopping matrix counts the unit steps from `z` to `y`, (2.2) [eq:model]. -/
private lemma hop_entry (z y : Site l) :
    hopping l z y = ∑ e, if walkSite z (unitStep e) = y then (1 : ℂ) else 0 := by
  have h0 : walkSite z (unitStep 0) = z + (1, 0) := by simp [walkSite, unitStep, Prod.ext_iff]
  have h1 : walkSite z (unitStep 1) = z - (1, 0) := by
    simp [walkSite, unitStep, Prod.ext_iff, sub_eq_add_neg]
  have h2 : walkSite z (unitStep 2) = z + (0, 1) := by simp [walkSite, unitStep, Prod.ext_iff]
  have h3 : walkSite z (unitStep 3) = z - (0, 1) := by
    simp [walkSite, unitStep, Prod.ext_iff, sub_eq_add_neg]
  rw [Fin.sum_univ_four, h0, h1, h2, h3, hopping, Matrix.of_apply]
  simp only [eq_comm (a := y)]

/-- The sum over the paths by the last jump and its time. -/
private lemma paths_last (D : Site l → ℝ) (k : ℕ) (T : ℝ) (x y : Site l) :
    T ^ (k + 1) * series_paths D (k + 1) T x y = (k + 1) * ∫ s in (0 : ℝ)..T,
      s ^ k * (∑ z, series_paths D k s x z *
        ∑ e, if walkSite z (unitStep e) = y then (1 : ℝ) else 0) *
          Real.exp ((T - s) * D y) := by
  let Q : (Fin k → Fin 4) → ℝ := fun ξ => ∫ s in (0 : ℝ)..T,
    s ^ k * Real.exp ((T - s) * D y) * series_mean x D ξ s
  let c : Fin 4 → (Fin k → Fin 4) → ℝ := fun e ξ =>
    if walkSite x (unitStep e + ∑ j, unitStep (ξ j)) = y then 1 else 0
  have hL : T ^ (k + 1) * series_paths D (k + 1) T x y =
      ∑ _i : Fin (k + 1), ∑ e, ∑ ξ, c e ξ * Q ξ := by
    have h1 : ∀ ξ : Fin (k + 1) → Fin 4, T ^ (k + 1) *
        (if walkSite x (∑ j, unitStep (ξ j)) = y then series_mean x D ξ T else 0) =
          ∑ i : Fin (k + 1), c (ξ i) (fun j => ξ (i.succAbove j)) *
            Q fun j => ξ (i.succAbove j) := by
      intro ξ
      have h2 : ∀ i : Fin (k + 1), c (ξ i) (fun j => ξ (i.succAbove j)) =
          if walkSite x (∑ j, unitStep (ξ j)) = y then 1 else 0 := fun i => by
        simp only [c]
        rw [← Fin.sum_univ_succAbove (fun j => unitStep (ξ j)) i]
      simp only [h2]
      by_cases h : walkSite x (∑ j, unitStep (ξ j)) = y
      · simp only [h, ite_true, one_mul]
        rw [mean_last, h]
      · simp only [h, ite_false, mul_zero, zero_mul, Finset.sum_const_zero]
    rw [series_paths, Finset.mul_sum, Finset.sum_congr rfl fun ξ _ => h1 ξ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (Fin.insertNthEquiv (fun _ : Fin (k + 1) => Fin 4) i).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ξ _ => ?_
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hR : ∀ s : ℝ, s ^ k * (∑ z, series_paths D k s x z *
      ∑ e, if walkSite z (unitStep e) = y then (1 : ℝ) else 0) * Real.exp ((T - s) * D y) =
        ∑ e, ∑ ξ, c e ξ * (s ^ k * Real.exp ((T - s) * D y) * series_mean x D ξ s) := by
    intro s
    have h1 : ∑ z, series_paths D k s x z *
        ∑ e, (if walkSite z (unitStep e) = y then (1 : ℝ) else 0) =
          ∑ e, ∑ ξ, c e ξ * series_mean x D ξ s := by
      simp only [series_paths, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.sum_eq_single (walkSite x (∑ j, unitStep (ξ j)))
        (fun z _ hz => by rw [ite_eq_right hz.symm, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, site_add, mul_comm,
        add_comm (∑ j, unitStep (ξ j))]
    rw [h1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  have hi : ∀ e ξ, IntervalIntegrable (fun s => c e ξ * (s ^ k * Real.exp ((T - s) * D y) *
      series_mean x D ξ s)) volume 0 T := fun e ξ =>
    (mean_int x D ξ (g := fun s => s ^ k * Real.exp ((T - s) * D y)) (by fun_prop) T).const_mul _
  have hsum : ∀ e ∈ Finset.univ, IntervalIntegrable (fun s => ∑ ξ, c e ξ *
      (s ^ k * Real.exp ((T - s) * D y) * series_mean x D ξ s)) volume 0 T := fun e _ => by
    have h := IntervalIntegrable.sum Finset.univ fun ξ (_ : ξ ∈ Finset.univ) => hi e ξ
    simpa only [Finset.sum_fn] using h
  rw [hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hR]
  rw [intervalIntegral.integral_finsetSum hsum, Nat.cast_succ]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [intervalIntegral.integral_finsetSum fun ξ _ => hi e ξ]
  exact Finset.sum_congr rfl fun ξ _ => (intervalIntegral.integral_const_mul _ _).symm

/-- The term with `k` jumps as a sum over the paths with `k` jumps, §9.2 [ss:density:2]. -/
private lemma dyson_paths (β : ℝ) (D : Site l → ℝ) (k : ℕ) (T : ℝ) (x y : Site l) :
    dysonTerm ((β : ℂ) • hopping l) D k T x y =
      ((β ^ k * (T ^ k / k.factorial) * series_paths D k T x y : ℝ) : ℂ) := by
  induction k generalizing T y with
  | zero =>
    have h : series_paths D 0 T x y = if x = y then Real.exp (T * D x) else 0 := by
      have h0 : walkSite x 0 = x := by simp [walkSite]
      have h1 : ∀ ξ : Fin 0 → Fin 4, series_mean x D ξ T = Real.exp (T * D x) := fun ξ => by
        simp [series_mean, series_occ, h0]
      simp only [series_paths, h1, Finset.univ_eq_empty, Finset.sum_empty, h0]
      simp
    rw [h, dysonTerm, Matrix.diagonal_apply]
    split_ifs <;> simp
  | succ k ih =>
    have h1 : ∀ s : ℝ, (dysonTerm ((β : ℂ) • hopping l) D k s * ((β : ℂ) • hopping l)) x y *
        ((Real.exp ((T - s) * D y) : ℝ) : ℂ) = ((β ^ (k + 1) / k.factorial *
          (s ^ k * (∑ z, series_paths D k s x z *
            ∑ e, if walkSite z (unitStep e) = y then (1 : ℝ) else 0) *
              Real.exp ((T - s) * D y)) : ℝ) : ℂ) := by
      intro s
      have h2 : ∀ z, hopping l z y =
          ((∑ e, if walkSite z (unitStep e) = y then (1 : ℝ) else 0 : ℝ) : ℂ) := fun z => by
        rw [hop_entry, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      rw [Matrix.mul_apply]
      simp only [ih, Matrix.smul_apply, h2, smul_eq_mul]
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
      refine congrArg₂ _ (Finset.sum_congr rfl fun z _ => ?_) rfl
      push_cast
      ring
    rw [dysonTerm, Matrix.of_apply]
    simp only [h1]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    refine congrArg _ ?_
    have h3 := paths_last D k T x y
    have h4 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h5 : ∀ b I : ℝ, b / k.factorial * I =
        b * ((k + 1) * I / (((k + 1) * k.factorial : ℕ) : ℝ)) := fun b I => by
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    rw [mul_assoc, div_mul_eq_mul_div (T ^ (k + 1)), h3, Nat.factorial_succ]
    exact h5 _ _

end Terms

/-! ### The law of the walk -/

section Law

/-- The first `k` coordinates of an infinite product measure have the product law. -/
private lemma first_coords {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (k : ℕ) : MeasurePreserving (fun (ω : ℕ → X) (i : Fin k) => ω i)
      (Measure.infinitePi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  have hm : Measurable fun (ω : ℕ → X) (i : Fin k) => ω i := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let t : ℕ → Set X := fun i => if h : i < k then s ⟨i, h⟩ else Set.univ
  have ht : ∀ i : Fin k, t i = s i := fun i => dite_eq_left i.isLt
  have hp : (fun (ω : ℕ → X) (i : Fin k) => ω i) ⁻¹' Set.univ.pi s =
      (↑(Finset.range k) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h i hi
      rw [ht ⟨i, hi⟩]
      exact h ⟨i, hi⟩ (Set.mem_univ _)
    · intro h i _
      rw [← ht i]
      exact h i i.isLt
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hp, Measure.infinitePi_pi,
    Finset.prod_range]
  · simp only [ht]
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [ht ⟨i, hi'⟩]
    exact hs _

variable {l : ℕ}

/-- The integral along the path of a sample with `k` jumps. -/
private lemma walk_occ (x : Site l) (D : Site l → ℝ) (T : ℝ≥0) (k : ℕ)
    (q : (ℕ → unitInterval) × (ℕ → Fin 4)) :
    ∫ s in (0 : ℝ)..T, D (walkSite x (walkPos T ((k, q) : WalkSample) s)) =
      T * series_occ x D (fun i : Fin k => q.2 i) fun i => q.1 i := by
  rw [← occ_scale x D _ _ T.coe_nonneg]
  simp only [walkPos, Finset.sum_range]

/-- The end point of a sample with `k` jumps. -/
private lemma walk_end (T : ℝ≥0) (k : ℕ) (q : (ℕ → unitInterval) × (ℕ → Fin 4)) :
    walkPos T ((k, q) : WalkSample) T = ∑ j : Fin k, unitStep (q.2 j) := by
  have h : ∀ i, (T : ℝ) * (q.1 i : ℝ) ≤ T := fun i =>
    mul_le_of_le_one_right T.coe_nonneg (unitInterval.le_one (q.1 i))
  simp only [walkPos, h, ite_true, Finset.sum_range]

/-- The samples with `k` jumps that end at `y` are a measurable set. -/
private lemma slice_meas (x y : Site l) (T : ℝ≥0) (k : ℕ) :
    MeasurableSet {w : WalkSample | w.1 = k ∧ walkSite x (walkPos T w T) = y} :=
  (measurable_fst (measurableSet_singleton k)).inter
    (((walk_measurable Space.plane T).1 T)
      (Set.to_countable {z : Plane | walkSite x z = y}).measurableSet)

variable [NeZero l]

/-- The part of the walk with `k` jumps as a sum over the paths with `k` jumps,
§9.2 [ss:density:2]. -/
private lemma walk_slice (β : ℝ) (D : Site l → ℝ) (T : ℝ≥0) (k : ℕ) (x y : Site l) :
    ∫ w in {w : WalkSample | w.1 = k ∧ walkSite x (walkPos T w T) = y},
        β ^ w.1 * Real.exp (∫ s in (0 : ℝ)..T, D (walkSite x (walkPos T w s))) ∂walkLaw T =
      Real.exp (-(4 * T)) * (4 * T) ^ k / k.factorial *
        ((1 / 4) ^ k * (β ^ k * series_paths D k T x y)) := by
  have hstep : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let S : Set WalkSample := {w | w.1 = k ∧ walkSite x (walkPos T w T) = y}
  let F : WalkSample → ℝ := fun w =>
    β ^ w.1 * Real.exp (∫ s in (0 : ℝ)..T, D (walkSite x (walkPos T w s)))
  let μ : Measure ((ℕ → unitInterval) × (ℕ → Fin 4)) :=
    (Measure.infinitePi fun _ => (volume : Measure unitInterval)).prod
      (Measure.infinitePi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))
  let G : (Fin k → unitInterval) × (Fin k → Fin 4) → ℝ := fun p =>
    if walkSite x (∑ j, unitStep (p.2 j)) = y then
      β ^ k * Real.exp (T * series_occ x D p.2 p.1) else 0
  have hS : MeasurableSet S := slice_meas x y T k
  have hsub : (({k} : Set ℕ) ×ˢ (Set.univ : Set ((ℕ → unitInterval) × (ℕ → Fin 4)))) ∩ S = S :=
    Set.inter_eq_right.2 fun w hw => ⟨hw.1, Set.mem_univ _⟩
  have hlaw : (walkLaw T).restrict
      (({k} : Set ℕ) ×ˢ (Set.univ : Set ((ℕ → unitInterval) × (ℕ → Fin 4)))) =
        ENNReal.ofReal (Real.exp (-(4 * T)) * (4 * T) ^ k / k.factorial) •
          μ.map (Prod.mk k) := by
    rw [walkLaw, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
      Measure.prod_smul_left, Measure.dirac_prod, ProbabilityTheory.poissonMeasure_singleton]
    push_cast
    rfl
  have hG : ∀ q, S.indicator F (k, q) = G (fun i => q.1 i, fun i => q.2 i) := by
    intro q
    by_cases h : walkSite x (∑ j : Fin k, unitStep (q.2 j)) = y
    · have hq : ((k, q) : WalkSample) ∈ S := ⟨rfl, by rw [walk_end, h]⟩
      rw [Set.indicator_of_mem hq]
      simp only [F, G, walk_occ, h, ite_true]
    · have hq : ((k, q) : WalkSample) ∉ S := fun hq => h (by rw [← walk_end T k q]; exact hq.2)
      rw [Set.indicator_of_notMem hq]
      simp only [G, h, ite_false]
  have hGm : Measurable G := by
    refine measurable_from_prod_countable_left fun ξ => ?_
    simp only [G]
    exact Measurable.ite (MeasurableSet.const _)
      (measurable_const.mul (measurable_const.mul (occ_meas x D ξ)).exp) measurable_const
  have hGb : ∀ p, ‖G p‖ ≤ |β| ^ k * Real.exp (|(T : ℝ)| * ∑ z, |D z|) := by
    intro p
    simp only [G]
    split_ifs
    · rw [norm_mul, norm_pow, Real.norm_eq_abs β]
      exact mul_le_mul_of_nonneg_left (weight_bound x D p.2 p.1 T) (by positivity)
    · rw [norm_zero]; positivity
  have hmp := (first_coords (volume : Measure unitInterval) k).prod
    (first_coords (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) k)
  have hξ : ∀ ξ : Fin k → Fin 4, (Measure.pi fun _ : Fin k =>
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))).real {ξ} = (1 / 4) ^ k := by
    intro ξ
    rw [Measure.real, Measure.pi_singleton]
    simp [ProbabilityTheory.uniformOn_univ]
  have hint : ∫ q, G (fun i => q.1 i, fun i => q.2 i) ∂μ =
      (1 / 4) ^ k * (β ^ k * series_paths D k T x y) := by
    have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable (f := G)
      hGm.aestronglyMeasurable
    rw [hmp.map_eq] at h1
    refine h1.symm.trans ?_
    rw [integral_prod_symm _ (Integrable.of_bound hGm.aestronglyMeasurable _ (ae_of_all _ hGb)),
      integral_fintype Integrable.of_finite]
    simp only [hξ, smul_eq_mul]
    rw [← Finset.mul_sum, series_paths, Finset.mul_sum (a := β ^ k)]
    refine congrArg _ (Finset.sum_congr rfl fun ξ _ => ?_)
    simp only [G]
    split_ifs
    · rw [integral_const_mul, series_mean, volume_pi]
    · rw [integral_zero, mul_zero]
  change ∫ w in S, F w ∂walkLaw T = _
  rw [← hsub, ← setIntegral_indicator hS, hlaw, integral_smul_measure,
    (measurableEmbedding_prodMk_left k).integral_map, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  simp only [hG]
  rw [hint]

/-- The integrand of the walk representation is integrable for every factor `β`. -/
private lemma walk_int (β : ℝ) (D : Site l → ℝ) (T : ℝ≥0) (x : Site l) :
    Integrable (fun w : WalkSample =>
      β ^ w.1 * Real.exp (∫ s in (0 : ℝ)..T, D (walkSite x (walkPos T w s)))) (walkLaw T) := by
  have hstep : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hm : Measurable fun w : WalkSample =>
      β ^ w.1 * Real.exp (∫ s in (0 : ℝ)..T, D (walkSite x (walkPos T w s))) := by
    refine measurable_from_prod_countable_right fun k => ?_
    simp only [walk_occ]
    have h1 : Measurable fun p : (Fin k → unitInterval) × (Fin k → Fin 4) =>
        series_occ x D p.2 p.1 := measurable_from_prod_countable_left fun ξ => occ_meas x D ξ
    have h2 : Measurable fun q : (ℕ → unitInterval) × (ℕ → Fin 4) =>
        ((fun i => q.1 i, fun i => q.2 i) : (Fin k → unitInterval) × (Fin k → Fin 4)) := by
      fun_prop
    exact measurable_const.mul (measurable_const.mul (h1.comp h2)).exp
  have hp : Integrable (fun n : ℕ => |β| ^ n * Real.exp (|(T : ℝ)| * ∑ z, |D z|))
      (ProbabilityTheory.poissonMeasure (4 * T)) := by
    refine Integrable.mul_const ?_ _
    rw [ProbabilityTheory.integrable_poissonMeasure_iff]
    refine ((Real.summable_pow_div_factorial (((4 * T : ℝ≥0) : ℝ) * |β|)).mul_left
      (Real.exp (-((4 * T : ℝ≥0) : ℝ)))).congr fun n => ?_
    rw [Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  have hw : Integrable (fun w : WalkSample =>
      |β| ^ w.1 * Real.exp (|(T : ℝ)| * ∑ z, |D z|)) (walkLaw T) := by
    unfold walkLaw
    exact hp.comp_fst _
  refine hw.mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs β]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [walk_occ x D T w.1 w.2]
  exact weight_bound x D _ _ T

end Law

/-- The term with `k` jumps is `e^{4T}` times the part of the walk with `k` jumps; the factor
`β = -1` is the lower edge, §9.2 [ss:density:2]. -/
theorem walk_dyson {l : ℕ} [NeZero l] (β : ℝ) (D : Site l → ℝ) (T : ℝ≥0) (k : ℕ) (x y : Site l) :
    dysonTerm ((β : ℂ) • hopping l) D k T x y =
      ((Real.exp (4 * T) * ∫ w in {w : WalkSample | w.1 = k ∧ walkSite x (walkPos T w T) = y},
        β ^ w.1 * Real.exp (∫ s in (0 : ℝ)..T, D (walkSite x (walkPos T w s))) ∂walkLaw T : ℝ) :
          ℂ) := by
  rw [dyson_paths, walk_slice]
  refine congrArg _ ?_
  have h1 : Real.exp (4 * T) * Real.exp (-(4 * T)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (4 * (T : ℝ)) ^ k * (1 / 4) ^ k = (T : ℝ) ^ k := by
    rw [← mul_pow, show 4 * (T : ℝ) * (1 / 4) = T by ring]
  calc β ^ k * ((T : ℝ) ^ k / k.factorial) * series_paths D k T x y
      = 1 * (((4 * (T : ℝ)) ^ k * (1 / 4) ^ k) / k.factorial * (β ^ k * series_paths D k T x y)) :=
        by rw [h2]; ring
    _ = _ := by rw [← h1]; ring

/-- The matrix exponential as an integral over the walk, §9.2 [ss:density:2]. -/
theorem walk_exp {l : ℕ} [NeZero l] (β : ℝ) (D : Site l → ℝ) (T : ℝ≥0) (x y : Site l) :
    NormedSpace.exp ((T : ℂ) • ((β : ℂ) • hopping l + Matrix.diagonal fun z => ((D z : ℝ) : ℂ)))
        x y =
      ((Real.exp (4 * T) * ∫ w in {w : WalkSample | walkSite x (walkPos T w T) = y},
        β ^ w.1 * Real.exp (∫ s in (0 : ℝ)..T, D (walkSite x (walkPos T w s))) ∂walkLaw T : ℝ) :
          ℂ) := by
  have h1 := dyson_hasSum ((β : ℂ) • hopping l) D T.coe_nonneg x y
  have hU : ⋃ k : ℕ, {w : WalkSample | w.1 = k ∧ walkSite x (walkPos T w T) = y} =
      {w : WalkSample | walkSite x (walkPos T w T) = y} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_eq_left']
  have hd : Pairwise (Function.onFun Disjoint fun k : ℕ =>
      {w : WalkSample | w.1 = k ∧ walkSite x (walkPos T w T) = y}) := fun i j hij =>
    Set.disjoint_left.2 fun w hi hj => hij (hi.1.symm.trans hj.1)
  have h2 := hasSum_integral_iUnion (fun k => slice_meas x y T k) hd
    (walk_int β D T x).integrableOn
  rw [hU] at h2
  have h3 := Complex.hasSum_ofReal.2 (h2.mul_left (Real.exp (4 * T)))
  refine h1.unique (h3.congr_fun fun k => ?_)
  exact walk_dyson β D T k x y

end AndersonEdge
