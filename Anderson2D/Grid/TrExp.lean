module

public import Anderson2D.Grid.Space
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# One Gaussian step for the trace exponential and the vector cosh

For Hermitian `A`, `B_i`, the expectation of `Tr exp(A + Σ g_i B_i − ½ Σ B_i²)` over a standard
Gaussian vector `g` is at most `Tr exp A`; in a Euclidean space,
`E cosh(t‖x + Σ g_i b_i‖) ≤ cosh(t‖x‖) e^{t² Σ‖b_i‖²/2}`.

These are one-step Gaussian forms of the supermartingale bounds for `Tr exp` in §5.3.4 [sc-A5-4],
behind the norm bound (5.35) there, and for `Tr exp` and `cosh` in §6.1.2 [sc-A6-4].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

noncomputable section

namespace Anderson2D.Grid

open Filter
open scoped Topology

/-! ### The derivative of the trace exponential -/

section MatrixCalculus
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator RightActions
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real-linear functional `M ↦ Tr(M C)`. -/
noncomputable def trExp_trCLM (C : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ).comp (LinearMap.mulRight ℝ C))

private theorem trExp_trCLM_apply (C M : Matrix n n ℂ) : trExp_trCLM C M = Matrix.trace (M * C) :=
  rfl

private theorem trExp_norm_pow_le (X : Matrix n n ℂ) (k : ℕ) :
    ‖X ^ k‖ ≤ max ‖(1 : Matrix n n ℂ)‖ 1 * ‖X‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (norm_pow_le' X hk).trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

/-- The derivative at `X` of the `k`-th term `Tr(X^k C)/k!` of `Tr(e^X C)`. -/
noncomputable def trExp_dterm (C : Matrix n n ℂ) (k : ℕ) (X : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  ((k.factorial : ℝ)⁻¹) • (trExp_trCLM C).comp
    (∑ i ∈ Finset.range k, X ^ (k.pred - i) •> ContinuousLinearMap.id ℝ (Matrix n n ℂ) <• X ^ i)

private theorem trExp_dterm_apply (C : Matrix n n ℂ) (k : ℕ) (X B : Matrix n n ℂ) :
    trExp_dterm C k X B = ((k.factorial : ℝ)⁻¹ : ℂ) *
      ∑ i ∈ Finset.range k, Matrix.trace (X ^ (k.pred - i) * B * X ^ i * C) := by
  simp [trExp_dterm, trExp_trCLM_apply]

private theorem trExp_hasFDerivAt_term (C : Matrix n n ℂ) (k : ℕ) (X : Matrix n n ℂ) :
    HasFDerivAt (fun Y : Matrix n n ℂ => ((k.factorial : ℝ)⁻¹) • trExp_trCLM C (Y ^ k))
      (trExp_dterm C k X) X := by
  have h := ((trExp_trCLM C).hasFDerivAt.comp X (hasFDerivAt_pow' (𝕜 := ℝ) k)).const_smul
    ((k.factorial : ℝ)⁻¹)
  exact h

private theorem trExp_norm_dterm_le (C : Matrix n n ℂ) (k : ℕ) (X : Matrix n n ℂ) {R : ℝ}
    (hR : ‖X‖ ≤ R) :
    ‖trExp_dterm C k X‖ ≤ ‖trExp_trCLM C‖ * max ‖(1 : Matrix n n ℂ)‖ 1 ^ 2 *
      (k * R ^ k.pred / k.factorial) := by
  set κ := max ‖(1 : Matrix n n ℂ)‖ 1 with hκ
  have hκ1 : 1 ≤ κ := le_max_right _ _
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hpow : ∀ j, ‖X ^ j‖ ≤ κ * R ^ j := fun j =>
    (trExp_norm_pow_le X j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hR j) (by positivity))
  have hterm : ∀ i ∈ Finset.range k,
      ‖X ^ (k.pred - i) •> ContinuousLinearMap.id ℝ (Matrix n n ℂ) <• X ^ i‖ ≤
        κ ^ 2 * R ^ k.pred := by
    intro i hi
    have hik : k.pred - i + i = k.pred := by
      have := Finset.mem_range.1 hi; rw [Nat.pred_eq_sub_one]; omega
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B => ?_
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq]
    simp only [MulOpposite.op_pow, Nat.pred_eq_sub_one, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_pow, MulOpposite.unop_op]
    calc ‖X ^ (k - 1 - i) * B * X ^ i‖ ≤ ‖X ^ (k - 1 - i)‖ * ‖B‖ * ‖X ^ i‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ (κ * R ^ (k - 1 - i)) * ‖B‖ * (κ * R ^ i) := by
          gcongr
          · exact hpow _
          · exact hpow _
      _ = κ ^ 2 * R ^ (k - 1 - i + i) * ‖B‖ := by rw [pow_add]; ring
      _ = κ ^ 2 * R ^ (k - 1) * ‖B‖ := by rw [← Nat.pred_eq_sub_one, hik]
  have hsum : ‖∑ i ∈ Finset.range k,
      X ^ (k.pred - i) •> ContinuousLinearMap.id ℝ (Matrix n n ℂ) <• X ^ i‖ ≤
        k * (κ ^ 2 * R ^ k.pred) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  unfold trExp_dterm
  rw [norm_smul, norm_inv, Real.norm_natCast]
  calc (k.factorial : ℝ)⁻¹ * ‖(trExp_trCLM C).comp
        (∑ i ∈ Finset.range k,
          X ^ (k.pred - i) •> ContinuousLinearMap.id ℝ (Matrix n n ℂ) <• X ^ i)‖
      ≤ (k.factorial : ℝ)⁻¹ * (‖trExp_trCLM C‖ * (k * (κ ^ 2 * R ^ k.pred))) := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    _ = _ := by rw [div_eq_mul_inv]; ring

private theorem trExp_summable_bound (c R : ℝ) :
    Summable (fun k : ℕ => c * (k * R ^ k.pred / k.factorial)) := by
  refine Summable.mul_left c ?_
  rw [← summable_nat_add_iff 1]
  refine (Real.summable_pow_div_factorial R).congr fun k => ?_
  simp only [Nat.pred_eq_sub_one, add_tsub_cancel_right, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp

private theorem trExp_trace_exp_eq_tsum (C Y : Matrix n n ℂ) :
    Matrix.trace (NormedSpace.exp Y * C) =
      ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • trExp_trCLM C (Y ^ k) := by
  rw [← trExp_trCLM_apply, NormedSpace.exp_eq_tsum ℝ]
  rw [(trExp_trCLM C).map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) Y)]
  simp_rw [map_smul]

private theorem trExp_hasFDerivAt (C X : Matrix n n ℂ) :
    HasFDerivAt (fun Y : Matrix n n ℂ => Matrix.trace (NormedSpace.exp Y * C))
      (∑' k, trExp_dterm C k X) X := by
  simp_rw [trExp_trace_exp_eq_tsum C]
  refine hasFDerivAt_tsum_of_isPreconnected
    (trExp_summable_bound (‖trExp_trCLM C‖ * max ‖(1 : Matrix n n ℂ)‖ 1 ^ 2) (‖X‖ + 1))
    Metric.isOpen_ball (convex_ball (0 : Matrix n n ℂ) (‖X‖ + 1)).isPreconnected
    (fun k Y _ => trExp_hasFDerivAt_term C k Y) (fun k Y hY => ?_)
    (Metric.mem_ball_self (by positivity)) ?_ (by simp)
  · exact trExp_norm_dterm_le C k Y (by simpa using (Metric.mem_ball.1 hY).le)
  · refine ((trExp_trCLM C).summable
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (0 : Matrix n n ℂ))).congr fun k => ?_
    simp only [map_smul]

private theorem trExp_summable_dterm (C X : Matrix n n ℂ) :
    Summable (fun k => trExp_dterm C k X) :=
  Summable.of_norm_bounded
    (trExp_summable_bound (‖trExp_trCLM C‖ * max ‖(1 : Matrix n n ℂ)‖ 1 ^ 2) ‖X‖)
    fun k => trExp_norm_dterm_le C k X le_rfl

private theorem trExp_hasSum_dterm_apply (C X B : Matrix n n ℂ) :
    HasSum (fun k => trExp_dterm C k X B) ((∑' k, trExp_dterm C k X) B) := by
  exact (trExp_summable_dterm C X).hasSum.mapL (ContinuousLinearMap.apply ℝ ℂ B)

private theorem trExp_continuous_D_apply (C B : Matrix n n ℂ) :
    Continuous (fun X : Matrix n n ℂ => (∑' k, trExp_dterm C k X) B) := by
  have he : (fun X : Matrix n n ℂ => (∑' k, trExp_dterm C k X) B) =
      fun X => ∑' k, trExp_dterm C k X B := funext fun X =>
    (trExp_hasSum_dterm_apply C X B).tsum_eq.symm
  rw [he]
  refine continuous_iff_continuousAt.2 fun X0 => ?_
  have hc := continuousOn_tsum (u := fun k : ℕ => ‖trExp_trCLM C‖ *
      max ‖(1 : Matrix n n ℂ)‖ 1 ^ 2 * (k * (‖X0‖ + 1) ^ k.pred / k.factorial) * ‖B‖)
    (s := Metric.ball X0 1) (f := fun k X => trExp_dterm C k X B) (fun k => ?_)
    ((trExp_summable_bound _ _).mul_right _) (fun k X hX => ?_)
  · exact hc.continuousAt (Metric.ball_mem_nhds _ one_pos)
  · refine Continuous.continuousOn ?_
    have he : (fun X => trExp_dterm C k X B) = fun X => ((k.factorial : ℝ)⁻¹) •
        trExp_trCLM C (∑ i ∈ Finset.range k, X ^ (k.pred - i) * B * X ^ i) := by
      funext X
      simp [trExp_dterm]
    rw [he]
    have hc : Continuous (fun X : Matrix n n ℂ =>
        ∑ i ∈ Finset.range k, X ^ (k.pred - i) * B * X ^ i) :=
      continuous_finsetSum _ fun i _ =>
        (((continuous_pow (M := Matrix n n ℂ) _).mul continuous_const).mul
          (continuous_pow (M := Matrix n n ℂ) _))
    exact ((trExp_trCLM C).continuous.comp hc).const_smul ((k.factorial : ℝ)⁻¹)
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine trExp_norm_dterm_le C k X ?_
    have := Metric.mem_ball.1 hX
    have h2 := norm_le_norm_add_norm_sub' X X0
    rw [dist_eq_norm] at this
    linarith

/-- The derivative of `Tr(e^Y C)` at `X`. -/
noncomputable def trExp_D (C X : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  ∑' k, trExp_dterm C k X

private theorem trExp_trace_pow_cycle (X B : Matrix n n ℂ) (k i : ℕ) (hi : i < k) :
    Matrix.trace (X ^ (k.pred - i) * B * X ^ i * 1) = Matrix.trace (X ^ k.pred * B) := by
  rw [Matrix.mul_one, Matrix.trace_mul_cycle, ← pow_add]
  congr 3
  rw [Nat.pred_eq_sub_one]; omega

private theorem trExp_hasSum_trace_exp (C X : Matrix n n ℂ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℂ) * Matrix.trace (X ^ k * C))
      (Matrix.trace (NormedSpace.exp X * C)) := by
  rw [trExp_trace_exp_eq_tsum]
  have hs : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • trExp_trCLM C (X ^ k)) := by
    refine ((trExp_trCLM C).summable
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) X)).congr fun k => ?_
    simp only [map_smul]
  convert hs.hasSum using 1
  funext k
  rw [trExp_trCLM_apply, Complex.real_smul]
  push_cast
  ring

private theorem trExp_D_one (X B : Matrix n n ℂ) :
    trExp_D 1 X B = Matrix.trace (NormedSpace.exp X * B) := by
  refine (trExp_hasSum_dterm_apply 1 X B).unique ?_
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, trExp_dterm_apply, Finset.range_zero,
    Finset.sum_empty, mul_zero, sub_zero]
  convert trExp_hasSum_trace_exp B X using 1
  funext k
  rw [Finset.sum_congr rfl fun i hi => trExp_trace_pow_cycle X B (k + 1) i (Finset.mem_range.1 hi)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.pred_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-! #### Scalar divided differences -/

/-- The divided difference of `exp`, with its diagonal value. -/
noncomputable def trExp_Φ (a b : ℝ) : ℝ :=
  if a = b then Real.exp a else (Real.exp a - Real.exp b) / (a - b)

private theorem trExp_hasSum_exp (a : ℝ) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * a ^ k) (Real.exp a) := by
  have h := NormedSpace.expSeries_div_hasSum_exp a
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  funext k
  rw [div_eq_inv_mul]

private theorem trExp_hasSum_Φ (a b : ℝ) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ∑ i ∈ Finset.range k, a ^ (k.pred - i) * b ^ i)
      (trExp_Φ a b) := by
  unfold trExp_Φ
  split_ifs with hab
  · subst hab
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
      mul_zero, sub_zero]
    convert trExp_hasSum_exp a using 1
    funext k
    have hs : ∑ i ∈ Finset.range (k + 1), a ^ ((k + 1).pred - i) * a ^ i =
        ∑ i ∈ Finset.range (k + 1), a ^ k := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      simp only [Nat.pred_succ]
      omega
    rw [hs]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ]
    push_cast
    field_simp
  · have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
    convert ((trExp_hasSum_exp a).sub (trExp_hasSum_exp b)).div_const (a - b) using 1
    funext k
    have hg := (Commute.all b a).geom_sum₂_mul k
    have hs : ∑ i ∈ Finset.range k, a ^ (k.pred - i) * b ^ i = (a ^ k - b ^ k) / (a - b) := by
      rw [eq_div_iff hab']
      have hba : b - a = -(a - b) := by ring
      rw [hba, mul_neg] at hg
      have e : ∑ i ∈ Finset.range k, a ^ (k.pred - i) * b ^ i =
          ∑ i ∈ Finset.range k, b ^ i * a ^ (k - 1 - i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Nat.pred_eq_sub_one]
      rw [e]
      linarith
    rw [hs]
    ring

private theorem trExp_key_ineq {d : ℝ} (hd : 0 ≤ d) :
    2 * (Real.exp d - 1) ≤ d * (Real.exp d + 1) := by
  set h : ℝ → ℝ := fun d => d * (Real.exp d + 1) - 2 * (Real.exp d - 1) with hh
  have hder : ∀ x, HasDerivAt h (x * Real.exp x - Real.exp x + 1) x := by
    intro x
    have := ((hasDerivAt_id' x).mul ((Real.hasDerivAt_exp x).add_const 1)).sub
      (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)
    exact this.congr_deriv (by ring)
  have hmono : Monotone h := by
    refine monotone_of_deriv_nonneg (fun x => (hder x).differentiableAt) fun x => ?_
    rw [(hder x).deriv]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos x
    nlinarith
  have := hmono hd
  simp only [hh, Real.exp_zero] at this
  linarith

private theorem trExp_Φ_lt_le {a b : ℝ} (hab : b < a) :
    (Real.exp a - Real.exp b) / (a - b) ≤ (Real.exp a + Real.exp b) / 2 := by
  have hd : 0 < a - b := sub_pos.2 hab
  have hk := trExp_key_ineq hd.le
  have he : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
  rw [div_le_div_iff₀ hd two_pos, he]
  have hb := Real.exp_pos b
  nlinarith [mul_le_mul_of_nonneg_left hk hb.le]

private theorem trExp_Φ_le (a b : ℝ) : trExp_Φ a b ≤ (Real.exp a + Real.exp b) / 2 := by
  unfold trExp_Φ
  split_ifs with hab
  · subst hab; linarith
  · rcases lt_or_gt_of_ne hab with h | h
    · have := trExp_Φ_lt_le h
      rw [show (Real.exp a - Real.exp b) / (a - b) = (Real.exp b - Real.exp a) / (b - a) by
        rw [← neg_sub (Real.exp b), ← neg_sub b, neg_div_neg_eq]]
      linarith
    · exact trExp_Φ_lt_le h

end MatrixCalculus

/-! ### Spectral formulas -/

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem trExp_pow_eq {X : Matrix n n ℂ} (hX : X.IsHermitian) (j : ℕ) :
    X ^ j = hX.eigenvectorUnitary.val *
      diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ j) * star hX.eigenvectorUnitary.val := by
  set U : Matrix n n ℂ := hX.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.property
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.property
  have hX' : X = U * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  induction j with
  | zero => simp [hUU']
  | succ j ih =>
    rw [pow_succ, ih]
    refine (congrArg (fun Y => U * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ j) *
      star U * Y) hX').trans ?_
    have : U * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ j) * star U *
        (U * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ)) * star U) =
        U * (diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ j) * (star U * U) *
          diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ))) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hUU, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [pow_succ]

/-- The conjugated matrix `U* M U` in the eigenbasis of `X`. -/
noncomputable def trExp_conj {X : Matrix n n ℂ} (hX : X.IsHermitian) (M : Matrix n n ℂ) :
    Matrix n n ℂ :=
  star hX.eigenvectorUnitary.val * M * hX.eigenvectorUnitary.val

private theorem trExp_trace_pow_mul {X : Matrix n n ℂ} (hX : X.IsHermitian) (M : Matrix n n ℂ)
    (a b : ℕ) :
    Matrix.trace (X ^ a * M * X ^ b * M) = ∑ p, ∑ q,
      ((hX.eigenvalues p : ℂ) ^ a * (hX.eigenvalues q : ℂ) ^ b) *
        (trExp_conj hX M p q * trExp_conj hX M q p) := by
  set U : Matrix n n ℂ := hX.eigenvectorUnitary.val with hU
  rw [trExp_pow_eq hX a, trExp_pow_eq hX b]
  have e : U * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ a) * star U * M *
      (U * diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ b) * star U) * M =
      U * (diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ a) * trExp_conj hX M *
        diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ b) * (star U * M)) := by
    simp only [trExp_conj, ← hU, Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  have e2 : diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ a) * trExp_conj hX M *
      diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ b) * (star U * M) * U =
      diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ a) * trExp_conj hX M *
      diagonal (fun p => ((hX.eigenvalues p : ℝ) : ℂ) ^ b) * trExp_conj hX M := by
    simp only [trExp_conj, ← hU, Matrix.mul_assoc]
  rw [e2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private theorem trExp_conj_isHermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : (trExp_conj hX M).IsHermitian := by
  unfold trExp_conj
  rw [Matrix.star_eq_conjTranspose]
  exact isHermitian_conjTranspose_mul_mul _ hM

private theorem trExp_conj_mul_conj {X : Matrix n n ℂ} (hX : X.IsHermitian) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (p q : n) :
    trExp_conj hX M p q * trExp_conj hX M q p = (Complex.normSq (trExp_conj hX M p q) : ℂ) := by
  have h := (trExp_conj_isHermitian hX hM).apply q p
  rw [← h, Complex.star_def, Complex.mul_conj]

private theorem trExp_normSq_conj_symm {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (p q : n) :
    Complex.normSq (trExp_conj hX M q p) = Complex.normSq (trExp_conj hX M p q) := by
  rw [← (trExp_conj_isHermitian hX hM).apply p q, Complex.star_def, Complex.normSq_conj]

private theorem trExp_trace_pow_mul_real {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (a b : ℕ) :
    Matrix.trace (X ^ a * M * X ^ b * M) = ((∑ p, ∑ q, hX.eigenvalues p ^ a *
      hX.eigenvalues q ^ b * Complex.normSq (trExp_conj hX M p q) : ℝ) : ℂ) := by
  rw [trExp_trace_pow_mul hX M a b]
  push_cast
  simp only [trExp_conj_mul_conj hX hM]

private theorem trExp_trace_pow {X : Matrix n n ℂ} (hX : X.IsHermitian) (k : ℕ) :
    Matrix.trace (X ^ k * 1) = ((∑ p, hX.eigenvalues p ^ k : ℝ) : ℂ) := by
  rw [Matrix.mul_one, trExp_pow_eq hX k, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.property, Matrix.one_mul,
    Matrix.trace_diagonal]
  push_cast
  rfl

/-- `Tr e^X = ∑_p e^{λ_p}` for Hermitian `X`. -/
private theorem trExp_trace_exp_eigen {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    Matrix.trace (NormedSpace.exp X) = ((∑ p, Real.exp (hX.eigenvalues p) : ℝ) : ℂ) := by
  have h := trExp_hasSum_trace_exp 1 X
  rw [Matrix.mul_one] at h
  refine h.unique ?_
  have hr : HasSum (fun k : ℕ => ∑ p, (k.factorial : ℝ)⁻¹ * hX.eigenvalues p ^ k)
      (∑ p, Real.exp (hX.eigenvalues p)) := hasSum_sum fun p _ => trExp_hasSum_exp _
  convert Complex.hasSum_ofReal.2 hr using 1
  funext k
  rw [trExp_trace_pow hX k, ← Finset.mul_sum]
  push_cast
  rfl

private theorem trExp_re_trace_exp_nonneg {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    0 ≤ (Matrix.trace (NormedSpace.exp X)).re := by
  rw [trExp_trace_exp_eigen hX, Complex.ofReal_re]
  exact Finset.sum_nonneg fun p _ => (Real.exp_pos _).le

end Spectral

/-! ### The second derivative in one direction -/

section SecondDeriv
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Re D_M(X)[M] ≤ Re Tr(e^X M²)` for Hermitian `X, M`: the divided difference of `exp` is at
most the arithmetic mean. -/
private theorem trExp_D_self_le {X M : Matrix n n ℂ} (hX : X.IsHermitian) (hM : M.IsHermitian) :
    (trExp_D M X M).re ≤ (Matrix.trace (NormedSpace.exp X * M * M)).re := by
  set ev := hX.eigenvalues with hev
  set w : n → n → ℝ := fun p q => Complex.normSq (trExp_conj hX M p q) with hw
  have h1 : HasSum (fun k => trExp_dterm M k X M)
      ((∑ p, ∑ q, w p q * trExp_Φ (ev p) (ev q) : ℝ) : ℂ) := by
    have hr : HasSum (fun k : ℕ => ∑ p, ∑ q, w p q * ((k.factorial : ℝ)⁻¹ *
        ∑ i ∈ Finset.range k, ev p ^ (k.pred - i) * ev q ^ i))
        (∑ p, ∑ q, w p q * trExp_Φ (ev p) (ev q)) :=
      hasSum_sum fun p _ => hasSum_sum fun q _ => (trExp_hasSum_Φ _ _).mul_left _
    convert Complex.hasSum_ofReal.2 hr using 1
    funext k
    rw [trExp_dterm_apply]
    simp_rw [trExp_trace_pow_mul_real hX hM]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [hw]
    ring
  have h2 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℂ) * Matrix.trace (X ^ k * (M * M)))
      ((∑ p, ∑ q, w p q * Real.exp (ev p) : ℝ) : ℂ) := by
    have hr : HasSum (fun k : ℕ => ∑ p, ∑ q, w p q * ((k.factorial : ℝ)⁻¹ * ev p ^ k))
        (∑ p, ∑ q, w p q * Real.exp (ev p)) :=
      hasSum_sum fun p _ => hasSum_sum fun q _ => (trExp_hasSum_exp _).mul_left _
    convert Complex.hasSum_ofReal.2 hr using 1
    funext k
    have e : X ^ k * (M * M) = X ^ k * M * X ^ 0 * M := by simp [Matrix.mul_assoc]
    rw [e, trExp_trace_pow_mul_real hX hM]
    push_cast
    simp only [Finset.mul_sum, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [hw]
    ring
  have hD := (trExp_hasSum_dterm_apply M X M).unique h1
  have hT := (trExp_hasSum_trace_exp (M * M) X).unique h2
  unfold trExp_D
  rw [hD, Matrix.mul_assoc, hT, Complex.ofReal_re, Complex.ofReal_re]
  have hsymm : ∑ p, ∑ q, w p q * Real.exp (ev q) = ∑ p, ∑ q, w p q * Real.exp (ev p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [hw, trExp_normSq_conj_symm hX hM]
  calc ∑ p, ∑ q, w p q * trExp_Φ (ev p) (ev q)
      ≤ ∑ p, ∑ q, w p q * ((Real.exp (ev p) + Real.exp (ev q)) / 2) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        exact mul_le_mul_of_nonneg_left (trExp_Φ_le _ _) (Complex.normSq_nonneg _)
    _ = ((∑ p, ∑ q, w p q * Real.exp (ev p)) + ∑ p, ∑ q, w p q * Real.exp (ev q)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ p, ∑ q, w p q * Real.exp (ev p) := by rw [hsymm]; ring

end SecondDeriv

/-! ### Gaussian integration by parts on the line and interpolation -/

private theorem trExp_integrable_exp_abs (a : ℝ) :
    Integrable (fun g : ℝ => Real.exp (a * |g|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-a))).mono'
    (by fun_prop) (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 g with hg | hg
  · rw [abs_of_nonneg hg]
    linarith [Real.exp_pos (-a * g)]
  · rw [abs_of_nonpos hg]
    have : a * -g = -a * g := by ring
    rw [this]
    linarith [Real.exp_pos (a * g)]

/-- Gaussian integration by parts on the line: `E[g h(g)] = E[h'(g)]`. -/
private theorem trExp_stein {h h' : ℝ → ℝ} (hh : ∀ y, HasDerivAt h (h' y) y)
    (hc : Continuous h') {K a : ℝ} (hb : ∀ y, |h y| ≤ K * Real.exp (a * |y|))
    (hb' : ∀ y, |h' y| ≤ K * Real.exp (a * |y|)) :
    ∫ y, y * h y ∂(gaussianReal 0 1) = ∫ y, h' y ∂(gaussianReal 0 1) := by
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun y => (hh y).continuousAt
  -- integrability against the Gaussian density
  have hden : ∀ f : ℝ → ℝ, Integrable f (gaussianReal 0 1) →
      Integrable (fun y => gaussianPDFReal 0 1 y * f y) := by
    intro f hf
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
    simpa only [toReal_gaussianPDF, smul_eq_mul] using hf
  have hIh : Integrable h (gaussianReal 0 1) :=
    ((trExp_integrable_exp_abs a).const_mul K).mono' hhc.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have hIh' : Integrable h' (gaussianReal 0 1) :=
    ((trExp_integrable_exp_abs a).const_mul K).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb' y)
  have hIyh : Integrable (fun y => y * h y) (gaussianReal 0 1) := by
    refine ((trExp_integrable_exp_abs (a + 1)).const_mul K).mono'
      (continuous_id.mul hhc).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
    calc |y| * |h y| ≤ Real.exp |y| * (K * Real.exp (a * |y|)) :=
          mul_le_mul h1 (hb y) (abs_nonneg _) (Real.exp_pos _).le
      _ = K * Real.exp ((a + 1) * |y|) := by
          rw [add_mul, one_mul, Real.exp_add]; ring
  -- the derivative of the density
  have hφ : ∀ y, HasDerivAt (gaussianPDFReal 0 1) (-y * gaussianPDFReal 0 1 y) y := by
    intro y
    have he : gaussianPDFReal 0 1 =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      funext x
      simp [gaussianPDFReal]
    rw [he]
    refine ((((hasDerivAt_pow 2 y).neg.div_const 2).exp).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_
    simp only [Pi.neg_apply, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℝ) (u := h)
    (v := gaussianPDFReal 0 1) (u' := h') (v' := fun y => -y * gaussianPDFReal 0 1 y)
    (fun y _ => hh y) (fun y _ => hφ y)
    ((hden _ hIyh).neg.congr (ae_of_all _ fun y => by
      simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    ((hden _ hIh').congr (ae_of_all _ fun y => by simp only [Pi.mul_apply]; ring))
    ((hden _ hIh).congr (ae_of_all _ fun y => by simp only [Pi.mul_apply]; ring))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e1 : (∫ y, h y * (-y * gaussianPDFReal 0 1 y)) =
      -∫ y, gaussianPDFReal 0 1 y • (y * h y) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [smul_eq_mul]; ring)
  have e2 : (∫ y, h' y * gaussianPDFReal 0 1 y) = ∫ y, gaussianPDFReal 0 1 y • h' y :=
    integral_congr_ae (ae_of_all _ fun y => by simp only [smul_eq_mul]; ring)
  rw [e1, e2] at hibp
  exact neg_inj.1 hibp

/-- Interpolation in `s` from `0` to `1`: if `∂_s Ψ = g W_a + s W_σ`, `∂_g W_a = s W_{aa}` and
`W_{aa} + W_σ ≤ 0`, with exponential bounds, then `E Ψ(1, g) ≤ Ψ(0, g) = c`. -/
private theorem trExp_interp {Ψ Wa Waa Wσ : ℝ → ℝ → ℝ} {c K a : ℝ}
    (hΨ : ∀ s g, HasDerivAt (fun s => Ψ s g) (g * Wa s g + s * Wσ s g) s)
    (hWa : ∀ s g, HasDerivAt (fun g => Wa s g) (s * Waa s g) g)
    (hle : ∀ s g, Waa s g + Wσ s g ≤ 0)
    (hcΨ : ∀ s, Continuous (Ψ s)) (hcWa : ∀ s, Continuous (Wa s))
    (hcWaa : ∀ s, Continuous (Waa s)) (hcWσ : ∀ s, Continuous (Wσ s))
    (hbd : ∀ s g, |s| ≤ 2 → |Ψ s g| ≤ K * Real.exp (a * |g|) ∧
      |Wa s g| ≤ K * Real.exp (a * |g|) ∧ |Waa s g| ≤ K * Real.exp (a * |g|) ∧
      |Wσ s g| ≤ K * Real.exp (a * |g|))
    (hΨ0 : ∀ g, Ψ 0 g = c) :
    Integrable (Ψ 1) (gaussianReal 0 1) ∧ ∫ g, Ψ 1 g ∂(gaussianReal 0 1) ≤ c := by
  set γ := gaussianReal 0 1 with hγ
  have hE := trExp_integrable_exp_abs a
  have hE1 := trExp_integrable_exp_abs (a + 1)
  have hint : ∀ s, |s| ≤ 2 → Integrable (Ψ s) γ := fun s hs =>
    (hE.const_mul K).mono' (hcΨ s).aestronglyMeasurable
      (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact (hbd s g hs).1)
  have hgexp : ∀ g : ℝ, |g| * Real.exp (a * |g|) ≤ Real.exp ((a + 1) * |g|) := fun g => by
    have h1 : |g| ≤ Real.exp |g| := by linarith [Real.add_one_le_exp |g|]
    have : Real.exp ((a + 1) * |g|) = Real.exp (a * |g|) * Real.exp |g| := by
      rw [← Real.exp_add]; ring_nf
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hderiv : ∀ s0 : ℝ, |s0| ≤ 1 → HasDerivAt (fun s => ∫ g, Ψ s g ∂γ)
      (∫ g, (g * Wa s0 g + s0 * Wσ s0 g) ∂γ) s0 := by
    intro s0 hs0
    have hball : ∀ s ∈ Metric.ball s0 1, |s| ≤ 2 := fun s hs => by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s s0
      linarith
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun g => |K| * Real.exp ((a + 1) * |g|) + 2 * |K| * Real.exp (a * |g|))
      (Metric.ball_mem_nhds s0 one_pos)
      (Eventually.of_forall fun s => (hcΨ s).aestronglyMeasurable) (hint s0 (by linarith))
      (by fun_prop) (ae_of_all _ fun g s hs => ?_) ((hE1.const_mul _).add (hE.const_mul _))
      (ae_of_all _ fun g s _ => hΨ s g)).2
    have hs := hball s hs
    obtain ⟨-, h2, -, h4⟩ := hbd s g hs
    rw [Real.norm_eq_abs]
    calc |g * Wa s g + s * Wσ s g| ≤ |g| * |Wa s g| + |s| * |Wσ s g| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ |g| * (|K| * Real.exp (a * |g|)) + 2 * (|K| * Real.exp (a * |g|)) := by
          gcongr
          · exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
          · exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
      _ ≤ |K| * Real.exp ((a + 1) * |g|) + 2 * |K| * Real.exp (a * |g|) := by
          have := mul_le_mul_of_nonneg_left (hgexp g) (abs_nonneg K)
          nlinarith
  have hneg : ∀ s0 : ℝ, 0 ≤ s0 → s0 ≤ 1 →
      ∫ g, (g * Wa s0 g + s0 * Wσ s0 g) ∂γ ≤ 0 := by
    intro s0 h0 h1
    have hs : |s0| ≤ 2 := by rw [abs_of_nonneg h0]; linarith
    have hWaI : Integrable (fun g => g * Wa s0 g) γ := by
      refine (hE1.const_mul |K|).mono' (by fun_prop) (ae_of_all _ fun g => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |g| * |Wa s0 g| ≤ |g| * (|K| * Real.exp (a * |g|)) := by
            gcongr
            exact (hbd s0 g hs).2.1.trans
              (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
        _ ≤ |K| * Real.exp ((a + 1) * |g|) := by
            have := mul_le_mul_of_nonneg_left (hgexp g) (abs_nonneg K)
            nlinarith
    have hσI : Integrable (fun g => Wσ s0 g) γ :=
      (hE.const_mul K).mono' (hcWσ s0).aestronglyMeasurable
        (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact (hbd s0 g hs).2.2.2)
    have hWaaI : Integrable (fun g => Waa s0 g) γ :=
      (hE.const_mul K).mono' (hcWaa s0).aestronglyMeasurable
        (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact (hbd s0 g hs).2.2.1)
    have hst : ∫ g, g * Wa s0 g ∂γ = ∫ g, s0 * Waa s0 g ∂γ :=
      trExp_stein (hWa s0) (continuous_const.mul (hcWaa s0)) (K := 2 * |K|) (a := a)
        (fun g => ((hbd s0 g hs).2.1).trans (by
          have := Real.exp_pos (a * |g|)
          nlinarith [le_abs_self K, abs_nonneg K]))
        (fun g => by
          rw [abs_mul]
          have h3 := (hbd s0 g hs).2.2.1
          have := Real.exp_pos (a * |g|)
          nlinarith [le_abs_self K, abs_nonneg K, abs_nonneg s0, abs_nonneg (Waa s0 g)])
    rw [integral_add hWaI (hσI.const_mul s0), hst, integral_const_mul, integral_const_mul,
      ← mul_add, ← integral_add hWaaI hσI]
    exact mul_nonpos_of_nonneg_of_nonpos h0 (integral_nonpos fun g => hle s0 g)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
    (f := fun s => ∫ g, Ψ s g ∂γ)
    (fun s hs => (hderiv s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
      ).continuousAt.continuousWithinAt)
    (fun s hs => by
      have hs' := interior_subset hs
      exact (hderiv s (by rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2])).hasDerivWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      exact hneg s hs.1.le hs.2.le)
  have key := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hΨ0, integral_const, probReal_univ, smul_eq_mul, one_mul] at key
  exact ⟨hint 1 (by norm_num), key⟩

/-! ### One Gaussian step for the trace exponential -/

section GaussStep
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem trExp_norm_exp_le (Y : Matrix n n ℂ) :
    ‖NormedSpace.exp Y‖ ≤ max ‖(1 : Matrix n n ℂ)‖ 1 * Real.exp ‖Y‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine tsum_of_norm_bounded ((trExp_hasSum_exp ‖Y‖).mul_left (max ‖(1 : Matrix n n ℂ)‖ 1))
    fun k => ?_
  rw [norm_smul, norm_inv, Real.norm_natCast]
  calc (k.factorial : ℝ)⁻¹ * ‖Y ^ k‖
      ≤ (k.factorial : ℝ)⁻¹ * (max ‖(1 : Matrix n n ℂ)‖ 1 * ‖Y‖ ^ k) := by
        gcongr; exact trExp_norm_pow_le Y k
    _ = _ := by ring

private theorem trExp_norm_D_le (C Y : Matrix n n ℂ) :
    ‖trExp_D C Y‖ ≤ ‖trExp_trCLM C‖ * max ‖(1 : Matrix n n ℂ)‖ 1 ^ 2 * Real.exp ‖Y‖ := by
  have hs : HasSum (fun k : ℕ => (k : ℝ) * ‖Y‖ ^ k.pred / k.factorial) (Real.exp ‖Y‖) := by
    have h := trExp_hasSum_Φ ‖Y‖ ‖Y‖
    simp only [trExp_Φ, ite_true] at h
    convert h using 1
    funext k
    rw [Finset.sum_congr rfl fun i hi => (show ‖Y‖ ^ (k.pred - i) * ‖Y‖ ^ i = ‖Y‖ ^ k.pred by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; rw [Nat.pred_eq_sub_one]; omega)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  exact tsum_of_norm_bounded (hs.mul_left _) fun k => trExp_norm_dterm_le C k Y le_rfl

omit [DecidableEq n] in
private theorem trExp_continuous_trace : Continuous (fun M : Matrix n n ℂ => Matrix.trace M) :=
  continuous_id.matrix_trace

private theorem trExp_abs_re_trace_le (C Y : Matrix n n ℂ) :
    |(Matrix.trace (NormedSpace.exp Y * C)).re| ≤
      ‖trExp_trCLM C‖ * max ‖(1 : Matrix n n ℂ)‖ 1 * Real.exp ‖Y‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← trExp_trCLM_apply, mul_assoc]
  exact ((trExp_trCLM C).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (trExp_norm_exp_le Y) (norm_nonneg _))

/-- One Gaussian step with one direction: `E Tr exp(X + gB − B²/2) ≤ Tr e^X`. -/
private theorem trExp_gauss_step_one {X B : Matrix n n ℂ} (hX : X.IsHermitian)
    (hB : B.IsHermitian) :
    Integrable (fun g : ℝ =>
        (Matrix.trace (NormedSpace.exp (X + g • B + (-(1 / 2 : ℝ)) • (B * B)))).re)
        (gaussianReal 0 1) ∧
      ∫ g, (Matrix.trace (NormedSpace.exp (X + g • B + (-(1 / 2 : ℝ)) • (B * B)))).re
        ∂(gaussianReal 0 1) ≤ (Matrix.trace (NormedSpace.exp X)).re := by
  set S := B * B with hS
  have hSh : S.IsHermitian := by
    rw [hS]; nth_rewrite 2 [← hB.eq]; exact isHermitian_mul_conjTranspose_self B
  set Y : ℝ → ℝ → Matrix n n ℂ := fun s g => X + (s * g) • B + (-(s ^ 2 / 2)) • S with hY
  have hYh : ∀ s g, (Y s g).IsHermitian := fun s g =>
    (hX.add (hB.smul (IsSelfAdjoint.all _))).add (hSh.smul (IsSelfAdjoint.all _))
  have hYc : ∀ s, Continuous (Y s) := fun s => by
    simp only [hY]; fun_prop
  set κ := max ‖(1 : Matrix n n ℂ)‖ 1 with hκ
  have hκ1 : 1 ≤ κ := le_max_right _ _
  set T := ‖trExp_trCLM (1 : Matrix n n ℂ)‖ + ‖trExp_trCLM B‖ + ‖trExp_trCLM S‖ +
    ‖trExp_trCLM B‖ * ‖B‖ with hT
  have hT0 : 0 ≤ T := by positivity
  set K := T * κ ^ 2 * Real.exp (‖X‖ + 2 * ‖S‖) with hK
  have hnY : ∀ s g, |s| ≤ 2 → Real.exp ‖Y s g‖ ≤
      Real.exp (‖X‖ + 2 * ‖S‖) * Real.exp (2 * ‖B‖ * |g|) := by
    intro s g hs
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : ‖Y s g‖ ≤ ‖X‖ + |s * g| * ‖B‖ + |s ^ 2 / 2| * ‖S‖ := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
      · rw [norm_smul, Real.norm_eq_abs]
      · rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have h2 : |s * g| ≤ 2 * |g| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    have h3 : |s ^ 2 / 2| ≤ 2 := by
      rw [abs_div, abs_pow, abs_two]
      have : |s| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
      linarith
    have := mul_le_mul_of_nonneg_right h2 (norm_nonneg B)
    have := mul_le_mul_of_nonneg_right h3 (norm_nonneg S)
    nlinarith [norm_nonneg B, abs_nonneg g]
  have hmono : ∀ s g (c : ℝ), 0 ≤ c → c ≤ T → |s| ≤ 2 →
      c * κ ^ 2 * Real.exp ‖Y s g‖ ≤ K * Real.exp (2 * ‖B‖ * |g|) := by
    intro s g c hc hcT hs
    have := hnY s g hs
    calc c * κ ^ 2 * Real.exp ‖Y s g‖ ≤ T * κ ^ 2 * Real.exp ‖Y s g‖ := by gcongr
      _ ≤ T * κ ^ 2 * (Real.exp (‖X‖ + 2 * ‖S‖) * Real.exp (2 * ‖B‖ * |g|)) := by gcongr
      _ = K * Real.exp (2 * ‖B‖ * |g|) := by rw [hK]; ring
  have hκκ : κ ≤ κ ^ 2 := by nlinarith
  have htr : ∀ s g (C : Matrix n n ℂ), ‖trExp_trCLM C‖ ≤ T → |s| ≤ 2 →
      |(Matrix.trace (NormedSpace.exp (Y s g) * C)).re| ≤ K * Real.exp (2 * ‖B‖ * |g|) := by
    intro s g C hC hs
    refine (trExp_abs_re_trace_le C (Y s g)).trans ?_
    refine le_trans ?_ (hmono s g _ (norm_nonneg _) hC hs)
    gcongr
  have hΨd : ∀ s g, HasDerivAt (fun s => (Matrix.trace (NormedSpace.exp (Y s g))).re)
      (g * (Matrix.trace (NormedSpace.exp (Y s g) * B)).re +
        s * -(Matrix.trace (NormedSpace.exp (Y s g) * S)).re) s := by
    intro s g
    have hc : HasDerivAt (fun s => Y s g) (g • B + (-s) • S) s := by
      have h1 := ((hasDerivAt_id' s).mul_const g).smul_const B
      have h2 := (((hasDerivAt_pow 2 s).div_const 2).neg).smul_const S
      have h3 := (h1.const_add X).add h2
      refine h3.congr_deriv ?_
      simp only [one_mul]
      congr 2
      push_cast
      ring
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((trExp_hasFDerivAt 1 (Y s g)).comp_hasDerivAt s hc)
    simp only [Matrix.mul_one] at h
    refine h.congr_deriv ?_
    simp only [Function.comp_def] at *
    rw [show (∑' k, trExp_dterm 1 k (Y s g)) = trExp_D 1 (Y s g) from rfl, trExp_D_one]
    simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
  have hWad : ∀ s g, HasDerivAt (fun g => (Matrix.trace (NormedSpace.exp (Y s g) * B)).re)
      (s * (trExp_D B (Y s g) B).re) g := by
    intro s g
    have hc : HasDerivAt (fun g => Y s g) (s • B) g := by
      have h1 := ((hasDerivAt_id' g).const_mul s).smul_const B
      have h3 := (h1.const_add X).add_const ((-(s ^ 2 / 2)) • S)
      refine h3.congr_deriv ?_
      simp
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt g
      ((trExp_hasFDerivAt B (Y s g)).comp_hasDerivAt g hc)
    refine h.congr_deriv ?_
    rw [show (∑' k, trExp_dterm B k (Y s g)) = trExp_D B (Y s g) from rfl, map_smul]
    simp
  have hled : ∀ s g, (trExp_D B (Y s g) B).re +
      -(Matrix.trace (NormedSpace.exp (Y s g) * S)).re ≤ 0 := by
    intro s g
    have := trExp_D_self_le (hYh s g) hB
    simp only [Matrix.mul_assoc] at this
    rw [hS]
    linarith
  have hbdd : ∀ s g, |s| ≤ 2 →
      |(Matrix.trace (NormedSpace.exp (Y s g))).re| ≤ K * Real.exp (2 * ‖B‖ * |g|) ∧
      |(Matrix.trace (NormedSpace.exp (Y s g) * B)).re| ≤ K * Real.exp (2 * ‖B‖ * |g|) ∧
      |(trExp_D B (Y s g) B).re| ≤ K * Real.exp (2 * ‖B‖ * |g|) ∧
      |-(Matrix.trace (NormedSpace.exp (Y s g) * S)).re| ≤ K * Real.exp (2 * ‖B‖ * |g|) := by
    intro s g hs
    have n1 := norm_nonneg (trExp_trCLM (1 : Matrix n n ℂ))
    have n2 := norm_nonneg (trExp_trCLM B)
    have n3 := norm_nonneg (trExp_trCLM S)
    have n4 := mul_nonneg n2 (norm_nonneg B)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := htr s g 1 (by rw [hT]; linarith) hs
      simpa using this
    · exact htr s g B (by rw [hT]; linarith) hs
    · refine (Complex.abs_re_le_norm _).trans ?_
      refine ((trExp_D B (Y s g)).le_opNorm B).trans ?_
      refine le_trans ?_ (hmono s g (‖trExp_trCLM B‖ * ‖B‖) n4 (by rw [hT]; linarith) hs)
      have := trExp_norm_D_le B (Y s g)
      calc ‖trExp_D B (Y s g)‖ * ‖B‖
          ≤ ‖trExp_trCLM B‖ * κ ^ 2 * Real.exp ‖Y s g‖ * ‖B‖ := by gcongr
        _ = ‖trExp_trCLM B‖ * ‖B‖ * κ ^ 2 * Real.exp ‖Y s g‖ := by ring
    · rw [abs_neg]
      exact htr s g S (by rw [hT]; linarith) hs
  have hc1 : ∀ s, Continuous (fun g => (Matrix.trace (NormedSpace.exp (Y s g))).re) := fun s =>
    Complex.continuous_re.comp (trExp_continuous_trace.comp
      (NormedSpace.exp_continuous.comp (hYc s)))
  have hc2 : ∀ s, Continuous (fun g => (Matrix.trace (NormedSpace.exp (Y s g) * B)).re) :=
    fun s => Complex.continuous_re.comp (trExp_continuous_trace.comp
      ((NormedSpace.exp_continuous.comp (hYc s)).mul continuous_const))
  have hc3 : ∀ s, Continuous (fun g => (trExp_D B (Y s g) B).re) := fun s =>
    Complex.continuous_re.comp ((trExp_continuous_D_apply B B).comp (hYc s))
  have hc4 : ∀ s, Continuous (fun g => -(Matrix.trace (NormedSpace.exp (Y s g) * S)).re) :=
    fun s => (Complex.continuous_re.comp (trExp_continuous_trace.comp
      ((NormedSpace.exp_continuous.comp (hYc s)).mul continuous_const))).neg
  have h0 : ∀ g, (Matrix.trace (NormedSpace.exp (Y 0 g))).re =
      (Matrix.trace (NormedSpace.exp X)).re := fun g => by simp [hY]
  obtain ⟨hI, hle⟩ := trExp_interp hΨd hWad hled hc1 hc2 hc3 hc4 hbdd h0
  refine ⟨?_, ?_⟩
  · convert hI using 3 with g
    simp [hY]
  · convert hle using 4 with g
    simp [hY]

end GaussStep

/-! ### Independent steps, one coordinate at a time -/

section Product

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V]

/-- Independent Gaussian steps, one coordinate at a time (finite index `Fin d`). -/
private theorem trExp_pi_lintegral_le_fin (H : V → Prop) (F : V → ℝ) (hF : Continuous F) :
    ∀ (d : ℕ) (b c : Fin d → V) (κ : Fin d → ℝ), (∀ i, 0 ≤ κ i) →
      (∀ i x, H x → ∀ g : ℝ, H (x + g • b i + c i)) →
      (∀ i x, H x → ∫⁻ g, ENNReal.ofReal (F (x + g • b i + c i)) ∂(gaussianReal 0 1) ≤
        ENNReal.ofReal (κ i * F x)) →
      ∀ x, H x → ∫⁻ g, ENNReal.ofReal (F (x + ∑ i, (g i • b i + c i)))
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) ≤ ENNReal.ofReal ((∏ i, κ i) * F x) := by
  intro d
  induction d with
  | zero =>
    intro b c κ _ _ _ x _
    simp
  | succ d ih =>
    intro b c κ hκ hH hstep x hx
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussianReal 0 1) 0
    rw [← (hmp.symm _).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have e : ∀ p : ℝ × (Fin d → ℝ),
        F (x + ∑ i, ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p i •
          b i + c i)) =
        F ((x + p.1 • b 0 + c 0) + ∑ i : Fin d, (p.2 i • b i.succ + c i.succ)) := by
      intro p
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
      abel
    simp_rw [e]
    have hmeas : Measurable fun p : ℝ × (Fin d → ℝ) =>
        ENNReal.ofReal (F ((x + p.1 • b 0 + c 0) + ∑ i : Fin d, (p.2 i • b i.succ + c i.succ))) :=
      ENNReal.measurable_ofReal.comp (hF.comp (by fun_prop)).measurable
    rw [lintegral_prod _ hmeas.aemeasurable]
    have hP : 0 ≤ ∏ i : Fin d, κ i.succ := Finset.prod_nonneg fun i _ => hκ _
    calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (F ((x + (y, z).1 • b 0 + c 0) +
          ∑ i : Fin d, ((y, z).2 i • b i.succ + c i.succ)))
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) ∂(gaussianReal 0 1)
        ≤ ∫⁻ y, ENNReal.ofReal (∏ i : Fin d, κ i.succ) *
            ENNReal.ofReal (F (x + y • b 0 + c 0)) ∂(gaussianReal 0 1) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul hP]
          exact ih (fun i => b i.succ) (fun i => c i.succ) (fun i => κ i.succ) (fun i => hκ _)
            (fun i x hx => hH _ x hx) (fun i x hx => hstep _ x hx) _ (hH 0 x hx y)
      _ = ENNReal.ofReal (∏ i : Fin d, κ i.succ) *
            ∫⁻ y, ENNReal.ofReal (F (x + y • b 0 + c 0)) ∂(gaussianReal 0 1) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (hF.comp (by fun_prop)).measurable)
      _ ≤ ENNReal.ofReal (∏ i : Fin d, κ i.succ) * ENNReal.ofReal (κ 0 * F x) := by
          gcongr
          exact hstep 0 x hx
      _ = ENNReal.ofReal ((∏ i, κ i) * F x) := by
          rw [← ENNReal.ofReal_mul hP, Fin.prod_univ_succ]
          ring_nf

/-- Independent Gaussian steps, one coordinate at a time (any finite index). -/
private theorem trExp_pi_lintegral_le {ι : Type*} [Fintype ι] (H : V → Prop) (F : V → ℝ)
    (hF : Continuous F) (b c : ι → V) (κ : ι → ℝ) (hκ : ∀ i, 0 ≤ κ i)
    (hH : ∀ i x, H x → ∀ g : ℝ, H (x + g • b i + c i))
    (hstep : ∀ i x, H x → ∫⁻ g, ENNReal.ofReal (F (x + g • b i + c i)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (κ i * F x)) (x : V) (hx : H x) :
    ∫⁻ g, ENNReal.ofReal (F (x + ∑ i, (g i • b i + c i)))
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ ENNReal.ofReal ((∏ i, κ i) * F x) := by
  set e := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e.symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hfin := trExp_pi_lintegral_le_fin H F hF (Fintype.card ι) (fun k => b (e.symm k))
    (fun k => c (e.symm k)) (fun k => κ (e.symm k)) (fun k => hκ _) (fun k => hH _)
    (fun k => hstep _) x hx
  have hprod : ∏ k, κ (e.symm k) = ∏ i, κ i := e.symm.prod_comp κ
  rw [hprod] at hfin
  refine le_of_eq_of_le ?_ hfin
  refine lintegral_congr fun h => ?_
  congr 3
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

end Product

/-- From a lower-integral bound to integrability and a bound on the integral. -/
private theorem trExp_integral_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (h0 : ∀ a, 0 ≤ f a) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ ∫ a, f a ∂μ ≤ C := by
  have hfin : ∫⁻ a, ENNReal.ofReal (f a) ∂μ < ⊤ := h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hf, ?_⟩, ?_⟩
  · unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun a => ?_)) hfin
    rw [Real.eNorm_eq_ofReal (h0 a)]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf]
    exact (ENNReal.toReal_le_of_le_ofReal hC h)

/-- From integrability and a bound on the integral to a lower-integral bound. -/
private theorem trExp_lintegral_le_of_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) {C : ℝ} (hI : Integrable f μ) (h : ∫ a, f a ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal C := by
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h0)]
  exact ENNReal.ofReal_le_ofReal h

section TrExpStep
set_option backward.isDefEq.respectTransparency false
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem trExp_continuous_re_trace_exp :
    Continuous (fun X : Matrix n n ℂ => (Matrix.trace (NormedSpace.exp X)).re) := by
  open scoped Matrix.Norms.Operator in
  exact Complex.continuous_re.comp (trExp_continuous_trace.comp NormedSpace.exp_continuous)

/-- `E Tr exp(Y + ∑_c g_c B_c − ∑_c B_c²/2) ≤ Tr e^Y` for Hermitian `Y, B_c`, any finite index,
in lower-integral form. -/
private theorem trExp_step_lintegral {ι : Type*} [Fintype ι] {Y : Matrix n n ℂ}
    (hY : Y.IsHermitian) (B : ι → Matrix n n ℂ) (hB : ∀ i, (B i).IsHermitian) :
    ∫⁻ g, ENNReal.ofReal ((Matrix.trace (NormedSpace.exp
        (Y + ∑ i, (g i • B i + (-(1 / 2 : ℝ)) • (B i * B i))))).re)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ENNReal.ofReal (Matrix.trace (NormedSpace.exp Y)).re := by
  have h := trExp_pi_lintegral_le (fun X : Matrix n n ℂ => X.IsHermitian)
    (fun X => (Matrix.trace (NormedSpace.exp X)).re) trExp_continuous_re_trace_exp B
    (fun i => (-(1 / 2 : ℝ)) • (B i * B i)) (fun _ => 1) (fun _ => zero_le_one)
    (fun i X hX g => ?_) (fun i X hX => ?_) Y hY
  · simpa using h
  · have hBB : (B i * B i).IsHermitian := by
      nth_rewrite 2 [← (hB i).eq]; exact isHermitian_mul_conjTranspose_self _
    exact (hX.add ((hB i).smul (IsSelfAdjoint.all _))).add (hBB.smul (IsSelfAdjoint.all _))
  · obtain ⟨hI, hle⟩ := trExp_gauss_step_one hX (hB i)
    have hBB : (B i * B i).IsHermitian := by
      nth_rewrite 2 [← (hB i).eq]; exact isHermitian_mul_conjTranspose_self _
    rw [one_mul]
    exact trExp_lintegral_le_of_integral (fun g => trExp_re_trace_exp_nonneg
      ((hX.add ((hB i).smul (IsSelfAdjoint.all _))).add (hBB.smul (IsSelfAdjoint.all _))))
      hI hle

omit [DecidableEq n] in
private theorem trExp_step_isHermitian {ι : Type*} [Fintype ι] {Y : Matrix n n ℂ}
    (hY : Y.IsHermitian) (B : ι → Matrix n n ℂ) (hB : ∀ i, (B i).IsHermitian) (g : ι → ℝ) :
    (Y + ∑ i, (g i • B i + (-(1 / 2 : ℝ)) • (B i * B i))).IsHermitian := by
  refine hY.add ?_
  refine Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) isHermitian_zero fun i _ => ?_
  have hBB : (B i * B i).IsHermitian := by
    nth_rewrite 2 [← (hB i).eq]; exact isHermitian_mul_conjTranspose_self _
  exact ((hB i).smul (IsSelfAdjoint.all _)).add (hBB.smul (IsSelfAdjoint.all _))

end TrExpStep

/-- One Gaussian step does not increase the expected trace exponential. -/
theorem gauss_trExp_step {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ} (A : Matrix n n ℂ)
    (B : Fin d → Matrix n n ℂ) (hA : A.IsHermitian) (hB : ∀ i, (B i).IsHermitian) :
    Integrable (fun g : Fin d → ℝ => (Matrix.trace (NormedSpace.exp
        (A + (∑ i, (g i : ℂ) • B i) - (1 / 2 : ℂ) • ∑ i, B i * B i))).re)
        (Measure.pi fun _ : Fin d => gaussianReal 0 1) ∧
    ∫ g, (Matrix.trace (NormedSpace.exp
        (A + (∑ i, (g i : ℂ) • B i) - (1 / 2 : ℂ) • ∑ i, B i * B i))).re
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) ≤
      (Matrix.trace (NormedSpace.exp A)).re := by
  have hrw : ∀ g : Fin d → ℝ, A + (∑ i, (g i : ℂ) • B i) - (1 / 2 : ℂ) • ∑ i, B i * B i =
      A + ∑ i, (g i • B i + (-(1 / 2 : ℝ)) • (B i * B i)) := by
    intro g
    rw [Finset.sum_add_distrib, Finset.smul_sum, ← add_assoc, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 2
    funext i
    rw [neg_smul, ← Complex.coe_smul]
    norm_num
  simp_rw [hrw]
  refine trExp_integral_le_of_lintegral ?_ (fun g => trExp_re_trace_exp_nonneg
    (trExp_step_isHermitian hA B hB g)) (trExp_re_trace_exp_nonneg hA)
    (trExp_step_lintegral hA B hB)
  exact (trExp_continuous_re_trace_exp.comp (by fun_prop)).aestronglyMeasurable

/-! ### Power series in `r = ‖z‖²` for `cosh (t ‖z‖)` -/

/-- The power series `∑ a_k r^k`. -/
noncomputable def trExp_ps (a : ℕ → ℝ) (r : ℝ) : ℝ := ∑' k, a k * r ^ k

/-- The coefficients of the derivative of `∑ a_k r^k`. -/
def trExp_dc (a : ℕ → ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) * a (k + 1)

private theorem trExp_dc_bound {a : ℕ → ℝ} {M T : ℝ}
    (ha : ∀ k, |a k| ≤ M * T ^ k / k.factorial) (k : ℕ) :
    |trExp_dc a k| ≤ (M * T) * T ^ k / k.factorial := by
  unfold trExp_dc
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h := ha (k + 1)
  rw [Nat.factorial_succ, pow_succ] at h
  push_cast at h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hf]
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

private theorem trExp_ps_summable {a : ℕ → ℝ} {M T : ℝ}
    (ha : ∀ k, |a k| ≤ M * T ^ k / k.factorial) (r : ℝ) :
    Summable (fun k => a k * r ^ k) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (T * |r|)).mul_left M)
    fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  have := ha k
  have hT : 0 ≤ M * T ^ k / k.factorial := (abs_nonneg _).trans this
  calc |a k| * |r| ^ k ≤ M * T ^ k / k.factorial * |r| ^ k := by gcongr
    _ = M * (T ^ k * |r| ^ k / k.factorial) := by ring

private theorem trExp_ps_hasDerivAt {a : ℕ → ℝ} {M T : ℝ} (hT : 0 ≤ T)
    (ha : ∀ k, |a k| ≤ M * T ^ k / k.factorial) (r : ℝ) :
    HasDerivAt (trExp_ps a) (trExp_ps (trExp_dc a) r) r := by
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (ha 0); simpa using this
  set R := |r| + 1 with hR
  have hu : Summable (fun k : ℕ => M * T ^ k * (k * R ^ (k - 1)) / k.factorial) := by
    rw [← summable_nat_add_iff 1]
    refine ((Real.summable_pow_div_factorial (T * R)).mul_left (M * T)).congr fun k => ?_
    simp only [Nat.factorial_succ, add_tsub_cancel_right]
    push_cast
    field_simp
    rw [mul_pow, pow_succ]
    ring
  have hder := hasDerivAt_tsum_of_isPreconnected (g := fun k r => a k * r ^ k)
    (g' := fun k r => a k * ((k : ℝ) * r ^ (k - 1))) hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun k y _ => (hasDerivAt_pow k y).const_mul (a k))
    (fun k y hy => ?_) (Metric.mem_ball_self (by positivity)) (trExp_ps_summable ha 0)
    (show r ∈ Metric.ball (0 : ℝ) R by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
  · have hs : Summable (fun k : ℕ => a k * ((k : ℝ) * r ^ (k - 1))) := by
      refine Summable.of_norm_bounded hu fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      have h1 : |r| ≤ R := by linarith
      calc |a k| * (k * |r| ^ (k - 1)) ≤ M * T ^ k / k.factorial * (k * R ^ (k - 1)) := by
            gcongr; exact ha k
        _ = _ := by ring
    unfold trExp_ps
    refine hder.congr_deriv ?_
    rw [hs.tsum_eq_zero_add]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
      add_tsub_cancel_right, trExp_dc]
    refine tsum_congr fun k => ?_
    ring
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |y| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy; linarith
    calc |a k| * (k * |y| ^ (k - 1)) ≤ M * T ^ k / k.factorial * (k * R ^ (k - 1)) := by
          gcongr; exact ha k
      _ = _ := by ring

/-- The coefficients `t^{2k}/(2k)!` of `cosh (t √r)`. -/
noncomputable def trExp_cc (t : ℝ) (k : ℕ) : ℝ := t ^ (2 * k) / (2 * k).factorial

private theorem trExp_cc_bound (t : ℝ) (k : ℕ) :
    |trExp_cc t k| ≤ 1 * (t ^ 2) ^ k / k.factorial := by
  unfold trExp_cc
  have h0 : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
  rw [abs_of_nonneg (div_nonneg h0 (by positivity)), one_mul, ← pow_mul]
  refine div_le_div_of_nonneg_left h0 (by exact_mod_cast Nat.factorial_pos k) ?_
  exact_mod_cast Nat.factorial_le (by omega)

private theorem trExp_cc_nonneg (t : ℝ) (k : ℕ) : 0 ≤ trExp_cc t k := by
  unfold trExp_cc; rw [pow_mul]; positivity

private theorem trExp_ps_cc_sq (t ρ : ℝ) : trExp_ps (trExp_cc t) (ρ ^ 2) = Real.cosh (t * ρ) := by
  unfold trExp_ps
  refine HasSum.tsum_eq ?_
  convert Real.hasSum_cosh (t * ρ) using 1
  funext k
  unfold trExp_cc; rw [mul_pow, ← pow_mul]; ring

private theorem trExp_cc_dc (t : ℝ) (k : ℕ) :
    trExp_dc (trExp_cc t) k = t ^ 2 * trExp_cc t k / (2 * (2 * k + 1)) := by
  unfold trExp_dc trExp_cc
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem trExp_ps_nonneg {a : ℕ → ℝ} (h0 : ∀ k, 0 ≤ a k) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ trExp_ps a r :=
  tsum_nonneg fun k => mul_nonneg (h0 k) (pow_nonneg hr k)

private theorem trExp_ps_le {a a' : ℕ → ℝ} {M T M' T' c r : ℝ}
    (ha : ∀ k, |a k| ≤ M * T ^ k / k.factorial) (ha' : ∀ k, |a' k| ≤ M' * T' ^ k / k.factorial)
    (hle : ∀ k, a' k ≤ c * a k) (hr : 0 ≤ r) : trExp_ps a' r ≤ c * trExp_ps a r := by
  unfold trExp_ps
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (trExp_ps_summable ha' r)
    ((trExp_ps_summable ha r).mul_left c)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle k) (pow_nonneg hr k)

private theorem trExp_ps_identity (t r : ℝ) :
    2 * trExp_ps (trExp_dc (trExp_cc t)) r +
      4 * r * trExp_ps (trExp_dc (trExp_dc (trExp_cc t))) r = t ^ 2 * trExp_ps (trExp_cc t) r := by
  have hb0 := trExp_cc_bound t
  have hb1 := trExp_dc_bound hb0
  have hb2 := trExp_dc_bound hb1
  have h1 := (trExp_ps_summable hb1 r).hasSum
  have h2 := ((trExp_ps_summable hb2 r).hasSum).mul_left r
  have h2' : HasSum (fun k : ℕ => (k : ℝ) * trExp_dc (trExp_cc t) k * r ^ k)
      (r * trExp_ps (trExp_dc (trExp_dc (trExp_cc t))) r) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero]
    refine h2.congr_fun fun k => ?_
    simp only [trExp_dc]
    push_cast
    ring
  have h3 := (h1.mul_left 2).add (h2'.mul_left 4)
  have h0 := ((trExp_ps_summable hb0 r).hasSum).mul_left (t ^ 2)
  have : (fun k : ℕ => 2 * (trExp_dc (trExp_cc t) k * r ^ k) +
      4 * ((k : ℝ) * trExp_dc (trExp_cc t) k * r ^ k)) =
      fun k => t ^ 2 * (trExp_cc t k * r ^ k) := by
    funext k
    rw [trExp_cc_dc]
    field_simp
    ring
  rw [this] at h3
  unfold trExp_ps at *
  rw [← h3.unique h0]
  ring

/-- One Gaussian step for `cosh (t ‖·‖)` with one direction. -/
private theorem trExp_cosh_step_one {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x b : F) (t : ℝ) :
    Integrable (fun g : ℝ => Real.cosh (t * ‖x + g • b‖)) (gaussianReal 0 1) ∧
    ∫ g, Real.cosh (t * ‖x + g • b‖) ∂(gaussianReal 0 1) ≤
      Real.cosh (t * ‖x‖) * Real.exp (t ^ 2 * ‖b‖ ^ 2 / 2) := by
  have hb0 := trExp_cc_bound t
  have hb1 := trExp_dc_bound hb0
  have hb2 := trExp_dc_bound hb1
  set a := trExp_cc t with ha
  set a1 := trExp_dc a with ha1
  set a2 := trExp_dc a1 with ha2
  set C := trExp_ps a with hCdef
  set C1 := trExp_ps a1 with hC1def
  set C2 := trExp_ps a2 with hC2def
  have hC : ∀ r, HasDerivAt C (C1 r) r := trExp_ps_hasDerivAt (sq_nonneg t) hb0
  have hC1 : ∀ r, HasDerivAt C1 (C2 r) r := trExp_ps_hasDerivAt (sq_nonneg t) hb1
  have hCc : Continuous C := continuous_iff_continuousAt.2 fun r => (hC r).continuousAt
  have hC1c : Continuous C1 := continuous_iff_continuousAt.2 fun r => (hC1 r).continuousAt
  have hC2c : Continuous C2 := continuous_iff_continuousAt.2 fun r =>
    (trExp_ps_hasDerivAt (sq_nonneg t) hb2 r).continuousAt
  have hCcosh : ∀ ρ, C (ρ ^ 2) = Real.cosh (t * ρ) := trExp_ps_cc_sq t
  have ha0 : ∀ k, 0 ≤ a k := trExp_cc_nonneg t
  have ha10 : ∀ k, 0 ≤ a1 k := fun k => by
    rw [ha1, trExp_cc_dc]; have := ha0 k; positivity
  have ha20 : ∀ k, 0 ≤ a2 k := fun k => by
    rw [ha2]; unfold trExp_dc; have := ha10 (k + 1); positivity
  have ha1le : ∀ k, a1 k ≤ t ^ 2 / 2 * a k := fun k => by
    rw [ha1, trExp_cc_dc]
    have := ha0 k
    rw [div_le_iff₀ (by positivity)]
    have : t ^ 2 / 2 * a k * (2 * (2 * k + 1)) = t ^ 2 * a k + t ^ 2 * a k * (2 * k) := by ring
    rw [this]
    have : 0 ≤ t ^ 2 * a k * (2 * k) := by positivity
    linarith
  have ha2le : ∀ k, a2 k ≤ t ^ 2 / 2 * a1 k := fun k => by
    rw [ha2]; unfold trExp_dc
    rw [ha1] at ha1le ⊢
    unfold trExp_dc at ha1le
    have := ha1le (k + 1)
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    calc ((k : ℝ) + 1) * (((↑(k + 1) : ℝ) + 1) * a (k + 1 + 1))
        ≤ ((k : ℝ) + 1) * (t ^ 2 / 2 * a (k + 1)) := mul_le_mul_of_nonneg_left this hk
      _ = t ^ 2 / 2 * (((k : ℝ) + 1) * a (k + 1)) := by ring
  have hC0 : ∀ r, 0 ≤ r → 0 ≤ C r := fun r hr => trExp_ps_nonneg ha0 hr
  have hC10 : ∀ r, 0 ≤ r → 0 ≤ C1 r := fun r hr => trExp_ps_nonneg ha10 hr
  have hC20 : ∀ r, 0 ≤ r → 0 ≤ C2 r := fun r hr => trExp_ps_nonneg ha20 hr
  have hC1le : ∀ r, 0 ≤ r → C1 r ≤ t ^ 2 / 2 * C r := fun r hr => trExp_ps_le hb0 hb1 ha1le hr
  have hC2le : ∀ r, 0 ≤ r → C2 r ≤ t ^ 2 / 2 * C1 r := fun r hr => trExp_ps_le hb1 hb2 ha2le hr
  have hid : ∀ r, 2 * C1 r + 4 * r * C2 r = t ^ 2 * C r := trExp_ps_identity t
  set κ := t ^ 2 * ‖b‖ ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set E : ℝ → ℝ := fun s => Real.exp (s ^ 2 * -(κ / 2)) with hE
  set y : ℝ → ℝ → F := fun s g => x + (s * g) • b with hy
  have hyc : ∀ s, Continuous (y s) := fun s => by simp only [hy]; fun_prop
  -- derivatives
  have hΨd : ∀ s g, HasDerivAt (fun s => C (‖y s g‖ ^ 2) * E s)
      (g * (2 * C1 (‖y s g‖ ^ 2) * inner ℝ (y s g) b * E s) +
        s * -(κ * C (‖y s g‖ ^ 2) * E s)) s := by
    intro s g
    have hys : HasDerivAt (fun s => y s g) (g • b) s := by
      have := (((hasDerivAt_id' s).mul_const g).smul_const b).const_add x
      simpa [hy] using this
    have hq := (hC _).comp s hys.norm_sq
    have hEd : HasDerivAt E (E s * -(s * κ)) s := by
      have := ((hasDerivAt_pow 2 s).mul_const (-(κ / 2))).exp
      refine this.congr_deriv ?_
      simp only [hE, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
      ring
    refine (hq.mul hEd).congr_deriv ?_
    rw [real_inner_smul_right, Function.comp_apply]
    ring
  have hWad : ∀ s g, HasDerivAt (fun g => 2 * C1 (‖y s g‖ ^ 2) * inner ℝ (y s g) b * E s)
      (s * ((4 * C2 (‖y s g‖ ^ 2) * inner ℝ (y s g) b ^ 2 + 2 * C1 (‖y s g‖ ^ 2) * ‖b‖ ^ 2) *
        E s)) g := by
    intro s g
    have hyg : HasDerivAt (fun g => y s g) (s • b) g := by
      have := (((hasDerivAt_id' g).const_mul s).smul_const b).const_add x
      simpa [hy] using this
    have hq := (hC1 _).comp g hyg.norm_sq
    have hin := hyg.inner ℝ (hasDerivAt_const g b)
    refine (((hq.const_mul 2).mul hin).mul_const (E s)).congr_deriv ?_
    rw [real_inner_smul_right, inner_zero_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, Function.comp_apply]
    ring
  have hle : ∀ s g, (4 * C2 (‖y s g‖ ^ 2) * inner ℝ (y s g) b ^ 2 +
      2 * C1 (‖y s g‖ ^ 2) * ‖b‖ ^ 2) * E s + -(κ * C (‖y s g‖ ^ 2) * E s) ≤ 0 := by
    intro s g
    set q := ‖y s g‖ ^ 2
    have hq0 : 0 ≤ q := by positivity
    have hin : inner ℝ (y s g) b ^ 2 ≤ q * ‖b‖ ^ 2 := by
      have := abs_real_inner_le_norm (y s g) b
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have key : 4 * C2 q * inner ℝ (y s g) b ^ 2 + 2 * C1 q * ‖b‖ ^ 2 ≤ κ * C q := by
      calc 4 * C2 q * inner ℝ (y s g) b ^ 2 + 2 * C1 q * ‖b‖ ^ 2
          ≤ 4 * C2 q * (q * ‖b‖ ^ 2) + 2 * C1 q * ‖b‖ ^ 2 := by
            have := hC20 q hq0
            gcongr
        _ = ‖b‖ ^ 2 * (2 * C1 q + 4 * q * C2 q) := by ring
        _ = κ * C q := by rw [hid, hκ]; ring
    have := mul_le_mul_of_nonneg_right key (Real.exp_pos (s ^ 2 * -(κ / 2))).le
    simp only [hE]
    linarith
  -- bounds
  set K0 := 1 + t ^ 2 * ‖b‖ + 2 * t ^ 4 * ‖b‖ ^ 2 + t ^ 2 * ‖b‖ ^ 2 + κ with hK0
  set c := |t| + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hbd : ∀ s g, |s| ≤ 2 →
      |C (‖y s g‖ ^ 2) * E s| ≤ K0 * Real.exp (c * ‖x‖) * Real.exp (2 * c * ‖b‖ * |g|) ∧
      |2 * C1 (‖y s g‖ ^ 2) * inner ℝ (y s g) b * E s| ≤
        K0 * Real.exp (c * ‖x‖) * Real.exp (2 * c * ‖b‖ * |g|) ∧
      |(4 * C2 (‖y s g‖ ^ 2) * inner ℝ (y s g) b ^ 2 + 2 * C1 (‖y s g‖ ^ 2) * ‖b‖ ^ 2) * E s| ≤
        K0 * Real.exp (c * ‖x‖) * Real.exp (2 * c * ‖b‖ * |g|) ∧
      |-(κ * C (‖y s g‖ ^ 2) * E s)| ≤
        K0 * Real.exp (c * ‖x‖) * Real.exp (2 * c * ‖b‖ * |g|) := by
    intro s g hs
    set ρ := ‖y s g‖ with hρdef
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hρ : ρ ≤ ‖x‖ + 2 * |g| * ‖b‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have := mul_le_mul_of_nonneg_right hs (abs_nonneg g)
      have := mul_le_mul_of_nonneg_right this (norm_nonneg b)
      linarith
    set G := Real.exp (c * ρ) with hG
    have hGle : G ≤ Real.exp (c * ‖x‖) * Real.exp (2 * c * ‖b‖ * |g|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hρ hc0
      linarith
    have hP : C (ρ ^ 2) ≤ Real.exp (|t| * ρ) := by
      rw [hCcosh, ← Real.cosh_abs, abs_mul, abs_of_nonneg hρ0, Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -(|t| * ρ) ≤ |t| * ρ by
        have : 0 ≤ |t| * ρ := by positivity
        linarith)
      linarith
    have hP0 : 0 ≤ C (ρ ^ 2) := hC0 _ (by positivity)
    have hρe : ρ ≤ Real.exp ρ := by linarith [Real.add_one_le_exp ρ]
    have hρe2 : ρ ^ 2 ≤ 2 * Real.exp ρ := by linarith [Real.quadratic_le_exp_of_nonneg hρ0]
    have hGP : Real.exp (|t| * ρ) * Real.exp ρ = G := by
      rw [← Real.exp_add, hG, hc]; ring_nf
    have hG1 : Real.exp (|t| * ρ) ≤ G := by
      rw [hG]; exact Real.exp_le_exp.2 (by rw [hc]; nlinarith)
    have hE0 : 0 < E s := Real.exp_pos _
    have hE1 : E s ≤ 1 := by
      simp only [hE]; rw [Real.exp_le_one_iff]
      have : 0 ≤ s ^ 2 * κ := by positivity
      linarith
    have hin : |inner ℝ (y s g) b| ≤ ρ * ‖b‖ := abs_real_inner_le_norm _ _
    have hin2 : inner ℝ (y s g) b ^ 2 ≤ ρ ^ 2 * ‖b‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hin 2
    have hC1q0 := hC10 (ρ ^ 2) (by positivity)
    have hC2q0 := hC20 (ρ ^ 2) (by positivity)
    have hC1q := hC1le (ρ ^ 2) (by positivity)
    have hC2q := hC2le (ρ ^ 2) (by positivity)
    have hKG : ∀ u : ℝ, 0 ≤ u → u ≤ K0 → u * G ≤
        K0 * Real.exp (c * ‖x‖) * Real.exp (2 * c * ‖b‖ * |g|) := by
      intro u hu huK
      calc u * G ≤ K0 * G := mul_le_mul_of_nonneg_right huK (Real.exp_pos _).le
        _ ≤ K0 * (Real.exp (c * ‖x‖) * Real.exp (2 * c * ‖b‖ * |g|)) :=
          mul_le_mul_of_nonneg_left hGle (by positivity)
        _ = _ := by ring
    have hb := norm_nonneg b
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hk1 : 0 ≤ t ^ 2 * ‖b‖ := by positivity
    have hk2 : 0 ≤ 2 * t ^ 4 * ‖b‖ ^ 2 := by positivity
    have hk3 : 0 ≤ t ^ 2 * ‖b‖ ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg (mul_nonneg hP0 hE0.le)]
      refine le_trans ?_ (hKG 1 zero_le_one (by rw [hK0]; linarith))
      calc C (ρ ^ 2) * E s ≤ C (ρ ^ 2) * 1 := mul_le_mul_of_nonneg_left hE1 hP0
        _ ≤ 1 * G := by linarith
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hE0.le, abs_of_nonneg hC1q0, abs_two]
      refine le_trans ?_ (hKG (t ^ 2 * ‖b‖) (by positivity) (by rw [hK0]; linarith))
      calc 2 * C1 (ρ ^ 2) * |inner ℝ (y s g) b| * E s
          ≤ 2 * (t ^ 2 / 2 * C (ρ ^ 2)) * (ρ * ‖b‖) * 1 := by gcongr
        _ = t ^ 2 * ‖b‖ * (C (ρ ^ 2) * ρ) := by ring
        _ ≤ t ^ 2 * ‖b‖ * (Real.exp (|t| * ρ) * Real.exp ρ) := by gcongr
        _ = t ^ 2 * ‖b‖ * G := by rw [hGP]
    · have hW0 : 0 ≤ 4 * C2 (ρ ^ 2) * inner ℝ (y s g) b ^ 2 + 2 * C1 (ρ ^ 2) * ‖b‖ ^ 2 := by
        positivity
      rw [abs_of_nonneg (mul_nonneg hW0 hE0.le)]
      refine le_trans ?_ (hKG (2 * t ^ 4 * ‖b‖ ^ 2 + t ^ 2 * ‖b‖ ^ 2) (by positivity)
        (by rw [hK0]; linarith))
      have hC2' : C2 (ρ ^ 2) ≤ t ^ 4 / 4 * C (ρ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hC1q (show 0 ≤ t ^ 2 / 2 by positivity)
        nlinarith
      calc (4 * C2 (ρ ^ 2) * inner ℝ (y s g) b ^ 2 + 2 * C1 (ρ ^ 2) * ‖b‖ ^ 2) * E s
          ≤ (4 * (t ^ 4 / 4 * C (ρ ^ 2)) * (ρ ^ 2 * ‖b‖ ^ 2) +
              2 * (t ^ 2 / 2 * C (ρ ^ 2)) * ‖b‖ ^ 2) * 1 := by gcongr
        _ = t ^ 4 * ‖b‖ ^ 2 * (C (ρ ^ 2) * ρ ^ 2) + t ^ 2 * ‖b‖ ^ 2 * C (ρ ^ 2) := by ring
        _ ≤ t ^ 4 * ‖b‖ ^ 2 * (Real.exp (|t| * ρ) * (2 * Real.exp ρ)) +
              t ^ 2 * ‖b‖ ^ 2 * G := by
            gcongr
            exact hP.trans hG1
        _ = (2 * t ^ 4 * ‖b‖ ^ 2 + t ^ 2 * ‖b‖ ^ 2) * G := by
            rw [← hGP]; ring
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      refine le_trans ?_ (hKG κ hκ0 (by rw [hK0]; linarith))
      calc κ * C (ρ ^ 2) * E s ≤ κ * G * 1 := by gcongr; exact hP.trans hG1
        _ = κ * G := by ring
  have hcont1 : ∀ s, Continuous (fun g => C (‖y s g‖ ^ 2) * E s) := fun s => by
    have := hyc s; fun_prop
  have hcont2 : ∀ s, Continuous (fun g => 2 * C1 (‖y s g‖ ^ 2) * inner ℝ (y s g) b * E s) :=
    fun s => by have := hyc s; fun_prop
  have hcont3 : ∀ s, Continuous (fun g => (4 * C2 (‖y s g‖ ^ 2) * inner ℝ (y s g) b ^ 2 +
      2 * C1 (‖y s g‖ ^ 2) * ‖b‖ ^ 2) * E s) := fun s => by have := hyc s; fun_prop
  have hcont4 : ∀ s, Continuous (fun g => -(κ * C (‖y s g‖ ^ 2) * E s)) := fun s => by
    have := hyc s; fun_prop
  have h0 : ∀ g, C (‖y 0 g‖ ^ 2) * E 0 = Real.cosh (t * ‖x‖) := fun g => by
    simp [hy, hE, hCcosh]
  obtain ⟨hI, hle1⟩ := trExp_interp hΨd hWad hle hcont1 hcont2 hcont3 hcont4
    hbd h0
  have h1 : ∀ g, C (‖y 1 g‖ ^ 2) * E 1 =
      Real.cosh (t * ‖x + g • b‖) * Real.exp (-(t ^ 2 * ‖b‖ ^ 2 / 2)) := fun g => by
    simp only [hy, hE, hCcosh, one_mul, one_pow, hκ]
  simp_rw [h1] at hI hle1
  have hpos : 0 < Real.exp (-(t ^ 2 * ‖b‖ ^ 2 / 2)) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · have := hI.mul_const (Real.exp (t ^ 2 * ‖b‖ ^ 2 / 2))
    refine this.congr (ae_of_all _ fun g => ?_)
    simp only
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · rw [integral_mul_const] at hle1
    have := mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (t ^ 2 * ‖b‖ ^ 2 / 2)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this

/-- One Gaussian step in a Euclidean space: the vector `cosh` bound. -/
theorem gauss_cosh_step {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (b : Fin d → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Integrable (fun g : Fin d → ℝ => Real.cosh (t * ‖x + ∑ i, g i • b i‖))
        (Measure.pi fun _ : Fin d => gaussianReal 0 1) ∧
    ∫ g, Real.cosh (t * ‖x + ∑ i, g i • b i‖) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) ≤
      Real.cosh (t * ‖x‖) * Real.exp (t ^ 2 * ∑ i, ‖b i‖ ^ 2 / 2) := by
  have h := trExp_pi_lintegral_le (fun _ : EuclideanSpace ℝ (Fin m) => True)
    (fun y => Real.cosh (t * ‖y‖)) (by fun_prop) b (fun _ => 0)
    (fun i => Real.exp (t ^ 2 * ‖b i‖ ^ 2 / 2)) (fun i => (Real.exp_pos _).le)
    (fun _ _ _ _ => trivial) (fun i y _ => ?_) x trivial
  · simp only [add_zero] at h
    have hprod : ∏ i, Real.exp (t ^ 2 * ‖b i‖ ^ 2 / 2) = Real.exp (t ^ 2 * ∑ i, ‖b i‖ ^ 2 / 2) := by
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hprod, mul_comm] at h
    refine trExp_integral_le_of_lintegral ?_ (fun g => (Real.cosh_pos _).le)
      (by positivity) h
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · obtain ⟨hI, hle⟩ := trExp_cosh_step_one y (b i) t
    simp only [add_zero]
    rw [mul_comm]
    exact trExp_lintegral_le_of_integral (fun g => (Real.cosh_pos _).le) hI hle

end Anderson2D.Grid
