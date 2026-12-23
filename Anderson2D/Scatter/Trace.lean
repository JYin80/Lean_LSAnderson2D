module

public import Anderson2D.Scatter.Copies
public import Mathlib.Probability.Distributions.Cauchy

/-!
# The trace identity and the upper drift of one closure, §37.2.3

The exact change of `Σ x_i x_j |s_ij|²` under one closure with `x_a = 0`, the bound on the
cross term by unitarity, the drift bound `4|μ| Σ x_i² |s_ia|²` of one closure, and its copy form
`4|μ_i| p_i d_i`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Q = Σ_{ij} x_i x_j \bar s_{ij} s_{ia} s_{aj}` of Section 37.2.3. -/
def traceQ (s : Matrix ι ι ℂ) (x : ι → ℝ) (a : ι) : ℂ :=
  ∑ i, ∑ j, ((x i * x j : ℝ) : ℂ) * (conj (s i j) * s i a * s a j)

omit [Fintype ι] [DecidableEq ι] in
/-- `|u + v|^2 = |u|^2 + 2 Re(ū v) + |v|^2`. -/
private theorem trace_norm_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (conj u * v).re + ‖v‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [Fintype ι] in
/-- One term of `Σ x_i x_j |s(z)_{ij}|^2` after the step at `a`, for `x_a = 0`. -/
private theorem trace_term (s : Matrix ι ι ℂ) (x : ι → ℝ) (a : ι) (hx : x a = 0) (z : ℂ)
    (i j : ι) :
    x i * x j * ‖redheffer s a z i j‖ ^ 2 =
      x i * x j * ‖s i j‖ ^ 2 +
        2 * (closeGamma (s a a) z * (((x i * x j : ℝ) : ℂ) * (conj (s i j) * s i a * s a j))).re +
        ‖closeGamma (s a a) z‖ ^ 2 * ((x i * ‖s i a‖ ^ 2) * (x j * ‖s a j‖ ^ 2)) := by
  by_cases hi : i = a
  · rw [hi, hx]; simp
  by_cases hj : j = a
  · rw [hj, hx]; simp
  rw [redheffer_offLabel s a z hi hj, trace_norm_add_sq]
  set γ := closeGamma (s a a) z
  have e1 : γ * (((x i * x j : ℝ) : ℂ) * (conj (s i j) * s i a * s a j)) =
      ((x i * x j : ℝ) : ℂ) * (conj (s i j) * (γ * s i a * s a j)) := by ring
  rw [e1, Complex.re_ofReal_mul, norm_mul, norm_mul, mul_pow, mul_pow]
  ring

/-- The exact one-contact identity:
`Δ Σ x_i x_j |s_{ij}|^2 = 2 Re(γ Q) + |γ|^2 (Σ x_i |s_{ia}|^2)^2`
for symmetric `s` and `x_a = 0`, any `z`. -/
theorem dataForm_redheffer {s : Matrix ι ι ℂ} (hs : sᵀ = s) (x : ι → ℝ) (a : ι) (hx : x a = 0)
    (z : ℂ) :
    dataForm (redheffer s a z) x = dataForm s x + 2 * (closeGamma (s a a) z * traceQ s x a).re +
      ‖closeGamma (s a a) z‖ ^ 2 * (∑ i, x i * ‖s i a‖ ^ 2) ^ 2 := by
  set γ := closeGamma (s a a) z
  have hK : ∑ j, x j * ‖s a j‖ ^ 2 = ∑ i, x i * ‖s i a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.transpose_apply s j a, hs]
  have h2 : ∑ i, ∑ j,
      2 * (γ * (((x i * x j : ℝ) : ℂ) * (conj (s i j) * s i a * s a j))).re =
      2 * (γ * traceQ s x a).re := by
    rw [traceQ, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  have h3 : ∑ i, ∑ j, ‖γ‖ ^ 2 * ((x i * ‖s i a‖ ^ 2) * (x j * ‖s a j‖ ^ 2)) =
      ‖γ‖ ^ 2 * (∑ i, x i * ‖s i a‖ ^ 2) ^ 2 := by
    rw [sq (∑ i, x i * ‖s i a‖ ^ 2), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.transpose_apply s j a, hs]
  unfold dataForm
  simp only [trace_term s x a hx z, Finset.sum_add_distrib]
  rw [h2, h3]

/-- The rows of a unitary matrix have unit length. -/
private theorem trace_row_sum {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖s i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hs) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, s i j * star (s i j) = ((‖s i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `|Q| ≤ Σ_i x_i^2 |s_{ia}|^2` by unitarity. -/
theorem norm_traceQ_le {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ) (hsym : sᵀ = s)
    (x : ι → ℝ) (a : ι) : ‖traceQ s x a‖ ≤ ∑ i, x i ^ 2 * ‖s i a‖ ^ 2 := by
  have hsy : ∀ i j, s j i = s i j := fun i j => by rw [← Matrix.transpose_apply s i j, hsym]
  set v : ι → ℂ := fun i => ((x i : ℝ) : ℂ) * s i a with hv
  set u : ι → ℂ := fun j => ((x j : ℝ) : ℂ) * s a j with hu
  set w : ι → ℂ := star s *ᵥ u with hw
  have hQ : traceQ s x a = ∑ i, v i * w i := by
    simp only [traceQ, hv, hw, hu, Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsy i j, Complex.star_def]
    push_cast
    ring
  have hc : ∀ f : ι → ℂ, ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) = star f ⬝ᵥ f := by
    intro f
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hww : ∑ i, ‖w i‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [hc, hc, hw, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, star_star, Matrix.mem_unitaryGroup_iff.mp hs,
      Matrix.one_mulVec]
  have hvi : ∀ i, ‖v i‖ ^ 2 = x i ^ 2 * ‖s i a‖ ^ 2 := by
    intro i
    rw [hv]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have huu : ∑ j, ‖u j‖ ^ 2 = ∑ i, x i ^ 2 * ‖s i a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsy]
  rw [hQ]
  calc ‖∑ i, v i * w i‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ i, (‖v i‖ ^ 2 + ‖w i‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]
    _ = ((∑ i, ‖v i‖ ^ 2) + ∑ i, ‖w i‖ ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ i, x i ^ 2 * ‖s i a‖ ^ 2 := by
        rw [hww, huu]
        simp only [hvi]
        ring

/-- A unitary row with a unimodular diagonal entry vanishes off the diagonal. -/
private theorem trace_row_zero {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ) (a : ι)
    (h : ‖s a a‖ = 1) {j : ι} (hj : j ≠ a) : s a j = 0 := by
  have hr := trace_row_sum hs a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), h, one_pow] at hr
  have hr' : ∑ k ∈ Finset.univ.erase a, ‖s a k‖ ^ 2 = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖s a k‖)).mp hr' j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  simpa using this

/-- A decoupled label (`|s_{aa}| = 1`): the step at `a` leaves the data energy unchanged. -/
private theorem trace_dataEnergy_decoupled {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ)
    (hsym : sᵀ = s) (a : ι) (h : ‖s a a‖ = 1) (x : ι → ℝ) (z : ℂ) :
    dataEnergy (redheffer s a z) x = dataEnergy s x := by
  have hrow : ∀ j, j ≠ a → s a j = 0 := fun j hj => trace_row_zero hs a h hj
  have hcol : ∀ j, j ≠ a → s j a = 0 := fun j hj => by
    rw [← Matrix.transpose_apply s a j, hsym]
    exact hrow j hj
  unfold dataEnergy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · rw [hij]; simp
  by_cases hi : i = a
  · have hj : j ≠ a := fun e => hij (hi.trans e.symm)
    rw [hi]
    simp [redheffer, hj, hrow j hj]
  by_cases hj : j = a
  · rw [hj]
    simp [redheffer, hi, hcol i hi]
  · rw [redheffer_offLabel s a z hi hj, hcol i hi]
    simp

/-- The pointwise change of the data energy at a coupled label, `|z| = 1`. -/
private theorem trace_dataEnergy_eq {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ)
    (hsym : sᵀ = s) (x : ι → ℝ) (a : ι) (hx : x a = 0) {z : ℂ} (hz : ‖z‖ = 1)
    (hb : ‖s a a‖ ≠ 1) :
    dataEnergy (redheffer s a z) x = dataEnergy s x -
      4 * (closeGamma (s a a) z * traceQ s x a).re -
      2 * ‖closeGamma (s a a) z‖ ^ 2 * (∑ i, x i * ‖s i a‖ ^ 2) ^ 2 := by
  have hd : 1 - z * s a a ≠ 0 := by
    intro h
    have h1 : z * s a a = 1 := (sub_eq_zero.mp h).symm
    have h2 := congrArg norm h1
    rw [norm_mul, hz, one_mul, norm_one] at h2
    exact hb h2
  have hR := redheffer_mem_unitaryGroup' hs a hz.le hd
  rw [dataEnergy_eq_form hR, dataEnergy_eq_form hs, dataForm_redheffer hsym x a hx z]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- `y ↦ γ = z/(1 − bz)`, `z = (y + iβ)/(y − iβ)`, is continuous for `|b| ≠ 1`. -/
private theorem trace_gamma_continuous {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ ≠ 1) :
    Continuous fun y : ℝ => closeGamma b (closePhase β y) := by
  have hden : ∀ y : ℝ, (y : ℂ) - β * Complex.I ≠ 0 := by
    intro y h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hz : Continuous fun y : ℝ => closePhase β y := by
    unfold closePhase
    exact (Complex.continuous_ofReal.add continuous_const).div
      (Complex.continuous_ofReal.sub continuous_const) hden
  unfold closeGamma
  refine hz.div (continuous_const.sub (continuous_const.mul hz)) fun y h => hb ?_
  have h1 : b * closePhase β y = 1 := (sub_eq_zero.mp h).symm
  have h2 := congrArg norm h1
  rwa [norm_mul, norm_closePhase hβ, mul_one, norm_one] at h2

omit [Fintype ι] [DecidableEq ι] in
/-- `|γ| ≤ 1/|1 − |b||` for `|z| = 1`. -/
private theorem trace_gamma_bound {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ ≠ 1) (y : ℝ) :
    ‖closeGamma b (closePhase β y)‖ ≤ 1 / |1 - ‖b‖| := by
  have hpos : 0 < |1 - ‖b‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hb))
  have hle : |1 - ‖b‖| ≤ ‖1 - b * closePhase β y‖ := by
    have := abs_norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
    rwa [norm_one, norm_mul, norm_closePhase hβ, mul_one] at this
  rw [closeGamma, norm_div, norm_closePhase hβ]
  exact one_div_le_one_div_of_le hpos hle

/-- The data energy after one closure is integrable over the shift. -/
private theorem trace_drift_integrable {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ)
    (hsym : sᵀ = s) (x : ι → ℝ) (a : ι) (hx : x a = 0) {β : ℝ} (hβ : 0 < β) (ν : Measure ℝ)
    [IsFiniteMeasure ν] :
    Integrable (fun y => dataEnergy (redheffer s a (closePhase β y)) x) ν := by
  by_cases hb : ‖s a a‖ = 1
  · simp only [trace_dataEnergy_decoupled hs hsym a hb x]
    exact integrable_const _
  set γ := fun y : ℝ => closeGamma (s a a) (closePhase β y) with hγdef
  have hcont : Continuous γ := trace_gamma_continuous hβ hb
  set C := 1 / |1 - ‖s a a‖|
  have hγ : Integrable γ ν :=
    Integrable.of_bound hcont.aestronglyMeasurable C
      (Eventually.of_forall (trace_gamma_bound hβ hb))
  have hγ2 : Integrable (fun y => ‖γ y‖ ^ 2) ν :=
    Integrable.of_bound (hcont.norm.pow 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (trace_gamma_bound hβ hb y) 2)
  have hre : Integrable (fun y => (γ y * traceQ s x a).re) ν := (hγ.mul_const _).re
  have hpt : (fun y => dataEnergy (redheffer s a (closePhase β y)) x) = fun y =>
      dataEnergy s x - 4 * (γ y * traceQ s x a).re -
        2 * (∑ i, x i * ‖s i a‖ ^ 2) ^ 2 * ‖γ y‖ ^ 2 := by
    funext y
    rw [trace_dataEnergy_eq hs hsym x a hx (norm_closePhase hβ y) hb]
    ring
  rw [hpt]
  exact ((integrable_const _).sub (hre.const_mul 4)).sub (hγ2.const_mul _)

/-- `𝖤_a Δ_a d ≤ 4|μ| Σ_i x_i^2 |s_{ia}|^2` for one closure with `x_a = 0`
(Section 37.2.3). -/
theorem trace_drift_le {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ) (hsym : sᵀ = s)
    (x : ι → ℝ) (a : ι) (hx : x a = 0) {β : ℝ} (hβ : 0 < β) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    ∫ y, dataEnergy (redheffer s a (closePhase β y)) x ∂ν - dataEnergy s x ≤
      4 * ‖closeMean ν β (s a a)‖ * ∑ i, x i ^ 2 * ‖s i a‖ ^ 2 := by
  by_cases hb : ‖s a a‖ = 1
  · simp [trace_dataEnergy_decoupled hs hsym a hb x, closeMean, hb]
  set γ := fun y : ℝ => closeGamma (s a a) (closePhase β y) with hγdef
  set Q := traceQ s x a
  have hμ : closeMean ν β (s a a) = ∫ y, γ y ∂ν := by simp [closeMean, hb, hγdef]
  have hγ : Integrable γ ν :=
    Integrable.of_bound (trace_gamma_continuous hβ hb).aestronglyMeasurable _
      (Eventually.of_forall (trace_gamma_bound hβ hb))
  have hre : Integrable (fun y => (γ y * Q).re) ν := (hγ.mul_const _).re
  have hint : Integrable (fun y => dataEnergy s x - 4 * (γ y * Q).re) ν :=
    (integrable_const _).sub (hre.const_mul 4)
  have hle : ∫ y, dataEnergy (redheffer s a (closePhase β y)) x ∂ν ≤
      ∫ y, (dataEnergy s x - 4 * (γ y * Q).re) ∂ν := by
    refine integral_mono (trace_drift_integrable hs hsym x a hx hβ ν) hint fun y => ?_
    simp only
    rw [trace_dataEnergy_eq hs hsym x a hx (norm_closePhase hβ y) hb]
    have : 0 ≤ 2 * ‖γ y‖ ^ 2 * (∑ i, x i * ‖s i a‖ ^ 2) ^ 2 := by positivity
    simp only [hγdef] at this
    linarith
  have hcomp : ∫ y, (dataEnergy s x - 4 * (γ y * Q).re) ∂ν =
      dataEnergy s x - 4 * (closeMean ν β (s a a) * Q).re := by
    rw [integral_sub (integrable_const _) (hre.const_mul 4), integral_const, integral_const_mul,
      hμ, ← integral_mul_const]
    have h1 : ∫ y, (γ y * Q).re ∂ν = (∫ y, γ y * Q ∂ν).re := by
      have := integral_re (𝕜 := ℂ) (hγ.mul_const Q)
      simpa using this
    rw [h1]
    simp
  have hQ := norm_traceQ_le hs hsym x a
  have hmQ : -(closeMean ν β (s a a) * Q).re ≤
      ‖closeMean ν β (s a a)‖ * ∑ i, x i ^ 2 * ‖s i a‖ ^ 2 := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
  rw [hcomp] at hle
  linarith

end Trace

section CopyDrift

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The chord energy at copy level, data `x_c = x_{c.1}`. -/
def copyEnergy (S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) : ℝ :=
  ∑ ν, dataEnergy S (fun c => chordCoord N ν c.1)

/-- `𝖤_a Δ_a d ≤ 4|μ_i| p_i d_i` for the closure of an open copy at `i`
(Section 37.2.3). -/
theorem copy_closure_drift {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ y, copyEnergy (redheffer (copyMatrix τ A S) (i, some k₀)
        (closePhase (copyBeta τ ncp) y)) ∂ν - transEnergy S ≤
      4 * ‖closeMean ν (copyBeta τ ncp) (copyMatrix τ A S (i, some k₀) (i, some k₀))‖ *
        copyP τ A i * siteEnergy S i := by
  set T := copyMatrix τ A S with hTdef
  set a : CopyIdx (Site N) ncp := (i, some k₀) with hadef
  set β := copyBeta τ ncp with hβdef
  set μ := closeMean ν β (T a a)
  have hβ : 0 < β := div_pos (by linarith) (by exact_mod_cast hncp)
  have hT : T ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hTs : Tᵀ = T := copyMatrix_transpose τ A hsym
  set X : Fin 4 → CopyIdx (Site N) ncp → ℝ :=
    fun m c => chordCoord N m c.1 - chordCoord N m i with hXdef
  have hXa : ∀ m, X m a = 0 := fun m => by simp [hXdef, hadef]
  have hE : ∀ m (M : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ),
      dataEnergy M (fun c => chordCoord N m c.1) = dataEnergy M (X m) :=
    fun m M => (dataEnergy_sub_const M _ _).symm
  have hL : ∫ y, copyEnergy (redheffer T a (closePhase β y)) ∂ν =
      ∑ m, ∫ y, dataEnergy (redheffer T a (closePhase β y)) (X m) ∂ν := by
    simp only [copyEnergy, hE]
    exact integral_finsetSum _ fun m _ => trace_drift_integrable hT hTs (X m) a (hXa m) hβ ν
  have hT0 : transEnergy S = ∑ m, dataEnergy T (X m) := by
    rw [transEnergy_eq_sum_dataEnergy]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hE, hTdef, dataEnergy_copyMatrix hτ0 hτ1.le hncp A S]
  have hrow : ∀ m, ∑ c, X m c ^ 2 * ‖T c a‖ ^ 2 =
      copyP τ A i * ∑ j, ‖(S - 1) i j‖ ^ 2 * (chordCoord N m j - chordCoord N m i) ^ 2 := by
    intro m
    rw [← copy_rowEnergy hτ0 hτ1.le hncp ha S (chordCoord N m)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : T c a = T a c := by rw [← Matrix.transpose_apply T a c, hTs]
    rw [hc, hXdef]
    ring
  have hsite : ∑ m, ∑ j, ‖(S - 1) i j‖ ^ 2 * (chordCoord N m j - chordCoord N m i) ^ 2 =
      siteEnergy S i := by
    unfold siteEnergy scatW
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chordSq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hb : ∀ m, ∫ y, dataEnergy (redheffer T a (closePhase β y)) (X m) ∂ν -
      dataEnergy T (X m) ≤ 4 * ‖μ‖ *
        (copyP τ A i * ∑ j, ‖(S - 1) i j‖ ^ 2 * (chordCoord N m j - chordCoord N m i) ^ 2) := by
    intro m
    rw [← hrow]
    exact trace_drift_le hT hTs (X m) a (hXa m) hβ ν
  calc ∫ y, copyEnergy (redheffer T a (closePhase β y)) ∂ν - transEnergy S
      = ∑ m, (∫ y, dataEnergy (redheffer T a (closePhase β y)) (X m) ∂ν -
          dataEnergy T (X m)) := by
        rw [hL, hT0, Finset.sum_sub_distrib]
    _ ≤ ∑ m : Fin 4, 4 * ‖μ‖ *
          (copyP τ A i * ∑ j, ‖(S - 1) i j‖ ^ 2 * (chordCoord N m j - chordCoord N m i) ^ 2) :=
        Finset.sum_le_sum fun m _ => hb m
    _ = 4 * ‖μ‖ * copyP τ A i * siteEnergy S i := by
        simp only [← hsite, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

end CopyDrift

end Anderson2D.Transmission
