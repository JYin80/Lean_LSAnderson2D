module

public import Anderson2D.Sampling.SpecAvg
public import Anderson2D.Boundary.Angular
public import Anderson2D.Scatter.Angular
public import Anderson2D.Scatter.Trace
public import Anderson2D.Scatter.Drift
public import Anderson2D.Transmission.StageSum
public import Anderson2D.Sampling.Scales
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Contact variables and one closure under the cutoff law, §41.1.1–§41.1.2

The row sums and normalized weights of a nonnegative array, the data of one closure of a
contact (its aperture, the rank-one coefficients and the new aggregate), the rank-one update
(41.2) and the moments (41.3) of the closure variable under the cutoff shift law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! The data of §41.1.1 [step:SH1] and of one closure in §41.1.2 [step:SH2] are the definitions of
the section `Weights`. `close_rank_one` is (41.2) and `close_U_moments` is (41.3) [eq:SH5]. -/

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row sums `α_i = Σ_k W_ik` of a nonnegative array. -/
def wAlpha (W : ι → ι → ℝ) (i : ι) : ℝ := ∑ k, W i k

/-- `P_ik = W_ik/α_i`. -/
def wP (W : ι → ι → ℝ) (i k : ι) : ℝ := W i k / wAlpha W i

/-- `q_ik = W_ik/(α_i α_k)` of §41.1.1. -/
def wQ (W : ι → ι → ℝ) (i k : ι) : ℝ := W i k / (wAlpha W i * wAlpha W k)

/-- `h_ik = q_ik/(1 + q_ik)`. -/
def wH (W : ι → ι → ℝ) (i k : ι) : ℝ := wQ W i k / (1 + wQ W i k)

/-- `b₀ = 1 + p B_jj` for a closure at `j` (§41.1.2). -/
def closeB0 (S : Matrix ι ι ℂ) (p : ℝ) (j : ι) : ℂ := 1 + (p : ℂ) * (S - 1) j j

/-- `σ_row = α_j − p W_jj`. -/
def closeRowSigma (S : Matrix ι ι ℂ) (p : ℝ) (j : ι) : ℝ := scatAlpha S j - p * scatW S j j

/-- `c_ik = B_ij B_jk/σ_row`. -/
def closeC (S : Matrix ι ι ℂ) (p : ℝ) (j i k : ι) : ℂ :=
  (S - 1) i j * (S - 1) j k / (closeRowSigma S p j : ℂ)

/-- `v_i = B_ij²/(α_i σ_row)`. -/
def closeV (S : Matrix ι ι ℂ) (p : ℝ) (j i : ι) : ℂ :=
  (S - 1) i j ^ 2 / ((scatAlpha S i * closeRowSigma S p j : ℝ) : ℂ)

/-- `ν_i = 1 − p 1_{i = j}`. -/
def closeNu (p : ℝ) (j i : ι) : ℝ := 1 - p * if i = j then 1 else 0

/-- `U = ϖγ` with `γ = z/(1 − b₀ z)`. -/
def closeU (b z : ℂ) : ℂ := (closeAperture b : ℂ) * closeGamma b z

/-- `H_i = 1 − 2 Re(U v_i)`. -/
def closeHfac (S : Matrix ι ι ℂ) (p : ℝ) (j i : ι) (U : ℂ) : ℝ :=
  1 - 2 * (U * closeV S p j i).re

/-- The new aggregate `B'` after the closure at `j` with phase `z` (37.4). -/
def closeNew (S : Matrix ι ι ℂ) (p : ℝ) (j : ι) (z : ℂ) : Matrix ι ι ℂ :=
  closeAggregate S p j (closeGamma (closeB0 S p j) z)

omit [Fintype ι] in
/-- `W_ik ≥ 0`. -/
private theorem closure_scatW_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem closure_scatAlpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => closure_scatW_nonneg S i k

/-- `W_ik ≤ α_i`. -/
private theorem closure_scatW_le_alpha (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun k => scatW S i k) (fun k _ => closure_scatW_nonneg S i k)
    (Finset.mem_univ k)

/-- `σ_row > 0`, `σ_row ≤ α_j` and `(1 − p) α_j ≤ σ_row`. -/
private theorem closure_sigma_bounds {S : Matrix ι ι ℂ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {j : ι} (hσ : closeRowSigma S p j ≠ 0) :
    0 < closeRowSigma S p j ∧ closeRowSigma S p j ≤ scatAlpha S j ∧
      (1 - p) * scatAlpha S j ≤ closeRowSigma S p j := by
  have h1 := closure_scatW_le_alpha S j j
  have h0 := closure_scatW_nonneg S j j
  have hge : 0 ≤ closeRowSigma S p j := by
    unfold closeRowSigma; nlinarith [mul_nonneg hp0.le h0, mul_nonneg (sub_nonneg.2 hp1.le) h0]
  refine ⟨lt_of_le_of_ne hge (Ne.symm hσ), ?_, ?_⟩ <;> unfold closeRowSigma <;>
    nlinarith [mul_nonneg hp0.le h0, mul_nonneg hp0.le (sub_nonneg.2 h1)]

/-- A vanishing row sum `α_i = 0` kills the row of `B`. -/
private theorem closure_row_zero {S : Matrix ι ι ℂ} {i : ι} (h : scatAlpha S i = 0) (k : ι) :
    (S - 1) i k = 0 := by
  have h1 := closure_scatW_le_alpha S i k
  have h0 := closure_scatW_nonneg S i k
  have h2 : scatW S i k = 0 := by linarith
  unfold scatW at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- `ϖ = 1 − |b₀|² = p σ_row` for unitary `S` (§41.1.2). -/
private theorem closure_aperture_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (p : ℝ)
    (j : ι) : closeAperture (closeB0 S p j) = p * closeRowSigma S p j := by
  have hα := scatAlpha_eq hS j
  unfold closeAperture closeB0 closeRowSigma scatW
  rw [hα, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- The entry of the copy matrix with one ordinary copy per site: `Ŝ_{cc'} = δ_{cc'} +
J_c B_{c.1 c'.1} J_{c'}`. -/
private theorem closure_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin 1)) (M : Matrix ι ι ℂ)
    (c c' : CopyIdx ι 1) :
    copyMatrix τ A M c c' = (1 : Matrix (CopyIdx ι 1) (CopyIdx ι 1) ℂ) c c' +
      (copyIso τ A c c.1 : ℂ) * (M - 1) c.1 c'.1 * (copyIso τ A c' c'.1 : ℂ) := by
  have hne : ∀ {d : CopyIdx ι 1} {i : ι}, d.1 ≠ i → copyIso τ A d i = 0 := by
    intro d i h; simp [copyIso, h]
  unfold copyMatrix
  rw [Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  have h1 : ∀ j, ∑ i, (copyIso τ A c i : ℂ) * (M - 1) i j =
      (copyIso τ A c c.1 : ℂ) * (M - 1) c.1 j := by
    intro j
    rw [Finset.sum_eq_single c.1]
    · intro i _ hi
      rw [hne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [hne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The diagonal entry of the new aggregate has nonpositive real part: the Redheffer step of
the copy matrix with one copy per site and `τ = 1 − p` is unitary, and the entry `(i, none)` of
its closed form is `1 + ω B'_ii` with `ω > 0` (§41.1.2). -/
private theorem closure_new_re_nonpos {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (j : ι) {z : ℂ} (hz : ‖z‖ = 1)
    (hb : ‖closeB0 S p j‖ < 1) (i : ι) : (closeNew S p j z i i).re ≤ 0 := by
  have hτ0 : 0 < 1 - p := by linarith
  have hτ1 : 1 - p < 1 := by linarith
  have hU := copyMatrix_mem_unitaryGroup (ncp := 1) hτ0 hτ1.le (by norm_num)
    (∅ : Finset (ι × Fin 1)) hS
  have hP : copyP (1 - p) (∅ : Finset (ι × Fin 1)) j = p := by
    simp [copyP, copyT, copyBeta, openCount]
  have hself := copyMatrix_self (ncp := 1) hτ0 hτ1.le (by norm_num) (A := (∅ : Finset (ι × Fin 1)))
    (i := j) (k := 0) (Finset.notMem_empty _) S
  have hba : copyMatrix (1 - p) (∅ : Finset (ι × Fin 1)) S (j, some 0) (j, some 0) =
      closeB0 S p j := by
    rw [hself, hP]; rfl
  have hd : 1 - z * copyMatrix (1 - p) (∅ : Finset (ι × Fin 1)) S (j, some 0) (j, some 0) ≠ 0 := by
    rw [hba]
    intro h
    have h1 : z * closeB0 S p j = 1 := by linear_combination -h
    have h2 : ‖z * closeB0 S p j‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, hz, one_mul] at h2
    linarith
  have hR := redheffer_mem_unitaryGroup' hU (j, some 0) hz.le hd
  have hclose := copyMatrix_close (ncp := 1) hτ0 hτ1 (by norm_num)
    (A := (∅ : Finset (ι × Fin 1))) (i := j) (k₀ := 0) (Finset.notMem_empty _) S z
    (c := (i, none)) (c' := (i, none)) (by simp) (by simp)
  rw [hP, hba] at hclose
  have hnew : closeAggregate S p j (closeGamma (closeB0 S p j) z) = closeNew S p j z := rfl
  rw [hnew, closure_copyMatrix_apply] at hclose
  have hnorm := entry_norm_bound_of_unitary hR (i, none) (i, none)
  rw [← hclose] at hnorm
  have hct : 0 < copyT (1 - p) (insert (j, (0 : Fin 1)) (∅ : Finset (ι × Fin 1))) i := by
    unfold copyT copyBeta
    exact add_pos_of_pos_of_nonneg hτ0
      (mul_nonneg (div_nonneg (by linarith) (by norm_num)) (Nat.cast_nonneg _))
  have hω : 0 < copyIso (1 - p) (insert (j, (0 : Fin 1)) (∅ : Finset (ι × Fin 1))) (i, none) i := by
    simp only [copyIso, ite_true]
    exact Real.sqrt_pos.2 (div_pos hτ0 hct)
  simp only [add_sub_cancel_left] at hnorm
  have hre := (Complex.re_le_norm _).trans hnorm
  simp only [Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at hre
  generalize copyIso (1 - p) (insert (j, (0 : Fin 1)) (∅ : Finset (ι × Fin 1))) (i, none) i = x
    at hω hre
  have hx : ((x : ℂ) * closeNew S p j z i i * (x : ℂ)) =
      ((x * x : ℝ) : ℂ) * closeNew S p j z i i := by
    push_cast; ring
  rw [hx, Complex.re_ofReal_mul] at hre
  by_contra hpos
  rw [not_le] at hpos
  nlinarith [mul_pos hω hω, mul_pos (mul_pos hω hω) hpos]

/-- (41.2): the rank-one update, `α'_i = ν_i α_i H_i`, `ϖ = p σ_row`, `ϖ|v_i| = p P_ij`,
`q_ij ≤ |v_i| ≤ q_ij/(1 − p)` and `H_i ≥ 0` on the full circle. -/
theorem close_rank_one {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 32) (j : ι) (hσ : closeRowSigma S p j ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (∀ i k, closeNew S p j z i k = (Real.sqrt (closeNu p j i * closeNu p j k) : ℂ) *
        ((S - 1) i k + closeU (closeB0 S p j) z * closeC S p j i k)) ∧
    (∀ i, -2 * (closeNew S p j z i i).re =
        closeNu p j i * scatAlpha S i * closeHfac S p j i (closeU (closeB0 S p j) z)) ∧
    closeAperture (closeB0 S p j) = p * closeRowSigma S p j ∧
    (∀ i, closeAperture (closeB0 S p j) * ‖closeV S p j i‖ = p * scatP S i j) ∧
    (∀ i, wQ (scatW S) i j ≤ ‖closeV S p j i‖ ∧ (1 - p) * ‖closeV S p j i‖ ≤ wQ (scatW S) i j) ∧
    ∀ i, 0 ≤ closeHfac S p j i (closeU (closeB0 S p j) z) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨hσpos, hσα, hσα'⟩ := closure_sigma_bounds hp0 hp1 hσ
  have hap := closure_aperture_eq hS p j
  have hσC : (closeRowSigma S p j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ
  have hnu : ∀ i, 0 ≤ closeNu p j i := by
    intro i; unfold closeNu; split_ifs <;> linarith
  have hE : ∀ i, ((if i = j then Real.sqrt (1 - p) else 1 : ℝ) : ℂ) =
      (Real.sqrt (closeNu p j i) : ℂ) := by
    intro i; by_cases h : i = j <;> simp [closeNu, h]
  have hb : ‖closeB0 S p j‖ < 1 := by
    have h1 : 0 < closeAperture (closeB0 S p j) := by rw [hap]; positivity
    unfold closeAperture at h1
    nlinarith [norm_nonneg (closeB0 S p j)]
  have hsymm : ∀ i, (S - 1) j i = (S - 1) i j := by
    intro i
    have := congrFun (congrFun hsym i) j
    simp only [Matrix.transpose_apply] at this
    simp only [Matrix.sub_apply, Matrix.one_apply, this]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hentry : ∀ i k, closeNew S p j z i k = (Real.sqrt (closeNu p j i * closeNu p j k) : ℂ) *
        ((S - 1) i k + closeU (closeB0 S p j) z * closeC S p j i k) := by
    intro i k
    simp only [closeNew, closeAggregate, closeU, closeC, hap, hE, Real.sqrt_mul (hnu i),
      Complex.ofReal_mul]
    field_simp
  have hUc : ∀ i, closeU (closeB0 S p j) z * closeC S p j i i =
      (scatAlpha S i : ℂ) * (closeU (closeB0 S p j) z * closeV S p j i) := by
    intro i
    by_cases hα : scatAlpha S i = 0
    · simp [closeC, closeV, hα, closure_row_zero hα j]
    · have hαC : (scatAlpha S i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
      simp only [closeC, closeV, hsymm i, Complex.ofReal_mul]
      field_simp
  have hdiag : ∀ i, -2 * (closeNew S p j z i i).re =
      closeNu p j i * scatAlpha S i * closeHfac S p j i (closeU (closeB0 S p j) z) := by
    intro i
    rw [hentry i i, Real.sqrt_mul_self (hnu i), hUc i, Complex.re_ofReal_mul, Complex.add_re,
      Complex.re_ofReal_mul]
    unfold closeHfac
    have h := scatAlpha_eq hS i
    linear_combination (-(closeNu p j i)) * h
  have hnorm_v : ∀ i, ‖closeV S p j i‖ =
      scatW S i j / (scatAlpha S i * closeRowSigma S p j) := by
    intro i
    unfold closeV
    rw [norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (closure_scatAlpha_nonneg S i) hσpos.le)]
    rfl
  have h4 : ∀ i, closeAperture (closeB0 S p j) * ‖closeV S p j i‖ = p * scatP S i j := by
    intro i
    rw [hap, hnorm_v i]
    unfold scatP
    by_cases hα : scatAlpha S i = 0
    · simp [hα]
    · field_simp
  have h5 : ∀ i, wQ (scatW S) i j ≤ ‖closeV S p j i‖ ∧
      (1 - p) * ‖closeV S p j i‖ ≤ wQ (scatW S) i j := by
    intro i
    rw [hnorm_v i]
    have hwq : wQ (scatW S) i j = scatW S i j / (scatAlpha S i * scatAlpha S j) := rfl
    rw [hwq]
    have hW := closure_scatW_nonneg S i j
    by_cases hα : scatAlpha S i = 0
    · have : scatW S i j = 0 :=
        le_antisymm (hα ▸ closure_scatW_le_alpha S i j) hW
      simp [this]
    · have hαpos : 0 < scatAlpha S i :=
        lt_of_le_of_ne (closure_scatAlpha_nonneg S i) (Ne.symm hα)
      have hαj : 0 < scatAlpha S j := lt_of_lt_of_le hσpos hσα
      refine ⟨?_, ?_⟩
      · exact div_le_div_of_nonneg_left hW (by positivity)
          (mul_le_mul_of_nonneg_left hσα hαpos.le)
      · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hσα' (mul_nonneg hW hαpos.le)]
  have h6 : ∀ i, 0 ≤ closeHfac S p j i (closeU (closeB0 S p j) z) := by
    intro i
    by_cases hα : scatAlpha S i = 0
    · have hv : closeV S p j i = 0 := by simp [closeV, closure_row_zero hα j]
      simp [closeHfac, hv]
    · have hαpos : 0 < scatAlpha S i :=
        lt_of_le_of_ne (closure_scatAlpha_nonneg S i) (Ne.symm hα)
      have hν : 0 < closeNu p j i := by unfold closeNu; split_ifs <;> linarith
      have hre := closure_new_re_nonpos hS hp0 hp1 j hz hb i
      have hpos : 0 ≤ closeNu p j i * scatAlpha S i *
          closeHfac S p j i (closeU (closeB0 S p j) z) := by
        rw [← hdiag i]; linarith
      exact (mul_nonneg_iff_of_pos_left (mul_pos hν hαpos)).1 hpos
  exact ⟨hentry, hdiag, hap, h4, h5, h6⟩

end Weights

section Moments

variable {χ : ℝ → ℝ}

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem closure_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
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

/-- The Cauchy law of scale `b ≠ 0` centred at `0` charges every interval `[-t, t]`, `t > 0`. -/
private theorem closure_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) {b : ℝ≥0} (hb : b ≠ 0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
    (measurable_cauchyPDF 0 b).aemeasurable]
  have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro _
    rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact cauchyPDF_pos 0 hb x
  rw [this, Real.volume_Icc]
  simp [ht]

/-- The law `ν_b` of (37.3) with cutoff `A > 0` and scale `b ≠ 0` is a probability measure. -/
private theorem closure_shiftLaw_prob (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {b : ℝ≥0}
    (hb : b ≠ 0) : IsProbabilityMeasure (shiftLaw χ A b) := by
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
    exact closure_cauchy_Icc_ne (by linarith) hb h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (closure_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- `‖γ(z)‖ ≤ 1/(1 − |b|)` on the unit circle. -/
private theorem closure_gamma_norm_le {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma b z‖ ≤ 1 / (1 - ‖b‖) := by
  have h1 : 1 - ‖b‖ ≤ ‖1 - b * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  rw [closeGamma, norm_div, hz]
  exact one_div_le_one_div_of_le (by linarith) h1

/-- `ϖ ≥ 0` for `‖b‖ < 1`, indeed `ϖ > 0`. -/
private theorem closure_aperture_pos {b : ℂ} (hb : ‖b‖ < 1) : 0 < closeAperture b := by
  rw [closeAperture]; nlinarith [norm_nonneg b]

/-- `‖U‖ = ϖ ‖γ‖` for `‖b‖ < 1`. -/
private theorem closure_norm_U {b : ℂ} (hb : ‖b‖ < 1) (z : ℂ) :
    ‖closeU b z‖ = closeAperture b * ‖closeGamma b z‖ := by
  rw [closeU, norm_mul, Complex.norm_real, Real.norm_of_nonneg (closure_aperture_pos hb).le]

/-- `|γ|² ϖ = 1 + 2 Re(b γ)` on the unit circle. -/
private theorem closure_gamma_sq {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    closeAperture b * ‖closeGamma b z‖ ^ 2 = 1 + 2 * (b * closeGamma b z).re := by
  have hbz : ‖b * z‖ = ‖b‖ := by rw [norm_mul, hz, mul_one]
  have hd : 1 - b * z ≠ 0 := by
    intro h
    have : b * z = 1 := by linear_combination -h
    have h2 : ‖b * z‖ = 1 := by rw [this, norm_one]
    linarith
  have hgam : b * closeGamma b z = (b * z) / (1 - b * z) := by
    rw [closeGamma]; ring
  have hnorm : ‖closeGamma b z‖ ^ 2 = 1 / Complex.normSq (1 - b * z) := by
    rw [closeGamma, norm_div, hz, div_pow, one_pow, Complex.sq_norm]
  rw [hgam, hnorm]
  have hap : closeAperture b = 1 - ‖b * z‖ ^ 2 := by rw [hbz]; rfl
  rw [hap]
  generalize b * z = w at *
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hNe : Complex.normSq (1 - w) = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im]; ring
  have hN : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 hd
  rw [Complex.div_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hn]
  generalize hNN : Complex.normSq (1 - w) = N at hN hNe ⊢
  have hNe' : N = 1 - 2 * w.re + w.re ^ 2 + w.im ^ 2 := by rw [hNe]; ring
  field_simp
  rw [hNe']
  ring

end Moments

/-- (41.3): `|U| ≤ 1 + |b₀| ≤ 2`, `𝖤U = ϖμ`, `𝖤|U|² = ϖ(1 + 2 Re(b₀ μ)) ≤ 2ϖ` under the
cutoff law, `β/Λ` small. -/
theorem close_U_moments {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ b : ℂ, ‖b‖ < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖closeU b z‖ ≤ 1 + ‖b‖) ∧
      ∫ y, closeU b (closePhase β y) ∂shiftLaw χ Λ β.toNNReal =
        (closeAperture b : ℂ) * closeMean (shiftLaw χ Λ β.toNNReal) β b ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal =
        closeAperture b * (1 + 2 * (b * closeMean (shiftLaw χ Λ β.toNNReal) β b).re) ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal ≤ 2 * closeAperture b := by
  obtain ⟨c₀, C, hc₀, -, h⟩ := angular_moments hχ
  refine ⟨c₀, hc₀, fun β Λ hβ hΛ hw b hb => ?_⟩
  have hϖ := closure_aperture_pos hb
  have hb0 : β.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  have := closure_shiftLaw_prob hχ hΛ hb0
  have hne : ¬ ‖b‖ = 1 := hb.ne
  have hmean : closeMean (shiftLaw χ Λ β.toNNReal) β b =
      ∫ y, closeGamma b (closePhase β y) ∂shiftLaw χ Λ β.toNNReal := by
    unfold closeMean
    simp only [hne, ↓reduceIte]
  have hcont : Measurable fun y : ℝ => closeGamma b (closePhase β y) := by
    unfold closeGamma closePhase
    fun_prop
  have hint : Integrable (fun y : ℝ => closeGamma b (closePhase β y))
      (shiftLaw χ Λ β.toNNReal) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (1 / (1 - ‖b‖)) (ae_of_all _ fun y => ?_)
    exact closure_gamma_norm_le hb (norm_closePhase hβ y)
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [closure_norm_U hb]
    have h1 := closure_gamma_norm_le hb hz
    have h0 : 0 < 1 - ‖b‖ := by linarith
    calc closeAperture b * ‖closeGamma b z‖ ≤ closeAperture b * (1 / (1 - ‖b‖)) := by gcongr
      _ = 1 + ‖b‖ := by rw [closeAperture]; field_simp; ring
  · rw [hmean]
    simp only [closeU]
    exact integral_const_mul _ _
  · have hpt : ∀ y, ‖closeU b (closePhase β y)‖ ^ 2 =
        closeAperture b * (1 + 2 * (b * closeGamma b (closePhase β y)).re) := by
      intro y
      rw [closure_norm_U hb, mul_pow, ← closure_gamma_sq hb (norm_closePhase hβ y)]
      ring
    simp only [hpt]
    rw [integral_const_mul, hmean]
    congr 1
    have hre : Integrable (fun y : ℝ => (b * closeGamma b (closePhase β y)).re)
        (shiftLaw χ Λ β.toNNReal) := (hint.const_mul b).re
    rw [integral_add (integrable_const _) (hre.const_mul 2), integral_const_mul, integral_const]
    have h2 : ∫ y, (b * closeGamma b (closePhase β y)).re ∂shiftLaw χ Λ β.toNNReal =
        (b * ∫ y, closeGamma b (closePhase β y) ∂shiftLaw χ Λ β.toNNReal).re := by
      rw [← integral_const_mul]
      exact integral_re (hint.const_mul b)
    rw [h2]
    simp
  · obtain ⟨-, -, h2, -⟩ := h β Λ hβ hΛ hw b hb
    have hpt : ∀ y, ‖closeU b (closePhase β y)‖ ^ 2 =
        closeAperture b ^ 2 * ‖closeGamma b (closePhase β y)‖ ^ 2 := by
      intro y
      rw [closure_norm_U hb, mul_pow]
    simp only [hpt]
    rw [integral_const_mul]
    calc closeAperture b ^ 2 * ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal
        ≤ closeAperture b ^ 2 * (2 / closeAperture b) := by gcongr
      _ = 2 * closeAperture b := by field_simp

section Instances

local notation "swapM" => (!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)

end Instances

end Anderson2D.Variation
