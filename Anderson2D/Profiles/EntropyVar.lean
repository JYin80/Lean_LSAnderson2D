module

public import Anderson2D.Profiles.GridBridge
public import Anderson2D.Profiles.LinkWeights
public import Anderson2D.Profiles.Sphere
public import Anderson2D.Profiles.SphereEnds
public import Anderson2D.Profiles.SphereDrift
public import Anderson2D.Profiles.InitialSelected
public import Anderson2D.Profiles.LocalAperture
public import Anderson2D.Variation.LogWeights
public import Anderson2D.Variation.Incident
public import Anderson2D.Sampling.Fourth
public import Anderson2D.Clock.Martingale
public import Anderson2D.Profiles.JumpVariance

public import Anderson2D.Profiles.EntropyCut
public import Anderson2D.Variation.SingleEntry

/-!
# The variance of the entropy, (43.18)–(43.20)

The entropy with general entry functions, entry functions smooth in `log q`, the bound (43.18)
on the square rate of the entropy, the linear clock bound (43.19) and its average (43.20) over
the cut weight.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- `ℋ(v) = Σ_{ik} W_{ik} v_{ik} L_{ik}(q_{ik})` with entry functions `L_{ik}` (§43.2.4).
-/
def entropyHL {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (v : ι → ι → ℝ)
    (Lf : ι → ι → ℝ → ℝ) : ℝ :=
  ∑ i, ∑ k, scatW S i k * v i k * Lf i k (wQ (scatW S) i k)

/-- An entry function of §43.2.4: continuous at `0` from the right, and the function
and its first two derivatives in `log q` are bounded by `ℓ`. -/
structure IsLogSmooth (ℓ : ℝ) (L : ℝ → ℝ) : Prop where
  /-- Continuous at `0` from the right. -/
  cont : ContinuousWithinAt L (Set.Ici 0) 0
  /-- Twice differentiable in `log q`. -/
  smooth : ContDiff ℝ 2 fun t => L (Real.exp t)
  /-- `|L| ≤ ℓ`. -/
  le : ∀ t, |L (Real.exp t)| ≤ ℓ
  /-- `|∂_{log q} L| ≤ ℓ`. -/
  le_deriv : ∀ t, |deriv (fun t => L (Real.exp t)) t| ≤ ℓ
  /-- `|∂²_{log q} L| ≤ ℓ`. -/
  le_deriv2 : ∀ t, |iteratedDeriv 2 (fun t => L (Real.exp t)) t| ≤ ℓ

/-! ### Matrix facts for a symmetric unitary `S`

The row and column sums of `W_{ik} = |B_{ik}|²`, the bound `α_j ≤ 4`, the norm of `x S` and the
measurability of the closure variable `U` of §41.1.2. -/

section MatrixFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `W_{ik} ≥ 0`. -/
private theorem ev_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem ev_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => ev_W_nonneg S i k

/-- `W_{ik} ≤ α_i`. -/
private theorem ev_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun k => scatW S i k) (fun k _ => ev_W_nonneg S i k)
    (Finset.mem_univ k)

omit [Fintype ι] in
/-- `W_{ki} = W_{ik}` for symmetric `S`. -/
private theorem ev_W_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    scatW S k i = scatW S i k := by
  have h := congrFun (congrFun hsym i) k
  rw [Matrix.transpose_apply] at h
  unfold scatW
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

omit [Fintype ι] in
/-- `B_{ki} = B_{ik}` for symmetric `S`. -/
private theorem ev_B_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    (S - 1) k i = (S - 1) i k := by
  have h := congrFun (congrFun hsym i) k
  rw [Matrix.transpose_apply] at h
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

/-- Column sums: `Σ_i W_{ij} = α_j` for symmetric `S`. -/
private theorem ev_col_sum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (j : ι) :
    ∑ i, scatW S i j = scatAlpha S j := by
  unfold scatAlpha
  exact Finset.sum_congr rfl fun i _ => ev_W_symm hsym j i

/-- `Σ_k S_{ik} conj(S_{lk}) = δ_{il}` for unitary `S`. -/
private theorem ev_unitary_rows {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i l : ι) :
    ∑ k, S i k * starRingEnd ℂ (S l k) = if i = l then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hS) i) l
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h

/-- `Σ_j |Σ_k x_k S_{kj}|² = Σ_k |x_k|²` for unitary `S`. -/
private theorem ev_vecMul_norm {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (x : ι → ℂ) :
    ∑ j, ‖∑ k, x k * S k j‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  have h1 : ∀ j, (∑ k, x k * S k j) * starRingEnd ℂ (∑ k, x k * S k j) =
      ∑ k, ∑ l, x k * starRingEnd ℂ (x l) * (S k j * starRingEnd ℂ (S l j)) := by
    intro j
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h2 : ∀ l, ∑ j, S k j * starRingEnd ℂ (S l j) = if k = l then 1 else 0 :=
    fun l => ev_unitary_rows hS k l
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `Σ_j |Σ_k x_k B_{kj}|² ≤ 4 Σ_k |x_k|²` for unitary `S`, `B = S − 1`. -/
private theorem ev_vecMul_B {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (x : ι → ℂ) :
    ∑ j, ‖∑ k, x k * (S - 1) k j‖ ^ 2 ≤ 4 * ∑ k, ‖x k‖ ^ 2 := by
  have h1 : ∀ j, ∑ k, x k * (S - 1) k j = (∑ k, x k * S k j) - x j := by
    intro j
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∀ j, ‖(∑ k, x k * S k j) - x j‖ ^ 2 ≤
      2 * ‖∑ k, x k * S k j‖ ^ 2 + 2 * ‖x j‖ ^ 2 := by
    intro j
    have := norm_sub_le (∑ k, x k * S k j) (x j)
    nlinarith [norm_nonneg ((∑ k, x k * S k j) - x j), norm_nonneg (∑ k, x k * S k j),
      norm_nonneg (x j), sq_nonneg (‖∑ k, x k * S k j‖ - ‖x j‖)]
  calc ∑ j, ‖∑ k, x k * (S - 1) k j‖ ^ 2
      ≤ ∑ j, (2 * ‖∑ k, x k * S k j‖ ^ 2 + 2 * ‖x j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => by rw [h1]; exact h2 j
    _ = 4 * ∑ k, ‖x k‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ev_vecMul_norm hS]
        ring

/-- `Σ_k |S_{jk}|² = 1` for unitary `S`. -/
private theorem ev_row_norm {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι) :
    ∑ k, ‖S j k‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  rw [ev_unitary_rows hS j j]
  simp

/-- `α_j ≤ 4` for unitary `S`. -/
private theorem ev_alpha_le_four {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι) :
    scatAlpha S j ≤ 4 := by
  rw [scatAlpha_eq hS j]
  have h1 : ‖S j j‖ ^ 2 ≤ 1 := by
    rw [← ev_row_norm hS j]
    exact Finset.single_le_sum (f := fun k => ‖S j k‖ ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h2 : ‖S j j‖ ≤ 1 := by nlinarith [norm_nonneg (S j j)]
  have h3 : -((S - 1) j j).re ≤ ‖(S - 1) j j‖ := by
    have := Complex.abs_re_le_norm ((S - 1) j j)
    have := neg_abs_le ((S - 1) j j).re
    linarith [neg_le_abs ((S - 1) j j).re]
  have h4 : ‖(S - 1) j j‖ ≤ 2 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    calc ‖S j j - 1‖ ≤ ‖S j j‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  linarith

/-- `σ_row > 0`, `σ_row ≤ α_j` and `(1 − p) α_j ≤ σ_row`. -/
private theorem ev_sigma_bounds {S : Matrix ι ι ℂ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {j : ι} (hσ : closeRowSigma S p j ≠ 0) :
    0 < closeRowSigma S p j ∧ closeRowSigma S p j ≤ scatAlpha S j ∧
      (1 - p) * scatAlpha S j ≤ closeRowSigma S p j := by
  have h1 := ev_W_le_alpha S j j
  have h0 := ev_W_nonneg S j j
  have hge : 0 ≤ closeRowSigma S p j := by
    unfold closeRowSigma; nlinarith [mul_nonneg hp0.le h0, mul_nonneg (sub_nonneg.2 hp1.le) h0]
  refine ⟨lt_of_le_of_ne hge (Ne.symm hσ), ?_, ?_⟩ <;> unfold closeRowSigma <;>
    nlinarith [mul_nonneg hp0.le h0, mul_nonneg hp0.le (sub_nonneg.2 h1)]

/-- `‖b₀‖ < 1` and `ϖ = p σ_row` when `σ_row ≠ 0`. -/
private theorem ev_b0_lt {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) :
    ‖closeB0 S p j‖ < 1 ∧ closeAperture (closeB0 S p j) = p * closeRowSigma S p j := by
  obtain ⟨-, -, hap, -⟩ := close_rank_one hS hsym hp0 hp j hσ (z := 1) (by simp)
  have hσp := (ev_sigma_bounds hp0 (by linarith) hσ).1
  refine ⟨?_, hap⟩
  have h1 : 0 < closeAperture (closeB0 S p j) := by rw [hap]; positivity
  unfold closeAperture at h1
  nlinarith [norm_nonneg (closeB0 S p j)]

omit [Fintype ι] [DecidableEq ι] in
/-- `y ↦ U(z(y))` is measurable. -/
private theorem ev_U_meas (b : ℂ) (β : ℝ) : Measurable fun y : ℝ => closeU b (closePhase β y) := by
  unfold closeU closeGamma closePhase
  fun_prop

/-- The shift law is a finite measure. -/
private theorem ev_shift_finite (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ Λ β) := by
  refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
  rw [shiftLaw, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- The real mass of the shift law is at most `1`. -/
private theorem ev_shift_real_le (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    (shiftLaw χ Λ β).real Set.univ ≤ 1 := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, shiftLaw, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

end MatrixFacts

/-! ### The linear part of one closure, (43.19) -/

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `|Σ_i a_i b_i|² ≤ (Σ_i |a_i|²)(Σ_i |b_i|²)`. -/
private theorem ev_cs (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  have h0 : 0 ≤ ‖∑ i, a i * b i‖ := norm_nonneg _
  calc ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

/-- `σ_row |X|² ≤ 2 Σ_i |Σ_k L̄_{ik} B_{jk}|²` for `X = Σ_{ik} L̄_{ik} c_{ik}`. -/
private theorem ev_X_bound {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) (Lm : Matrix ι ι ℂ) :
    closeRowSigma S p j * ‖∑ i, ∑ k, starRingEnd ℂ (Lm i k) * closeC S p j i k‖ ^ 2 ≤
      2 * ∑ i, ‖∑ k, starRingEnd ℂ (Lm i k) * (S - 1) j k‖ ^ 2 := by
  obtain ⟨hσp, -, hσα⟩ := ev_sigma_bounds hp0 (by linarith) hσ
  set σ := closeRowSigma S p j with hσdef
  set y : ι → ℂ := fun i => ∑ k, starRingEnd ℂ (Lm i k) * (S - 1) j k with hy
  have hX : ∑ i, ∑ k, starRingEnd ℂ (Lm i k) * closeC S p j i k =
      (∑ i, (S - 1) i j * y i) / (σ : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hy, closeC, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hcol : ∑ i, ‖(S - 1) i j‖ ^ 2 = scatAlpha S j := ev_col_sum hsym j
  have hcs := ev_cs (fun i => (S - 1) i j) y
  rw [hcol] at hcs
  rw [hX, norm_div, Complex.norm_real, Real.norm_of_nonneg hσp.le, div_pow]
  have hY : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hα0 := ev_alpha_nonneg S j
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have hα : scatAlpha S j ≤ 2 * σ := by nlinarith
  calc σ * ‖∑ i, (S - 1) i j * y i‖ ^ 2 ≤ σ * (scatAlpha S j * ∑ i, ‖y i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hσp.le
    _ ≤ σ * (2 * σ * ∑ i, ‖y i‖ ^ 2) := by gcongr
    _ = 2 * (∑ i, ‖y i‖ ^ 2) * σ ^ 2 := by ring

/-- One closing site of (43.19): `n 𝖤|2 Re(U X)|² ≤ 16 Σ_i |Σ_k L̄_{ik} B_{jk}|²`. -/
private theorem ev_lin_site {χ : ℝ → ℝ} {c₀ : ℝ}
    (hU : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ b : ℂ, ‖b‖ < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖closeU b z‖ ≤ 1 + ‖b‖) ∧
      ∫ y, closeU b (closePhase β y) ∂shiftLaw χ Λ β.toNNReal =
        (closeAperture b : ℂ) * closeMean (shiftLaw χ Λ β.toNNReal) β b ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal =
        closeAperture b * (1 + 2 * (b * closeMean (shiftLaw χ Λ β.toNNReal) β b).re) ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal ≤ 2 * closeAperture b)
    {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) (hw : β / Λ ≤ c₀) {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    (j : ι) {n : ℕ} (hn : (n : ℝ) * p ≤ 1) (Lm : Matrix ι ι ℂ) :
    (n : ℝ) * ∫ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) *
        closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k).re) ^ 2
        ∂shiftLaw χ Λ β.toNNReal ≤
      16 * ∑ i, ‖∑ k, starRingEnd ℂ (Lm i k) * (S - 1) j k‖ ^ 2 := by
  have hY : 0 ≤ ∑ i, ‖∑ k, starRingEnd ℂ (Lm i k) * (S - 1) j k‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  set X := ∑ i, ∑ k, starRingEnd ℂ (Lm i k) * closeC S p j i k with hXdef
  have hpt : ∀ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) *
      closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k).re) ^ 2 =
      (2 * (closeU (closeB0 S p j) (closePhase β y) * X).re) ^ 2 := by
    intro y
    congr 3
    rw [hXdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [hpt]
  by_cases hσ : closeRowSigma S p j = 0
  · have hX0 : X = 0 := by
      rw [hXdef]
      simp [closeC, hσ]
    have h0 : ∀ y, (2 * (closeU (closeB0 S p j) (closePhase β y) * X).re) ^ 2 = 0 := fun y => by
      simp [hX0]
    simp only [h0, integral_zero, mul_zero]
    positivity
  obtain ⟨hb, hap⟩ := ev_b0_lt hS hsym hp0 hp hσ
  obtain ⟨hUb, -, -, hU2⟩ := hU β Λ hβ hΛ hw _ hb
  have hfin := ev_shift_finite χ Λ β.toNNReal
  set U := fun y : ℝ => closeU (closeB0 S p j) (closePhase β y) with hUdef
  have hUm : Measurable U := ev_U_meas _ _
  have hUle : ∀ y, ‖U y‖ ≤ 2 := fun y =>
    (hUb _ (norm_closePhase hβ y)).trans (by linarith)
  have hUi : Integrable (fun y => ‖U y‖ ^ 2) (shiftLaw χ Λ β.toNNReal) := by
    refine Integrable.of_bound (hUm.norm.pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hUle y, norm_nonneg (U y)]
  have hpw : ∀ y, (2 * (U y * X).re) ^ 2 ≤ 4 * ‖X‖ ^ 2 * ‖U y‖ ^ 2 := by
    intro y
    have h1 : |(U y * X).re| ≤ ‖U y‖ * ‖X‖ := (Complex.abs_re_le_norm _).trans (norm_mul _ _).le
    have h2 : (U y * X).re ^ 2 ≤ (‖U y‖ * ‖X‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have hint : ∫ y, (2 * (U y * X).re) ^ 2 ∂shiftLaw χ Λ β.toNNReal ≤
      4 * ‖X‖ ^ 2 * (2 * (p * closeRowSigma S p j)) := by
    rw [← hap]
    calc ∫ y, (2 * (U y * X).re) ^ 2 ∂shiftLaw χ Λ β.toNNReal
        ≤ ∫ y, 4 * ‖X‖ ^ 2 * ‖U y‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal :=
          integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (hUi.const_mul _)
            (ae_of_all _ hpw)
      _ = 4 * ‖X‖ ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal := integral_const_mul _ _
      _ ≤ 4 * ‖X‖ ^ 2 * (2 * closeAperture (closeB0 S p j)) := by gcongr
  have hXb := ev_X_bound hsym hp0 hp hσ Lm
  have hσp := (ev_sigma_bounds hp0 (by linarith) hσ).1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * ∫ y, (2 * (U y * X).re) ^ 2 ∂shiftLaw χ Λ β.toNNReal
      ≤ (n : ℝ) * (4 * ‖X‖ ^ 2 * (2 * (p * closeRowSigma S p j))) :=
        mul_le_mul_of_nonneg_left hint hn0
    _ = 8 * ((n : ℝ) * p) * (closeRowSigma S p j * ‖X‖ ^ 2) := by ring
    _ ≤ 8 * 1 * (closeRowSigma S p j * ‖X‖ ^ 2) := by gcongr
    _ ≤ 16 * ∑ i, ‖∑ k, starRingEnd ℂ (Lm i k) * (S - 1) j k‖ ^ 2 := by linarith

end Linear

/-! ### Entry functions smooth in `log q`

For an entry function `L` with `IsLogSmooth ℓ L`, write `f(t) = L(e^t)`. Then `|L| ≤ ℓ` on
`[0, ∞)`, `L` is `ℓ`-Lipschitz in `log q`, `f'` is `ℓ`-Lipschitz, and `F_H(x) = x L(x/H)` has the
second order expansion `F_H(x') = F_H(x) + l D_H(x) + O(ℓ y)` of §43.2.4 with
`D_H(x) = f(t) + f'(t)`, `t = log(x/H)`, for `x' = |w + h|²`, `x = |w|²`, `y = |h|²` and
`l = 2 Re(w̄h)`. -/

section LogSmooth

variable {ℓ : ℝ} {L : ℝ → ℝ}

/-- `ℓ ≥ 0`. -/
private theorem ev_ls_nonneg (hL : IsLogSmooth ℓ L) : 0 ≤ ℓ := (abs_nonneg _).trans (hL.le 0)

/-- `t ↦ L(e^t)` is differentiable. -/
private theorem ev_ls_diff (hL : IsLogSmooth ℓ L) :
    Differentiable ℝ fun t => L (Real.exp t) :=
  hL.smooth.differentiable (by norm_num)

/-- The derivative of `t ↦ L(e^t)` is differentiable. -/
private theorem ev_ls_diff2 (hL : IsLogSmooth ℓ L) :
    Differentiable ℝ (deriv fun t => L (Real.exp t)) := by
  have h := hL.smooth
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h
  exact h.2.2.differentiable (by norm_num)

/-- `|L(q)| ≤ ℓ` for `q > 0`. -/
private theorem ev_ls_le_pos (hL : IsLogSmooth ℓ L) {q : ℝ} (hq : 0 < q) : |L q| ≤ ℓ := by
  have := hL.le (Real.log q)
  rwa [Real.exp_log hq] at this

/-- `|L(q)| ≤ ℓ` for `q ≥ 0`, by continuity at `0`. -/
private theorem ev_ls_le (hL : IsLogSmooth ℓ L) {q : ℝ} (hq : 0 ≤ q) : |L q| ≤ ℓ := by
  rcases hq.lt_or_eq with hq | rfl
  · exact ev_ls_le_pos hL hq
  have h1 : Filter.Tendsto L (𝓝[Set.Ioi 0] 0) (𝓝 (L 0)) :=
    hL.cont.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have h2 : Filter.Tendsto (fun q => |L q|) (𝓝[Set.Ioi 0] 0) (𝓝 (|L 0|)) := h1.abs
  exact le_of_tendsto h2 (eventually_nhdsWithin_of_forall fun q hq => ev_ls_le_pos hL hq)

/-- `|L(a') − L(a)| ≤ ℓ |log a' − log a|` for `a, a' > 0`. -/
private theorem ev_ls_lip (hL : IsLogSmooth ℓ L) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    |L a' - L a| ≤ ℓ * |Real.log a' - Real.log a| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := fun t => L (Real.exp t))
    (C := ℓ) (fun t _ => (ev_ls_diff hL) t) (fun t _ => by
      rw [Real.norm_eq_abs]; exact hL.le_deriv t) convex_univ (Set.mem_univ (Real.log a))
    (Set.mem_univ (Real.log a'))
  simp only [Real.exp_log ha, Real.exp_log ha', Real.norm_eq_abs] at h
  exact h

/-- `|f'(t') − f'(t)| ≤ ℓ |t' − t|`. -/
private theorem ev_ls_lip2 (hL : IsLogSmooth ℓ L) (t t' : ℝ) :
    |deriv (fun t => L (Real.exp t)) t' - deriv (fun t => L (Real.exp t)) t| ≤ ℓ * |t' - t| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (f := deriv fun t => L (Real.exp t)) (C := ℓ) (fun t _ => (ev_ls_diff2 hL) t)
    (fun s _ => by
      have h2 := hL.le_deriv2 s
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      rw [Real.norm_eq_abs]; exact h2) convex_univ (Set.mem_univ t) (Set.mem_univ t')
  simpa only [Real.norm_eq_abs] using h

/-- Taylor: `|f(t') − f(t) − (t' − t) f'(t)| ≤ ℓ (t' − t)²`. -/
private theorem ev_ls_taylor (hL : IsLogSmooth ℓ L) (t t' : ℝ) :
    |L (Real.exp t') - L (Real.exp t) - (t' - t) * deriv (fun t => L (Real.exp t)) t| ≤
      ℓ * (t' - t) ^ 2 := by
  set f : ℝ → ℝ := fun t => L (Real.exp t) with hf
  set c := deriv f t
  set g : ℝ → ℝ := fun s => f s - f t - (s - t) * c with hg
  have hgd : ∀ s, HasDerivAt g (deriv f s - c) s := by
    intro s
    have h1 : HasDerivAt f (deriv f s) s := ((ev_ls_diff hL) s).hasDerivAt
    have h2 : HasDerivAt (fun s => (s - t) * c) (1 * c) s :=
      ((hasDerivAt_id s).sub_const t).mul_const c
    have h3 := (h1.sub_const (f t)).sub h2
    rw [one_mul] at h3
    exact h3
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.uIcc t t') (f := g)
    (C := ℓ * |t' - t|) (fun s _ => (hgd s).differentiableAt)
    (fun s hs => by
      rw [(hgd s).deriv, Real.norm_eq_abs]
      exact (ev_ls_lip2 hL t s).trans
        (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hs) (ev_ls_nonneg hL)))
    (convex_uIcc t t') (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hgt : g t = 0 := by simp [hg]
  rw [hgt, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |L (Real.exp t') - L (Real.exp t) - (t' - t) * c| = |g t'| := rfl
    _ ≤ ℓ * |t' - t| * |t' - t| := h
    _ = ℓ * (t' - t) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `D_H(x) = f(log(x/H)) + f'(log(x/H))`, the coefficient of the linear part of the jump of
`F_H(x) = x L(x/H)` (§43.2.4). -/
def entropyVar_D (L : ℝ → ℝ) (H x : ℝ) : ℝ :=
  L (Real.exp (Real.log (x / H))) + deriv (fun t => L (Real.exp t)) (Real.log (x / H))

/-- `|D_H(x)| ≤ 2ℓ`. -/
private theorem ev_D_le (hL : IsLogSmooth ℓ L) (H x : ℝ) : |entropyVar_D L H x| ≤ 2 * ℓ := by
  unfold entropyVar_D
  have h1 := hL.le (Real.log (x / H))
  have h2 := hL.le_deriv (Real.log (x / H))
  calc _ ≤ |L (Real.exp (Real.log (x / H)))| +
        |deriv (fun t => L (Real.exp t)) (Real.log (x / H))| := abs_add_le _ _
    _ ≤ 2 * ℓ := by linarith

/-- `δ/x' ≤ log x' − log x ≤ δ/x` for `x, x' > 0`, `δ = x' − x`. -/
private theorem ev_log_sandwich {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') :
    (x' - x) / x' ≤ Real.log x' - Real.log x ∧ Real.log x' - Real.log x ≤ (x' - x) / x := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hx')
    rw [Real.log_div hx.ne' hx'.ne'] at h
    have : x / x' - 1 = -((x' - x) / x') := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx' hx)
    rw [Real.log_div hx'.ne' hx.ne'] at h
    have : x' / x - 1 = (x' - x) / x := by field_simp
    linarith

/-- The entry expansion: for `H > 0`, `x, y ≥ 0`, `l² ≤ 4xy` and `x' = x + l + y ≥ 0`,
`|x' L(x'/H) − x L(x/H) − l D_H(x)| ≤ 100 ℓ y`. -/
private theorem ev_entry_rem (hL : IsLogSmooth ℓ L) {H : ℝ} (hH : 0 < H) {x y l : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : l ^ 2 ≤ 4 * x * y) (hx' : 0 ≤ x + l + y) :
    |(x + l + y) * L ((x + l + y) / H) - x * L (x / H) - l * entropyVar_D L H x| ≤ 100 * ℓ * y := by
  have hℓ := ev_ls_nonneg hL
  have hD := ev_D_le hL H x
  set x' := x + l + y with hx'def
  rcases le_or_gt x (16 * y) with hxy | hxy
  · -- crude case `x ≤ 16 y`
    have hl8 : |l| ≤ 8 * y := by
      have : l ^ 2 ≤ (8 * y) ^ 2 := by nlinarith
      exact abs_le_of_sq_le_sq' this (by linarith) |> fun h => abs_le.2 h
    have h1 : |x' * L (x' / H)| ≤ ℓ * x' := by
      rw [abs_mul, abs_of_nonneg hx']
      have := ev_ls_le hL (div_nonneg hx' hH.le)
      nlinarith
    have h2 : |x * L (x / H)| ≤ ℓ * x := by
      rw [abs_mul, abs_of_nonneg hx]
      have := ev_ls_le hL (div_nonneg hx hH.le)
      nlinarith
    have h3 : |l * entropyVar_D L H x| ≤ 8 * y * (2 * ℓ) := by
      rw [abs_mul]; exact mul_le_mul hl8 hD (abs_nonneg _) (by linarith)
    have hx'25 : x' ≤ 25 * y := by
      have := le_abs_self l; rw [hx'def]; linarith
    calc |x' * L (x' / H) - x * L (x / H) - l * entropyVar_D L H x|
        ≤ |x' * L (x' / H)| + |x * L (x / H)| + |l * entropyVar_D L H x| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ ℓ * (25 * y) + ℓ * (16 * y) + 8 * y * (2 * ℓ) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left hx'25 hℓ)
          · exact h2.trans (mul_le_mul_of_nonneg_left hxy hℓ)
      _ ≤ 100 * ℓ * y := by nlinarith
  · -- main case `x > 16 y`
    have hxpos : 0 < x := by linarith
    have hlx : |l| ≤ x / 2 := by
      have : l ^ 2 ≤ (x / 2) ^ 2 := by nlinarith
      exact abs_le.2 (abs_le_of_sq_le_sq' this (by linarith))
    have hx'lo : x / 2 ≤ x' := by have := neg_abs_le l; rw [hx'def]; linarith
    have hx'hi : x' ≤ 2 * x := by have := le_abs_self l; rw [hx'def]; linarith
    have hx'pos : 0 < x' := by linarith
    set δ := x' - x with hδ
    have hδl : δ = l + y := by rw [hδ, hx'def]; ring
    have hδ2 : δ ^ 2 ≤ 9 * x * y := by
      rw [hδl]; nlinarith [sq_nonneg (l - y)]
    set t := Real.log (x / H)
    set t' := Real.log (x' / H)
    have htt : t' - t = Real.log x' - Real.log x := by
      simp only [t, t', Real.log_div hxpos.ne' hH.ne', Real.log_div hx'pos.ne' hH.ne']; ring
    obtain ⟨hlo, hhi⟩ := ev_log_sandwich hxpos hx'pos
    have hlamlo : δ / x' ≤ t' - t := by rw [htt]; exact hlo
    have hlamhi : t' - t ≤ δ / x := by rw [htt]; exact hhi
    -- `|λ| ≤ 2|δ|/x`
    have hlamabs : (t' - t) ^ 2 ≤ 4 * δ ^ 2 / x ^ 2 := by
      have h1 : |δ / x'| ≤ 2 * |δ| / x := by
        rw [abs_div, abs_of_pos hx'pos, div_le_div_iff₀ hx'pos hxpos]
        nlinarith [abs_nonneg δ]
      have h2 : |δ / x| ≤ 2 * |δ| / x := by
        rw [abs_div, abs_of_pos hxpos]
        exact div_le_div_of_nonneg_right (by linarith [abs_nonneg δ]) hxpos.le
      have h3 : |(t' - t)| ≤ 2 * |δ| / x := by
        rcases le_or_gt 0 (t' - t) with h | h
        · rw [abs_of_nonneg h]; exact hlamhi.trans ((le_abs_self _).trans h2)
        · rw [abs_of_neg h]; have := neg_abs_le (δ / x'); linarith
      calc (t' - t) ^ 2 = |(t' - t)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |δ| / x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = 4 * δ ^ 2 / x ^ 2 := by rw [div_pow, mul_pow, sq_abs]; norm_num
    -- `0 ≤ x'λ − δ ≤ δ²/x`
    have hφ0 : 0 ≤ x' * (t' - t) - δ := by
      have := mul_le_mul_of_nonneg_left hlamlo hx'pos.le
      rw [mul_div_cancel₀ _ hx'pos.ne'] at this; linarith
    have hφ1 : x' * (t' - t) - δ ≤ δ ^ 2 / x := by
      have := mul_le_mul_of_nonneg_left hlamhi hx'pos.le
      have e : x' * (δ / x) - δ = δ ^ 2 / x := by rw [hδ]; field_simp
      linarith
    -- the decomposition
    have hLx : L (x / H) = L (Real.exp t) := by rw [Real.exp_log (div_pos hxpos hH)]
    have hLx' : L (x' / H) = L (Real.exp t') := by rw [Real.exp_log (div_pos hx'pos hH)]
    set f0 := L (Real.exp t)
    set f1 := L (Real.exp t')
    set d0 := deriv (fun t => L (Real.exp t)) t
    have hDe : entropyVar_D L H x = f0 + d0 := rfl
    have hdec : x' * f1 - x * f0 - l * (f0 + d0) =
        x' * (f1 - f0 - (t' - t) * d0) + y * f0 + d0 * (x' * (t' - t) - δ) + d0 * y := by
      rw [hδl]; ring
    have hT := ev_ls_taylor hL t t'
    have hf0 : |f0| ≤ ℓ := hL.le t
    have hd0 : |d0| ≤ ℓ := hL.le_deriv t
    rw [hLx, hLx', hDe, hdec]
    have e1 : |x' * (f1 - f0 - (t' - t) * d0)| ≤ 2 * x * (ℓ * (4 * δ ^ 2 / x ^ 2)) := by
      rw [abs_mul, abs_of_pos hx'pos]
      exact mul_le_mul hx'hi (hT.trans (mul_le_mul_of_nonneg_left hlamabs hℓ)) (abs_nonneg _)
        (by linarith)
    have e1' : 2 * x * (ℓ * (4 * δ ^ 2 / x ^ 2)) ≤ 72 * ℓ * y := by
      have : 2 * x * (ℓ * (4 * δ ^ 2 / x ^ 2)) = 8 * ℓ * (δ ^ 2 / x) := by
        field_simp
        ring
      rw [this]
      have : δ ^ 2 / x ≤ 9 * y := by
        rw [div_le_iff₀ hxpos]; linarith
      nlinarith
    have e2 : |y * f0| ≤ ℓ * y := by
      rw [abs_mul, abs_of_nonneg hy]; nlinarith
    have e3 : |d0 * (x' * (t' - t) - δ)| ≤ ℓ * (9 * y) := by
      rw [abs_mul, abs_of_nonneg hφ0]
      have : δ ^ 2 / x ≤ 9 * y := by rw [div_le_iff₀ hxpos]; linarith
      exact mul_le_mul hd0 (hφ1.trans this) hφ0 hℓ
    have e4 : |d0 * y| ≤ ℓ * y := by
      rw [abs_mul, abs_of_nonneg hy]; nlinarith
    calc |x' * (f1 - f0 - (t' - t) * d0) + y * f0 + d0 * (x' * (t' - t) - δ) + d0 * y|
        ≤ |x' * (f1 - f0 - (t' - t) * d0)| + |y * f0| + |d0 * (x' * (t' - t) - δ)| + |d0 * y| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ 72 * ℓ * y + ℓ * y + ℓ * (9 * y) + ℓ * y :=
          add_le_add (add_le_add (add_le_add (e1.trans e1') e2) e3) e4
      _ = 83 * (ℓ * y) := by ring
      _ ≤ 100 * (ℓ * y) := by have := mul_nonneg hℓ hy; linarith
      _ = 100 * ℓ * y := by ring

end LogSmooth

/-! ### One entry of one closure

The jump of one entry `W_{ik} L_{ik}(q_{ik})` at a closure, split as in §43.2.4 into the linear
part `2 Re(B̄_{ik} U c_{ik}) D(W_{ik})`, the quadratic error, the denominators `H_i H_k` and the
factors `ν_i ν_k`. -/

section Entry

variable {ℓ : ℝ} {L : ℝ → ℝ}

/-- `|B + h|² = |B|² + 2 Re(B̄h) + |h|²`. -/
private theorem ev_norm_add_sq (B h : ℂ) :
    ‖B + h‖ ^ 2 = ‖B‖ ^ 2 + 2 * (starRingEnd ℂ B * h).re + ‖h‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `(2 Re(B̄h))² ≤ 4|B|²|h|²`. -/
private theorem ev_re_sq_le (B h : ℂ) :
    (2 * (starRingEnd ℂ B * h).re) ^ 2 ≤ 4 * ‖B‖ ^ 2 * ‖h‖ ^ 2 := by
  have h1 : |(starRingEnd ℂ B * h).re| ≤ ‖B‖ * ‖h‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 : (starRingEnd ℂ B * h).re ^ 2 ≤ (‖B‖ * ‖h‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

/-- `|log H| ≤ 2|H − 1|` for `H ≥ 1/2`. -/
private theorem ev_log_le_two {H : ℝ} (hH : 1 / 2 ≤ H) : |Real.log H| ≤ 2 * |H - 1| := by
  have hpos : 0 < H := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 : 1 - 1 / H ≤ Real.log H := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at this
    rw [one_div]; linarith
  have h3 : -(2 * |H - 1|) ≤ 1 - 1 / H := by
    have e : 1 - 1 / H = (H - 1) / H := by field_simp
    rw [e, le_div_iff₀ hpos]
    rcases le_or_gt 1 H with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_neg (by linarith)]; nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self (H - 1), abs_nonneg (H - 1)]

/-- Restoring the denominators: for `H_i, H_k ≥ 0` with `|1 − H_i| ≤ ε_i`, `|1 − H_k| ≤ ε_k`,
`|L(a/(H H_i H_k)) − L(a/H)| ≤ 8ℓ(ε_i + ε_k)`. -/
private theorem ev_denom (hL : IsLogSmooth ℓ L) {H Hi Hk εi εk : ℝ} (hH : 0 < H)
    (hHi : 0 ≤ Hi) (hHk : 0 ≤ Hk) (hεi : |1 - Hi| ≤ εi) (hεk : |1 - Hk| ≤ εk) {a : ℝ}
    (ha : 0 ≤ a) : |L (a / (H * (Hi * Hk))) - L (a / H)| ≤ ℓ * (8 * (εi + εk)) := by
  have hℓ := ev_ls_nonneg hL
  have hεi0 : 0 ≤ εi := (abs_nonneg _).trans hεi
  have hεk0 : 0 ≤ εk := (abs_nonneg _).trans hεk
  have hglob : |L (a / (H * (Hi * Hk))) - L (a / H)| ≤ 2 * ℓ := by
    have h1 := ev_ls_le hL (div_nonneg ha (mul_nonneg hH.le (mul_nonneg hHi hHk)))
    have h2 := ev_ls_le hL (div_nonneg ha hH.le)
    calc _ ≤ |L (a / (H * (Hi * Hk)))| + |L (a / H)| := abs_sub _ _
      _ ≤ 2 * ℓ := by linarith
  by_cases hsmall : εi ≤ 1 / 2 ∧ εk ≤ 1 / 2
  · obtain ⟨hi, hk⟩ := hsmall
    have hHi2 : 1 / 2 ≤ Hi := by have := abs_le.1 hεi; linarith [this.2]
    have hHk2 : 1 / 2 ≤ Hk := by have := abs_le.1 hεk; linarith [this.2]
    rcases ha.lt_or_eq with ha | rfl
    · have hHipos : 0 < Hi := by linarith
      have hHkpos : 0 < Hk := by linarith
      have h := ev_ls_lip hL (div_pos ha hH) (div_pos ha (mul_pos hH (mul_pos hHipos hHkpos)))
      rw [Real.log_div ha.ne' (mul_pos hH (mul_pos hHipos hHkpos)).ne',
        Real.log_div ha.ne' hH.ne', Real.log_mul hH.ne' (mul_pos hHipos hHkpos).ne',
        Real.log_mul hHipos.ne' hHkpos.ne'] at h
      have e : Real.log a - (Real.log H + (Real.log Hi + Real.log Hk)) -
          (Real.log a - Real.log H) = -(Real.log Hi + Real.log Hk) := by ring
      rw [e, abs_neg] at h
      have l1 := ev_log_le_two hHi2
      have l2 := ev_log_le_two hHk2
      rw [abs_sub_comm] at hεi hεk
      calc _ ≤ ℓ * |Real.log Hi + Real.log Hk| := h
        _ ≤ ℓ * (|Real.log Hi| + |Real.log Hk|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hℓ
        _ ≤ ℓ * (8 * (εi + εk)) := by
          apply mul_le_mul_of_nonneg_left _ hℓ; linarith
    · simp only [zero_div, sub_self, abs_zero]; positivity
  · refine hglob.trans ?_
    rw [not_and_or, not_le, not_le] at hsmall
    rcases hsmall with h | h <;> nlinarith

/-- The jump of one entry: with `x = |B|²`, `y = |h|²`, `l = 2 Re(B̄h)`, `x' = |B + h|²`,
`|ν x' L(x'/(H g)) − x L(x/H) − l D_H(x)| ≤ ℓ(e(2x + 2y) + 2xm + 104y)`, if `|1 − ν| ≤ e`,
`g ≥ 0` and the denominator change is at most `ℓ m`. -/
private theorem ev_entry_total (hL : IsLogSmooth ℓ L) {H : ℝ} (hH : 0 < H) (B h : ℂ)
    {ν g m e : ℝ} (hνe : |1 - ν| ≤ e) (hg : 0 ≤ g)
    (hm : ∀ a, 0 ≤ a → |L (a / (H * g)) - L (a / H)| ≤ ℓ * m) :
    |ν * ‖B + h‖ ^ 2 * L (‖B + h‖ ^ 2 / (H * g)) - ‖B‖ ^ 2 * L (‖B‖ ^ 2 / H) -
        2 * (starRingEnd ℂ B * h).re * entropyVar_D L H (‖B‖ ^ 2)| ≤
      ℓ * (e * (2 * ‖B‖ ^ 2 + 2 * ‖h‖ ^ 2) + 2 * ‖B‖ ^ 2 * m + 104 * ‖h‖ ^ 2) := by
  have hℓ := ev_ls_nonneg hL
  set x := ‖B‖ ^ 2 with hx
  set y := ‖h‖ ^ 2 with hy
  set l := 2 * (starRingEnd ℂ B * h).re with hl
  set x' := ‖B + h‖ ^ 2 with hx'
  have hx0 : 0 ≤ x := sq_nonneg _
  have hy0 : 0 ≤ y := sq_nonneg _
  have hx'0 : 0 ≤ x' := sq_nonneg _
  have hsum : x' = x + l + y := ev_norm_add_sq B h
  have hl2 : l ^ 2 ≤ 4 * x * y := ev_re_sq_le B h
  have hx'le : x' ≤ 2 * x + 2 * y := by
    rw [hsum]; nlinarith [sq_nonneg (l / 2 - y), sq_nonneg (x - y)]
  have hrem := ev_entry_rem hL hH hx0 hy0 hl2 (hsum ▸ hx'0)
  rw [← hsum] at hrem
  have hq0 : 0 ≤ x' / (H * g) := div_nonneg hx'0 (mul_nonneg hH.le hg)
  have hLq := ev_ls_le hL hq0
  have hdec : ν * x' * L (x' / (H * g)) - x * L (x / H) - l * entropyVar_D L H x =
      (ν - 1) * x' * L (x' / (H * g)) + x' * (L (x' / (H * g)) - L (x' / H)) +
        (x' * L (x' / H) - x * L (x / H) - l * entropyVar_D L H x) := by ring
  rw [hdec]
  have t1 : |(ν - 1) * x' * L (x' / (H * g))| ≤ e * (2 * x + 2 * y) * ℓ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx'0, abs_sub_comm]
    have he : 0 ≤ e := (abs_nonneg _).trans hνe
    exact mul_le_mul (mul_le_mul hνe hx'le hx'0 he) hLq (abs_nonneg _)
      (mul_nonneg he (by linarith))
  have t2 : |x' * (L (x' / (H * g)) - L (x' / H))| ≤ ℓ * (2 * x * m + 4 * y) := by
    rw [abs_mul, abs_of_nonneg hx'0]
    have hD1 := hm x' hx'0
    have hD2 : |L (x' / (H * g)) - L (x' / H)| ≤ 2 * ℓ := by
      have := ev_ls_le hL (div_nonneg hx'0 hH.le)
      calc _ ≤ |L (x' / (H * g))| + |L (x' / H)| := abs_sub _ _
        _ ≤ 2 * ℓ := by linarith
    have hm0 : 0 ≤ ℓ * m := (abs_nonneg _).trans (hm 0 le_rfl)
    have hA := abs_nonneg (L (x' / (H * g)) - L (x' / H))
    calc x' * |L (x' / (H * g)) - L (x' / H)|
        ≤ (2 * x + 2 * y) * |L (x' / (H * g)) - L (x' / H)| :=
          mul_le_mul_of_nonneg_right hx'le hA
      _ = (2 * x) * |L (x' / (H * g)) - L (x' / H)| +
          (2 * y) * |L (x' / (H * g)) - L (x' / H)| := by ring
      _ ≤ (2 * x) * (ℓ * m) + (2 * y) * (2 * ℓ) := by gcongr
      _ = ℓ * (2 * x * m + 4 * y) := by ring
  calc _ ≤ |(ν - 1) * x' * L (x' / (H * g))| + |x' * (L (x' / (H * g)) - L (x' / H))| +
        |x' * L (x' / H) - x * L (x / H) - l * entropyVar_D L H x| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ e * (2 * x + 2 * y) * ℓ + ℓ * (2 * x * m + 4 * y) + 100 * ℓ * y := by
        gcongr
    _ = ℓ * (e * (2 * x + 2 * y) + 2 * x * m + 104 * y) := by ring

end Entry

/-! ### The jump of `ℋ(v)` at one closure

The data `T_j`, `H_j^*`, `I_j` of §43.2.4 at the closing site `j`, the coefficient matrix
`𝖫_{ik} = v_{ik} B_{ik} F'_{α_i α_k}(W_{ik})` of the linear part, and the pointwise bound on the
remainder `C ℓ(|U|² Σ v|c|² + |U| H_j^* + p I_j)`. -/

section Jump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `T_j = Σ_{ik} P_{ji} P_{jk} v_{ik}`. -/
def entropyVar_T (S : Matrix ι ι ℂ) (v : ι → ι → ℝ) (j : ι) : ℝ :=
  ∑ i, ∑ k, scatP S j i * scatP S j k * v i k

/-- `H_j^* = Σ_{ik} v_{ik} W_{ik} (q_{ij} + q_{kj})`. -/
def entropyVar_Hs (S : Matrix ι ι ℂ) (v : ι → ι → ℝ) (j : ι) : ℝ :=
  ∑ i, ∑ k, v i k * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j)

/-- `I_j = Σ_k W_{jk} v_{jk} + Σ_i W_{ij} v_{ij}`. -/
def entropyVar_I (S : Matrix ι ι ℂ) (v : ι → ι → ℝ) (j : ι) : ℝ :=
  (∑ k, scatW S j k * v j k) + ∑ i, scatW S i j * v i j

/-- The coefficient matrix `𝖫_{ik} = v_{ik} D_{α_i α_k}(W_{ik}) B_{ik}` of the linear part. -/
def entropyVar_Lm (S : Matrix ι ι ℂ) (v : ι → ι → ℝ) (Lf : ι → ι → ℝ → ℝ) : Matrix ι ι ℂ :=
  fun i k => ((v i k * entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) : ℝ) :
      ℂ) *
    (S - 1) i k

omit [Fintype ι] in
/-- `|1 − ν_i ν_k| ≤ p(1_{i=j} + 1_{k=j})`. -/
private theorem ev_nu_prod {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j i k : ι) :
    |1 - closeNu p j i * closeNu p j k| ≤
      p * ((if i = j then 1 else 0) + (if k = j then 1 else 0)) := by
  unfold closeNu
  by_cases hi : i = j <;> by_cases hk : k = j <;> simp only [hi, hk, ite_true, ite_false] <;>
    rw [abs_le] <;> constructor <;> nlinarith

omit [Fintype ι] in
/-- `0 < ν_i` for `p < 1`. -/
private theorem ev_nu_pos {p : ℝ} (hp1 : p < 1) (j i : ι) : 0 < closeNu p j i := by
  unfold closeNu; split_ifs <;> linarith

omit [Fintype ι] in
/-- `(1 + X) − 1 = X`. -/
private theorem ev_one_add_sub (X : Matrix ι ι ℂ) : (1 + X) - 1 = X := by abel

/-- The pointwise bound for one entry of one closure at `j`. -/
private theorem ev_jump_entry {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (hS' : 1 + closeNew S p j z ∈ unitaryGroup ι ℂ) {ℓ : ℝ} {L : ℝ → ℝ}
    (hL : IsLogSmooth ℓ L) (i k : ι) :
    |scatW (1 + closeNew S p j z) i k * L (wQ (scatW (1 + closeNew S p j z)) i k) -
        scatW S i k * L (wQ (scatW S) i k) -
        2 * (starRingEnd ℂ ((S - 1) i k) * (closeU (closeB0 S p j) z * closeC S p j i k)).re *
          entropyVar_D L (scatAlpha S i * scatAlpha S k) (scatW S i k)| ≤
      105 * ℓ * (‖closeU (closeB0 S p j) z‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 +
        ‖closeU (closeB0 S p j) z‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) +
        p * scatW S i k * ((if i = j then 1 else 0) + (if k = j then 1 else 0))) := by
  have hℓ := ev_ls_nonneg hL
  have hp1 : p < 1 := by linarith
  set U := closeU (closeB0 S p j) z with hU
  obtain ⟨hentry, hdiag, -, -, hqv, hHnn⟩ := close_rank_one hS hsym hp0 hp j hσ hz
  have hW0 := ev_W_nonneg S i k
  have hq0 : ∀ a b, 0 ≤ wQ (scatW S) a b := fun a b => by
    unfold wQ wAlpha
    exact div_nonneg (ev_W_nonneg S a b) (mul_nonneg (ev_alpha_nonneg S a) (ev_alpha_nonneg S b))
  have hRHS : 0 ≤ ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 +
      ‖U‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) +
      p * scatW S i k * ((if i = j then 1 else 0) + (if k = j then 1 else 0)) := by
    have : (0 : ℝ) ≤ (if i = j then 1 else 0) + (if k = j then 1 else 0) := by
      split_ifs <;> norm_num
    have := hq0 i j; have := hq0 k j
    positivity
  -- the new weights
  have hW' : scatW (1 + closeNew S p j z) i k =
      closeNu p j i * closeNu p j k * ‖(S - 1) i k + U * closeC S p j i k‖ ^ 2 := by
    unfold scatW
    rw [ev_one_add_sub, hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (mul_nonneg (ev_nu_pos hp1 j i).le (ev_nu_pos hp1 j k).le)]
  have hα' : ∀ a, scatAlpha (1 + closeNew S p j z) a =
      closeNu p j a * scatAlpha S a * closeHfac S p j a U := by
    intro a
    rw [scatAlpha_eq hS' a, ev_one_add_sub, hdiag a]
  have hq' : wQ (scatW (1 + closeNew S p j z)) i k =
      ‖(S - 1) i k + U * closeC S p j i k‖ ^ 2 /
        (scatAlpha S i * scatAlpha S k * (closeHfac S p j i U * closeHfac S p j k U)) := by
    have e1 : wAlpha (scatW (1 + closeNew S p j z)) i = scatAlpha (1 + closeNew S p j z) i := rfl
    have e2 : wAlpha (scatW (1 + closeNew S p j z)) k = scatAlpha (1 + closeNew S p j z) k := rfl
    unfold wQ
    rw [e1, e2, hα', hα', hW']
    have hν : closeNu p j i * closeNu p j k ≠ 0 :=
      mul_ne_zero (ev_nu_pos hp1 j i).ne' (ev_nu_pos hp1 j k).ne'
    rw [show closeNu p j i * scatAlpha S i * closeHfac S p j i U *
        (closeNu p j k * scatAlpha S k * closeHfac S p j k U) =
        (closeNu p j i * closeNu p j k) *
          (scatAlpha S i * scatAlpha S k * (closeHfac S p j i U * closeHfac S p j k U)) by ring,
      mul_div_mul_left _ _ hν]
  have hq : wQ (scatW S) i k = scatW S i k / (scatAlpha S i * scatAlpha S k) := rfl
  rw [hW', hq', hq]
  by_cases hα : scatAlpha S i = 0 ∨ scatAlpha S k = 0
  · -- a zero row: `B_{ik} = 0` and `c_{ik} = 0`
    have hB : (S - 1) i k = 0 ∧ closeC S p j i k = 0 := by
      have hrow : ∀ a b, scatAlpha S a = 0 → (S - 1) a b = 0 := fun a b h => by
        have h1 := ev_W_le_alpha S a b
        have h0 := ev_W_nonneg S a b
        have h2 : scatW S a b = 0 := by linarith
        unfold scatW at h2
        exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
      rcases hα with h | h
      · exact ⟨hrow i k h, by simp [closeC, hrow i j h]⟩
      · refine ⟨by rw [← ev_B_symm hsym]; exact hrow k i h, ?_⟩
        have hjk : (S - 1) j k = 0 := by rw [ev_B_symm hsym k j]; exact hrow k j h
        simp [closeC, hjk]
    have hW : scatW S i k = 0 := by unfold scatW; rw [hB.1]; simp
    rw [hB.1, hB.2, hW]
    simp only [mul_zero, add_zero, norm_zero, zero_div, map_zero, zero_mul, Complex.zero_re,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero]
    positivity
  rw [not_or] at hα
  have hH : 0 < scatAlpha S i * scatAlpha S k :=
    mul_pos (lt_of_le_of_ne (ev_alpha_nonneg S i) (Ne.symm hα.1))
      (lt_of_le_of_ne (ev_alpha_nonneg S k) (Ne.symm hα.2))
  -- the denominators
  have hε : ∀ a, |1 - closeHfac S p j a U| ≤ 4 * ‖U‖ * wQ (scatW S) a j := by
    intro a
    obtain ⟨-, h2⟩ := hqv a
    have hv : ‖closeV S p j a‖ ≤ 2 * wQ (scatW S) a j := by nlinarith [norm_nonneg (closeV S p j a)]
    unfold closeHfac
    rw [sub_sub_cancel, abs_mul, abs_two]
    have := (Complex.abs_re_le_norm (U * closeV S p j a)).trans (norm_mul _ _).le
    nlinarith [norm_nonneg U]
  have hm : ∀ a, 0 ≤ a → |L (a / (scatAlpha S i * scatAlpha S k *
      (closeHfac S p j i U * closeHfac S p j k U))) - L (a / (scatAlpha S i * scatAlpha S k))| ≤
      ℓ * (8 * (4 * ‖U‖ * wQ (scatW S) i j + 4 * ‖U‖ * wQ (scatW S) k j)) :=
    fun a ha => ev_denom hL hH (hHnn i) (hHnn k) (hε i) (hε k) ha
  have hT := ev_entry_total hL hH ((S - 1) i k) (U * closeC S p j i k)
    (ev_nu_prod hp0.le hp1.le j i k) (mul_nonneg (hHnn i) (hHnn k)) hm
  have hWB : scatW S i k = ‖(S - 1) i k‖ ^ 2 := rfl
  rw [hWB]
  refine hT.trans ?_
  rw [hWB] at hRHS
  set x := ‖(S - 1) i k‖ ^ 2
  set e := p * ((if i = j then (1 : ℝ) else 0) + (if k = j then 1 else 0)) with he
  have he0 : 0 ≤ e := by rw [he]; split_ifs <;> positivity
  have he1 : e ≤ 1 / 16 := by rw [he]; split_ifs <;> linarith
  have hx0 : 0 ≤ x := sq_nonneg _
  have hy : ‖U * closeC S p j i k‖ ^ 2 = ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 := by
    rw [norm_mul, mul_pow]
  rw [hy]
  have hy0 : 0 ≤ ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 := by positivity
  have hqU : 0 ≤ ‖U‖ * x * (wQ (scatW S) i j + wQ (scatW S) k j) := by
    have := hq0 i j; have := hq0 k j; positivity
  have hpe : p * x * ((if i = j then (1 : ℝ) else 0) + (if k = j then 1 else 0)) = e * x := by
    rw [he]; ring
  rw [hpe]
  have hex : 0 ≤ e * x := mul_nonneg he0 hx0
  have h1 : e * (2 * ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2) ≤ ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 := by
    nlinarith
  calc ℓ * (e * (2 * x + 2 * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) +
        2 * x * (8 * (4 * ‖U‖ * wQ (scatW S) i j + 4 * ‖U‖ * wQ (scatW S) k j)) +
        104 * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2))
      = ℓ * (2 * (e * x) + e * (2 * ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2) +
        64 * (‖U‖ * x * (wQ (scatW S) i j + wQ (scatW S) k j)) +
        104 * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) := by ring
    _ ≤ ℓ * (105 * (e * x) + 105 * (‖U‖ * x * (wQ (scatW S) i j + wQ (scatW S) k j)) +
        105 * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hℓ; linarith
    _ = 105 * ℓ * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 +
        ‖U‖ * x * (wQ (scatW S) i j + wQ (scatW S) k j) + e * x) := by ring

end Jump

/-! ### Sums over the entries

The pointwise remainder of the whole jump, and the bounds `Σ v|c|² ≤ 2T_j`, `T_j ≤ v_*`,
`H_j^* ≤ 2v_*`, `I_j ≤ 2v_*α_j`, `Σ_j α_j H_j^* ≤ 2d(v)`, `Σ_j I_j = 2d(v)` of §43.2.4. -/

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The jump of `ℋ(v)` at one closure minus its linear part `2 Re Σ 𝖫̄ U c`. -/
private theorem ev_jump_pt {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (hS' : 1 + closeNew S p j z ∈ unitaryGroup ι ℂ) {ℓ : ℝ}
    {v : ι → ι → ℝ} {Lf : ι → ι → ℝ → ℝ} (hv : ∀ i k, 0 ≤ v i k)
    (hL : ∀ i k, IsLogSmooth ℓ (Lf i k)) :
    |entropyHL (1 + closeNew S p j z) v Lf - entropyHL S v Lf -
        2 * (∑ i, ∑ k, starRingEnd ℂ (entropyVar_Lm S v Lf i k) * closeU (closeB0 S p j) z *
          closeC S p j i k).re| ≤
      105 * ℓ * (‖closeU (closeB0 S p j) z‖ ^ 2 * (∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2) +
        ‖closeU (closeB0 S p j) z‖ * entropyVar_Hs S v j + p * entropyVar_I S v j) := by
  set U := closeU (closeB0 S p j) z with hU
  set E : ι → ι → ℝ := fun i k =>
    scatW (1 + closeNew S p j z) i k * Lf i k (wQ (scatW (1 + closeNew S p j z)) i k) -
      scatW S i k * Lf i k (wQ (scatW S) i k) -
      2 * (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)).re *
        entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) with hE
  have hlin : 2 * (∑ i, ∑ k, starRingEnd ℂ (entropyVar_Lm S v Lf i k) * U * closeC S p j i k).re =
      ∑ i, ∑ k, v i k * (2 * (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)).re *
        entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k)) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [entropyVar_Lm, map_mul, Complex.conj_ofReal]
    rw [show (((v i k * entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) : ℝ)
        : ℂ) *
        starRingEnd ℂ ((S - 1) i k)) * U * closeC S p j i k =
        ((v i k * entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) : ℝ) : ℂ) *
          (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)) by ring,
      Complex.re_ofReal_mul]
    ring
  have hsplit : entropyHL (1 + closeNew S p j z) v Lf - entropyHL S v Lf -
      ∑ i, ∑ k, v i k * (2 * (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)).re *
        entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k)) =
      ∑ i, ∑ k, v i k * E i k := by
    unfold entropyHL
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hE]
    ring
  rw [hlin, hsplit]
  have hent := fun i k => ev_jump_entry hS hsym hp0 hp hσ hz hS' (hL i k) i k
  have hI : ∑ i, ∑ k, v i k * (105 * ℓ * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 +
        ‖U‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) +
        p * scatW S i k * ((if i = j then 1 else 0) + (if k = j then 1 else 0)))) =
      105 * ℓ * (‖U‖ ^ 2 * (∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2) +
        ‖U‖ * entropyVar_Hs S v j + p * entropyVar_I S v j) := by
    have h1 : ∑ i, ∑ k, v i k * (p * scatW S i k *
        ((if i = j then (1 : ℝ) else 0) + (if k = j then 1 else 0))) = p * entropyVar_I S v j := by
      have ha : ∀ i, ∑ k, v i k * (p * scatW S i k *
          ((if i = j then (1 : ℝ) else 0) + (if k = j then 1 else 0))) =
          p * ((if i = j then ∑ k, scatW S j k * v j k else 0) + scatW S i j * v i j) := by
        intro i
        by_cases hi : i = j
        · subst hi
          simp only [ite_true]
          have e : ∀ k, v i k * (p * scatW S i k * (1 + if k = i then (1 : ℝ) else 0)) =
              p * (scatW S i k * v i k) + (if k = i then p * (scatW S i i * v i i) else 0) := by
            intro k
            by_cases hk : k = i
            · subst hk; simp; ring
            · simp [hk]; ring
          rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_ite_eq',
            ← Finset.mul_sum]
          simp only [Finset.mem_univ, ite_true]
          ring
        · simp only [hi, ite_false, zero_add]
          rw [Finset.sum_eq_single j]
          · simp; ring
          · intro k _ hk; simp [hk]
          · simp
      simp only [ha]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [entropyVar_I]
    have h2 : ∑ i, ∑ k, v i k * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2) =
        ‖U‖ ^ 2 * ∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have h3 : ∑ i, ∑ k, v i k * (‖U‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j)) =
        ‖U‖ * entropyVar_Hs S v j := by
      rw [entropyVar_Hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    calc _ = ∑ i, ∑ k, (105 * ℓ * (v i k * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) +
          105 * ℓ * (v i k * (‖U‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j))) +
          105 * ℓ * (v i k * (p * scatW S i k *
            ((if i = j then 1 else 0) + (if k = j then 1 else 0))))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = 105 * ℓ * (∑ i, ∑ k, v i k * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) +
          105 * ℓ * (∑ i, ∑ k, v i k * (‖U‖ * scatW S i k *
            (wQ (scatW S) i j + wQ (scatW S) k j))) +
          105 * ℓ * (∑ i, ∑ k, v i k * (p * scatW S i k *
            ((if i = j then 1 else 0) + (if k = j then 1 else 0)))) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [h1, h2, h3]; ring
  rw [← hI]
  calc |∑ i, ∑ k, v i k * E i k| ≤ ∑ i, |∑ k, v i k * E i k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ k, |v i k * E i k| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (hv i k)]
        exact mul_le_mul_of_nonneg_left (hent i k) (hv i k)

/-- `Σ_k W_{ak}/α_a ≤ 1`. -/
private theorem ev_P_row (S : Matrix ι ι ℂ) (a : ι) :
    ∑ k, scatW S a k / scatAlpha S a ≤ 1 := by
  rw [← Finset.sum_div]
  change scatAlpha S a / scatAlpha S a ≤ 1
  rcases eq_or_ne (scatAlpha S a) 0 with h | h
  · rw [h, div_zero]; norm_num
  · rw [div_self h]

/-- `Σ_{ik} v_{ik}|c_{ik}|² ≤ 2 T_j`. -/
private theorem ev_c_sum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) {v : ι → ι → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) :
    ∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2 ≤ 2 * entropyVar_T S v j := by
  obtain ⟨hσp, hσα, hσα'⟩ := ev_sigma_bounds hp0 (by linarith) hσ
  set σ := closeRowSigma S p j
  have hα : 0 < scatAlpha S j := lt_of_lt_of_le hσp hσα
  have hκ : (scatAlpha S j / σ) ^ 2 ≤ 2 := by
    have h1 : scatAlpha S j / σ ≤ 32 / 31 := by
      rw [div_le_iff₀ hσp]; nlinarith
    have h0 : 0 ≤ scatAlpha S j / σ := by positivity
    nlinarith
  have hc : ∀ i k, ‖closeC S p j i k‖ ^ 2 =
      (scatAlpha S j / σ) ^ 2 * (scatP S j i * scatP S j k) := by
    intro i k
    unfold closeC scatP
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσp.le]
    have e1 : ‖(S - 1) i j‖ ^ 2 = scatW S j i := by rw [← ev_W_symm hsym j i]; rfl
    have e2 : ‖(S - 1) j k‖ ^ 2 = scatW S j k := rfl
    rw [div_pow, mul_pow, e1, e2]
    field_simp
  have hT0 : 0 ≤ entropyVar_T S v j := by
    unfold entropyVar_T scatP
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (div_nonneg (ev_W_nonneg S j i) hα.le)
        (div_nonneg (ev_W_nonneg S j k) hα.le)) (hv i k)
  calc ∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2
      = (scatAlpha S j / σ) ^ 2 * entropyVar_T S v j := by
        simp only [hc, entropyVar_T, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ 2 * entropyVar_T S v j := mul_le_mul_of_nonneg_right hκ hT0

/-- `T_j ≤ v_*`. -/
private theorem ev_T_le (S : Matrix ι ι ℂ) {v : ι → ι → ℝ} {vs : ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (j : ι) : entropyVar_T S v j ≤ vs := by
  have hP : ∀ i, 0 ≤ scatP S j i := fun i =>
    div_nonneg (ev_W_nonneg S j i) (ev_alpha_nonneg S j)
  have hrow : ∑ i, scatP S j i ≤ 1 := ev_P_row S j
  calc entropyVar_T S v j ≤ ∑ i, ∑ k, scatP S j i * scatP S j k * vs := by
        unfold entropyVar_T
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hv i k).2 (mul_nonneg (hP i) (hP k))
    _ = vs * ((∑ i, scatP S j i) * ∑ k, scatP S j k) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ vs * (1 * 1) := by
        gcongr
        exact Finset.sum_nonneg fun i _ => hP i
    _ = vs := by ring

/-- `Σ_k W_{ik} q_{ij} ≤ W_{ij}/α_j` and `Σ_i W_{ik} q_{kj} ≤ W_{kj}/α_j`. -/
private theorem ev_Wq_row (S : Matrix ι ι ℂ) (i j : ι) :
    ∑ k, scatW S i k * wQ (scatW S) i j ≤ scatW S i j / scatAlpha S j := by
  have e : ∑ k, scatW S i k * wQ (scatW S) i j =
      (∑ k, scatW S i k / scatAlpha S i) * (scatW S i j / scatAlpha S j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold wQ wAlpha
    change scatW S i k * (scatW S i j / (scatAlpha S i * scatAlpha S j)) = _
    rw [div_mul_div_comm, mul_div_assoc', mul_comm (scatW S i k)]
  rw [e]
  have h0 : 0 ≤ scatW S i j / scatAlpha S j :=
    div_nonneg (ev_W_nonneg S i j) (ev_alpha_nonneg S j)
  calc _ ≤ 1 * (scatW S i j / scatAlpha S j) :=
        mul_le_mul_of_nonneg_right (ev_P_row S i) h0
    _ = _ := one_mul _

/-- `H_j^* ≤ 2 v_*`. -/
private theorem ev_Hs_le {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ} {vs : ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (j : ι) : entropyVar_Hs S v j ≤ 2 * vs := by
  have hq0 : ∀ a b, 0 ≤ wQ (scatW S) a b := fun a b => by
    unfold wQ wAlpha
    exact div_nonneg (ev_W_nonneg S a b) (mul_nonneg (ev_alpha_nonneg S a) (ev_alpha_nonneg S b))
  have hcol : ∑ i, scatW S i j / scatAlpha S j ≤ 1 := by
    rw [← Finset.sum_div, ev_col_sum hsym j]
    rcases eq_or_ne (scatAlpha S j) 0 with h | h
    · rw [h, div_zero]; norm_num
    · rw [div_self h]
  have hqsym : ∀ a b, wQ (scatW S) a b = wQ (scatW S) b a := fun a b => by
    unfold wQ wAlpha
    rw [ev_W_symm hsym a b, mul_comm]
  calc entropyVar_Hs S v j ≤ ∑ i, ∑ k, vs * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j)
      := by
        unfold entropyVar_Hs
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        have := add_nonneg (hq0 i j) (hq0 k j)
        have := ev_W_nonneg S i k
        gcongr
        exact (hv i k).2
    _ = vs * (∑ i, ∑ k, scatW S i k * wQ (scatW S) i j) +
        vs * (∑ i, ∑ k, scatW S i k * wQ (scatW S) k j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = vs * (∑ i, ∑ k, scatW S i k * wQ (scatW S) i j) +
        vs * (∑ k, ∑ i, scatW S k i * wQ (scatW S) k j) := by
        have e2 : ∑ i, ∑ k, scatW S i k * wQ (scatW S) k j =
            ∑ k, ∑ i, scatW S k i * wQ (scatW S) k j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          rw [ev_W_symm hsym i k]
        rw [e2]
    _ ≤ vs * 1 + vs * 1 := by
        gcongr
        · exact (Finset.sum_le_sum fun i _ => ev_Wq_row S i j).trans hcol
        · exact (Finset.sum_le_sum fun k _ => ev_Wq_row S k j).trans hcol
    _ = 2 * vs := by ring

/-- `I_j ≤ 2 v_* α_j`. -/
private theorem ev_I_le {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ} {vs : ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (j : ι) : entropyVar_I S v j ≤ 2 * vs * scatAlpha S j := by
  unfold entropyVar_I
  have h1 : ∑ k, scatW S j k * v j k ≤ vs * scatAlpha S j := by
    rw [scatAlpha, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_comm vs]; exact mul_le_mul_of_nonneg_left (hv j k).2 (ev_W_nonneg S j k)
  have h2 : ∑ i, scatW S i j * v i j ≤ vs * scatAlpha S j := by
    rw [← ev_col_sum hsym j, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm vs]; exact mul_le_mul_of_nonneg_left (hv i j).2 (ev_W_nonneg S i j)
  linarith

/-- `Σ_j α_j H_j^* ≤ 2 d(v)`. -/
private theorem ev_Hs_sum (S : Matrix ι ι ℂ) {v : ι → ι → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) :
    ∑ j, scatAlpha S j * entropyVar_Hs S v j ≤ 2 * wEnergy S v := by
  have hq : ∀ a, ∑ j, scatAlpha S j * wQ (scatW S) a j ≤ 1 := by
    intro a
    calc ∑ j, scatAlpha S j * wQ (scatW S) a j ≤ ∑ j, scatW S a j / scatAlpha S a := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold wQ wAlpha
          change scatAlpha S j * (scatW S a j / (scatAlpha S a * scatAlpha S j)) ≤ _
          rcases eq_or_ne (scatAlpha S j) 0 with h | h
          · rw [h, zero_mul]
            exact div_nonneg (ev_W_nonneg S a j) (ev_alpha_nonneg S a)
          · refine le_of_eq ?_
            rcases eq_or_ne (scatAlpha S a) 0 with ha | ha
            · simp [ha]
            · field_simp
      _ ≤ 1 := ev_P_row S a
  have e : ∑ j, scatAlpha S j * entropyVar_Hs S v j =
      ∑ i, ∑ k, v i k * scatW S i k *
        ((∑ j, scatAlpha S j * wQ (scatW S) i j) + ∑ j, scatAlpha S j * wQ (scatW S) k j) := by
    unfold entropyVar_Hs
    have h : ∀ i k, v i k * scatW S i k * ((∑ j, scatAlpha S j * wQ (scatW S) i j) +
        ∑ j, scatAlpha S j * wQ (scatW S) k j) = ∑ j, scatAlpha S j *
          (v i k * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j)) := by
      intro i k
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [e, wEnergy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h0 : 0 ≤ v i k * scatW S i k := mul_nonneg (hv i k) (ev_W_nonneg S i k)
  calc v i k * scatW S i k * ((∑ j, scatAlpha S j * wQ (scatW S) i j) +
        ∑ j, scatAlpha S j * wQ (scatW S) k j) ≤ v i k * scatW S i k * (1 + 1) := by
        gcongr
        · exact hq i
        · exact hq k
    _ = 2 * (scatW S i k * v i k) := by ring

/-- `Σ_j I_j = 2 d(v)`. -/
private theorem ev_I_sum (S : Matrix ι ι ℂ) (v : ι → ι → ℝ) :
    ∑ j, entropyVar_I S v j = 2 * wEnergy S v := by
  unfold entropyVar_I wEnergy
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun j i => scatW S i j * v i j)]
  ring

end Sums

/-! ### The squared rate at one closing site

`n 𝖤|Δℋ|² ≤ 2 n 𝖤|2 Re Σ 𝖫̄ U c|² + C ℓ² v_*(α_j T_j + α_j H_j^* + I_j)` from `|U| ≤ 2`,
`𝖤|U|² ≤ 2ϖ`, `ϖ = pσ_row`, `n p ≤ 1` and `p ≤ 1/32` (§43.2.4, (41.3)). -/

section Rate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `a² ≤ 2l² + 66150 ℓ²(4T²u⁴ + H²u² + p²I²)` if `|a − l| ≤ 105ℓ(2Tu² + uH + pI)`. -/
private theorem ev_sq_split {a l ℓ u T Hs p I : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T)
    (hH : 0 ≤ Hs) (hp : 0 ≤ p) (hI : 0 ≤ I)
    (h : |a - l| ≤ 105 * ℓ * (2 * T * u ^ 2 + u * Hs + p * I)) :
    a ^ 2 ≤ 2 * l ^ 2 + 66150 * ℓ ^ 2 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2) := by
  set r := 2 * T * u ^ 2 + u * Hs + p * I with hr
  have hr0 : 0 ≤ r := by positivity
  have hR2 : (a - l) ^ 2 ≤ (105 * ℓ) ^ 2 * r ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq : r ^ 2 ≤ 3 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2) := by
    rw [hr]
    nlinarith [sq_nonneg (2 * T * u ^ 2 - u * Hs), sq_nonneg (2 * T * u ^ 2 - p * I),
      sq_nonneg (u * Hs - p * I)]
  have h2 : a ^ 2 ≤ 2 * l ^ 2 + 2 * (a - l) ^ 2 := by nlinarith [sq_nonneg (a - 2 * l)]
  have h3 : (105 * ℓ) ^ 2 * r ^ 2 ≤
      (105 * ℓ) ^ 2 * (3 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2)) :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have e : 2 * ((105 * ℓ) ^ 2 * (3 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2))) =
      66150 * ℓ ^ 2 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2) := by ring
  linarith

/-- The remainder rows of §43.2.4 at one site. -/
private theorem ev_rows {n p σ α T Hs I vs ℓ E2 E4 m : ℝ} (hn : 0 ≤ n) (hnp : n * p ≤ 1)
    (hp0 : 0 < p) (hp : p ≤ 1 / 32) (hσ0 : 0 ≤ σ) (hσα : σ ≤ α) (hα4 : α ≤ 4) (hE4 : E4 ≤ 4 * E2)
    (hE2 : E2 ≤ 2 * (p * σ)) (hm1 : m ≤ 1) (hT0 : 0 ≤ T) (hT : T ≤ vs)
    (hH0 : 0 ≤ Hs) (hH : Hs ≤ 2 * vs) (hI0 : 0 ≤ I) (hI : I ≤ 2 * vs * α) :
    n * (66150 * ℓ ^ 2 * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m)) ≤
      2200000 * ℓ ^ 2 * vs * (α * T + α * Hs + I) := by
  have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg _
  have hvs : 0 ≤ vs := hT0.trans hT
  have h1 : 4 * T ^ 2 * E4 ≤ 4 * T ^ 2 * (8 * (p * σ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : Hs ^ 2 * E2 ≤ Hs ^ 2 * (2 * (p * σ)) := mul_le_mul_of_nonneg_left hE2 (sq_nonneg _)
  have h3 : p ^ 2 * I ^ 2 * m ≤ p ^ 2 * I ^ 2 := by
    have : 0 ≤ p ^ 2 * I ^ 2 := by positivity
    nlinarith
  set Q := 32 * σ * T ^ 2 + 2 * σ * Hs ^ 2 + p * I ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h4 : n * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m) ≤ Q := by
    calc n * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m)
        ≤ n * (4 * T ^ 2 * (8 * (p * σ)) + Hs ^ 2 * (2 * (p * σ)) + p ^ 2 * I ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hn; linarith
      _ = (n * p) * Q := by rw [hQ]; ring
      _ ≤ 1 * Q := mul_le_mul_of_nonneg_right hnp hQ0
      _ = Q := one_mul Q
  have r1 : σ * T ^ 2 ≤ α * T * vs := by
    calc σ * T ^ 2 ≤ α * T ^ 2 := mul_le_mul_of_nonneg_right hσα (sq_nonneg _)
      _ = α * T * T := by ring
      _ ≤ α * T * vs := mul_le_mul_of_nonneg_left hT (mul_nonneg (hσ0.trans hσα) hT0)
  have r2 : σ * Hs ^ 2 ≤ α * Hs * (2 * vs) := by
    calc σ * Hs ^ 2 ≤ α * Hs ^ 2 := mul_le_mul_of_nonneg_right hσα (sq_nonneg _)
      _ = α * Hs * Hs := by ring
      _ ≤ α * Hs * (2 * vs) := mul_le_mul_of_nonneg_left hH (mul_nonneg (hσ0.trans hσα) hH0)
  have r3 : p * I ^ 2 ≤ I * vs := by
    have : p * I ≤ (1 / 32) * (2 * vs * 4) := by
      calc p * I ≤ (1 / 32) * (2 * vs * α) := mul_le_mul hp hI hI0 (by norm_num)
        _ ≤ (1 / 32) * (2 * vs * 4) := by gcongr
    calc p * I ^ 2 = (p * I) * I := by ring
      _ ≤ ((1 / 32) * (2 * vs * 4)) * I := mul_le_mul_of_nonneg_right this hI0
      _ ≤ I * vs := by nlinarith
  have hQb : Q ≤ 32 * (vs * (α * T + α * Hs + I)) := by
    rw [hQ]; nlinarith
  calc n * (66150 * ℓ ^ 2 * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m))
      = 66150 * ℓ ^ 2 * (n * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m)) := by ring
    _ ≤ 66150 * ℓ ^ 2 * (32 * (vs * (α * T + α * Hs + I))) :=
        mul_le_mul_of_nonneg_left (h4.trans hQb) (by positivity)
    _ ≤ 2200000 * ℓ ^ 2 * vs * (α * T + α * Hs + I) := by
        have : 0 ≤ ℓ ^ 2 * (vs * (α * T + α * Hs + I)) := by
          have : 0 ≤ α := hσ0.trans hσα
          positivity
        nlinarith

/-- `∫(a f + (c₁ u₄ + c₂ u₂ + c₃)) = a∫f + (c₁∫u₄ + c₂∫u₂ + c₃ m)`. -/
private theorem ev_int_split {ν : Measure ℝ} [IsFiniteMeasure ν] {f u2 u4 : ℝ → ℝ}
    (hf : Integrable f ν) (h2 : Integrable u2 ν) (h4 : Integrable u4 ν) (a c₁ c₂ c₃ : ℝ) :
    ∫ y, (a * f y + (c₁ * u4 y + c₂ * u2 y + c₃)) ∂ν =
      a * ∫ y, f y ∂ν + (c₁ * ∫ y, u4 y ∂ν + c₂ * ∫ y, u2 y ∂ν + c₃ * ν.real Set.univ) := by
  have i1 : Integrable (fun y => c₁ * u4 y + c₂ * u2 y) ν := (h4.const_mul c₁).add (h2.const_mul c₂)
  have i2 : Integrable (fun y => c₁ * u4 y + c₂ * u2 y + c₃) ν := i1.add (integrable_const c₃)
  rw [integral_add (hf.const_mul a) i2, integral_add i1 (integrable_const c₃),
    integral_add (h4.const_mul c₁) (h2.const_mul c₂), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul, mul_comm (ν.real Set.univ)]

/-- The squared rate of the jump of `ℋ(v)` at the closing site `j`. -/
private theorem ev_jump_rate {χ : ℝ → ℝ} {c₀ : ℝ}
    (hU : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ b : ℂ, ‖b‖ < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖closeU b z‖ ≤ 1 + ‖b‖) ∧
      ∫ y, closeU b (closePhase β y) ∂shiftLaw χ Λ β.toNNReal =
        (closeAperture b : ℂ) * closeMean (shiftLaw χ Λ β.toNNReal) β b ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal =
        closeAperture b * (1 + 2 * (b * closeMean (shiftLaw χ Λ β.toNNReal) β b).re) ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal ≤ 2 * closeAperture b)
    {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) (hw : β / Λ ≤ c₀) {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    {j : ι} (hσ : closeRowSigma S p j ≠ 0)
    (hS' : ∀ y, 1 + closeNew S p j (closePhase β y) ∈ unitaryGroup ι ℂ) {n : ℕ}
    (hn : (n : ℝ) * p ≤ 1) {ℓ vs : ℝ} (hℓ : 0 ≤ ℓ) {v : ι → ι → ℝ} {Lf : ι → ι → ℝ → ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (hL : ∀ i k, IsLogSmooth ℓ (Lf i k)) :
    (n : ℝ) * ∫ y, (entropyHL (1 + closeNew S p j (closePhase β y)) v Lf - entropyHL S v Lf) ^ 2
        ∂shiftLaw χ Λ β.toNNReal ≤
      2 * ((n : ℝ) * ∫ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (entropyVar_Lm S v Lf i k) *
          closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k).re) ^ 2
          ∂shiftLaw χ Λ β.toNNReal) +
        2200000 * ℓ ^ 2 * vs * (scatAlpha S j * entropyVar_T S v j + scatAlpha S j *
            entropyVar_Hs S v j +
          entropyVar_I S v j) := by
  have hfin := ev_shift_finite χ Λ β.toNNReal
  obtain ⟨hb, hap⟩ := ev_b0_lt hS hsym hp0 hp hσ
  obtain ⟨hUb, -, -, hU2⟩ := hU β Λ hβ hΛ hw _ hb
  obtain ⟨hσp, hσα, -⟩ := ev_sigma_bounds hp0 (by linarith) hσ
  have hUm' : Measurable fun y => closeU (closeB0 S p j) (closePhase β y) := ev_U_meas _ _
  have hUle' : ∀ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ≤ 2 := fun y =>
    (hUb _ (norm_closePhase hβ y)).trans (by linarith)
  have hv0 : ∀ i k, 0 ≤ v i k := fun i k => (hv i k).1
  have hT0 : 0 ≤ entropyVar_T S v j := by
    unfold entropyVar_T scatP
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (div_nonneg (ev_W_nonneg S j i) (ev_alpha_nonneg S j))
        (div_nonneg (ev_W_nonneg S j k) (ev_alpha_nonneg S j))) (hv0 i k)
  have hHs0 : 0 ≤ entropyVar_Hs S v j := by
    unfold entropyVar_Hs
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
    have h1 : 0 ≤ wQ (scatW S) i j := by
      unfold wQ wAlpha
      exact div_nonneg (ev_W_nonneg S i j) (mul_nonneg (ev_alpha_nonneg S i) (ev_alpha_nonneg S j))
    have h2 : 0 ≤ wQ (scatW S) k j := by
      unfold wQ wAlpha
      exact div_nonneg (ev_W_nonneg S k j) (mul_nonneg (ev_alpha_nonneg S k) (ev_alpha_nonneg S j))
    exact mul_nonneg (mul_nonneg (hv0 i k) (ev_W_nonneg S i k)) (add_nonneg h1 h2)
  have hI0 : 0 ≤ entropyVar_I S v j := by
    unfold entropyVar_I
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (ev_W_nonneg S j k) (hv0 j k))
      (Finset.sum_nonneg fun i _ => mul_nonneg (ev_W_nonneg S i j) (hv0 i j))
  have hcT := ev_c_sum hsym hp0 hp hσ hv0
  generalize hTd : entropyVar_T S v j = T at hT0 hcT ⊢
  generalize hHd : entropyVar_Hs S v j = Hs at hHs0 ⊢
  generalize hId : entropyVar_I S v j = I at hI0 ⊢
  generalize hUd : (fun y => closeU (closeB0 S p j) (closePhase β y)) = U
  have hUy : ∀ y, closeU (closeB0 S p j) (closePhase β y) = U y := fun y => by rw [← hUd]
  have hUm : Measurable U := by rw [← hUd]; exact hUm'
  have hUle : ∀ y, ‖U y‖ ≤ 2 := fun y => by rw [← hUy]; exact hUle' y
  simp only [hUy]
  simp only [hUy] at hU2
  set Lm := entropyVar_Lm S v Lf with hLm
  set ν := shiftLaw χ Λ β.toNNReal with hνdef
  -- the linear part and its integrability
  have hlinb : ∀ y, |2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re| ≤
      2 * ∑ i, ∑ k, ‖Lm i k‖ * 2 * ‖closeC S p j i k‖ := by
    intro y
    rw [abs_mul, abs_two]
    gcongr
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    gcongr
    exact hUle y
  have hlinm : Measurable fun y =>
      2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re := by
    have hc : Continuous fun u : ℂ =>
        2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * u * closeC S p j i k).re := by fun_prop
    exact hc.measurable.comp hUm
  have hlinI : Integrable (fun y =>
      (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re) ^ 2) ν := by
    refine Integrable.of_bound (hlinm.pow_const 2).aestronglyMeasurable
      ((2 * ∑ i, ∑ k, ‖Lm i k‖ * 2 * ‖closeC S p j i k‖) ^ 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hlinb y) 2
  have hU2I : Integrable (fun y => ‖U y‖ ^ 2) ν := by
    refine Integrable.of_bound (hUm.norm.pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hUle y, norm_nonneg (U y)]
  have hU4I : Integrable (fun y => ‖U y‖ ^ 4) ν := by
    refine Integrable.of_bound (hUm.norm.pow_const 4).aestronglyMeasurable 16
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖U y‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hUle y) 4
      _ = 16 := by norm_num
  have hU4 : ∫ y, ‖U y‖ ^ 4 ∂ν ≤ 4 * ∫ y, ‖U y‖ ^ 2 ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono hU4I (hU2I.const_mul 4) fun y => ?_
    have h0 := norm_nonneg (U y)
    have : ‖U y‖ ^ 2 ≤ 4 := by nlinarith [hUle y]
    calc ‖U y‖ ^ 4 = ‖U y‖ ^ 2 * ‖U y‖ ^ 2 := by ring
      _ ≤ 4 * ‖U y‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  -- the pointwise bound
  have hpt : ∀ y, (entropyHL (1 + closeNew S p j (closePhase β y)) v Lf - entropyHL S v Lf) ^ 2 ≤
      2 * (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re) ^ 2 +
        (66150 * ℓ ^ 2 * (4 * T ^ 2) * ‖U y‖ ^ 4 + 66150 * ℓ ^ 2 * Hs ^ 2 * ‖U y‖ ^ 2 +
          66150 * ℓ ^ 2 * (p ^ 2 * I ^ 2)) := by
    intro y
    have h := ev_jump_pt hS hsym hp0 hp hσ (norm_closePhase hβ y) (hS' y) hv0 hL
    rw [hUy, hHd, hId] at h
    have h' : |entropyHL (1 + closeNew S p j (closePhase β y)) v Lf - entropyHL S v Lf -
        2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re| ≤
        105 * ℓ * (2 * T * ‖U y‖ ^ 2 + ‖U y‖ * Hs + p * I) := by
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : ‖U y‖ ^ 2 * ∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2 ≤ ‖U y‖ ^ 2 * (2 * T) :=
        mul_le_mul_of_nonneg_left hcT (sq_nonneg _)
      linarith
    have := ev_sq_split (norm_nonneg _) hT0 hHs0 hp0.le hI0 h'
    linarith
  have hint := integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
    (by
      have := (hlinI.const_mul 2).add ((((hU4I.const_mul (66150 * ℓ ^ 2 * (4 * T ^ 2))).add
        (hU2I.const_mul (66150 * ℓ ^ 2 * Hs ^ 2))).add
        (integrable_const (66150 * ℓ ^ 2 * (p ^ 2 * I ^ 2)))))
      exact this) (ae_of_all ν hpt)
  rw [ev_int_split hlinI hU2I hU4I] at hint
  have hrows := ev_rows (n := (n : ℝ)) (Nat.cast_nonneg n) hn hp0 hp hσp.le hσα
    (ev_alpha_le_four hS j) hU4 (hU2.trans (by rw [hap]))
    (ev_shift_real_le χ Λ β.toNNReal) hT0 (hTd ▸ ev_T_le S hv hvs j) hHs0
    (hHd ▸ ev_Hs_le hsym hv hvs j) hI0 (hId ▸ ev_I_le hsym hv j) (ℓ := ℓ)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : 66150 * ℓ ^ 2 * (4 * T ^ 2) * ∫ y, ‖U y‖ ^ 4 ∂ν +
      66150 * ℓ ^ 2 * Hs ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂ν +
      66150 * ℓ ^ 2 * (p ^ 2 * I ^ 2) * ν.real Set.univ =
      66150 * ℓ ^ 2 * (4 * T ^ 2 * ∫ y, ‖U y‖ ^ 4 ∂ν + Hs ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂ν +
        p ^ 2 * I ^ 2 * ν.real Set.univ) := by ring
  rw [e] at hint
  calc (n : ℝ) * ∫ y, (entropyHL (1 + closeNew S p j (closePhase β y)) v Lf -
        entropyHL S v Lf) ^ 2 ∂ν
      ≤ (n : ℝ) * (2 * ∫ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y *
          closeC S p j i k).re) ^ 2 ∂ν + 66150 * ℓ ^ 2 * (4 * T ^ 2 * ∫ y, ‖U y‖ ^ 4 ∂ν +
          Hs ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂ν + p ^ 2 * I ^ 2 * ν.real Set.univ)) :=
        mul_le_mul_of_nonneg_left hint hn0
    _ = 2 * ((n : ℝ) * ∫ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y *
          closeC S p j i k).re) ^ 2 ∂ν) + (n : ℝ) * (66150 * ℓ ^ 2 * (4 * T ^ 2 *
          ∫ y, ‖U y‖ ^ 4 ∂ν + Hs ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂ν + p ^ 2 * I ^ 2 * ν.real Set.univ)) := by
        ring
    _ ≤ _ := by linarith

end Rate

/-! ### One closure in the physical model

The closure identity (37.4) at residual `τ ≥ 0`, a closure that leaves the state unchanged
(strength `0`, or scale `β = 0` with shift `0`), and a singular argument that stays singular. -/

section Physical

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- Closing the copy `(i, k₀)` leaves `n_x` unchanged at every `x ≠ i`. -/
private theorem evp_openCount_of_ne {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : openCount (insert (i, k₀) A) x = openCount A x := by
  unfold openCount
  congr 1
  ext k
  simp [h]

omit [NeZero N] in
/-- Closing the open copy `(i, k₀)` lowers `n_i` by one. -/
private theorem evp_openCount_self {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) : openCount (insert (i, k₀) A) i + 1 = openCount A i := by
  unfold openCount
  have h : (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ insert (i, k₀) A) =
      (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      Prod.mk.injEq, true_and]
    tauto
  rw [h]
  exact Finset.card_erase_add_one (by simpa using ha)

omit [NeZero N] in
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem evp_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  unfold copyT
  rw [evp_openCount_of_ne k₀ h]

omit [NeZero N] in
/-- `t_i` drops by `β` at the closure of the open copy `(i, k₀)`. -/
private theorem evp_copyT_self {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) :
    copyT τ (insert (i, k₀) A) i = copyT τ A i - copyBeta τ ncp := by
  unfold copyT
  have h : (openCount A i : ℝ) = (openCount (insert (i, k₀) A) i : ℝ) + 1 := by
    exact_mod_cast (evp_openCount_self ha).symm
  rw [h]
  ring

omit [NeZero N] in
/-- The shift sum at `x` gains the term `σ_i y_{(i,k₀)}` exactly at `x = i`. -/
private theorem evp_shift_insert {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (x : Site N) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if x = i then σ i * y (i, k₀) else 0 := by
  have hk : ∀ k : Fin ncp, (if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if k = k₀ then (if x = i then σ x * y (x, k) else 0) else 0 := by
    intro k
    by_cases hx : x = i
    · subst hx
      by_cases hkk : k = k₀
      · subst hkk
        simp [ha]
      · simp [hkk]
    · simp [hx]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx]

omit [NeZero N] in
/-- The argument after the closure of `(i, k₀)` is the argument before it plus `w e_i e_iᵀ`,
`w = σ_i y + iσ_iβ`: the removal of the strength `σ_iβ` and the shift at `i`
(Section 37.2.1, below (37.4)). -/
private theorem evp_scatArg_insert {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (E : ℝ) :
    scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 =
      scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 +
        ((σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I) •
          Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0) := by
  ext x x'
  by_cases hxx : x = x'
  · subst hxx
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      evp_shift_insert (σ := σ) ha y x]
    by_cases hx : x = i
    · subst hx
      rw [evp_copyT_self ha]
      simp only [ite_true]
      push_cast
      ring
    · rw [evp_copyT_of_ne k₀ hx]
      simp only [hx, ite_false]
      push_cast
      ring
  · simp [scatArg, physHam, hxx]

/-- The entries of `S − I = 2i U G U`. -/
private theorem evp_scatMatrix_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    (scatMatrix H a E 0 - 1) k l = 2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) *
      scatResolvent H a E 0 k l * ((Real.sqrt (a l) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- The entries of `S = I + 2i U G U`. -/
private theorem evp_scatMatrix_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    scatMatrix H a E 0 k l = (1 : Matrix (Site N) (Site N) ℂ) k l +
      2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) * scatResolvent H a E 0 k l *
        ((Real.sqrt (a l) : ℝ) : ℂ) := by
  rw [← evp_scatMatrix_sub_one, Matrix.sub_apply]
  ring

/-- The phase identity below (37.4), `1 − (1 + 2ib_0G_ii)z = −2ib_0(1 + wG_ii)/(y_0 − ib_0)`
in units of `σ_i`, and the resulting form `γ = iw/(2b_0(1 + wG_ii))` of `γ = z/(1 − bz)`. -/
private theorem evp_gamma (s β y g : ℂ) (hy : y - β * Complex.I ≠ 0)
    (hd : 1 - (y + β * Complex.I) / (y - β * Complex.I) * (1 + 2 * Complex.I * (s * β) * g) ≠ 0) :
    1 + (s * y + s * β * Complex.I) * g ≠ 0 ∧
      4 * (s * β) * closeGamma (1 + 2 * Complex.I * (s * β) * g)
          ((y + β * Complex.I) / (y - β * Complex.I)) * (1 + (s * y + s * β * Complex.I) * g) =
        2 * Complex.I * (s * y + s * β * Complex.I) := by
  have hz : (y + β * Complex.I) / (y - β * Complex.I) * (y - β * Complex.I) =
      y + β * Complex.I := div_mul_cancel₀ _ hy
  have hkey : (1 - (y + β * Complex.I) / (y - β * Complex.I) *
      (1 + 2 * Complex.I * (s * β) * g)) * (y - β * Complex.I) =
      -2 * Complex.I * β * (1 + (s * y + s * β * Complex.I) * g) := by
    linear_combination (-(1 + 2 * Complex.I * (s * β) * g)) * hz
  have hw : 1 + (s * y + s * β * Complex.I) * g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    exact mul_ne_zero hd hy hkey
  refine ⟨hw, ?_⟩
  have hd' : 1 - (1 + 2 * Complex.I * (s * β) * g) * ((y + β * Complex.I) / (y - β * Complex.I))
      ≠ 0 := by rwa [mul_comm]
  unfold closeGamma
  set z := (y + β * Complex.I) / (y - β * Complex.I) with hzdef
  set D := 1 - (1 + 2 * Complex.I * (s * β) * g) * z with hDdef
  set W := 1 + (s * y + s * β * Complex.I) * g with hWdef
  have hDK : D * (y - β * Complex.I) = -2 * Complex.I * β * W := by
    rw [← hkey, hDdef]; ring
  have hγK : z / D * (-2 * Complex.I * β * W) = y + β * Complex.I := by
    rw [← hDK, ← mul_assoc, div_mul_cancel₀ _ hd', hz]
  linear_combination (2 * Complex.I * s) * hγK + (4 * s * β * (z / D) * W) * Complex.I_mul_I

/-- The physical identity of (37.4), at residual `τ ≥ 0`: removing strength `σ_iβ` and adding
the shift `σ_i y` is the aggregate update with `p = p_i` and `γ = z/(1 − bz)`. -/
private theorem ev_physCopyState_insert {H : Matrix (Site N) (Site N) ℝ}
    {σ : Site N → ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (hσi : 0 < σ i)
    (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (E : ℝ)
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det)
    (hd : 1 - closePhase (copyBeta τ ncp) (y (i, k₀)) *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i) ≠ 0) :
    IsUnit (scatArg (physHam H σ (insert (i, k₀) A) y)
        (physAbsorb σ τ (insert (i, k₀) A)) E 0).det ∧
      physCopyState H σ τ (insert (i, k₀) A) y E =
        1 + closeAggregate (physCopyState H σ τ A y E) (copyP τ A i) i
          (closeGamma (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i)
            (closePhase (copyBeta τ ncp) (y (i, k₀)))) := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have ht : 0 < copyT τ A i := by
    have hn : 1 ≤ openCount A i := by have := evp_openCount_self ha; omega
    have hn' : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left hn' hβ.le
    unfold copyT; linarith
  -- the strengths before and after the closure
  have hai : 0 < physAbsorb σ τ A i := mul_pos hσi ht
  have hpa : copyP τ A i * physAbsorb σ τ A i = σ i * copyBeta τ ncp := by
    unfold copyP physAbsorb; field_simp
  have ha'i : physAbsorb σ τ (insert (i, k₀) A) i = physAbsorb σ τ A i * (1 - copyP τ A i) := by
    unfold physAbsorb copyP; rw [evp_copyT_self ha]; field_simp
  have hsq : ∀ k, Real.sqrt (physAbsorb σ τ (insert (i, k₀) A) k) =
      (if k = i then Real.sqrt (1 - copyP τ A i) else 1) * Real.sqrt (physAbsorb σ τ A k) := by
    intro k
    by_cases hk : k = i
    · subst hk
      rw [ha'i, Real.sqrt_mul hai.le, mul_comm]
      simp
    · simp only [hk, ite_false, one_mul]
      unfold physAbsorb
      rw [evp_copyT_of_ne k₀ hk]
  have hu : ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)
      = (physAbsorb σ τ A i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hai.le]
  have hpa' : (copyP τ A i : ℂ) * (physAbsorb σ τ A i : ℂ) = (σ i : ℂ) * (copyBeta τ ncp : ℂ) := by
    exact_mod_cast hpa
  -- the resolvent before the closure
  set M := scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 with hMdef
  set G := M⁻¹ with hGdef
  have hMG : M * G = 1 := Matrix.mul_nonsing_inv M hinv
  set g := G i i with hgdef
  have hB : ∀ k l, (physCopyState H σ τ A y E - 1) k l = 2 * Complex.I *
      ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) * G k l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) := by
    intro k l
    rw [physCopyState, evp_scatMatrix_sub_one, scatResolvent_eq]
  have hb : 1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i =
      1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g := by
    rw [hB]
    linear_combination (2 * Complex.I * g * (copyP τ A i : ℂ)) * hu + (2 * Complex.I * g) * hpa'
  have hy : ((y (i, k₀) : ℝ) : ℂ) - (copyBeta τ ncp : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [hb] at hd ⊢
  obtain ⟨hw, hγ⟩ := evp_gamma (σ i : ℂ) (copyBeta τ ncp : ℂ) (y (i, k₀) : ℂ) g hy hd
  -- the resolvent after the closure, by the rank-one formula
  set w : ℂ := (σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I
    with hwdef
  set c : ℂ := w / (1 + w * g) with hcdef
  set P : Matrix (Site N) (Site N) ℂ := Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0)
    with hPdef
  have hPG : ∀ X : Matrix (Site N) (Site N) ℂ, ∀ k l, (P * X) k l = if k = i then X k l else 0 := by
    intro X k l
    rw [hPdef, Matrix.diagonal_mul]
    split_ifs <;> simp
  have hGPG : ∀ k l, (G * (P * G)) k l = G k i * G i l := by
    intro k l
    rw [Matrix.mul_apply]
    simp only [hPG, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hPGPG : P * (G * (P * G)) = g • (P * G) := by
    ext k l
    rw [hPG, hGPG, Matrix.smul_apply, hPG, smul_eq_mul]
    split_ifs with hk
    · subst hk; rfl
    · simp
  have hc : w - c - w * c * g = 0 := by
    rw [hcdef]; field_simp; ring
  set G' := G - c • (G * (P * G)) with hG'def
  have hM'G' : scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 *
      G' = 1 := by
    rw [evp_scatArg_insert ha y E, ← hMdef, ← hwdef, ← hPdef, hG'def]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc M G (P * G), hMG, Matrix.one_mul, hPGPG]
    calc _ = 1 + (w - c - w * c * g) • (P * G) := by module
      _ = 1 := by rw [hc, zero_smul, add_zero]
  have hres : scatResolvent (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A))
      E 0 = G' := by
    rw [scatResolvent_eq]; exact Matrix.inv_eq_right_inv hM'G'
  have hG' : ∀ k l, G' k l = G k l - c * G k i * G i l := by
    intro k l
    rw [hG'def, Matrix.sub_apply, Matrix.smul_apply, hGPG, smul_eq_mul]
    ring
  refine ⟨Matrix.isUnit_det_of_right_inverse hM'G', ?_⟩
  -- the entries of the state after the closure
  set γ := closeGamma (1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g)
    (closePhase (copyBeta τ ncp) (y (i, k₀))) with hγdef
  have hcγ : 2 * Complex.I * c = 4 * (copyP τ A i : ℂ) * γ *
      (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) *
        ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)) := by
    refine mul_right_cancel₀ hw ?_
    rw [hu, hcdef, mul_div_assoc', div_mul_cancel₀ _ hw]
    have h1 : 4 * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * γ * (1 + w * g) = 2 * Complex.I * w := hγ
    linear_combination (-1 : ℂ) * h1 + (-(4 * γ * (1 + w * g))) * hpa'
  ext k l
  rw [physCopyState, evp_scatMatrix_apply, hres, hG', Matrix.add_apply]
  simp only [closeAggregate]
  rw [hB, hB, hB, hsq k, hsq l, Complex.ofReal_mul, Complex.ofReal_mul]
  generalize ((if k = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = Ek
  generalize ((if l = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = El
  generalize ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) = uk at hcγ ⊢
  linear_combination (-(Ek * El * uk * G k i * G i l * ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ)))
      * hcγ + (-(4 * (copyP τ A i : ℂ) * γ * Ek * El * uk * G k i * G i l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) *
        (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ))))
      * Complex.I_mul_I
omit [NeZero N] in
/-- `t_x ≥ 0`. -/
private theorem evi_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (Site N × Fin ncp)) (x : Site N) : 0 ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have := mul_nonneg this (Nat.cast_nonneg (α := ℝ) (openCount A x))
  linarith


omit [NeZero N] in
/-- The Hamiltonian after closures depends on the shifts of the closed copies only. -/
private theorem evi_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {Y Y' : Site N × Fin ncp → ℝ} (h : ∀ c ∈ A, Y c = Y' c) :
    physHam H σ A Y = physHam H σ A Y' := by
  unfold physHam
  congr 2
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [h _ hk]
  · rfl

private theorem evi_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

omit [NeZero N] in
/-- The shift sum at `x ≠ i` is unchanged by the closure of `(i, k₀)`. -/
private theorem evi_shift_of_ne {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)}
    {i x : Site N} (k₀ : Fin ncp) (hx : x ≠ i) (Y : Site N × Fin ncp → ℝ) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * Y (x, k) else 0) =
      ∑ k, if (x, k) ∈ A then σ x * Y (x, k) else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.mem_insert, hx]

/-- A closure at a site of strength `0` leaves the state unchanged. -/
private theorem evi_state_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} (τ : ℝ)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσ : σ i = 0)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) Y E = physCopyState H σ τ A Y E := by
  have h1 : physHam H σ (insert (i, k₀) A) Y = physHam H σ A Y := by
    unfold physHam
    congr 2
    funext x
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · exact evi_shift_of_ne k₀ hx Y
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · rw [evp_copyT_of_ne k₀ hx]
  unfold physCopyState
  rw [h1, h2]

omit [NeZero N] in
/-- The argument after a closure at `i` agrees with the one before it off the entry `(i, i)`. -/
private theorem evi_arg_of_ne {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (Y : Site N × Fin ncp → ℝ)
    (E : ℝ) {x x' : Site N} (h : x ≠ i ∨ x' ≠ i) :
    scatArg (physHam H σ (insert (i, k₀) A) Y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 x x' =
      scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0 x x' := by
  by_cases hxx : x = x'
  · subst hxx
    have hx : x ≠ i := by tauto
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      evi_shift_of_ne k₀ hx Y, evp_copyT_of_ne k₀ hx]
  · simp [scatArg, physHam, hxx]

omit [NeZero N] in
/-- The argument as a real symmetric part plus an imaginary diagonal. -/
private theorem evi_scatArg_split (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) :
    scatArg H a E 0 = (H - E • (1 : Matrix (Site N) (Site N) ℝ)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [scatArg]; ring
  · simp [scatArg, h]

/-- The quadratic form of a real symmetric matrix is real. -/
private theorem evi_realForm_im {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : Rᵀ = R)
    (v : ι → ℂ) : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : ∑ i, ∑ j, R i j * (star (v i) * v j).im =
      -∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hR i) j
    rw [Matrix.transpose_apply] at this
    rw [h2, ← this]
    ring
  rw [h1]
  linarith

/-- The imaginary part of the quadratic form of a diagonal matrix. -/
private theorem evi_diag_form_im {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (v : ι → ℂ) : (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

/-- A kernel vector of a singular argument vanishes where the strength is positive. -/
private theorem evi_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ scatArg H a E 0 *ᵥ v = 0 ∧ ∀ x, 0 < a x → v x = 0 := by
  rw [isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, hMv, fun x hx => ?_⟩
  have hR : (H - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = H - E • 1 := by
    rw [Matrix.transpose_sub, hH, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [evi_scatArg_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    evi_realForm_im _ hR, evi_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

/-- A singular argument stays singular after a closure at a site of positive strength. -/
private theorem evi_singular_insert {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσi : 0 < σ i)
    (hti : 0 < copyT τ A i)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ)
    (h : ¬ IsUnit (scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ (insert (i, k₀) A) Y)
      (physAbsorb σ τ (insert (i, k₀) A)) E 0).det := by
  have hpt : (physHam H σ A Y)ᵀ = physHam H σ A Y := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (evi_copyT_nonneg hτ0 hτ1 A x)
  obtain ⟨v, hv, hMv, hva⟩ := evi_kernel hpt ha E h
  have hvi : v i = 0 := hva i (mul_pos hσi hti)
  rw [isUnit_iff_ne_zero, not_not]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  funext x
  have := congrFun hMv x
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
  rw [← this]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases hx' : x' = i
  · subst hx'; rw [hvi, mul_zero, mul_zero]
  · rw [evi_arg_of_ne k₀ Y E (Or.inr hx')]

/-- At scale `β = 0`, closing an open copy with shift `0` leaves the state unchanged. -/
private theorem ev_state_beta_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    (hβ : copyBeta τ ncp = 0) {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) (Y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) (Function.update Y (i, k₀) 0) E =
      physCopyState H σ τ A Y E := by
  have h1 : physHam H σ (insert (i, k₀) A) (Function.update Y (i, k₀) 0) = physHam H σ A Y := by
    unfold physHam
    congr 2
    funext x
    rw [evp_shift_insert ha]
    simp only [Function.update_self, mul_zero, ite_self, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [Function.update_of_ne (fun h : (x, k) = (i, k₀) => ha (h ▸ hk))]
    · rfl
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x
    simp only [physAbsorb, copyT, hβ, zero_mul]
  unfold physCopyState
  rw [h1, h2]

end Physical

/-! ### A closure on a zero row -/

section Degenerate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A zero row: if `σ_row = 0` (with `p < 1`) the aggregate update is `B` itself. -/
private theorem ev_aggregate_zero_row {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) {j : ι} (hσ : closeRowSigma S p j = 0) (γ : ℂ) :
    closeAggregate S p j γ = S - 1 := by
  have h1 := ev_W_le_alpha S j j
  have h0 := ev_W_nonneg S j j
  have hα : scatAlpha S j = 0 := by
    unfold closeRowSigma at hσ
    nlinarith [mul_nonneg hp0 h0, mul_nonneg (sub_nonneg.2 hp1.le) h0]
  have hrow : ∀ k, (S - 1) j k = 0 := fun k => by
    have h1 := ev_W_le_alpha S j k
    have h0 := ev_W_nonneg S j k
    have h2 : scatW S j k = 0 := by linarith
    unfold scatW at h2
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  have hcol : ∀ k, (S - 1) k j = 0 := fun k => by rw [ev_B_symm hsym j k]; exact hrow k
  ext k l
  unfold closeAggregate
  by_cases hk : k = j
  · subst hk; simp [hrow]
  · by_cases hl : l = j
    · subst hl; simp [hcol]
    · simp [hk, hl, hcol]

end Degenerate

/-! ### The squared rate on the experiment

The squared-jump rate of `ℋ(v)` at a state of the experiment is a sum over the closing sites
`j`, weighted by the number `n_j` of open copies at `j`, of the mean squared jump of one closure
at `j`. -/

section Experiment

/-- The shift law at scale `0` is the point mass at `0`. -/
private theorem ev_shiftLaw_zero {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Λ : ℝ) :
    shiftLaw χ Λ 0 = Measure.dirac 0 := by
  unfold shiftLaw
  rw [cauchyMeasure_zero_scale, dirac_withDensity]
  simp [hχ.2.2.2.1 0 (by norm_num)]

/-- `2p(1 − p)(1 − Re s) ≤ 1 − |1 + p(s − 1)|²` for `|s| ≤ 1`. -/
private theorem evi_b_sq {s : ℂ} (hs : ‖s‖ ≤ 1) (p : ℝ) :
    2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖1 + (p : ℂ) * (s - 1)‖ ^ 2 := by
  have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
    have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.sub_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul, sub_zero,
    Complex.add_im, Complex.mul_im, add_zero, zero_add]
  nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 hsn)]

/-- The closure denominator `1 − z b` does not vanish at a unit phase `z = (y + iβ)/(y − iβ)`,
`β > 0`, for `b = 1 + p(s − 1)`, `|s| ≤ 1`, `0 < p < 1`. -/
private theorem evi_hd {s : ℂ} (hs : ‖s‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    1 - closePhase β y * (1 + (p : ℂ) * (s - 1)) ≠ 0 := by
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have him : s.im = 0 := by nlinarith
    have hs1 : s = 1 := Complex.ext (by simp [heq]) (by simp [him])
    rw [hs1, sub_self, mul_zero, add_zero, mul_one]
    intro h
    have hden : (y : ℂ) - β * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    have h1 : closePhase β y = 1 := by linear_combination -h
    unfold closePhase at h1
    rw [div_eq_one_iff_eq hden] at h1
    have := congrArg Complex.im h1
    simp at this
    linarith
  · have hb := evi_b_sq hs p
    have hpos : 0 < 2 * p * (1 - p) * (1 - s.re) := by
      have : 0 < 1 - p := by linarith
      have : 0 < 1 - s.re := by linarith
      positivity
    have hb1 : ‖1 + (p : ℂ) * (s - 1)‖ < 1 := by
      have := norm_nonneg (1 + (p : ℂ) * (s - 1))
      nlinarith
    intro h
    have h1 : closePhase β y * (1 + (p : ℂ) * (s - 1)) = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_closePhase hβ, one_mul, norm_one] at h2
    linarith



variable (e : Experiment)

/-- The open copy labels counted by site: `Σ_{a ∉ A} f(i(a)) = Σ_i n_i f(i)`. -/
private theorem ev_fiber_sum (A : Finset (Fin e.m)) (f : Site e.N → ℝ) :
    ∑ a ∈ Aᶜ, f (e.lab.symm a).1 = ∑ i, (openCount (e.closed A) i : ℝ) * f i := by
  have hmem : ∀ c : e.Lab, c ∈ e.closed A ↔ e.lab c ∈ A := fun c => by
    simp [Experiment.closed, Finset.mem_map_equiv]
  have hc : Aᶜ = Finset.univ.filter fun a => a ∉ A := by ext; simp
  rw [hc, Finset.sum_filter, ← e.lab.sum_comp]
  simp only [Equiv.symm_apply_apply, ← hmem]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun a _ => show f (i, a).1 = f i from rfl),
    Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The mean squared jump `D_j` of one closure at the site `j`, and `0` at a site of strength
`0` or with `σ_row = 0`. -/
def entropyVar_Dj (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (v : Site e.N → Site e.N → ℝ)
    (Lf : Site e.N → Site e.N → ℝ → ℝ) (j : Site e.N) : ℝ :=
  if 0 < w.2 j ∧ closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) j) j ≠ 0 then
    ∫ z, (entropyHL (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) j) j
      (closePhase (copyBeta e.τ e.ncp) z)) v Lf - entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift
  else 0

/-- `D_j ≥ 0`. -/
private theorem ev_Dj_nonneg (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (v : Site e.N → Site e.N → ℝ) (Lf : Site e.N → Site e.N → ℝ → ℝ) (j : Site e.N) :
    0 ≤ entropyVar_Dj e w A y v Lf j := by
  unfold entropyVar_Dj
  split_ifs
  · exact integral_nonneg fun z => sq_nonneg _
  · exact le_rfl

/-- The state before a closure does not depend on the shift of the closing copy. -/
private theorem ev_state_update {w : e.Sample} {A : Finset (Fin e.m)} {c : e.Lab}
    (hc : c ∉ e.closed A) (y : Fin e.m → ℝ) (z : ℝ) :
    physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (Function.update (y ∘ e.lab) c z)
      e.cc.E = e.state w A y := by
  have h : physHam (torusHam e.N w.1) w.2 (e.closed A) (Function.update (y ∘ e.lab) c z) =
      physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab) :=
    evi_physHam_congr _ _ fun c' hc' => by
      rw [Function.update_of_ne (fun h : c' = c => hc (h ▸ hc'))]
  unfold physCopyState Experiment.state
  rw [h]
  rfl

/-- The state after the closure of the open copy `(i, k₀)` with shift `z`, for an invertible
argument and `σ_i > 0`: `S' = 1 + B'` with `B'` the update (37.4) at `p = p_i`, and `S'` is
unitary. -/
private theorem ev_after (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det)
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) {i : Site e.N} {k₀ : Fin e.ncp}
    (hσi : 0 < w.2 i) (hca : (i, k₀) ∉ e.closed A) (z : ℝ) :
    1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
        (closePhase (copyBeta e.τ e.ncp) z) ∈ unitaryGroup (Site e.N) ℂ ∧
    physCopyState (torusHam e.N w.1) w.2 e.τ (insert (i, k₀) (e.closed A))
        (Function.update (y ∘ e.lab) (i, k₀) z) e.cc.E =
      1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
        (closePhase (copyBeta e.τ e.ncp) z) := by
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hS := (e.state_unitary hτ0 hτ1.le hw A y).1
  have hn : (1 : ℝ) ≤ openCount (e.closed A) i := by
    have := evp_openCount_self hca
    exact_mod_cast (show 1 ≤ openCount (e.closed A) i by omega)
  have ht : 0 < copyT e.τ (e.closed A) i := by
    unfold copyT; nlinarith
  have hp0 : 0 < copyP e.τ (e.closed A) i := div_pos hβ ht
  have hYz := ev_state_update e (w := w) hca y z
  have hinv' : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A)
      (Function.update (y ∘ e.lab) (i, k₀) z)) (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det := by
    have h : physHam (torusHam e.N w.1) w.2 (e.closed A) (Function.update (y ∘ e.lab) (i, k₀) z) =
        physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab) :=
      evi_physHam_congr _ _ fun c' hc' => by
        rw [Function.update_of_ne (fun h : c' = (i, k₀) => hca (h ▸ hc'))]
    rw [h]; exact hinv
  have hdiag : ‖e.state w A y i i‖ ≤ 1 := by
    have h1 : ‖e.state w A y i i‖ ^ 2 ≤ 1 := by
      rw [← ev_row_norm hS i]
      exact Finset.single_le_sum (f := fun k => ‖e.state w A y i k‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (e.state w A y i i)]
  have hd : 1 - closePhase (copyBeta e.τ e.ncp) (Function.update (y ∘ e.lab) (i, k₀) z (i, k₀)) *
      (1 + (copyP e.τ (e.closed A) i : ℂ) * (physCopyState (torusHam e.N w.1) w.2 e.τ
        (e.closed A) (Function.update (y ∘ e.lab) (i, k₀) z) e.cc.E - 1) i i) ≠ 0 := by
    rw [Function.update_self, hYz]
    have : (e.state w A y - 1) i i = e.state w A y i i - 1 := by simp [Matrix.sub_apply]
    rw [this]
    exact evi_hd hdiag hp0 (by linarith [hp i]) hβ z
  obtain ⟨hU', hst⟩ := ev_physCopyState_insert hτ0 hτ1 hncp hσi hca _ e.cc.E hinv' hd
  have heq : physCopyState (torusHam e.N w.1) w.2 e.τ (insert (i, k₀) (e.closed A))
      (Function.update (y ∘ e.lab) (i, k₀) z) e.cc.E =
      1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
        (closePhase (copyBeta e.τ e.ncp) z) := by
    rw [hst, hYz, Function.update_self]
    rfl
  refine ⟨?_, heq⟩
  rw [← heq]
  exact scatMatrix_mem_unitaryGroup (physHam_symm (ncp := e.ncp) w.1 w.2 _ _)
    (fun x => mul_nonneg (hw x) (evi_copyT_nonneg hτ0 hτ1.le _ x)) _ hU'

/-- One closure of the experiment: the mean squared jump of `ℋ(v)` is at most `D_j`. -/
private theorem ev_close_sq (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) (v : Site e.N → Site e.N → ℝ)
    (Lf : Site e.N → Site e.N → ℝ → ℝ) {a : Fin e.m} (ha : a ∉ A) :
    ∫ z, (entropyHL (e.state w (insert a A) (Function.update y a z)) v Lf -
        entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift ≤ entropyVar_Dj e w A y v Lf (e.lab.symm
            a).1 := by
  rcases hc : e.lab.symm a with ⟨i, k₀⟩
  have hca : (i, k₀) ∉ e.closed A := by
    simp only [Experiment.closed, Finset.mem_map_equiv, Equiv.symm_symm]
    rw [← hc, Equiv.apply_symm_apply]; exact ha
  have hins : e.closed (insert a A) = insert (i, k₀) (e.closed A) := by
    simp only [Experiment.closed, Finset.map_insert, Equiv.coe_toEmbedding, hc]
  have hupd : ∀ z, (Function.update y a z) ∘ e.lab =
      Function.update (y ∘ e.lab) (i, k₀) z := fun z => by
    rw [Function.update_comp_equiv, hc]
  have hst : ∀ z, e.state w (insert a A) (Function.update y a z) =
      physCopyState (torusHam e.N w.1) w.2 e.τ (insert (i, k₀) (e.closed A))
        (Function.update (y ∘ e.lab) (i, k₀) z) e.cc.E := fun z => by
    rw [Experiment.state, hins, hupd]
  have hD := ev_Dj_nonneg e w A y v Lf i
  simp only [hst]
  -- a closure that leaves the state unchanged
  have hzero : (∀ z, physCopyState (torusHam e.N w.1) w.2 e.τ (insert (i, k₀) (e.closed A))
      (Function.update (y ∘ e.lab) (i, k₀) z) e.cc.E = e.state w A y) →
      ∫ z, (entropyHL (physCopyState (torusHam e.N w.1) w.2 e.τ (insert (i, k₀) (e.closed A))
        (Function.update (y ∘ e.lab) (i, k₀) z) e.cc.E) v Lf -
          entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift ≤ entropyVar_Dj e w A y v Lf i := by
    intro h
    simp only [h, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    exact hD
  rcases (hw i).eq_or_lt with hσ0 | hσi
  · refine hzero fun z => ?_
    rw [evi_state_zero e.τ k₀ hσ0.symm, ev_state_update e (w := w) hca y z]
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hn : (1 : ℝ) ≤ openCount (e.closed A) i := by
    have := evp_openCount_self hca
    exact_mod_cast (show 1 ≤ openCount (e.closed A) i by omega)
  have ht : 0 < copyT e.τ (e.closed A) i := by
    unfold copyT; nlinarith
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det
  · have hS := e.state_unitary hτ0 hτ1.le hw A y
    have haf := ev_after e hτ0 hτ1 hncp hw hinv hp hσi hca
    by_cases hσ : closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) i) i = 0
    · refine hzero fun z => ?_
      rw [(haf z).2, closeNew, ev_aggregate_zero_row (p := copyP e.τ (e.closed A) i) hS.2
        (div_pos hβ ht).le (by linarith [hp i]) hσ]
      abel
    · simp only [fun z => (haf z).2]
      unfold entropyVar_Dj
      split_ifs with h
      · exact le_rfl
      · exact absurd ⟨hσi, hσ⟩ h
  · refine hzero fun z => ?_
    have hH : (torusHam e.N w.1)ᵀ = torusHam e.N w.1 := by
      have := physHam_symm (ncp := e.ncp) w.1 w.2 ∅ (fun _ => 0)
      simpa [physHam] using this
    have hinv' : ¬ IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A)
        (Function.update (y ∘ e.lab) (i, k₀) z)) (physAbsorb w.2 e.τ (e.closed A))
        e.cc.E 0).det := by
      have h : physHam (torusHam e.N w.1) w.2 (e.closed A)
          (Function.update (y ∘ e.lab) (i, k₀) z) =
          physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab) :=
        evi_physHam_congr _ _ fun c' hc' => by
          rw [Function.update_of_ne (fun h : c' = (i, k₀) => hca (h ▸ hc'))]
      rw [h]; exact hinv
    have h1 := evi_singular_insert hH hw hτ0 hτ1.le k₀ hσi ht _ e.cc.E hinv'
    have hS1 : e.state w A y = 1 := evi_scat_singular _ _ _ hinv
    rw [hS1]
    exact evi_scat_singular _ _ _ h1

/-- The squared rate at a state of the experiment is at most `Σ_j n_j D_j`. -/
private theorem ev_gamma_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) (v : Site e.N → Site e.N → ℝ)
    (Lf : Site e.N → Site e.N → ℝ → ℝ) :
    clockSqRate (fun _ => e.shift) (fun A' y' _ => entropyHL (e.state w A' y') v Lf) A y 0 ≤
      ∑ j, (openCount (e.closed A) j : ℝ) * entropyVar_Dj e w A y v Lf j := by
  unfold clockSqRate
  rw [← ev_fiber_sum e A]
  refine Finset.sum_le_sum fun a ha => ?_
  exact ev_close_sq e hτ0 hτ1 hncp hw hp v Lf (Finset.mem_compl.1 ha)

/-- At scale `β = 0` the squared rate vanishes. -/
private theorem ev_gamma_zero (hχ : IsShiftCutoff e.χ) (hβ : copyBeta e.τ e.ncp = 0)
    (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (v : Site e.N → Site e.N → ℝ)
    (Lf : Site e.N → Site e.N → ℝ → ℝ) :
    clockSqRate (fun _ => e.shift) (fun A' y' _ => entropyHL (e.state w A' y') v Lf) A y 0 = 0 := by
  have hsh : e.shift = Measure.dirac 0 := by
    rw [Experiment.shift, hβ, Real.toNNReal_zero]
    exact ev_shiftLaw_zero hχ _
  unfold clockSqRate
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [hsh, integral_dirac]
  rcases hc : e.lab.symm a with ⟨i, k₀⟩
  have hca : (i, k₀) ∉ e.closed A := by
    simp only [Experiment.closed, Finset.mem_map_equiv, Equiv.symm_symm]
    rw [← hc, Equiv.apply_symm_apply]; exact Finset.mem_compl.1 ha
  have hins : e.closed (insert a A) = insert (i, k₀) (e.closed A) := by
    simp only [Experiment.closed, Finset.map_insert, Equiv.coe_toEmbedding, hc]
  have hupd : (Function.update y a 0) ∘ e.lab = Function.update (y ∘ e.lab) (i, k₀) 0 := by
    rw [Function.update_comp_equiv, hc]
  have hst : e.state w (insert a A) (Function.update y a 0) = e.state w A y := by
    rw [Experiment.state, hins, hupd, ev_state_beta_zero hβ hca]
    rfl
  beta_reduce
  rw [hst, sub_self]
  norm_num

end Experiment

/-! ### Summation over the closing sites -/

section Total

variable (e : Experiment)

/-- `p'_j = p_j` where a copy is open and `1/32` elsewhere, the closure parameter fed to
(43.19). -/
def entropyVar_Pp (A : Finset (Fin e.m)) (j : Site e.N) : ℝ :=
  if 0 < openCount (e.closed A) j then copyP e.τ (e.closed A) j else 1 / 32

/-- The squared rate at one closing site `j` of the experiment. -/
private theorem ev_rate_site {χ : ℝ → ℝ} {c₀ : ℝ}
    (hU : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ b : ℂ, ‖b‖ < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖closeU b z‖ ≤ 1 + ‖b‖) ∧
      ∫ y, closeU b (closePhase β y) ∂shiftLaw χ Λ β.toNNReal =
        (closeAperture b : ℂ) * closeMean (shiftLaw χ Λ β.toNNReal) β b ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal =
        closeAperture b * (1 + 2 * (b * closeMean (shiftLaw χ Λ β.toNNReal) β b).re) ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal ≤ 2 * closeAperture b)
    (hχe : e.χ = χ) (hM : 0 < e.M) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hrat : copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det)
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) {ℓ vs : ℝ} (hℓ : 0 ≤ ℓ)
    {v : Site e.N → Site e.N → ℝ} {Lf : Site e.N → Site e.N → ℝ → ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (hL : ∀ i k, IsLogSmooth ℓ (Lf i k))
    (j : Site e.N) :
    (openCount (e.closed A) j : ℝ) * entropyVar_Dj e w A y v Lf j ≤
      2 * ((openCount (e.closed A) j : ℝ) * ∫ z, (2 * (∑ i, ∑ k,
        starRingEnd ℂ (entropyVar_Lm (e.state w A y) v Lf i k) *
          closeU (closeB0 (e.state w A y) (entropyVar_Pp e A j) j) (closePhase (copyBeta e.τ
              e.ncp) z) *
          closeC (e.state w A y) (entropyVar_Pp e A j) j i k).re) ^ 2
          ∂shiftLaw χ (shiftCut e.M / markProb e.M) (copyBeta e.τ e.ncp).toNNReal) +
        2200000 * ℓ ^ 2 * vs * (scatAlpha (e.state w A y) j * entropyVar_T (e.state w A y) v j +
          scatAlpha (e.state w A y) j * entropyVar_Hs (e.state w A y) v j + entropyVar_I (e.state
              w A y) v j) := by
  set S := e.state w A y with hSdef
  set n := openCount (e.closed A) j with hndef
  have hS := e.state_unitary hτ0 hτ1.le hw A y
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hRHS : 0 ≤ 2 * ((n : ℝ) * ∫ z, (2 * (∑ i, ∑ k,
        starRingEnd ℂ (entropyVar_Lm S v Lf i k) *
          closeU (closeB0 S (entropyVar_Pp e A j) j) (closePhase (copyBeta e.τ e.ncp) z) *
          closeC S (entropyVar_Pp e A j) j i k).re) ^ 2
          ∂shiftLaw χ (shiftCut e.M / markProb e.M) (copyBeta e.τ e.ncp).toNNReal) +
        2200000 * ℓ ^ 2 * vs * (scatAlpha S j * entropyVar_T S v j +
          scatAlpha S j * entropyVar_Hs S v j + entropyVar_I S v j) := by
    have hv0 : ∀ i k, 0 ≤ v i k := fun i k => (hv i k).1
    have h1 : 0 ≤ entropyVar_T S v j := by
      unfold entropyVar_T scatP
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (div_nonneg (ev_W_nonneg S j i) (ev_alpha_nonneg S j))
          (div_nonneg (ev_W_nonneg S j k) (ev_alpha_nonneg S j))) (hv0 i k)
    have h2 : 0 ≤ entropyVar_Hs S v j := by
      unfold entropyVar_Hs
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
      have q1 : 0 ≤ wQ (scatW S) i j := by
        unfold wQ wAlpha
        exact div_nonneg (ev_W_nonneg S i j)
          (mul_nonneg (ev_alpha_nonneg S i) (ev_alpha_nonneg S j))
      have q2 : 0 ≤ wQ (scatW S) k j := by
        unfold wQ wAlpha
        exact div_nonneg (ev_W_nonneg S k j)
          (mul_nonneg (ev_alpha_nonneg S k) (ev_alpha_nonneg S j))
      exact mul_nonneg (mul_nonneg (hv0 i k) (ev_W_nonneg S i k)) (add_nonneg q1 q2)
    have h3 : 0 ≤ entropyVar_I S v j := by
      unfold entropyVar_I
      exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (ev_W_nonneg S j k) (hv0 j k))
        (Finset.sum_nonneg fun i _ => mul_nonneg (ev_W_nonneg S i j) (hv0 i j))
    have h4 := integral_nonneg (μ := shiftLaw χ (shiftCut e.M / markProb e.M)
      (copyBeta e.τ e.ncp).toNNReal) fun z => sq_nonneg (2 * (∑ i, ∑ k,
        starRingEnd ℂ (entropyVar_Lm S v Lf i k) *
          closeU (closeB0 S (entropyVar_Pp e A j) j) (closePhase (copyBeta e.τ e.ncp) z) *
          closeC S (entropyVar_Pp e A j) j i k).re)
    have := ev_alpha_nonneg S j
    positivity
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 : (n : ℝ) * entropyVar_Dj e w A y v Lf j = 0 := by rw [hn, Nat.cast_zero, zero_mul]
    rw [h0]; exact hRHS
  unfold entropyVar_Dj
  split_ifs with hc
  swap
  · rw [mul_zero]; exact hRHS
  obtain ⟨hσi, hσ⟩ := hc
  have hPp : entropyVar_Pp e A j = copyP e.τ (e.closed A) j := by
    unfold entropyVar_Pp; rw [← hndef]; simp [hn]
  rw [hPp]
  -- a free label at `j`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin e.ncp, (j, k₀) ∉ e.closed A := by
    have := Finset.card_pos.1 hn
    obtain ⟨k₀, hk⟩ := this
    exact ⟨k₀, (Finset.mem_filter.1 hk).2⟩
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hΛ : 0 < shiftCut e.M / markProb e.M :=
    div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < copyT e.τ (e.closed A) j := by
    unfold copyT; rw [← hndef]; nlinarith
  have hp0 : 0 < copyP e.τ (e.closed A) j := div_pos hβ ht
  have hnp : (n : ℝ) * copyP e.τ (e.closed A) j ≤ 1 := by
    unfold copyP
    rw [mul_div_assoc', div_le_one ht]
    unfold copyT; rw [← hndef]; nlinarith
  have hS' : ∀ z, 1 + closeNew S (copyP e.τ (e.closed A) j) j
      (closePhase (copyBeta e.τ e.ncp) z) ∈ unitaryGroup (Site e.N) ℂ :=
    fun z => (ev_after e hτ0 hτ1 hncp hw hinv hp hσi hk₀ z).1
  have hsh : e.shift = shiftLaw χ (shiftCut e.M / markProb e.M) (copyBeta e.τ e.ncp).toNNReal := by
    rw [Experiment.shift, hχe]
  rw [hsh]
  exact ev_jump_rate hU hβ hΛ hrat hS.1 hS.2 hp0 (hp j) hσ hS' hnp hℓ hv hvs hL

/-- `Σ_{ik} |𝖫_{ik}|² ≤ 4ℓ² v_* d(v)`. -/
private theorem ev_Lm_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) {ℓ vs : ℝ}
    {v : ι → ι → ℝ} {Lf : ι → ι → ℝ → ℝ} (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs)
    (hL : ∀ i k, IsLogSmooth ℓ (Lf i k)) :
    ∑ i, ∑ k, ‖entropyVar_Lm S v Lf i k‖ ^ 2 ≤ 4 * ℓ ^ 2 * vs * wEnergy S v := by
  unfold wEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hD := ev_D_le (hL i k) (scatAlpha S i * scatAlpha S k) (scatW S i k)
  have hℓ := ev_ls_nonneg (hL i k)
  have hD2 : entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) ^ 2 ≤ 4 * ℓ ^ 2
      := by
    have := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2
    nlinarith
  have hv2 : v i k ^ 2 ≤ vs * v i k := by nlinarith [(hv i k).1, (hv i k).2]
  have e1 : ‖entropyVar_Lm S v Lf i k‖ ^ 2 = v i k ^ 2 *
      entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) ^ 2 * scatW S i k := by
    unfold entropyVar_Lm scatW
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [e1]
  have hW := ev_W_nonneg S i k
  have hvs' : 0 ≤ vs := (hv i k).1.trans (hv i k).2
  calc v i k ^ 2 * entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) ^ 2 *
      scatW S i k
      ≤ (vs * v i k) * (4 * ℓ ^ 2) * scatW S i k :=
        mul_le_mul_of_nonneg_right (mul_le_mul hv2 hD2 (sq_nonneg _)
          (mul_nonneg hvs' (hv i k).1)) hW
    _ = 4 * ℓ ^ 2 * vs * (scatW S i k * v i k) := by ring

end Total

/-! ### The entry function `L` of (43.10) and the cut weight -/

section Average

/-- `log(1 + c e^t)` has derivative `c e^t/(1 + c e^t)`. -/
private theorem ev_logc_deriv {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    HasDerivAt (fun t => Real.log (1 + c * Real.exp t)) (c * Real.exp t / (1 + c * Real.exp t))
      t := by
  have h1 : HasDerivAt (fun t => 1 + c * Real.exp t) (c * Real.exp t) t := by
    simpa using ((Real.hasDerivAt_exp t).const_mul c).const_add 1
  have hpos : 0 < 1 + c * Real.exp t := by positivity
  exact h1.log hpos.ne'

/-- `c e^t/(1 + c e^t)` has derivative `c e^t/(1 + c e^t)²`. -/
private theorem ev_sig_deriv {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    HasDerivAt (fun t => c * Real.exp t / (1 + c * Real.exp t))
      (c * Real.exp t / (1 + c * Real.exp t) ^ 2) t := by
  have h1 : HasDerivAt (fun t => c * Real.exp t) (c * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul c
  have h2 : HasDerivAt (fun t => 1 + c * Real.exp t) (c * Real.exp t) t := h1.const_add 1
  have hpos : 0 < 1 + c * Real.exp t := by positivity
  convert h1.div h2 hpos.ne' using 1
  field_simp
  ring

/-- `0 ≤ x/(1 + x) ≤ 1` and `0 ≤ x/(1 + x)² ≤ 1` for `x ≥ 0`. -/
private theorem ev_frac_bounds {x : ℝ} (hx : 0 ≤ x) :
    (0 ≤ x / (1 + x) ∧ x / (1 + x) ≤ 1) ∧ (0 ≤ x / (1 + x) ^ 2 ∧ x / (1 + x) ^ 2 ≤ 1) := by
  have hp : 0 < 1 + x := by linarith
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · rw [div_le_one hp]; linarith
  · rw [div_le_one (by positivity)]; nlinarith

/-- `L(e^t) = log(1 + (1 + A)e^t) − log(1 + e^t)` for the entry function `L` of (43.10). -/
private theorem ev_logL_exp {A : ℝ} (hA : 0 ≤ A) (t : ℝ) :
    logL A (Real.exp t) = Real.log (1 + (1 + A) * Real.exp t) - Real.log (1 + 1 * Real.exp t) := by
  have h1 : 0 < 1 + Real.exp t := by positivity
  have h2 : 0 < 1 + (1 + A) * Real.exp t := by positivity
  unfold logL
  rw [← Real.log_div h2.ne' (by rw [one_mul]; exact h1.ne')]
  congr 1
  field_simp
  ring

/-- The entry function `L(q) = log(1 + Aq/(1 + q))` of (43.10) satisfies the bounds of
§43.2.4 with `ℓ = log(2 + A)`, for `A ≥ 1`. -/
private theorem ev_logL_smooth {A : ℝ} (hA : 1 ≤ A) :
    IsLogSmooth (Real.log (2 + A)) (logL A) := by
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hB : (0 : ℝ) ≤ 1 + A := by linarith
  have hℓ1 : 1 ≤ Real.log (2 + A) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hf : (fun t => logL A (Real.exp t)) =
      fun t => Real.log (1 + (1 + A) * Real.exp t) - Real.log (1 + 1 * Real.exp t) :=
    funext (ev_logL_exp hA0)
  have hd : deriv (fun t => logL A (Real.exp t)) = fun t =>
      (1 + A) * Real.exp t / (1 + (1 + A) * Real.exp t) -
        1 * Real.exp t / (1 + 1 * Real.exp t) := by
    rw [hf]
    funext t
    exact ((ev_logc_deriv hB t).sub (ev_logc_deriv zero_le_one t)).deriv
  have hd2 : ∀ t, iteratedDeriv 2 (fun t => logL A (Real.exp t)) t =
      (1 + A) * Real.exp t / (1 + (1 + A) * Real.exp t) ^ 2 -
        1 * Real.exp t / (1 + 1 * Real.exp t) ^ 2 := by
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    exact ((ev_sig_deriv hB t).sub (ev_sig_deriv zero_le_one t)).deriv
  have hBe : ∀ t, 0 ≤ (1 + A) * Real.exp t := fun t => by positivity
  have h1e : ∀ t, 0 ≤ 1 * Real.exp t := fun t => by positivity
  refine ⟨?_, ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have h : ContinuousAt (fun q : ℝ => 1 + A * q / (1 + q)) 0 :=
      continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num))
    exact (h.log (by norm_num)).continuousWithinAt
  · rw [hf]
    have hc : ∀ c : ℝ, 0 ≤ c → ContDiff ℝ 2 fun t => Real.log (1 + c * Real.exp t) :=
      fun c hc => (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).log
        fun t => (by positivity : (0 : ℝ) < 1 + c * Real.exp t).ne'
    exact (hc _ hB).sub (hc _ zero_le_one)
  · have hq : 0 ≤ A * Real.exp t / (1 + Real.exp t) := by positivity
    have hq1 : A * Real.exp t / (1 + Real.exp t) ≤ A := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_pos t]
    unfold logL
    rw [abs_le]
    constructor
    · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + A * Real.exp t / (1 + Real.exp t))
      linarith
    · exact Real.log_le_log (by linarith) (by linarith)
  · rw [hd, abs_le]
    obtain ⟨⟨a0, a1⟩, -⟩ := ev_frac_bounds (hBe t)
    obtain ⟨⟨b0, b1⟩, -⟩ := ev_frac_bounds (h1e t)
    constructor <;> linarith
  · rw [hd2, abs_le]
    obtain ⟨-, ⟨a0, a1⟩⟩ := ev_frac_bounds (hBe t)
    obtain ⟨-, ⟨b0, b1⟩⟩ := ev_frac_bounds (h1e t)
    constructor <;> linarith

variable {N : ℕ} {CG L₀ : ℝ} {G : ℝ × ℝ → Site N → ℝ}

/-- The cut weight is nonnegative. -/
private theorem ev_cw_nonneg {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    (hG : ∀ y i, 0 ≤ G y i) (L₀ s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ cutWeight ψ b G L₀ s y i k := by
  unfold cutWeight symWeight
  split_ifs
  · refine div_nonneg (mul_nonneg ?_ (add_nonneg (hG y i) (hG y k))) zero_le_two
    unfold profU
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (hψ.pos _).le
    · exact le_rfl
  · exact le_rfl

/-- The cut weight vanishes on the diagonal. -/
private theorem ev_cw_diag (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (L₀ s : ℝ) (y : ℝ × ℝ)
    (i : Site N) : cutWeight ψ b G L₀ s y i i = 0 := by
  unfold cutWeight symWeight profU
  simp

/-- `y ↦ v_{ik}` is integrable on `[0, N)²`. -/
private theorem ev_cw_int (hG : IsSpreadKernel N CG L₀ G) (ψ b : ℝ → ℝ) (s : ℝ)
    (i k : Site N) :
    Integrable (fun y => cutWeight ψ b G L₀ s y i k) (volume.restrict (torusBox N)) := by
  have hGi : ∀ i, Integrable (fun y => G y i) (volume.restrict (torusBox N)) := fun i =>
    Integrable.of_integral_ne_zero (by rw [hG.mass i]; exact one_ne_zero)
  unfold cutWeight symWeight
  split_ifs
  · exact (((hGi i).add (hGi k)).const_mul _).div_const 2
  · exact integrable_zero _ _ _

/-- `y ↦ T_v + d(v)` is integrable on `[0, N)²` for the cut weight. -/
private theorem ev_moment_int [NeZero N] (hG : IsSpreadKernel N CG L₀ G) (ψ b : ℝ → ℝ) (s : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) :
    Integrable (fun y => twoDraw S (cutWeight ψ b G L₀ s y) + wEnergy S (cutWeight ψ b G L₀ s y))
      (volume.restrict (torusBox N)) := by
  unfold twoDraw wEnergy
  refine Integrable.add ?_ ?_
  · refine integrable_finsetSum _ fun j _ => ?_
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun i _ => ?_
    exact integrable_finsetSum _ fun k _ => (ev_cw_int hG ψ b s i k).const_mul _
  · refine integrable_finsetSum _ fun i _ => ?_
    exact integrable_finsetSum _ fun k _ => (ev_cw_int hG ψ b s i k).const_mul _

end Average

/-- (43.19): `Σ_j n_j 𝖤_j |2 Re Σ_{ik} L̄_{ik} U c_{ik}|² ≤ C‖L‖²_HS` for a
coefficient matrix independent of the closing site, `n_j p_j ≤ 1`, `p_j ≤ 1/32`. -/
theorem clock_linear {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ →
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ), S ∈ unitaryGroup ι ℂ →
      Sᵀ = S → ∀ (n : ι → ℕ) (p : ι → ℝ), (∀ j, 0 < p j ∧ p j ≤ 1 / 32) →
      (∀ j, (n j : ℝ) * p j ≤ 1) → ∀ Lm : Matrix ι ι ℂ,
      ∑ j, (n j : ℝ) * ∫ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) *
          closeU (closeB0 S (p j) j) (closePhase β y) * closeC S (p j) j i k).re) ^ 2
          ∂shiftLaw χ Λ β.toNNReal ≤
        C * ∑ i, ∑ k, ‖Lm i k‖ ^ 2 := by
  obtain ⟨c₀, hc₀, hU⟩ := close_U_moments hχ
  refine ⟨c₀, 64, hc₀, by norm_num, ?_⟩
  intro β Λ hβ hΛ hw ι _ _ S hS hsym n p hp hn Lm
  calc _ ≤ ∑ j, 16 * ∑ i, ‖∑ k, starRingEnd ℂ (Lm i k) * (S - 1) j k‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => ev_lin_site hU hβ hΛ hw hS hsym (hp j).1 (hp j).2 j (hn j) Lm
    _ = 16 * ∑ i, ∑ j, ‖∑ k, starRingEnd ℂ (Lm i k) * (S - 1) k j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ev_B_symm hsym]
    _ ≤ 16 * ∑ i, 4 * ∑ k, ‖starRingEnd ℂ (Lm i k)‖ ^ 2 := by
        gcongr with i
        exact ev_vecMul_B hS _
    _ = 64 * ∑ i, ∑ k, ‖Lm i k‖ ^ 2 := by
        simp only [Complex.norm_conj, ← Finset.mul_sum]
        ring


/-- (43.18): `Γ(ℋ(v)) ≤ Cℓ² v_* (d(v) + T_v)` for `0 ≤ v ≤ v_*`, `v_{ii} = 0`, entry
functions bounded by `ℓ` in `log q` and `max p_j ≤ p_m ≤ 1/32`. -/
theorem entropy_var {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → 0 ≤ e.τ →
      e.τ ≤ 1 → copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀ →
    ∀ (w : e.Sample), (∀ x, 0 ≤ w.2 x) → ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (pm : ℝ),
      pm ≤ 1 / 32 → (∀ i, copyP e.τ (e.closed A) i ≤ pm) →
    ∀ (ℓ vs : ℝ) (v : Site e.N → Site e.N → ℝ) (Lf : Site e.N → Site e.N → ℝ → ℝ),
      1 ≤ ℓ → (∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) → (∀ i, v i i = 0) →
      (∀ i k, IsLogSmooth ℓ (Lf i k)) →
      clockSqRate (fun _ => e.shift) (fun A' y' _ => entropyHL (e.state w A' y') v Lf) A y 0 ≤
        C * ℓ ^ 2 * vs * (wEnergy (e.state w A y) v + twoDraw (e.state w A y) v) := by
  obtain ⟨c₁, hc₁, hU⟩ := close_U_moments hχ
  obtain ⟨c₂, C₂, hc₂, hC₂, hlin⟩ := clock_linear hχ
  refine ⟨min c₁ c₂, 8 * C₂ + 8800000, lt_min hc₁ hc₂, by positivity, ?_⟩
  intro e hχe hM hτ0 hτ1 hrat w hw A y pm hpm hpA ℓ vs v Lf hℓ hv _ hL
  set S := e.state w A y with hSdef
  have hS := e.state_unitary hτ0 hτ1 hw A y
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hvs : 0 ≤ vs := ((hv 0 0).1).trans (hv 0 0).2
  have hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32 := fun i => (hpA i).trans hpm
  have hd0 : 0 ≤ wEnergy S v := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (ev_W_nonneg S i k) (hv i k).1
  have hT0 : 0 ≤ twoDraw S v := by
    unfold twoDraw
    refine Finset.sum_nonneg fun j _ => mul_nonneg (ev_alpha_nonneg S j) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (div_nonneg (ev_W_nonneg S j i) (ev_alpha_nonneg S j))
        (div_nonneg (ev_W_nonneg S j k) (ev_alpha_nonneg S j))) (hv i k).1
  have hRHS : 0 ≤ (8 * C₂ + 8800000) * ℓ ^ 2 * vs * (wEnergy S v + twoDraw S v) := by positivity
  -- the degenerate scale `β = 0`
  by_cases hβ0 : copyBeta e.τ e.ncp = 0
  · rw [ev_gamma_zero e (hχe ▸ hχ) hβ0]; exact hRHS
  have hβ : 0 < copyBeta e.τ e.ncp := by
    have : 0 ≤ copyBeta e.τ e.ncp :=
      div_nonneg (by linarith) (Nat.cast_nonneg _)
    exact lt_of_le_of_ne this (Ne.symm hβ0)
  have hncp : 0 < e.ncp := by
    rcases Nat.eq_zero_or_pos e.ncp with h | h
    · exfalso; apply hβ0; unfold copyBeta; rw [h]; simp
    · exact h
  have hτ1' : e.τ < 1 := by
    by_contra h
    apply hβ0
    unfold copyBeta
    rw [show e.τ = 1 by linarith]; simp
  -- a singular argument: the rate vanishes
  have hΓ := ev_gamma_le e hτ0 hτ1' hncp hw (y := y) hp v Lf
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det
  swap
  · have hS1 : S = 1 := evi_scat_singular _ _ _ hinv
    have hD0 : ∀ j, entropyVar_Dj e w A y v Lf j = 0 := by
      intro j
      unfold entropyVar_Dj
      split_ifs with hc
      · exfalso
        apply hc.2
        rw [← hSdef, hS1]
        simp [closeRowSigma, scatAlpha, scatW]
      · rfl
    refine hΓ.trans ?_
    simp only [hD0, mul_zero, Finset.sum_const_zero]
    exact hRHS
  have hc₀1 : copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₁ :=
    hrat.trans (min_le_left _ _)
  have hc₀2 : copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₂ :=
    hrat.trans (min_le_right _ _)
  have hΛ : 0 < shiftCut e.M / markProb e.M :=
    div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)
  have hsite := fun j => ev_rate_site e hU hχe hM hτ0 hτ1' hncp hc₀1 hw hinv hp hℓ0 hv hvs hL j
  have hpp : ∀ j, 0 < entropyVar_Pp e A j ∧ entropyVar_Pp e A j ≤ 1 / 32 := by
    intro j
    unfold entropyVar_Pp
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ openCount (e.closed A) j := by exact_mod_cast hn
      have ht : 0 < copyT e.τ (e.closed A) j := by unfold copyT; nlinarith
      exact ⟨div_pos hβ ht, hp j⟩
    · norm_num
  have hnp : ∀ j, (openCount (e.closed A) j : ℝ) * entropyVar_Pp e A j ≤ 1 := by
    intro j
    unfold entropyVar_Pp
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ openCount (e.closed A) j := by exact_mod_cast hn
      have ht : 0 < copyT e.τ (e.closed A) j := by unfold copyT; nlinarith
      unfold copyP
      rw [mul_div_assoc', div_le_one ht]
      unfold copyT; nlinarith
    · rw [Nat.eq_zero_of_not_pos hn]; norm_num
  have hL2 := hlin (copyBeta e.τ e.ncp) (shiftCut e.M / markProb e.M) hβ hΛ hc₀2 S hS.1 hS.2
    (fun j => openCount (e.closed A) j) (entropyVar_Pp e A) hpp hnp (entropyVar_Lm S v Lf)
  have hLm := ev_Lm_sum S hv hL
  have hHs := ev_Hs_sum S (fun i k => (hv i k).1) (v := v)
  have hIs := ev_I_sum S v
  have hsum : ∑ j, (scatAlpha S j * entropyVar_T S v j + scatAlpha S j * entropyVar_Hs S v j +
      entropyVar_I S v j) ≤
      twoDraw S v + 2 * wEnergy S v + 2 * wEnergy S v := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hIs]
    have : ∑ j, scatAlpha S j * entropyVar_T S v j = twoDraw S v := rfl
    linarith
  calc clockSqRate (fun _ => e.shift) (fun A' y' _ => entropyHL (e.state w A' y') v Lf) A y 0
      ≤ ∑ j, (openCount (e.closed A) j : ℝ) * entropyVar_Dj e w A y v Lf j := hΓ
    _ ≤ ∑ j, (2 * ((openCount (e.closed A) j : ℝ) * ∫ z, (2 * (∑ i, ∑ k,
          starRingEnd ℂ (entropyVar_Lm S v Lf i k) *
            closeU (closeB0 S (entropyVar_Pp e A j) j) (closePhase (copyBeta e.τ e.ncp) z) *
            closeC S (entropyVar_Pp e A j) j i k).re) ^ 2
            ∂shiftLaw χ (shiftCut e.M / markProb e.M) (copyBeta e.τ e.ncp).toNNReal) +
          2200000 * ℓ ^ 2 * vs * (scatAlpha S j * entropyVar_T S v j +
            scatAlpha S j * entropyVar_Hs S v j + entropyVar_I S v j)) := Finset.sum_le_sum fun j
                _ => hsite j
    _ = 2 * ∑ j, (openCount (e.closed A) j : ℝ) * ∫ z, (2 * (∑ i, ∑ k,
          starRingEnd ℂ (entropyVar_Lm S v Lf i k) *
            closeU (closeB0 S (entropyVar_Pp e A j) j) (closePhase (copyBeta e.τ e.ncp) z) *
            closeC S (entropyVar_Pp e A j) j i k).re) ^ 2
            ∂shiftLaw χ (shiftCut e.M / markProb e.M) (copyBeta e.τ e.ncp).toNNReal +
          2200000 * ℓ ^ 2 * vs * ∑ j, (scatAlpha S j * entropyVar_T S v j +
            scatAlpha S j * entropyVar_Hs S v j + entropyVar_I S v j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (C₂ * (4 * ℓ ^ 2 * vs * wEnergy S v)) +
          2200000 * ℓ ^ 2 * vs * (twoDraw S v + 2 * wEnergy S v + 2 * wEnergy S v) := by
        have hK : 0 ≤ 2200000 * ℓ ^ 2 * vs := by positivity
        gcongr
        exact hL2.trans (mul_le_mul_of_nonneg_left hLm hC₂.le)
    _ ≤ (8 * C₂ + 8800000) * ℓ ^ 2 * vs * (wEnergy S v + twoDraw S v) := by
        have h1 : 0 ≤ ℓ ^ 2 * vs * wEnergy S v := by positivity
        have h2 : 0 ≤ ℓ ^ 2 * vs * twoDraw S v := by positivity
        nlinarith


/-- (43.20): `⟨Γ(ℋ(v))⟩_y ≤ Cℓ²ξ d/V` for the cut weight at a fixed state. -/
theorem entropy_var_avg {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (CG : ℝ) (hCG : 0 < CG) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → 0 ≤ e.τ →
      e.τ ≤ 1 → copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀ →
    ∀ (w : e.Sample), (∀ x, 0 ≤ w.2 x) → ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ),
      (∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) →
    ∀ (Aₗ L₀ β t₀ : ℝ) (b ψ : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ),
      1 ≤ Aₗ → 1 ≤ L₀ → L₀ ≤ e.N → IsSpreadKernel e.N CG L₀ G → 0 < β →
      β ≤ Real.log 2 / 2 → IsLogLip β ψ → (∀ s ∈ Set.Icc 0 t₀, b s ≤ Real.logb 2 L₀) →
    ∀ s ∈ Set.Icc 0 t₀,
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ yc in torusBox e.N, clockSqRate (fun _ => e.shift)
          (fun A' y' _ => entropyH Aₗ (e.state w A' y') (cutWeight ψ b G L₀ s yc)) A y 0 ≤
        C * Real.log (2 + Aₗ) ^ 2 * profTail ψ b L₀ t₀ * (((e.N : ℝ) ^ 2)⁻¹ *
          transEnergy (e.state w A y)) := by
  obtain ⟨c₀, C, hc₀, hC, hvar⟩ := entropy_var hχ
  obtain ⟨C₁, hC₁, hcb⟩ := cut_bounds CG hCG
  obtain ⟨C₂, hC₂, hcm⟩ := cut_moments CG hCG
  refine ⟨c₀, C * C₁ * C₂, hc₀, by positivity, ?_⟩
  intro e hχe hM hτ0 hτ1 hrat w hw A y hp Aₗ L₀ β t₀ b ψ G hA hL1 hLN hG hβ hβ2 hψ hb s hs
  have hS := e.state_unitary hτ0 hτ1 hw A y
  obtain ⟨hc1, -, -, -⟩ := hcb e.N L₀ β t₀ b ψ G hL1 hLN hG hβ hβ2 hψ hb s hs
  obtain ⟨-, -, hc3⟩ := hcm e.N L₀ β t₀ b ψ G hL1 hLN hG hβ hβ2 hψ hb s hs _ hS.1
  have hℓ1 : 1 ≤ Real.log (2 + Aₗ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hvs : 0 ≤ C₁ * profTail ψ b L₀ t₀ :=
    (ev_cw_nonneg hψ b hG.nonneg L₀ s (0, 0) 0 0).trans (hc1 (0, 0) 0 0)
  set K := C * Real.log (2 + Aₗ) ^ 2 * (C₁ * profTail ψ b L₀ t₀) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ yc, clockSqRate (fun _ => e.shift)
      (fun A' y' _ => entropyH Aₗ (e.state w A' y') (cutWeight ψ b G L₀ s yc)) A y 0 ≤
      K * (twoDraw (e.state w A y) (cutWeight ψ b G L₀ s yc) +
        wEnergy (e.state w A y) (cutWeight ψ b G L₀ s yc)) := by
    intro yc
    have h := hvar e hχe hM hτ0 hτ1 hrat w hw A y (1 / 32) le_rfl hp (Real.log (2 + Aₗ))
      (C₁ * profTail ψ b L₀ t₀) (cutWeight ψ b G L₀ s yc) (fun _ _ => logL Aₗ) hℓ1
      (fun i k => ⟨ev_cw_nonneg hψ b hG.nonneg L₀ s yc i k, hc1 yc i k⟩)
      (ev_cw_diag ψ b G L₀ s yc) (fun _ _ => ev_logL_smooth hA)
    rw [hK, add_comm (twoDraw _ _)]
    exact h
  have hΓ0 : ∀ yc, 0 ≤ clockSqRate (fun _ => e.shift)
      (fun A' y' _ => entropyH Aₗ (e.state w A' y') (cutWeight ψ b G L₀ s yc)) A y 0 :=
    fun yc => Finset.sum_nonneg fun a _ => integral_nonneg fun z => sq_nonneg _
  have hint : ∫ yc in torusBox e.N, clockSqRate (fun _ => e.shift)
      (fun A' y' _ => entropyH Aₗ (e.state w A' y') (cutWeight ψ b G L₀ s yc)) A y 0 ≤
      K * (C₂ * transEnergy (e.state w A y)) := by
    calc _ ≤ ∫ yc in torusBox e.N, K * (twoDraw (e.state w A y) (cutWeight ψ b G L₀ s yc) +
          wEnergy (e.state w A y) (cutWeight ψ b G L₀ s yc)) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hΓ0)
            ((ev_moment_int hG ψ b s _).const_mul K) (Filter.Eventually.of_forall hpt)
      _ = K * ∫ yc in torusBox e.N, (twoDraw (e.state w A y) (cutWeight ψ b G L₀ s yc) +
          wEnergy (e.state w A y) (cutWeight ψ b G L₀ s yc)) := integral_const_mul _ _
      _ ≤ K * (C₂ * transEnergy (e.state w A y)) := mul_le_mul_of_nonneg_left hc3 hK0
  have hN : (0 : ℝ) ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ yc in torusBox e.N, clockSqRate (fun _ => e.shift)
        (fun A' y' _ => entropyH Aₗ (e.state w A' y') (cutWeight ψ b G L₀ s yc)) A y 0
      ≤ ((e.N : ℝ) ^ 2)⁻¹ * (K * (C₂ * transEnergy (e.state w A y))) :=
        mul_le_mul_of_nonneg_left hint hN
    _ = C * C₁ * C₂ * Real.log (2 + Aₗ) ^ 2 * profTail ψ b L₀ t₀ * (((e.N : ℝ) ^ 2)⁻¹ *
          transEnergy (e.state w A y)) := by rw [hK]; ring


end Anderson2D.Variation
