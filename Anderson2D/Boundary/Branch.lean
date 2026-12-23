module

public import Anderson2D.Transmission.Resonant.Cell
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The local branch of a resonant cell, §38.2.2

The smooth bump `F_*` and its laws, the uniform laws and jitter widths, the branch potential and
the rim response, and the deterministic bounds (38.19) on the whole support of the jitter.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission.Resonant

/-- The probability bump `F_*(s) = C exp(-1/(1 - s²))` on `|s| < 1`. -/
def bumpF (y : ℝ) : ℝ := expNegInvGlue (1 - y ^ 2) / ∫ z, expNegInvGlue (1 - z ^ 2)

/-- The normalizing constant of `F_*` is positive. -/
private theorem bumpF_den_pos : 0 < ∫ z : ℝ, expNegInvGlue (1 - z ^ 2) := by
  have hgc : Continuous fun z : ℝ => expNegInvGlue (1 - z ^ 2) :=
    (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop)
  have hcs : HasCompactSupport fun z : ℝ => expNegInvGlue (1 - z ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun z hz => ?_
    rw [expNegInvGlue.zero_iff_nonpos, sub_nonpos]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with h | h <;> nlinarith
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hgc hcs
    (fun z => expNegInvGlue.nonneg _) ?_
  simp only [ne_eq, expNegInvGlue.zero_iff_nonpos]
  norm_num

/-- `F_*` is a smooth probability density supported in `[-1, 1]`. -/
theorem bumpF_spec :
    (∫ y, bumpF y = 1) ∧ (∀ y, 0 ≤ bumpF y) ∧ (∀ y, 1 ≤ |y| → bumpF y = 0) ∧
      ∀ n : ℕ, ContDiff ℝ n bumpF := by
  have hgc : Continuous fun z : ℝ => expNegInvGlue (1 - z ^ 2) :=
    (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop)
  have hg0 : ∀ z : ℝ, expNegInvGlue (1 - z ^ 2) = 0 ↔ 1 ≤ |z| := by
    intro z
    rw [expNegInvGlue.zero_iff_nonpos, sub_nonpos, ← sq_abs z]
    constructor
    · intro h
      by_contra h'
      have h'' := not_le.mp h'
      nlinarith [abs_nonneg z]
    · intro h
      nlinarith [abs_nonneg z]
  have hI := bumpF_den_pos
  refine ⟨?_, fun y => ?_, fun y hy => ?_, fun n => ?_⟩
  · simp only [bumpF]
    rw [integral_div, div_self hI.ne']
  · exact div_nonneg (expNegInvGlue.nonneg _) hI.le
  · simp only [bumpF]
    rw [(hg0 y).2 hy, zero_div]
  · exact (expNegInvGlue.contDiff.comp (by fun_prop)).div_const _

/-- The bump law of half-width `w`, density `w⁻¹ F_*(·/w)`. -/
def bumpLaw (w : ℝ) : Measure ℝ :=
  volume.withDensity fun y => ENNReal.ofReal (bumpF (y / w) / w)

/-- The uniform law on `[-r, r]`. -/
def unifLaw (r : ℝ) : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (-r) r)

/-- The jitter widths: `w` on `Σ`, `ε_c w` on the core. -/
def jitterWidth (L : ℕ) (w ε : ℝ) (x : punctSet L) : ℝ :=
  if (x : Plane) ∈ coreSet L then ε * w else w

/-- `v_J = v⁰ + υ 1_{Z⁺} + ζ`. -/
def branchPot (L : ℕ) (v₀ : punctSet L → ℝ) (υ : ℝ) (ζ : punctSet L → ℝ) : punctSet L → ℝ :=
  fun x => v₀ x + (if (x : Plane) ∈ rimPlus L then υ else 0) + ζ x

/-- `‖P_{Z⁺} A⁻¹ p‖²`. -/
def rimResp (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) : ℝ :=
  ∑ x : punctSet L, if (x : Plane) ∈ rimPlus L then ((cellMat L v E)⁻¹ *ᵥ rootCol L) x ^ 2 else 0

/-! ### Linear algebra for the jitter bounds -/

/-- The Euclidean norm `‖u‖₂ = (∑ i, u_i²)^{1/2}` of a vector. -/
def branch_nrm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ := Real.sqrt (∑ i, u i ^ 2)

/-- `branch_nrm` is the norm of the Euclidean space. -/
private theorem branch_nrm_eq_norm {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    branch_nrm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [branch_nrm]

/-- The norm is nonnegative. -/
private theorem branch_nrm_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ branch_nrm u :=
  Real.sqrt_nonneg _

/-- The squared norm is the sum of squares. -/
private theorem branch_nrm_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    branch_nrm u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Triangle inequality. -/
private theorem branch_nrm_add {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    branch_nrm (u + v) ≤ branch_nrm u + branch_nrm v := by
  simp only [branch_nrm_eq_norm]
  exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v)

/-- Homogeneity of the norm. -/
private theorem branch_nrm_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    branch_nrm (c • u) = |c| * branch_nrm u := by
  simp only [branch_nrm_eq_norm]
  rw [← Real.norm_eq_abs, ← norm_smul]
  rfl

/-- The norm is invariant under negation. -/
private theorem branch_nrm_neg {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    branch_nrm (-u) = branch_nrm u := by
  have := branch_nrm_smul (-1) u
  simpa using this

/-- Triangle inequality for a difference. -/
private theorem branch_nrm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    branch_nrm (u - v) ≤ branch_nrm u + branch_nrm v := by
  have := branch_nrm_add u (-v)
  rwa [branch_nrm_neg, ← sub_eq_add_neg] at this

/-- The norm is monotone in the moduli of the entries. -/
private theorem branch_nrm_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, |f i| ≤ |g i|) :
    branch_nrm f ≤ branch_nrm g := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => sq_le_sq.2 (h i)

/-- The norm depends only on the moduli of the entries. -/
private theorem branch_nrm_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    branch_nrm (fun i => |f i|) = branch_nrm f := by
  simp [branch_nrm, sq_abs]

/-- A vector of norm `0` is `0`. -/
private theorem branch_nrm_eq_zero {ι : Type*} [Fintype ι] {u : ι → ℝ} (h : branch_nrm u = 0) :
    u = 0 := by
  rw [branch_nrm_eq_norm, norm_eq_zero] at h
  exact congrArg WithLp.ofLp h

/-- Reverse triangle inequality. -/
private theorem abs_branch_nrm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |branch_nrm u - branch_nrm v| ≤ branch_nrm (u - v) := by
  simp only [branch_nrm_eq_norm]
  exact abs_norm_sub_norm_le (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v)

/-- Cauchy–Schwarz inequality. -/
private theorem abs_dotProduct_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ branch_nrm u * branch_nrm v := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v)
  rw [← branch_nrm_eq_norm, ← branch_nrm_eq_norm] at this
  convert this using 2
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- `resOpLe` is the operator bound `‖A u‖ ≤ |t| ‖u‖` for `branch_nrm`. -/
private theorem resOpLe_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (t : ℝ) :
    resOpLe A t ↔ ∀ u, branch_nrm (A *ᵥ u) ≤ |t| * branch_nrm u := by
  unfold resOpLe
  refine forall_congr' fun u => ?_
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← branch_nrm_sq, ← branch_nrm_sq, ← mul_pow, ← sq_abs (t * branch_nrm u), abs_mul,
    abs_of_nonneg (branch_nrm_nonneg u)]
  exact pow_le_pow_iff_left₀ (branch_nrm_nonneg _) (mul_nonneg (abs_nonneg _) (branch_nrm_nonneg _))
    two_ne_zero

/-- `‖u‖ ≤ K ‖M u‖` for all `u` forces `M` to be invertible. -/
private theorem isUnit_det_of_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (C : ℝ) (h : ∀ u, branch_nrm u ≤ C * branch_nrm (M *ᵥ u)) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h v
  rw [hMv] at h1
  have h2 : branch_nrm (0 : ι → ℝ) = 0 := by simp [branch_nrm]
  rw [h2, mul_zero] at h1
  exact hv (branch_nrm_eq_zero (le_antisymm h1 (branch_nrm_nonneg _)))

/-- A lower bound `‖u‖ ≤ C ‖M u‖` bounds the inverse of an invertible `M` by `C`. -/
private theorem resOpLe_inv_of_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hM : IsUnit M.det) (h : ∀ u, branch_nrm u ≤ C * branch_nrm (M *ᵥ u)) :
    resOpLe M⁻¹ C := by
  rw [resOpLe_iff, abs_of_nonneg hC]
  intro u
  have := h (M⁻¹ *ᵥ u)
  rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec] at this

/-- A bound `‖M⁻¹‖ ≤ C` of an invertible `M` is the lower bound `‖u‖ ≤ C ‖M u‖`. -/
private theorem lower_of_resOpLe {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hM : IsUnit M.det) (h : resOpLe M⁻¹ C) :
    ∀ u, branch_nrm u ≤ C * branch_nrm (M *ᵥ u) := by
  rw [resOpLe_iff, abs_of_nonneg hC] at h
  intro u
  have := h (M *ᵥ u)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec] at this

/-- A diagonal perturbation of modulus at most `δ` with `K δ ≤ 1/8` turns the lower bound with
constant `K` into one with constant `2K`. -/
private theorem lower_perturb {ι : Type*} [Fintype ι] [DecidableEq ι] (A₀ : Matrix ι ι ℝ)
    (d : ι → ℝ) (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hA : ∀ u, branch_nrm u ≤ K * branch_nrm (A₀ *ᵥ u)) (hd : ∀ x, |d x| ≤ δ)
    (hKδ : K * δ ≤ 1 / 8) :
    ∀ u, branch_nrm u ≤ 2 * K * branch_nrm ((A₀ + Matrix.diagonal d) *ᵥ u) := by
  intro u
  have h1 : A₀ *ᵥ u = (A₀ + Matrix.diagonal d) *ᵥ u - (fun i => d i * u i) := by
    have hD : Matrix.diagonal d *ᵥ u = fun i => d i * u i :=
      funext fun i => Matrix.mulVec_diagonal d u i
    rw [Matrix.add_mulVec, hD]
    abel
  have h2 : branch_nrm (fun i => d i * u i) ≤ δ * branch_nrm u := by
    have : branch_nrm (fun i => d i * u i) ≤ branch_nrm (δ • u) := by
      apply branch_nrm_mono
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hδ]
      exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
    rwa [branch_nrm_smul, abs_of_nonneg hδ] at this
  have h3 : branch_nrm (A₀ *ᵥ u) ≤
      branch_nrm ((A₀ + Matrix.diagonal d) *ᵥ u) + δ * branch_nrm u := by
    rw [h1]
    exact (branch_nrm_sub_le _ _).trans (add_le_add le_rfl h2)
  have h4 := hA u
  have h5 : K * δ * branch_nrm u ≤ 1 / 8 * branch_nrm u :=
    mul_le_mul_of_nonneg_right hKδ (branch_nrm_nonneg _)
  have h6 : 0 ≤ K * branch_nrm ((A₀ + Matrix.diagonal d) *ᵥ u) :=
    mul_nonneg hK (branch_nrm_nonneg _)
  nlinarith [branch_nrm_nonneg u]


/-- For a symmetric invertible `A`, `υ' ↦ pᵀ (A + (υ' - υ) P)⁻¹ p` has derivative
`-(A⁻¹ p)ᵀ P (A⁻¹ p)` at `υ`. -/
private theorem hasDerivAt_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι] (A P : Matrix ι ι ℝ)
    (hA : IsUnit A.det) (hAs : Aᵀ = A) (p : ι → ℝ) (υ : ℝ) :
    HasDerivAt (fun υ' => p ⬝ᵥ ((A + (υ' - υ) • P)⁻¹ *ᵥ p))
      (-((A⁻¹ *ᵥ p) ⬝ᵥ (P *ᵥ (A⁻¹ *ᵥ p)))) υ := by
  set w : ι → ℝ := A⁻¹ *ᵥ p with hw
  set M : ℝ → Matrix ι ι ℝ := fun υ' => A + (υ' - υ) • P with hM
  have hMυ : M υ = A := by simp [hM]
  have hMc : Continuous M := by simp only [hM]; fun_prop
  have hdet : (M υ).det ≠ 0 := by rw [hMυ]; exact (isUnit_iff_ne_zero.1 hA)
  have hev : ∀ᶠ υ' in nhds υ, (M υ').det ≠ 0 :=
    (hMc.matrix_det.continuousAt (x := υ)).eventually_ne hdet
  have hinv : ContinuousAt (fun υ' => (M υ')⁻¹) υ := by
    have h1 : ContinuousAt Inv.inv (M υ) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact h1.comp hMc.continuousAt
  set φ : ℝ → ℝ := fun υ' => -(w ⬝ᵥ (P *ᵥ ((M υ')⁻¹ *ᵥ p))) with hφ
  have hφc : ContinuousAt φ υ := by
    have hT : Continuous fun B : Matrix ι ι ℝ => -(w ⬝ᵥ (P *ᵥ (B *ᵥ p))) := by fun_prop
    exact hT.continuousAt.comp hinv
  have hφυ : φ υ = -(w ⬝ᵥ (P *ᵥ w)) := by simp [hφ, hMυ, hw]
  rw [← hφυ, hasDerivAt_iff_tendsto_slope]
  refine (hφc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with υ' hne hdet'
  have hne' : υ' - υ ≠ 0 := sub_ne_zero.2 hne
  -- the resolvent identity
  set ψ : ι → ℝ := (M υ')⁻¹ *ᵥ p with hψ
  have h1 : M υ' *ᵥ ψ = p := by
    rw [hψ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet'),
      Matrix.one_mulVec]
  have h2 : A *ᵥ ψ = p - (υ' - υ) • (P *ᵥ ψ) := by
    have : M υ' *ᵥ ψ = A *ᵥ ψ + (υ' - υ) • (P *ᵥ ψ) := by
      simp [hM, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [this] at h1
    rw [← h1]; abel
  have h3 : ψ = w - (υ' - υ) • (A⁻¹ *ᵥ (P *ᵥ ψ)) := by
    calc ψ = A⁻¹ *ᵥ (A *ᵥ ψ) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
      _ = w - (υ' - υ) • (A⁻¹ *ᵥ (P *ᵥ ψ)) := by
          rw [h2, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hsym : ∀ q : ι → ℝ, p ⬝ᵥ (A⁻¹ *ᵥ q) = w ⬝ᵥ q := by
    intro q
    have hAi : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAs]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAi]
  have h4 : p ⬝ᵥ ψ = p ⬝ᵥ w - (υ' - υ) * (w ⬝ᵥ (P *ᵥ ψ)) := by
    calc p ⬝ᵥ ψ = p ⬝ᵥ (w - (υ' - υ) • (A⁻¹ *ᵥ (P *ᵥ ψ))) := congrArg (fun z => p ⬝ᵥ z) h3
      _ = _ := by rw [dotProduct_sub, dotProduct_smul, hsym (P *ᵥ ψ), smul_eq_mul]
  rw [slope_def_field]
  change -(w ⬝ᵥ (P *ᵥ ψ)) = (p ⬝ᵥ ψ - p ⬝ᵥ ((M υ)⁻¹ *ᵥ p)) / (υ' - υ)
  rw [hMυ, h4]
  have hpw : p ⬝ᵥ (A⁻¹ *ᵥ p) = p ⬝ᵥ w := rfl
  rw [hpw]
  field_simp
  ring


/-- For `L ≥ 1` the set `Z⁺` misses the core. -/
private theorem rimPlus_not_core {L : ℕ} (hL : 1 ≤ L) {x : Plane} (hx : x ∈ rimPlus L) :
    x ∉ coreSet L := by
  rw [rimPlus, Finset.mem_filter] at hx
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc, planeDist, Prod.fst_zero, Prod.snd_zero,
    sub_zero] at hx ⊢
  omega

/-- A point of the plane has at most four lattice neighbours in `J`. -/
private theorem adj_card_le (L : ℕ) (x : Plane) :
    (Finset.univ.filter fun y : punctSet L => planeAdj (y : Plane) x).card ≤ 4 := by
  calc _ ≤ (({x + (1, 0), x + (-1, 0), x + (0, 1), x + (0, -1)} : Finset Plane)).card := by
        apply Finset.card_le_card_of_injOn (fun j : punctSet L => (j : Plane))
        · intro j hj
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
          unfold planeAdj at hj
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
          omega
        · intro a _ b _ h; exact Subtype.ext h
    _ ≤ 4 := Finset.card_le_four

/-- The adjacency matrix of `J` is symmetric. -/
private theorem cellAdj_transpose (L : ℕ) : (cellAdj (punctSet L))ᵀ = cellAdj (punctSet L) := by
  ext x y
  simp only [Matrix.transpose_apply, cellAdj, Matrix.of_apply]
  have h : planeAdj (y : Plane) (x : Plane) ↔ planeAdj (x : Plane) (y : Plane) := by
    unfold planeAdj; omega
  simp only [h]

/-- The cell matrix is symmetric. -/
private theorem cellMat_transpose (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) :
    (cellMat L v E)ᵀ = cellMat L v E := by
  unfold cellMat
  rw [Matrix.transpose_sub, Matrix.transpose_add, cellAdj_transpose, Matrix.diagonal_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]


/-- `diag` is additive. -/
private theorem diagonal_add_fun {ι : Type*} [DecidableEq ι] (f g : ι → ℝ) :
    Matrix.diagonal (f + g) = Matrix.diagonal f + Matrix.diagonal g := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The jitter `Δ = diag(υ 1_{Z⁺} + ζ)` enters the cell matrix additively on the diagonal. -/
private theorem cellMat_branchPot (L : ℕ) (v₀ : punctSet L → ℝ) (υ : ℝ) (ζ : punctSet L → ℝ)
    (E : ℝ) :
    cellMat L (branchPot L v₀ υ ζ) E = cellMat L v₀ E + Matrix.diagonal
      fun x : punctSet L => (if (x : Plane) ∈ rimPlus L then υ else 0) + ζ x := by
  have h : branchPot L v₀ υ ζ = v₀ + fun x : punctSet L =>
      (if (x : Plane) ∈ rimPlus L then υ else 0) + ζ x := by
    funext x
    simp only [branchPot, Pi.add_apply]
    ring
  unfold cellMat
  rw [h, diagonal_add_fun]
  abel

/-- Moving `υ` to `υ'` adds `(υ' - υ) · diag(1_{Z⁺})` to the cell matrix. -/
private theorem cellMat_branchPot_shift (L : ℕ) (v₀ : punctSet L → ℝ) (υ υ' : ℝ)
    (ζ : punctSet L → ℝ) (E : ℝ) :
    cellMat L (branchPot L v₀ υ' ζ) E = cellMat L (branchPot L v₀ υ ζ) E + (υ' - υ) •
      Matrix.diagonal fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0 := by
  have h : branchPot L v₀ υ' ζ = branchPot L v₀ υ ζ + (υ' - υ) •
      fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0 := by
    funext x
    simp only [branchPot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  unfold cellMat
  rw [h, diagonal_add_fun, Matrix.diagonal_smul]
  abel

/-- `‖p‖ ≤ 2` for the root column. -/
private theorem branch_nrm_rootCol_le (L : ℕ) : branch_nrm (rootCol L) ≤ 2 := by
  have hsum : ∑ x : punctSet L, rootCol L x ^ 2 =
      ((Finset.univ.filter fun x : punctSet L => planeAdj (x : Plane) 0).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold rootCol
    split_ifs <;> norm_num
  have hcard :
      ((Finset.univ.filter fun x : punctSet L => planeAdj (x : Plane) 0).card : ℝ) ≤ 4 := by
    exact_mod_cast adj_card_le L 0
  have hsq : branch_nrm (rootCol L) ^ 2 ≤ 4 := by
    rw [branch_nrm_sq, hsum]
    exact hcard
  nlinarith [branch_nrm_nonneg (rootCol L)]

/-- `L ^ (-5) ≤ 1/32` for `L ≥ 2`. -/
private theorem rpow_neg_five_le {x : ℝ} (hx : 2 ≤ x) : x ^ (-5 : ℝ) ≤ 1 / 32 := by
  rw [Real.rpow_neg (by linarith), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h : (32 : ℝ) ≤ x ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

/-- (38.19), deterministic on the whole support: for `|υ| ≤ L^{-D₁}` and jitters
within the widths, `‖A⁻¹‖ ≤ 2L^{C₀}`, `ε_c/2 ≤ ‖P_Σ A⁻¹ p‖ ≤ 2ε_c`, `|c - c⁰| ≤ 2ε_c`,
`c' = -‖P_{Z⁺} A⁻¹ p‖²` and `|c'| ≤ 4κ_c`. -/
theorem branch_bounds (C₀ D₁ D₂ : ℝ) (hC₀ : 0 ≤ C₀) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (v₀ : punctSet L → ℝ) (E : ℝ),
      IsUnit (cellMat L v₀ E).det → resOpLe (cellMat L v₀ E)⁻¹ ((L : ℝ) ^ C₀) →
      ∀ (υ : ℝ) (ζ : punctSet L → ℝ), |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x) →
        IsUnit (cellMat L (branchPot L v₀ υ ζ) E).det ∧
        resOpLe (cellMat L (branchPot L v₀ υ ζ) E)⁻¹ (2 * (L : ℝ) ^ C₀) ∧
        shellResp L v₀ E / 2 ≤ shellResp L (branchPot L v₀ υ ζ) E ∧
        shellResp L (branchPot L v₀ υ ζ) E ≤ 2 * shellResp L v₀ E ∧
        |calRoot L (branchPot L v₀ υ ζ) E - calRoot L v₀ E| ≤ 2 * shellResp L v₀ E ∧
        HasDerivAt (fun υ' => calRoot L (branchPot L v₀ υ' ζ) E)
          (-rimResp L (branchPot L v₀ υ ζ) E) υ ∧
        rimResp L (branchPot L v₀ υ ζ) E ≤ 4 * shellResp L v₀ E ^ 2 := by
  refine ⟨2, fun L hL v₀ E hU0 hres0 υ ζ hυ hζ => ?_⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  -- the three scales
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (L : ℝ) ^ C₀ := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (L : ℝ) ^ (-D₁) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (L : ℝ) ^ (-D₂) := ⟨_, rfl⟩
  rw [← hKdef] at hres0 ⊢
  rw [← hadef] at hυ
  rw [← hbdef] at hζ
  have hK1 : 1 ≤ K := hKdef ▸ Real.one_le_rpow (by linarith) hC₀
  have ha0 : 0 ≤ a := hadef ▸ Real.rpow_nonneg hLpos.le _
  have hb0 : 0 ≤ b := hbdef ▸ Real.rpow_nonneg hLpos.le _
  have hKa : K * a ≤ 1 / 32 := by
    calc K * a = (L : ℝ) ^ (C₀ + -D₁) := by rw [hKdef, hadef, Real.rpow_add hLpos]
      _ ≤ (L : ℝ) ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ 1 / 32 := rpow_neg_five_le hL2
  have hKKb : K * K * b ≤ 1 / 32 := by
    calc K * K * b = (L : ℝ) ^ (C₀ + C₀ + -D₂) := by
          rw [hKdef, hbdef, Real.rpow_add hLpos, Real.rpow_add hLpos]
      _ ≤ (L : ℝ) ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ 1 / 32 := rpow_neg_five_le hL2
  have hKb : K * b ≤ 1 / 32 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) hb0]
  -- the objects of the cell
  obtain ⟨A0, hA0⟩ : ∃ A0 : Matrix (punctSet L) (punctSet L) ℝ, A0 = cellMat L v₀ E :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (punctSet L) (punctSet L) ℝ,
      A = cellMat L (branchPot L v₀ υ ζ) E := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : (punctSet L → ℝ) → (punctSet L → ℝ), ∀ u x,
      σ u x = if (x : Plane) ∈ coreSet L then 0 else u x :=
    ⟨fun u x => if (x : Plane) ∈ coreSet L then 0 else u x, fun _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : punctSet L → ℝ, ∀ x,
      d x = (if (x : Plane) ∈ rimPlus L then υ else 0) + ζ x := ⟨_, fun _ => rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ w0 : punctSet L → ℝ, w0 = A0⁻¹ *ᵥ rootCol L := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : punctSet L → ℝ, w = A⁻¹ *ᵥ rootCol L := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = shellResp L v₀ E := ⟨_, rfl⟩
  have hεnn : 0 ≤ ε := hεdef ▸ Real.sqrt_nonneg _
  rw [← hA0] at hU0 hres0
  rw [← hεdef] at hζ
  have hshell : ∀ v : punctSet L → ℝ,
      shellResp L v E = branch_nrm (σ ((cellMat L v E)⁻¹ *ᵥ rootCol L)) := by
    intro v
    unfold shellResp branch_nrm
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hσ]
    split_ifs <;> simp
  have hσle : ∀ u, branch_nrm (σ u) ≤ branch_nrm u := fun u =>
    branch_nrm_mono fun x => by
      rw [hσ]
      split_ifs <;> simp
  have hσsub : ∀ u v, σ u - σ v = σ (u - v) := by
    intro u v
    funext x
    simp only [Pi.sub_apply, hσ]
    split_ifs <;> simp
  have hεw0 : ε = branch_nrm (σ w0) := by rw [hεdef, hshell, hw0, hA0]
  have hp2 := branch_nrm_rootCol_le L
  have hA0low : ∀ u, branch_nrm u ≤ K * branch_nrm (A0 *ᵥ u) :=
    lower_of_resOpLe A0 K (by linarith) hU0 hres0
  have hw0n : branch_nrm w0 ≤ 2 * K := by
    have h1 := (resOpLe_iff _ _).1 hres0 (rootCol L)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ K)] at h1
    rw [hw0]
    nlinarith [branch_nrm_nonneg (rootCol L)]
  have hεle : ε ≤ 2 * K := by rw [hεw0]; exact (hσle _).trans hw0n
  -- the jitter is small, and proportional to `ε` on the core
  have hcell : A = A0 + Matrix.diagonal d := by
    rw [hA, hA0, cellMat_branchPot]
    have : d = fun x : punctSet L => (if (x : Plane) ∈ rimPlus L then υ else 0) + ζ x :=
      funext hd
    rw [this]
  have hdcore : ∀ x : punctSet L, (x : Plane) ∈ coreSet L → |d x| ≤ ε * b := by
    intro x hx
    have hnr : (x : Plane) ∉ rimPlus L := fun h => rimPlus_not_core (by omega) h hx
    simp only [hd, hnr, ↓reduceIte, zero_add]
    have h1 := hζ x
    simpa only [jitterWidth, hx, ↓reduceIte] using h1
  have hdshell : ∀ x : punctSet L, (x : Plane) ∉ coreSet L → |d x| ≤ a + b := by
    intro x hx
    have h1 := hζ x
    simp only [jitterWidth, hx, ↓reduceIte] at h1
    rw [hd]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    split_ifs
    · exact hυ
    · simpa using ha0
  have hdall : ∀ x : punctSet L, |d x| ≤ a + b + ε * b := by
    intro x
    have hεb : 0 ≤ ε * b := mul_nonneg hεnn hb0
    by_cases hx : (x : Plane) ∈ coreSet L
    · linarith [hdcore x hx]
    · linarith [hdshell x hx]
  have hKδ : K * (a + b + ε * b) ≤ 1 / 8 := by
    have h1 : K * ε * b ≤ K * (2 * K) * b := by gcongr
    have h2 : K * (2 * K) * b = 2 * (K * K * b) := by ring
    calc K * (a + b + ε * b) = K * a + K * b + K * ε * b := by ring
      _ ≤ 1 / 8 := by linarith
  have hlow : ∀ u, branch_nrm u ≤ 2 * K * branch_nrm (A *ᵥ u) := by
    rw [hcell]
    exact lower_perturb A0 d K (a + b + ε * b) (by linarith)
      (by have := mul_nonneg hεnn hb0; linarith) hA0low hdall hKδ
  have hUA : IsUnit A.det := isUnit_det_of_lower A _ hlow
  have hresA : resOpLe A⁻¹ (2 * K) := resOpLe_inv_of_lower A _ (by linarith) hUA hlow
  have hAw : A *ᵥ w = rootCol L := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUA, Matrix.one_mulVec]
  have hA0w0 : A0 *ᵥ w0 = rootCol L := by
    rw [hw0, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU0, Matrix.one_mulVec]
  have hdiag : Matrix.diagonal d *ᵥ w0 = fun i => d i * w0 i :=
    funext fun i => Matrix.mulVec_diagonal d w0 i
  have hdiff : A *ᵥ (w - w0) = -(fun i => d i * w0 i) := by
    rw [Matrix.mulVec_sub, hAw, hcell, Matrix.add_mulVec, hA0w0, hdiag]
    funext i
    simp
  -- the jitter applied to the unperturbed root vector
  have hΔ : branch_nrm (fun i => d i * w0 i) ≤ ε * (a + b + 2 * K * b) := by
    have hpt : ∀ i, |d i * w0 i| ≤
        abs ((a + b) * |σ w0 i| + (ε * b) * |w0 i|) := by
      intro i
      have h0 : 0 ≤ (a + b) * |σ w0 i| + (ε * b) * |w0 i| := by positivity
      rw [abs_of_nonneg h0, abs_mul]
      by_cases hx : (i : Plane) ∈ coreSet L
      · have h1 : σ w0 i = 0 := by simp only [hσ, hx, ↓reduceIte]
        rw [h1]
        have := mul_le_mul_of_nonneg_right (hdcore i hx) (abs_nonneg (w0 i))
        simp only [abs_zero, mul_zero, zero_add]
        linarith
      · have h1 : σ w0 i = w0 i := by simp only [hσ, hx, ↓reduceIte]
        rw [h1]
        have := mul_le_mul_of_nonneg_right (hdshell i hx) (abs_nonneg (w0 i))
        have h2 : 0 ≤ (ε * b) * |w0 i| := by positivity
        linarith
    have h1 := branch_nrm_mono hpt
    have h2 : (fun i => (a + b) * |σ w0 i| + (ε * b) * |w0 i|) =
        (a + b) • (fun i => |σ w0 i|) + (ε * b) • (fun i => |w0 i|) := by
      funext i
      simp
    have h3 : branch_nrm (fun i => (a + b) * |σ w0 i| + (ε * b) * |w0 i|) ≤
        (a + b) * ε + (ε * b) * (2 * K) := by
      rw [h2]
      refine (branch_nrm_add _ _).trans ?_
      rw [branch_nrm_smul, branch_nrm_smul, branch_nrm_abs, branch_nrm_abs,
        abs_of_nonneg (by positivity : 0 ≤ a + b), abs_of_nonneg (by positivity : 0 ≤ ε * b),
        ← hεw0]
      have := mul_le_mul_of_nonneg_left hw0n (by positivity : 0 ≤ ε * b)
      linarith
    have h4 : (a + b) * ε + (ε * b) * (2 * K) = ε * (a + b + 2 * K * b) := by ring
    linarith
  have hdw : branch_nrm (w - w0) ≤ ε / 4 := by
    have h1 := hlow (w - w0)
    rw [hdiff, branch_nrm_neg] at h1
    have h2 : 2 * K * branch_nrm (fun i => d i * w0 i) ≤ 2 * K * (ε * (a + b + 2 * K * b)) :=
      mul_le_mul_of_nonneg_left hΔ (by linarith)
    have h3 : 2 * K * (ε * (a + b + 2 * K * b)) =
        ε * (2 * (K * a) + 2 * (K * b) + 4 * (K * K * b)) := by ring
    have h4 : ε * (2 * (K * a) + 2 * (K * b) + 4 * (K * K * b)) ≤ ε * (1 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hεnn
    linarith
  -- the shell response and the root
  have hε' : shellResp L (branchPot L v₀ υ ζ) E = branch_nrm (σ w) := by
    rw [hshell, hw, hA]
  have hεd : |shellResp L (branchPot L v₀ υ ζ) E - ε| ≤ ε / 4 := by
    have h1 := abs_branch_nrm_sub_le (σ w) (σ w0)
    rw [hσsub, ← hεw0] at h1
    rw [hε']
    exact h1.trans ((hσle _).trans hdw)
  have hε'0 : 0 ≤ shellResp L (branchPot L v₀ υ ζ) E := Real.sqrt_nonneg _
  have hεlo := (abs_le.1 hεd).1
  have hεhi := (abs_le.1 hεd).2
  have hroot : |calRoot L (branchPot L v₀ υ ζ) E - calRoot L v₀ E| ≤ 2 * ε := by
    have h1 : calRoot L (branchPot L v₀ υ ζ) E - calRoot L v₀ E = rootCol L ⬝ᵥ (w - w0) := by
      unfold calRoot
      rw [← hA, ← hA0, ← hw, ← hw0, dotProduct_sub]
      ring
    rw [h1]
    refine (abs_dotProduct_le _ _).trans ?_
    have := mul_le_mul hp2 hdw (branch_nrm_nonneg _) (by norm_num)
    linarith
  -- the derivative in `υ`
  have hAs : Aᵀ = A := by rw [hA]; exact cellMat_transpose L _ E
  have hrim : rimResp L (branchPot L v₀ υ ζ) E =
      w ⬝ᵥ (Matrix.diagonal (fun x : punctSet L => if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0)
        *ᵥ w) := by
    unfold rimResp
    rw [← hA, ← hw]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hderiv : HasDerivAt (fun υ' => calRoot L (branchPot L v₀ υ' ζ) E)
      (-rimResp L (branchPot L v₀ υ ζ) E) υ := by
    have h1 := (hasDerivAt_quadForm A (Matrix.diagonal fun x : punctSet L =>
      if (x : Plane) ∈ rimPlus L then (1 : ℝ) else 0) hUA hAs (rootCol L) υ).const_add E
    rw [← hw] at h1
    rw [hrim]
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun υ' => ?_)
    simp only [calRoot]
    rw [cellMat_branchPot_shift L v₀ υ υ' ζ E, ← hA]
  -- the rim response
  have hrimle : rimResp L (branchPot L v₀ υ ζ) E ≤ branch_nrm (σ w) ^ 2 := by
    rw [branch_nrm_sq]
    unfold rimResp
    rw [← hA, ← hw]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : (x : Plane) ∈ rimPlus L
    · have hnc : (x : Plane) ∉ coreSet L := rimPlus_not_core (by omega) hx
      simp only [hx, hσ, hnc, ↓reduceIte, le_refl]
    · simp only [hx, ↓reduceIte]
      exact sq_nonneg _
  have hε'le : branch_nrm (σ w) ≤ 2 * ε := by
    rw [← hε']; linarith
  have hrim4 : rimResp L (branchPot L v₀ υ ζ) E ≤ 4 * ε ^ 2 := by
    have h1 : branch_nrm (σ w) ^ 2 ≤ (2 * ε) ^ 2 :=
      pow_le_pow_left₀ (branch_nrm_nonneg _) hε'le 2
    nlinarith
  rw [← hεdef]
  exact ⟨by rw [hA] at hUA; exact hUA, by rw [hA] at hresA; exact hresA, by linarith, by linarith,
    hroot, hderiv, hrim4⟩

end Anderson2D.Boundary
