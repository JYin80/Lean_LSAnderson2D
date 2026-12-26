module

public import AndersonEdge.MainDefs
public import Anderson2D.Scatter.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The scattering matrix as a function of the restricted inverse

The algebra of §62.2 [ss:point-bridge:2]. For contacts of one strength `σ` the scattering matrix is,
up to complex conjugation, `S(F) = 2 (I - iσF)⁻¹ - I`, where `F` is the restriction of the inverse
of `E - H` to the contacts. A scalar added to `F` changes the squared displacement by a factor, and
a small change of `F` by an additive error.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-- `S(F) = 2 (I - iσF)⁻¹ - I`, §62.2 [ss:point-bridge:2]. -/
def scatOf {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (F : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  (2 : ℂ) • (1 - (Complex.I * σ) • F.map fun r => (r : ℂ))⁻¹ - 1

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} {F F' : Matrix ι ι ℝ}

/-! ### The inverse of `1 - A` for a skew-Hermitian matrix `A` -/

open scoped ComplexOrder in
private theorem scatAlgebra_det {A : Matrix ι ι ℂ} (hA : Aᴴ = -A) : IsUnit (1 - A).det := by
  have h : (1 - A)ᴴ * (1 - A) = 1 + Aᴴ * A := by
    rw [conjTranspose_sub, conjTranspose_one, hA]
    noncomm_ring
  have hp : (1 + Aᴴ * A).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self A)
  have hu := (isUnit_iff_isUnit_det _).1 hp.isUnit
  rw [← h, det_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

private theorem scatAlgebra_inv {A : Matrix ι ι ℂ} (hA : Aᴴ = -A) :
    (1 - A) * (1 - A)⁻¹ = 1 ∧ (1 - A)⁻¹ * (1 - A) = 1 :=
  ⟨mul_nonsing_inv _ (scatAlgebra_det hA), nonsing_inv_mul _ (scatAlgebra_det hA)⟩

private theorem scatAlgebra_cayley {A : Matrix ι ι ℂ} (hA : Aᴴ = -A) :
    (2 : ℂ) • (1 - A)⁻¹ - 1 ∈ unitaryGroup ι ℂ := by
  have hA' : (-A)ᴴ = -(-A) := by rw [conjTranspose_neg, hA]
  have h1 := scatAlgebra_inv hA
  have h2 := scatAlgebra_inv hA'
  rw [sub_neg_eq_add] at h2
  have hRR : ((1 - A)⁻¹)ᴴ = (1 + A)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_sub, conjTranspose_one, hA, sub_neg_eq_add]
  have key : (1 - A)⁻¹ + (1 + A)⁻¹ = (2 : ℂ) • ((1 - A)⁻¹ * (1 + A)⁻¹) := by
    have e1 : (1 - A)⁻¹ * (1 + A) * (1 + A)⁻¹ = (1 - A)⁻¹ := by
      rw [Matrix.mul_assoc, h2.1, Matrix.mul_one]
    have e2 : (1 - A)⁻¹ * (1 - A) * (1 + A)⁻¹ = (1 + A)⁻¹ := by
      rw [h1.2, Matrix.one_mul]
    have e3 : (1 + A) + (1 - A) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [two_smul]; abel
    calc (1 - A)⁻¹ + (1 + A)⁻¹
        = (1 - A)⁻¹ * (1 + A) * (1 + A)⁻¹ + (1 - A)⁻¹ * (1 - A) * (1 + A)⁻¹ := by
          rw [e1, e2]
      _ = (1 - A)⁻¹ * ((1 + A) + (1 - A)) * (1 + A)⁻¹ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = (2 : ℂ) • ((1 - A)⁻¹ * (1 + A)⁻¹) := by
          rw [e3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h3 : star (2 : ℂ) = 2 := by simp
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_one, hRR, h3]
  calc ((2 : ℂ) • (1 - A)⁻¹ - 1) * ((2 : ℂ) • (1 + A)⁻¹ - 1)
      = (2 : ℂ) • ((2 : ℂ) • ((1 - A)⁻¹ * (1 + A)⁻¹) - ((1 - A)⁻¹ + (1 + A)⁻¹)) + 1 := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        module
    _ = 1 := by rw [← key, sub_self, smul_zero, zero_add]

private theorem scatAlgebra_norm_unitary {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ‖U‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (Matrix ι ι ℂ) with h | h
  · rw [Subsingleton.elim U 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hU).le

private theorem scatAlgebra_norm_inv {A : Matrix ι ι ℂ} (hA : Aᴴ = -A) :
    IsUnit (1 - A).det ∧ ‖(1 - A)⁻¹‖ ≤ 1 := by
  refine ⟨scatAlgebra_det hA, ?_⟩
  have h : (1 - A)⁻¹ = (2 : ℂ)⁻¹ • (((2 : ℂ) • (1 - A)⁻¹ - 1) + 1) := by
    rw [sub_add_cancel, inv_smul_smul₀ (two_ne_zero)]
  have h1 := scatAlgebra_norm_unitary (scatAlgebra_cayley hA)
  have h2 := scatAlgebra_norm_unitary (one_mem (unitaryGroup ι ℂ))
  have h3 := norm_add_le ((2 : ℂ) • (1 - A)⁻¹ - 1) 1
  rw [h, norm_smul, norm_inv, Complex.norm_ofNat]
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem scatAlgebra_map_star (hF : Fᵀ = F) :
    (F.map fun r => (r : ℂ))ᴴ = F.map fun r => (r : ℂ) := by
  ext i j
  have h : F j i = F i j := by rw [← transpose_apply F i j, hF]
  rw [conjTranspose_apply, map_apply, map_apply, h]
  exact Complex.conj_ofReal _

omit [Fintype ι] [DecidableEq ι] in
private theorem scatAlgebra_skew (σ : ℝ) (hF : Fᵀ = F) :
    ((Complex.I * σ) • F.map fun r => (r : ℂ))ᴴ =
      -((Complex.I * σ) • F.map fun r => (r : ℂ)) := by
  have h : star (Complex.I * (σ : ℂ)) = -(Complex.I * σ) := by
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [conjTranspose_smul, scatAlgebra_map_star hF, h, neg_smul]

/-! ### Sums of squared entries -/

private theorem scatAlgebra_energy (x : ι → ℝ) (M : Matrix ι ι ℂ) :
    ∑ i, ∑ j, (x i - x j) ^ 2 * ‖M i j‖ ^ 2 =
      ∑ i, ∑ j, ‖(diagonal (fun k => (x k : ℂ)) * M -
        M * diagonal (fun k => (x k : ℂ))) i j‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (diagonal (fun k => (x k : ℂ)) * M - M * diagonal (fun k => (x k : ℂ))) i j =
      ((x i - x j : ℝ) : ℂ) * M i j := by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]; push_cast; ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem scatAlgebra_hs_left (U M : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖(U * M) i j‖ ^ 2 ≤ ‖U‖ ^ 2 * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖M i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (U.l2_opNorm_mulVec (WithLp.toLp 2 fun k => M k j)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

omit [DecidableEq ι] in
private theorem scatAlgebra_hs_star (M : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖Mᴴ i j‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [conjTranspose_apply, norm_star]

private theorem scatAlgebra_hs_sandwich {c : ℝ} {U V : Matrix ι ι ℂ} (M : Matrix ι ι ℂ)
    (hU : ‖U‖ ≤ c) (hV : ‖V‖ ≤ c) :
    ∑ i, ∑ j, ‖(U * M * V) i j‖ ^ 2 ≤ c ^ 4 * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hV' : ‖Vᴴ‖ ≤ c := by rw [l2_opNorm_conjTranspose]; exact hV
  have hc : 0 ≤ c := (norm_nonneg U).trans hU
  rw [← scatAlgebra_hs_star, conjTranspose_mul]
  refine (scatAlgebra_hs_left _ _).trans ?_
  rw [scatAlgebra_hs_star]
  calc ‖Vᴴ‖ ^ 2 * ∑ i, ∑ j, ‖(U * M) i j‖ ^ 2
      ≤ c ^ 2 * (c ^ 2 * ∑ i, ∑ j, ‖M i j‖ ^ 2) := by
        gcongr
        exact (scatAlgebra_hs_left _ _).trans (by gcongr)
    _ = c ^ 4 * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by ring

private theorem scatAlgebra_hs_card (M : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 * Fintype.card ι := by
  have h := scatAlgebra_hs_left M 1
  have h1 : ∑ i, ∑ j, ‖(1 : Matrix ι ι ℂ) i j‖ ^ 2 = Fintype.card ι := by
    simp [Matrix.one_apply, apply_ite (‖·‖), ite_pow]
  rwa [Matrix.mul_one, h1] at h

omit [DecidableEq ι] in
private theorem scatAlgebra_hs_add (M K : Matrix ι ι ℂ) :
    Real.sqrt (∑ i, ∑ j, ‖(M + K) i j‖ ^ 2) ≤
      Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) + Real.sqrt (∑ i, ∑ j, ‖K i j‖ ^ 2) := by
  have h (L : Matrix ι ι ℂ) : Real.sqrt (∑ i, ∑ j, ‖L i j‖ ^ 2) =
      ‖(WithLp.toLp 2 fun p : ι × ι => L p.1 p.2)‖ := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  rw [h, h, h]
  exact norm_add_le (WithLp.toLp 2 fun p : ι × ι => M p.1 p.2)
    (WithLp.toLp 2 fun p : ι × ι => K p.1 p.2)

/-! ### The inclusion of the contacts -/

omit [Fintype ι] [DecidableEq ι] in
private theorem scatAlgebra_mul_incl {α n : Type*} [Fintype n] [DecidableEq n] (K : Matrix α n ℂ)
    (κ : ι → n) (r : α) (i : ι) :
    (K * (Matrix.of fun (y : n) i => if y = κ i then (1 : ℂ) else 0)) r i = K r (κ i) := by
  simp [Matrix.mul_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem scatAlgebra_incl_mul {β n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n β ℂ)
    (κ : ι → n) (i : ι) (r : β) :
    ((Matrix.of fun (y : n) i => if y = κ i then (1 : ℂ) else 0)ᵀ * K) i r = K (κ i) r := by
  simp [Matrix.mul_apply]

/-! ### The function `S(F)` -/

/-- `S(F)` is unitary for every real symmetric `F`, §62.2 [ss:point-bridge:2]. -/
theorem scatOf_mem_unitary (σ : ℝ) (hF : Fᵀ = F) : scatOf σ F ∈ unitaryGroup ι ℂ :=
  scatAlgebra_cayley (scatAlgebra_skew σ hF)

/-- A scalar added to `F` multiplies a squared displacement by at most `(1 + σ|b|)⁴`,
§62.2 [ss:point-bridge:2]. -/
theorem scatOf_add_scalar (hσ : 0 ≤ σ) (hF : Fᵀ = F) (b : ℝ) (x : ι → ℝ) :
    ∑ i, ∑ j, (x i - x j) ^ 2 * ‖scatOf σ (F + b • 1) i j‖ ^ 2 ≤
      (1 + σ * |b|) ^ 4 * ∑ i, ∑ j, (x i - x j) ^ 2 * ‖scatOf σ F i j‖ ^ 2 := by
  have hFb : (F + b • 1)ᵀ = F + b • 1 := by
    rw [transpose_add, transpose_smul, transpose_one, hF]
  have hA := scatAlgebra_skew σ hF
  have hA' := scatAlgebra_skew σ hFb
  have e : ((Complex.I * σ) • (F + b • 1).map fun r => (r : ℂ)) =
      ((Complex.I * σ) • F.map fun r => (r : ℂ)) + (Complex.I * σ * b) • 1 := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [e] at hA'
  rw [scatAlgebra_energy, scatAlgebra_energy]
  simp only [scatOf]
  rw [e]
  set A := (Complex.I * σ) • F.map fun r => (r : ℂ)
  set c : ℂ := Complex.I * σ * b with hc
  set D := diagonal (fun k => (x k : ℂ))
  have h := scatAlgebra_inv hA
  have h' := scatAlgebra_inv hA'
  -- the outer factor `U = 1 + iσb (1 - iσ(F + b))⁻¹`
  have hU : (1 - (A + c • 1))⁻¹ * (1 - A) = 1 + c • (1 - (A + c • 1))⁻¹ := by
    have e1 : 1 - A = (1 - (A + c • 1)) + c • (1 : Matrix ι ι ℂ) := by abel
    calc (1 - (A + c • 1))⁻¹ * (1 - A)
        = (1 - (A + c • 1))⁻¹ * ((1 - (A + c • 1)) + c • 1) := by rw [← e1]
      _ = 1 + c • (1 - (A + c • 1))⁻¹ := by
          rw [Matrix.mul_add, h'.2, Matrix.mul_smul, Matrix.mul_one]
  have hV : (1 - A) * (1 - (A + c • 1))⁻¹ = 1 + c • (1 - (A + c • 1))⁻¹ := by
    have e1 : 1 - A = (1 - (A + c • 1)) + c • (1 : Matrix ι ι ℂ) := by abel
    calc (1 - A) * (1 - (A + c • 1))⁻¹
        = ((1 - (A + c • 1)) + c • 1) * (1 - (A + c • 1))⁻¹ := by rw [← e1]
      _ = 1 + c • (1 - (A + c • 1))⁻¹ := by
          rw [Matrix.add_mul, h'.1, Matrix.smul_mul, Matrix.one_mul]
  have hUn : ‖1 + c • (1 - (A + c • 1))⁻¹‖ ≤ 1 + σ * |b| := by
    have h1 := scatAlgebra_norm_unitary (one_mem (unitaryGroup ι ℂ))
    have h2 := (scatAlgebra_norm_inv hA').2
    have h3 : ‖c‖ = σ * |b| := by
      rw [hc, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hσ, Real.norm_eq_abs]
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul, h3]
    exact mul_le_of_le_one_right (mul_nonneg hσ (abs_nonneg b)) h2
  have hUR : (1 + c • (1 - (A + c • 1))⁻¹) * (1 - A)⁻¹ = (1 - (A + c • 1))⁻¹ := by
    rw [← hU, Matrix.mul_assoc, h.1, Matrix.mul_one]
  have hRU : (1 - A)⁻¹ * (1 + c • (1 - (A + c • 1))⁻¹) = (1 - (A + c • 1))⁻¹ := by
    rw [← hV, ← Matrix.mul_assoc, h.2, Matrix.one_mul]
  -- the commutator with the positions, `[D, S] = 2 (1 - A)⁻¹ [D, A] (1 - A)⁻¹`
  have comm {B : Matrix ι ι ℂ} (hB : Bᴴ = -B) :
      D * ((2 : ℂ) • (1 - B)⁻¹ - 1) - ((2 : ℂ) • (1 - B)⁻¹ - 1) * D =
        (2 : ℂ) • ((1 - B)⁻¹ * (D * B - B * D) * (1 - B)⁻¹) := by
    have h1 := scatAlgebra_inv hB
    have h2 : D * (1 - B)⁻¹ - (1 - B)⁻¹ * D =
        (1 - B)⁻¹ * (D * B - B * D) * (1 - B)⁻¹ := by
      calc D * (1 - B)⁻¹ - (1 - B)⁻¹ * D
          = (1 - B)⁻¹ * (1 - B) * D * (1 - B)⁻¹ -
              (1 - B)⁻¹ * D * ((1 - B) * (1 - B)⁻¹) := by
            rw [h1.2, h1.1, Matrix.one_mul, Matrix.mul_one]
        _ = (1 - B)⁻¹ * (D * B - B * D) * (1 - B)⁻¹ := by noncomm_ring
    rw [← h2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    module
  clear_value A D
  have hcomm : D * (A + c • 1) - (A + c • 1) * D = D * A - A * D := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have key : D * ((2 : ℂ) • (1 - (A + c • 1))⁻¹ - 1) -
        ((2 : ℂ) • (1 - (A + c • 1))⁻¹ - 1) * D =
      (1 + c • (1 - (A + c • 1))⁻¹) *
        (D * ((2 : ℂ) • (1 - A)⁻¹ - 1) - ((2 : ℂ) • (1 - A)⁻¹ - 1) * D) *
        (1 + c • (1 - (A + c • 1))⁻¹) := by
    rw [comm hA', comm hA, hcomm]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg (fun M : Matrix ι ι ℂ => (2 : ℂ) • M) ?_
    calc (1 - (A + c • 1))⁻¹ * (D * A - A * D) * (1 - (A + c • 1))⁻¹
        = ((1 + c • (1 - (A + c • 1))⁻¹) * (1 - A)⁻¹) * (D * A - A * D) *
            ((1 - A)⁻¹ * (1 + c • (1 - (A + c • 1))⁻¹)) := by rw [hUR, hRU]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [key]
  exact scatAlgebra_hs_sandwich _ hUn hUn

/-- A change of `F` of norm `ε` changes `S(F)` by at most `2 σ ε` in norm,
§62.2 [ss:point-bridge:2]. -/
theorem scatOf_sub_le (hσ : 0 ≤ σ) (hF : Fᵀ = F) (hF' : F'ᵀ = F') :
    ‖scatOf σ F - scatOf σ F'‖ ≤ 2 * σ * ‖(F - F').map fun r => (r : ℂ)‖ := by
  have hA := scatAlgebra_skew σ hF
  have hA' := scatAlgebra_skew σ hF'
  have e : ((Complex.I * σ) • F.map fun r => (r : ℂ)) -
      ((Complex.I * σ) • F'.map fun r => (r : ℂ)) =
      (Complex.I * σ) • (F - F').map fun r => (r : ℂ) := by
    rw [← smul_sub]
    refine congrArg ((Complex.I * (σ : ℂ)) • ·) ?_
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Complex.ofReal_sub]
  have hn : ‖((Complex.I * σ) • F.map fun r => (r : ℂ)) -
      ((Complex.I * σ) • F'.map fun r => (r : ℂ))‖ = σ * ‖(F - F').map fun r => (r : ℂ)‖ := by
    rw [e, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hσ]
  unfold scatOf
  rw [mul_assoc, ← hn]
  set A := (Complex.I * σ) • F.map fun r => (r : ℂ)
  set A' := (Complex.I * σ) • F'.map fun r => (r : ℂ)
  have h := scatAlgebra_inv hA
  have h' := scatAlgebra_inv hA'
  have hd : (1 - A)⁻¹ - (1 - A')⁻¹ = (1 - A)⁻¹ * (A - A') * (1 - A')⁻¹ := by
    have e1 : A - A' = (1 - A') - (1 - A) := by abel
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (1 - A') _, h'.1, h.2,
      Matrix.mul_one, Matrix.one_mul]
  have e2 : ((2 : ℂ) • (1 - A)⁻¹ - 1) - ((2 : ℂ) • (1 - A')⁻¹ - 1) =
      (2 : ℂ) • ((1 - A)⁻¹ * (A - A') * (1 - A')⁻¹) := by
    rw [← hd, smul_sub]; abel
  rw [e2, norm_smul, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc ‖(1 - A)⁻¹ * (A - A') * (1 - A')⁻¹‖
      ≤ ‖(1 - A)⁻¹ * (A - A')‖ * ‖(1 - A')⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖(1 - A)⁻¹‖ * ‖A - A'‖) * ‖(1 - A')⁻¹‖ := by
        gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖A - A'‖) * 1 := by
        gcongr
        · exact (scatAlgebra_norm_inv hA).2
        · exact (scatAlgebra_norm_inv hA').2
    _ = ‖A - A'‖ := by ring

/-- The two changes together, before (62.3) [disp:point-bridge:3]: if `F - F'` is within `ε` of the
scalar `b`, the square roots of the displacements differ by the factor `(1 + σ|b|)²` and by the
Hilbert–Schmidt norm of the error, for coordinates of modulus at most `X`. -/
theorem scatOf_compare (hσ : 0 ≤ σ) (hF : Fᵀ = F) (hF' : F'ᵀ = F') {b ε X : ℝ}
    (hε : ‖(F - F' - b • 1).map fun r => (r : ℂ)‖ ≤ ε) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ X) :
    Real.sqrt (∑ i, ∑ j, (x i - x j) ^ 2 * ‖scatOf σ F i j‖ ^ 2) ≤
      (1 + σ * |b|) ^ 2 * Real.sqrt (∑ i, ∑ j, (x i - x j) ^ 2 * ‖scatOf σ F' i j‖ ^ 2) +
        4 * σ * ε * X * Real.sqrt (Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hX : 0 ≤ X := (abs_nonneg _).trans (hx i₀)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hFb : (F' + b • 1)ᵀ = F' + b • 1 := by
    rw [transpose_add, transpose_smul, transpose_one, hF']
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix ι ι ℂ, Δ = scatOf σ F - scatOf σ (F' + b • 1) := ⟨_, rfl⟩
  -- the change by the error
  have hsub : ‖Δ‖ ≤ 2 * σ * ε := by
    rw [hΔ]
    refine (scatOf_sub_le hσ hF hFb).trans ?_
    rw [sub_add_eq_sub_sub]
    gcongr
  have h3 : Real.sqrt (∑ i, ∑ j, (x i - x j) ^ 2 * ‖Δ i j‖ ^ 2) ≤
      4 * σ * ε * X * Real.sqrt (Fintype.card ι) := by
    have h4 : ∑ i, ∑ j, (x i - x j) ^ 2 * ‖Δ i j‖ ^ 2 ≤
        (4 * σ * ε * X) ^ 2 * Fintype.card ι := by
      have h5 : ∀ i j, (x i - x j) ^ 2 ≤ (2 * X) ^ 2 := fun i j => by
        have h6 : |x i - x j| ≤ 2 * X := by
          have := abs_sub (x i) (x j)
          linarith [hx i, hx j]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h6 2
      calc ∑ i, ∑ j, (x i - x j) ^ 2 * ‖Δ i j‖ ^ 2
          ≤ ∑ i, ∑ j, (2 * X) ^ 2 * ‖Δ i j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (h5 i j) (sq_nonneg _)
        _ = (2 * X) ^ 2 * ∑ i, ∑ j, ‖Δ i j‖ ^ 2 := by
            simp only [Finset.mul_sum]
        _ ≤ (2 * X) ^ 2 * ((2 * σ * ε) ^ 2 * Fintype.card ι) := by
            gcongr
            refine (scatAlgebra_hs_card Δ).trans ?_
            gcongr
        _ = (4 * σ * ε * X) ^ 2 * Fintype.card ι := by ring
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- the change by the scalar
  have h2 : Real.sqrt (∑ i, ∑ j, (x i - x j) ^ 2 * ‖scatOf σ (F' + b • 1) i j‖ ^ 2) ≤
      (1 + σ * |b|) ^ 2 *
        Real.sqrt (∑ i, ∑ j, (x i - x j) ^ 2 * ‖scatOf σ F' i j‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (scatOf_add_scalar hσ hF' b x)).trans_eq ?_
    rw [show (1 + σ * |b|) ^ 4 = ((1 + σ * |b|) ^ 2) ^ 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  -- the triangle inequality
  have h1 : Real.sqrt (∑ i, ∑ j, (x i - x j) ^ 2 * ‖scatOf σ F i j‖ ^ 2) ≤
      Real.sqrt (∑ i, ∑ j, (x i - x j) ^ 2 * ‖scatOf σ (F' + b • 1) i j‖ ^ 2) +
        Real.sqrt (∑ i, ∑ j, (x i - x j) ^ 2 * ‖Δ i j‖ ^ 2) := by
    rw [scatAlgebra_energy, scatAlgebra_energy, scatAlgebra_energy]
    set D := diagonal (fun k => (x k : ℂ))
    set S := scatOf σ F
    set T := scatOf σ (F' + b • 1)
    have e : D * S - S * D = (D * T - T * D) + (D * Δ - Δ * D) := by
      rw [hΔ, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    exact scatAlgebra_hs_add _ _
  exact h1.trans (add_le_add h2 h3)

/-- The scattering matrix of a real symmetric `H` with the strength `σ` at the sites `κ i` and no
other contact: its block at these sites is the complex conjugate of `S(F)`, with `F` the restriction
of `(E - H)⁻¹`, and it is the identity elsewhere, §62.2 [ss:point-bridge:2]. -/
theorem scatMatrix_scatOf {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {E : ℝ} (hσ : 0 ≤ σ) (hu : IsUnit (E • (1 : Matrix (Site N) (Site N) ℝ) - H).det)
    {κ : ι → Site N} (hκ : Function.Injective κ) {a : Site N → ℝ} (ha : ∀ i, a (κ i) = σ)
    (ha0 : ∀ x ∉ Set.range κ, a x = 0) :
    (∀ i j, scatMatrix H a E 0 (κ i) (κ j) = starRingEnd ℂ
      (scatOf σ ((E • (1 : Matrix (Site N) (Site N) ℝ) - H)⁻¹.submatrix κ κ) i j)) ∧
    ∀ x y, x ∉ Set.range κ ∨ y ∉ Set.range κ → (scatMatrix H a E 0 - 1) x y = 0 := by
  -- `B = E - H`, its inverse, and the restriction `F` of the inverse to the contacts
  have hBt : (E • (1 : Matrix (Site N) (Site N) ℝ) - H)ᵀ = E • 1 - H := by
    rw [transpose_sub, transpose_smul, transpose_one, hH]
  set B := E • (1 : Matrix (Site N) (Site N) ℝ) - H with hB
  set F := B⁻¹.submatrix κ κ with hFdef
  have hFt : Fᵀ = F := by rw [hFdef, transpose_submatrix, transpose_nonsing_inv, hBt]
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Site N) (Site N) ℂ, P = B.map fun r => (r : ℂ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Site N) (Site N) ℂ, Q = B⁻¹.map fun r => (r : ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨Fc, hFc⟩ : ∃ Fc : Matrix ι ι ℂ, Fc = F.map fun r => (r : ℂ) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Site N) ι ℂ,
      J = Matrix.of fun y i => if y = κ i then 1 else 0 := ⟨_, rfl⟩
  have hPQ : P * Q = 1 := by
    have h := congrArg Complex.ofRealHom.mapMatrix (mul_nonsing_inv B hu)
    rw [map_mul, map_one] at h
    rw [hP, hQ]
    exact h
  have hJJ : Jᵀ * Q * J = Fc := by
    ext i j
    rw [hJ, scatAlgebra_mul_incl, scatAlgebra_incl_mul, hQ, hFc, hFdef]
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
  have hdiag : diagonal (fun x => ((a x : ℝ) : ℂ)) = (σ : ℂ) • (J * Jᵀ) := by
    ext y z
    by_cases hy : y ∈ Set.range κ
    · obtain ⟨i, rfl⟩ := hy
      have hs : (J * Jᵀ) (κ i) z = J z i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [hJ]
        · intro k _ hk
          have : ¬ κ i = κ k := fun h => hk (hκ h).symm
          simp [hJ, this]
        · simp
      rw [Matrix.smul_apply, hs, diagonal_apply]
      simp only [hJ, of_apply]
      by_cases h : κ i = z
      · subst h; simp [ha i]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), smul_zero]
    · have hs : (J * Jᵀ) y z = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : J y k = 0 := by
          rw [hJ, of_apply, ite_eq_right fun h => hy ⟨k, h.symm⟩]
        rw [this, zero_mul]
      rw [Matrix.smul_apply, hs, smul_zero, diagonal_apply, ha0 y hy]
      simp
  -- the argument of the resolvent is `-C` with `C = B + iσ J Jᵀ`
  have hPE : P = (E : ℂ) • 1 - H.map fun t => (t : ℂ) := by
    rw [hP, hB]
    ext y z
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  have hS : scatArg H a E 0 = -(P + (Complex.I * σ) • (J * Jᵀ)) := by
    rw [scatArg, hdiag, hPE, smul_smul, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
    abel
  have hm : (Complex.I * ((-σ : ℝ) : ℂ)) • Fc = -((Complex.I * σ) • Fc) := by
    rw [Complex.ofReal_neg, mul_neg, neg_smul]
  have hAm : ((Complex.I * ((-σ : ℝ) : ℂ)) • Fc)ᴴ = -((Complex.I * ((-σ : ℝ) : ℂ)) • Fc) := by
    rw [hFc]; exact scatAlgebra_skew (-σ) hFt
  rw [hm] at hAm
  have hR := scatAlgebra_inv hAm
  rw [sub_neg_eq_add] at hR
  have hCJ : (P + (Complex.I * σ) • (J * Jᵀ)) * (Q * J) =
      J * (1 + (Complex.I * σ) • Fc) := by
    rw [Matrix.add_mul, ← Matrix.mul_assoc P, hPQ, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_assoc J, ← Matrix.mul_assoc Jᵀ, hJJ, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul]
  have hCQJ : (P + (Complex.I * σ) • (J * Jᵀ)) * (Q * J * (1 + (Complex.I * σ) • Fc)⁻¹) = J := by
    rw [← Matrix.mul_assoc, hCJ, Matrix.mul_assoc, hR.1, Matrix.mul_one]
  -- `C` has the right inverse `B⁻¹ - iσ B⁻¹ J (1 + iσF)⁻¹ Jᵀ B⁻¹`
  have hCu : IsUnit (P + (Complex.I * σ) • (J * Jᵀ)).det := by
    have e1 : (P + (Complex.I * σ) • (J * Jᵀ)) *
        (Q * J * (1 + (Complex.I * σ) • Fc)⁻¹ * Jᵀ * Q) = J * Jᵀ * Q := by
      rw [← Matrix.mul_assoc (P + (Complex.I * σ) • (J * Jᵀ)),
        ← Matrix.mul_assoc (P + (Complex.I * σ) • (J * Jᵀ)), hCQJ]
    have e2 : (P + (Complex.I * σ) • (J * Jᵀ)) * Q = 1 + (Complex.I * σ) • (J * Jᵀ * Q) := by
      rw [Matrix.add_mul, hPQ, Matrix.smul_mul]
    refine isUnit_det_of_right_inverse
      (B := Q - (Complex.I * σ) • (Q * J * (1 + (Complex.I * σ) • Fc)⁻¹ * Jᵀ * Q)) ?_
    rw [Matrix.mul_sub, Matrix.mul_smul, e1, e2, add_sub_cancel_right]
  have hblock (i j : ι) : (P + (Complex.I * σ) • (J * Jᵀ))⁻¹ (κ i) (κ j) =
      (Fc * (1 + (Complex.I * σ) • Fc)⁻¹) i j := by
    have h2 : (P + (Complex.I * σ) • (J * Jᵀ))⁻¹ * J =
        Q * J * (1 + (Complex.I * σ) • Fc)⁻¹ := by
      calc (P + (Complex.I * σ) • (J * Jᵀ))⁻¹ * J
          = (P + (Complex.I * σ) • (J * Jᵀ))⁻¹ * ((P + (Complex.I * σ) • (J * Jᵀ)) *
              (Q * J * (1 + (Complex.I * σ) • Fc)⁻¹)) := by rw [hCQJ]
        _ = Q * J * (1 + (Complex.I * σ) • Fc)⁻¹ := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ hCu, Matrix.one_mul]
    have h3 : Jᵀ * ((P + (Complex.I * σ) • (J * Jᵀ))⁻¹ * J) =
        Fc * (1 + (Complex.I * σ) • Fc)⁻¹ := by
      rw [h2, ← Matrix.mul_assoc Jᵀ, ← Matrix.mul_assoc Jᵀ, hJJ]
    rw [← h3, hJ, scatAlgebra_incl_mul, scatAlgebra_mul_incl]
  have hG : scatResolvent H a E 0 = -(P + (Complex.I * σ) • (J * Jᵀ))⁻¹ := by
    rw [scatResolvent_eq, hS]
    refine inv_eq_right_inv ?_
    rw [neg_mul_neg, mul_nonsing_inv _ hCu]
  have hent (y z : Site N) : scatMatrix H a E 0 y z = (1 : Matrix (Site N) (Site N) ℂ) y z +
      2 * Complex.I * ((Real.sqrt (a y) : ℂ) *
        (-((P + (Complex.I * σ) • (J * Jᵀ))⁻¹ y z)) * (Real.sqrt (a z) : ℂ)) := by
    rw [scatMatrix, hG, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.neg_apply, smul_eq_mul]
  refine ⟨fun i j => ?_, fun x y hxy => ?_⟩
  · have hs : (Real.sqrt σ : ℂ) * Real.sqrt σ = σ := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hσ]
    have h1 : (1 : Matrix (Site N) (Site N) ℂ) (κ i) (κ j) = (1 : Matrix ι ι ℂ) i j := by
      simp [Matrix.one_apply, hκ.eq_iff]
    -- the conjugate of `(1 - iσF)⁻¹` is `(1 + iσF)⁻¹`
    have hconj : (starRingEnd ℂ).mapMatrix ((1 - (Complex.I * σ) • Fc)⁻¹) =
        (1 + (Complex.I * σ) • Fc)⁻¹ := by
      have hAp : ((Complex.I * σ) • Fc)ᴴ = -((Complex.I * σ) • Fc) := by
        rw [hFc]; exact scatAlgebra_skew σ hFt
      have h4 := congrArg (starRingEnd ℂ).mapMatrix (scatAlgebra_inv hAp).1
      rw [map_mul, map_one] at h4
      have h5 : (starRingEnd ℂ).mapMatrix (1 - (Complex.I * σ) • Fc) =
          1 + (Complex.I * σ) • Fc := by
        ext y z
        simp [hFc, Matrix.one_apply, apply_ite (starRingEnd ℂ)]
      rw [h5] at h4
      exact (inv_eq_right_inv h4).symm
    have h2 : starRingEnd ℂ (scatOf σ F i j) =
        2 * (1 + (Complex.I * σ) • Fc)⁻¹ i j - (1 : Matrix ι ι ℂ) i j := by
      have h6 := congrFun (congrFun hconj i) j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply] at h6
      rw [scatOf, ← hFc, Matrix.sub_apply, Matrix.smul_apply, map_sub, smul_eq_mul, map_mul,
        map_ofNat, h6]
      simp [Matrix.one_apply, apply_ite (starRingEnd ℂ)]
    have h3 : (Complex.I * σ) * (Fc * (1 + (Complex.I * σ) • Fc)⁻¹) i j =
        (1 : Matrix ι ι ℂ) i j - (1 + (Complex.I * σ) • Fc)⁻¹ i j := by
      have h7 := congrFun (congrFun hR.1 i) j
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul] at h7
      linear_combination h7
    rw [hent, ha i, ha j, h1, h2, hblock]
    linear_combination (-2 * Complex.I * (Fc * (1 + (Complex.I * σ) • Fc)⁻¹) i j) * hs - 2 * h3
  · rw [Matrix.sub_apply, hent, add_sub_cancel_left]
    rcases hxy with h | h
    · rw [ha0 x h]; simp
    · rw [ha0 y h]; simp

end

end AndersonEdge
