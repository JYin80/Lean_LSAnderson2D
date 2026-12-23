module

public import Anderson2D.PathWarm.TrSets
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.Tests
public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Return.JumpRest
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive

/-!
# The restart of the set tests at a join

At a join the caps (21.5) [tr:caps] with ratio `.55` before the correction give them with ratio `1`
after it, for every correction allowed by (15.1) [co:metric], §21.6.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The installed correction of a per-join family is `cellEtot` at the cells of join `j` when
every `Φ` is symmetric. -/
theorem stageCorrE'_eq_cellEtot {Ω κc : Type} (c : StageCorr' l Ω κc) (j : ℕ) (ω : Ω)
    (hΦ : ∀ i, (c.Φ j ω i).IsSymm) :
    stageCorrE' c j ω = cellEtot (c.cell j) (c.V j ω) (c.Φ j ω) := by
  classical
  have hsym : ∀ i, (1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ) = c.Φ j ω i := fun i => by
    rw [hΦ i]
    ext x z
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  unfold stageCorrE' cellEtot
  simp only [hsym]

/-! ### Functions of a real symmetric matrix -/

section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "sp" => jumpPassive_spec
local notation "imx" => jumpPassive_im

private theorem trRestart_pa_map_mul {m n o : Type*} [Fintype n] (A : Matrix m n ℝ)
    (B : Matrix n o ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The adjoint of a real matrix is its transpose. -/
private theorem trRestart_pa_conjTranspose_map {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply]

private theorem trRestart_pa_unit {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    Uᵀ.map Complex.ofReal * U.map Complex.ofReal = 1 := by
  rw [← trRestart_pa_map_mul, hU, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

private theorem trRestart_pa_unit2 {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) :
    U.map Complex.ofReal * Uᵀ.map Complex.ofReal = 1 := by
  rw [← trRestart_pa_map_mul, hU, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

/-- Products of functions of `L`. -/
private theorem trRestart_sp_mul {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1) (f g : ℝ → ℂ) :
    sp U lam f * sp U lam g = sp U lam (fun x => f x * g x) := by
  unfold jumpPassive_spec
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uᵀ.map Complex.ofReal), trRestart_pa_unit hU, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]

/-- The constant function `1` of `L` is the identity. -/
private theorem trRestart_sp_one {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : U * Uᵀ = 1) :
    sp U lam (fun _ => 1) = 1 := by
  unfold jumpPassive_spec
  have h1 : (diagonal fun i => (fun _ : ℝ => (1 : ℂ)) (lam i)) = (1 : Matrix ι ι ℂ) :=
    diagonal_one
  rw [h1, Matrix.mul_one, trRestart_pa_unit2 hU]

/-- Two functions that agree on the spectrum give the same matrix. -/
private theorem trRestart_sp_congr (U : Matrix ι ι ℝ) (lam : ι → ℝ) {f g : ℝ → ℂ}
    (h : ∀ i, f (lam i) = g (lam i)) : sp U lam f = sp U lam g := by
  unfold jumpPassive_spec
  congr 3
  funext i
  exact h i

private theorem trRestart_sp_add (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f g : ℝ → ℂ) :
    sp U lam f + sp U lam g = sp U lam (fun x => f x + g x) := by
  unfold jumpPassive_spec
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

private theorem trRestart_sp_sub (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f g : ℝ → ℂ) :
    sp U lam f - sp U lam g = sp U lam (fun x => f x - g x) := by
  unfold jumpPassive_spec
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

private theorem trRestart_sp_smul (U : Matrix ι ι ℝ) (lam : ι → ℝ) (c : ℂ) (f : ℝ → ℂ) :
    c • sp U lam f = sp U lam (fun x => c * f x) := by
  unfold jumpPassive_spec
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  rfl

/-- The adjoint of a function of `L`. -/
private theorem trRestart_sp_conjT (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f : ℝ → ℂ) :
    (sp U lam f)ᴴ = sp U lam (fun x => star (f x)) := by
  unfold jumpPassive_spec
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, trRestart_pa_conjTranspose_map,
    trRestart_pa_conjTranspose_map, transpose_transpose, Matrix.mul_assoc]
  rfl

/-- Functions of `L` are symmetric. -/
private theorem trRestart_sp_transpose (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f : ℝ → ℂ) :
    (sp U lam f)ᵀ = sp U lam f := by
  unfold jumpPassive_spec
  rw [transpose_mul, transpose_mul, diagonal_transpose, ← transpose_map, transpose_transpose,
    ← transpose_map, Matrix.mul_assoc]

/-- The inverse of a nonvanishing function of `L`. -/
private theorem trRestart_sp_inv {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1)
    (hU' : U * Uᵀ = 1) (f : ℝ → ℂ) (hf : ∀ i, f (lam i) ≠ 0) :
    (sp U lam f)⁻¹ = sp U lam (fun x => (f x)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [trRestart_sp_mul lam hU, ← trRestart_sp_one lam hU']
  exact trRestart_sp_congr U lam (f := fun x => f x * (f x)⁻¹) (g := fun _ => 1)
    fun i => mul_inv_cancel₀ (hf i)

/-- The quadratic form of a function of `L` in the eigenbasis. -/
private theorem trRestart_sp_quad {U : Matrix ι ι ℝ} (lam : ι → ℝ) (f : ℝ → ℂ) (y : ι → ℂ) :
    star y ⬝ᵥ (sp U lam f *ᵥ y) =
      ∑ i, f (lam i) * ((‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) := by
  unfold jumpPassive_spec
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h1 : star y ᵥ* U.map Complex.ofReal = star (Uᵀ.map Complex.ofReal *ᵥ y) := by
    rw [star_mulVec, ← trRestart_pa_conjTranspose_map, conjTranspose_conjTranspose]
  rw [h1]
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def]
  push_cast
  rw [mul_comm (f (lam i)), ← mul_assoc, Complex.conj_mul']
  ring

/-- An orthonormal eigenbasis of a real symmetric `L`, with `L` and every `|C|^p` in it. -/
private theorem trRestart_sp_pkg {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (lam : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      L.map Complex.ofReal = sp U lam (fun x => (x : ℂ)) ∧
      ∀ g : ℝ → ℝ, (cfc g L).map Complex.ofReal = sp U lam (fun x => ((g x : ℝ) : ℂ)) ∧
        cfc g L = U * diagonal (fun i => g (lam i)) * Uᵀ := by
  have hA : L.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hU := (hA.eigenvectorUnitary).property
  have hcfc : ∀ g : ℝ → ℝ, cfc g L = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => g (hA.eigenvalues i)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    intro g
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, ?_, fun g => ⟨?_, hcfc g⟩⟩
  · have h := Unitary.star_mul_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := Unitary.mul_star_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := hcfc (fun t => t)
    rw [cfc_id' ℝ L (show IsSelfAdjoint L from hA)] at h
    conv_lhs => rw [h]
    unfold jumpPassive_spec
    rw [trRestart_pa_map_mul, trRestart_pa_map_mul, diagonal_map Complex.ofReal_zero]
  · rw [hcfc g]
    unfold jumpPassive_spec
    rw [trRestart_pa_map_mul, trRestart_pa_map_mul, diagonal_map Complex.ofReal_zero]

private theorem trRestart_sp_const {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (lam : ι → ℝ) (hU : U * Uᵀ = 1) (z : ℂ) : sp U lam (fun _ => z) = z • 1 := by
  have h := trRestart_sp_smul U lam z (fun _ => 1)
  rw [trRestart_sp_one lam hU] at h
  simpa using h.symm

/-- `C_ω = (L − iω)⁻¹` and `N_ω = ω(L² + ω²)⁻¹` in the eigenbasis of `L`. -/
private theorem trRestart_pa_passive_spec (d : RespData l) {U : Matrix (Site l) (Site l) ℝ}
    {lam : Site l → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hLc : (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)))
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    {w : ℝ} (hw : 0 < w) :
    passiveC d.C w = sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹) ∧
    (passiveC d.C w)⁻¹ = (realL d).map Complex.ofReal - (Complex.I * (w : ℂ)) • 1 ∧
    IsUnit (passiveC d.C w).det ∧
    passiveN d.C w = sp U lam (fun x => ((w / (x ^ 2 + w ^ 2) : ℝ) : ℂ)) := by
  have hf : ∀ x : ℝ, ((x : ℂ) - Complex.I * w) ≠ 0 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hB0 : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      sp U lam (fun x => (x : ℂ) - Complex.I * w) := by
    have e1 : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
        (realL d).map Complex.ofReal - (Complex.I * (w : ℂ)) • 1 := by
      rw [hroot, sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [e1, hLc, ← trRestart_sp_const lam hU2 (Complex.I * w), trRestart_sp_sub]
  have hC : passiveC d.C w = sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹) := by
    rw [passiveC, hB0, trRestart_sp_inv lam hU1 hU2 _ (fun i => hf _)]
  have hinv : (passiveC d.C w)⁻¹ = sp U lam (fun x => (x : ℂ) - Complex.I * w) := by
    rw [hC, trRestart_sp_inv lam hU1 hU2 _ (fun i => inv_ne_zero (hf _))]
    exact trRestart_sp_congr U lam fun i => inv_inv _
  refine ⟨hC, ?_, ?_, ?_⟩
  · rw [hinv, hLc, ← trRestart_sp_const lam hU2 (Complex.I * w), trRestart_sp_sub]
  · refine Matrix.isUnit_det_of_right_inverse (B := sp U lam (fun x => (x : ℂ) - Complex.I * w)) ?_
    rw [hC, trRestart_sp_mul lam hU1, ← trRestart_sp_one lam hU2]
    exact trRestart_sp_congr U lam fun i => inv_mul_cancel₀ (hf _)
  · change imx (passiveC d.C w) = _
    rw [hC]
    unfold jumpPassive_im
    rw [trRestart_sp_conjT, trRestart_sp_sub, trRestart_sp_smul]
    refine trRestart_sp_congr U lam fun i => ?_
    set x := lam i with hx
    have hD : (x : ℝ) ^ 2 + w ^ 2 ≠ 0 := by positivity
    have h2 : ((x : ℂ) + Complex.I * w) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    have h3 : star ((x : ℂ) - Complex.I * w)⁻¹ = ((x : ℂ) + Complex.I * w)⁻¹ := by
      rw [star_inv₀, Complex.star_def]
      simp
    rw [h3]
    have hD' : ((x : ℂ) ^ 2 + (w : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hD
    have h1 := hf x
    push_cast
    field_simp
    ring_nf
    simp

end Spec

/-! ### Operator norms -/

section Norms

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "sp" => jumpPassive_spec

/-- `Σ ‖(A x)_i‖² ≤ ‖A‖² Σ ‖x_i‖²` for the operator norm. -/
private theorem trRestart_sum_le_opNorm (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
  rw [toEuclideanCLM_toLp, l2_opNorm_toEuclideanCLM] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- An operator norm bound from the quadratic bound `Σ ‖(A x)_i‖² ≤ c² Σ ‖x_i‖²`. -/
private theorem trRestart_opNorm_le {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- `‖1‖ ≤ 1` for the operator norm. -/
private theorem trRestart_norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp

/-- Neumann series: if `‖M‖ ≤ 1/2`, then `1 + M` is invertible and `‖(1 + M)⁻¹‖ ≤ 2`. -/
private theorem trRestart_neumann {M : Matrix ι ι ℂ} (hM : ‖M‖ ≤ 1 / 2) :
    IsUnit (1 + M).det ∧ ‖(1 + M)⁻¹‖ ≤ 2 := by
  have hu : IsUnit (1 + M) := by
    refine ⟨Units.oneSub (-M) (by rw [norm_neg]; linarith), ?_⟩
    simp [Units.oneSub]
  have hdet : IsUnit (1 + M).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨hdet, ?_⟩
  have hX : (1 + M)⁻¹ = 1 - M * (1 + M)⁻¹ := by
    have h := mul_nonsing_inv (1 + M) hdet
    rw [Matrix.add_mul, Matrix.one_mul] at h
    rw [eq_sub_iff_add_eq, h]
  have h1 : ‖(1 + M)⁻¹‖ ≤ 1 + 1 / 2 * ‖(1 + M)⁻¹‖ := by
    calc ‖(1 + M)⁻¹‖ = ‖1 - M * (1 + M)⁻¹‖ := by rw [← hX]
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖M * (1 + M)⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 + ‖M‖ * ‖(1 + M)⁻¹‖ := add_le_add trRestart_norm_one_le (norm_mul_le _ _)
      _ ≤ 1 + 1 / 2 * ‖(1 + M)⁻¹‖ := by gcongr
  linarith

/-- The norm of a function of `L` is at most the supremum of the function on the spectrum. -/
private theorem trRestart_sp_norm {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1) {f : ℝ → ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖f (lam i)‖ ≤ c) : ‖sp U lam f‖ ≤ c := by
  have hU1 : ‖U.map Complex.ofReal‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self (U.map Complex.ofReal)
    rw [trRestart_pa_conjTranspose_map, trRestart_pa_unit hU] at h1
    nlinarith [trRestart_norm_one_le (ι := ι), norm_nonneg (U.map Complex.ofReal)]
  have hU2 : ‖Uᵀ.map Complex.ofReal‖ ≤ 1 := by
    rw [← trRestart_pa_conjTranspose_map, l2_opNorm_conjTranspose]
    exact hU1
  have hd : ‖diagonal fun i => f (lam i)‖ ≤ c := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hc).mpr h
  unfold jumpPassive_spec
  calc _ ≤ ‖U.map Complex.ofReal‖ * ‖diagonal fun i => f (lam i)‖ * ‖Uᵀ.map Complex.ofReal‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * c * 1 := by gcongr
    _ = c := by ring

/-- `Σ_λ|ŷ_λ|² = ‖y‖²` in the eigenbasis. -/
private theorem trRestart_sp_parseval {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) (y : ι → ℂ) :
    ∑ i, ‖(Uᵀ.map Complex.ofReal *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  have h := trRestart_sp_quad (U := U) (fun _ => 0) (fun _ => 1) y
  rw [trRestart_sp_one _ hU, one_mulVec] at h
  have h2 : star y ⬝ᵥ y = ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [h2] at h
  simp only [one_mul] at h
  exact_mod_cast h.symm

/-- A real matrix acts on `z = x + iy` by `A x + i A y`. -/
private theorem trRestart_ri_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (z : ι → ℂ) (i : ι) :
    (A.map Complex.ofReal *ᵥ z) i =
      ((A *ᵥ fun j => (z j).re) i : ℂ) + ((A *ᵥ fun j => (z j).im) i : ℂ) * Complex.I := by
  simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Complex.re_add_im (z j)]
  ring

/-- A real quadratic bound transfers to complex vectors. -/
private theorem trRestart_ri_split {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (ρ : ℝ)
    (h : ∀ u : ι → ℝ, ∑ x, (A *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (B *ᵥ u))) (z : ι → ℂ) :
    ∑ x, ‖(A.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (B.map Complex.ofReal *ᵥ z)).re := by
  have hL : ∑ x, ‖(A.map Complex.ofReal *ᵥ z) x‖ ^ 2 =
      (∑ x, (A *ᵥ fun j => (z j).re) x ^ 2) + ∑ x, (A *ᵥ fun j => (z j).im) x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trRestart_ri_mulVec A z i, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  have hR : (star z ⬝ᵥ (B.map Complex.ofReal *ᵥ z)).re =
      (fun j => (z j).re) ⬝ᵥ (B *ᵥ fun j => (z j).re) +
        (fun j => (z j).im) ⬝ᵥ (B *ᵥ fun j => (z j).im) := by
    simp only [dotProduct, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, trRestart_ri_mulVec B z a, Complex.star_def]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    ring
  rw [hL, hR, mul_add]
  exact add_le_add (h _) (h _)

/-- A real quadratic bound `Σ (A u)_i² ≤ c² Σ u_i²` bounds the complex operator norm. -/
private theorem trRestart_map_opNorm_le {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : ι → ℝ, ∑ i, (A *ᵥ u) i ^ 2 ≤ c ^ 2 * ∑ i, u i ^ 2) :
    ‖A.map Complex.ofReal‖ ≤ c := by
  refine trRestart_opNorm_le hc fun x => ?_
  have hsplit : ∀ y : ι → ℂ, ∑ i, ‖y i‖ ^ 2 = (∑ i, (y i).re ^ 2) + ∑ i, (y i).im ^ 2 := by
    intro y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ i, (A.map Complex.ofReal *ᵥ x) i =
      ((A *ᵥ fun j => (x j).re) i : ℂ) + ((A *ᵥ fun j => (x j).im) i : ℂ) * Complex.I := by
    intro i
    simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (x j)]
    ring
  rw [hsplit, hsplit]
  have h1 := h fun j => (x j).re
  have h2 := h fun j => (x j).im
  simp only [hre, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  nlinarith

/-- `g_ω(λ) = (1 + λ²)^{.49} + ω`, the symbol of `|C|^{−.98} + ω`. -/
def trRestart_g (w x : ℝ) : ℝ := (1 + x ^ 2) ^ (0.49 : ℝ) + w

/-- `b_ω(λ) = ((1 + λ²)^{.49} + ω)/(λ² + ω²)`, the symbol of `𝔅_ω = 𝔥_ω + N_ω` of §21.6. -/
def trRestart_b (w x : ℝ) : ℝ := trRestart_g w x / (x ^ 2 + w ^ 2)

private theorem trRestart_g_pos {w : ℝ} (hw : 0 < w) (x : ℝ) :
    w ≤ trRestart_g w x ∧ (1 + x ^ 2) ^ (0.49 : ℝ) ≤ trRestart_g w x ∧ 0 < trRestart_g w x := by
  have h : 0 < (1 + x ^ 2) ^ (0.49 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  unfold trRestart_g
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem trRestart_b_pos {w : ℝ} (hw : 0 < w) (x : ℝ) : 0 < trRestart_b w x :=
  div_pos (trRestart_g_pos hw x).2.2 (by positivity)

private theorem trRestart_ne {w : ℝ} (hw : 0 < w) (x : ℝ) : ((x : ℂ) - Complex.I * w) ≠ 0 :=
  fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith

private theorem trRestart_norm_res {w : ℝ} (x : ℝ) :
    ‖(x : ℂ) - Complex.I * w‖ = Real.sqrt (x ^ 2 + w ^ 2) := by
  have hn2 : ‖(x : ℂ) - Complex.I * w‖ ^ 2 = x ^ 2 + w ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [← hn2, Real.sqrt_sq (norm_nonneg _)]

/-- `g_ω(λ)/|λ − iω| ≤ 2` for `ω ≥ 1`. -/
private theorem trRestart_g_le {w : ℝ} (hw : 1 ≤ w) (x : ℝ) :
    trRestart_g w x ≤ 2 * Real.sqrt (x ^ 2 + w ^ 2) := by
  have h2 : (1 + x ^ 2) ^ (0.49 : ℝ) ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h2
  have h3 : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (x ^ 2 + w ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h4 : w ≤ Real.sqrt (x ^ 2 + w ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  unfold trRestart_g
  linarith

/-- The inverse identity (15.10) [co:wood] in the frame `X = 𝔅_ω^{1/2}`: if
`M = g^{1/2}mg^{1/2}` with `‖m‖ ≤ η ≤ 1/4`, then
`(C_ω⁻¹ + M)⁻¹ − C_ω = XFX` with `‖F‖ ≤ 2η`. -/
private theorem trRestart_wood {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1)
    (hU' : U * Uᵀ = 1) {w η : ℝ} (hw : 1 ≤ w) (hη : η ≤ 1 / 4) (m : Matrix ι ι ℂ)
    (hm : ‖m‖ ≤ η) :
    ∃ F : Matrix ι ι ℂ, ‖F‖ ≤ 2 * η ∧
      (sp U lam (fun x => (x : ℂ) - Complex.I * w) +
        sp U lam (fun x => ((Real.sqrt (trRestart_g w x) : ℝ) : ℂ)) * m *
          sp U lam (fun x => ((Real.sqrt (trRestart_g w x) : ℝ) : ℂ)))⁻¹ -
        sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹) =
      sp U lam (fun x => ((Real.sqrt (trRestart_b w x) : ℝ) : ℂ)) * F *
        sp U lam (fun x => ((Real.sqrt (trRestart_b w x) : ℝ) : ℂ)) := by
  have hw0 : 0 < w := by linarith
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hm
  set R := sp U lam (fun x => ((Real.sqrt (trRestart_g w x) : ℝ) : ℂ)) with hR
  set X := sp U lam (fun x => ((Real.sqrt (trRestart_b w x) : ℝ) : ℂ)) with hX
  set Cw := sp U lam (fun x => ((x : ℂ) - Complex.I * w)⁻¹) with hCw
  set θ : ℝ → ℂ := fun x => ((Real.sqrt (x ^ 2 + w ^ 2) : ℝ) : ℂ) * ((x : ℂ) - Complex.I * w)⁻¹
    with hθ
  set V := sp U lam θ with hV
  have hθn : ∀ x : ℝ, ‖θ x‖ = 1 := fun x => by
    have h0 : 0 < Real.sqrt (x ^ 2 + w ^ 2) := Real.sqrt_pos.2 (by positivity)
    simp only [hθ]
    rw [norm_mul, norm_inv, trRestart_norm_res, Complex.norm_real, Real.norm_of_nonneg h0.le,
      mul_inv_cancel₀ h0.ne']
  have hVn : ‖V‖ ≤ 1 := trRestart_sp_norm lam hU zero_le_one fun i => (hθn _).le
  have hCi : Cw⁻¹ = sp U lam (fun x => (x : ℂ) - Complex.I * w) := by
    rw [hCw, trRestart_sp_inv lam hU hU' _ (fun i => inv_ne_zero (trRestart_ne hw0 _))]
    exact trRestart_sp_congr U lam fun i => inv_inv _
  have hCu : IsUnit Cw.det := by
    refine Matrix.isUnit_det_of_right_inverse (B := sp U lam (fun x => (x : ℂ) - Complex.I * w)) ?_
    rw [hCw, trRestart_sp_mul lam hU, ← trRestart_sp_one lam hU']
    exact trRestart_sp_congr U lam fun i => inv_mul_cancel₀ (trRestart_ne hw0 _)
  have hRt : Rᵀ = R := trRestart_sp_transpose U lam _
  have hs : ∀ x : ℝ, ((Real.sqrt (trRestart_g w x) : ℝ) : ℂ) =
      ((Real.sqrt (trRestart_b w x) : ℝ) : ℂ) * ((Real.sqrt (x ^ 2 + w ^ 2) : ℝ) : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (trRestart_b_pos hw0 x).le, trRestart_b,
      div_mul_cancel₀ _ (by positivity : x ^ 2 + w ^ 2 ≠ 0)]
  have hRC : R * Cw = V * X := by
    rw [hR, hCw, hV, hX, trRestart_sp_mul lam hU, trRestart_sp_mul lam hU]
    refine trRestart_sp_congr U lam fun i => ?_
    simp only [hθ, hs]
    ring
  have hCR : Cw * R = X * V := by
    rw [hR, hCw, hV, hX, trRestart_sp_mul lam hU, trRestart_sp_mul lam hU]
    refine trRestart_sp_congr U lam fun i => ?_
    simp only [hθ, hs]
    ring
  have hS : ‖R * Cw * R‖ ≤ 2 := by
    rw [hR, hCw, trRestart_sp_mul lam hU, trRestart_sp_mul lam hU]
    refine trRestart_sp_norm lam hU zero_le_two fun i => ?_
    have h0 : 0 < Real.sqrt (lam i ^ 2 + w ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hg := (trRestart_g_pos hw0 (lam i)).2.2
    rw [norm_mul, norm_mul, norm_inv, trRestart_norm_res, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc _ = Real.sqrt (trRestart_g w (lam i)) * Real.sqrt (trRestart_g w (lam i)) *
          (Real.sqrt (lam i ^ 2 + w ^ 2))⁻¹ := by ring
      _ = trRestart_g w (lam i) / Real.sqrt (lam i ^ 2 + w ^ 2) := by
          rw [Real.mul_self_sqrt hg.le, div_eq_mul_inv]
      _ ≤ 2 := by
          rw [div_le_iff₀ h0]
          exact trRestart_g_le hw _
  have hmS : ‖m * (Rᵀ * Cw * R)‖ ≤ 1 / 2 := by
    rw [hRt]
    calc _ ≤ ‖m‖ * ‖R * Cw * R‖ := norm_mul_le _ _
      _ ≤ η * 2 := by gcongr
      _ ≤ 1 / 2 := by linarith
  obtain ⟨hK, hKn⟩ := trRestart_neumann hmS
  have hW := CommonJump.wood Cw R m hCu hK
  generalize (1 + m * (Rᵀ * Cw * R))⁻¹ = Ki at hKn hW
  refine ⟨-(V * Ki * m * V), ?_, ?_⟩
  · rw [norm_neg]
    calc _ ≤ ‖V‖ * ‖Ki‖ * ‖m‖ * ‖V‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact norm_mul_le _ _
      _ ≤ 1 * 2 * η * 1 := by gcongr
      _ = 2 * η := by ring
  · rw [← hCi]
    rw [hRt, hCR, hRC] at hW
    rw [hW]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- The perturbation `JΦJᵀ − D_ω` of §21.6 in the frame `g^{1/2}`: for `JJᵀ ⪯ ρ|C|^{−.98}`,
`‖Φ‖ ≤ δ` and `‖D‖ ≤ ωt` it is `g^{1/2}mg^{1/2}` with `‖m‖ ≤ ρδ + t`. -/
private theorem trRestart_frame {U : Matrix ι ι ℝ} (lam : ι → ℝ) (hU : Uᵀ * U = 1)
    (hU' : U * Uᵀ = 1) {w ρ δ t : ℝ} (hw : 0 < w) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (J Φ : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (hJ : ∀ z : ι → ℂ, ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)) *ᵥ z)).re)
    (hΦ : ‖Φ.map Complex.ofReal‖ ≤ δ) (hD : ‖D‖ ≤ w * t) :
    ∃ m : Matrix ι ι ℂ, ‖m‖ ≤ ρ * δ + t ∧ (J * Φ * Jᵀ).map Complex.ofReal - D =
      sp U lam (fun x => ((Real.sqrt (trRestart_g w x) : ℝ) : ℂ)) * m *
        sp U lam (fun x => ((Real.sqrt (trRestart_g w x) : ℝ) : ℂ)) := by
  set R := sp U lam (fun x => ((Real.sqrt (trRestart_g w x) : ℝ) : ℂ)) with hR
  set Q := sp U lam (fun x => (((Real.sqrt (trRestart_g w x))⁻¹ : ℝ) : ℂ)) with hQ
  have hs : ∀ x, 0 < Real.sqrt (trRestart_g w x) := fun x =>
    Real.sqrt_pos.2 (trRestart_g_pos hw x).2.2
  have hRQ : R * Q = 1 := by
    rw [hR, hQ, trRestart_sp_mul lam hU, ← trRestart_sp_one lam hU']
    refine trRestart_sp_congr U lam fun i => ?_
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hs _).ne', Complex.ofReal_one]
  have hQR : Q * R = 1 := mul_eq_one_comm.1 hRQ
  have hQh : Qᴴ = Q := by
    rw [hQ, trRestart_sp_conjT]
    exact trRestart_sp_congr U lam fun i => Complex.conj_ofReal _
  have hQn : ‖Q‖ ≤ (Real.sqrt w)⁻¹ := by
    refine trRestart_sp_norm lam hU (by positivity) fun i => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hs _).le)]
    exact inv_anti₀ (Real.sqrt_pos.2 hw) (Real.sqrt_le_sqrt (trRestart_g_pos hw _).1)
  have hJQ : ‖Jᵀ.map Complex.ofReal * Q‖ ≤ Real.sqrt ρ := by
    refine trRestart_opNorm_le (Real.sqrt_nonneg _) fun z => ?_
    rw [Real.sq_sqrt hρ, ← mulVec_mulVec]
    refine (hJ _).trans (mul_le_mul_of_nonneg_left ?_ hρ)
    have e : star (Q *ᵥ z) ⬝ᵥ (sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)) *ᵥ
        (Q *ᵥ z)) = star z ⬝ᵥ (sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) /
          trRestart_g w x : ℝ) : ℂ)) *ᵥ z) := by
      rw [star_mulVec, hQh, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
      congr 2
      rw [hQ, trRestart_sp_mul lam hU, trRestart_sp_mul lam hU]
      refine trRestart_sp_congr U lam fun i => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have h1 := Real.mul_self_sqrt (trRestart_g_pos hw (lam i)).2.2.le
      have h2 := (hs (lam i)).ne'
      nth_rewrite 3 [← h1]
      field_simp
    rw [e, trRestart_sp_quad, ← trRestart_sp_parseval hU' z, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [div_le_one (trRestart_g_pos hw _).2.2]
    exact (trRestart_g_pos hw _).2.1
  have hQJ : ‖Q * J.map Complex.ofReal‖ ≤ Real.sqrt ρ := by
    have e : Q * J.map Complex.ofReal = (Jᵀ.map Complex.ofReal * Q)ᴴ := by
      rw [conjTranspose_mul, hQh, trRestart_pa_conjTranspose_map, transpose_transpose]
    rw [e, l2_opNorm_conjTranspose]
    exact hJQ
  refine ⟨Q * ((J * Φ * Jᵀ).map Complex.ofReal - D) * Q, ?_, ?_⟩
  · have e : Q * ((J * Φ * Jᵀ).map Complex.ofReal - D) * Q =
        (Q * J.map Complex.ofReal) * Φ.map Complex.ofReal * (Jᵀ.map Complex.ofReal * Q) -
          Q * D * Q := by
      rw [trRestart_pa_map_mul, trRestart_pa_map_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc _ ≤ ‖Q * J.map Complex.ofReal‖ * ‖Φ.map Complex.ofReal‖ *
            ‖Jᵀ.map Complex.ofReal * Q‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.sqrt ρ * δ * Real.sqrt ρ := by gcongr
        _ = ρ * δ := by
            rw [mul_right_comm, Real.mul_self_sqrt hρ]
    · have hwt : 0 ≤ w * t := (norm_nonneg _).trans hD
      calc _ ≤ ‖Q‖ * ‖D‖ * ‖Q‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (Real.sqrt w)⁻¹ * (w * t) * (Real.sqrt w)⁻¹ := by gcongr
        _ = t := by
            have h1 := Real.mul_self_sqrt hw.le
            have h2 := (Real.sqrt_pos.2 hw).ne'
            field_simp
            rw [sq, h1]
  · calc _ = (R * Q) * ((J * Φ * Jᵀ).map Complex.ofReal - D) * (Q * R) := by
          rw [hRQ, hQR, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

end Norms

/-! ### The set seminorms of `𝔅_ω` -/

/-- `𝒩_{F,S}(aW) ≤ a𝒩_{F,S}(W)` for `a ≥ 0`. -/
private theorem trRestart_smul (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (setSemiSq d F S ((a : ℂ) • W)) ≤ a * Real.sqrt (setSemiSq d F S W) := by
  have hN : 0 ≤ setSemiSq d F S W := Real.sInf_nonneg fun _ h => h.1
  have e : restr F * gammaC d ((a : ℂ) • W) * restr S =
      ((a ^ 2 : ℝ) : ℂ) • (restr F * gammaC d W * restr S) := by
    have : gammaC d ((a : ℂ) • W) = ((a ^ 2 : ℝ) : ℂ) • gammaC d W := by
      ext x z
      simp only [gammaC, of_apply, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ha, ← Complex.ofReal_mul]
      congr 1
      ring
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have h : setSemiSq d F S ((a : ℂ) • W) ≤ a ^ 2 * setSemiSq d F S W := by
    unfold setSemiSq at hN ⊢
    rw [e]
    refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨by positivity, fun v => ?_⟩
    have h1 := opNormLe_opNorm (restr F * gammaC d W * restr S) v
    simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    calc _ ≤ (a ^ 2) ^ 2 * (opNorm (restr F * gammaC d W * restr S) ^ 2 * ∑ x, ‖v x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  calc _ ≤ Real.sqrt (a ^ 2 * setSemiSq d F S W) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

/-- The triangle inequality for a finite positive combination. -/
private theorem trRestart_sum (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (F S : Finset (Site l)) (W : ℕ → Matrix (Site l) (Site l) ℂ)
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    Real.sqrt (setSemiSq d F S (∑ k ∈ Finset.range n, (a k : ℂ) • W k)) ≤
      ∑ k ∈ Finset.range n, a k * Real.sqrt (setSemiSq d F S (W k)) := by
  induction n with
  | zero =>
    have h := trRestart_smul d F S (0 : Matrix (Site l) (Site l) ℂ) (le_refl (0 : ℝ))
    simpa using h
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (setSemiSq_add d hm hβ hy F S _ _).trans (add_le_add ih (trRestart_smul d F S _ (ha n)))

section SetB

local notation "sp" => jumpPassive_spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder in
/-- A nonnegative function of `L` is positive. -/
private theorem trRestart_sp_pos (U : Matrix ι ι ℝ) (lam : ι → ℝ) {f : ℝ → ℝ}
    (h : ∀ i, 0 ≤ f (lam i)) : (sp U lam (fun x => ((f x : ℝ) : ℂ))).PosSemidef := by
  have h1 : (diagonal fun i => ((f (lam i) : ℝ) : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.2 fun i => Complex.zero_le_real.2 (h i)
  have h2 := h1.mul_mul_conjTranspose_same (U.map Complex.ofReal)
  rwa [trRestart_pa_conjTranspose_map] at h2

private theorem trRestart_sp_sum (U : Matrix ι ι ℝ) (lam : ι → ℝ) (f : ℕ → ℝ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n, sp U lam (f k) =
      sp U lam (fun x => ∑ k ∈ Finset.range n, f k x) := by
  induction n with
  | zero => simp [jumpPassive_spec]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, trRestart_sp_add]
    exact trRestart_sp_congr U lam fun i => (Finset.sum_range_succ _ _).symm

/-- `min(1, z)² ≤ z^{.04}` for `z > 0`. -/
private theorem trRestart_min {z : ℝ} (hz : 0 < z) : min 1 z ^ 2 ≤ z ^ (0.04 : ℝ) := by
  rcases le_total z 1 with h | h
  · rw [min_eq_right h, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hz h (by norm_num)
  · rw [min_eq_left h, one_pow]
    exact Real.one_le_rpow h (by norm_num)

/-- The scalar form of the sum over dyadic widths in §21.6: with `q = 2^{−.02}`,
`2^{−.02k}min(1, 2^k/ω)²(2^k)^{−.04} ≤ q^kω^{−.04}`. -/
private theorem trRestart_term {w : ℝ} (hw : 0 < w) (k : ℕ) :
    (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 * ((2 : ℝ) ^ k) ^ (-(0.04 : ℝ)) ≤
      ((2 : ℝ) ^ (-(0.02 : ℝ))) ^ k * w ^ (-(0.04 : ℝ)) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := trRestart_min (div_pos h2 hw)
  have e1 : (2 : ℝ) ^ (-(0.02 : ℝ) * k) = ((2 : ℝ) ^ (-(0.02 : ℝ))) ^ k :=
    Real.rpow_mul_natCast (by norm_num) _ _
  have e2 : ((2 : ℝ) ^ k / w) ^ (0.04 : ℝ) * ((2 : ℝ) ^ k) ^ (-(0.04 : ℝ)) =
      w ^ (-(0.04 : ℝ)) := by
    rw [Real.div_rpow h2.le hw.le, Real.rpow_neg h2.le, Real.rpow_neg hw.le]
    have := (Real.rpow_pos_of_pos h2 (0.04 : ℝ)).ne'
    field_simp
  rw [e1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← e2]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- `√(C₁ω^{−.08}ρ^{.14}) = √C₁ω^{−.04}ρ^{.07}`. -/
private theorem trRestart_root {C₁ w r : ℝ} (hC₁ : 0 ≤ C₁) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    Real.sqrt (C₁ * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ)) =
      Real.sqrt C₁ * w ^ (-(0.04 : ℝ)) * r ^ (0.07 : ℝ) := by
  have e1 : w ^ (-(0.08 : ℝ)) = (w ^ (-(0.04 : ℝ))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hw]; norm_num
  have e2 : r ^ (0.14 : ℝ) = (r ^ (0.07 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hr]; norm_num
  rw [e1, e2, Real.sqrt_mul (by positivity), Real.sqrt_mul hC₁, Real.sqrt_sq (by positivity),
    Real.sqrt_sq (by positivity)]

/-- The set seminorm of `𝔅_ω` (§21.6): under (21.2) [tr:sets], by (15.14) [co:dyadwidth],
`𝒩_S(𝔅_ω) ≤ K_B√C₁ω^{−.04}ρ(c(S))^{.07}` with an absolute `K_B`. -/
private theorem trRestart_setB : ∃ KB : ℝ, 0 < KB ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
    (𝔪 C₁ : ℝ), 0 < d.m → 0 < d.β → (∀ x, 0 < d.y x) → 1 ≤ 𝔪 → 0 < C₁ →
    d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
    TrSets d 𝔪 C₁ → ∀ (U : Matrix (Site l) (Site l) ℝ) (lam : Site l → ℝ), Uᵀ * U = 1 →
    U * Uᵀ = 1 → (realL d).map Complex.ofReal = sp U lam (fun x => (x : ℂ)) →
    ∀ (w : ℝ), 1 ≤ w → ∀ S : Finset (Site l),
      Real.sqrt (setSemiSq d S S (sp U lam (fun x => ((trRestart_b w x : ℝ) : ℂ)))) ≤
        KB * Real.sqrt C₁ * w ^ (-(0.04 : ℝ)) *
          trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.07 : ℝ) := by
  obtain ⟨C₀, hC₀, HD⟩ := dyadWidth_scalar
  set q : ℝ := (2 : ℝ) ^ (-(0.02 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqi : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨2 * C₀ * (1 - q)⁻¹ + 1, by positivity, ?_⟩
  intro l _ d 𝔪 C₁ hm hβ hy h𝔪 hC₁ hroot hS U lam hU hU' hLc w hw S
  have hw0 : 0 < w := by linarith
  set r := trRho 𝔪 (∑ x ∈ S, d.mass x) with hr
  have hr0 : 0 ≤ r := (Real.rpow_nonneg (by linarith) _).trans (trRho_floor h𝔪).1
  have hN : ∀ v : ℝ, 0 < v → passiveN d.C v =
      sp U lam (fun x => ((v / (x ^ 2 + v ^ 2) : ℝ) : ℂ)) := fun v hv =>
    (trRestart_pa_passive_spec d hU hU' hLc hroot hv).2.2.2
  have hNS : ∀ v : ℝ, 1 ≤ v → Real.sqrt (setSemiSq d S S (passiveN d.C v)) ≤
      Real.sqrt C₁ * v ^ (-(0.04 : ℝ)) * r ^ (0.07 : ℝ) := fun v hv => by
    rw [← trRestart_root hC₁.le (by linarith) hr0]
    exact Real.sqrt_le_sqrt (hS S v hv)
  -- the coefficients and a finite range that carries half of every sum
  set c : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; positivity
  have hn : ∃ n : ℕ, ∀ i, (1 + lam i ^ 2) ^ (0.49 : ℝ) / (lam i ^ 2 + w ^ 2) ≤
      ∑ k ∈ Finset.range n, 2 * C₀ * c k * ((2 : ℝ) ^ k / (lam i ^ 2 + (2 ^ k) ^ 2)) := by
    have hev : ∀ i, ∀ᶠ n in Filter.atTop, (1 + lam i ^ 2) ^ (0.49 : ℝ) / (lam i ^ 2 + w ^ 2) ≤
        ∑ k ∈ Finset.range n, 2 * C₀ * c k * ((2 : ℝ) ^ k / (lam i ^ 2 + (2 ^ k) ^ 2)) := by
      intro i
      obtain ⟨hs, hle⟩ := HD (lam i) w hw
      set T := ∑' k : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * k) * min 1 ((2 : ℝ) ^ k / w) ^ 2 *
        ((2 : ℝ) ^ k / (lam i ^ 2 + 4 ^ k)) with hT
      have hpos : 0 < (1 + lam i ^ 2) ^ (0.49 : ℝ) / (lam i ^ 2 + w ^ 2) := by positivity
      have hT0 : 0 < T := by
        by_contra hneg
        push Not at hneg
        have := mul_nonpos_of_nonneg_of_nonpos hC₀.le hneg
        linarith
      filter_upwards [hs.hasSum.tendsto_sum_nat.eventually
        (eventually_ge_nhds (half_lt_self hT0))] with n hn
      refine hle.trans ?_
      have h4 : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := fun k => by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp only [mul_assoc (2 * C₀), h4, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * C₀)
      calc C₀ * T = 2 * C₀ * (T / 2) := by ring
        _ ≤ _ := this
    exact (Filter.eventually_all.2 hev).exists
  obtain ⟨n, hn⟩ := hn
  -- the positive order `𝔅_ω ⪯ Σ_k 2C₀c_kN_{2^k} + N_ω`
  set B' := (∑ k ∈ Finset.range n, ((2 * C₀ * c k : ℝ) : ℂ) • passiveN d.C (2 ^ k)) +
    passiveN d.C w with hB'
  have hB'sp : B' = sp U lam (fun x => (((∑ k ∈ Finset.range n,
      2 * C₀ * c k * ((2 : ℝ) ^ k / (x ^ 2 + (2 ^ k) ^ 2))) + w / (x ^ 2 + w ^ 2) : ℝ) : ℂ)) := by
    have e : ∀ k ∈ Finset.range n, ((2 * C₀ * c k : ℝ) : ℂ) • passiveN d.C (2 ^ k) =
        sp U lam (fun x => ((2 * C₀ * c k : ℝ) : ℂ) *
          (((2 : ℝ) ^ k / (x ^ 2 + (2 ^ k) ^ 2) : ℝ) : ℂ)) := fun k _ => by
      rw [hN _ (by positivity), trRestart_sp_smul]
    rw [hB', Finset.sum_congr rfl e, trRestart_sp_sum U lam (fun k x => ((2 * C₀ * c k : ℝ) : ℂ) *
      (((2 : ℝ) ^ k / (x ^ 2 + (2 ^ k) ^ 2) : ℝ) : ℂ)), hN w hw0, trRestart_sp_add]
    refine trRestart_sp_congr U lam fun i => ?_
    push_cast
    rfl
  have hmono : setSemiSq d S S (sp U lam (fun x => ((trRestart_b w x : ℝ) : ℂ))) ≤
      setSemiSq d S S B' := by
    refine setSemiSq_mono_pos d hm hβ hy S
      (trRestart_sp_pos U lam fun i => (trRestart_b_pos hw0 _).le) ?_
    rw [hB'sp, trRestart_sp_sub]
    have := trRestart_sp_pos U lam (f := fun x => ((∑ k ∈ Finset.range n,
      2 * C₀ * c k * ((2 : ℝ) ^ k / (x ^ 2 + (2 ^ k) ^ 2))) + w / (x ^ 2 + w ^ 2)) -
        trRestart_b w x) fun i => by
      have h1 := hn i
      have h2 : trRestart_b w (lam i) = (1 + lam i ^ 2) ^ (0.49 : ℝ) / (lam i ^ 2 + w ^ 2) +
          w / (lam i ^ 2 + w ^ 2) := by
        rw [trRestart_b, trRestart_g, add_div]
      simp only [h2]
      linarith
    simpa only [Complex.ofReal_sub] using this
  refine (Real.sqrt_le_sqrt hmono).trans ((setSemiSq_add d hm hβ hy S S _ _).trans ?_)
  have hY : 0 ≤ Real.sqrt C₁ * r ^ (0.07 : ℝ) := by positivity
  have hsum := trRestart_sum d hm hβ hy S S (fun k => passiveN d.C (2 ^ k))
    (fun k => 2 * C₀ * c k) (fun k => mul_nonneg (by positivity) (hc0 k)) n
  have hgeo : ∑ k ∈ Finset.range n, q ^ k ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq0.le hq1]
    exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun _ _ => by positivity
  have hw4 : 0 ≤ w ^ (-(0.04 : ℝ)) := by positivity
  have h1 : Real.sqrt (setSemiSq d S S
      (∑ k ∈ Finset.range n, ((2 * C₀ * c k : ℝ) : ℂ) • passiveN d.C (2 ^ k))) ≤
      2 * C₀ * (1 - q)⁻¹ * (Real.sqrt C₁ * w ^ (-(0.04 : ℝ)) * r ^ (0.07 : ℝ)) := by
    refine hsum.trans ?_
    calc _ ≤ ∑ k ∈ Finset.range n, 2 * C₀ * w ^ (-(0.04 : ℝ)) *
          (Real.sqrt C₁ * r ^ (0.07 : ℝ)) * q ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have ht := trRestart_term hw0 k
          have h2 := hNS (2 ^ k) (one_le_pow₀ (by norm_num))
          calc _ ≤ 2 * C₀ * c k *
                (Real.sqrt C₁ * ((2 : ℝ) ^ k) ^ (-(0.04 : ℝ)) * r ^ (0.07 : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (hc0 k))
            _ = 2 * C₀ * (Real.sqrt C₁ * r ^ (0.07 : ℝ)) *
                (c k * ((2 : ℝ) ^ k) ^ (-(0.04 : ℝ))) := by ring
            _ ≤ 2 * C₀ * (Real.sqrt C₁ * r ^ (0.07 : ℝ)) * (q ^ k * w ^ (-(0.04 : ℝ))) :=
                mul_le_mul_of_nonneg_left ht (by positivity)
            _ = _ := by ring
      _ = 2 * C₀ * w ^ (-(0.04 : ℝ)) * (Real.sqrt C₁ * r ^ (0.07 : ℝ)) *
          ∑ k ∈ Finset.range n, q ^ k := by rw [Finset.mul_sum]
      _ ≤ 2 * C₀ * w ^ (-(0.04 : ℝ)) * (Real.sqrt C₁ * r ^ (0.07 : ℝ)) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = _ := by ring
  refine (add_le_add h1 (hNS w hw)).trans (le_of_eq ?_)
  ring

end SetB

/-! ### The incoming state -/

/-- `C⁻¹ = L − i` with `L` real symmetric at a positive solution. -/
private theorem trRestart_rootL (d : RespData l) (hd : RootState d)
    (hsym : d.Cᵀ = d.C) (hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ)) :
    d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
      (realL d).IsSymm := by
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hdet : IsUnit d.C.det := by
    have hGd : IsUnit d.G.det := by
      rw [hG]
      exact isUnit_nonsing_inv_det _ hν.1
    have hR : d.C = diagonal (fun a => ((d.β * Real.sqrt (d.y a) : ℝ) : ℂ)) * d.G *
        diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) := by
      ext a b
      simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply]
      push_cast
      ring
    rw [hR, det_mul, det_mul, det_diagonal, det_diagonal]
    refine ((IsUnit.mk0 _ ?_).mul hGd).mul (IsUnit.mk0 _ ?_)
    · exact Finset.prod_ne_zero_iff.2 fun a _ =>
        Complex.ofReal_ne_zero.mpr (mul_pos hβ (Real.sqrt_pos.mpr (hy a))).ne'
    · exact Finset.prod_ne_zero_iff.2 fun a _ =>
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hy a)).ne'
  have hXs : ∀ a b, d.C⁻¹ b a = d.C⁻¹ a b := fun a b => by
    have h : (d.C⁻¹)ᵀ = d.C⁻¹ := by rw [transpose_nonsing_inv, hsym]
    exact congrFun (congrFun h a) b
  have hXC : d.C⁻¹ * d.C = 1 := nonsing_inv_mul _ hdet
  have h1 : (d.C⁻¹)ᴴ - d.C⁻¹ = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have hCX : d.Cᴴ * (d.C⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hXC, conjTranspose_one]
    have e := congrArg (fun M => d.C⁻¹ * M * (d.C⁻¹)ᴴ) hskew
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc d.C⁻¹ d.C, hXC, Matrix.one_mul, Matrix.mul_assoc d.C⁻¹ d.Cᴴ] at e
    rw [hCX, Matrix.mul_one] at e
    simpa only [Matrix.mul_assoc, hCX, Matrix.mul_one, Matrix.one_mul] using e
  refine ⟨?_, ?_⟩
  · ext a b
    have e := congrArg Complex.im (congrFun (congrFun h1 a) b)
    rw [Matrix.sub_apply, conjTranspose_apply, hXs a b, Matrix.smul_apply] at e
    have hre : ((realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) a b =
        (((d.C⁻¹ a b).re : ℝ) : ℂ) - Complex.I * (1 : Matrix (Site l) (Site l) ℂ) a b := by
      simp [realL]
    rw [hre]
    by_cases hab : a = b
    · subst hab
      simp at e
      apply Complex.ext <;> simp
      linarith
    · simp [hab] at e
      apply Complex.ext <;> simp [hab]
      linarith
  · ext a b
    simp only [transpose_apply, realL, of_apply, hXs a b]

/-- For a positive solution (`C⁻¹ = L − i`, `L` symmetric) and `ω > 0`, the diagonal of
`N_ω = Im C_ω` is that of `ω(L² + ω²)⁻¹`. -/
private theorem trRestart_passiveN_diag (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) (x : Site l) :
    (passiveN d.C w x x).re = passive w (realL d) x x := by
  obtain ⟨U, lam, hU1, hU2, hLc, hcfc⟩ := trRestart_sp_pkg hL
  have hN := (trRestart_pa_passive_spec d hU1 hU2 hLc hroot hw).2.2.2
  have hP : (passive w (realL d)).map Complex.ofReal =
      jumpPassive_spec U lam (fun x => ((w / (x ^ 2 + w ^ 2) : ℝ) : ℂ)) := by
    unfold passive
    exact (hcfc _).1
  have h := congrArg (fun M : Matrix (Site l) (Site l) ℂ => (M x x).re) (hN.trans hP.symm)
  simpa using h

/-- The root identity `C⁻¹ = L − i` forces `C` to be invertible. -/
private theorem trRestart_unit (e : RespData l)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) :
    IsUnit e.C.det := by
  by_contra hn
  rw [Matrix.nonsing_inv_apply_not_isUnit e.C hn] at hroot
  obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
  have := congrArg (fun M => (M x x).im) hroot
  simp at this

/-- Under the root identity, `C = (L − i)⁻¹` is the resolvent of `L`. -/
private theorem trRestart_resolvent (e : RespData l)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) :
    CommonJump.resolvent (realL e) = e.C := by
  rw [CommonJump.resolvent, ← hroot]
  exact Matrix.nonsing_inv_nonsing_inv _ (trRestart_unit e hroot)

/-- For a positive solution (`C⁻¹ = L − i` with `L` symmetric, `ν = diag G`, `y > 0`),
`Σ_z |C_xz|² = Im C_xx = βy_x²` (from `C − C* = 2iCC*`). -/
private theorem trRestart_row (e : RespData l) (hy : ∀ x, 0 < e.y x)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL e).IsSymm) (hdiag : ∀ x, e.ν x = e.G x x) (x : Site l) :
    ∑ z, ‖e.C x z‖ ^ 2 = e.β * e.y x ^ 2 := by
  set M := e.C with hM
  set A : Matrix (Site l) (Site l) ℂ := (realL e).map Complex.ofReal with hA
  have hu : IsUnit M.det := trRestart_unit e hroot
  have huH : IsUnit Mᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_star.2 hu
  have hAH : Aᴴ = A := by
    rw [hA, trRestart_pa_conjTranspose_map, hL.eq]
  have hMH : (Mᴴ)⁻¹ = A + Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [← conjTranspose_nonsing_inv, hroot, conjTranspose_sub, hAH, conjTranspose_smul,
      conjTranspose_one]
    simp [sub_eq_add_neg]
  have key : M - Mᴴ = (2 * Complex.I) • (M * Mᴴ) := by
    have h1 : M - Mᴴ = M * ((Mᴴ)⁻¹ - M⁻¹) * Mᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M (Mᴴ)⁻¹, nonsing_inv_mul _ huH,
        Matrix.mul_one, mul_nonsing_inv _ hu, Matrix.one_mul]
    have h2 : (Mᴴ)⁻¹ - M⁻¹ = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hMH, hroot]
      rw [add_sub_sub_cancel, ← add_smul]
      congr 1
      ring
    rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hxx := congrArg (fun N : Matrix (Site l) (Site l) ℂ => (N x x).im) key
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul, Complex.sub_im, Complex.star_def, Complex.conj_im] at hxx
  have hs : ∀ z, M x z * star (M x z) = ((‖M x z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.star_def] at hs
  simp only [hs] at hxx
  rw [← Complex.ofReal_sum] at hxx
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mul_one] at hxx
  have hCxx : M x x = ((e.β * e.y x : ℝ) : ℂ) * e.G x x := by
    rw [hM, RespData.C, Matrix.of_apply]
    have h := Real.mul_self_sqrt (hy x).le
    have h' : ((Real.sqrt (e.y x) : ℝ) : ℂ) * ((Real.sqrt (e.y x) : ℝ) : ℂ) =
        ((e.y x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, h]
    push_cast
    linear_combination ((e.β : ℂ) * e.G x x) * h'
  have hIm : (M x x).im = e.β * e.y x ^ 2 := by
    rw [hCxx, Complex.im_ofReal_mul, ← hdiag x]
    change e.β * e.y x * e.y x = _
    ring
  linarith

/-- `Kc_x = 𝔪c_x = βy_x²` for `𝔪 ≠ 0`. -/
private theorem trRestart_mW (e : RespData l) (hm : e.m ≠ 0) (x : Site l) :
    e.m * e.mass x = jumpW e x := by
  simp only [RespData.mass, RespData.h, jumpW]
  field_simp

/-- The bound `‖(Id − 𝒬)⁻¹‖_∞ ≤ K_Q` of §15.2 at a positive solution with `C⁻¹ ≤ y ≤ C` and
`‖Q‖ ≤ 1/2`, with `K_Q = log₂(l²C⁴)/2 + 3` (`inverse_sup_le` with `c = y²`). -/
private theorem trRestart_KQ (e : RespData l) (C : ℝ) (hC : 0 < C) (hβ : 0 < e.β)
    (hyb : ∀ x, C⁻¹ ≤ e.y x ∧ e.y x ≤ C)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL e).IsSymm) (hdiag : ∀ x, e.ν x = e.G x x)
    (hQ : OpNormLe (analyticQ e.G e.β) (1 / 2)) (f : Site l → ℂ) (B : ℝ)
    (hB : ∀ x, ‖((1 - transfer (realL e) (jumpW e)) *ᵥ f) x‖ ≤ B) (x : Site l) :
    ‖f x‖ ≤ (Real.logb 2 ((Fintype.card (Site l) : ℝ) * C ^ 4) / 2 + 3) * B := by
  have hy : ∀ x, 0 < e.y x := fun x => (inv_pos.2 hC).trans_le (hyb x).1
  have hw : ∀ x, 0 < jumpW e x := fun x => by
    have := hy x
    simp only [jumpW]
    positivity
  have hC1 : 1 ≤ C := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
    have h := (hyb x₀).1.trans (hyb x₀).2
    by_contra hn
    push Not at hn
    have : 1 < C⁻¹ := one_lt_inv₀ hC |>.2 hn
    linarith
  have hres := trRestart_resolvent e hroot
  have hcard : (1 : ℝ) ≤ (Fintype.card (Site l) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine inverse_sup_le (c := fun x => e.y x ^ 2) (P := fun x z => ‖e.C x z‖ ^ 2 / jumpW e x)
    (fun x => pow_pos (hy x) 2) ?_ ?_ ?_ ?_ ?_ f hB x
  · intro x z
    rw [transfer, Matrix.of_apply, hres, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hw x).le]
  · intro x
    rw [← Finset.sum_div, trRestart_row e hy hroot hL hdiag x, div_eq_one_iff_eq (hw x).ne']
    rfl
  · intro g
    have hkey : ∀ x, ((e.y x : ℝ) : ℂ) * (transfer (realL e) (jumpW e) *ᵥ g) x =
        (analyticQ e.G e.β *ᵥ fun z => ((e.y z : ℝ) : ℂ) * g z) x := by
      intro x
      simp only [mulVec, dotProduct, transfer, Matrix.of_apply, hres, analyticQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsx0 : Real.sqrt (e.y x) ≠ 0 := (Real.sqrt_pos.2 (hy x)).ne'
      have hβ0 : e.β ≠ 0 := hβ.ne'
      simp only [RespData.C, Matrix.of_apply, jumpW]
      set sx := Real.sqrt (e.y x) with hsxdef
      set sz := Real.sqrt (e.y z) with hszdef
      have hsx : sx * sx = e.y x := Real.mul_self_sqrt (hy x).le
      have hsz : sz * sz = e.y z := Real.mul_self_sqrt (hy z).le
      have hsxc : (sx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsx0
      have hβc : (e.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ0
      rw [← hsx, ← hsz]
      push_cast
      field_simp
    have h2 := hQ (fun z => ((e.y z : ℝ) : ℂ) * g z)
    have hl : ∑ x, e.y x ^ 2 * ‖(transfer (realL e) (jumpW e) *ᵥ g) x‖ ^ 2 =
        ∑ x, ‖(analyticQ e.G e.β *ᵥ fun z => ((e.y z : ℝ) : ℂ) * g z) x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hkey x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hy x).le, mul_pow]
    have hr : ∑ z, ‖((e.y z : ℝ) : ℂ) * g z‖ ^ 2 = ∑ z, e.y z ^ 2 * ‖g z‖ ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hy z).le, mul_pow]
    rw [hl]
    rw [hr] at h2
    calc _ ≤ (1 / 2) ^ 2 * ∑ z, e.y z ^ 2 * ‖g z‖ ^ 2 := h2
      _ = _ := by norm_num
  · calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (Fintype.card (Site l) : ℝ) * C ^ 4 :=
          mul_le_mul hcard (one_le_pow₀ hC1) zero_le_one (by linarith)
  · intro x
    have hle : ∀ z, e.y z ^ 2 ≤ C ^ 2 := fun z =>
      pow_le_pow_left₀ (hy z).le (hyb z).2 2
    have hsum : ∑ z, e.y z ^ 2 ≤ (Fintype.card (Site l) : ℝ) * C ^ 2 := by
      calc ∑ z, e.y z ^ 2 ≤ ∑ _z : Site l, C ^ 2 := Finset.sum_le_sum fun z _ => hle z
        _ = _ := by simp
    have hlow : C⁻¹ ^ 2 ≤ e.y x ^ 2 := pow_le_pow_left₀ (by positivity) (hyb x).1 2
    have hCC : C ^ 2 = C ^ 4 * C⁻¹ ^ 2 := by field_simp
    calc ∑ z, e.y z ^ 2 ≤ (Fintype.card (Site l) : ℝ) * C ^ 2 := hsum
      _ = (Fintype.card (Site l) : ℝ) * C ^ 4 * C⁻¹ ^ 2 := by rw [hCC]; ring
      _ ≤ (Fintype.card (Site l) : ℝ) * C ^ 4 * e.y x ^ 2 := by gcongr

/-- `𝔥_xx = (|C|^{1.02})_xx ≤ C₇Kc_x` with `C₇ = 2^{2.02}(1 − 2^{−.02})⁻¹C` from
`p_{ω,x} ≤ C` (`diag_le` at `p = 1.02`, dyadic `ω = 2^k`). -/
private theorem trRestart_h (e : RespData l) (C : ℝ) (hm : 0 < e.m)
    (hroot : e.C⁻¹ = (realL e).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL e).IsSymm)
    (hp : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN e.C w x x).re / (e.m * e.mass x) ≤ C)
    (hw : ∀ x, 0 < jumpW e x) (x : Site l) :
    dpow 1.02 (realL e) x x ≤ (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * C *
      jumpW e x := by
  refine diag_le (by norm_num) (by norm_num) hL (fun k z => ?_) x
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h := hp (2 ^ k) h2 z
  rw [trRestart_mW e hm.ne' z, div_le_iff₀ (hw z),
    trRestart_passiveN_diag e hroot hL (by positivity) z] at h
  exact h

/-! ### The state after the correction -/

/-- The pencil of (15.10) [co:wood] depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem trRestart_pencil_eq (L J Φ M : Matrix (Site l) (Site l) ℝ) (hM : M = J * Φ * Jᵀ)
    (v : Site l → ℂ) : CommonJump.pencil L J Φ v = CommonJump.pencil L 1 M v := by
  subst hM
  simp [CommonJump.pencil]

/-- The continued state of Proposition 9 [co:jump] with a constant independent of `l`:
the fixed point `u`, the field `ν + yu`, the unchanged `𝔪, β` and `C⁺ = rL₁(u)r`. -/
private theorem trRestart_state (C₇ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
      (ℰ J Φ : Matrix (Site l) (Site l) ℝ) (ρ δ t KQ : ℝ), ContHyp C₇ C₀ d ℰ J Φ ρ δ t KQ →
      JumpOk d ℰ t ∧ ∃ u : Site l → ℂ, (∀ x, ‖u x‖ ≤ t) ∧ (∀ x, 0 < 1 + (u x).im) ∧
        IsUnit (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u).det ∧
        (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β ∧
        (jumpState d ℰ t).ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
        (jumpState d ℰ t).C =
          diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
            (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
            diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) := by
  classical
  obtain ⟨C₀, hC₀, hcont⟩ := CommonJump.continuation C₇
  refine ⟨C₀, hC₀, ?_⟩
  intro l _ d ℰ J Φ ρ δ t KQ hH
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJ, hΦ, h𝔥, hQ, hc1, hc2⟩ := hH
  have hw : ∀ x, 0 < jumpW d x := fun x => by
    have := hy x
    simp only [jumpW]
    positivity
  obtain ⟨u, hu, hpos, hfix, huniq, hdetP, -⟩ :=
    hcont (realL d) J Φ (jumpW d) ρ δ t KQ hL hΦs hw hρ hδ ht hKQ hJ hΦ h𝔥 hQ hc1 hc2
  have hFM : ∀ v, CommonJump.fieldMap (realL d) J Φ (jumpW d) v =
      CommonJump.fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) v := fun v => by
    unfold CommonJump.fieldMap
    rw [trRestart_pencil_eq (realL d) J Φ _ hΦJ v]
  have hfix' : CommonJump.fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u := by
    rw [← hFM]
    exact hfix
  have hok : JumpOk d ℰ t :=
    ⟨u, ⟨hu, hfix'⟩, fun v hv => huniq v hv.1 (by rw [hFM]; exact hv.2)⟩
  have hch : hok.exists.choose = u := hok.unique hok.exists.choose_spec ⟨hu, hfix'⟩
  have hjs : jumpState d ℰ t =
      ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
        fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
    rw [jumpState, dite_eq_left_of_eq_true (eq_true hok)]
    simp only [hch]
  refine ⟨hok, u, hu, hpos, by rw [← trRestart_pencil_eq _ J Φ _ hΦJ]; exact hdetP, by rw [hjs],
    by rw [hjs], by rw [hjs], ?_⟩
  rw [hjs]
  have hy' : ∀ (G' : Matrix (Site l) (Site l) ℂ) (a : Site l),
      ({ m := d.m, β := d.β, G := G', ν := fun x => d.ν x + (d.y x : ℂ) * u x } :
        RespData l).y a = d.y a * (1 + (u a).im) := fun G' a => by
    change (d.ν a + (d.y a : ℂ) * u a).im = _
    simp [RespData.y]
    ring
  rw [Matrix.diagonal_map (by simp)]
  ext a b
  simp only [RespData.C, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hy', hy']
  have hβs := Real.sqrt_pos.2 hβ
  have ha := Real.sqrt_pos.2 (hy a)
  have hb := Real.sqrt_pos.2 (hy b)
  have hβ' : ((d.β : ℝ) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  simp only [jumpRinv, Real.sqrt_mul hβ.le, Real.sqrt_mul (hy a).le, Real.sqrt_mul (hy b).le, hβ']
  have h1 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβs.ne'
  have h2 : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h3 : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  push_cast
  field_simp

/-- The mass of the continued state: `c⁺ = r⁴ c` with `r² = 1 + Im u`. -/
private theorem trRestart_mass {d d' : RespData l} {u : Site l → ℂ} (hm : d'.m = d.m)
    (hβ : d'.β = d.β) (hν : d'.ν = fun x => d.ν x + (d.y x : ℂ) * u x)
    (hpos : ∀ x, 0 < 1 + (u x).im) (x : Site l) :
    d'.mass x = (Real.sqrt (1 + (u x).im)) ^ 4 * d.mass x := by
  have hy : d'.y x = d.y x * (1 + (u x).im) := by
    change (d'.ν x).im = _
    rw [hν]
    simp [RespData.y]
    ring
  have h4 : (Real.sqrt (1 + (u x).im)) ^ 4 = (1 + (u x).im) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (hpos x).le]
  rw [h4, RespData.mass, RespData.mass, RespData.h, RespData.h, hy, hm, hβ]
  ring

/-- The passive resolvent of `r P⁻¹ r` at width `ω`: `r (P − i(ω−1) r²)⁻¹ r`. -/
private theorem trRestart_passiveC_new (r : Site l → ℝ) (hr : ∀ a, 0 < r a)
    (P : Matrix (Site l) (Site l) ℂ) (hP : IsUnit P.det) (w : ℝ) :
    passiveC (diagonal (fun a => ((r a : ℝ) : ℂ)) * P⁻¹ * diagonal (fun a => ((r a : ℝ) : ℂ))) w =
      diagonal (fun a => ((r a : ℝ) : ℂ)) *
        (P - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
          (diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ))))⁻¹ *
        diagonal (fun a => ((r a : ℝ) : ℂ)) := by
  set R : Matrix (Site l) (Site l) ℂ := diagonal (fun a => ((r a : ℝ) : ℂ)) with hR
  have hRu : IsUnit R.det := by
    rw [hR, det_diagonal]
    refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
    exact Complex.ofReal_ne_zero.2 (hr a).ne'
  have hRR : R⁻¹ * R = 1 := nonsing_inv_mul R hRu
  have hRR' : R * R⁻¹ = 1 := mul_nonsing_inv R hRu
  have hinv : (R * P⁻¹ * R)⁻¹ = R⁻¹ * P * R⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hP]
    simp only [Matrix.mul_assoc]
  have hmid : R⁻¹ * P * R⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      R⁻¹ * (P - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (R * R)) * R⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    congr 1
    rw [← Matrix.mul_assoc R⁻¹, hRR, Matrix.one_mul, hRR']
  unfold passiveC
  rw [hinv, hmid, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hRu]
  simp only [Matrix.mul_assoc]

/-- The pencil at width `ω` is `B − D` with `B = L + Φ̃ − iω` and `D = diag(Re u + iω Im u)`. -/
private theorem trRestart_PT (L M : Matrix (Site l) (Site l) ℝ) (u : Site l → ℂ) (w : ℝ)
    (hpos : ∀ x, 0 < 1 + (u x).im) :
    CommonJump.pencil L 1 M u - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
        (diagonal (fun a => ((Real.sqrt (1 + (u a).im) : ℝ) : ℂ)) *
          diagonal (fun a => ((Real.sqrt (1 + (u a).im) : ℝ) : ℂ))) =
      (L.map Complex.ofReal + M.map Complex.ofReal - (Complex.I * (w : ℂ)) • 1) -
        diagonal (fun x => ((u x).re : ℂ) + Complex.I * w * (u x).im) := by
  ext i j
  have hsq : ((Real.sqrt (1 + (u i).im) : ℝ) : ℂ) * ((Real.sqrt (1 + (u i).im) : ℝ) : ℂ) =
      1 + ((u i).im : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos i).le]
    push_cast
    ring
  by_cases hij : i = j
  · subst hij
    simp only [CommonJump.pencil, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, Matrix.diagonal_mul_diagonal, smul_eq_mul, hsq]
    have hu := Complex.re_add_im (u i)
    push_cast
    nth_rewrite 1 [← hu]
    ring
  · simp [CommonJump.pencil, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij,
      Matrix.diagonal_mul_diagonal]

/-- `Γ_{c⁺}(rWr) = Γ_c(W)` for `c⁺ = r⁴c` (§21.6): the seminorms of the new state at `rWr` are the
old ones at `W`. -/
private theorem trRestart_gamma (d d' : RespData l) (r : Site l → ℝ) (hr : ∀ a, 0 < r a)
    (hm : d'.m = d.m) (hc' : ∀ x, d'.mass x = r x ^ 4 * d.mass x)
    (F S : Finset (Site l)) (W : Matrix (Site l) (Site l) ℂ) :
    setSemiSq d' F S (diagonal (fun a => ((r a : ℝ) : ℂ)) * W *
      diagonal (fun a => ((r a : ℝ) : ℂ))) = setSemiSq d F S W := by
  have e : gammaC d' (diagonal (fun a => ((r a : ℝ) : ℂ)) * W *
      diagonal (fun a => ((r a : ℝ) : ℂ))) = gammaC d W := by
    ext x z
    simp only [gammaC, of_apply]
    congr 1
    have hx := hr x
    have hz := hr z
    have h1 : Real.sqrt (d'.mass x * d'.mass z) =
        r x ^ 2 * r z ^ 2 * Real.sqrt (d.mass x * d.mass z) := by
      rw [hc', hc', show r x ^ 4 * d.mass x * (r z ^ 4 * d.mass z) =
        (r x ^ 2 * r z ^ 2) ^ 2 * (d.mass x * d.mass z) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [h1, mul_diagonal, diagonal_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hz.le, hm, mul_pow, mul_pow,
      show d.m * (r x ^ 2 * r z ^ 2 * Real.sqrt (d.mass x * d.mass z)) =
        (r x ^ 2 * r z ^ 2) * (d.m * Real.sqrt (d.mass x * d.mass z)) by ring,
      show r x ^ 2 * ‖W x z‖ ^ 2 * r z ^ 2 = (r x ^ 2 * r z ^ 2) * ‖W x z‖ ^ 2 by ring,
      mul_div_mul_left _ _ (by positivity)]
  unfold setSemiSq
  rw [e]

/-- The last step of §21.6 for one cap `Q`: `𝒩²(old) ≤ .55Q`, difference at most `√Q/10`, and
`Q ≤ 1.2Q⁺` give `𝒩²(new) ≤ Q⁺`. -/
private theorem trRestart_close {n a e Q Q' : ℝ} (hn : 0 ≤ n) (hQ : 0 ≤ Q)
    (h1 : Real.sqrt n ≤ Real.sqrt a + e) (ha : a ≤ 0.55 * Q) (he : e ≤ 1 / 10 * Real.sqrt Q)
    (hQQ : Q ≤ 1.2 * Q') : n ≤ Q' := by
  have h2 : Real.sqrt a ≤ 3 / 4 * Real.sqrt Q := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hQ]
    linarith
  have h3 : Real.sqrt n ≤ 17 / 20 * Real.sqrt Q := by linarith
  have h4 : n ≤ (17 / 20) ^ 2 * Q := by
    calc n = Real.sqrt n ^ 2 := (Real.sq_sqrt hn).symm
      _ ≤ (17 / 20 * Real.sqrt Q) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hQ]
  have h5 : 0 ≤ Q' := by linarith
  linarith

section Restart

open scoped Matrix.Norms.L2Operator

local notation "sp" => jumpPassive_spec

/-- The restart of §21.6 at one state with explicit smallness: after the correction `JΦJᵀ` with
the field `u`, the caps (21.5) [tr:caps] with ratio `.55` hold with ratio `1` once
`20(ρδ + t)(K_B√C₁ + 1) ≤ 1`. -/
private theorem trRestart_core : ∃ KB : ℝ, 0 < KB ∧ ∀ (l : ℕ) [NeZero l] (d d' : RespData l)
    (𝔪 C₁ H₀ H₁ H₂ vlo ρ δ t : ℝ) (J Φ M : Matrix (Site l) (Site l) ℝ) (u : Site l → ℂ),
    0 < d.m → 0 < d.β → (∀ x, 0 < d.y x) → 1 ≤ 𝔪 → 0 < C₁ → 1 ≤ H₀ → 1 ≤ H₁ → 1 ≤ H₂ → 0 < vlo →
    d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
    (realL d).IsSymm → 0 ≤ ρ → 0 ≤ δ → 0 ≤ t → M = J * Φ * Jᵀ →
    (∀ v : Site l → ℝ, ∑ x, (Jᵀ *ᵥ v) x ^ 2 ≤ ρ * (v ⬝ᵥ (dpow (-0.98) (realL d) *ᵥ v))) →
    (∀ v : Site l → ℝ, ∑ x, (Φ *ᵥ v) x ^ 2 ≤ δ ^ 2 * ∑ x, v x ^ 2) →
    (∀ x, ‖u x‖ ≤ t) → (∀ x, 0 < 1 + (u x).im) →
    IsUnit (CommonJump.pencil (realL d) 1 M u).det → d'.m = d.m → d'.β = d.β →
    d'.ν = (fun x => d.ν x + (d.y x : ℂ) * u x) →
    d'.C = diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
      (CommonJump.pencil (realL d) 1 M u)⁻¹ *
      diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) →
    20 * (ρ * δ + t) * (KB * Real.sqrt C₁ + 1) ≤ 1 →
    TrSets d 𝔪 C₁ → TrCaps d 𝔪 H₀ H₁ H₂ 0.55 vlo → TrCaps d' 𝔪 H₀ H₁ H₂ 1 vlo := by
  obtain ⟨KB, hKB, HB⟩ := trRestart_setB
  refine ⟨KB, hKB, ?_⟩
  intro l _ d d' 𝔪 C₁ H₀ H₁ H₂ vlo ρ δ t J Φ M u hm hβ hy h𝔪 hC₁ hH₀ hH₁ hH₂ hvlo hroot hL hρ hδ
    ht hM hJ hΦ hu hpos hP hm' hβ' hν' hC' hsm hS hcap
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨U, lam, hU, hU', hLc, hcfc⟩ := trRestart_sp_pkg hL
  set r : Site l → ℝ := fun x => Real.sqrt (1 + (u x).im) with hr
  have hr0 : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (hpos x)
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  have hmass' : ∀ x, d'.mass x = r x ^ 4 * d.mass x := trRestart_mass hm' hβ' hν' hpos
  -- the smallness
  set K := KB * Real.sqrt C₁ with hK
  have hK0 : 0 ≤ K := by positivity
  have hη0 : 0 ≤ ρ * δ + t := by positivity
  have hη : 20 * (ρ * δ + t) ≤ 1 := by nlinarith
  have hηK : 2 * (ρ * δ + t) * K ≤ 1 / 10 := by nlinarith
  have ht20 : t ≤ 1 / 20 := by nlinarith [mul_nonneg hρ hδ]
  -- the difference in the frame `𝔅_ω^{1/2}`
  have hJc : ∀ z : Site l → ℂ, ∑ x, ‖(Jᵀ.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤
      ρ * (star z ⬝ᵥ (sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)) *ᵥ z)).re := by
    intro z
    have h := trRestart_ri_split Jᵀ (dpow (-0.98) (realL d)) ρ hJ z
    have e : (dpow (-0.98) (realL d)).map Complex.ofReal =
        sp U lam (fun x => (((1 + x ^ 2) ^ (0.49 : ℝ) : ℝ) : ℂ)) := by
      unfold dpow
      rw [(hcfc _).1]
      refine trRestart_sp_congr U lam fun i => ?_
      norm_num
    rwa [e] at h
  have hΦc : ‖Φ.map Complex.ofReal‖ ≤ δ := trRestart_map_opNorm_le hδ hΦ
  set X : ℝ → Matrix (Site l) (Site l) ℂ := fun w =>
    sp U lam (fun x => ((Real.sqrt (trRestart_b w x) : ℝ) : ℂ)) with hX
  have hXh : ∀ w, (X w).IsHermitian := fun w => by
    rw [Matrix.IsHermitian, hX]
    simp only []
    rw [trRestart_sp_conjT]
    exact trRestart_sp_congr U lam fun i => Complex.conj_ofReal _
  have hXX : ∀ w, 0 < w → X w * X w = sp U lam (fun x => ((trRestart_b w x : ℝ) : ℂ)) :=
    fun w hw => by
      simp only [hX]
      rw [trRestart_sp_mul lam hU]
      refine trRestart_sp_congr U lam fun i => ?_
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (trRestart_b_pos hw _).le]
  have hdiff : ∀ w : ℝ, 1 ≤ w → ∃ F : Matrix (Site l) (Site l) ℂ,
      OpNormLe F (2 * (ρ * δ + t)) ∧ passiveC d'.C w =
        diagonal (fun a => ((r a : ℝ) : ℂ)) * (passiveC d.C w + X w * F * X w) *
          diagonal (fun a => ((r a : ℝ) : ℂ)) := by
    intro w hw
    have hw0 : 0 < w := by linarith
    set D : Matrix (Site l) (Site l) ℂ :=
      diagonal (fun x => ((u x).re : ℂ) + Complex.I * w * (u x).im) with hD
    have hDn : ‖D‖ ≤ w * t := by
      rw [hD, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu x) hw0.le)
      rw [← Real.sqrt_sq (norm_nonneg (((u x).re : ℂ) + Complex.I * w * (u x).im)),
        ← Real.sqrt_sq (by positivity : 0 ≤ w * ‖u x‖)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      nlinarith [mul_nonneg (sub_nonneg.2 (one_le_pow₀ (n := 2) hw)) (sq_nonneg (u x).re)]
    obtain ⟨m, hmn, hmM⟩ := trRestart_frame lam hU hU' hw0 hρ hδ J Φ D hJc hΦc hDn
    obtain ⟨F, hF, hFe⟩ := trRestart_wood lam hU hU' hw (by linarith) m hmn
    refine ⟨F, fun v => (trRestart_sum_le_opNorm F v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hF 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), ?_⟩
    obtain ⟨hCw, hCwi, -, -⟩ := trRestart_pa_passive_spec d hU hU' hLc hroot hw0
    have e1 : sp U lam (fun x => (x : ℂ) - Complex.I * w) =
        (realL d).map Complex.ofReal - (Complex.I * (w : ℂ)) • 1 := by
      rw [hLc, ← trRestart_sp_const lam hU' (Complex.I * w), trRestart_sp_sub]
    rw [← hmM, e1, ← hCw] at hFe
    rw [hC', trRestart_passiveC_new r hr0 _ hP w, trRestart_PT _ _ u w hpos]
    congr 2
    rw [← hD, hM]
    have hFe' := sub_eq_iff_eq_add'.1 hFe
    rw [← hFe']
    congr 1
    abel
  -- the masses
  set c : Finset (Site l) → ℝ := fun S => ∑ x ∈ S, d.mass x with hc
  set c' : Finset (Site l) → ℝ := fun S => ∑ x ∈ S, d'.mass x with hc''
  have hcc : ∀ S, c S ≤ 1.2 * c' S := fun S => by
    simp only [hc, hc'', Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : r x ^ 4 = (1 + (u x).im) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (hpos x).le]
    have h2 : 19 / 20 ≤ 1 + (u x).im := by
      have := neg_abs_le (u x).im
      have := (Complex.abs_im_le_norm (u x)).trans (hu x)
      linarith
    have h3 : (19 / 20 : ℝ) ^ 2 ≤ (1 + (u x).im) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [hmass', h1]
    nlinarith [hmass x, mul_le_mul_of_nonneg_right h3 (hmass x).le]
  have hρ0 : ∀ h, 0 < trRho 𝔪 h := fun h =>
    (Real.rpow_pos_of_pos h𝔪0 _).trans_le (trRho_floor h𝔪).1
  have hρρ : ∀ (S : Finset (Site l)) (p : ℝ), 0 ≤ p → p ≤ 1 →
      trRho 𝔪 (c S) ^ p ≤ 1.2 * trRho 𝔪 (c' S) ^ p := fun S p hp hp1 => by
    have h1 : trRho 𝔪 (c S) ≤ 1.2 * trRho 𝔪 (c' S) :=
      (trRho_mono h𝔪0.le (hcc S)).trans (trRho_mul_le h𝔪0 (by norm_num))
    calc _ ≤ (1.2 * trRho 𝔪 (c' S)) ^ p := Real.rpow_le_rpow (hρ0 _).le h1 hp
      _ = 1.2 ^ p * trRho 𝔪 (c' S) ^ p := Real.mul_rpow (by norm_num) (hρ0 _).le
      _ ≤ 1.2 * trRho 𝔪 (c' S) ^ p := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hρ0 _).le _)
          calc (1.2 : ℝ) ^ p ≤ 1.2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
            _ = 1.2 := Real.rpow_one _
  have hnn : ∀ (e : RespData l) (F S : Finset (Site l)) (W : Matrix (Site l) (Site l) ℂ),
      0 ≤ setSemiSq e F S W := fun e F S W => Real.sInf_nonneg fun _ h => h.1
  -- (21.3) [tr:sand] on the difference
  have hsand : ∀ (w : ℝ), 1 ≤ w → ∀ F : Matrix (Site l) (Site l) ℂ,
      OpNormLe F (2 * (ρ * δ + t)) → ∀ F' S : Finset (Site l),
      Real.sqrt (setSemiSq d F' S (X w * F * X w)) ^ 2 ≤ (1 / 10) ^ 2 *
        ((w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c F') ^ (0.07 : ℝ)) *
          (w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c S) ^ (0.07 : ℝ))) := by
    intro w hw F hF F' S
    have hw0 : 0 < w := by linarith
    have h := tr_sand d hm hβ hy F' S (X w) F (hXh w) _ (by positivity) hF
    rw [hXX w hw0] at h
    have h1 := HB l d 𝔪 C₁ hm hβ hy h𝔪 hC₁ hroot hS U lam hU hU' hLc w hw F'
    have h2 := HB l d 𝔪 C₁ hm hβ hy h𝔪 hC₁ hroot hS U lam hU hU' hLc w hw S
    rw [Real.sq_sqrt (hnn _ _ _ _)]
    have ha : 0 ≤ w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c F') ^ (0.07 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hρ0 _).le _)
    have hb : 0 ≤ w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c S) ^ (0.07 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hρ0 _).le _)
    refine h.trans ?_
    calc _ ≤ (2 * (ρ * δ + t)) ^ 2 * ((K * w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c F') ^ (0.07 : ℝ)) *
          (K * w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c S) ^ (0.07 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.sqrt_nonneg _)
            ((Real.sqrt_nonneg _).trans h1)) (sq_nonneg _)
      _ = (2 * (ρ * δ + t) * K) ^ 2 * ((w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c F') ^ (0.07 : ℝ)) *
          (w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c S) ^ (0.07 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hηK 2) (mul_nonneg ha hb)
  -- one clause at one width
  have hstep : ∀ (w : ℝ), 1 ≤ w → ∀ F' S : Finset (Site l), ∀ Q Q' : ℝ, 0 ≤ Q →
      setSemiSq d F' S (passiveC d.C w) ≤ 0.55 * Q →
      (w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c F') ^ (0.07 : ℝ)) *
          (w ^ (-(0.04 : ℝ)) * trRho 𝔪 (c S) ^ (0.07 : ℝ)) ≤ Q →
      Q ≤ 1.2 * Q' → setSemiSq d' F' S (passiveC d'.C w) ≤ Q' := by
    intro w hw F' S Q Q' hQ h1 h2 h3
    obtain ⟨F, hF, hFe⟩ := hdiff w hw
    rw [hFe, trRestart_gamma d d' r hr0 hm' hmass']
    refine trRestart_close (hnn _ _ _ _) hQ (setSemiSq_add d hm hβ hy F' S _ _) h1 ?_ h3
    have h4 := (hsand w hw F hF F' S).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hQ]
    exact h4
  have hC1 : passiveC d.C 1 = d.C := by
    have hdet := trRestart_unit d hroot
    simp [passiveC, Matrix.nonsing_inv_nonsing_inv _ hdet]
  have hC1' : passiveC d'.C 1 = d'.C := by
    rw [hC', trRestart_passiveC_new r hr0 _ hP 1]
    simp [hr]
  have h14 : ∀ h, trRho 𝔪 h ^ (0.07 : ℝ) * trRho 𝔪 h ^ (0.07 : ℝ) = trRho 𝔪 h ^ (0.14 : ℝ) :=
    fun h => by rw [← Real.rpow_add (hρ0 h)]; norm_num
  intro S
  obtain ⟨h1, h2, h3⟩ := hcap S
  have hp7 : 0 < trRho 𝔪 (c S) ^ (0.07 : ℝ) := Real.rpow_pos_of_pos (hρ0 _) _
  have hp14 : 0 < trRho 𝔪 (c S) ^ (0.14 : ℝ) := Real.rpow_pos_of_pos (hρ0 _) _
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · have h := hstep 1 le_rfl Finset.univ S (H₀ * trRho 𝔪 (c S) ^ (0.07 : ℝ))
      (H₀ * trRho 𝔪 (c' S) ^ (0.07 : ℝ)) (by positivity) (by rw [hC1, ← mul_assoc]; exact h1) ?_ ?_
    · rw [hC1'] at h
      rw [one_mul]
      exact h
    · have h5 : trRho 𝔪 (c Finset.univ) ^ (0.07 : ℝ) ≤ 1 :=
        Real.rpow_le_one (hρ0 _).le (trRho_floor h𝔪).2 (by norm_num)
      rw [Real.one_rpow, one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right (h5.trans hH₀) hp7.le
    · have := mul_le_mul_of_nonneg_left (hρρ S 0.07 (by norm_num) (by norm_num))
        (by linarith : 0 ≤ H₀)
      linarith
  · have h := hstep 1 le_rfl S S (H₁ * trRho 𝔪 (c S) ^ (0.14 : ℝ))
      (H₁ * trRho 𝔪 (c' S) ^ (0.14 : ℝ)) (by positivity) (by rw [hC1, ← mul_assoc]; exact h2) ?_ ?_
    · rw [hC1'] at h
      rw [one_mul]
      exact h
    · rw [Real.one_rpow, one_mul, h14]
      exact le_mul_of_one_le_left hp14.le hH₁
    · have := mul_le_mul_of_nonneg_left (hρρ S 0.14 (by norm_num) (by norm_num))
        (by linarith : 0 ≤ H₁)
      linarith
  · have hv0 : 0 < v := by obtain ⟨-, -, hv1, -⟩ := hv; linarith
    have h3' := h3 v hv
    rw [hβ']
    set w := passiveWidth d.β v with hw
    have hw1 : 1 ≤ w := by
      rw [hw, passiveWidth]
      have : 0 < v / d.β := div_pos hv0 hβ
      linarith
    have hw0 : 0 < w := by linarith
    have hw8 : 0 < w ^ (-(0.08 : ℝ)) := Real.rpow_pos_of_pos hw0 _
    have h := hstep w hw1 S S (H₂ * w ^ (-(0.08 : ℝ)) * trRho 𝔪 (c S) ^ (0.14 : ℝ))
      (H₂ * w ^ (-(0.08 : ℝ)) * trRho 𝔪 (c' S) ^ (0.14 : ℝ)) (by positivity) ?_ ?_ ?_
    · rw [one_mul]
      exact h
    · rw [← mul_assoc, ← mul_assoc]
      exact h3'
    · have e : w ^ (-(0.04 : ℝ)) * w ^ (-(0.04 : ℝ)) = w ^ (-(0.08 : ℝ)) := by
        rw [← Real.rpow_add hw0]; norm_num
      calc _ = (w ^ (-(0.04 : ℝ)) * w ^ (-(0.04 : ℝ))) *
            (trRho 𝔪 (c S) ^ (0.07 : ℝ) * trRho 𝔪 (c S) ^ (0.07 : ℝ)) := by ring
        _ = 1 * (w ^ (-(0.08 : ℝ)) * trRho 𝔪 (c S) ^ (0.14 : ℝ)) := by rw [e, h14, one_mul]
        _ ≤ H₂ * (w ^ (-(0.08 : ℝ)) * trRho 𝔪 (c S) ^ (0.14 : ℝ)) :=
            mul_le_mul_of_nonneg_right hH₂ (by positivity)
        _ = _ := by ring
    · have := mul_le_mul_of_nonneg_left (hρρ S 0.14 (by norm_num) (by norm_num))
        (by positivity : 0 ≤ H₂ * w ^ (-(0.08 : ℝ)))
      linarith

end Restart

/-! ### The parameters and the restart -/

/-- `K_Q = log₂(l²C⁴)/2 + 3 ≤ K₁(1 + log 𝔟)` with `K₁ = (|C_L|A_b + 2|log C|)/log 2 + 3`, for
`l ≤ 𝔪^{C_L}`, `1 ≤ 𝔪 ≤ 𝔟^{A_b}`. -/
private theorem trRestart_KQ_le (C CL Ab 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (hC1 : 1 ≤ C) (hAb0 : 0 < Ab)
    (h𝔪1 : 1 ≤ 𝔪) (h𝔟1 : 1 ≤ 𝔟) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (hl : (l : ℝ) ≤ 𝔪 ^ CL) :
    Real.logb 2 ((Fintype.card (Site l) : ℝ) * C ^ 4) / 2 + 3 ≤
      ((|CL| * Ab + 2 * |Real.log C|) / Real.log 2 + 3) * (1 + Real.log 𝔟) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) * l := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl1 : (1 : ℝ) ≤ l := by
    have : (0 : ℕ) < l := Nat.pos_of_ne_zero (NeZero.ne l)
    exact_mod_cast this
  have hlogl : Real.log l ≤ |CL| * Ab * Real.log 𝔟 := by
    have h1 : Real.log l ≤ CL * Real.log 𝔪 := by
      rw [← Real.log_rpow h𝔪0]
      exact Real.log_le_log (by linarith) hl
    have h2 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
      rw [← Real.log_rpow h𝔟0]
      exact Real.log_le_log h𝔪0 h𝔪𝔟
    have h3 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    calc Real.log l ≤ CL * Real.log 𝔪 := h1
      _ ≤ |CL| * Real.log 𝔪 := mul_le_mul_of_nonneg_right (le_abs_self _) h3
      _ ≤ |CL| * (Ab * Real.log 𝔟) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |CL| * Ab * Real.log 𝔟 := by ring
  have hlogR : Real.log ((Fintype.card (Site l) : ℝ) * C ^ 4) =
      2 * Real.log l + 4 * Real.log C := by
    have hC0 : (0 : ℝ) < C := by linarith
    have hl0 : (0 : ℝ) < l := by linarith
    rw [hcard, Real.log_mul (by positivity) (by positivity), Real.log_mul hl0.ne' hl0.ne',
      Real.log_pow]
    push_cast
    ring
  rw [Real.logb, hlogR]
  have hlC : Real.log C ≤ |Real.log C| := le_abs_self _
  have hA0 : 0 ≤ |CL| * Ab := by positivity
  have hb0 : 0 ≤ 2 * |Real.log C| := by positivity
  have e1 : (2 * Real.log l + 4 * Real.log C) / Real.log 2 / 2 + 3 =
      (Real.log l + 2 * Real.log C) / Real.log 2 + 3 := by
    field_simp
    ring
  have e2 : ((|CL| * Ab + 2 * |Real.log C|) / Real.log 2 + 3) * (1 + Real.log 𝔟) =
      ((|CL| * Ab + 2 * |Real.log C|) * (1 + Real.log 𝔟)) / Real.log 2 +
        3 * (1 + Real.log 𝔟) := by
    field_simp
  rw [e1, e2]
  have h3 : 3 ≤ 3 * (1 + Real.log 𝔟) := by linarith
  have h4 : (Real.log l + 2 * Real.log C) / Real.log 2 ≤
      ((|CL| * Ab + 2 * |Real.log C|) * (1 + Real.log 𝔟)) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hlog2.le
    have h5 : |CL| * Ab * Real.log 𝔟 ≤ |CL| * Ab * (1 + Real.log 𝔟) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    have h6 : 2 * |Real.log C| ≤ 2 * |Real.log C| * (1 + Real.log 𝔟) := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + Real.log 𝔟 by linarith) hb0
      linarith
    have e3 : (|CL| * Ab + 2 * |Real.log C|) * (1 + Real.log 𝔟) =
        |CL| * Ab * (1 + Real.log 𝔟) + 2 * |Real.log C| * (1 + Real.log 𝔟) := by ring
    rw [e3]
    linarith
  linarith

/-- The two exponent conditions of the fixed point at `t = t_*`, with `R ≤ 𝔟^d` and
`δ = 𝔟^{−b_c}`. -/
private theorem trRestart_rows (A : ℝ) : ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ 𝔟 : ℝ, b₀ ≤ 𝔟 →
    A * (1 + Real.log 𝔟) * ((𝔟 ^ dExp) ^ 2 * 𝔟 ^ (-bcExp)) ≤ tStar 𝔟 ∧
    A * (1 + Real.log 𝔟) * ((𝔟 ^ dExp) ^ 2 * tStar 𝔟) ≤ 1 := by
  have he1 : (0 : ℝ) < bcExp - 50 * kwExp - 2 * dExp := by norm_num [bcExp, kwExp, dExp]
  have he2 : (0 : ℝ) < 50 * kwExp - 2 * dExp := by norm_num [kwExp, dExp]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((CommonJump.ev_small he1 A).and
    (CommonJump.ev_small he2 A))
  refine ⟨max N 1, le_max_right _ _, fun 𝔟 h𝔟 => ?_⟩
  obtain ⟨h1, h2⟩ := hN 𝔟 ((le_max_left _ _).trans h𝔟)
  have h0 : 0 < 𝔟 := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h𝔟)
  have hpow : (𝔟 ^ dExp) ^ 2 = 𝔟 ^ (dExp * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  constructor
  · have e : (𝔟 ^ dExp) ^ 2 * 𝔟 ^ (-bcExp) = 𝔟 ^ (-(50 * kwExp - 2 * dExp)) * tStar 𝔟 := by
      rw [hpow, tStar, ← Real.rpow_add h0, ← Real.rpow_add h0]
      congr 1
      ring
    rw [e, ← mul_assoc]
    calc _ ≤ 1 * tStar 𝔟 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos h0 _).le
      _ = tStar 𝔟 := one_mul _
  · have e : (𝔟 ^ dExp) ^ 2 * tStar 𝔟 = 𝔟 ^ (-(bcExp - 50 * kwExp - 2 * dExp)) := by
      rw [hpow, tStar, ← Real.rpow_add h0]
      congr 1
      ring
    rw [e]
    exact h1

/-- The restart of §21.6: at an incoming state with the hypotheses of Proposition 9 [co:jump],
(21.2) [tr:sets] and the caps (21.5) [tr:caps] at ratio `.55`, every correction allowed by (15.1)
[co:metric] has the unique fixed point in the `t_*`-ball and the state after it has the caps
(21.5) at ratio `1` with the same constants. -/
theorem tr_restart (Ab CL CP C aS bS Cc C₁ H₀ H₁ H₂ : ℝ) (hAb : 1 ≤ Ab) (hCP : 0 < CP)
    (haS : 0 < aS) (hbS : 0 < bS) (hb1 : bS < 1) (hC₁ : 0 < C₁) (hH₀ : 1 ≤ H₀) (hH₁ : 1 ≤ H₁)
    (hH₂ : 1 ≤ H₂) : ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → (l : ℝ) ≤ 𝔪 ^ CL → ∀ R : ℝ, 1 ≤ R → R ≤ 𝔟 ^ dExp →
    ∀ (d d₀ : RespData l) (c₀ s A B : ℝ), RootState d →
    JumpHyp d d₀ c₀ s 𝔪 𝔟 A B C aS bS R → 0 < A →
    ∀ (κc : Type) (cell : Site l → κc) (V Φ : κc → Matrix (Site l) (Site l) ℝ),
    CellGeom d cell Cc →
    (∀ i, SymOpLe (Φ i) (𝔟 ^ (-bcExp)) ∧ cellBlock cell i (Φ i) = Φ i ∧
      OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) →
    TrSets d 𝔪 C₁ → ∀ vlo : ℝ, 0 < vlo → TrCaps d 𝔪 H₀ H₁ H₂ 0.55 vlo →
    JumpOk d (cellEtot cell V Φ) (tStar 𝔟) ∧
      TrCaps (jumpState d (cellEtot cell V Φ) (tStar 𝔟)) 𝔪 H₀ H₁ H₂ 1 vlo := by
  classical
  by_cases hC : 0 < C
  swap
  · refine ⟨0, ?_⟩
    intro 𝔪 𝔟 _ _ _ _ l _ _ _ R _ _ d d₀ c₀ s A B hd hJH
    exfalso
    obtain ⟨-, -, H, E, -, hν, -⟩ := hd
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
    have h1 : 0 < d.y x₀ := hν.2.2 x₀
    have h2 := (hJH.1 x₀).2.2
    exact hC (h1.trans_le h2)
  by_cases hCc : 0 < Cc
  swap
  · refine ⟨0, ?_⟩
    intro 𝔪 𝔟 _ _ _ _ l _ _ _ R _ _ d d₀ c₀ s A B _ _ _ κc cell V Φ hG
    exfalso
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
    have h := hG.2 x₀ 0 le_rfl
    have h1 : (0 : ℝ) < Cc * (1 + 0) ^ 2 := by
      refine lt_of_lt_of_le ?_ h
      rw [Nat.cast_pos, Finset.card_pos]
      refine ⟨cell x₀, Finset.mem_image.2 ⟨x₀, ?_, rfl⟩⟩
      simp [torusDist, cyclicDist]
    exact hCc (by simpa using h1)
  -- the constants
  obtain ⟨Cd, hCd1, HD⟩ := jump_dom C aS bS Cc hC haS hbS hb1 hCc
  obtain ⟨C₇, hC₇⟩ : ∃ C₇ : ℝ, C₇ = (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * C :=
    ⟨_, rfl⟩
  obtain ⟨C₀, hC₀, HS⟩ := trRestart_state C₇
  obtain ⟨KB, hKB, HK⟩ := trRestart_core
  have hAb0 : 0 < Ab := by linarith only [hAb]
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (|CL| * Ab + 2 * |Real.log C|) / Real.log 2 + 3 := ⟨_, rfl⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hCd0 : 0 < Cd := by linarith only [hCd1]
  set Kc : ℝ := KB * Real.sqrt C₁ + 1 with hKc
  have hKc1 : 0 < Kc := by positivity
  obtain ⟨b₀, hb₀1, Hrows⟩ := trRestart_rows (2 * C₀ * K₁ * Cd + 40 * Cd * Kc)
  refine ⟨max 1 (b₀ ^ Ab), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 _ h𝔪𝔟 l _ _ hl R hR1 hRb d d₀ c₀ s A B hd hJH _ κc cell V Φ hG hcell hS vlo
    hvlo hcap
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔟b₀ : b₀ ≤ 𝔟 := by
    by_contra hn
    push Not at hn
    have h1 : 𝔟 ^ Ab < b₀ ^ Ab := Real.rpow_lt_rpow h𝔟0.le hn hAb0
    have h2 : b₀ ^ Ab ≤ 𝔪 := (le_max_right _ _).trans h𝔪
    linarith only [h1, h2, h𝔪𝔟]
  have h𝔟1 : 1 ≤ 𝔟 := hb₀1.trans h𝔟b₀
  -- the incoming state
  obtain ⟨hyb, hQ, -, -, -, -, hp, -, hSF, -⟩ := hJH
  have hyC : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C := fun x => ⟨(hyb x).2.1, (hyb x).2.2⟩
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hGi⟩ := hd'
  have hy : ∀ x, 0 < d.y x := fun x => hν.2.2 x
  have hdiag : ∀ x, d.ν x = d.G x x := fun x => by
    rw [hGi]
    exact hν.2.1 x
  obtain ⟨hsym, hskew, -⟩ :=
    resp_markov hH.1 hH.2 d hm hβ hν hGi (q := 1 / 2) ⟨by norm_num, by norm_num⟩ hQ
  obtain ⟨hroot, hL⟩ := trRestart_rootL d hd hsym hskew
  have hC1 : 1 ≤ C := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
    have h := (hyC x₀).1.trans (hyC x₀).2
    by_contra hn
    push Not at hn
    have : 1 < C⁻¹ := (one_lt_inv₀ hC).2 hn
    linarith only [h, this, hn]
  have hw : ∀ x, 0 < jumpW d x := fun x => by
    simp only [jumpW]
    exact mul_pos hβ (pow_pos (hy x) 2)
  have hdet := trRestart_unit d hroot
  -- `K_Q`
  obtain ⟨KQ, hKQdef⟩ : ∃ KQ : ℝ,
      KQ = Real.logb 2 ((Fintype.card (Site l) : ℝ) * C ^ 4) / 2 + 3 := ⟨_, rfl⟩
  have hRc1 : 1 ≤ (Fintype.card (Site l) : ℝ) * C ^ 4 := by
    have : (1 : ℝ) ≤ Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
    exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ hC1)
  have hKQ1 : 1 ≤ KQ := by
    rw [hKQdef]
    have : 0 ≤ Real.logb 2 ((Fintype.card (Site l) : ℝ) * C ^ 4) :=
      Real.logb_nonneg (by norm_num) hRc1
    linarith only [this]
  have hKQ : KQ ≤ K₁ * (1 + Real.log 𝔟) := by
    rw [hKQdef, hK₁]
    exact trRestart_KQ_le C CL Ab 𝔪 𝔟 l hC1 hAb0 h𝔪1 h𝔟1 h𝔪𝔟 hl
  -- (15.8) [co:dom], (15.9) [co:legs]
  have hdom := HD l d R κc cell hR1 hm hβ hy hroot hL hSF hG
  have hρ1 : 1 ≤ Cd * R ^ 2 := one_le_mul_of_one_le_of_one_le hCd1 (one_le_pow₀ hR1)
  have hδ0 : 0 ≤ 𝔟 ^ (-bcExp) := (Real.rpow_pos_of_pos h𝔟0 _).le
  obtain ⟨hΦJ, hΦs, hΦn, hJn, -⟩ :=
    jump_legs d κc cell V Φ (Cd * R ^ 2) (𝔟 ^ (-bcExp)) hβ hy hroot hL hρ1 hδ0 hdom hcell
  -- the smallness conditions
  have hT0 : 0 < tStar 𝔟 := Real.rpow_pos_of_pos h𝔟0 _
  have hδT : 𝔟 ^ (-bcExp) ≤ tStar 𝔟 :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bcExp, kwExp])
  obtain ⟨hrow1, hrow2⟩ := Hrows 𝔟 h𝔟b₀
  set δ := 𝔟 ^ (-bcExp) with hδ
  set T := tStar 𝔟 with hT
  set σ := (𝔟 ^ dExp) ^ 2 with hσ
  set Λ := 1 + Real.log 𝔟 with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have := Real.log_nonneg h𝔟1
    linarith only [this, hΛ]
  have hσR : R ^ 2 ≤ σ := pow_le_pow_left₀ (by linarith only [hR1]) hRb 2
  have hσ0 : 0 ≤ σ := sq_nonneg _
  have hc2 : C₀ * KQ * (Cd * R ^ 2) * δ ≤ T := by
    calc C₀ * KQ * (Cd * R ^ 2) * δ ≤ C₀ * (K₁ * Λ) * (Cd * σ) * δ := by gcongr
      _ = C₀ * K₁ * Cd * (Λ * (σ * δ)) := by ring
      _ ≤ (2 * C₀ * K₁ * Cd + 40 * Cd * Kc) * (Λ * (σ * δ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 0 ≤ C₀ * K₁ * Cd := by positivity
          have h2 : 0 ≤ 40 * Cd * Kc := by positivity
          linarith only [h1, h2]
      _ = (2 * C₀ * K₁ * Cd + 40 * Cd * Kc) * Λ * (σ * δ) := by ring
      _ ≤ T := hrow1
  have hc1 : C₀ * KQ * (Cd * R ^ 2) * (δ + T) ≤ 1 := by
    calc C₀ * KQ * (Cd * R ^ 2) * (δ + T) ≤ C₀ * (K₁ * Λ) * (Cd * σ) * (T + T) := by gcongr
      _ = 2 * C₀ * K₁ * Cd * (Λ * (σ * T)) := by ring
      _ ≤ (2 * C₀ * K₁ * Cd + 40 * Cd * Kc) * (Λ * (σ * T)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h2 : 0 ≤ 40 * Cd * Kc := by positivity
          linarith only [h2]
      _ = (2 * C₀ * K₁ * Cd + 40 * Cd * Kc) * Λ * (σ * T) := by ring
      _ ≤ 1 := hrow2
  have hsm : 20 * (Cd * R ^ 2 * δ + T) * Kc ≤ 1 := by
    calc 20 * (Cd * R ^ 2 * δ + T) * Kc ≤ 20 * (Cd * R ^ 2 * T + Cd * R ^ 2 * T) * Kc := by
          have h1 : T ≤ Cd * R ^ 2 * T := le_mul_of_one_le_left hT0.le hρ1
          gcongr
      _ = 40 * Cd * Kc * (R ^ 2 * T) := by ring
      _ ≤ 40 * Cd * Kc * (σ * T) := by gcongr
      _ ≤ 40 * Cd * Kc * (Λ * (σ * T)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_mul_of_one_le_left (by positivity) hΛ1
      _ ≤ (2 * C₀ * K₁ * Cd + 40 * Cd * Kc) * (Λ * (σ * T)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h2 : 0 ≤ 2 * C₀ * K₁ * Cd := by positivity
          linarith only [h2]
      _ = (2 * C₀ * K₁ * Cd + 40 * Cd * Kc) * Λ * (σ * T) := by ring
      _ ≤ 1 := hrow2
  -- the fixed point and the caps
  obtain ⟨hok, u, hu, hupos, hP, hm', hβ', hν', hC'⟩ :=
    HS l d (cellEtot cell V Φ) _ _ (Cd * R ^ 2) δ T KQ
      ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ1, hδ0, hT0.le, hKQ1, hJn, hΦn,
      fun x => by rw [hC₇]; exact trRestart_h d C hm hroot hL hp hw x,
      fun f B hB x => by
        rw [hKQdef]
        exact trRestart_KQ d C hC hβ hyC hroot hL hdiag hQ f B hB x, hc1, hc2⟩
  exact ⟨hok, HK l d _ 𝔪 C₁ H₀ H₁ H₂ vlo (Cd * R ^ 2) δ T _ _ _ u hm hβ hy h𝔪1 hC₁ hH₀ hH₁ hH₂
    hvlo hroot hL (by positivity) hδ0 hT0.le hΦJ hJn hΦn hu hupos hP hm' hβ' hν' hC' hsm hS hcap⟩

end Anderson2D.PathWarm
