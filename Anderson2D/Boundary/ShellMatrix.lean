module

public import Anderson2D.Boundary.Response
public import Anderson2D.Transmission.Resonant.Resonance

/-!
# The cell data and the shell matrix of a resonant cell, §38.2.4

The conclusions of Lemma 25 used in §38.2, their supply at the cell side for large `M`, and,
at zero jitter on the retained events, the shell-matrix property of `A - N_b T̂⁻¹ N_bᵀ` with the
exponent `C₀'` and the bounds (38.24) on the shell part of `Γ p/ε_c`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

/-- The conjuncts of Lemma 25 used in §38.2: constant shell potential `a₀`,
`|a₀| ≤ L^{-6}`, potentials of modulus at most one, `‖(A⁰)⁻¹‖ ≤ L^{C₀}` and
`|E - a₀| ≤ 4 - κ/4`. -/
structure CellData (L : ℕ) (C₀ κw : ℝ) (v : punctSet L → ℝ) (E a₀ : ℝ) : Prop where
  /-- `v = a₀` on the shell. -/
  shell_const : ∀ x : punctSet L, (x : Plane) ∉ coreSet L → v x = a₀
  /-- `|a₀| ≤ L^{-6}`. -/
  shift_small : |a₀| ≤ (L : ℝ) ^ (-(6 : ℝ))
  /-- `|v_x| ≤ 1` (from `c² + Σ v_x² ≤ C M^{-3/200}`). -/
  pot_small : ∀ x, |v x| ≤ 1
  /-- `A⁰` is invertible. -/
  unit : IsUnit (cellMat L v E).det
  /-- `‖(A⁰)⁻¹‖ ≤ L^{C₀}`. -/
  inv_le : resOpLe (cellMat L v E)⁻¹ ((L : ℝ) ^ C₀)
  /-- `|E - a₀| ≤ 4 - κ/4`. -/
  energy : |E - a₀| ≤ 4 - κw / 4

/-! ### Euclidean norms and operator bounds -/

/-- The Euclidean norm `(∑ ‖u_i‖²)^{1/2}` of a vector. -/
def shellMatrix_nrm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (u : ι → 𝕜) : ℝ :=
  Real.sqrt (∑ i, ‖u i‖ ^ 2)

/-- `shellMatrix_nrm` is the norm of the Euclidean space. -/
private theorem shellMatrix_nrm_eq_norm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (u : ι → 𝕜) :
    shellMatrix_nrm u = ‖(WithLp.toLp 2 u : EuclideanSpace 𝕜 ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [shellMatrix_nrm]

/-- The norm is nonnegative. -/
private theorem shellMatrix_nrm_nonneg {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (u : ι → 𝕜) :
    0 ≤ shellMatrix_nrm u :=
  Real.sqrt_nonneg _

/-- The squared norm is the sum of squares. -/
private theorem shellMatrix_nrm_sq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (u : ι → 𝕜) :
    shellMatrix_nrm u ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Triangle inequality. -/
private theorem shellMatrix_nrm_add {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (u v : ι → 𝕜) :
    shellMatrix_nrm (u + v) ≤ shellMatrix_nrm u + shellMatrix_nrm v := by
  simp only [shellMatrix_nrm_eq_norm]
  exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace 𝕜 ι) (WithLp.toLp 2 v)

/-- Homogeneity of the norm. -/
private theorem shellMatrix_nrm_smul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (c : 𝕜) (u : ι → 𝕜) :
    shellMatrix_nrm (c • u) = ‖c‖ * shellMatrix_nrm u := by
  simp only [shellMatrix_nrm_eq_norm]
  rw [← norm_smul]
  rfl

/-- The norm is invariant under negation. -/
private theorem shellMatrix_nrm_neg {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (u : ι → 𝕜) :
    shellMatrix_nrm (-u) = shellMatrix_nrm u := by
  have := shellMatrix_nrm_smul (-1 : 𝕜) u
  simpa using this

/-- Triangle inequality for a difference. -/
private theorem shellMatrix_nrm_sub_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (u v : ι → 𝕜) :
    shellMatrix_nrm (u - v) ≤ shellMatrix_nrm u + shellMatrix_nrm v := by
  have := shellMatrix_nrm_add u (-v)
  rwa [shellMatrix_nrm_neg, ← sub_eq_add_neg] at this

/-- The norm of a real vector seen in `ℂ` is unchanged. -/
private theorem shellMatrix_nrm_ofReal {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    shellMatrix_nrm (fun i => (u i : ℂ)) = shellMatrix_nrm u := by
  simp [shellMatrix_nrm]

/-- Cauchy–Schwarz inequality for real vectors. -/
private theorem shellMatrix_abs_dotProduct_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ shellMatrix_nrm u * shellMatrix_nrm v := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v)
  rw [← shellMatrix_nrm_eq_norm, ← shellMatrix_nrm_eq_norm] at this
  convert this using 2
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- The matrix `M` has `ℓ²` operator norm at most `t`. -/
def shellMatrix_Op {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ 𝕜) (t : ℝ) : Prop :=
  ∀ u : κ → 𝕜, shellMatrix_nrm (M *ᵥ u) ≤ t * shellMatrix_nrm u

/-- A product of bounded matrices is bounded by the product of the bounds. -/
private theorem shellMatrix_Op_mul {𝕜 ι κ ρ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [Fintype ρ] {M : Matrix ι κ 𝕜} {M' : Matrix κ ρ 𝕜} {t t' : ℝ} (ht : 0 ≤ t)
    (h : shellMatrix_Op M t) (h' : shellMatrix_Op M' t') : shellMatrix_Op (M * M') (t * t') := by
  intro u
  rw [← Matrix.mulVec_mulVec]
  calc shellMatrix_nrm (M *ᵥ (M' *ᵥ u)) ≤ t * shellMatrix_nrm (M' *ᵥ u) := h _
    _ ≤ t * (t' * shellMatrix_nrm u) := mul_le_mul_of_nonneg_left (h' u) ht
    _ = t * t' * shellMatrix_nrm u := by ring

/-- A sum of bounded matrices is bounded by the sum of the bounds. -/
private theorem shellMatrix_Op_add {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    {M M' : Matrix ι κ 𝕜} {t t' : ℝ} (h : shellMatrix_Op M t) (h' : shellMatrix_Op M' t') :
    shellMatrix_Op (M + M') (t + t') := by
  intro u
  rw [Matrix.add_mulVec]
  calc shellMatrix_nrm (M *ᵥ u + M' *ᵥ u) ≤ shellMatrix_nrm (M *ᵥ u) + shellMatrix_nrm (M' *ᵥ u) :=
        shellMatrix_nrm_add _ _
    _ ≤ t * shellMatrix_nrm u + t' * shellMatrix_nrm u := add_le_add (h u) (h' u)
    _ = (t + t') * shellMatrix_nrm u := by ring

/-- A difference of bounded matrices is bounded by the sum of the bounds. -/
private theorem shellMatrix_Op_sub {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    {M M' : Matrix ι κ 𝕜} {t t' : ℝ} (h : shellMatrix_Op M t) (h' : shellMatrix_Op M' t') :
    shellMatrix_Op (M - M') (t + t') := by
  intro u
  rw [Matrix.sub_mulVec]
  calc shellMatrix_nrm (M *ᵥ u - M' *ᵥ u) ≤ shellMatrix_nrm (M *ᵥ u) + shellMatrix_nrm (M' *ᵥ u) :=
        shellMatrix_nrm_sub_le _ _
    _ ≤ t * shellMatrix_nrm u + t' * shellMatrix_nrm u := add_le_add (h u) (h' u)
    _ = (t + t') * shellMatrix_nrm u := by ring

/-- Weakening the bound. -/
private theorem shellMatrix_Op_mono {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    {M : Matrix ι κ 𝕜} {t t' : ℝ} (h : shellMatrix_Op M t) (htt : t ≤ t') :
    shellMatrix_Op M t' := fun u =>
  (h u).trans (mul_le_mul_of_nonneg_right htt (shellMatrix_nrm_nonneg u))

/-- `resOpLe` is the operator bound for `shellMatrix_nrm`. -/
private theorem shellMatrix_resOpLe_iff {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (A : Matrix ι ι 𝕜)
    {t : ℝ} (ht : 0 ≤ t) : resOpLe A t ↔ shellMatrix_Op A t := by
  unfold resOpLe shellMatrix_Op
  refine forall_congr' fun u => ?_
  have e1 : ∑ i, ‖(A *ᵥ u) i‖ ^ 2 = shellMatrix_nrm (A *ᵥ u) ^ 2 := (shellMatrix_nrm_sq _).symm
  have e2 : ∑ i, ‖u i‖ ^ 2 = shellMatrix_nrm u ^ 2 := (shellMatrix_nrm_sq _).symm
  rw [e1, e2, ← mul_pow]
  exact (pow_le_pow_iff_left₀ (shellMatrix_nrm_nonneg (A *ᵥ u))
    (mul_nonneg ht (shellMatrix_nrm_nonneg u)) two_ne_zero)

/-- A real operator bound passes to the complex lift of the matrix. -/
private theorem shellMatrix_Op_map {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι κ ℝ}
    {t : ℝ} (ht : 0 ≤ t) (h : shellMatrix_Op M t) :
    shellMatrix_Op (M.map (fun x : ℝ => (x : ℂ))) t := by
  intro u
  set ur : κ → ℝ := fun j => (u j).re with hur
  set ui : κ → ℝ := fun j => (u j).im with hui
  have key : shellMatrix_nrm (M.map (fun x : ℝ => (x : ℂ)) *ᵥ u) ^ 2 =
      shellMatrix_nrm (M *ᵥ ur) ^ 2 + shellMatrix_nrm (M *ᵥ ui) ^ 2 := by
    rw [shellMatrix_nrm_sq, shellMatrix_nrm_sq, shellMatrix_nrm_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hre : ((M.map (fun x : ℝ => (x : ℂ)) *ᵥ u) i).re = (M *ᵥ ur) i := by
      simp [Matrix.mulVec, dotProduct, Complex.re_sum, hur]
    have him : ((M.map (fun x : ℝ => (x : ℂ)) *ᵥ u) i).im = (M *ᵥ ui) i := by
      simp [Matrix.mulVec, dotProduct, Complex.im_sum, hui]
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
      sq_abs, hre, him]
    ring
  have hu : shellMatrix_nrm u ^ 2 = shellMatrix_nrm ur ^ 2 + shellMatrix_nrm ui ^ 2 := by
    rw [shellMatrix_nrm_sq, shellMatrix_nrm_sq, shellMatrix_nrm_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    simp only [hur, hui]
    ring
  have h1 := mul_self_le_mul_self (shellMatrix_nrm_nonneg _) (h ur)
  have h2 := mul_self_le_mul_self (shellMatrix_nrm_nonneg _) (h ui)
  have h3 : shellMatrix_nrm (M.map (fun x : ℝ => (x : ℂ)) *ᵥ u) ^ 2 ≤
      (t * shellMatrix_nrm u) ^ 2 := by
    rw [key, mul_pow, hu]
    nlinarith
  exact le_of_sq_le_sq h3 (mul_nonneg ht (shellMatrix_nrm_nonneg _))

/-- A real operator bound passes to the transpose. -/
private theorem shellMatrix_Op_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι κ ℝ}
    {t : ℝ} (ht : 0 ≤ t) (h : shellMatrix_Op M t) : shellMatrix_Op Mᵀ t := by
  intro w
  set u : κ → ℝ := Mᵀ *ᵥ w with hu
  have h1 : shellMatrix_nrm u ^ 2 = w ⬝ᵥ (M *ᵥ u) := by
    rw [shellMatrix_nrm_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hu]
    simp [dotProduct, sq]
  have h2 : shellMatrix_nrm u ^ 2 ≤ shellMatrix_nrm w * (t * shellMatrix_nrm u) := by
    rw [h1]
    refine (le_abs_self _).trans ((shellMatrix_abs_dotProduct_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (h u) (shellMatrix_nrm_nonneg _)
  rcases (shellMatrix_nrm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg ht (shellMatrix_nrm_nonneg _)
  · nlinarith [shellMatrix_nrm_nonneg w]

/-! ### The cell matrix -/

/-- Lattice adjacency is symmetric. -/
private theorem shellMatrix_planeAdj_comm (x y : Plane) : planeAdj x y ↔ planeAdj y x := by
  unfold planeAdj; omega

/-- A point of the plane has at most four lattice neighbours in `J`. -/
private theorem shellMatrix_adj_card_le (L : ℕ) (z : Plane) :
    (Finset.univ.filter fun y : punctSet L => planeAdj z y).card ≤ 4 := by
  calc _ ≤ (({z + (1, 0), z + (-1, 0), z + (0, 1), z + (0, -1)} : Finset Plane)).card := by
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
private theorem shellMatrix_cellAdj_transpose (L : ℕ) :
    (cellAdj (punctSet L))ᵀ = cellAdj (punctSet L) := by
  ext x y
  simp only [Matrix.transpose_apply, cellAdj, Matrix.of_apply]
  have h : planeAdj (y : Plane) (x : Plane) ↔ planeAdj (x : Plane) (y : Plane) :=
    shellMatrix_planeAdj_comm _ _
  simp only [h]

/-- The cell matrix is the adjacency plus the diagonal `v - E`. -/
private theorem shellMatrix_cellMat_eq (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) :
    cellMat L v E = cellAdj (punctSet L) + Matrix.diagonal fun x => v x - E := by
  ext i j
  simp only [cellMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    ring
  · simp [h]

/-- The cell matrix is symmetric. -/
private theorem shellMatrix_cellMat_transpose (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) :
    (cellMat L v E)ᵀ = cellMat L v E := by
  rw [shellMatrix_cellMat_eq, Matrix.transpose_add, shellMatrix_cellAdj_transpose,
    Matrix.diagonal_transpose]

/-- Entries of the cell matrix. -/
private theorem shellMatrix_cellMat_apply (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) (x y : punctSet L) :
    cellMat L v E x y = cellAdj (punctSet L) x y + if x = y then v x - E else 0 := by
  rw [shellMatrix_cellMat_eq, Matrix.add_apply, Matrix.diagonal_apply]

/-- A lattice point is not adjacent to itself. -/
private theorem shellMatrix_cellAdj_self (L : ℕ) (x : punctSet L) :
    cellAdj (punctSet L) x x = 0 := by
  simp [cellAdj, planeAdj]

/-- The adjacency matrix of `J` has operator norm at most `4`. -/
private theorem shellMatrix_Op_cellAdj (L : ℕ) : shellMatrix_Op (cellAdj (punctSet L)) 4 := by
  intro u
  have hmul : ∀ x, (cellAdj (punctSet L) *ᵥ u) x =
      ∑ y ∈ Finset.univ.filter (fun y : punctSet L => planeAdj (x : Plane) y), u y := by
    intro x
    simp [Matrix.mulVec, dotProduct, cellAdj, Finset.sum_filter]
  have h1 : ∀ x, ((cellAdj (punctSet L) *ᵥ u) x) ^ 2 ≤
      4 * ∑ y : punctSet L, if planeAdj (x : Plane) (y : Plane) then u y ^ 2 else 0 := by
    intro x
    rw [hmul, ← Finset.sum_filter]
    calc _ ≤ ((Finset.univ.filter fun y : punctSet L => planeAdj (x : Plane) y).card : ℝ) *
          ∑ y ∈ Finset.univ.filter (fun y : punctSet L => planeAdj (x : Plane) y), u y ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ 4 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast shellMatrix_adj_card_le L x)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : ∀ y : punctSet L, ∑ x : punctSet L, (if planeAdj (x : Plane) y then u y ^ 2 else 0) ≤
      4 * u y ^ 2 := by
    intro y
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (Finset.univ.filter fun x : punctSet L => planeAdj (x : Plane) y) =
        Finset.univ.filter fun x : punctSet L => planeAdj (y : Plane) x := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact shellMatrix_planeAdj_comm _ _
    rw [this]
    exact_mod_cast shellMatrix_adj_card_le L y
  have h3 : ∑ x, ((cellAdj (punctSet L) *ᵥ u) x) ^ 2 ≤ 16 * ∑ y, u y ^ 2 := by
    calc _ ≤ ∑ x : punctSet L, 4 * ∑ y : punctSet L,
            (if planeAdj (x : Plane) (y : Plane) then u y ^ 2 else 0) :=
          Finset.sum_le_sum fun x _ => h1 x
      _ = 4 * ∑ y : punctSet L, ∑ x : punctSet L,
            (if planeAdj (x : Plane) y then u y ^ 2 else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 * ∑ y : punctSet L, 4 * u y ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h2 y) (by norm_num)
      _ = 16 * ∑ y, u y ^ 2 := by rw [← Finset.mul_sum, ← mul_assoc]; norm_num
  have h4 : shellMatrix_nrm (cellAdj (punctSet L) *ᵥ u) ^ 2 ≤ (4 * shellMatrix_nrm u) ^ 2 := by
    rw [shellMatrix_nrm_sq, mul_pow, shellMatrix_nrm_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  exact le_of_sq_le_sq h4 (mul_nonneg (by norm_num) (shellMatrix_nrm_nonneg u))

/-- A diagonal matrix with entries of modulus at most `s` has operator norm at most `s`. -/
private theorem shellMatrix_Op_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ i, |d i| ≤ s) : shellMatrix_Op (Matrix.diagonal d) s := by
  intro u
  have h4 : shellMatrix_nrm (Matrix.diagonal d *ᵥ u) ^ 2 ≤ (s * shellMatrix_nrm u) ^ 2 := by
    rw [shellMatrix_nrm_sq, mul_pow, shellMatrix_nrm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hd i)).1 (abs_le.mp (hd i)).2)
      (sq_nonneg _)
  exact le_of_sq_le_sq h4 (mul_nonneg hs (shellMatrix_nrm_nonneg u))

/-- A cell matrix with diagonal `v - E` of modulus at most `s` has operator norm at most `4 + s`. -/
private theorem shellMatrix_Op_cellMat (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ x, |v x - E| ≤ s) : shellMatrix_Op (cellMat L v E) (4 + s) := by
  rw [shellMatrix_cellMat_eq]
  exact shellMatrix_Op_add (shellMatrix_Op_cellAdj L) (shellMatrix_Op_diagonal _ hs hd)

/-! ### Inverse of the corrected matrix -/

/-- The four-term identity behind the Woodbury formula. -/
private theorem shellMatrix_woodbury {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Ac Ai : Matrix ι ι ℂ} {Nc : Matrix ι κ ℂ} {Nt : Matrix κ ι ℂ}
    {T B : Matrix κ κ ℂ} (hA : Ac * Ai = 1) (hT : IsUnit T.det) (hB : IsUnit B.det)
    (hY : Nt * Ai * Nc = T - B) :
    (Ac - Nc * T⁻¹ * Nt) * (Ai + Ai * Nc * B⁻¹ * Nt * Ai) = 1 := by
  have hTi : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul _ hT
  have hBi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB
  have e1 : ∀ X : Matrix ι ι ℂ, Ac * (Ai * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have e2 : ∀ X : Matrix κ ι ℂ, T⁻¹ * (T * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hTi, Matrix.one_mul]
  have e3 : ∀ X : Matrix κ ι ℂ, B * (B⁻¹ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hBi, Matrix.one_mul]
  have e4 : ∀ X : Matrix κ ι ℂ, Nt * (Ai * (Nc * X)) = (T - B) * X := fun X => by
    rw [← hY]; simp only [Matrix.mul_assoc]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, hA, e1, e4, e2, e3]
  abel

/-- Real and complex lifts multiply. -/
private theorem shellMatrix_map_mul {ι κ ρ : Type*} [Fintype κ] (M : Matrix ι κ ℝ)
    (M' : Matrix κ ρ ℝ) :
    (M * M').map (fun t : ℝ => (t : ℂ)) =
      M.map (fun t : ℝ => (t : ℂ)) * M'.map (fun t : ℝ => (t : ℂ)) :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The corrected matrix `A - N T⁻¹ Nᵀ` is invertible, with inverse
`A⁻¹ + A⁻¹ N 𝓑⁻¹ Nᵀ A⁻¹` for `𝓑 = T - Nᵀ A⁻¹ N`. -/
private theorem shellMatrix_inverse_formula {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (N : Matrix ι κ ℝ) (Th : Matrix κ κ ℂ)
    (hA : IsUnit A.det) (hT : IsUnit Th.det)
    (hB : IsUnit (Th - (Nᵀ * A⁻¹ * N).map (fun t : ℝ => (t : ℂ))).det) :
    IsUnit (A.map (fun t : ℝ => (t : ℂ)) -
        N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ))).det ∧
      (A.map (fun t : ℝ => (t : ℂ)) -
        N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹ =
      (A⁻¹).map (fun t : ℝ => (t : ℂ)) +
        (A⁻¹).map (fun t : ℝ => (t : ℂ)) * N.map (fun t : ℝ => (t : ℂ)) *
          (Th - (Nᵀ * A⁻¹ * N).map (fun t : ℝ => (t : ℂ)))⁻¹ *
          Nᵀ.map (fun t : ℝ => (t : ℂ)) * (A⁻¹).map (fun t : ℝ => (t : ℂ)) := by
  have hAA : A.map (fun t : ℝ => (t : ℂ)) * (A⁻¹).map (fun t : ℝ => (t : ℂ)) = 1 := by
    rw [← shellMatrix_map_mul, Matrix.mul_nonsing_inv _ hA]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hY : Nᵀ.map (fun t : ℝ => (t : ℂ)) * (A⁻¹).map (fun t : ℝ => (t : ℂ)) *
      N.map (fun t : ℝ => (t : ℂ)) = Th - (Th - (Nᵀ * A⁻¹ * N).map (fun t : ℝ => (t : ℂ))) := by
    rw [sub_sub_cancel, shellMatrix_map_mul, shellMatrix_map_mul]
  have key := shellMatrix_woodbury hAA hT hB hY
  exact ⟨Matrix.isUnit_det_of_right_inverse key, Matrix.inv_eq_right_inv key⟩

/-! ### The shell, the rim and the layer coupling -/

/-- `Z⁺` misses the core when `L ≥ 1`. -/
private theorem shellMatrix_rimPlus_not_core {L : ℕ} (hL : 1 ≤ L) {x : Plane}
    (hx : x ∈ rimPlus L) : x ∉ coreSet L := by
  rw [rimPlus, Finset.mem_filter] at hx
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc, planeDist, Prod.fst_zero, Prod.snd_zero,
    sub_zero] at hx ⊢
  omega

/-- `Z ⊆ Z⁺`. -/
private theorem shellMatrix_rimSet_subset {L : ℕ} {x : Plane} (hx : x ∈ rimSet L) :
    x ∈ rimPlus L := by
  rw [rimSet, Finset.mem_filter] at hx
  rw [rimPlus, Finset.mem_filter]
  exact ⟨hx.1, by omega⟩

/-- The restriction to the shell `Σ = Ω ∖ C`: the entries in the core are set to `0`. -/
def shellMatrix_mask {𝕜 : Type*} [Zero 𝕜] (L : ℕ) (u : punctSet L → 𝕜) :
    punctSet L → 𝕜 :=
  fun x => if (x : Plane) ∈ coreSet L then 0 else u x

/-- The restriction to the shell is additive. -/
private theorem shellMatrix_mask_add {𝕜 : Type*} [AddZeroClass 𝕜] (L : ℕ) (u v : punctSet L → 𝕜) :
    shellMatrix_mask L (u + v) = shellMatrix_mask L u + shellMatrix_mask L v := by
  funext x
  simp only [shellMatrix_mask, Pi.add_apply]
  split_ifs <;> simp

/-- The restriction to the shell commutes with differences. -/
private theorem shellMatrix_mask_sub {𝕜 : Type*} [AddGroup 𝕜] (L : ℕ) (u v : punctSet L → 𝕜) :
    shellMatrix_mask L (u - v) = shellMatrix_mask L u - shellMatrix_mask L v := by
  funext x
  simp only [shellMatrix_mask, Pi.sub_apply]
  split_ifs <;> simp

/-- The restriction to the shell commutes with scalars. -/
private theorem shellMatrix_mask_smul {𝕜 : Type*} [Semiring 𝕜] (L : ℕ) (c : 𝕜)
    (u : punctSet L → 𝕜) : shellMatrix_mask L (c • u) = c • shellMatrix_mask L u := by
  funext x
  simp only [shellMatrix_mask, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The restriction to the shell does not increase the norm. -/
private theorem shellMatrix_nrm_mask_le {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) (u : punctSet L → 𝕜) :
    shellMatrix_nrm (shellMatrix_mask L u) ≤ shellMatrix_nrm u := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [shellMatrix_mask]
  split_ifs <;> simp

/-- The restriction to the shell commutes with the lift of a real vector. -/
private theorem shellMatrix_mask_ofReal (L : ℕ) (r : punctSet L → ℝ) :
    shellMatrix_mask L (fun x => (r x : ℂ)) = fun x => ((shellMatrix_mask L r x : ℝ) : ℂ) := by
  funext x
  simp only [shellMatrix_mask]
  split_ifs <;> simp

/-- `ε_c = ‖P_Σ A⁻¹ p‖` of (37.11). -/
private theorem shellMatrix_shellResp_eq (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) :
    shellResp L v E = shellMatrix_nrm (shellMatrix_mask L ((cellMat L v E)⁻¹ *ᵥ rootCol L)) := by
  unfold shellResp shellMatrix_nrm shellMatrix_mask
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The norm of the restriction to the shell, in the form of the sum of (38.24). -/
private theorem shellMatrix_sqrt_sum_eq (L : ℕ) (U : punctSet L → ℂ) :
    Real.sqrt (∑ x : punctSet L, if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) =
      shellMatrix_nrm (shellMatrix_mask L U) := by
  unfold shellMatrix_nrm shellMatrix_mask
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- A layer coupling has operator norm at most `√3`. -/
private theorem shellMatrix_Op_layer {L : ℕ} {ιP : Type} [Fintype ιP]
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) :
    shellMatrix_Op N (Real.sqrt 3) := by
  intro u
  have h := hN.upper u
  have h4 : shellMatrix_nrm (N *ᵥ u) ^ 2 ≤ (Real.sqrt 3 * shellMatrix_nrm u) ^ 2 := by
    rw [shellMatrix_nrm_sq, mul_pow, shellMatrix_nrm_sq, Real.sq_sqrt (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
    exact h
  exact le_of_sq_le_sq h4 (mul_nonneg (Real.sqrt_nonneg _) (shellMatrix_nrm_nonneg u))

/-- The transpose of a layer coupling sees only the shell. -/
private theorem shellMatrix_Nt_mask {L : ℕ} (hL : 1 ≤ L) {ιP : Type} [Fintype ιP]
    {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) (u : punctSet L → ℂ) :
    Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ u =
      Nᵀ.map (fun t : ℝ => (t : ℂ)) *ᵥ shellMatrix_mask L u := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (x : Plane) ∈ coreSet L
  · have h0 : N x j = 0 :=
      hN.rim x j fun h => shellMatrix_rimPlus_not_core hL (shellMatrix_rimSet_subset h) hx
    simp [shellMatrix_mask, hx, h0]
  · simp [shellMatrix_mask, hx]

/-- The correction `N T' Nᵀ` has no entries in a row off `Z`. -/
private theorem shellMatrix_corr_row {L : ℕ} {ιP : Type} [Fintype ιP]
    (N : Matrix (punctSet L) ιP ℝ) (T' : Matrix ιP ιP ℂ) (x y : punctSet L)
    (h : ∀ j, N x j = 0) :
    (N.map (fun t : ℝ => (t : ℂ)) * T' * Nᵀ.map (fun t : ℝ => (t : ℂ))) x y = 0 := by
  simp [Matrix.mul_apply, Matrix.map_apply, h]

/-- The correction `N T' Nᵀ` has no entries in a column off `Z`. -/
private theorem shellMatrix_corr_col {L : ℕ} {ιP : Type} [Fintype ιP]
    (N : Matrix (punctSet L) ιP ℝ) (T' : Matrix ιP ιP ℂ) (x y : punctSet L)
    (h : ∀ j, N y j = 0) :
    (N.map (fun t : ℝ => (t : ℂ)) * T' * Nᵀ.map (fun t : ℝ => (t : ℂ))) x y = 0 := by
  simp [Matrix.mul_apply, Matrix.map_apply, h]

/-- The corrected matrix is symmetric when `A` and `T'` are. -/
private theorem shellMatrix_symm {ι κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ)
    (N : Matrix ι κ ℝ) (Th : Matrix κ κ ℂ) (hA : Aᵀ = A)
    (hT : Thᵀ = Th) :
    (A.map (fun t : ℝ => (t : ℂ)) -
        N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))ᵀ =
      A.map (fun t : ℝ => (t : ℂ)) -
        N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)) := by
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, ← Matrix.transpose_map, hT, hA, Matrix.mul_assoc]

/-! ### The cell at zero jitter -/

/-- At zero jitter, `A = A⁰ + υ P_{Z⁺}` is invertible with `‖A⁻¹‖ ≤ 2 L^{C₀}`, has operator norm
at most `11`, and `ε_c/2 ≤ ‖P_Σ A⁻¹ p‖ ≤ 2 ε_c` (the case `ζ = 0` of (38.19)). -/
private theorem shellMatrix_branch (C₀ D₁ : ℝ) (hC₀ : 0 ≤ C₀) (hD₁ : C₀ + 5 < D₁) :
    ∃ L₀ : ℕ, 14 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ (κw : ℝ) (v₀ : punctSet L → ℝ) (E a₀ : ℝ),
      0 < κw → CellData L C₀ κw v₀ E a₀ → ∀ υ : ℝ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      IsUnit (cellMat L (branchPot L v₀ υ 0) E).det ∧
      resOpLe (cellMat L (branchPot L v₀ υ 0) E)⁻¹ (2 * (L : ℝ) ^ C₀) ∧
      shellResp L v₀ E / 2 ≤ shellResp L (branchPot L v₀ υ 0) E ∧
      shellResp L (branchPot L v₀ υ 0) E ≤ 2 * shellResp L v₀ E ∧
      shellMatrix_Op (cellMat L (branchPot L v₀ υ 0) E) 11 := by
  obtain ⟨Lb, hLb⟩ := branch_bounds C₀ D₁ (2 * C₀ + 5) hC₀ hD₁ le_rfl
  refine ⟨max 14 Lb, le_max_left _ _, fun L hL κw v₀ E a₀ hκ hcd υ hυ => ?_⟩
  have hLb' : Lb ≤ L := (le_max_right _ _).trans hL
  have hL14 : 14 ≤ L := (le_max_left _ _).trans hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := hLb L hLb' v₀ E hcd.unit hcd.inv_le υ 0 hυ (fun x => by
    simp only [Pi.zero_apply, abs_zero, jitterWidth]
    split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hLpos.le _)
    · exact Real.rpow_nonneg hLpos.le _)
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hυ1 : |υ| ≤ 1 :=
    hυ.trans (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith))
  have ha₀ : |a₀| ≤ 1 :=
    hcd.shift_small.trans (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
  have hEa : |E - a₀| ≤ 4 := by
    have := hcd.energy
    linarith
  have hE5 : |E| ≤ 5 := by
    calc |E| = |(E - a₀) + a₀| := by rw [sub_add_cancel]
      _ ≤ |E - a₀| + |a₀| := abs_add_le _ _
      _ ≤ 5 := by linarith
  have h7 := shellMatrix_Op_cellMat L (branchPot L v₀ υ 0) E (s := 7) (by norm_num) (fun x => by
    have hx : branchPot L v₀ υ 0 x - E =
        v₀ x + (if (x : Plane) ∈ rimPlus L then υ else 0) - E := by
      simp [branchPot]
    rw [hx]
    have hv := hcd.pot_small x
    have hif : |if (x : Plane) ∈ rimPlus L then υ else 0| ≤ 1 := by
      split_ifs
      · exact hυ1
      · simp
    calc |v₀ x + (if (x : Plane) ∈ rimPlus L then υ else 0) - E|
        ≤ |v₀ x + (if (x : Plane) ∈ rimPlus L then υ else 0)| + |E| := abs_sub _ _
      _ ≤ (|v₀ x| + |if (x : Plane) ∈ rimPlus L then υ else 0|) + |E| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 7 := by linarith)
  exact shellMatrix_Op_mono h7 (by norm_num)

/-! ### Norms of the corrected matrix and of its inverse -/

/-- `‖A - N T⁻¹ Nᵀ‖ ≤ 11 + 3 ‖T⁻¹‖` and
`‖A⁻¹ + A⁻¹ N 𝓑⁻¹ Nᵀ A⁻¹‖ ≤ 2X + 12 X² Y`. -/
private theorem shellMatrix_norms {L : ℕ} {ιP : Type} [Fintype ιP] [DecidableEq ιP]
    (A : Matrix (punctSet L) (punctSet L) ℝ) (N : Matrix (punctSet L) ιP ℝ)
    (Th : Matrix ιP ιP ℂ) {X t Y : ℝ} (hX : 0 ≤ X) (ht : 0 ≤ t) (hY : 0 ≤ Y)
    (hN : IsLayerCoupling L N) (hAi : resOpLe A⁻¹ (2 * X)) (hAn : shellMatrix_Op A 11)
    (hTn : resOpLe Th⁻¹ t)
    (hBn : resOpLe (Th - (Nᵀ * A⁻¹ * N).map (fun s : ℝ => (s : ℂ)))⁻¹ Y) :
    shellMatrix_Op (A.map (fun s : ℝ => (s : ℂ)) -
        N.map (fun s : ℝ => (s : ℂ)) * Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ))) (11 + 3 * t) ∧
    shellMatrix_Op ((A⁻¹).map (fun s : ℝ => (s : ℂ)) +
        (A⁻¹).map (fun s : ℝ => (s : ℂ)) * N.map (fun s : ℝ => (s : ℂ)) *
          (Th - (Nᵀ * A⁻¹ * N).map (fun s : ℝ => (s : ℂ)))⁻¹ *
          Nᵀ.map (fun s : ℝ => (s : ℂ)) * (A⁻¹).map (fun s : ℝ => (s : ℂ)))
      (2 * X + 12 * X * X * Y) := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hNc := shellMatrix_Op_map h3 (shellMatrix_Op_layer hN)
  have hNt := shellMatrix_Op_map h3 (shellMatrix_Op_transpose h3 (shellMatrix_Op_layer hN))
  have hAc := shellMatrix_Op_map (by norm_num) hAn
  have hAin := shellMatrix_Op_map (by positivity)
    ((shellMatrix_resOpLe_iff _ (by positivity)).1 hAi)
  have hTin := (shellMatrix_resOpLe_iff _ ht).1 hTn
  have hBin := (shellMatrix_resOpLe_iff _ hY).1 hBn
  refine ⟨?_, ?_⟩
  · have h := shellMatrix_Op_sub hAc
      (shellMatrix_Op_mul (mul_nonneg h3 ht) (shellMatrix_Op_mul h3 hNc hTin) hNt)
    refine shellMatrix_Op_mono h (le_of_eq ?_)
    calc 11 + Real.sqrt 3 * t * Real.sqrt 3 = 11 + t * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 11 + 3 * t := by rw [hs]; ring
  · have h := shellMatrix_Op_add hAin
      (shellMatrix_Op_mul (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h3) hY) h3)
        (shellMatrix_Op_mul (mul_nonneg (mul_nonneg (by positivity) h3) hY)
          (shellMatrix_Op_mul (mul_nonneg (by positivity) h3)
            (shellMatrix_Op_mul (by positivity) hAin hNc) hBin) hNt) hAin)
    refine shellMatrix_Op_mono h (le_of_eq ?_)
    calc 2 * X + 2 * X * Real.sqrt 3 * Y * Real.sqrt 3 * (2 * X)
        = 2 * X + 4 * X * X * Y * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 2 * X + 12 * X * X * Y := by rw [hs]; ring

/-- The two vector identities of §38.2.4 [step:AC4] and the resulting comparison of
`‖P_Σ Γ r‖` and `‖P_Σ A⁻¹ r‖`, for `Γ = (A - N T⁻¹ Nᵀ)⁻¹` and a real vector `r`:
`Γ r = A⁻¹ r + A⁻¹ N 𝓑⁻¹ Nᵀ A⁻¹ r` and `A⁻¹ r = Γ r - A⁻¹ N T⁻¹ Nᵀ Γ r`. -/
private theorem shellMatrix_response {L : ℕ} (hL : 1 ≤ L) {ιP : Type} [Fintype ιP]
    [DecidableEq ιP] (A : Matrix (punctSet L) (punctSet L) ℝ) (N : Matrix (punctSet L) ιP ℝ)
    (Th : Matrix ιP ιP ℂ) {X t Y : ℝ} (hX : 0 ≤ X) (ht : 0 ≤ t) (hY : 0 ≤ Y)
    (hN : IsLayerCoupling L N) (hAu : IsUnit A.det) (hAi : resOpLe A⁻¹ (2 * X))
    (hTu : IsUnit Th.det) (hTn : resOpLe Th⁻¹ t)
    (hBu : IsUnit (Th - (Nᵀ * A⁻¹ * N).map (fun s : ℝ => (s : ℂ))).det)
    (hBn : resOpLe (Th - (Nᵀ * A⁻¹ * N).map (fun s : ℝ => (s : ℂ)))⁻¹ Y)
    (r : punctSet L → ℝ) :
    shellMatrix_nrm (shellMatrix_mask L ((A.map (fun s : ℝ => (s : ℂ)) -
        N.map (fun s : ℝ => (s : ℂ)) * Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ)))⁻¹ *ᵥ
          fun x => (r x : ℂ))) ≤
      (1 + 6 * X * Y) * shellMatrix_nrm (shellMatrix_mask L (A⁻¹ *ᵥ r)) ∧
    shellMatrix_nrm (shellMatrix_mask L (A⁻¹ *ᵥ r)) ≤
      (1 + 6 * X * t) * shellMatrix_nrm (shellMatrix_mask L ((A.map (fun s : ℝ => (s : ℂ)) -
        N.map (fun s : ℝ => (s : ℂ)) * Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ)))⁻¹ *ᵥ
          fun x => (r x : ℂ))) := by
  obtain ⟨hunit, hinv⟩ := shellMatrix_inverse_formula A N Th hAu hTu hBu
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hNc := shellMatrix_Op_map h3 (shellMatrix_Op_layer hN)
  have hNt := shellMatrix_Op_map h3 (shellMatrix_Op_transpose h3 (shellMatrix_Op_layer hN))
  have hAin := shellMatrix_Op_map (by positivity)
    ((shellMatrix_resOpLe_iff _ (by positivity)).1 hAi)
  have hTin := (shellMatrix_resOpLe_iff _ ht).1 hTn
  have hBin := (shellMatrix_resOpLe_iff _ hY).1 hBn
  -- the two products of four factors
  have hM₁ : shellMatrix_Op ((A⁻¹).map (fun s : ℝ => (s : ℂ)) * N.map (fun s : ℝ => (s : ℂ)) *
      (Th - (Nᵀ * A⁻¹ * N).map (fun s : ℝ => (s : ℂ)))⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ)))
      (6 * X * Y) := by
    have h := shellMatrix_Op_mul (mul_nonneg (mul_nonneg (by positivity) h3) hY)
      (shellMatrix_Op_mul (mul_nonneg (by positivity) h3)
        (shellMatrix_Op_mul (by positivity) hAin hNc) hBin) hNt
    refine shellMatrix_Op_mono h (le_of_eq ?_)
    calc 2 * X * Real.sqrt 3 * Y * Real.sqrt 3 = 2 * X * Y * (Real.sqrt 3 * Real.sqrt 3) := by
          ring
      _ = 6 * X * Y := by rw [hs]; ring
  have hM₂ : shellMatrix_Op ((A⁻¹).map (fun s : ℝ => (s : ℂ)) * N.map (fun s : ℝ => (s : ℂ)) *
      Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ))) (6 * X * t) := by
    have h := shellMatrix_Op_mul (mul_nonneg (mul_nonneg (by positivity) h3) ht)
      (shellMatrix_Op_mul (mul_nonneg (by positivity) h3)
        (shellMatrix_Op_mul (by positivity) hAin hNc) hTin) hNt
    refine shellMatrix_Op_mono h (le_of_eq ?_)
    calc 2 * X * Real.sqrt 3 * t * Real.sqrt 3 = 2 * X * t * (Real.sqrt 3 * Real.sqrt 3) := by
          ring
      _ = 6 * X * t := by rw [hs]; ring
  -- the vector `a = A⁻¹ r` and `w = Γ r`
  have ha : (A⁻¹).map (fun s : ℝ => (s : ℂ)) *ᵥ (fun x => (r x : ℂ)) =
      fun x => ((A⁻¹ *ᵥ r) x : ℂ) := by
    funext x
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hlift : shellMatrix_nrm (shellMatrix_mask L (A⁻¹ *ᵥ r)) =
      shellMatrix_nrm (shellMatrix_mask L ((A⁻¹).map (fun s : ℝ => (s : ℂ)) *ᵥ
        (fun x => (r x : ℂ)))) := by
    rw [ha, shellMatrix_mask_ofReal, shellMatrix_nrm_ofReal]
  have hsupp : ∀ (P : Matrix (punctSet L) ιP ℂ) (u : punctSet L → ℂ),
      (P * Nᵀ.map (fun s : ℝ => (s : ℂ))) *ᵥ u =
        (P * Nᵀ.map (fun s : ℝ => (s : ℂ))) *ᵥ shellMatrix_mask L u := fun P u => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, shellMatrix_Nt_mask hL hN]
  rw [hlift]
  generalize hpc : (fun x => (r x : ℂ)) = pc
  generalize ha' : (A⁻¹).map (fun s : ℝ => (s : ℂ)) *ᵥ pc = a
  have hw : (A.map (fun s : ℝ => (s : ℂ)) -
        N.map (fun s : ℝ => (s : ℂ)) * Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ)))⁻¹ *ᵥ pc =
      a + ((A⁻¹).map (fun s : ℝ => (s : ℂ)) * N.map (fun s : ℝ => (s : ℂ)) *
        (Th - (Nᵀ * A⁻¹ * N).map (fun s : ℝ => (s : ℂ)))⁻¹ *
          Nᵀ.map (fun s : ℝ => (s : ℂ))) *ᵥ a := by
    rw [hinv, Matrix.add_mulVec, ← ha', Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hAiAc : (A⁻¹).map (fun s : ℝ => (s : ℂ)) * A.map (fun s : ℝ => (s : ℂ)) = 1 := by
    rw [← shellMatrix_map_mul, Matrix.nonsing_inv_mul _ hAu]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  set w : punctSet L → ℂ := (A.map (fun s : ℝ => (s : ℂ)) -
        N.map (fun s : ℝ => (s : ℂ)) * Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ)))⁻¹ *ᵥ pc with hwdef
  have hAw : (A.map (fun s : ℝ => (s : ℂ)) -
        N.map (fun s : ℝ => (s : ℂ)) * Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ))) *ᵥ w = pc := by
    rw [hwdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  clear_value w
  have hlow : a = w - ((A⁻¹).map (fun s : ℝ => (s : ℂ)) * N.map (fun s : ℝ => (s : ℂ)) *
      Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ))) *ᵥ w := by
    rw [← ha', ← hAw, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hAiAc, Matrix.one_mulVec]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hw, shellMatrix_mask_add, hsupp _ a]
    calc _ ≤ shellMatrix_nrm (shellMatrix_mask L a) +
          shellMatrix_nrm (shellMatrix_mask L (((A⁻¹).map (fun s : ℝ => (s : ℂ)) *
            N.map (fun s : ℝ => (s : ℂ)) *
            (Th - (Nᵀ * A⁻¹ * N).map (fun s : ℝ => (s : ℂ)))⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ))) *ᵥ
            shellMatrix_mask L a)) := shellMatrix_nrm_add _ _
      _ ≤ shellMatrix_nrm (shellMatrix_mask L a) +
          6 * X * Y * shellMatrix_nrm (shellMatrix_mask L a) :=
          add_le_add le_rfl ((shellMatrix_nrm_mask_le L _).trans (hM₁ _))
      _ = (1 + 6 * X * Y) * shellMatrix_nrm (shellMatrix_mask L a) := by ring
  · rw [hlow, shellMatrix_mask_sub, hsupp _ w]
    calc _ ≤ shellMatrix_nrm (shellMatrix_mask L w) +
          shellMatrix_nrm (shellMatrix_mask L (((A⁻¹).map (fun s : ℝ => (s : ℂ)) *
            N.map (fun s : ℝ => (s : ℂ)) * Th⁻¹ * Nᵀ.map (fun s : ℝ => (s : ℂ))) *ᵥ
            shellMatrix_mask L w)) := shellMatrix_nrm_sub_le _ _
      _ ≤ shellMatrix_nrm (shellMatrix_mask L w) +
          6 * X * t * shellMatrix_nrm (shellMatrix_mask L w) :=
          add_le_add le_rfl ((shellMatrix_nrm_mask_le L _).trans (hM₂ _))
      _ = (1 + 6 * X * t) * shellMatrix_nrm (shellMatrix_mask L w) := by ring

/-- Lemma 25 with its constants `C, c, M₀` supplies `CellData` at
`L = L_c = ⌈M^{1/5}⌉` for large `M`, uniformly in `|E| ≤ 4 - κ/2`, with
`e^{-C L^{.1}} ≤ ε_c ≤ e^{-c L^{.1}}`. -/
theorem cellData_of_resonance (κ C c M₀ : ℝ) (hκ : 0 < κ) (hC : 1 ≤ C) (hc : 0 < c)
    (hres : ∀ M : ℝ, M₀ ≤ M → ∀ E : ℝ, |E| ≤ 4 - κ / 2 →
      ∃ (v : punctSet (cellSide M) → ℝ) (a : ℝ),
        |a| ≤ (cellSide M : ℝ) ^ (-(6 : ℝ)) ∧
        (∀ x : punctSet (cellSide M), (x : Plane) ∉ coreSet (cellSide M) → v x = a) ∧
        IsUnit (cellMat (cellSide M) v E).det ∧
        resOpLe (cellMat (cellSide M) v E)⁻¹ ((cellSide M : ℝ) ^ C) ∧
        calRoot (cellSide M) v E ^ 2 + ∑ x, v x ^ 2 ≤ C * M ^ (-(3 / 200) : ℝ) ∧
        Real.exp (-(C * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ≤ shellResp (cellSide M) v E ∧
        shellResp (cellSide M) v E ≤ Real.exp (-(c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ∧
        |E - a| ≤ 4 - κ / 4) :
    ∃ M₁ : ℝ, ∀ M : ℝ, M₁ ≤ M → ∀ E : ℝ, |E| ≤ 4 - κ / 2 →
      ∃ (v : punctSet (cellSide M) → ℝ) (a : ℝ), CellData (cellSide M) C κ v E a ∧
        Real.exp (-(C * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ≤ shellResp (cellSide M) v E ∧
        shellResp (cellSide M) v E ≤ Real.exp (-(c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) := by
  refine ⟨max (max M₀ 1) (C ^ (200 / 3 : ℝ)), fun M hM E hE => ?_⟩
  have hM₀ : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMC : C ^ (200 / 3 : ℝ) ≤ M := (le_max_right _ _).trans hM
  obtain ⟨v, a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hres M hM₀ E hE
  have hC0 : 0 < C := by linarith
  have hCM : C * M ^ (-(3 / 200) : ℝ) ≤ 1 := by
    have h9 : M ^ (-(3 / 200) : ℝ) ≤ (C ^ (200 / 3 : ℝ)) ^ (-(3 / 200) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hC0 _) hMC (by norm_num)
    rw [← Real.rpow_mul hC0.le, show (200 / 3 : ℝ) * (-(3 / 200)) = -1 by norm_num,
      Real.rpow_neg_one] at h9
    calc C * M ^ (-(3 / 200) : ℝ) ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left h9 hC0.le
      _ = 1 := mul_inv_cancel₀ hC0.ne'
  refine ⟨v, a, ⟨h2, h1, fun x => ?_, h3, h4, h8⟩, h6, h7⟩
  have hvx : v x ^ 2 ≤ 1 := by
    calc v x ^ 2 ≤ ∑ y, v y ^ 2 :=
          Finset.single_le_sum (f := fun y => v y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
      _ ≤ calRoot (cellSide M) v E ^ 2 + ∑ y, v y ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ C * M ^ (-(3 / 200) : ℝ) := h5
      _ ≤ 1 := hCM
  exact (sq_le_one_iff_abs_le_one _).1 hvx

/-- The step of §38.2.4 that feeds §37.5.1: at zero jitter, on the
retained events, `𝒜 = Γ⁻¹ = A - N_b T̂⁻¹ N_bᵀ` satisfies `IsShellMatrix` with the exponent
`C₀' ≥ max(5 D_b + 3, 2C₀ + C' + 1)`, `κ' = κ/4`, `K_d = 6`, `e = E - a₀`. -/
theorem shell_matrix_of_branch (κw C₀ D₁ Db C' C₀' : ℝ) (hκ : 0 < κw) (hC₀ : 0 ≤ C₀)
    (hD₁ : C₀ + 5 < D₁) (hDb : 0 < Db) (hC' : 0 < C') (h₁ : 5 * Db + 3 ≤ C₀')
    (h₂ : 2 * C₀ + C' + 1 ≤ C₀') :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (v₀ : punctSet L → ℝ) (E a₀ : ℝ), CellData L C₀ κw v₀ E a₀ →
      ∀ υ : ℝ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      ∀ {ιP : Type} [Fintype ιP] [DecidableEq ιP] (N : Matrix (punctSet L) ιP ℝ)
        (Th : Matrix ιP ιP ℂ), IsLayerCoupling L N → Thᵀ = Th → IsPassive Th →
      IsUnit Th.det → resOpLe Th⁻¹ ((L : ℝ) ^ (5 * Db + 2)) →
      IsUnit (schurB L (branchPot L v₀ υ 0) E N Th).det →
      resOpLe (schurB L (branchPot L v₀ υ 0) E N Th)⁻¹ ((L : ℝ) ^ C') →
        IsShellMatrix L C₀' (κw / 4) 6 (E - a₀)
          ((cellMat L (branchPot L v₀ υ 0) E).map (fun t : ℝ => (t : ℂ)) -
            N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ))) := by
  obtain ⟨Lb, hLb14, hLb⟩ := shellMatrix_branch C₀ D₁ hC₀ hD₁
  refine ⟨Lb, ?_⟩
  intro L hL v₀ E a₀ hcd υ hυ ιP _ _ N Th hN hTs _ hTu hTn hBu hBn
  have hL14 : 14 ≤ L := hLb14.trans hL
  have hL14r : (14 : ℝ) ≤ L := by exact_mod_cast hL14
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨hAu, hAi, -, -, hAn⟩ := hLb L hL κw v₀ E a₀ hκ hcd υ hυ
  have hX1 : 1 ≤ (L : ℝ) ^ C₀ := Real.one_le_rpow hL1 hC₀
  have hY1 : 1 ≤ (L : ℝ) ^ C' := Real.one_le_rpow hL1 hC'.le
  have ht1 : 1 ≤ (L : ℝ) ^ (5 * Db + 2) := Real.one_le_rpow hL1 (by linarith)
  obtain ⟨hn𝒜, hnΓ⟩ := shellMatrix_norms (cellMat L (branchPot L v₀ υ 0) E) N Th
    (X := (L : ℝ) ^ C₀) (t := (L : ℝ) ^ (5 * Db + 2)) (Y := (L : ℝ) ^ C') (by linarith)
    (by linarith) (by linarith) hN hAi hAn hTn hBn
  obtain ⟨hunit, hinv⟩ := shellMatrix_inverse_formula (cellMat L (branchPot L v₀ υ 0) E) N Th
    hAu hTu hBu
  have hυ1 : |υ| ≤ 1 := hυ.trans (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith))
  -- the two comparisons with `L ^ C₀'`
  have hb1 : 11 + 3 * (L : ℝ) ^ (5 * Db + 2) ≤ (L : ℝ) ^ C₀' := by
    have e1 : (L : ℝ) ^ (5 * Db + 3) = (L : ℝ) ^ (5 * Db + 2) * L := by
      rw [show 5 * Db + 3 = (5 * Db + 2) + 1 by ring, Real.rpow_add hLpos, Real.rpow_one]
    have e2 : (L : ℝ) ^ (5 * Db + 3) ≤ (L : ℝ) ^ C₀' :=
      Real.rpow_le_rpow_of_exponent_le hL1 h₁
    nlinarith
  have hb2 : 2 * (L : ℝ) ^ C₀ + 12 * (L : ℝ) ^ C₀ * (L : ℝ) ^ C₀ * (L : ℝ) ^ C' ≤
      (L : ℝ) ^ C₀' := by
    have e3 : (L : ℝ) ^ (2 * C₀ + C' + 1) =
        (L : ℝ) ^ C₀ * (L : ℝ) ^ C₀ * (L : ℝ) ^ C' * L := by
      rw [show 2 * C₀ + C' + 1 = C₀ + C₀ + C' + 1 by ring, Real.rpow_add hLpos,
        Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
    have e4 : (L : ℝ) ^ (2 * C₀ + C' + 1) ≤ (L : ℝ) ^ C₀' :=
      Real.rpow_le_rpow_of_exponent_le hL1 h₂
    have hXY : 1 ≤ (L : ℝ) ^ C₀ * (L : ℝ) ^ C' := one_le_mul_of_one_le_of_one_le hX1 hY1
    have hXXY : (L : ℝ) ^ C₀ ≤ (L : ℝ) ^ C₀ * (L : ℝ) ^ C₀ * (L : ℝ) ^ C' := by nlinarith
    nlinarith
  refine ⟨shellMatrix_symm _ N Th (shellMatrix_cellMat_transpose L _ E) hTs, hunit, ?_, ?_,
    hcd.energy, ?_, ?_, ?_⟩
  · exact (shellMatrix_resOpLe_iff _ (by positivity)).2 (shellMatrix_Op_mono hn𝒜 hb1)
  · rw [hinv]
    exact (shellMatrix_resOpLe_iff _ (by positivity)).2 (shellMatrix_Op_mono hnΓ hb2)
  · intro x hx hxr
    refine ⟨branchPot L v₀ υ 0 x - E, ?_, fun y => ?_⟩
    · have hv := hcd.shell_const x hx
      have hxd : branchPot L v₀ υ 0 x - E =
          (a₀ - E) + (if (x : Plane) ∈ rimPlus L then υ else 0) := by
        simp [branchPot, hv]
        ring
      have hif : |if (x : Plane) ∈ rimPlus L then υ else 0| ≤ 1 := by
        split_ifs
        · exact hυ1
        · simp
      have hen := hcd.energy
      rw [hxd]
      calc |(a₀ - E) + (if (x : Plane) ∈ rimPlus L then υ else 0)|
          ≤ |a₀ - E| + |if (x : Plane) ∈ rimPlus L then υ else 0| := abs_add_le _ _
        _ ≤ 6 := by
          rw [abs_sub_comm]
          linarith
    · rw [Matrix.sub_apply, shellMatrix_corr_row N _ x y (fun j => hN.rim x j hxr), sub_zero,
        Matrix.map_apply, shellMatrix_cellMat_apply]
      by_cases h : x = y <;> simp [h]
  · intro x hx hxp
    have hxr : (x : Plane) ∉ rimSet L := fun h => hxp (shellMatrix_rimSet_subset h)
    have hv := hcd.shell_const x hx
    have hnr : branchPot L v₀ υ 0 x = a₀ := by simp [branchPot, hxp, hv]
    rw [Matrix.sub_apply, shellMatrix_corr_row N _ x x (fun j => hN.rim x j hxr), sub_zero,
      Matrix.map_apply, shellMatrix_cellMat_apply, shellMatrix_cellAdj_self]
    simp only [hnr, ite_true]
    push_cast
    ring
  · intro x y hx hy
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    rw [Matrix.sub_apply, shellMatrix_corr_col N _ x y (fun j => hN.rim y j hy), sub_zero,
      Matrix.map_apply, shellMatrix_cellMat_apply]
    simp [hne]

/-- (38.24): `L^{-C} ≤ ‖P_Σ U‖ ≤ L^C` for `U = Γ p/ε_c`, at zero jitter on the
retained events. -/
theorem shell_response_bounds (κw C₀ D₁ Db C' : ℝ) (hκ : 0 < κw) (hC₀ : 0 ≤ C₀)
    (hD₁ : C₀ + 5 < D₁) (hDb : 0 < Db) (hC' : 0 < C') :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (v₀ : punctSet L → ℝ) (E a₀ : ℝ),
      CellData L C₀ κw v₀ E a₀ → 0 < shellResp L v₀ E →
      ∀ υ : ℝ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      ∀ {ιP : Type} [Fintype ιP] [DecidableEq ιP] (N : Matrix (punctSet L) ιP ℝ)
        (Th : Matrix ιP ιP ℂ), IsLayerCoupling L N → Thᵀ = Th → IsPassive Th →
      IsUnit Th.det → resOpLe Th⁻¹ ((L : ℝ) ^ (5 * Db + 2)) →
      IsUnit (schurB L (branchPot L v₀ υ 0) E N Th).det →
      resOpLe (schurB L (branchPot L v₀ υ 0) E N Th)⁻¹ ((L : ℝ) ^ C') →
        let Γ := ((cellMat L (branchPot L v₀ υ 0) E).map (fun t : ℝ => (t : ℂ)) -
            N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹
        let U := (shellResp L v₀ E : ℂ)⁻¹ • (Γ *ᵥ fun x => ((rootCol L x : ℝ) : ℂ))
        (L : ℝ) ^ (-C) ≤ Real.sqrt (∑ x : punctSet L,
            if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) ∧
          Real.sqrt (∑ x : punctSet L, if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) ≤
            (L : ℝ) ^ C := by
  obtain ⟨Lb, hLb14, hLb⟩ := shellMatrix_branch C₀ D₁ hC₀ hD₁
  refine ⟨max (C₀ + C' + 1) (C₀ + 5 * Db + 3), Lb, ?_⟩
  intro L hL v₀ E a₀ hcd hε υ hυ ιP _ _ N Th hN _ _ hTu hTn hBu hBn
  have hL14 : 14 ≤ L := hLb14.trans hL
  have hL14r : (14 : ℝ) ≤ L := by exact_mod_cast hL14
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨hAu, hAi, h3, h4, hAn⟩ := hLb L hL κw v₀ E a₀ hκ hcd υ hυ
  have hX1 : 1 ≤ (L : ℝ) ^ C₀ := Real.one_le_rpow hL1 hC₀
  have hY1 : 1 ≤ (L : ℝ) ^ C' := Real.one_le_rpow hL1 hC'.le
  have ht1 : 1 ≤ (L : ℝ) ^ (5 * Db + 2) := Real.one_le_rpow hL1 (by linarith)
  obtain ⟨hup, hlow⟩ := shellMatrix_response (by omega) (cellMat L (branchPot L v₀ υ 0) E) N Th
    (X := (L : ℝ) ^ C₀) (t := (L : ℝ) ^ (5 * Db + 2)) (Y := (L : ℝ) ^ C') (by linarith)
    (by linarith) (by linarith) hN hAu hAi hTu hTn hBu hBn (rootCol L)
  rw [← shellMatrix_shellResp_eq] at hup hlow
  -- the sizes
  have hP : (L : ℝ) ^ (C₀ + C' + 1) = (L : ℝ) ^ C₀ * (L : ℝ) ^ C' * L := by
    rw [Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
  have hQ : (L : ℝ) ^ (C₀ + 5 * Db + 3) = (L : ℝ) ^ C₀ * (L : ℝ) ^ (5 * Db + 2) * L := by
    rw [show C₀ + 5 * Db + 3 = C₀ + (5 * Db + 2) + 1 by ring, Real.rpow_add hLpos,
      Real.rpow_add hLpos, Real.rpow_one]
  have hCP : (L : ℝ) ^ (C₀ + C' + 1) ≤ (L : ℝ) ^ (max (C₀ + C' + 1) (C₀ + 5 * Db + 3)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hCQ : (L : ℝ) ^ (C₀ + 5 * Db + 3) ≤ (L : ℝ) ^ (max (C₀ + C' + 1) (C₀ + 5 * Db + 3)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hXY : 1 ≤ (L : ℝ) ^ C₀ * (L : ℝ) ^ C' := one_le_mul_of_one_le_of_one_le hX1 hY1
  have hXt : 1 ≤ (L : ℝ) ^ C₀ * (L : ℝ) ^ (5 * Db + 2) :=
    one_le_mul_of_one_le_of_one_le hX1 ht1
  have main : ∀ U : punctSet L → ℂ, U = (shellResp L v₀ E : ℂ)⁻¹ •
      (((cellMat L (branchPot L v₀ υ 0) E).map (fun t : ℝ => (t : ℂ)) -
        N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹ *ᵥ
          fun x => ((rootCol L x : ℝ) : ℂ)) →
      (L : ℝ) ^ (-(max (C₀ + C' + 1) (C₀ + 5 * Db + 3))) ≤
          Real.sqrt (∑ x : punctSet L, if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) ∧
        Real.sqrt (∑ x : punctSet L, if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) ≤
          (L : ℝ) ^ (max (C₀ + C' + 1) (C₀ + 5 * Db + 3)) := by
    intro U hU
    rw [shellMatrix_sqrt_sum_eq, hU, shellMatrix_mask_smul, shellMatrix_nrm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hε.le]
    set m := shellMatrix_nrm (shellMatrix_mask L
      (((cellMat L (branchPot L v₀ υ 0) E).map (fun t : ℝ => (t : ℂ)) -
        N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹ *ᵥ
          fun x => ((rootCol L x : ℝ) : ℂ))) with hm
    have hm0 : 0 ≤ m := shellMatrix_nrm_nonneg _
    set X := (L : ℝ) ^ C₀ with hX
    set Y := (L : ℝ) ^ C' with hY
    set t := (L : ℝ) ^ (5 * Db + 2) with ht
    constructor
    · -- the lower bound
      have hpos : 0 < X * t * L := by positivity
      have hPle : X * t * L ≤ (L : ℝ) ^ (max (C₀ + C' + 1) (C₀ + 5 * Db + 3)) := by
        rw [← hQ]; exact hCQ
      have hεm : shellResp L v₀ E ≤ X * t * L * m := by
        have h1 : shellResp L v₀ E / 2 ≤ (1 + 6 * X * t) * m := h3.trans hlow
        have a1 : m ≤ X * t * m := by nlinarith [mul_nonneg (sub_nonneg.2 hXt) hm0]
        have a2 : 14 * (X * t * m) ≤ X * t * L * m := by
          nlinarith [mul_nonneg (sub_nonneg.2 hL14r) (mul_nonneg (by positivity : 0 ≤ X * t) hm0)]
        nlinarith
      rw [Real.rpow_neg hLpos.le]
      calc ((L : ℝ) ^ (max (C₀ + C' + 1) (C₀ + 5 * Db + 3)))⁻¹ ≤ (X * t * L)⁻¹ :=
            inv_anti₀ hpos hPle
        _ = (shellResp L v₀ E)⁻¹ * (shellResp L v₀ E / (X * t * L)) := by
            field_simp
        _ ≤ (shellResp L v₀ E)⁻¹ * m :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).2 (by linarith)) (inv_nonneg.2 hε.le)
    · -- the upper bound
      have hmle : m ≤ (1 + 6 * X * Y) * (2 * shellResp L v₀ E) :=
        hup.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      have hPle : (1 + 6 * X * Y) * 2 ≤ (L : ℝ) ^ (max (C₀ + C' + 1) (C₀ + 5 * Db + 3)) := by
        refine le_trans ?_ (hP ▸ hCP)
        nlinarith
      calc (shellResp L v₀ E)⁻¹ * m ≤ (shellResp L v₀ E)⁻¹ *
            ((1 + 6 * X * Y) * (2 * shellResp L v₀ E)) :=
            mul_le_mul_of_nonneg_left hmle (inv_nonneg.2 hε.le)
        _ = (1 + 6 * X * Y) * 2 := by field_simp
        _ ≤ _ := hPle
  intro Γ U
  exact main U rfl


end Anderson2D.Boundary
