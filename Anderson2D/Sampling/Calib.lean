module

public import Anderson2D.Transmission.Resonant.Cell
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Derivatives of the calibrated root, §39.1.1

Where the cell matrix is invertible with inverse of norm at most `t`, every derivative of order
`a ≥ 1` of the calibrated root `c(v) = E + pᵀ A(v)⁻¹ p` in the potential is at most `4 a! t^{a+1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

section Inverse

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix with `resOpLe M t`, `t ≥ 0`, has `ℓ² → ℓ²` operator norm at most `t`. -/
private theorem l2_norm_le_of_resOpLe (M : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : resOpLe M t) : ‖M‖ ≤ t := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq ht,
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  simpa [Matrix.ofLp_toEuclideanCLM] using h x.ofLp

/-- The `ℓ²` length of `M q` is at most `‖M‖` times that of `q`. -/
private theorem sqrt_sum_mulVec_le (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    Real.sqrt (∑ i, (M *ᵥ q) i ^ 2) ≤ ‖M‖ * Real.sqrt (∑ i, q i ^ 2) := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 q)
  simpa [EuclideanSpace.norm_eq] using h

/-- Cauchy–Schwarz for the quadratic form: `|pᵀ M q| ≤ ‖p‖₂ ‖M‖ ‖q‖₂`. -/
private theorem abs_dotProduct_mulVec_le (M : Matrix ι ι ℝ) (p q : ι → ℝ) :
    |p ⬝ᵥ (M *ᵥ q)| ≤
      Real.sqrt (∑ i, p i ^ 2) * (‖M‖ * Real.sqrt (∑ i, q i ^ 2)) := by
  calc |p ⬝ᵥ (M *ᵥ q)| ≤ ∑ i, |p i| * |(M *ᵥ q) i| := by
        unfold dotProduct
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ Real.sqrt (∑ i, |p i| ^ 2) * Real.sqrt (∑ i, |(M *ᵥ q) i| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (∑ i, p i ^ 2) * Real.sqrt (∑ i, (M *ᵥ q) i ^ 2) := by simp [sq_abs]
    _ ≤ Real.sqrt (∑ i, p i ^ 2) * (‖M‖ * Real.sqrt (∑ i, q i ^ 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_sum_mulVec_le M q) (Real.sqrt_nonneg _)

/-- The derivative bound for `w ↦ E + pᵀ (K + diag w)⁻¹ p` at a point `v` where
`K + diag v` is invertible with inverse of `ℓ² → ℓ²` norm at most `t`: the derivative of order
`a ≥ 1` has norm at most `‖p‖₂² a! t^{a+1}`. -/
private theorem iteratedFDeriv_inv_quad_le (K : Matrix ι ι ℝ) (p : ι → ℝ) (E t : ℝ)
    (ht : 0 ≤ t) (v : ι → ℝ) (hA : IsUnit (K + diagonal v).det)
    (hinv : resOpLe (K + diagonal v)⁻¹ t) (a : ℕ) (ha : 1 ≤ a) :
    ‖iteratedFDeriv ℝ a (fun w => E + p ⬝ᵥ ((K + diagonal w)⁻¹ *ᵥ p)) v‖ ≤
      (∑ i, p i ^ 2) * a.factorial * t ^ (a + 1) := by
  have : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ _
  set A := K + diagonal v with hAdef
  set B := A⁻¹ with hBdef
  have hBn : ‖B‖ ≤ t := l2_norm_le_of_resOpLe B ht hinv
  set S := ∑ i, p i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  set q := B *ᵥ p with hq
  have hqS : Real.sqrt (∑ i, q i ^ 2) ≤ t * Real.sqrt S := by
    calc _ ≤ ‖B‖ * Real.sqrt S := sqrt_sum_mulVec_le B p
      _ ≤ t * Real.sqrt S := mul_le_mul_of_nonneg_right hBn (Real.sqrt_nonneg _)
  -- the linear map `h ↦ -(A⁻¹ diag h)`
  let Xl : (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun h => -(B * diagonal h)
      map_add' := fun h₁ h₂ => by
        rw [show diagonal (h₁ + h₂) = diagonal h₁ + diagonal h₂ from (diagonal_add h₁ h₂).symm,
          Matrix.mul_add, neg_add]
      map_smul' := fun c h => by
        rw [RingHom.id_apply, Matrix.diagonal_smul, Matrix.mul_smul, smul_neg] }
  have hXl : ∀ h, ‖Xl h‖ ≤ ‖B‖ * ‖h‖ := fun h => by
    change ‖-(B * diagonal h)‖ ≤ _
    rw [norm_neg]
    exact (norm_mul_le _ _).trans (by rw [Matrix.l2_opNorm_diagonal])
  let X := Xl.mkContinuous ‖B‖ hXl
  have hX : ‖X‖ ≤ t := (Xl.mkContinuous_norm_le (norm_nonneg _) hXl).trans hBn
  -- the linear form `M ↦ pᵀ M q`
  let Φl : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => p ⬝ᵥ (M *ᵥ q)
      map_add' := fun M₁ M₂ => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M => by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hΦl : ∀ M, ‖Φl M‖ ≤ (Real.sqrt S * Real.sqrt (∑ i, q i ^ 2)) * ‖M‖ := fun M => by
    change |p ⬝ᵥ (M *ᵥ q)| ≤ _
    calc _ ≤ _ := abs_dotProduct_mulVec_le M p q
      _ = _ := by ring
  let Φ := Φl.mkContinuous _ hΦl
  have hΦ : ‖Φ‖ ≤ t * S := by
    refine (Φl.mkContinuous_norm_le (by positivity) hΦl).trans ?_
    calc Real.sqrt S * Real.sqrt (∑ i, q i ^ 2) ≤ Real.sqrt S * (t * Real.sqrt S) :=
          mul_le_mul_of_nonneg_left hqS (Real.sqrt_nonneg _)
      _ = t * S := by
          rw [mul_left_comm, Real.mul_self_sqrt hS0]
  -- `K + diag (v + h) = A (1 - X h)`, hence `(K + diag w)⁻¹ = (1 - X (w - v))⁻¹ A⁻¹`
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hA
  have hfac : ∀ h, K + diagonal (v + h) = A * (1 - X h) := fun h => by
    change _ = A * (1 - -(B * diagonal h))
    rw [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hAB, Matrix.one_mul,
      hAdef, add_assoc, ← show diagonal (v + h) = diagonal v + diagonal h from
        (diagonal_add v h).symm]
  have hf : (fun w => E + p ⬝ᵥ ((K + diagonal w)⁻¹ *ᵥ p)) =
      fun z => (((fun _ => E) + ⇑Φ ∘ ((fun y : Matrix ι ι ℝ => Ring.inverse (1 - y)) ∘ ⇑X) :
        (ι → ℝ) → ℝ)) (z - v) := by
    funext w
    have hw : K + diagonal w = A * (1 - X (w - v)) := by rw [← hfac, add_sub_cancel]
    rw [hw, Matrix.mul_inv_rev, Matrix.nonsing_inv_eq_ringInverse (1 - X (w - v)),
      ← Matrix.mulVec_mulVec]
    rfl
  -- the power series at `v`
  have h1 : HasFPowerSeriesOnBall (fun y : Matrix ι ι ℝ => Ring.inverse (1 - y))
      (formalMultilinearSeries_geometric ℝ (Matrix ι ι ℝ)) (X 0) 1 := by
    rw [map_zero]; exact hasFPowerSeriesOnBall_inverse_one_sub ℝ _
  have h2 := Φ.comp_hasFPowerSeriesOnBall h1.compContinuousLinearMap
  have h3 := ((hasFPowerSeriesOnBall_const (c := E) (e := (0 : ι → ℝ))).mono h2.r_pos
    le_top).add h2
  have h4 := h3.comp_sub v
  rw [zero_add] at h4
  set Q := (constFormalMultilinearSeries ℝ (ι → ℝ) E + Φ.compFormalMultilinearSeries
    ((formalMultilinearSeries_geometric ℝ (Matrix ι ι ℝ)).compContinuousLinearMap X)) a with hQdef
  have hQ : ‖Q‖ ≤ S * t ^ (a + 1) := by
    have ha0 : a ≠ 0 := by omega
    rw [hQdef, FormalMultilinearSeries.add_apply, constFormalMultilinearSeries_apply_of_ne_zero ha0,
      zero_add, ContinuousLinearMap.compFormalMultilinearSeries_apply]
    change ‖Φ.compContinuousMultilinearMap
      ((formalMultilinearSeries_geometric ℝ (Matrix ι ι ℝ) a).compContinuousLinearMap
        fun _ => X)‖ ≤ _
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hg : ‖(formalMultilinearSeries_geometric ℝ (Matrix ι ι ℝ) a).compContinuousLinearMap
        fun _ => X‖ ≤ t ^ a := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc _ ≤ 1 * ‖X‖ ^ a := by
            gcongr
            exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos (by omega)
        _ ≤ t ^ a := by rw [one_mul]; gcongr
    calc _ ≤ (t * S) * t ^ a := by gcongr
      _ = S * t ^ (a + 1) := by ring
  rw [hf]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [h4.iteratedFDeriv_eq_sum_of_completeSpace]
  calc ‖∑ σ : Equiv.Perm (Fin a), Q (fun i => m (σ i))‖
      ≤ ∑ σ : Equiv.Perm (Fin a), ‖Q‖ * ∏ i, ‖m i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        refine (Q.le_opNorm _).trans (le_of_eq ?_)
        congr 1
        exact Equiv.prod_comp σ (fun i => ‖m i‖)
    _ = a.factorial * ‖Q‖ * ∏ i, ‖m i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]
    _ ≤ a.factorial * (S * t ^ (a + 1)) * ∏ i, ‖m i‖ := by gcongr
    _ = S * a.factorial * t ^ (a + 1) * ∏ i, ‖m i‖ := by ring

end Inverse

/-- Lattice adjacency on `ℤ²` is symmetric. -/
private theorem planeAdj_comm (x y : Plane) : planeAdj x y ↔ planeAdj y x := by
  unfold planeAdj; omega

/-- A point of `ℤ²` has at most four lattice neighbours in a finite set `S`. -/
private theorem card_adj_le_four (S : Finset Plane) (x : Plane) :
    (Finset.univ.filter fun y : S => planeAdj x (y : Plane)).card ≤ 4 := by
  calc _ ≤ (({x + (1, 0), x + (-1, 0), x + (0, 1), x + (0, -1)} : Finset Plane)).card := by
        apply Finset.card_le_card_of_injOn (fun y : S => (y : Plane))
        · intro y hy
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
          unfold planeAdj at hy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
          omega
        · intro a _ b _ h; exact Subtype.ext h
    _ ≤ 4 := Finset.card_le_four

/-- The root column has at most four entries `1` and the others `0`: `‖p‖₂² ≤ 4`. -/
private theorem sum_rootCol_sq_le (L : ℕ) : ∑ x, rootCol L x ^ 2 ≤ 4 := by
  have h1 : ∀ x, rootCol L x ^ 2 = if planeAdj (0 : Plane) (x : Plane) then 1 else 0 :=
    fun x => by
      simp only [rootCol, planeAdj_comm (x : Plane) 0]; split_ifs <;> norm_num
  simp_rw [h1]
  rw [Finset.sum_boole]
  exact_mod_cast card_adj_le_four (punctSet L) 0

/-- The derivatives of the calibrated root used in §39.1.1: where `A` is invertible
with `‖A⁻¹‖ ≤ t`, the derivative of order `a ≥ 1` of `v ↦ c(v)` has norm at most
`4 a! t^{a+1}`. -/
theorem calRoot_deriv (L : ℕ) (E t : ℝ) (ht : 0 ≤ t) (v : punctSet L → ℝ)
    (hA : IsUnit (cellMat L v E).det) (hinv : resOpLe (cellMat L v E)⁻¹ t) (a : ℕ) (ha : 1 ≤ a) :
    ‖iteratedFDeriv ℝ a (fun v' => calRoot L v' E) v‖ ≤ 4 * a.factorial * t ^ (a + 1) := by
  have hK : ∀ w, cellMat L w E = cellAdj (punctSet L) - E • 1 + diagonal w := fun w =>
    add_sub_right_comm _ _ _
  have hfun : (fun v' => calRoot L v' E) = fun w =>
      E + rootCol L ⬝ᵥ ((cellAdj (punctSet L) - E • 1 + diagonal w)⁻¹ *ᵥ rootCol L) := by
    funext w; rw [calRoot, hK]
  rw [hK] at hA hinv
  rw [hfun]
  refine (iteratedFDeriv_inv_quad_le _ (rootCol L) E t ht v hA hinv a ha).trans ?_
  gcongr
  exact sum_rootCol_sq_le L

end Anderson2D.Sampling
