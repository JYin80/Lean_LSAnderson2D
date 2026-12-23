module

public import Anderson2D.Sampling.Density
public import Anderson2D.Boundary.GaussLayer
public import Anderson2D.Boundary.Elementary
public import Anderson2D.Boundary.Layer
public import Anderson2D.Transmission.Resonant.Cell
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Probability.Moments.Variance

/-!
# Insertion at a marked site: the square and the upper bound, §39.2.1–§39.2.3

The clipped square `𝒟` with its centre, its adjacency and the coupling `N_b` to the exterior
layer, the local system after elimination of the exterior and its solution, the potential on
`𝒟` built from a cell, domination on `𝒟`, the layer estimate (39.6) and the upper bound (39.7).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- The clipped square of radius `10L` with its centre (`none`). -/
abbrev SqIdx (L : ℕ) := Option (punctSet L)

/-- The lattice point of a site of the clipped square. -/
def sqPlane (L : ℕ) : SqIdx L → Plane
  | none => 0
  | some x => x

/-- Nearest-neighbour adjacency on the clipped square. -/
def sqAdj (L : ℕ) : Matrix (SqIdx L) (SqIdx L) ℝ :=
  fun i j => if planeAdj (sqPlane L i) (sqPlane L j) then 1 else 0

/-- `N_b`: adjacency from the exterior layer to the clipped square. -/
def sqCoupling (L : ℕ) : Matrix (SqIdx L) (LayerIdx (80 * L - 12)) ℝ :=
  fun i q => i.elim 0 fun x => layerCoupling L x q

/-- The local matrix on `𝒟 ⊕ ℬ` after elimination of the exterior: `H_𝒟 - E - iD` on `𝒟`,
`T + diag(β)` on `ℬ`. -/
def localMat (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) :
    Matrix (SqIdx L ⊕ LayerIdx (80 * L - 12)) (SqIdx L ⊕ LayerIdx (80 * L - 12)) ℂ :=
  Matrix.fromBlocks
    ((sqAdj L).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal fun i => ((x i - E : ℝ) : ℂ) - Complex.I * D i)
    ((sqCoupling L).map fun t : ℝ => (t : ℂ)) ((sqCoupling L)ᵀ.map fun t : ℝ => (t : ℂ))
    (T + Matrix.diagonal fun q => ((β q : ℝ) : ℂ))

/-- The local solution with source `k` on `ℬ`. -/
def localSol (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k : LayerIdx (80 * L - 12) → ℂ) :
    SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ :=
  (localMat L x E D T β)⁻¹ *ᵥ Sum.elim 0 k

/-- The potential on `𝒟` (radius `80 L_c`) from the cell at its centre and street values. -/
def sqPot (Lc : ℕ) (y : CellCoord Lc) (g : SqIdx (8 * Lc) → ℝ) : SqIdx (8 * Lc) → ℝ := by
  classical
  exact fun i => if h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i then
    y h.choose else g i

/-- Domination on `𝒟`: the law is at most a measure of mass `K` under which the potential is a
Gaussian product plus an independent root translation. -/
def SqDominated (L : ℕ) (μ : Measure (SqIdx L → ℝ)) (M K : ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν Set.univ ≤ ENNReal.ofReal K ∧
    μ ≤ ((Measure.pi fun _ : SqIdx L => gaussianReal 0 (Real.toNNReal M⁻¹)).prod ν).map
      fun p => p.1 + Pi.single none p.2

/-- The layer of `𝒟` has at most `M^{1/4}` singles for large `M` (§39.2.2). -/
theorem insert_layer_size :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → 1 ≤ 80 * (8 * cellSide M) - 12 ∧
      ((80 * (8 * cellSide M) - 12 : ℕ) : ℝ) ≤ M ^ (1 / 4 : ℝ) := by
  refine ⟨(1280 : ℝ) ^ 20, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_trans (one_le_pow₀ (by norm_num)) hM
  have hM0 : 0 < M := by linarith
  set y := M ^ (1 / 5 : ℝ)
  have hy : 1 ≤ y := Real.one_le_rpow hM1 (by norm_num)
  have hn : 1 ≤ cellSide M := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith)))
  refine ⟨by omega, ?_⟩
  have h1 : ((80 * (8 * cellSide M) - 12 : ℕ) : ℝ) ≤ 640 * (cellSide M : ℝ) := by
    have : 80 * (8 * cellSide M) - 12 ≤ 640 * cellSide M := by omega
    exact_mod_cast this
  have h2 : (cellSide M : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : (1280 : ℝ) ≤ M ^ (1 / 20 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hM (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have he : ((1280 : ℝ) ^ 20) ^ (1 / 20 : ℝ) = 1280 := by
      rw [show (1 / 20 : ℝ) = ((20 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rwa [he] at h
  have h4 : M ^ (1 / 4 : ℝ) = y * M ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hM0]; norm_num
  rw [h4]
  nlinarith

/-- (39.6): (38.18) on the layer of `𝒟`. -/
theorem insert_layer :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ A B₀ : ℝ, 0 < A → 3 * A + 30 < B₀ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ∀ (fr : LayerFrame) (T : Matrix (LayerIdx (80 * (8 * cellSide M) - 12))
        (LayerIdx (80 * (8 * cellSide M) - 12)) ℂ), Tᵀ = T → IsPassive T →
      ∀ k : LayerIdx (80 * (8 * cellSide M) - 12) → ℂ,
        ENNReal.ofReal c₃ * ∫⁻ β in layerCoord fr ⁻¹' layerCubes M B₀,
            ENNReal.ofReal (gaussWeight T fr k β) ∂gaussLayer (80 * (8 * cellSide M) - 12) M ≤
          ∫⁻ β in layerCoord fr ⁻¹' layerCubes M B₀ ∩
              {β | IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ∧
                resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
                  layerProj fr) (M ^ (5 * B₀ + 1))},
            ENNReal.ofReal (gaussWeight T fr k β) ∂gaussLayer (80 * (8 * cellSide M) - 12) M := by
  obtain ⟨c₃, hc₃, h⟩ := gauss_layer
  refine ⟨c₃, hc₃, fun A B₀ hA hB => ?_⟩
  obtain ⟨M₀, hM₀⟩ := h A B₀ hA hB
  obtain ⟨M₁, hM₁⟩ := insert_layer_size
  refine ⟨max M₀ M₁, fun M hM fr T hT hP k => ?_⟩
  obtain ⟨h1, h2⟩ := hM₁ M (le_of_max_le_right hM)
  exact hM₀ M (le_of_max_le_left hM) _ h1 h2 fr T hT hP k

/-! ### The upper bound (39.7) [eq:SI3], §39.2.3 [step:SI3] -/

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem insertUpper_isUnit {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := h v
  rw [hAv, dotProduct_zero, Complex.zero_im, neg_zero] at h1
  have hnn : 0 ≤ vecSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : vecSq v = 0 := le_antisymm (by nlinarith) hnn
  apply hv
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i (Finset.mem_univ _)
  simpa using this

omit [Fintype ι] in
private theorem insertUpper_diag_update (A : Matrix ι ι ℂ) (j : ι) (t : ℂ) :
    A + Matrix.diagonal (Pi.single j t) = A.updateRow j (A j + t • Pi.single j 1) := by
  ext i k
  by_cases hi : i = j
  · subst hi
    by_cases hk : k = i
    · subst hk; simp
    · simp [Matrix.diagonal_apply_ne _ (Ne.symm hk), hk]
  · simp [hi, Matrix.diagonal_apply]

/-- The diagonal entry of the inverse after a diagonal rank-one shift. -/
private theorem insertUpper_inv_entry (A : Matrix ι ι ℂ) (j : ι) (t : ℂ) :
    (A + Matrix.diagonal (Pi.single j t))⁻¹ j j =
      A.adjugate j j / (A.det + t * A.adjugate j j) := by
  rw [insertUpper_diag_update, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
    Matrix.det_updateRow_smul, Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem,
    div_eq_inv_mul]

private theorem insertUpper_im_inv_le (A : Matrix ι ι ℂ) (j : ι) :
    ∃ a η : ℝ, ∀ t : ℝ, ((A + Matrix.diagonal (Pi.single j (t : ℂ)))⁻¹ j j).im ≤
      |η| / ((t - a) ^ 2 + η ^ 2) := by
  by_cases hα : A.adjugate j j = 0
  · refine ⟨0, 0, fun t => ?_⟩
    rw [insertUpper_inv_entry, hα]
    simp
  · set c : ℂ := -(A.det / A.adjugate j j)
    refine ⟨c.re, c.im, fun t => ?_⟩
    have he : A.adjugate j j / (A.det + (t : ℂ) * A.adjugate j j) = ((t : ℂ) - c)⁻¹ := by
      simp only [c]
      field_simp
      ring
    rw [insertUpper_inv_entry, he, Complex.inv_im]
    have hn : Complex.normSq ((t : ℂ) - c) = (t - c.re) ^ 2 + c.im ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [hn]
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
    exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)

/-- Cauchy–Schwarz for a complex bilinear sum. -/
private theorem insertUpper_cs {κ : Type*} [Fintype κ] (a b : κ → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖) (fun j => ‖b j‖)
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- The squared norm of a real matrix applied to a complex vector splits into real and
imaginary parts. -/
private theorem insertUpper_real_split {α κ : Type*} [Fintype α] [Fintype κ]
    (S : Matrix α κ ℝ) (c : κ → ℂ) :
    ∑ x, ‖((S.map fun t : ℝ => (t : ℂ)) *ᵥ c) x‖ ^ 2 =
      (∑ x, (S *ᵥ fun j => (c j).re) x ^ 2) + ∑ x, (S *ᵥ fun j => (c j).im) x ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : ((S.map fun t : ℝ => (t : ℂ)) *ᵥ c) x =
      (((S *ᵥ fun j => (c j).re) x : ℝ) : ℂ) + (((S *ᵥ fun j => (c j).im) x : ℝ) : ℂ) * I := by
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (c j)]
    ring
  rw [he, Complex.sq_norm, Complex.normSq_add_mul_I]

private theorem insertUpper_vec_split {κ : Type*} [Fintype κ] (c : κ → ℂ) :
    ∑ j, ‖c j‖ ^ 2 = (∑ j, (c j).re ^ 2) + ∑ j, (c j).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The bounds of `N_b` on the retained coordinates, for complex vectors. -/
private theorem insertUpper_ret_bounds (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame)
    (c : RetIdx (80 * L - 12) → ℂ) :
    ∑ j, ‖c j‖ ^ 2 ≤ ∑ x, ‖(((retCoupling L fr).map fun t : ℝ => (t : ℂ)) *ᵥ c) x‖ ^ 2 ∧
      ∑ x, ‖(((retCoupling L fr).map fun t : ℝ => (t : ℂ)) *ᵥ c) x‖ ^ 2 ≤
        3 * ∑ j, ‖c j‖ ^ 2 := by
  have hR := (retCoupling_spec L hL fr).2
  rw [insertUpper_real_split, insertUpper_vec_split]
  have l1 := hR.lower fun j => (c j).re
  have l2 := hR.lower fun j => (c j).im
  have u1 := hR.upper fun j => (c j).re
  have u2 := hR.upper fun j => (c j).im
  constructor <;> linarith

/-- The retained columns of the adapted basis of §38.1.1 (singles and `r₁, r₂` per corner), as
a complex matrix. -/
def insertUpper_retBasis (fr : LayerFrame) (m : ℕ) : Matrix (LayerIdx m) (RetIdx m) ℂ :=
  Matrix.of fun p c => ((layerBasis fr p (Sum.inl c) : ℝ) : ℂ)

/-- `Bᵀ B = 1` for the retained columns of the adapted basis. -/
private theorem insertUpper_basis_gram (fr : LayerFrame) {m : ℕ} :
    (insertUpper_retBasis fr m)ᵀ * insertUpper_retBasis fr m = 1 := by
  have h := (layerBasis_orthogonal (m := m) fr).1
  ext c c'
  have hc := congrFun (congrFun h (Sum.inl c)) (Sum.inl c')
  simp only [insertUpper_retBasis, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply] at hc ⊢
  rw [← Complex.ofReal_inj] at hc
  push_cast at hc
  rw [hc]
  by_cases hcc : c = c' <;> simp [hcc]

/-- `Π = B Bᵀ`. -/
private theorem insertUpper_proj_eq (fr : LayerFrame) {m : ℕ} :
    layerProj (m := m) fr = insertUpper_retBasis fr m * (insertUpper_retBasis fr m)ᵀ := by
  ext p q
  simp [layerProj, insertUpper_retBasis, Matrix.mul_apply]

/-- `N_b = N_b Π`: the coupling factors through the retained coordinates. -/
private theorem insertUpper_coupling_eq (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame) (x : punctSet L)
    (q : LayerIdx (80 * L - 12)) :
    layerCoupling L x q =
      ∑ c, retCoupling L fr x c * layerBasis (m := 80 * L - 12) fr q (Sum.inl c) := by
  have hk := congrFun (retCoupling_spec L hL fr).1 x
  have hB := congrFun (congrFun (layerBasis_orthogonal (m := 80 * L - 12) fr).2 q)
  have h1 : layerCoupling L x q = ∑ p, layerCoupling L x p *
      ∑ c : RetIdx (80 * L - 12) ⊕ Fin 4,
        layerBasis (m := 80 * L - 12) fr p c * layerBasis (m := 80 * L - 12) fr q c := by
    rw [Finset.sum_eq_single q]
    · have := hB q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
      rw [this, mul_one]
    · intro p _ hp
      have := hB p
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne (Ne.symm hp)]
        at this
      have h0 : ∑ c : RetIdx (80 * L - 12) ⊕ Fin 4, layerBasis (m := 80 * L - 12) fr p c *
          layerBasis (m := 80 * L - 12) fr q c = 0 := by
        rw [← this]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [h0, mul_zero]
    · simp
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  have h2 : ∑ ν : Fin 4, ∑ p, layerCoupling L x p * (layerBasis (m := 80 * L - 12) fr p
      (Sum.inr ν) * layerBasis (m := 80 * L - 12) fr q (Sum.inr ν)) = 0 := by
    refine Finset.sum_eq_zero fun ν _ => ?_
    have := congrFun hk ν
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at this
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [retCoupling, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring


/-- `∫ |η| / ((t - a)² + η²) dt ≤ π`. -/
private theorem insertUpper_lorentz (a η : ℝ) :
    ∫⁻ t, ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2)) ≤ ENNReal.ofReal Real.pi := by
  by_cases hη : η = 0
  · simp [hη]
  have hγ : Real.toNNReal |η| ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le, abs_pos]; exact hη
  have he : ∀ t, ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2)) =
      ENNReal.ofReal Real.pi * cauchyPDF a (Real.toNNReal |η|) t := fun t => by
    rw [cauchyPDF_def, ← ENNReal.ofReal_mul Real.pi_pos.le, cauchyPDFReal]
    congr 1
    rw [Real.coe_toNNReal _ (abs_nonneg η), sq_abs]
    field_simp
  simp_rw [he]
  rw [lintegral_const_mul _ (measurable_cauchyPDF _ _), lintegral_cauchyPDF_eq_one _ hγ, mul_one]

private theorem insertUpper_pdf_le (M : ℝ) (hM : 1 ≤ M) (t : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal M⁻¹) t ≤ Real.sqrt M / 2 ∧
      t ^ 2 * gaussianPDFReal 0 (Real.toNNReal M⁻¹) t ≤ 1 / Real.sqrt M := by
  have hM0 : 0 < M := by linarith
  have hv : ((Real.toNNReal M⁻¹ : ℝ≥0) : ℝ) = M⁻¹ := Real.coe_toNNReal _ (by positivity)
  simp only [gaussianPDFReal, hv, sub_zero]
  have hsq : Real.sqrt (2 * Real.pi * M⁻¹) = Real.sqrt (2 * Real.pi) / Real.sqrt M := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, div_eq_mul_inv]
  have hpi : 2 ≤ Real.sqrt (2 * Real.pi) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    calc (2 : ℝ) = Real.sqrt 4 := h4.symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have hinv : (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ ≤ Real.sqrt M / 2 := by
    rw [hsq, inv_div]
    exact div_le_div_of_nonneg_left hsM.le (by norm_num) hpi
  have he : Real.exp (-t ^ 2 / (2 * M⁻¹)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ t ^ 2 / (2 * M⁻¹) := by positivity
    rw [neg_div]; linarith)
  have hinv0 : 0 ≤ (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · calc (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ * Real.exp (-t ^ 2 / (2 * M⁻¹))
        ≤ (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ * 1 := mul_le_mul_of_nonneg_left he hinv0
      _ ≤ Real.sqrt M / 2 := by rw [mul_one]; exact hinv
  · have hu : t ^ 2 * Real.exp (-t ^ 2 / (2 * M⁻¹)) ≤ 2 / M := by
      have hexp' : Real.exp (-t ^ 2 / (2 * M⁻¹)) * (t ^ 2 / (2 * M⁻¹) + 1) ≤ 1 := by
        rw [neg_div, Real.exp_neg]
        rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
        exact Real.add_one_le_exp _
      set e := Real.exp (-t ^ 2 / (2 * M⁻¹))
      set u := t ^ 2 / (2 * M⁻¹)
      have hu0 : 0 ≤ u := by positivity
      have hexp : e * (u + 1) ≤ 1 := hexp'
      have ht : t ^ 2 = 2 / M * u := by
        simp only [u]; field_simp
      rw [ht]
      have hE0 : 0 ≤ e := (Real.exp_pos _).le
      have h2M : 0 < 2 / M := by positivity
      have h3 : e * u ≤ 1 := by nlinarith
      calc 2 / M * u * e
          = 2 / M * (e * u) := by ring
        _ ≤ 2 / M * 1 := mul_le_mul_of_nonneg_left h3 h2M.le
        _ = 2 / M := mul_one _
    calc t ^ 2 * ((Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ * Real.exp (-t ^ 2 / (2 * M⁻¹)))
        = (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ * (t ^ 2 * Real.exp (-t ^ 2 / (2 * M⁻¹))) := by ring
      _ ≤ Real.sqrt M / 2 * (2 / M) :=
          mul_le_mul hinv hu (by positivity) (by positivity)
      _ = 1 / Real.sqrt M := by
          have : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM0.le).symm
          field_simp
          linarith

/-- The Lorentzian against the Gaussian density: `≤ π ‖φ_M‖_∞ ≤ 2 √M`. -/
private theorem insertUpper_lorentz_gauss (M : ℝ) (hM : 1 ≤ M) (a η : ℝ) :
    ∫⁻ t, ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2)) ∂gaussianReal 0 (Real.toNNReal M⁻¹) ≤
      ENNReal.ofReal (2 * Real.sqrt M) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  rw [gaussianReal_of_var_ne_zero _ hv]
  refine (lintegral_withDensity_le_lintegral_mul _ (measurable_gaussianPDF _ _) _).trans ?_
  calc ∫⁻ t, (gaussianPDF 0 (Real.toNNReal M⁻¹) *
          fun t => ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2))) t
      ≤ ∫⁻ t, ENNReal.ofReal (Real.sqrt M / 2) * ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2)) :=
        lintegral_mono fun t => by
          simp only [Pi.mul_apply, gaussianPDF]
          gcongr
          exact (insertUpper_pdf_le M hM t).1
    _ = ENNReal.ofReal (Real.sqrt M / 2) *
          ∫⁻ t, ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt M / 2) * ENNReal.ofReal Real.pi := by
        gcongr; exact insertUpper_lorentz a η
    _ ≤ ENNReal.ofReal (2 * Real.sqrt M) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := Real.pi_le_four
        have : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
        nlinarith

/-- The Lorentzian against `t² φ_M`: `≤ π ‖t² φ_M‖_∞ ≤ 4/√M`. -/
private theorem insertUpper_lorentz_gauss_sq (M : ℝ) (hM : 1 ≤ M) (a η : ℝ) :
    ∫⁻ t, ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2))
        ∂gaussianReal 0 (Real.toNNReal M⁻¹) ≤ ENNReal.ofReal (4 / Real.sqrt M) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  rw [gaussianReal_of_var_ne_zero _ hv]
  refine (lintegral_withDensity_le_lintegral_mul _ (measurable_gaussianPDF _ _) _).trans ?_
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
  calc ∫⁻ t, (gaussianPDF 0 (Real.toNNReal M⁻¹) *
          fun t => ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2))) t
      ≤ ∫⁻ t, ENNReal.ofReal (1 / Real.sqrt M) *
          ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2)) :=
        lintegral_mono fun t => by
          simp only [Pi.mul_apply, gaussianPDF, ← mul_assoc]
          gcongr
          rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_comm]
          exact ENNReal.ofReal_le_ofReal (insertUpper_pdf_le M hM t).2
    _ = ENNReal.ofReal (1 / Real.sqrt M) *
          ∫⁻ t, ENNReal.ofReal (|η| / ((t - a) ^ 2 + η ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / Real.sqrt M) * ENNReal.ofReal Real.pi := by
        gcongr; exact insertUpper_lorentz a η
    _ ≤ ENNReal.ofReal (4 / Real.sqrt M) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right Real.pi_le_four hs.le

/-- `E x² = 1/M` under `N(0, 1/M)`. -/
private theorem insertUpper_second_moment (M : ℝ) (hM : 1 ≤ M) :
    ∫⁻ t, ENNReal.ofReal (t ^ 2) ∂gaussianReal 0 (Real.toNNReal M⁻¹) = ENNReal.ofReal M⁻¹ := by
  have h1 := evariance_eq_lintegral_ofReal id (gaussianReal 0 (Real.toNNReal M⁻¹))
  have h2 := ofReal_variance (memLp_id_gaussianReal (μ := 0) (v := Real.toNNReal M⁻¹) 2)
  have hM0 : 0 ≤ M⁻¹ := inv_nonneg.mpr (by linarith)
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ hM0] at h2
  rw [h2, h1]
  simp [integral_id_gaussianReal]

/-- Integrating one coordinate of a product of probability measures first. -/
private theorem insertUpper_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) (b : ι) :
    ∫⁻ x, f x ∂Measure.pi μ = ∫⁻ x, ∫⁻ t, f (Function.update x b t) ∂μ b ∂Measure.pi μ := by
  have hF : Measurable fun x : ι → ℝ => ∫⁻ t, f (Function.update x b t) ∂μ b := by
    have := hf.lmarginal (μ := μ) (s := {b})
    rwa [lmarginal_singleton] at this
  rw [lintegral_eq_lmarginal_univ 0, lintegral_eq_lmarginal_univ 0,
    lmarginal_erase' _ hf (Finset.mem_univ b), lmarginal_erase' _ hF (Finset.mem_univ b)]
  congr 1
  funext x
  simp only [Function.update_idem, lintegral_const, measure_univ,
    mul_one]

end Generic

private theorem insertUpper_adj_symm (L : ℕ) : (sqAdj L)ᵀ = sqAdj L := by
  ext i j
  simp only [Matrix.transpose_apply, sqAdj, planeAdj]
  congr 1
  apply propext
  omega

private theorem insertUpper_split (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) :
    localMat L x E D T β =
      (Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E) (sqCoupling L)
        (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.fromBlocks (Matrix.diagonal fun i => -(Complex.I * D i)) 0 0 T := by
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · by_cases h : p = q
    · subst h; simp [localMat]; ring
    · simp [localMat, Matrix.diagonal_apply_ne _ h]
  · simp [localMat]
  · simp [localMat]
  · by_cases h : p = q
    · subst h; simp [localMat]; ring
    · simp [localMat, Matrix.diagonal_apply_ne _ h]

private theorem insertUpper_herm (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ)
    (β : LayerIdx (80 * L - 12) → ℝ) :
    ((Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E) (sqCoupling L)
        (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ))).IsHermitian := by
  have hA := insertUpper_adj_symm L
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · have := congrFun (congrFun hA p) q
    simp only [Matrix.transpose_apply] at this
    by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, this, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- `Im ⟨ψ, 𝒦⁻¹ψ⟩ = -Σ D |ψ_𝒟|² + Im ⟨ψ_ℬ, T ψ_ℬ⟩`. -/
private theorem insertUpper_quad (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (ψ : SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ) :
    (star ψ ⬝ᵥ (localMat L x E D T β *ᵥ ψ)).im =
      -(∑ a, D a * ‖ψ (Sum.inl a)‖ ^ 2) +
        (star (ψ ∘ Sum.inr) ⬝ᵥ (T *ᵥ (ψ ∘ Sum.inr))).im := by
  have h0 : (star ψ ⬝ᵥ (((Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E)
      (sqCoupling L) (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ))) *ᵥ ψ)).im =
      0 := (insertUpper_herm L x E β).im_star_dotProduct_mulVec_self ψ
  rw [insertUpper_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im, h0, zero_add]
  rw [Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    add_zero, zero_add, Pi.star_apply, Function.comp_apply, Complex.add_im, Complex.im_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_diagonal, Complex.star_def, mul_comm, mul_assoc, Function.comp_apply,
    Complex.mul_conj']
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Absorption of the local matrix: `-Im 𝒦⁻¹ ⪰ δ`. -/
private theorem insertUpper_absorb (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) {δ : ℝ} (hT : AbsorbsOn T 1 δ) (hD : ∀ a, δ ≤ D a)
    (ψ : SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ) :
    δ * vecSq ψ ≤ -(star ψ ⬝ᵥ (localMat L x E D T β *ᵥ ψ)).im := by
  rw [insertUpper_quad]
  have h1 := hT (ψ ∘ Sum.inr)
  rw [Matrix.one_mulVec] at h1
  have h2 : δ * ∑ a, ‖ψ (Sum.inl a)‖ ^ 2 ≤ ∑ a, D a * ‖ψ (Sum.inl a)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hD a) (sq_nonneg _)
  have h3 : vecSq ψ = (∑ a, ‖ψ (Sum.inl a)‖ ^ 2) + vecSq (ψ ∘ Sum.inr) := by
    simp only [vecSq, Fintype.sum_sum_type, Function.comp_apply]
  rw [h3]
  linarith

/-- `Im 𝒦_bb ≥ Σ_a D_a |𝒦_ab|²`. -/
private theorem insertUpper_im_diag (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (hU : IsUnit (localMat L x E D T β).det)
    (hT : ∀ v, 0 ≤ -(star v ⬝ᵥ (T *ᵥ v)).im) (b : SqIdx L) :
    ∑ a, D a * ‖(localMat L x E D T β)⁻¹ (Sum.inl a) (Sum.inl b)‖ ^ 2 ≤
      ((localMat L x E D T β)⁻¹ (Sum.inl b) (Sum.inl b)).im := by
  set G := (localMat L x E D T β)⁻¹
  set ψ : SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ := fun j => G j (Sum.inl b)
  have hMψ : localMat L x E D T β *ᵥ ψ = Pi.single (Sum.inl b) 1 := by
    funext i
    have := congrFun (congrFun (Matrix.mul_nonsing_inv _ hU) i) (Sum.inl b)
    rw [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, ψ, G, this, Matrix.one_apply, Pi.single_apply]
  have hq := insertUpper_quad L x E D T β ψ
  rw [hMψ] at hq
  have he : star ψ ⬝ᵥ (Pi.single (Sum.inl b) 1 : SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ) =
      star (G (Sum.inl b) (Sum.inl b)) := by
    rw [dotProduct_single, mul_one]; rfl
  rw [he, Complex.star_def, Complex.conj_im] at hq
  have := hT (ψ ∘ Sum.inr)
  simp only [ψ] at hq ⊢
  linarith

private theorem insertUpper_sqPlane_inj (L : ℕ) : Function.Injective (sqPlane L) := by
  have hne : ∀ y : punctSet L, (y : Plane) ≠ 0 := fun y h => by
    have := y.property; rw [h] at this; simp [punctSet] at this
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd h.symm (hne b)
  · exact absurd h (hne a)
  · exact congrArg some (Subtype.ext h)

private theorem insertUpper_planeAdj_comm (p q : Plane) : planeAdj p q ↔ planeAdj q p := by
  unfold planeAdj; omega

/-- A site has at most four neighbours in the clipped square. -/
private theorem insertUpper_nbr_card (L : ℕ) (p : Plane) :
    (Finset.univ.filter fun a : SqIdx L => planeAdj (sqPlane L a) p).card ≤ 4 := by
  have h1 := Finset.card_le_card_of_injOn (sqPlane L)
    (t := {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)})
    (s := Finset.univ.filter fun a : SqIdx L => planeAdj (sqPlane L a) p)
    (fun a ha => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      unfold planeAdj at ha
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.ext_iff]
      omega)
    ((insertUpper_sqPlane_inj L).injOn)
  refine h1.trans ?_
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1).trans ?_
  simp

/-- `‖vᵀ Adj‖² ≤ 16 ‖v‖²` on the clipped square. -/
private theorem insertUpper_adj_bound (L : ℕ) (v : SqIdx L → ℂ) :
    ∑ a, ‖∑ b, v b * ((sqAdj L b a : ℝ) : ℂ)‖ ^ 2 ≤ 16 * ∑ b, ‖v b‖ ^ 2 := by
  have hS : ∀ a b, sqAdj L b a = if planeAdj (sqPlane L b) (sqPlane L a) then 1 else 0 :=
    fun _ _ => rfl
  have hS0 : ∀ a b, 0 ≤ sqAdj L b a := fun a b => by rw [hS]; split_ifs <;> norm_num
  have hS2 : ∀ a b, sqAdj L b a * sqAdj L b a = sqAdj L b a := fun a b => by
    rw [hS]; split_ifs <;> norm_num
  have hrow : ∀ a, ∑ b, sqAdj L b a ≤ 4 := fun a => by
    simp only [hS, Finset.sum_boole]
    exact_mod_cast insertUpper_nbr_card L (sqPlane L a)
  have hcol : ∀ b, ∑ a, sqAdj L b a ≤ 4 := fun b => by
    simp only [hS, Finset.sum_boole]
    have := insertUpper_nbr_card L (sqPlane L b)
    simp only [insertUpper_planeAdj_comm (sqPlane L b)]
    exact_mod_cast this
  have hpt : ∀ a, ‖∑ b, v b * ((sqAdj L b a : ℝ) : ℂ)‖ ^ 2 ≤
      4 * ∑ b, sqAdj L b a * ‖v b‖ ^ 2 := fun a => by
    have h1 : ‖∑ b, v b * ((sqAdj L b a : ℝ) : ℂ)‖ ≤ ∑ b, sqAdj L b a * (sqAdj L b a * ‖v b‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS0 a b), ← mul_assoc, hS2, mul_comm]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => sqAdj L b a)
      (fun b => sqAdj L b a * ‖v b‖)
    have h3 : ∑ b, (sqAdj L b a * ‖v b‖) ^ 2 = ∑ b, sqAdj L b a * ‖v b‖ ^ 2 :=
      Finset.sum_congr rfl fun b _ => by rw [mul_pow, sq (sqAdj L b a), hS2]
    have h4 : ∑ b, sqAdj L b a ^ 2 = ∑ b, sqAdj L b a :=
      Finset.sum_congr rfl fun b _ => by rw [sq, hS2]
    rw [h3, h4] at h2
    calc ‖∑ b, v b * ((sqAdj L b a : ℝ) : ℂ)‖ ^ 2
        ≤ (∑ b, sqAdj L b a * (sqAdj L b a * ‖v b‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ b, sqAdj L b a) * ∑ b, sqAdj L b a * ‖v b‖ ^ 2 := h2
      _ ≤ 4 * ∑ b, sqAdj L b a * ‖v b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow a)
            (Finset.sum_nonneg fun b _ => mul_nonneg (hS0 a b) (sq_nonneg _))
  calc ∑ a, ‖∑ b, v b * ((sqAdj L b a : ℝ) : ℂ)‖ ^ 2
      ≤ ∑ a, 4 * ∑ b, sqAdj L b a * ‖v b‖ ^ 2 := Finset.sum_le_sum fun a _ => hpt a
    _ = 4 * ∑ b, (∑ a, sqAdj L b a) * ‖v b‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ 4 * ∑ b, 4 * ‖v b‖ ^ 2 := by
        gcongr with b
        exact hcol b
    _ = 16 * ∑ b, ‖v b‖ ^ 2 := by rw [← Finset.mul_sum]; ring

private theorem insertUpper_retBasis_ct (fr : LayerFrame) (m : ℕ) :
    (insertUpper_retBasis fr m)ᴴ = (insertUpper_retBasis fr m)ᵀ := by
  ext c p; simp [insertUpper_retBasis, Matrix.conjTranspose_apply]

private theorem insertUpper_vecSq_eq {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    ((vecSq v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [vecSq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; ring

/-- `‖B c‖ = ‖c‖` for the retained basis. -/
private theorem insertUpper_vecSq_basis (fr : LayerFrame) (m : ℕ) (c : RetIdx m → ℂ) :
    vecSq (insertUpper_retBasis fr m *ᵥ c) = vecSq c := by
  have hg : (insertUpper_retBasis fr m)ᴴ * insertUpper_retBasis fr m = 1 := by
    rw [insertUpper_retBasis_ct]; exact insertUpper_basis_gram fr
  apply Complex.ofReal_injective
  rw [insertUpper_vecSq_eq, insertUpper_vecSq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]

/-- `⟨v, Π v⟩ = ‖Bᵀ v‖²`. -/
private theorem insertUpper_proj_form (fr : LayerFrame) (m : ℕ) (v : LayerIdx m → ℂ) :
    star v ⬝ᵥ (layerProj fr *ᵥ v) = ((vecSq ((insertUpper_retBasis fr m)ᵀ *ᵥ v) : ℝ) : ℂ) := by
  rw [insertUpper_vecSq_eq, insertUpper_proj_eq, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
    ← insertUpper_retBasis_ct, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
    insertUpper_retBasis_ct]

/-- `T + diag(β) - iΠ` is invertible when `T` absorbs. -/
private theorem insertUpper_unit_layer {m : ℕ} (fr : LayerFrame) (T : Matrix (LayerIdx m)
    (LayerIdx m) ℂ) (β : LayerIdx m → ℝ) {δ : ℝ} (hδ : 0 < δ) (hT : AbsorbsOn T 1 δ) :
    IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) - Complex.I • layerProj fr).det := by
  refine insertUpper_isUnit hδ fun v => ?_
  have h1 := hT v
  rw [Matrix.one_mulVec] at h1
  have h2 : (star v ⬝ᵥ (Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) *ᵥ v)).im = 0 := by
    simp only [Matrix.mulVec_diagonal, dotProduct, Complex.im_sum, Pi.star_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  have h3 := insertUpper_proj_form fr m v
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, h3, Complex.sub_im, Complex.add_im, h2, smul_eq_mul]
  have h4 : (Complex.I * ((vecSq ((insertUpper_retBasis fr m)ᵀ *ᵥ v) : ℝ) : ℂ)).im =
      vecSq ((insertUpper_retBasis fr m)ᵀ *ᵥ v) := by simp
  rw [h4]
  have : 0 ≤ vecSq ((insertUpper_retBasis fr m)ᵀ *ᵥ v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- `N_b w = N_b Π w`, in the retained coordinates. -/
private theorem insertUpper_coupling_vec (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame)
    (w : LayerIdx (80 * L - 12) → ℂ) (x : punctSet L) :
    ∑ q, ((layerCoupling L x q : ℝ) : ℂ) * w q =
      (((retCoupling L fr).map fun t : ℝ => (t : ℂ)) *ᵥ
        ((insertUpper_retBasis fr (80 * L - 12))ᵀ *ᵥ w)) x := by
  simp only [insertUpper_coupling_eq L hL fr x, Complex.ofReal_sum, Complex.ofReal_mul,
    Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, insertUpper_retBasis,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => by ring

/-- `u = (0, z) - 𝒦(N_b z, iz)` restricted to `𝒟`, with `z = Π w`, `(T + diag(β) - iΠ) w = k`. -/
private theorem insertUpper_repr (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame) (x : SqIdx L → ℝ)
    (E : ℝ) (D : SqIdx L → ℝ) (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k w : LayerIdx (80 * L - 12) → ℂ)
    (hU : IsUnit (localMat L x E D T β).det)
    (hw : (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) - Complex.I • layerProj fr) *ᵥ w = k)
    (i : SqIdx L) :
    localSol L x E D T β k (Sum.inl i) =
      -((∑ y : punctSet L, (localMat L x E D T β)⁻¹ (Sum.inl i) (Sum.inl (some y)) *
          (((retCoupling L fr).map fun t : ℝ => (t : ℂ)) *ᵥ
            ((insertUpper_retBasis fr (80 * L - 12))ᵀ *ᵥ w)) y) +
        Complex.I * ∑ q, (localMat L x E D T β)⁻¹ (Sum.inl i) (Sum.inr q) *
          (insertUpper_retBasis fr (80 * L - 12) *ᵥ
            ((insertUpper_retBasis fr (80 * L - 12))ᵀ *ᵥ w)) q) := by
  set 𝓜 := localMat L x E D T β
  set G := 𝓜⁻¹
  set v : SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ := Sum.elim 0 w
  set Nw : SqIdx L → ℂ := ((sqCoupling L).map fun t : ℝ => (t : ℂ)) *ᵥ w
  set Pw : LayerIdx (80 * L - 12) → ℂ := Complex.I • (layerProj fr *ᵥ w)
  have hT : (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))) *ᵥ w = k + Pw := by
    rw [← hw, Matrix.sub_mulVec, Matrix.smul_mulVec]; simp [Pw]
  have hMv : 𝓜 *ᵥ v = Sum.elim Nw (k + Pw) := by
    simp only [𝓜, localMat, v, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_zero, zero_add, hT, Nw]
  have hsrc : (Sum.elim 0 k : SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ) =
      𝓜 *ᵥ v - Sum.elim Nw Pw := by
    rw [hMv]; funext j; rcases j with j | j <;> simp
  have hsol : localSol L x E D T β k = v - G *ᵥ Sum.elim Nw Pw := by
    rw [localSol, hsrc, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU,
      Matrix.one_mulVec]
  have hexp : (G *ᵥ Sum.elim Nw Pw) (Sum.inl i) =
      (∑ a, G (Sum.inl i) (Sum.inl a) * Nw a) + ∑ q, G (Sum.inl i) (Sum.inr q) * Pw q := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hN0 : Nw none = 0 := by simp [Nw, Matrix.mulVec, dotProduct, sqCoupling]
  have hNs : ∀ y : punctSet L, Nw (some y) =
      (((retCoupling L fr).map fun t : ℝ => (t : ℂ)) *ᵥ
        ((insertUpper_retBasis fr (80 * L - 12))ᵀ *ᵥ w)) y := fun y => by
    rw [← insertUpper_coupling_vec L hL fr w y]
    simp [Nw, Matrix.mulVec, dotProduct, sqCoupling]
  have hP : ∀ q, Pw q = Complex.I * (insertUpper_retBasis fr (80 * L - 12) *ᵥ
      ((insertUpper_retBasis fr (80 * L - 12))ᵀ *ᵥ w)) q := fun q => by
    simp only [Pw, Pi.smul_apply, smul_eq_mul, insertUpper_proj_eq, ← Matrix.mulVec_mulVec]
  rw [hsol, Pi.sub_apply, hexp, Fintype.sum_option, hN0]
  simp only [v, Sum.elim_inl, Pi.zero_apply, zero_sub, mul_zero, zero_add, hNs, hP,
    Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The rows of the outer layer `𝒵`: for `i` off `𝒵`, `‖Π 𝒦_{i,ℬ}‖² ≤ (128 + 4 Σ_𝒵 x²) ‖𝒦_{i,𝒟}‖²`,
from `σ_min(N_b) ≥ 1` on `Π`. -/
private theorem insertUpper_rim_rows (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame) (x : SqIdx L → ℝ)
    (E : ℝ) (D : SqIdx L → ℝ) (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (hE : |E| ≤ 4) (hD : ∀ a, 0 ≤ D a ∧ D a ≤ 4)
    (hU : IsUnit (localMat L x E D T β).det) (i : SqIdx L)
    (hi : ∀ y : punctSet L, (y : Plane) ∈ rimSet L → i ≠ some y) :
    vecSq ((insertUpper_retBasis fr (80 * L - 12))ᵀ *ᵥ
        fun q => (localMat L x E D T β)⁻¹ (Sum.inl i) (Sum.inr q)) ≤
      (128 + 4 * ∑ y : punctSet L, if (y : Plane) ∈ rimSet L then x (some y) ^ 2 else 0) *
        ∑ b, ‖(localMat L x E D T β)⁻¹ (Sum.inl i) (Sum.inl b)‖ ^ 2 := by
  set 𝓜 := localMat L x E D T β
  set G := 𝓜⁻¹
  set Q := ∑ y : punctSet L, if (y : Plane) ∈ rimSet L then x (some y) ^ 2 else 0
  set S := ∑ b, ‖G (Sum.inl i) (Sum.inl b)‖ ^ 2
  set g : LayerIdx (80 * L - 12) → ℂ := fun q => G (Sum.inl i) (Sum.inr q)
  set h := (insertUpper_retBasis fr (80 * L - 12))ᵀ *ᵥ g
  set Rc := (retCoupling L fr).map fun t : ℝ => (t : ℂ)
  set d : SqIdx L → ℂ := fun a => ((x a - E : ℝ) : ℂ) - Complex.I * D a
  set A : SqIdx L → ℂ := fun a => ∑ b, G (Sum.inl i) (Sum.inl b) * ((sqAdj L b a : ℝ) : ℂ)
  have hR := (retCoupling_spec L hL fr).2
  have hGM := Matrix.nonsing_inv_mul 𝓜 hU
  have hrow : ∀ y : punctSet L, (Rc *ᵥ h) y = (if i = some y then 1 else 0) -
      (A (some y) + G (Sum.inl i) (Sum.inl (some y)) * d (some y)) := fun y => by
    have h1 := congrFun (congrFun hGM (Sum.inl i)) (Sum.inl (some y))
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h1
    simp only [Sum.inl.injEq] at h1
    have h2 : ∑ b, G (Sum.inl i) (Sum.inl b) * 𝓜 (Sum.inl b) (Sum.inl (some y)) =
        A (some y) + G (Sum.inl i) (Sum.inl (some y)) * d (some y) := by
      simp only [𝓜, localMat, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.map_apply,
        mul_add, Finset.sum_add_distrib, A, d, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq']
      simp
    have h3 : ∑ q, G (Sum.inl i) (Sum.inr q) * 𝓜 (Sum.inr q) (Sum.inl (some y)) =
        (Rc *ᵥ h) y := by
      rw [← insertUpper_coupling_vec L hL fr g y]
      simp only [𝓜, localMat, Matrix.fromBlocks_apply₂₁, Matrix.map_apply,
        Matrix.transpose_apply, sqCoupling, Option.elim, g]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    rw [← h3, ← h2, ← h1]; ring
  have hoff : ∀ y : punctSet L, (y : Plane) ∉ rimSet L → (Rc *ᵥ h) y = 0 := fun y hy => by
    simp only [Matrix.mulVec, dotProduct, Rc, Matrix.map_apply, hR.rim y _ hy,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  have hd : ∀ y : punctSet L, (y : Plane) ∈ rimSet L → ‖d (some y)‖ ^ 2 ≤ 2 * Q + 48 :=
    fun y hy => by
    have hQ : x (some y) ^ 2 ≤ Q := by
      have := Finset.single_le_sum (f := fun y : punctSet L =>
        if (y : Plane) ∈ rimSet L then x (some y) ^ 2 else 0)
        (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ y)
      simp only [hy, ite_true] at this
      exact this
    have hn : ‖d (some y)‖ ^ 2 = (x (some y) - E) ^ 2 + D (some y) ^ 2 := by
      simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [hn]
    have hE2 : E ^ 2 ≤ 16 := by nlinarith [abs_nonneg E, sq_abs E]
    have hD2 : D (some y) ^ 2 ≤ 16 := by nlinarith [hD (some y)]
    nlinarith [sq_nonneg (x (some y) + E)]
  have hpt : ∀ y : punctSet L, ‖(Rc *ᵥ h) y‖ ^ 2 ≤
      2 * ‖A (some y)‖ ^ 2 + 2 * (2 * Q + 48) * ‖G (Sum.inl i) (Sum.inl (some y))‖ ^ 2 :=
    fun y => by
    by_cases hy : (y : Plane) ∈ rimSet L
    · rw [hrow y, ite_eq_right_iff.mpr (fun h => absurd h (hi y hy)), zero_sub, norm_neg]
      have h1 : ‖A (some y) + G (Sum.inl i) (Sum.inl (some y)) * d (some y)‖ ≤
          ‖A (some y)‖ + ‖G (Sum.inl i) (Sum.inl (some y))‖ * ‖d (some y)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
      have h2 := hd y hy
      have h3 : (‖G (Sum.inl i) (Sum.inl (some y))‖ * ‖d (some y)‖) ^ 2 ≤
          (2 * Q + 48) * ‖G (Sum.inl i) (Sum.inl (some y))‖ ^ 2 := by
        rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      nlinarith [norm_nonneg (A (some y) + G (Sum.inl i) (Sum.inl (some y)) * d (some y)),
        norm_nonneg (A (some y)), mul_nonneg (norm_nonneg (G (Sum.inl i) (Sum.inl (some y))))
          (norm_nonneg (d (some y))),
        sq_nonneg (‖A (some y)‖ - ‖G (Sum.inl i) (Sum.inl (some y))‖ * ‖d (some y)‖)]
    · rw [hoff y hy, norm_zero, zero_pow two_ne_zero]
      have : 0 ≤ Q := Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
      positivity
  have hA : ∑ y : punctSet L, ‖A (some y)‖ ^ 2 ≤ 16 * S := by
    have := insertUpper_adj_bound L fun b => G (Sum.inl i) (Sum.inl b)
    rw [Fintype.sum_option] at this
    have h0 := sq_nonneg ‖A none‖
    simp only [A] at h0 ⊢
    linarith
  have hS : ∑ y : punctSet L, ‖G (Sum.inl i) (Sum.inl (some y))‖ ^ 2 ≤ S := by
    simp only [S, Fintype.sum_option]
    linarith [sq_nonneg ‖G (Sum.inl i) (Sum.inl none)‖]
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  have hlow := (insertUpper_ret_bounds L hL fr h).1
  calc vecSq h = ∑ j, ‖h j‖ ^ 2 := rfl
    _ ≤ ∑ y, ‖(Rc *ᵥ h) y‖ ^ 2 := hlow
    _ ≤ ∑ y : punctSet L, (2 * ‖A (some y)‖ ^ 2 +
          2 * (2 * Q + 48) * ‖G (Sum.inl i) (Sum.inl (some y))‖ ^ 2) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = 2 * (∑ y : punctSet L, ‖A (some y)‖ ^ 2) +
          2 * (2 * Q + 48) * ∑ y : punctSet L, ‖G (Sum.inl i) (Sum.inl (some y))‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (16 * S) + 2 * (2 * Q + 48) * S := by gcongr
    _ = (128 + 4 * Q) * S := by ring

/-- The pointwise form of (39.7) [eq:SI3]: `‖1_X u‖² ≤ (262 + 8 Σ_𝒵 x²) ρ Tr_𝒟 Im 𝒦`. -/
private theorem insertUpper_pointwise (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame) (E δ : ℝ)
    (hδ : 0 < δ) (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (hT : AbsorbsOn T 1 δ) (hE : |E| ≤ 4) (k : LayerIdx (80 * L - 12) → ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (D : SqIdx L → ℝ) (hD : ∀ i, δ ≤ D i ∧ D i ≤ 3)
    (X : Finset (SqIdx L)) (hX : ∀ i ∈ X, planeDist (sqPlane L i) 0 < 10 * L)
    (x : SqIdx L → ℝ) :
    ∑ i ∈ X, ‖localSol L x E (D + fun i => if i ∈ X then 1 else 0) T β k (Sum.inl i)‖ ^ 2 ≤
      (262 + 8 * ∑ y : punctSet L, if (y : Plane) ∈ rimSet L then x (some y) ^ 2 else 0) *
        gaussWeight T fr k β *
        ∑ b, ((localMat L x E (D + fun i => if i ∈ X then 1 else 0) T β)⁻¹
          (Sum.inl b) (Sum.inl b)).im := by
  set D' : SqIdx L → ℝ := D + fun i => if i ∈ X then 1 else 0
  set 𝓜 := localMat L x E D' T β
  set G := 𝓜⁻¹
  set Q := ∑ y : punctSet L, if (y : Plane) ∈ rimSet L then x (some y) ^ 2 else 0
  set B := insertUpper_retBasis fr (80 * L - 12)
  set Rc := (retCoupling L fr).map fun t : ℝ => (t : ℂ)
  set 𝒜 := T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) - Complex.I • layerProj fr
  have hD' : ∀ a, δ ≤ D' a ∧ D' a ≤ 4 ∧ (a ∈ X → 1 ≤ D' a) := fun a => by
    have := hD a
    simp only [D', Pi.add_apply]
    split_ifs with ha
    · exact ⟨by linarith, by linarith, fun _ => by linarith⟩
    · exact ⟨by linarith, by linarith, fun h => absurd h ha⟩
  have hU : IsUnit 𝓜.det :=
    insertUpper_isUnit hδ (insertUpper_absorb L x E D' T β hT fun a => (hD' a).1)
  have hW : IsUnit 𝒜.det := insertUpper_unit_layer fr T β hδ hT
  set w := 𝒜⁻¹ *ᵥ k
  have hw : 𝒜 *ᵥ w = k := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hW, Matrix.one_mulVec]
  set c := Bᵀ *ᵥ w
  have hρ : gaussWeight T fr k β = vecSq c := by
    have : gaussWeight T fr k β = vecSq (layerProj fr *ᵥ w) := rfl
    rw [this, insertUpper_proj_eq, ← Matrix.mulVec_mulVec]
    exact insertUpper_vecSq_basis fr _ c
  have hρ0 : 0 ≤ vecSq c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  have hTp : ∀ v, 0 ≤ -(star v ⬝ᵥ (T *ᵥ v)).im := fun v => by
    have h1 := hT v
    rw [Matrix.one_mulVec] at h1
    have : 0 ≤ vecSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  -- each row of `X`
  have hrow : ∀ i ∈ X, ‖localSol L x E D' T β k (Sum.inl i)‖ ^ 2 ≤
      (262 + 8 * Q) * vecSq c * ∑ b, ‖G (Sum.inl i) (Sum.inl b)‖ ^ 2 := fun i hiX => by
    have hi : ∀ y : punctSet L, (y : Plane) ∈ rimSet L → i ≠ some y := fun y hy hiy => by
      have h1 := hX i hiX
      rw [hiy] at h1
      simp only [rimSet, Finset.mem_filter] at hy
      simp only [sqPlane] at h1
      omega
    set S := ∑ b, ‖G (Sum.inl i) (Sum.inl b)‖ ^ 2
    set g : LayerIdx (80 * L - 12) → ℂ := fun q => G (Sum.inl i) (Sum.inr q)
    set h := Bᵀ *ᵥ g
    have hrep := insertUpper_repr L hL fr x E D' T β k w hU hw i
    have hsum2 : ∑ q, G (Sum.inl i) (Sum.inr q) * (B *ᵥ c) q = ∑ j, h j * c j := by
      simp only [h, g, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hrep, hsum2, norm_neg]
    set a1 := ∑ y : punctSet L, G (Sum.inl i) (Sum.inl (some y)) * (Rc *ᵥ c) y
    set a2 := ∑ j, h j * c j
    have h1 : ‖a1‖ ^ 2 ≤ S * (3 * vecSq c) := by
      have hcs := insertUpper_cs (fun y : punctSet L => G (Sum.inl i) (Sum.inl (some y)))
        (fun y => (Rc *ᵥ c) y)
      have hup := (insertUpper_ret_bounds L hL fr c).2
      have hS : ∑ y : punctSet L, ‖G (Sum.inl i) (Sum.inl (some y))‖ ^ 2 ≤ S := by
        simp only [S, Fintype.sum_option]
        linarith [sq_nonneg ‖G (Sum.inl i) (Sum.inl none)‖]
      calc ‖a1‖ ^ 2 ≤ (∑ y : punctSet L, ‖G (Sum.inl i) (Sum.inl (some y))‖ ^ 2) *
            ∑ y, ‖(Rc *ᵥ c) y‖ ^ 2 := hcs
        _ ≤ S * (3 * vecSq c) := by
            apply mul_le_mul hS hup (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ‖a2‖ ^ 2 ≤ (128 + 4 * Q) * S * vecSq c := by
      have hcs := insertUpper_cs h c
      have hr := insertUpper_rim_rows L hL fr x E D' T β hE
        (fun a => ⟨hδ.le.trans (hD' a).1, (hD' a).2.1⟩) hU i hi
      calc ‖a2‖ ^ 2 ≤ vecSq h * vecSq c := hcs
        _ ≤ (128 + 4 * Q) * S * vecSq c := mul_le_mul_of_nonneg_right hr hρ0
    have h3 : ‖a1 + Complex.I * a2‖ ≤ ‖a1‖ + ‖a2‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
    have h4 : ‖a1 + Complex.I * a2‖ ^ 2 ≤ 2 * ‖a1‖ ^ 2 + 2 * ‖a2‖ ^ 2 := by
      nlinarith [norm_nonneg (a1 + Complex.I * a2), norm_nonneg a1, norm_nonneg a2,
        sq_nonneg (‖a1‖ - ‖a2‖)]
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  -- the trace
  have htr : ∑ i ∈ X, ∑ b, ‖G (Sum.inl i) (Sum.inl b)‖ ^ 2 ≤
      ∑ b, (G (Sum.inl b) (Sum.inl b)).im := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    have hdiag := insertUpper_im_diag L x E D' T β hU hTp b
    refine le_trans ?_ hdiag
    calc ∑ i ∈ X, ‖G (Sum.inl i) (Sum.inl b)‖ ^ 2
        ≤ ∑ i ∈ X, D' i * ‖G (Sum.inl i) (Sum.inl b)‖ ^ 2 :=
          Finset.sum_le_sum fun i hi =>
            le_mul_of_one_le_left (sq_nonneg _) ((hD' i).2.2 hi)
      _ ≤ ∑ a, D' a * ‖G (Sum.inl a) (Sum.inl b)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
            mul_nonneg (hδ.le.trans (hD' a).1) (sq_nonneg _)
  rw [hρ]
  calc ∑ i ∈ X, ‖localSol L x E D' T β k (Sum.inl i)‖ ^ 2
      ≤ ∑ i ∈ X, (262 + 8 * Q) * vecSq c * ∑ b, ‖G (Sum.inl i) (Sum.inl b)‖ ^ 2 :=
        Finset.sum_le_sum hrow
    _ = (262 + 8 * Q) * vecSq c * ∑ i ∈ X, ∑ b, ‖G (Sum.inl i) (Sum.inl b)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (262 + 8 * Q) * vecSq c * ∑ b, (G (Sum.inl b) (Sum.inl b)).im :=
        mul_le_mul_of_nonneg_left htr (by positivity)

/-- `x ↦ 𝒦` is `𝒦(0) + diag(x, 0)`. -/
private theorem insertUpper_mat_affine (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (b : SqIdx L) (t : ℝ) :
    localMat L (Function.update x b t) E D T β =
      localMat L (Function.update x b 0) E D T β +
        Matrix.diagonal (Pi.single (Sum.inl b) (t : ℂ)) := by
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · by_cases h : p = q
    · subst h
      by_cases hb : p = b
      · subst hb; simp [localMat]; ring
      · simp [localMat, hb]
    · simp [localMat, h]
  · simp [localMat]
  · simp [localMat]
  · by_cases h : p = q
    · subst h; simp [localMat]
    · simp [localMat, h]

/-- In the variable `x_b`, `Im 𝒦_bb` is at most a Lorentzian. -/
private theorem insertUpper_slice (L : ℕ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (s : ℝ) (x : SqIdx L → ℝ) (b : SqIdx L) :
    ∃ a η : ℝ, ∀ t : ℝ, ((localMat L (Function.update x b t + Pi.single none s) E D T β)⁻¹
      (Sum.inl b) (Sum.inl b)).im ≤ |η| / ((t - a) ^ 2 + η ^ 2) := by
  set y := x + Pi.single none s
  set e := (Pi.single none s : SqIdx L → ℝ) b
  obtain ⟨a, η, h⟩ := insertUpper_im_inv_le (localMat L (Function.update y b 0) E D T β)
    (Sum.inl b)
  refine ⟨a - e, η, fun t => ?_⟩
  have hu : Function.update x b t + Pi.single none s = Function.update y b (t + e) := by
    funext j
    by_cases hj : j = b
    · subst hj; simp [y, e]
    · simp [y, Function.update_of_ne hj]
  rw [hu, insertUpper_mat_affine]
  have := h (t + e)
  rwa [show t + e - a = t - (a - e) by ring] at this

/-- `x ↦ Im 𝒦_bb(x)` is measurable. -/
private theorem insertUpper_meas (L : ℕ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (j : SqIdx L ⊕ LayerIdx (80 * L - 12)) :
    Measurable fun x : SqIdx L → ℝ => ((localMat L x E D T β)⁻¹ j j).im := by
  have hc : Continuous fun x : SqIdx L → ℝ => localMat L x E D T β := by
    unfold localMat
    refine Continuous.matrix_fromBlocks (continuous_const.add
      (Continuous.matrix_diagonal ?_)) continuous_const continuous_const continuous_const
    fun_prop
  have he : (fun x : SqIdx L → ℝ => (localMat L x E D T β)⁻¹ j j) = fun x =>
      (localMat L x E D T β).det⁻¹ * (localMat L x E D T β).adjugate j j := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  have hm : Measurable fun x : SqIdx L → ℝ => (localMat L x E D T β)⁻¹ j j := by
    rw [he]
    exact (hc.matrix_det.measurable.inv).mul
      ((continuous_apply j).comp ((continuous_apply j).comp hc.matrix_adjugate)).measurable
  exact Complex.measurable_im.comp hm

private theorem insertUpper_ofReal_sum_le {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    ENNReal.ofReal (∑ b ∈ s, f b) ≤ ∑ b ∈ s, ENNReal.ofReal (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

/-- One diagonal term of `Tr_𝒟 Im 𝒦` with the weight `262 + 8 Σ_𝒵 x²`, averaged over the
Gaussian product: each term is integrated in its own variable. -/
private theorem insertUpper_term (L : ℕ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (M : ℝ) (hM : 1 ≤ M) (s : ℝ) (b : SqIdx L) :
    ∫⁻ x, (262 + 8 * ∑ y : punctSet L, (if (y : Plane) ∈ rimSet L then
        ENNReal.ofReal (x (some y) ^ 2) else 0)) *
        ENNReal.ofReal (((localMat L (x + Pi.single none s) E D T β)⁻¹
          (Sum.inl b) (Sum.inl b)).im)
        ∂Measure.pi (fun _ : SqIdx L => gaussianReal 0 (Real.toNNReal M⁻¹)) ≤
      ENNReal.ofReal (262 * (2 * Real.sqrt M) + 8 * ∑ y : punctSet L,
        if (y : Plane) ∈ rimSet L then
          2 * Real.sqrt M / M + (if b = some y then 4 / Real.sqrt M else 0) else 0) := by
  set γ := gaussianReal 0 (Real.toNNReal M⁻¹)
  set gp := Measure.pi (fun _ : SqIdx L => γ)
  set P : (SqIdx L → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (((localMat L (x + Pi.single none s)
    E D T β)⁻¹ (Sum.inl b) (Sum.inl b)).im)
  have hP : Measurable P :=
    ((insertUpper_meas L E D T β (Sum.inl b)).comp (measurable_id.add_const _)).ennreal_ofReal
  have hsq : ∀ y : SqIdx L, Measurable fun x : SqIdx L → ℝ => ENNReal.ofReal (x y ^ 2) :=
    fun y => ((measurable_pi_apply y).pow_const 2).ennreal_ofReal
  have hM0 : 0 < M := by linarith
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  -- the inner integral in `x_b`
  have hin : ∀ x : SqIdx L → ℝ, ∫⁻ t, P (Function.update x b t) ∂γ ≤
      ENNReal.ofReal (2 * Real.sqrt M) := fun x => by
    obtain ⟨a, η, h⟩ := insertUpper_slice L E D T β s x b
    exact (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (h t)).trans
      (insertUpper_lorentz_gauss M hM a η)
  have hin2 : ∀ x : SqIdx L → ℝ, ∫⁻ t, ENNReal.ofReal (t ^ 2) * P (Function.update x b t) ∂γ ≤
      ENNReal.ofReal (4 / Real.sqrt M) := fun x => by
    obtain ⟨a, η, h⟩ := insertUpper_slice L E D T β s x b
    refine le_trans (lintegral_mono fun t => ?_) (insertUpper_lorentz_gauss_sq M hM a η)
    gcongr
    exact ENNReal.ofReal_le_ofReal (h t)
  have h1 : ∫⁻ x, P x ∂gp ≤ ENNReal.ofReal (2 * Real.sqrt M) := by
    rw [insertUpper_marginal _ P hP b]
    calc ∫⁻ x, ∫⁻ t, P (Function.update x b t) ∂γ ∂gp
        ≤ ∫⁻ _, ENNReal.ofReal (2 * Real.sqrt M) ∂gp := lintegral_mono hin
      _ = ENNReal.ofReal (2 * Real.sqrt M) := by simp [gp]
  have h2 : ∀ y : punctSet L, ∫⁻ x, ENNReal.ofReal (x (some y) ^ 2) * P x ∂gp ≤
      ENNReal.ofReal (2 * Real.sqrt M / M + (if b = some y then 4 / Real.sqrt M else 0)) :=
    fun y => by
    rw [insertUpper_marginal _ (fun x => ENNReal.ofReal (x (some y) ^ 2) * P x)
      ((hsq _).mul hP) b]
    by_cases hb : b = some y
    · subst hb
      simp only [Function.update_self, ite_true]
      calc ∫⁻ x, ∫⁻ t, ENNReal.ofReal (t ^ 2) * P (Function.update x (some y) t) ∂γ ∂gp
          ≤ ∫⁻ _, ENNReal.ofReal (4 / Real.sqrt M) ∂gp := lintegral_mono hin2
        _ = ENNReal.ofReal (4 / Real.sqrt M) := by simp [gp]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            have : 0 ≤ 2 * Real.sqrt M / M := by positivity
            linarith)
    · have hne : some y ≠ b := Ne.symm hb
      simp only [Function.update_of_ne hne, hb, ite_false, add_zero]
      calc ∫⁻ x, ∫⁻ t, ENNReal.ofReal (x (some y) ^ 2) * P (Function.update x b t) ∂γ ∂gp
          = ∫⁻ x, ENNReal.ofReal (x (some y) ^ 2) * ∫⁻ t, P (Function.update x b t) ∂γ ∂gp :=
            lintegral_congr fun x => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∫⁻ x, ENNReal.ofReal (x (some y) ^ 2) * ENNReal.ofReal (2 * Real.sqrt M) ∂gp :=
            lintegral_mono fun x => by gcongr; exact hin x
        _ = (∫⁻ x, ENNReal.ofReal (x (some y) ^ 2) ∂gp) * ENNReal.ofReal (2 * Real.sqrt M) :=
            lintegral_mul_const _ (hsq _)
        _ = ENNReal.ofReal M⁻¹ * ENNReal.ofReal (2 * Real.sqrt M) := by
            congr 1
            rw [(measurePreserving_eval (fun _ : SqIdx L => γ) (some y)).lintegral_comp
              (f := fun t => ENNReal.ofReal (t ^ 2)) (by fun_prop)]
            exact insertUpper_second_moment M hM
        _ = ENNReal.ofReal (2 * Real.sqrt M / M) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have hq : ∀ y : punctSet L, Measurable fun x : SqIdx L → ℝ =>
      (if (y : Plane) ∈ rimSet L then ENNReal.ofReal (x (some y) ^ 2) else 0) :=
    fun y => by split_ifs; exacts [hsq _, measurable_const]
  calc ∫⁻ x, (262 + 8 * ∑ y : punctSet L, (if (y : Plane) ∈ rimSet L then
          ENNReal.ofReal (x (some y) ^ 2) else 0)) * P x ∂gp
      = 262 * ∫⁻ x, P x ∂gp + 8 * ∑ y : punctSet L, ∫⁻ x, (if (y : Plane) ∈ rimSet L then
          ENNReal.ofReal (x (some y) ^ 2) else 0) * P x ∂gp := by
        simp only [add_mul, Finset.sum_mul, mul_assoc]
        rw [lintegral_add_left (hP.const_mul _), lintegral_const_mul _ hP,
          lintegral_const_mul' _ _ (by norm_num)]
        congr 2
        exact lintegral_finsetSum _ fun y _ => (hq y).mul hP
    _ ≤ ENNReal.ofReal 262 * ENNReal.ofReal (2 * Real.sqrt M) + ENNReal.ofReal 8 *
          ∑ y : punctSet L, ENNReal.ofReal (if (y : Plane) ∈ rimSet L then
            2 * Real.sqrt M / M + (if b = some y then 4 / Real.sqrt M else 0) else 0) := by
        rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        gcongr with y
        by_cases hy : (y : Plane) ∈ rimSet L
        · simp only [hy, ite_true]; exact h2 y
        · simp [hy]
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => by
            split_ifs <;> positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun y _ => by split_ifs <;> positivity))]

/-- (39.7): with the boundary values fixed, energy `|E| ≤ 4`, dampings in `[δ, 3]` and the
law on `𝒟` dominated with mass `K`, `E ‖1_X u‖² ≤ C |𝒟| √M (1 + |𝒵|/M) K ρ`, for `X` off the
outer sides. -/
theorem insert_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ M : ℝ, 1 ≤ M → ∀ (fr : LayerFrame) (E δ K : ℝ),
      0 < δ → 0 ≤ K →
      ∀ T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ, Tᵀ = T →
      AbsorbsOn T 1 δ → |E| ≤ 4 → ∀ (k : LayerIdx (80 * L - 12) → ℂ)
      (β : LayerIdx (80 * L - 12) → ℝ) (D : SqIdx L → ℝ), (∀ i, δ ≤ D i ∧ D i ≤ 3) →
      ∀ X : Finset (SqIdx L),
      (∀ i ∈ X, planeDist (sqPlane L i) 0 < 10 * L) → ∀ μ : Measure (SqIdx L → ℝ),
      SqDominated L μ M K →
        ∫⁻ x, ENNReal.ofReal (∑ i ∈ X,
            ‖localSol L x E (D + fun i => if i ∈ X then 1 else 0) T β k (Sum.inl i)‖ ^ 2) ∂μ ≤
          ENNReal.ofReal (C * Fintype.card (SqIdx L) * Real.sqrt M *
            (1 + (rimSet L).card / M) * K * gaussWeight T fr k β) := by
  refine ⟨600, by norm_num, ?_⟩
  intro L hL M hM fr E δ K hδ hK T _ hT hE k β D hD X hX μ hμ
  obtain ⟨ν, hνfin, hνK, hμle⟩ := hμ
  set D' : SqIdx L → ℝ := D + fun i => if i ∈ X then 1 else 0
  set ρ := gaussWeight T fr k β
  set gp := Measure.pi fun _ : SqIdx L => gaussianReal 0 (Real.toNNReal M⁻¹)
  set q : (SqIdx L → ℝ) → ℝ≥0∞ := fun x => ∑ y : punctSet L,
    (if (y : Plane) ∈ rimSet L then ENNReal.ofReal (x (some y) ^ 2) else 0)
  set P : SqIdx L → (SqIdx L → ℝ) → ℝ≥0∞ := fun b x =>
    ENNReal.ofReal (((localMat L x E D' T β)⁻¹ (Sum.inl b) (Sum.inl b)).im)
  set Φ : (SqIdx L → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal ρ * ∑ b, (262 + 8 * q x) * P b x
  have hρ0 : 0 ≤ ρ := by
    simp only [ρ, gaussWeight, vecSq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hM0 : 0 < M := by linarith
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  -- pointwise bound
  have hpt : ∀ x, ENNReal.ofReal (∑ i ∈ X,
      ‖localSol L x E D' T β k (Sum.inl i)‖ ^ 2) ≤ Φ x := fun x => by
    have h := insertUpper_pointwise L hL fr E δ hδ T hT hE k β D hD X hX x
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    set Q := ∑ y : punctSet L, if (y : Plane) ∈ rimSet L then x (some y) ^ 2 else 0
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
    have hq : ENNReal.ofReal (262 + 8 * Q) = 262 + 8 * q x := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_sum_of_nonneg (fun y _ => by split_ifs <;> positivity)]
      simp only [q, ENNReal.ofReal_ofNat]
      congr 2
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hq]
    simp only [Φ, P]
    rw [mul_comm (262 + 8 * q x), mul_assoc, ← Finset.mul_sum]
    gcongr
    exact insertUpper_ofReal_sum_le _ _
  -- measurability
  have hq : Measurable q := Finset.measurable_sum _ fun y _ => by
    split_ifs
    exacts [((measurable_pi_apply _).pow_const 2).ennreal_ofReal, measurable_const]
  have hP : ∀ b, Measurable (P b) := fun b =>
    (insertUpper_meas L E D' T β (Sum.inl b)).ennreal_ofReal
  have hΦ : Measurable Φ := (Finset.measurable_sum _ fun b _ =>
    (measurable_const.add (hq.const_mul _)).mul (hP b)).const_mul _
  have hs1 : Measurable fun r : ℝ => (Pi.single none r : SqIdx L → ℝ) :=
    measurable_pi_iff.mpr fun j => by
      by_cases hj : j = none
      · subst hj; simp only [Pi.single_eq_same]; exact measurable_id
      · simp [hj]
  have hh : Measurable fun p : (SqIdx L → ℝ) × ℝ => p.1 + Pi.single none p.2 :=
    measurable_fst.add (hs1.comp measurable_snd)
  -- the inner Gaussian integral
  set Vb : SqIdx L → ℝ := fun b => 262 * (2 * Real.sqrt M) + 8 * ∑ y : punctSet L,
    if (y : Plane) ∈ rimSet L then
      2 * Real.sqrt M / M + (if b = some y then 4 / Real.sqrt M else 0) else 0
  have hin : ∀ s : ℝ, ∫⁻ g, Φ (g + Pi.single none s) ∂gp ≤
      ENNReal.ofReal (ρ * ∑ b, Vb b) := fun s => by
    have hqs : ∀ g : SqIdx L → ℝ, q (g + Pi.single none s) = q g := fun g => by
      simp [q]
    simp only [Φ, hqs]
    have hmb : ∀ b, Measurable fun g : SqIdx L → ℝ =>
        (262 + 8 * q g) * P b (g + Pi.single none s) := fun b =>
      (measurable_const.add (hq.const_mul _)).mul ((hP b).comp (measurable_id.add_const _))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun b _ => hmb b, ENNReal.ofReal_mul hρ0,
      ENNReal.ofReal_sum_of_nonneg (fun b _ => by
        simp only [Vb]
        have : 0 ≤ ∑ y : punctSet L, (if (y : Plane) ∈ rimSet L then
            2 * Real.sqrt M / M + (if b = some y then 4 / Real.sqrt M else 0) else 0) :=
          Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
        positivity)]
    gcongr with b
    exact insertUpper_term L E D' T β M hM s b
  -- the real arithmetic
  have hcount : ((Finset.univ.filter fun y : punctSet L => (y : Plane) ∈ rimSet L).card : ℝ) ≤
      (rimSet L).card := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun y : punctSet L => (y : Plane))
      (fun y hy => by simpa using hy) (fun a _ b _ h => Subtype.ext h)
  have hVb : ∀ b, Vb b ≤ 600 * Real.sqrt M * (1 + (rimSet L).card / M) := fun b => by
    have h1 : ∑ y : punctSet L, (if (y : Plane) ∈ rimSet L then
        2 * Real.sqrt M / M + (if b = some y then 4 / Real.sqrt M else 0) else 0) ≤
        (rimSet L).card * (2 * Real.sqrt M / M) + 4 / Real.sqrt M := by
      have e1 : ∀ y : punctSet L, (if (y : Plane) ∈ rimSet L then
          2 * Real.sqrt M / M + (if b = some y then 4 / Real.sqrt M else 0) else 0) ≤
          (if (y : Plane) ∈ rimSet L then 2 * Real.sqrt M / M else 0) +
            (if b = some y then 4 / Real.sqrt M else 0) := fun y => by
        split_ifs <;> first | positivity | linarith
      refine (Finset.sum_le_sum fun y _ => e1 y).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ y : punctSet L, (if b = some y then 4 / Real.sqrt M else 0) ≤
          ∑ a : SqIdx L, (if b = a then 4 / Real.sqrt M else 0) := by
        rw [Fintype.sum_option]
        have : 0 ≤ (if b = none then 4 / Real.sqrt M else 0) := by split_ifs <;> positivity
        linarith
      rw [Finset.sum_ite_eq] at h2
      simp only [Finset.mem_univ, ite_true] at h2
      exact add_le_add (mul_le_mul_of_nonneg_right hcount (by positivity)) h2
    have h3 : 1 / Real.sqrt M ≤ Real.sqrt M := by
      rw [div_le_iff₀ hsM]
      have : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
      nlinarith
    have h4 : 4 / Real.sqrt M ≤ 4 * Real.sqrt M := by
      have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 4)
      rwa [mul_one_div] at this
    simp only [Vb]
    have hr : 0 ≤ ((rimSet L).card : ℝ) / M := by positivity
    have e2 : ((rimSet L).card : ℝ) * (2 * Real.sqrt M / M) =
        2 * Real.sqrt M * ((rimSet L).card / M) := by ring
    rw [e2] at h1
    nlinarith [mul_nonneg hsM.le hr]
  clear_value Φ
  calc ∫⁻ x, ENNReal.ofReal (∑ i ∈ X, ‖localSol L x E D' T β k (Sum.inl i)‖ ^ 2) ∂μ
      ≤ ∫⁻ x, Φ x ∂μ := lintegral_mono hpt
    _ ≤ ∫⁻ x, Φ x ∂(((gp.prod ν)).map fun p => p.1 + Pi.single none p.2) :=
        lintegral_mono' hμle le_rfl
    _ = ∫⁻ p, Φ (p.1 + Pi.single none p.2) ∂(gp.prod ν) := lintegral_map hΦ hh
    _ = ∫⁻ s, ∫⁻ g, Φ (g + Pi.single none s) ∂gp ∂ν :=
        lintegral_prod_symm _ (hΦ.comp hh).aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (ρ * ∑ b, Vb b) ∂ν := lintegral_mono hin
    _ = ENNReal.ofReal (ρ * ∑ b, Vb b) * ν Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal (ρ * ∑ b, Vb b) * ENNReal.ofReal K := by gcongr
    _ = ENNReal.ofReal (ρ * (∑ b, Vb b) * K) := by rw [← ENNReal.ofReal_mul (by
          have : ∀ b, 0 ≤ Vb b := fun b => by
            simp only [Vb]
            have : 0 ≤ ∑ y : punctSet L, (if (y : Plane) ∈ rimSet L then
                2 * Real.sqrt M / M + (if b = some y then 4 / Real.sqrt M else 0) else 0) :=
              Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
            positivity
          exact mul_nonneg hρ0 (Finset.sum_nonneg fun b _ => this b))]
    _ ≤ ENNReal.ofReal (600 * Fintype.card (SqIdx L) * Real.sqrt M *
          (1 + (rimSet L).card / M) * K * ρ) := by
        apply ENNReal.ofReal_le_ofReal
        have hs : ∑ b, Vb b ≤ Fintype.card (SqIdx L) *
            (600 * Real.sqrt M * (1 + (rimSet L).card / M)) := by
          refine (Finset.sum_le_sum fun b _ => hVb b).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hρ0) hK
        exact this.trans (le_of_eq (by ring))



end Anderson2D.Sampling
