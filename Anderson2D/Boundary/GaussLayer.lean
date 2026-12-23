module

public import Anderson2D.Boundary.Weighted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The exterior Gaussian layer, §38.1.5

The thirteen layer coordinates, the good set of cubes, the Gaussian law of the boundary layer and
its weight, the estimate (38.18) with the threshold (38.17), and the tail of the good set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

variable {m : ℕ}

/-- The thirteen coordinates: the mean of the singles and the corner coefficients in the basis
`I, D₁, D₂`. -/
def layerCoord (fr : LayerFrame) (β : LayerIdx m → ℝ) : LayerVar → ℝ
  | none => (∑ i : Fin m, β (Sum.inl i)) / m
  | some (ν, 0) => (∑ a : Fin 3, β (Sum.inr (ν, a))) / 3
  | some (ν, 1) => (∑ a : Fin 3, β (Sum.inr (ν, a)) * fr.r ν 0 a / layerNormal a) / 3
  | some (ν, 2) => (∑ a : Fin 3, β (Sum.inr (ν, a)) * fr.r ν 1 a / layerNormal a) / 3

/-- `𝒜`: the union of the cubes of half-width `ξ = M^{-B₀}` (centres `2ξℤ`) that meet
`[-M^{B₀/3}, M^{B₀/3}]^{13}`. -/
def layerCubes (M B₀ : ℝ) : Set (LayerVar → ℝ) :=
  {y | ∀ c, |2 * M ^ (-B₀) * (round (y c / (2 * M ^ (-B₀))) : ℝ)| ≤
    M ^ (B₀ / 3) + M ^ (-B₀)}

/-- The Gaussian layer: i.i.d. `N(0, 1/M)` on the boundary coordinates. -/
def gaussLayer (m : ℕ) (M : ℝ) : Measure (LayerIdx m → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 (Real.toNNReal M⁻¹)

/-- `ρ` for the boundary diagonal `β`: `‖Π (T + diag(β) - iΠ)⁻¹ k‖²`. -/
def gaussWeight (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (k : LayerIdx m → ℂ)
    (β : LayerIdx m → ℝ) : ℝ :=
  vecSq (layerProj fr *ᵥ
    ((T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) - Complex.I • layerProj fr)⁻¹ *ᵥ k))

/-! ### The thirteen coordinates as an orthogonal decomposition, §38.1.5 [step:I5] -/

/-- The boundary diagonal of the thirteen coordinates `z`: `z_x` on the singles and
`s_ν + t_{ν1} (D₁)_a + t_{ν2} (D₂)_a` on the corner site `a` of the triple `ν`. -/
def gaussLayer_emb (fr : LayerFrame) (z : LayerVar → ℝ) : LayerIdx m → ℝ :=
  Sum.elim (fun _ => z none) fun c => z (some (c.1, 0)) +
    z (some (c.1, 1)) * fr.r c.1 0 c.2 / layerNormal c.2 +
    z (some (c.1, 2)) * fr.r c.1 1 c.2 / layerNormal c.2

/-- The Gram form of the thirteen coordinates: `m y_x z_x + 3 Σ y_c z_c`. -/
def gaussLayer_quad (m : ℕ) (y z : LayerVar → ℝ) : ℝ :=
  m * y none * z none + 3 * ∑ c : Fin 4 × Fin 3, y (some c) * z (some c)

/-- `1/n_a = 3 n_a`, since `n_a² = 1/3`. -/
private theorem gauss_div_normal (x : ℝ) (a : Fin 3) :
    x / layerNormal a = 3 * (x * layerNormal a) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases a <;> simp [layerNormal] <;> field_simp <;>
    first | linear_combination x * h3 | linear_combination (-x) * h3

/-- `Σ_a (D_j)_a = 3 r_j · n = 0`. -/
private theorem gauss_frame_sum (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) :
    fr.r ν j 0 / layerNormal 0 + fr.r ν j 1 / layerNormal 1 + fr.r ν j 2 / layerNormal 2 = 0 := by
  have h := fr.perp ν j
  simp only [dotProduct, Fin.sum_univ_three] at h
  rw [gauss_div_normal, gauss_div_normal (fr.r ν j 1), gauss_div_normal (fr.r ν j 2)]
  linear_combination 3 * h

/-- `Σ_a (D_j)_a (D_{j'})_a = 3 r_j · r_{j'} = 3 δ_{jj'}`. -/
private theorem gauss_frame_gram (fr : LayerFrame) (ν : Fin 4) (j j' : Fin 2) :
    fr.r ν j 0 / layerNormal 0 * (fr.r ν j' 0 / layerNormal 0) +
      fr.r ν j 1 / layerNormal 1 * (fr.r ν j' 1 / layerNormal 1) +
      fr.r ν j 2 / layerNormal 2 * (fr.r ν j' 2 / layerNormal 2) =
      3 * (if j = j' then 1 else 0) := by
  have h := fr.orthonormal ν j j'
  simp only [dotProduct, Fin.sum_univ_three] at h
  have hn : ∀ a : Fin 3, layerNormal a * layerNormal a = 1 / 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h0 : Real.sqrt 3 ≠ 0 := by positivity
    intro a
    fin_cases a <;> simp [layerNormal] <;> field_simp <;> linarith
  rw [← h]
  simp only [gauss_div_normal]
  linear_combination (9 * (fr.r ν j 0 * fr.r ν j' 0)) * hn 0 +
    (9 * (fr.r ν j 1 * fr.r ν j' 1)) * hn 1 + (9 * (fr.r ν j 2 * fr.r ν j' 2)) * hn 2

/-- `layerCoord` is additive. -/
private theorem gauss_coord_add (fr : LayerFrame) (β β' : LayerIdx m → ℝ) :
    layerCoord fr (β + β') = layerCoord fr β + layerCoord fr β' := by
  funext c
  rcases c with _ | ⟨ν, j⟩
  · simp only [layerCoord, Pi.add_apply, Finset.sum_add_distrib, add_div]
  · fin_cases j <;>
      simp only [layerCoord, Pi.add_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> ring

/-- `gaussLayer_emb` is additive. -/
private theorem gauss_emb_add (fr : LayerFrame) (z z' : LayerVar → ℝ) :
    gaussLayer_emb (m := m) fr (z + z') = gaussLayer_emb fr z + gaussLayer_emb fr z' := by
  funext p
  rcases p with i | c
  · simp [gaussLayer_emb]
  · simp only [gaussLayer_emb, Sum.elim_inr, Pi.add_apply]
    ring

/-- `gaussLayer_emb` commutes with subtraction. -/
private theorem gauss_emb_sub (fr : LayerFrame) (z z' : LayerVar → ℝ) :
    gaussLayer_emb (m := m) fr (z - z') = gaussLayer_emb fr z - gaussLayer_emb fr z' := by
  have h := gauss_emb_add (m := m) fr (z - z') z'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The thirteen coordinates of the diagonal `gaussLayer_emb z` are `z`. -/
private theorem gauss_coord_emb (hm : 1 ≤ m) (fr : LayerFrame) (z : LayerVar → ℝ) :
    layerCoord fr (gaussLayer_emb (m := m) fr z) = z := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  funext c
  rcases c with _ | ⟨ν, j⟩
  · simp only [layerCoord, gaussLayer_emb, Sum.elim_inl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have s0 := gauss_frame_sum fr ν 0
    have s1 := gauss_frame_sum fr ν 1
    have g00 := gauss_frame_gram fr ν 0 0
    have g01 := gauss_frame_gram fr ν 0 1
    have g10 := gauss_frame_gram fr ν 1 0
    have g11 := gauss_frame_gram fr ν 1 1
    simp only [ite_true, show (0 : Fin 2) ≠ 1 from by decide, show (1 : Fin 2) ≠ 0 from by decide,
      ite_false] at g00 g01 g10 g11
    fin_cases j <;>
      simp only [layerCoord, gaussLayer_emb, Sum.elim_inr, Fin.sum_univ_three, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk]
    · linear_combination (z (some (ν, 1)) * s0 + z (some (ν, 2)) * s1) / 3
    · linear_combination (z (some (ν, 0)) * s0 + z (some (ν, 1)) * g00 +
        z (some (ν, 2)) * g10) / 3
    · linear_combination (z (some (ν, 0)) * s1 + z (some (ν, 1)) * g01 +
        z (some (ν, 2)) * g11) / 3

/-- The pairing of a boundary diagonal with `gaussLayer_emb z` is the Gram form of the
coordinates. -/
private theorem gauss_inner_emb (hm : 1 ≤ m) (fr : LayerFrame) (β : LayerIdx m → ℝ)
    (z : LayerVar → ℝ) :
    ∑ p, β p * gaussLayer_emb fr z p = gaussLayer_quad m (layerCoord fr β) z := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  simp only [Fintype.sum_sum_type, gaussLayer_emb, Sum.elim_inl, Sum.elim_inr, gaussLayer_quad,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  have e1 : (m : ℝ) * layerCoord fr β none = ∑ i : Fin m, β (Sum.inl i) := by
    simp only [layerCoord]
    field_simp
  rw [← Finset.sum_mul, ← e1, Finset.mul_sum]
  simp only [layerCoord, Fin.sum_univ_three]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- `‖gaussLayer_emb z‖² = gaussLayer_quad m z z`. -/
private theorem gauss_sq_emb (hm : 1 ≤ m) (fr : LayerFrame) (z : LayerVar → ℝ) :
    ∑ p, gaussLayer_emb (m := m) fr z p ^ 2 = gaussLayer_quad m z z := by
  have h := gauss_inner_emb hm fr (gaussLayer_emb (m := m) fr z) z
  rw [gauss_coord_emb hm] at h
  rw [← h]
  exact Finset.sum_congr rfl fun p _ => sq _

/-- The deviation `β - gaussLayer_emb (layerCoord β)` is orthogonal to every `gaussLayer_emb z`. -/
private theorem gauss_orth (hm : 1 ≤ m) (fr : LayerFrame) (β : LayerIdx m → ℝ)
    (z : LayerVar → ℝ) :
    ∑ p, (β p - gaussLayer_emb fr (layerCoord fr β) p) * gaussLayer_emb fr z p = 0 := by
  have h1 := gauss_inner_emb hm fr β z
  have h2 := gauss_inner_emb hm fr (gaussLayer_emb (m := m) fr (layerCoord fr β)) z
  rw [gauss_coord_emb hm] at h2
  simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]

/-- `|β + gaussLayer_emb (u - layerCoord β)|² = |β - gaussLayer_emb (layerCoord β)|²
+ gaussLayer_quad m u u`. -/
private theorem gauss_norm_split (hm : 1 ≤ m) (fr : LayerFrame) (β : LayerIdx m → ℝ)
    (u : LayerVar → ℝ) :
    ∑ p, (β p + gaussLayer_emb fr (u - layerCoord fr β) p) ^ 2 =
      (∑ p, (β p - gaussLayer_emb fr (layerCoord fr β) p) ^ 2) + gaussLayer_quad m u u := by
  have ho := gauss_orth hm fr β u
  have hs := gauss_sq_emb hm fr u
  rw [gauss_emb_sub]
  simp only [Pi.sub_apply]
  have e : ∀ p,
      (β p + (gaussLayer_emb (m := m) fr u p - gaussLayer_emb fr (layerCoord fr β) p)) ^ 2 =
      (β p - gaussLayer_emb fr (layerCoord fr β) p) ^ 2 +
        2 * ((β p - gaussLayer_emb fr (layerCoord fr β) p) * gaussLayer_emb fr u p) +
        gaussLayer_emb (m := m) fr u p ^ 2 := fun p => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ho, hs, mul_zero, add_zero]

/-- The coordinates of `β + gaussLayer_emb z` are `layerCoord β + z`. -/
private theorem gauss_coord_shift (hm : 1 ≤ m) (fr : LayerFrame) (β : LayerIdx m → ℝ)
    (z : LayerVar → ℝ) : layerCoord fr (β + gaussLayer_emb fr z) = layerCoord fr β + z := by
  rw [gauss_coord_add, gauss_coord_emb hm]

/-- `H_x = T + diag(gaussLayer_emb ω)`. -/
private theorem gauss_layerHam_eq (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (ω : LayerVar → ℝ) :
    layerHam T fr ω = T + Matrix.diagonal (fun p => ((gaussLayer_emb fr ω p : ℝ) : ℂ)) := by
  unfold layerHam cornerHam singleProj
  rw [← Matrix.diagonal_smul, add_assoc, Matrix.diagonal_add]
  congr 2
  funext p
  rcases p with i | c
  · simp [gaussLayer_emb, cornerDiag]
  · simp [gaussLayer_emb, cornerDiag]

/-- A real diagonal splits off additively. -/
private theorem gauss_diag_add (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (x y : LayerIdx m → ℝ) :
    T + Matrix.diagonal (fun p => (((x + y) p : ℝ) : ℂ)) =
      T + Matrix.diagonal (fun p => ((x p : ℝ) : ℂ)) +
        Matrix.diagonal (fun p => ((y p : ℝ) : ℂ)) := by
  rw [add_assoc, Matrix.diagonal_add]
  congr 2
  funext p
  simp

/-- Adding a real diagonal keeps `T` symmetric. -/
private theorem gauss_symm_add {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hT : Tᵀ = T)
    (x : LayerIdx m → ℝ) :
    (T + Matrix.diagonal (fun p => ((x p : ℝ) : ℂ)))ᵀ =
      T + Matrix.diagonal (fun p => ((x p : ℝ) : ℂ)) := by
  rw [Matrix.transpose_add, hT, Matrix.diagonal_transpose]

/-- Adding a real diagonal keeps `T` passive. -/
private theorem gauss_passive_add {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (x : LayerIdx m → ℝ) : IsPassive (T + Matrix.diagonal (fun p => ((x p : ℝ) : ℂ))) := by
  intro v
  have h0 : (star v ⬝ᵥ (Matrix.diagonal (fun p => ((x p : ℝ) : ℂ)) *ᵥ v)).im = 0 := by
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have : star (v p) * (((x p : ℝ) : ℂ) * v p) = ((x p * Complex.normSq (v p) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      ring
    rw [this, Complex.ofReal_im]
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im, h0, add_zero]
  exact hP v

/-! ### Measurability -/

/-- On the set where `A` is invertible, `A⁻¹` is continuous. -/
private theorem gauss_inv_contOn {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : X → Matrix ι ι ℂ} (hA : Continuous A) :
    ContinuousOn (fun x => (A x)⁻¹) {x | (A x).det ≠ 0} := by
  refine ((hA.matrix_det.continuousOn.inv₀ fun x hx => hx).smul
    hA.matrix_adjugate.continuousOn).congr fun x _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

/-- A continuous function of `A(x)⁻¹` is measurable when `A` is continuous. -/
private theorem gauss_meas_inv {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℂ}
    (hA : Continuous A) {Φ : Matrix ι ι ℂ → ℝ} (hΦ : Continuous Φ) :
    Measurable fun x => Φ (A x)⁻¹ := by
  classical
  set U := {x | (A x).det ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun hA.matrix_det continuous_const
  have e : (fun x => Φ (A x)⁻¹) = U.piecewise (fun x => Φ (A x)⁻¹) (fun _ => Φ 0) := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      have : ¬ IsUnit (A x).det := by
        rw [isUnit_iff_ne_zero]
        exact hx
      rw [nonsing_inv_apply_not_isUnit _ this]
  rw [e]
  exact ContinuousOn.measurable_piecewise (hΦ.comp_continuousOn (gauss_inv_contOn hA))
    continuousOn_const hU.measurableSet

/-- `β ↦ T + diag(β)` is continuous. -/
private theorem gauss_ham_cont (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) :
    Continuous fun β : LayerIdx m → ℝ => T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) :=
  continuous_const.add (Continuous.matrix_diagonal
    (continuous_pi fun p => Complex.continuous_ofReal.comp (continuous_apply p)))

/-- `layerCoord` is continuous. -/
private theorem gauss_coord_cont (fr : LayerFrame) : Continuous (layerCoord (m := m) fr) := by
  refine continuous_pi fun c => ?_
  rcases c with _ | ⟨ν, j⟩
  · simp only [layerCoord]
    fun_prop
  · fin_cases j <;> simp only [layerCoord] <;> fun_prop

/-- `gaussLayer_emb` is continuous. -/
private theorem gauss_emb_cont (fr : LayerFrame) : Continuous (gaussLayer_emb (m := m) fr) := by
  refine continuous_pi fun p => ?_
  rcases p with i | c
  · simp only [gaussLayer_emb, Sum.elim_inl]
    fun_prop
  · simp only [gaussLayer_emb, Sum.elim_inr]
    fun_prop

/-- `gaussWeight` is measurable in the boundary diagonal. -/
private theorem gauss_weight_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (k : LayerIdx m → ℂ) : Measurable (gaussWeight T fr k) := by
  have h1 : Continuous fun β : LayerIdx m → ℝ =>
      T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) - Complex.I • layerProj fr :=
    (gauss_ham_cont T).sub continuous_const
  have h2 : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
      vecSq (layerProj fr *ᵥ (R *ᵥ k)) := by
    unfold vecSq
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      (continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).norm.pow 2
  exact gauss_meas_inv h1 h2

/-- The event `‖Π (T + diag(β))⁻¹ Π‖ ≤ t`, with `T + diag(β)` invertible, is measurable. -/
private theorem gauss_event_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (t : ℝ) : MeasurableSet {β : LayerIdx m → ℝ |
      IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ∧
        resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
          layerProj fr) t} := by
  have hc := gauss_ham_cont (m := m) T
  set U := {β : LayerIdx m → ℝ | (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ≠ 0}
    with hU
  have hUo : IsOpen U := isOpen_ne_fun hc.matrix_det continuous_const
  set C := {N : Matrix (LayerIdx m) (LayerIdx m) ℂ | resOpLe N t} with hC
  have hCc : IsClosed C := by
    have e : C = ⋂ u : LayerIdx m → ℂ,
        {N : Matrix (LayerIdx m) (LayerIdx m) ℂ |
          ∑ i, ‖(N *ᵥ u) i‖ ^ 2 ≤ t ^ 2 * ∑ i, ‖u i‖ ^ 2} := by
      ext N
      simp [hC, resOpLe]
    rw [e]
    exact isClosed_iInter fun u => isClosed_le (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2)
      continuous_const
  set F := fun β : LayerIdx m → ℝ =>
    layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ * layerProj fr with hF
  have hFc : ContinuousOn F U := by
    have hg : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
        layerProj fr * R * layerProj fr :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hg.comp_continuousOn (gauss_inv_contOn hc)
  have hO := hFc.isOpen_inter_preimage hUo hCc.isOpen_compl
  have e : {β : LayerIdx m → ℝ | IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ∧
      resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
        layerProj fr) t} = U \ (U ∩ F ⁻¹' Cᶜ) := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, hU, hC, hF, isUnit_iff_ne_zero]
    tauto
  rw [e]
  exact hUo.measurableSet.diff hO.measurableSet

/-- The event `ProjInvLe` is the boundary event at the diagonal `gaussLayer_emb ω`. -/
private theorem gauss_projInvLe_iff (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (ω : LayerVar → ℝ) (t : ℝ) :
    ProjInvLe T fr ω t ↔ gaussLayer_emb fr ω ∈ {β : LayerIdx m → ℝ |
      IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ∧
        resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
          layerProj fr) t} := by
  unfold ProjInvLe
  rw [gauss_layerHam_eq]
  rfl

/-- `ProjInvLe` is a measurable event. -/
private theorem gauss_projInvLe_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (t : ℝ) : MeasurableSet {ω : LayerVar → ℝ | ProjInvLe T fr ω t} := by
  have e : {ω : LayerVar → ℝ | ProjInvLe T fr ω t} = gaussLayer_emb fr ⁻¹' {β : LayerIdx m → ℝ |
      IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ∧
        resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
          layerProj fr) t} := by
    ext ω
    exact gauss_projInvLe_iff T fr ω t
  rw [e]
  exact (gauss_event_meas T fr t).preimage (gauss_emb_cont fr).measurable

/-- `vecSq` is nonnegative. -/
private theorem gauss_vecSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- `resOpLe A s` implies `resOpLe A t` for `0 ≤ s ≤ t`. -/
private theorem gauss_resOpLe_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {s t : ℝ}
    (h : resOpLe A s) (hs : 0 ≤ s) (hst : s ≤ t) : resOpLe A t := fun u =>
  (h u).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => by positivity))

/-! ### The density of the Gaussian layer -/

/-- The Gaussian layer has the density `K e^{-M|β|²/2}` with respect to Lebesgue measure. -/
private theorem gauss_density {M : ℝ} (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ gaussLayer m M = volume.withDensity
      (fun β => ENNReal.ofReal (K * Real.exp (-(M / 2) * ∑ p, β p ^ 2))) := by
  set v : ℝ≥0 := Real.toNNReal M⁻¹ with hv
  have hvr : (v : ℝ) = M⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hM.le)
  have hv0 : v ≠ 0 := by
    intro h
    have h' : (v : ℝ) = 0 := by rw [h]; rfl
    rw [hvr] at h'
    exact (inv_pos.mpr hM).ne' h'
  set K₀ : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹ with hK₀
  have hK₀p : 0 < K₀ := by
    rw [hK₀, hvr]
    positivity
  have hpdf : ∀ x, gaussianPDFReal 0 v x = K₀ * Real.exp (-(M / 2) * x ^ 2) := by
    intro x
    have e : -(x - 0) ^ 2 / (2 * (v : ℝ)) = -(M / 2) * x ^ 2 := by
      rw [hvr]
      field_simp
      ring
    simp only [gaussianPDFReal_def]
    rw [e]
  refine ⟨K₀ ^ Fintype.card (LayerIdx m), by positivity, ?_⟩
  unfold gaussLayer
  refine Measure.pi_eq fun s hs => ?_
  set F : LayerIdx m → ℝ → ℝ := fun p => (s p).indicator (gaussianPDFReal 0 v) with hF
  have hFi : ∀ p, Integrable (F p) := fun p => (integrable_gaussianPDFReal 0 v).indicator (hs p)
  have hF0 : ∀ p x, 0 ≤ F p x := fun p x => by
    simp only [hF, Set.indicator]
    split_ifs
    · exact gaussianPDFReal_nonneg _ _ _
    · exact le_rfl
  have hR : ∀ p, gaussianReal 0 v (s p) = ENNReal.ofReal (∫ x, F p x) := by
    intro p
    rw [gaussianReal_of_var_ne_zero _ hv0, withDensity_apply _ (hs p),
      ← lintegral_indicator (hs p), ofReal_integral_eq_lintegral_ofReal (hFi p)
        (Filter.Eventually.of_forall (hF0 p))]
    congr 1
    funext x
    simp only [hF, Set.indicator]
    split_ifs
    · rfl
    · simp
  have hL : ∀ β : LayerIdx m → ℝ, (Set.univ.pi s).indicator (fun β => ENNReal.ofReal
      (K₀ ^ Fintype.card (LayerIdx m) * Real.exp (-(M / 2) * ∑ p, β p ^ 2))) β =
        ENNReal.ofReal (∏ p, F p (β p)) := by
    intro β
    by_cases hβ : β ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hβ]
      congr 1
      have hβ' : ∀ p, β p ∈ s p := fun p => hβ p (Set.mem_univ p)
      simp only [hF, Set.indicator_of_mem (hβ' _), hpdf, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, ← Real.exp_sum, Finset.mul_sum]
    · rw [Set.indicator_of_notMem hβ]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hβ
      obtain ⟨p, hp⟩ := hβ
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hF, hp]), ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp only [hL]
  rw [show (volume : Measure (LayerIdx m → ℝ)) = Measure.pi fun _ => volume from rfl]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hFi)
      (Filter.Eventually.of_forall fun β => Finset.prod_nonneg fun p _ => hF0 p (β p))]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun p _ => integral_nonneg (hF0 p))]
  exact Finset.prod_congr rfl fun p _ => (hR p).symm

/-! ### Cubes of half-width `ξ` -/

/-- `round (x/(2ξ)) = k` exactly on the half-open interval of half-width `ξ` around `2ξk`. -/
private theorem gauss_round_iff {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) (k : ℤ) :
    round (x / (2 * ξ)) = k ↔ x ∈ Set.Ico (2 * ξ * k - ξ) (2 * ξ * k + ξ) := by
  have h2 : 0 < 2 * ξ := by positivity
  have e : x / (2 * ξ) + 1 / 2 = (x + ξ) / (2 * ξ) := by
    field_simp
  rw [round_eq, Int.floor_eq_iff, e, le_div_iff₀ h2, div_lt_iff₀ h2, Set.mem_Ico]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- The cube of index `j`: `round (u/(2ξ)) = j` coordinatewise. -/
private theorem gauss_cell_eq {ξ : ℝ} (hξ : 0 < ξ) (j : LayerVar → ℤ) :
    {u : LayerVar → ℝ | (fun q => round (u q / (2 * ξ))) = j} =
      Set.univ.pi fun q => Set.Ico (2 * ξ * j q - ξ) (2 * ξ * j q + ξ) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, funext_iff]
  exact forall_congr' fun q => gauss_round_iff hξ (u q) (j q)

/-- The good set `𝒜` is the disjoint union of its cubes. -/
private theorem gauss_cubes_iUnion (ξ R : ℝ) :
    {y : LayerVar → ℝ | ∀ q, |2 * ξ * (round (y q / (2 * ξ)) : ℝ)| ≤ R + ξ} =
      ⋃ j : LayerVar → ℤ, {u : LayerVar → ℝ | (fun q => round (u q / (2 * ξ))) = j} ∩
        {_u | ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨_, rfl, h⟩
  · rintro ⟨j, hj, h⟩
    subst hj
    exact h

/-- The cubes are measurable. -/
private theorem gauss_piece_meas {ξ : ℝ} (hξ : 0 < ξ) (R : ℝ) (j : LayerVar → ℤ) :
    MeasurableSet ({u : LayerVar → ℝ | (fun q => round (u q / (2 * ξ))) = j} ∩
      {_u | ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ}) := by
  rw [gauss_cell_eq hξ]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).inter (MeasurableSet.const _)

/-- The cubes are pairwise disjoint. -/
private theorem gauss_piece_disj (ξ R : ℝ) :
    Pairwise (Function.onFun Disjoint fun j : LayerVar → ℤ =>
      {u : LayerVar → ℝ | (fun q => round (u q / (2 * ξ))) = j} ∩
        {_u | ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ}) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun u hu hu' => hij ?_
  exact hu.1.symm.trans hu'.1

/-- The good set `𝒜` is measurable. -/
private theorem gauss_cubes_meas {ξ : ℝ} (hξ : 0 < ξ) (R : ℝ) :
    MeasurableSet {y : LayerVar → ℝ | ∀ q, |2 * ξ * (round (y q / (2 * ξ)) : ℝ)| ≤ R + ξ} := by
  rw [gauss_cubes_iUnion]
  exact MeasurableSet.iUnion fun j => gauss_piece_meas hξ R j

/-- Translation of a set lower integral by `c`. -/
private theorem gauss_translate (S : Set (LayerVar → ℝ)) (hS : MeasurableSet S)
    (f : (LayerVar → ℝ) → ℝ≥0∞) (c : LayerVar → ℝ) :
    ∫⁻ u in S, f u = ∫⁻ v in (fun v => v + c) ⁻¹' S, f (v + c) := by
  rw [← lintegral_indicator hS, ← lintegral_indicator (hS.preimage (measurable_add_const c)),
    ← lintegral_add_right_eq_self (S.indicator f) c]
  rfl

/-- `|x² - y²| ≤ 5Rξ` when `|x - y| ≤ ξ ≤ R` and `|y| ≤ R + ξ`. -/
private theorem gauss_sq_diff {x y ξ R : ℝ} (hξ : 0 ≤ ξ) (hξR : ξ ≤ R) (hx : |x - y| ≤ ξ)
    (hy : |y| ≤ R + ξ) : |x * x - y * y| ≤ 5 * R * ξ := by
  rw [show x * x - y * y = (x - y) * ((x - y) + 2 * y) by ring, abs_mul]
  have h2 : |(x - y) + 2 * y| ≤ ξ + 2 * (R + ξ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  calc |x - y| * |(x - y) + 2 * y| ≤ ξ * (ξ + 2 * (R + ξ)) :=
        mul_le_mul hx h2 (abs_nonneg _) hξ
    _ ≤ 5 * R * ξ := by nlinarith

/-! ### The cube estimate in the thirteen coordinates -/

/-- (38.18) [eq:I19] in the thirteen coordinates, against the Gaussian weight
`e^{-κ gaussLayer_quad m u u}`: (38.1) [eq:I1] on each cube of `𝒜`, where the weight varies by at
most a factor `e`. -/
private theorem gauss_cubes_estimate {C c ξ R t κ : ℝ} (hξ : 0 < ξ)
    (hC0 : 0 ≤ C * (1 + m) / ξ ^ 5) (ht : C * (1 + m) / ξ ^ 5 ≤ t)
    (fr : LayerFrame) (k : LayerIdx m → ℂ)
    (hW : ∀ T : Matrix (LayerIdx m) (LayerIdx m) ℂ, Tᵀ = T → IsPassive T →
      ENNReal.ofReal c * ∫⁻ ω in layerBox ξ, ENNReal.ofReal (layerWeight T fr k ω) ≤
        ∫⁻ ω in layerBox ξ ∩ {ω | ProjInvLe T fr ω (C * (1 + m) / ξ ^ 5)},
          ENNReal.ofReal (layerWeight T fr k ω))
    (hosc : ∀ j : LayerVar → ℤ, (∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ) → ∀ u : LayerVar → ℝ,
      (∀ q, |u q - 2 * ξ * (j q : ℝ)| ≤ ξ) →
        |κ * gaussLayer_quad m u u - κ * gaussLayer_quad m (fun q => 2 * ξ * (j q : ℝ))
          (fun q => 2 * ξ * (j q : ℝ))| ≤ 1 / 2)
    (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (hT : Tᵀ = T) (hP : IsPassive T) :
    ENNReal.ofReal (c / 4) *
        ∫⁻ u in {y : LayerVar → ℝ | ∀ q, |2 * ξ * (round (y q / (2 * ξ)) : ℝ)| ≤ R + ξ},
          ENNReal.ofReal (layerWeight T fr k u) *
            ENNReal.ofReal (Real.exp (-(κ * gaussLayer_quad m u u))) ≤
      ∫⁻ u in {y : LayerVar → ℝ | ∀ q, |2 * ξ * (round (y q / (2 * ξ)) : ℝ)| ≤ R + ξ} ∩
          {u | ProjInvLe T fr u t},
        ENNReal.ofReal (layerWeight T fr k u) *
          ENNReal.ofReal (Real.exp (-(κ * gaussLayer_quad m u u))) := by
  set F : (LayerVar → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (layerWeight T fr k u) *
    ENNReal.ofReal (Real.exp (-(κ * gaussLayer_quad m u u))) with hF
  set P := {u : LayerVar → ℝ | ProjInvLe T fr u t} with hPdef
  have hPm : MeasurableSet P := gauss_projInvLe_meas T fr t
  rw [gauss_cubes_iUnion, Set.iUnion_inter, lintegral_iUnion (gauss_piece_meas hξ R)
    (gauss_piece_disj ξ R), lintegral_iUnion (fun j => (gauss_piece_meas hξ R j).inter hPm)
    (fun i j hij => ((gauss_piece_disj ξ R) hij).mono Set.inter_subset_left
      Set.inter_subset_left), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  change ENNReal.ofReal (c / 4) *
      ∫⁻ u in {u : LayerVar → ℝ | (fun q => round (u q / (2 * ξ))) = j} ∩
        {_u | ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ}, F u ≤
    ∫⁻ u in ({u : LayerVar → ℝ | (fun q => round (u q / (2 * ξ))) = j} ∩
      {_u | ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ}) ∩ P, F u
  by_cases hj : ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ
  swap
  · have e : {u : LayerVar → ℝ | (fun q => round (u q / (2 * ξ))) = j} ∩
        {_u | ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ} = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      exact fun _ => hj
    rw [e, Measure.restrict_empty, lintegral_zero_measure, mul_zero]
    exact zero_le
  -- the cube `j` meets the window
  set cen : LayerVar → ℝ := fun q => 2 * ξ * (j q : ℝ) with hcen
  set cell := Set.univ.pi fun q => Set.Ico (cen q - ξ) (cen q + ξ) with hcell
  set box := Set.univ.pi fun q => Set.Icc (cen q - ξ) (cen q + ξ) with hbox
  have hSj : {u : LayerVar → ℝ | (fun q => round (u q / (2 * ξ))) = j} ∩
      {_u | ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ} = cell := by
    have e : {_u : LayerVar → ℝ | ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ} = Set.univ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hj
    rw [e, Set.inter_univ]
    exact gauss_cell_eq hξ j
  rw [hSj]
  have hcellm : MeasurableSet cell := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hae : cell =ᵐ[volume] box := by
    have h := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : LayerVar => (volume : Measure ℝ))
      (f := fun q => cen q - ξ) (g := fun q => cen q + ξ)
    rw [← Set.pi_univ_Icc] at h
    exact h
  have hsub : cell ⊆ box := Set.pi_mono fun q _ => Set.Ico_subset_Icc_self
  have hinbox : ∀ u ∈ box, ∀ q, |u q - cen q| ≤ ξ := by
    intro u hu q
    have := hu q (Set.mem_univ q)
    rw [Set.mem_Icc] at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  -- the Gaussian weight on the cube
  set ψc := Real.exp (-(κ * gaussLayer_quad m cen cen)) with hψc
  have hup : ∀ u ∈ box, Real.exp (-(κ * gaussLayer_quad m u u)) ≤ Real.exp (1 / 2) * ψc := by
    intro u hu
    have h := abs_le.mp (hosc j hj u (hinbox u hu))
    rw [hψc, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h.1])
  have hlow : ∀ u ∈ box, Real.exp (1 / 2) * ψc ≤ 4 * Real.exp (-(κ * gaussLayer_quad m u u)) := by
    intro u hu
    have h := abs_le.mp (hosc j hj u (hinbox u hu))
    have he : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp (1 / 2) * ψc = Real.exp 1 * Real.exp (-(κ * gaussLayer_quad m u u) +
          (1 / 2 - 1 + (κ * gaussLayer_quad m u u - κ * gaussLayer_quad m cen cen))) := by
          rw [hψc, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp 1 * Real.exp (-(κ * gaussLayer_quad m u u)) := by
          gcongr
          linarith [h.2]
      _ ≤ 4 * Real.exp (-(κ * gaussLayer_quad m u u)) := by
          gcongr
  -- the absorbed exterior
  set T' := T + Matrix.diagonal (fun p => ((gaussLayer_emb fr cen p : ℝ) : ℂ)) with hT'
  have hham : ∀ v, layerHam T fr (v + cen) = layerHam T' fr v := by
    intro v
    rw [gauss_layerHam_eq, gauss_layerHam_eq, gauss_emb_add, add_comm (gaussLayer_emb fr v),
      gauss_diag_add]
  have hlw : ∀ v, layerWeight T fr k (v + cen) = layerWeight T' fr k v := by
    intro v
    unfold layerWeight
    rw [hham]
  have hpil : ∀ v s, ProjInvLe T fr (v + cen) s ↔ ProjInvLe T' fr v s := by
    intro v s
    unfold ProjInvLe
    rw [hham]
  have hpre : (fun v => v + cen) ⁻¹' box = layerBox ξ := by
    ext v
    simp only [hbox, layerBox, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, Pi.add_apply]
    exact forall_congr' fun q => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hpre' : (fun v => v + cen) ⁻¹' (box ∩ P) = layerBox ξ ∩ {v | ProjInvLe T' fr v t} := by
    rw [Set.preimage_inter, hpre]
    congr 1
    ext v
    exact hpil v t
  have hstep : ENNReal.ofReal c * ∫⁻ u in box, ENNReal.ofReal (layerWeight T fr k u) ≤
      ∫⁻ u in box ∩ P, ENNReal.ofReal (layerWeight T fr k u) := by
    rw [gauss_translate box hboxm, gauss_translate (box ∩ P) (hboxm.inter hPm), hpre, hpre']
    simp only [hlw]
    refine (hW T' (gauss_symm_add hT _) (gauss_passive_add hP _)).trans
      (lintegral_mono_set (Set.inter_subset_inter_right _ fun v hv => ?_))
    exact ⟨hv.1, gauss_resOpLe_mono hv.2 hC0 ht⟩
  -- compare
  set a := ENNReal.ofReal (Real.exp (1 / 2) * ψc) with ha
  have h1 : ∫⁻ u in cell, F u ≤ (∫⁻ u in box, ENNReal.ofReal (layerWeight T fr k u)) * a := by
    rw [← setLIntegral_congr hae, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hcellm fun u hu => ?_
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hup u (hsub hu))) _
  have h3 : a * ∫⁻ u in box ∩ P, ENNReal.ofReal (layerWeight T fr k u) ≤
      ENNReal.ofReal 4 * ∫⁻ u in cell ∩ P, F u := by
    rw [setLIntegral_congr (hae.symm.inter Filter.EventuallyEqSet.rfl),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hcellm.inter hPm) fun u hu => ?_
    have hw : 0 ≤ layerWeight T fr k u := gauss_vecSq_nonneg _
    change ENNReal.ofReal (Real.exp (1 / 2) * ψc) * ENNReal.ofReal (layerWeight T fr k u) ≤
      ENNReal.ofReal 4 * (ENNReal.ofReal (layerWeight T fr k u) *
        ENNReal.ofReal (Real.exp (-(κ * gaussLayer_quad m u u))))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hw,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hlow u (hsub hu.1)
    nlinarith
  calc ENNReal.ofReal (c / 4) * ∫⁻ u in cell, F u
      ≤ ENNReal.ofReal (c / 4) * ((∫⁻ u in box, ENNReal.ofReal (layerWeight T fr k u)) * a) :=
        mul_le_mul_right h1 _
    _ = ENNReal.ofReal (1 / 4) * a *
          (ENNReal.ofReal c * ∫⁻ u in box, ENNReal.ofReal (layerWeight T fr k u)) := by
        rw [show c / 4 = 1 / 4 * c by ring, ENNReal.ofReal_mul (by norm_num)]
        ring
    _ ≤ ENNReal.ofReal (1 / 4) * a * ∫⁻ u in box ∩ P, ENNReal.ofReal (layerWeight T fr k u) :=
        mul_le_mul_right hstep _
    _ = ENNReal.ofReal (1 / 4) * (a * ∫⁻ u in box ∩ P, ENNReal.ofReal (layerWeight T fr k u)) :=
        by ring
    _ ≤ ENNReal.ofReal (1 / 4) * (ENNReal.ofReal 4 * ∫⁻ u in cell ∩ P, F u) :=
        mul_le_mul_right h3 _
    _ = ∫⁻ u in cell ∩ P, F u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- The oscillation of `(M/2) gaussLayer_quad m u u` over a cube of `𝒜` of half-width `ξ`:
`(M/2)(m + 36) · 5 M^{B₀/3} ξ`. -/
private theorem gauss_osc {M ξ R : ℝ} (hM : 0 ≤ M) (hξ : 0 ≤ ξ) (hξR : ξ ≤ R)
    (j : LayerVar → ℤ) (hj : ∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ) (u : LayerVar → ℝ)
    (hu : ∀ q, |u q - 2 * ξ * (j q : ℝ)| ≤ ξ) :
    |M / 2 * gaussLayer_quad m u u - M / 2 * gaussLayer_quad m (fun q => 2 * ξ * (j q : ℝ))
        (fun q => 2 * ξ * (j q : ℝ))| ≤ M / 2 * ((m + 36) * (5 * R * ξ)) := by
  set cen : LayerVar → ℝ := fun q => 2 * ξ * (j q : ℝ)
  have hq : ∀ q, |u q * u q - cen q * cen q| ≤ 5 * R * ξ := fun q =>
    gauss_sq_diff hξ hξR (hu q) (hj q)
  have hsum : |∑ c : Fin 4 × Fin 3, (u (some c) * u (some c) - cen (some c) * cen (some c))| ≤
      12 * (5 * R * ξ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => hq (some c)).trans ?_
    simp
  have e : M / 2 * gaussLayer_quad m u u - M / 2 * gaussLayer_quad m cen cen =
      M / 2 * (m * (u none * u none - cen none * cen none) +
        3 * ∑ c : Fin 4 × Fin 3, (u (some c) * u (some c) - cen (some c) * cen (some c))) := by
    unfold gaussLayer_quad
    rw [Finset.sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ M / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have := hq none
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-! ### Averaging along the thirteen coordinates -/

/-- The Lebesgue integral over the boundary diagonals, written as an average of the integrals
along the translates by `gaussLayer_emb z`, `z ∈ ℝ¹³`. -/
private theorem gauss_avg (hm : 1 ≤ m) (fr : LayerFrame) {G : (LayerIdx m → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ β, G β = ∫⁻ β, (layerBox (1 / 2 : ℝ)).indicator 1 (layerCoord fr β) *
      ∫⁻ z, G (β + gaussLayer_emb fr z) := by
  set U := layerBox (1 / 2 : ℝ) with hUdef
  have hU : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hyc := gauss_coord_cont (m := m) fr
  have hec := gauss_emb_cont (m := m) fr
  have hχ : Measurable (U.indicator (1 : (LayerVar → ℝ) → ℝ≥0∞)) := measurable_one.indicator hU
  have hfin : ∀ y, U.indicator (1 : (LayerVar → ℝ) → ℝ≥0∞) y ≠ ⊤ := fun y => by
    by_cases hy : y ∈ U <;> simp [hy]
  have s1 : ∀ β, U.indicator 1 (layerCoord fr β) * ∫⁻ z, G (β + gaussLayer_emb fr z) =
      ∫⁻ z, U.indicator 1 (layerCoord fr β) * G (β + gaussLayer_emb fr z) := fun β =>
    (lintegral_const_mul' _ _ (hfin _)).symm
  simp_rw [s1]
  rw [lintegral_lintegral_swap (((hχ.comp hyc.measurable).comp measurable_fst).mul
    (hG.comp (measurable_fst.add (hec.measurable.comp measurable_snd)))).aemeasurable]
  have s2 : ∀ z, ∫⁻ β, U.indicator 1 (layerCoord fr β) * G (β + gaussLayer_emb fr z) =
      ∫⁻ β, U.indicator 1 (layerCoord fr β - z) * G β := by
    intro z
    rw [← lintegral_add_right_eq_self (fun β => U.indicator 1 (layerCoord fr β - z) * G β)
      (gaussLayer_emb fr z)]
    congr 1
    funext β
    simp only [gauss_coord_shift hm, add_sub_cancel_right]
  simp_rw [s2]
  rw [lintegral_lintegral_swap ((hχ.comp ((hyc.measurable.comp measurable_snd).sub
    measurable_fst)).mul (hG.comp measurable_snd)).aemeasurable]
  have hvol : volume U = 1 := by
    rw [hUdef, layerBox, show (volume : Measure (LayerVar → ℝ)) = Measure.pi fun _ => volume
      from rfl, Measure.pi_pi]
    simp only [Real.volume_Icc]
    norm_num
  have s3 : ∀ β, ∫⁻ z, U.indicator 1 (layerCoord fr β - z) * G β = G β := by
    intro β
    rw [lintegral_mul_const (G β) (f := fun z => U.indicator 1 (layerCoord fr β - z))
      (hχ.comp (measurable_const.sub measurable_id))]
    have e : (fun z => U.indicator (1 : (LayerVar → ℝ) → ℝ≥0∞) (layerCoord fr β - z)) =
        fun z => U.indicator 1 (z - layerCoord fr β) := by
      funext z
      have hmem : layerCoord fr β - z ∈ U ↔ z - layerCoord fr β ∈ U := by
        simp only [hUdef, layerBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
          Pi.sub_apply]
        exact forall_congr' fun q => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
          fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
      by_cases h : z - layerCoord fr β ∈ U
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
        rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hmem.mp h'))]
    rw [e, lintegral_sub_right_eq_self (U.indicator 1) (layerCoord fr β),
      lintegral_indicator_one hU, hvol, one_mul]
  simp_rw [s3]

/-- Translation of a lower integral over the thirteen coordinates. -/
private theorem gauss_shift_integral (F : (LayerVar → ℝ) → ℝ≥0∞) (y₀ : LayerVar → ℝ) :
    ∫⁻ z, F z = ∫⁻ u, F (u - y₀) :=
  (lintegral_sub_right_eq_self F y₀).symm

/-! ### The estimate (38.18) -/

/-- (38.18), with the threshold (38.17): for `m ≤ M^{1/4}` singles. -/
theorem gauss_layer :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ A B₀ : ℝ, 0 < A → 3 * A + 30 < B₀ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ M ^ (1 / 4 : ℝ) → ∀ (fr : LayerFrame)
      (T : Matrix (LayerIdx m) (LayerIdx m) ℂ), Tᵀ = T → IsPassive T → ∀ k : LayerIdx m → ℂ,
        ENNReal.ofReal c₃ * ∫⁻ β in layerCoord fr ⁻¹' layerCubes M B₀,
            ENNReal.ofReal (gaussWeight T fr k β) ∂gaussLayer m M ≤
          ∫⁻ β in layerCoord fr ⁻¹' layerCubes M B₀ ∩
              {β | IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ∧
                resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
                  layerProj fr) (M ^ (5 * B₀ + 1))},
            ENNReal.ofReal (gaussWeight T fr k β) ∂gaussLayer m M := by
  obtain ⟨C, c, hC, hc, W⟩ := weighted_estimate
  refine ⟨c / 4, by positivity, fun A B₀ hA hB => ⟨max 185 ((2 * C + 1) ^ 4), ?_⟩⟩
  intro M hM m hm1 hm fr T hT hP k
  have hM185 : (185 : ℝ) ≤ M := le_of_max_le_left hM
  have hMC : (2 * C + 1) ^ 4 ≤ M := le_of_max_le_right hM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hB30 : 30 < B₀ := by linarith
  have hq : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  have hs : 2 * C + 1 ≤ M ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hMC (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((2 * C + 1) ^ 4) ^ (1 / 4 : ℝ) = 2 * C + 1 := by
      rw [hq]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rwa [h2] at h1
  have hs4 : (M ^ (1 / 4 : ℝ)) ^ 4 = M := by
    rw [hq]
    exact Real.rpow_inv_natCast_pow hM0.le (by norm_num)
  have hξ : 0 < M ^ (-B₀) := Real.rpow_pos_of_pos hM0 _
  have hξ1 : M ^ (-B₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hR1 : 1 ≤ M ^ (B₀ / 3) := Real.one_le_rpow hM1 (by linarith)
  have hprod : M * M ^ (1 / 4 : ℝ) * (M ^ (B₀ / 3) * M ^ (-B₀)) ≤ 1 / 185 := by
    have e : M * M ^ (1 / 4 : ℝ) * (M ^ (B₀ / 3) * M ^ (-B₀)) =
        M ^ ((1 : ℝ) + 1 / 4 + (B₀ / 3 + -B₀)) := by
      rw [Real.rpow_add hM0, Real.rpow_add hM0, Real.rpow_add hM0, Real.rpow_one]
    rw [e]
    calc M ^ ((1 : ℝ) + 1 / 4 + (B₀ / 3 + -B₀)) ≤ M ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ = M⁻¹ := Real.rpow_neg_one M
      _ ≤ 1 / 185 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) hM185
  have hthr0 : C * (1 + m) / (M ^ (-B₀)) ^ 5 ≤ M ^ (5 * B₀ + 1) := by
    have e1 : (M ^ (-B₀)) ^ 5 = (M ^ (5 * B₀))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, ← Real.rpow_neg hM0.le]
      congr 1
      push_cast
      ring
    have e2 : M ^ (5 * B₀ + 1) = M ^ (5 * B₀) * M := by rw [Real.rpow_add hM0, Real.rpow_one]
    rw [e1, div_inv_eq_mul, e2, mul_comm (C * _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM0.le _)
    rw [← hs4]
    have hm' : (m : ℝ) ≤ M ^ (1 / 4 : ℝ) := hm
    have hs1 : 1 ≤ M ^ (1 / 4 : ℝ) := by linarith
    generalize M ^ (1 / 4 : ℝ) = x at hm' hs1 hs
    calc C * (1 + m) ≤ C * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = (2 * C) * x := by ring
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ x ^ 4 := by nlinarith [mul_le_mul hs1 hs1 zero_le_one (by linarith : (0 : ℝ) ≤ x)]
  set s := M ^ (1 / 4 : ℝ) with hsdef
  set ξ := M ^ (-B₀) with hξdef
  set R := M ^ (B₀ / 3) with hRdef
  have hs1 : 1 ≤ s := by linarith
  have hC0 : 0 ≤ C * (1 + m) / ξ ^ 5 := by positivity
  -- the oscillation of the Gaussian weight on a cube of `𝒜`
  have hosc : ∀ j : LayerVar → ℤ, (∀ q, |2 * ξ * (j q : ℝ)| ≤ R + ξ) → ∀ u : LayerVar → ℝ,
      (∀ q, |u q - 2 * ξ * (j q : ℝ)| ≤ ξ) →
        |M / 2 * gaussLayer_quad m u u - M / 2 * gaussLayer_quad m (fun q => 2 * ξ * (j q : ℝ))
          (fun q => 2 * ξ * (j q : ℝ))| ≤ 1 / 2 := by
    intro j hj u hu
    refine (gauss_osc hM0.le hξ.le (hξ1.trans hR1) j hj u hu).trans ?_
    have h37 : (m : ℝ) + 36 ≤ 37 * s := by linarith
    have hRξ : 0 ≤ R * ξ := by positivity
    calc M / 2 * ((m + 36) * (5 * R * ξ)) = 5 / 2 * (M * (R * ξ) * (m + 36)) := by ring
      _ ≤ 5 / 2 * (M * (R * ξ) * (37 * s)) := by gcongr
      _ = 185 / 2 * (M * s * (R * ξ)) := by ring
      _ ≤ 185 / 2 * (1 / 185) := by gcongr
      _ = 1 / 2 := by norm_num
  have hcube := fun T' hT' hP' => gauss_cubes_estimate (m := m) (κ := M / 2) (R := R) hξ hC0
    hthr0 fr k (fun T hT hP => W m fr ξ hξ hξ1 T hT hP k) hosc T' hT' hP'
  -- the Gaussian layer as a density
  obtain ⟨K, hK, hD⟩ := gauss_density (m := m) hM0
  set D : (LayerIdx m → ℝ) → ℝ≥0∞ :=
    fun β => ENNReal.ofReal (K * Real.exp (-(M / 2) * ∑ p, β p ^ 2)) with hDdef
  have hDc : Continuous fun β : LayerIdx m → ℝ => K * Real.exp (-(M / 2) * ∑ p, β p ^ 2) := by
    fun_prop
  have hDm : Measurable D := ENNReal.measurable_ofReal.comp hDc.measurable
  set ρ : (LayerIdx m → ℝ) → ℝ≥0∞ := fun β => ENNReal.ofReal (gaussWeight T fr k β) with hρdef
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp (gauss_weight_meas T fr k)
  set Ev := {β : LayerIdx m → ℝ | IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ∧
    resOpLe (layerProj fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
      layerProj fr) (M ^ (5 * B₀ + 1))} with hEvdef
  have hEv : MeasurableSet Ev := gauss_event_meas T fr _
  have hA : MeasurableSet (layerCubes M B₀) := gauss_cubes_meas hξ R
  have hAV : MeasurableSet (layerCoord fr ⁻¹' layerCubes M B₀) :=
    hA.preimage (gauss_coord_cont (m := m) fr).measurable
  rw [hD, setLIntegral_withDensity_eq_setLIntegral_mul _ hDm hρm hAV,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hDm hρm (hAV.inter hEv),
    ← lintegral_indicator hAV, ← lintegral_indicator (hAV.inter hEv),
    gauss_avg hm1 fr ((hDm.mul hρm).indicator hAV),
    gauss_avg hm1 fr ((hDm.mul hρm).indicator (hAV.inter hEv)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun β => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  -- along the translates of `β`
  set y₀ := layerCoord fr β with hy₀
  set w := β - gaussLayer_emb fr y₀ with hw
  set T'' := T + Matrix.diagonal (fun p => ((w p : ℝ) : ℂ)) with hT''
  have hsplit : ∀ u, T + Matrix.diagonal (fun p => ((β p + gaussLayer_emb fr (u - y₀) p : ℝ) : ℂ)) =
      layerHam T'' fr u := by
    intro u
    rw [gauss_layerHam_eq, hT'', ← gauss_diag_add]
    congr 3
    funext p
    rw [gauss_emb_sub, hw]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring_nf
  have hcoordu : ∀ u, layerCoord fr (β + gaussLayer_emb fr (u - y₀)) = u := by
    intro u
    rw [gauss_coord_shift hm1, ← hy₀, add_sub_cancel]
  have hDu : ∀ u, D (β + gaussLayer_emb fr (u - y₀)) =
      ENNReal.ofReal (K * Real.exp (-(M / 2) * ∑ p, w p ^ 2)) *
        ENNReal.ofReal (Real.exp (-(M / 2 * gaussLayer_quad m u u))) := by
    intro u
    simp only [hDdef, Pi.add_apply]
    rw [gauss_norm_split hm1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hw]
    simp only [Pi.sub_apply]
    ring
  have hρu : ∀ u, ρ (β + gaussLayer_emb fr (u - y₀)) = ENNReal.ofReal (layerWeight T'' fr k u) := by
    intro u
    simp only [hρdef, gaussWeight, layerWeight, Pi.add_apply]
    rw [hsplit]
  have hEvu : ∀ u, β + gaussLayer_emb fr (u - y₀) ∈ Ev ↔ ProjInvLe T'' fr u (M ^ (5 * B₀ + 1)) := by
    intro u
    simp only [hEvdef, Set.mem_ofPred_eq, ProjInvLe, Pi.add_apply]
    rw [hsplit]
  set a := ENNReal.ofReal (K * Real.exp (-(M / 2) * ∑ p, w p ^ 2)) with ha
  have hIA : ∫⁻ z, (layerCoord fr ⁻¹' layerCubes M B₀).indicator (D * ρ) (β + gaussLayer_emb fr z) =
      a * ∫⁻ u in layerCubes M B₀, ENNReal.ofReal (layerWeight T'' fr k u) *
        ENNReal.ofReal (Real.exp (-(M / 2 * gaussLayer_quad m u u))) := by
    rw [gauss_shift_integral _ y₀, ← lintegral_indicator hA,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext u
    by_cases hu : u ∈ layerCubes M B₀
    · have hmem : β + gaussLayer_emb fr (u - y₀) ∈ layerCoord fr ⁻¹' layerCubes M B₀ := by
        rw [Set.mem_preimage, hcoordu]
        exact hu
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu, Pi.mul_apply, hDu, hρu]
      ring
    · have hmem : β + gaussLayer_emb fr (u - y₀) ∉ layerCoord fr ⁻¹' layerCubes M B₀ := by
        rw [Set.mem_preimage, hcoordu]
        exact hu
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hu, mul_zero]
  have hAP : MeasurableSet (layerCubes M B₀ ∩ {u | ProjInvLe T'' fr u (M ^ (5 * B₀ + 1))}) :=
    hA.inter (gauss_projInvLe_meas T'' fr _)
  have hIE : ∫⁻ z, (layerCoord fr ⁻¹' layerCubes M B₀ ∩ Ev).indicator (D * ρ)
        (β + gaussLayer_emb fr z) =
      a * ∫⁻ u in layerCubes M B₀ ∩ {u | ProjInvLe T'' fr u (M ^ (5 * B₀ + 1))},
        ENNReal.ofReal (layerWeight T'' fr k u) *
          ENNReal.ofReal (Real.exp (-(M / 2 * gaussLayer_quad m u u))) := by
    rw [gauss_shift_integral _ y₀, ← lintegral_indicator hAP,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext u
    have hiff : β + gaussLayer_emb fr (u - y₀) ∈ layerCoord fr ⁻¹' layerCubes M B₀ ∩ Ev ↔
        u ∈ layerCubes M B₀ ∩ {u | ProjInvLe T'' fr u (M ^ (5 * B₀ + 1))} := by
      rw [Set.mem_inter_iff, Set.mem_preimage, hcoordu, hEvu]
      rfl
    by_cases hu : u ∈ layerCubes M B₀ ∩ {u | ProjInvLe T'' fr u (M ^ (5 * B₀ + 1))}
    · rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu, Pi.mul_apply, hDu, hρu]
      ring
    · rw [Set.indicator_of_notMem (fun h => hu (hiff.mp h)), Set.indicator_of_notMem hu, mul_zero]
  rw [hIA, hIE, mul_left_comm]
  exact mul_le_mul_right (hcube T'' (gauss_symm_add hT w) (gauss_passive_add hP w)) a

/-! ### The tail of `𝒜` -/

/-- Each coordinate is a linear form of the boundary diagonal: `y_q = Σ_p a_p β_p` with
`a = gaussLayer_emb (e_q) / gaussLayer_quad m e_q e_q`. -/
private theorem gauss_coord_linear (hm : 1 ≤ m) (fr : LayerFrame) (q : LayerVar)
    (β : LayerIdx m → ℝ) :
    layerCoord fr β q = ∑ p, gaussLayer_emb fr (Pi.single q 1) p /
      gaussLayer_quad m (Pi.single q 1) (Pi.single q 1) * β p := by
  have hq : ∀ y : LayerVar → ℝ, gaussLayer_quad m y (Pi.single q 1) =
      y q * gaussLayer_quad m (Pi.single q 1) (Pi.single q 1) := by
    intro y
    rcases q with _ | c
    · simp [gaussLayer_quad]
      ring
    · simp [gaussLayer_quad, Pi.single_apply]
      ring
  have hpos : 0 < gaussLayer_quad m (Pi.single q 1) (Pi.single q 1) := by
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases q with _ | c
    · simp [gaussLayer_quad]
      linarith
    · simp [gaussLayer_quad, Pi.single_apply]
  have h := gauss_inner_emb hm fr β (Pi.single q 1)
  rw [hq] at h
  have e : ∑ p, gaussLayer_emb fr (Pi.single q 1) p /
      gaussLayer_quad m (Pi.single q 1) (Pi.single q 1) *
      β p = (∑ p, β p * gaussLayer_emb fr (Pi.single q 1) p) /
        gaussLayer_quad m (Pi.single q 1) (Pi.single q 1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e, h]
  field_simp

/-- The coefficients of a coordinate have square sum `1/gaussLayer_quad m e_q e_q ≤ 1`. -/
private theorem gauss_coef_sq (hm : 1 ≤ m) (fr : LayerFrame) (q : LayerVar) :
    ∑ p, (gaussLayer_emb (m := m) fr (Pi.single q 1) p /
      gaussLayer_quad m (Pi.single q 1) (Pi.single q 1)) ^ 2 ≤ 1 := by
  have hge : 1 ≤ gaussLayer_quad m (Pi.single q 1) (Pi.single q 1) := by
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases q with _ | c
    · simp [gaussLayer_quad]
      linarith
    · simp [gaussLayer_quad, Pi.single_apply]
  have hs := gauss_sq_emb hm fr (Pi.single q 1)
  simp only [div_pow, ← Finset.sum_div, hs]
  rw [div_le_one (by positivity)]
  nlinarith

/-- The Chernoff bound for a linear form of the Gaussian layer with coefficient square sum
at most `1`: `Pr(Σ a_p β_p ≥ R) ≤ e^{-M R²/2}`. -/
private theorem gauss_chernoff {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (a : LayerIdx m → ℝ)
    (ha : ∑ p, a p ^ 2 ≤ 1) :
    (gaussLayer m M).real {β | R ≤ ∑ p, a p * β p} ≤ Real.exp (-(M * R ^ 2) / 2) := by
  set v : ℝ≥0 := Real.toNNReal M⁻¹ with hv
  have hvr : (v : ℝ) = M⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hM.le)
  have : IsProbabilityMeasure (gaussLayer m M) := by
    unfold gaussLayer
    infer_instance
  have hprod : ∀ t : ℝ, (fun β : LayerIdx m → ℝ => Real.exp (t * ∑ p, a p * β p)) =
      fun β => ∏ p, (fun (p : LayerIdx m) (x : ℝ) => Real.exp (t * a p * x)) p (β p) := by
    intro t
    funext β
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => by ring_nf
  have hint : Integrable (fun β : LayerIdx m → ℝ => Real.exp ((M * R) * ∑ p, a p * β p))
      (gaussLayer m M) := by
    rw [hprod]
    unfold gaussLayer
    exact Integrable.fintype_prod fun p => integrable_exp_mul_gaussianReal _
  have h := measure_ge_le_exp_mul_mgf (μ := gaussLayer m M) (X := fun β => ∑ p, a p * β p) R
    (by positivity : 0 ≤ M * R) hint
  have hmgf : mgf (fun β => ∑ p, a p * β p) (gaussLayer m M) (M * R) =
      Real.exp (M⁻¹ * (M * R) ^ 2 * (∑ p, a p ^ 2) / 2) := by
    unfold mgf
    rw [hprod]
    unfold gaussLayer
    rw [integral_fintype_prod_eq_prod (fun (p : LayerIdx m) (x : ℝ) => Real.exp (M * R * a p * x))]
    have h1 : ∀ p, ∫ x, Real.exp (M * R * a p * x) ∂gaussianReal 0 (Real.toNNReal M⁻¹) =
        Real.exp (M⁻¹ * (M * R * a p) ^ 2 / 2) := by
      intro p
      have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := Real.toNNReal M⁻¹)) (M * R * a p)
      simp only [mgf, zero_mul, zero_add] at this
      rw [this, ← hv, hvr]
    simp only [h1, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hmgf, ← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have e : -(M * R) * R + M⁻¹ * (M * R) ^ 2 * (∑ p, a p ^ 2) / 2 =
      -(M * R ^ 2) + M * R ^ 2 * (∑ p, a p ^ 2) / 2 := by
    field_simp
  rw [e]
  have : 0 ≤ M * R ^ 2 := by positivity
  nlinarith

/-- The tail of `𝒜` at the end of §38.1.5: `δ^{-2} Pr(𝒜ᶜ) ≤ L^{-D}` for
`δ = L^{-C_δ}` and every torus side `L` with `log L ≤ M^A`. -/
theorem layer_tail :
    ∀ A B₀ Cδ D : ℝ, 0 < A → 3 * A + 30 < B₀ → 0 < Cδ → 0 < D → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      ∀ L : ℝ, 1 ≤ L → Real.log L ≤ M ^ A → ∀ m : ℕ, 1 ≤ m → ∀ fr : LayerFrame,
        L ^ (2 * Cδ) * (gaussLayer m M).real (layerCoord fr ⁻¹' (layerCubes M B₀)ᶜ) ≤
          L ^ (-D) := by
  intro A B₀ Cδ D hA hB hCδ hD
  refine ⟨max 1 (2 * (4 + (2 * Cδ + D))), fun M hM L hL hlogL m hm fr => ?_⟩
  have hM1 : 1 ≤ M := le_of_max_le_left hM
  have hMK : 2 * (4 + (2 * Cδ + D)) ≤ M := le_of_max_le_right hM
  have hM0 : 0 < M := by linarith
  have : IsProbabilityMeasure (gaussLayer m M) := by
    unfold gaussLayer
    infer_instance
  set ξ := M ^ (-B₀) with hξdef
  set R := M ^ (B₀ / 3) with hRdef
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hM0 _
  have hR1 : 1 ≤ R := Real.one_le_rpow hM1 (by linarith)
  have hRA : M ^ A ≤ R := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hMA : 1 ≤ M ^ A := Real.one_le_rpow hM1 hA.le
  -- `𝒜ᶜ` lies in the union of the thirteen coordinate tails
  set a : LayerVar → LayerIdx m → ℝ := fun q p => gaussLayer_emb fr (Pi.single q 1) p /
    gaussLayer_quad m (Pi.single q 1) (Pi.single q 1) with hadef
  have hsub : layerCoord fr ⁻¹' (layerCubes M B₀)ᶜ ⊆ ⋃ q : LayerVar,
      ({β | R ≤ ∑ p, a q p * β p} ∪ {β | R ≤ ∑ p, (-a q p) * β p}) := by
    intro β hβ
    simp only [Set.mem_preimage, Set.mem_compl_iff, layerCubes, Set.mem_ofPred_eq, not_forall,
      not_le] at hβ
    obtain ⟨q, hq⟩ := hβ
    have hr := abs_sub_round (layerCoord fr β q / (2 * ξ))
    have hr' : |layerCoord fr β q - 2 * ξ * (round (layerCoord fr β q / (2 * ξ)) : ℝ)| ≤ ξ := by
      have e : layerCoord fr β q - 2 * ξ * (round (layerCoord fr β q / (2 * ξ)) : ℝ) =
          2 * ξ * (layerCoord fr β q / (2 * ξ) - (round (layerCoord fr β q / (2 * ξ)) : ℝ)) := by
        field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ξ)]
      nlinarith
    have hbig : R < |layerCoord fr β q| := by
      have := abs_sub_abs_le_abs_sub (2 * ξ * (round (layerCoord fr β q / (2 * ξ)) : ℝ))
        (layerCoord fr β q)
      rw [abs_sub_comm] at this
      linarith
    have hlin := gauss_coord_linear hm fr q β
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨q, ?_⟩
    rcases lt_abs.mp hbig with h | h
    · left
      rw [← hlin]
      exact h.le
    · right
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [← hlin]
      exact h.le
  have htail : ∀ q, (gaussLayer m M).real ({β | R ≤ ∑ p, a q p * β p} ∪
      {β | R ≤ ∑ p, (-a q p) * β p}) ≤ 2 * Real.exp (-(M * R ^ 2) / 2) := by
    intro q
    refine (measureReal_union_le _ _).trans ?_
    have h1 := gauss_chernoff (R := R) hM0 (by linarith) (a q) (gauss_coef_sq hm fr q)
    have h2 := gauss_chernoff (R := R) hM0 (by linarith) (fun p => -a q p)
      (by simpa only [neg_sq] using gauss_coef_sq hm fr q)
    linarith
  have hP : (gaussLayer m M).real (layerCoord fr ⁻¹' (layerCubes M B₀)ᶜ) ≤
      26 * Real.exp (-(M * R ^ 2) / 2) := by
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    refine (Finset.sum_le_sum fun q _ => htail q).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card LayerVar : ℝ) = 13 by simp [LayerVar]]
    linarith
  -- the exponent bookkeeping
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h26 : (26 : ℝ) ≤ Real.exp 4 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [e]
    have h2 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h1.le 4
    norm_num at h2
    linarith
  have hkey : (2 * Cδ + D) * Real.log L + 4 ≤ M * R ^ 2 / 2 := by
    have h1 : (2 * Cδ + D) * Real.log L ≤ (2 * Cδ + D) * M ^ A :=
      mul_le_mul_of_nonneg_left hlogL (by positivity)
    have h2 : M ^ A ≤ R ^ 2 := by nlinarith
    nlinarith
  calc L ^ (2 * Cδ) * (gaussLayer m M).real (layerCoord fr ⁻¹' (layerCubes M B₀)ᶜ)
      ≤ L ^ (2 * Cδ) * (Real.exp 4 * Real.exp (-(M * R ^ 2) / 2)) := by
        gcongr
        exact hP.trans (by gcongr)
    _ = Real.exp (Real.log L * (2 * Cδ) + 4 + -(M * R ^ 2) / 2) := by
        rw [Real.rpow_def_of_pos hL0, Real.exp_add, Real.exp_add]
        ring
    _ ≤ Real.exp (Real.log L * -D) := Real.exp_le_exp.mpr (by nlinarith)
    _ = L ^ (-D) := (Real.rpow_def_of_pos hL0 _).symm

end Anderson2D.Boundary
