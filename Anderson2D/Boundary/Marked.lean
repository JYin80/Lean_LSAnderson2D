module

public import Anderson2D.Boundary.Weighted
public import Anderson2D.Boundary.Branch
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The marked branch and the boundary estimate, §38.2.2

The bump diagonal of the boundary layer, the boundary matrix and weight, the boundary law, the
variables, prior and sampling map of the marked branch and the marked law, and the boundary
estimate (38.20).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

variable {m : ℕ}

/-- The bump diagonal on the layer: one bump per single, and per corner the coefficients of
`I, D₁, D₂`. -/
def bumpDiag (fr : LayerFrame) (β : LayerIdx m → ℝ) : LayerIdx m → ℝ :=
  Sum.elim (fun i => β (Sum.inl i)) fun c => β (Sum.inr (c.1, 0)) +
    β (Sum.inr (c.1, 1)) * fr.r c.1 0 c.2 / layerNormal c.2 +
    β (Sum.inr (c.1, 2)) * fr.r c.1 1 c.2 / layerNormal c.2

/-- `𝒯`: the exterior matrix plus the sampled boundary diagonal. -/
def boundaryHam (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (ω : LayerVar → ℝ)
    (β : LayerIdx m → ℝ) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  layerHam T fr ω + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)

/-- `ρ = ‖Π (𝒯 - iΠ)⁻¹ k‖²`. -/
def boundaryWeight (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (k : LayerIdx m → ℂ) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) : ℝ :=
  vecSq (layerProj fr *ᵥ ((boundaryHam T fr ω β - Complex.I • layerProj fr)⁻¹ *ᵥ k))

/-- The boundary law: uniforms of half-width `h` and bumps of half-width `h`. -/
def boundaryLaw (m : ℕ) (h : ℝ) : Measure ((LayerVar → ℝ) × (LayerIdx m → ℝ)) :=
  (Measure.pi fun _ => unifLaw h).prod (Measure.pi fun _ => bumpLaw h)

/-- The variables of the marked branch: `υ`, the jitters `ζ`, `b₀`, the boundary uniforms and
the boundary bumps. -/
abbrev MarkedVar (L : ℕ) :=
  ℝ × (punctSet L → ℝ) × ℝ × (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ)

/-- The product law of the marked variables, §38.2.2. -/
def markedPrior (L : ℕ) (D₁ D₂ Db ε : ℝ) : Measure (MarkedVar L) :=
  (unifLaw ((L : ℝ) ^ (-D₁))).prod
    ((Measure.pi fun x => bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x)).prod
      ((bumpLaw 1).prod (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)))))

/-- The sampling map: interior potentials, root potential `c + κ_c b₀`, boundary diagonal. -/
def markedSample (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ) (X : MarkedVar L) :
    (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) :=
  (branchPot L v₀ X.1 X.2.1,
    calRoot L (branchPot L v₀ X.1 X.2.1) E + shellResp L v₀ E ^ 2 * X.2.2.1,
    fun q => (if q.isLeft then X.2.2.2.1 none else 0) +
      cornerDiag fr (fun c => X.2.2.2.1 (some c)) q + bumpDiag fr X.2.2.2.2 q)

/-- The marked law `f`: the image of the product law under the sampling map. -/
def markedLaw (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E D₁ D₂ Db : ℝ) :
    Measure ((punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ)) :=
  (markedPrior L D₁ D₂ Db (shellResp L v₀ E)).map (markedSample L fr v₀ E)

/-! ### The bumps absorbed into the exterior matrix -/

/-- The quadratic form of a real diagonal matrix is real. -/
private theorem marked_dot_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (x : ι → ℂ) :
    star x ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ x) =
      ((∑ p, d p * ‖x p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, show (starRingEnd ℂ) (x p) * ((d p : ℂ) * x p) =
    (d p : ℂ) * ((starRingEnd ℂ) (x p) * x p) by ring, Complex.conj_mul']
  push_cast
  ring

/-- Adding a real diagonal to a symmetric passive matrix keeps it symmetric and passive. -/
private theorem marked_absorb {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hT : Tᵀ = T)
    (hP : IsPassive T) (d : LayerIdx m → ℝ) :
    (T + Matrix.diagonal fun p => (d p : ℂ))ᵀ = (T + Matrix.diagonal fun p => (d p : ℂ)) ∧
      IsPassive (T + Matrix.diagonal fun p => (d p : ℂ)) := by
  refine ⟨by rw [Matrix.transpose_add, hT, Matrix.diagonal_transpose], fun v => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im, marked_dot_diag, Complex.ofReal_im,
    add_zero]
  exact hP v

/-- `H_x` of the absorbed exterior matrix is the boundary matrix `𝒯`. -/
private theorem marked_layerHam (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) fr ω =
      boundaryHam T fr ω β := by
  simp only [layerHam, cornerHam, boundaryHam]
  abel

/-- The operator-norm event is monotone in the threshold. -/
private theorem marked_resOpLe_mono {A : Matrix (LayerIdx m) (LayerIdx m) ℂ} {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') (hA : resOpLe A t) : resOpLe A t' := fun u =>
  (hA u).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun i _ => by positivity))

/-! ### Measurability on the product space -/

/-- On the set where `A` is invertible, `A⁻¹` is continuous. -/
private theorem marked_inv_contOn {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : X → Matrix ι ι ℂ} (hA : Continuous A) :
    ContinuousOn (fun x => (A x)⁻¹) {x | (A x).det ≠ 0} := by
  refine ((hA.matrix_det.continuousOn.inv₀ fun x hx => hx).smul
    hA.matrix_adjugate.continuousOn).congr fun x _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

/-- A continuous function of the inverse of a continuous matrix family is measurable, the inverse
being `0` off the invertible set. -/
private theorem marked_meas_inv {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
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
  exact ContinuousOn.measurable_piecewise (hΦ.comp_continuousOn (marked_inv_contOn hA))
    continuousOn_const hU.measurableSet

/-- The boundary matrix is jointly continuous in the uniforms and the bumps. -/
private theorem marked_ham_cont (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) :
    Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => boundaryHam T fr p.1 p.2 := by
  unfold boundaryHam layerHam cornerHam
  refine (((continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun q => ?_))).add
    ((Complex.continuous_ofReal.comp ((continuous_apply none).comp continuous_fst)).smul
      continuous_const)).add (Continuous.matrix_diagonal (continuous_pi fun q => ?_)))
  · refine Complex.continuous_ofReal.comp ?_
    rcases q with i | ⟨ν, a⟩
    · simp only [cornerDiag, Sum.elim_inl]
      exact continuous_const
    · simp only [cornerDiag, Sum.elim_inr]
      fun_prop
  · refine Complex.continuous_ofReal.comp ?_
    rcases q with i | ⟨ν, a⟩
    · simp only [bumpDiag, Sum.elim_inl]
      fun_prop
    · simp only [bumpDiag, Sum.elim_inr]
      fun_prop

/-- The boundary weight `ρ` is jointly measurable. -/
private theorem marked_weight_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (k : LayerIdx m → ℂ) :
    Measurable fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => boundaryWeight T fr k p.1 p.2 := by
  have h1 : Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      boundaryHam T fr p.1 p.2 - Complex.I • layerProj fr :=
    (marked_ham_cont T fr).sub continuous_const
  have h2 : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
      vecSq (layerProj fr *ᵥ (R *ᵥ k)) := by
    unfold vecSq
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      (continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).norm.pow 2
  exact marked_meas_inv h1 h2

/-- The event `‖Π 𝒯⁻¹ Π‖ ≤ t` with `𝒯` invertible is measurable in the uniforms and the
bumps. -/
private theorem marked_good_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (t : ℝ) :
    MeasurableSet {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
      IsUnit (boundaryHam T fr p.1 p.2).det ∧
        resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr) t} := by
  have hc := marked_ham_cont (m := m) T fr
  set U := {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) | (boundaryHam T fr p.1 p.2).det ≠ 0}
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
  set F := fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
    layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr with hF
  have hFc : ContinuousOn F U := by
    have hg : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
        layerProj fr * R * layerProj fr :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hg.comp_continuousOn (marked_inv_contOn hc)
  have hO := hFc.isOpen_inter_preimage hUo hCc.isOpen_compl
  have e : {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
      IsUnit (boundaryHam T fr p.1 p.2).det ∧
        resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr) t} =
      U \ (U ∩ F ⁻¹' Cᶜ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, hU, hC, hF, isUnit_iff_ne_zero]
    tauto
  rw [e]
  exact hUo.measurableSet.diff hO.measurableSet

/-! ### The laws of the boundary variables -/

/-- The bump law of positive half-width is a probability measure. -/
private theorem marked_bumpLaw_prob {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
  refine ⟨?_⟩
  rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall fun y =>
      div_nonneg (h2 _) hw.le), integral_div, Measure.integral_comp_div, h1, smul_eq_mul,
    abs_of_pos hw, mul_one, div_self hw.ne', ENNReal.ofReal_one]

/-- The uniform law of positive half-width is a probability measure. -/
private theorem marked_unifLaw_prob {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (unifLaw h) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> simp [ENNReal.ofReal_eq_zero, hh]

/-- The product of the 13 uniform laws is a constant multiple of the Lebesgue measure on the box
`layerBox h`. -/
private theorem marked_unif_pi {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ≥0∞, (Measure.pi fun _ : LayerVar => unifLaw h) =
      κ • volume.restrict (layerBox h) := by
  have := marked_unifLaw_prob hh
  have hmeas : MeasurableSet (Set.Icc (-h) h) := measurableSet_Icc
  refine ⟨∏ _i : LayerVar, (volume (Set.Icc (-h) h))⁻¹, Measure.pi_eq fun s hs => ?_⟩
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), layerBox,
    ← Set.pi_inter_distrib, volume_pi_pi, smul_eq_mul]
  simp only [unifLaw, cond_apply hmeas, Finset.prod_mul_distrib, Set.inter_comm (s _)]

/-- The weight `ρ_x` of the absorbed exterior matrix is the boundary weight. -/
private theorem marked_layerWeight (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (k : LayerIdx m → ℂ) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    layerWeight (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) fr k ω =
      boundaryWeight T fr k ω β := by
  simp only [layerWeight, boundaryWeight, marked_layerHam]

/-- (38.20): (38.1) conditionally on the boundary bumps, at
`h = L^{-D_b}`, with threshold `L^{5D_b + 2}`. -/
theorem boundary_estimate :
    ∃ c : ℝ, 0 < c ∧ ∀ Db : ℝ, 0 < Db → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ m : ℕ, m + 1 ≤ 80 * L →
      ∀ (fr : LayerFrame) (T : Matrix (LayerIdx m) (LayerIdx m) ℂ), Tᵀ = T → IsPassive T →
      ∀ k : LayerIdx m → ℂ,
        ENNReal.ofReal c * ∫⁻ p, ENNReal.ofReal (boundaryWeight T fr k p.1 p.2)
            ∂boundaryLaw m ((L : ℝ) ^ (-Db)) ≤
          ∫⁻ p in {p | IsUnit (boundaryHam T fr p.1 p.2).det ∧
              resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr)
                ((L : ℝ) ^ (5 * Db + 2))},
            ENNReal.ofReal (boundaryWeight T fr k p.1 p.2) ∂boundaryLaw m ((L : ℝ) ^ (-Db)) := by
  obtain ⟨C, c, hC, hc, Hw⟩ := weighted_estimate
  refine ⟨c, hc, fun Db hDb => ⟨max 1 ⌈80 * C⌉₊, fun L hL m hm fr T hT hP k => ?_⟩⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL80 : 80 * C ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hh0 : 0 < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  have hh1 : (L : ℝ) ^ (-Db) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL1) (by linarith)
  -- the threshold `C (1 + m) / h⁵` is at most `L^{5 D_b + 2}`
  have hpow : ((L : ℝ) ^ (-Db)) ^ 5 = ((L : ℝ) ^ (5 * Db))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_neg hLpos.le]
    congr 1
    push_cast
    ring
  have hA : 0 < (L : ℝ) ^ (5 * Db) := Real.rpow_pos_of_pos hLpos _
  have hm' : (1 : ℝ) + m ≤ 80 * L := by
    have : ((m + 1 : ℕ) : ℝ) ≤ ((80 * L : ℕ) : ℝ) := by exact_mod_cast hm
    push_cast at this
    linarith
  have ht0 : 0 ≤ C * (1 + m) / ((L : ℝ) ^ (-Db)) ^ 5 := by positivity
  have htt : C * (1 + m) / ((L : ℝ) ^ (-Db)) ^ 5 ≤ (L : ℝ) ^ (5 * Db + 2) := by
    rw [hpow, div_inv_eq_mul, Real.rpow_add hLpos, Real.rpow_two, mul_comm ((L : ℝ) ^ (5 * Db))]
    refine mul_le_mul_of_nonneg_right ?_ hA.le
    nlinarith
  -- the laws
  obtain ⟨κ, hκ⟩ := marked_unif_pi hh0
  have := marked_unifLaw_prob hh0
  have := marked_bumpLaw_prob hh0
  have hGm := marked_good_meas T fr ((L : ℝ) ^ (5 * Db + 2))
  have hfm : Measurable fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      ENNReal.ofReal (boundaryWeight T fr k p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (marked_weight_meas T fr k)
  -- (38.1) for fixed bumps
  have key : ∀ β : LayerIdx m → ℝ,
      ENNReal.ofReal c * ∫⁻ ω in layerBox ((L : ℝ) ^ (-Db)),
          ENNReal.ofReal (boundaryWeight T fr k ω β) ≤
        ∫⁻ ω in layerBox ((L : ℝ) ^ (-Db)),
          Set.indicator {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
            IsUnit (boundaryHam T fr p.1 p.2).det ∧
              resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr)
                ((L : ℝ) ^ (5 * Db + 2))}
            (fun p => ENNReal.ofReal (boundaryWeight T fr k p.1 p.2)) (ω, β) := by
    intro β
    obtain ⟨hTβ, hPβ⟩ := marked_absorb hT hP (bumpDiag fr β)
    have H := Hw m fr _ hh0 hh1 _ hTβ hPβ k
    simp only [ProjInvLe, marked_layerHam, marked_layerWeight] at H
    refine H.trans ?_
    have hS : MeasurableSet ((fun ω : LayerVar → ℝ => (ω, β)) ⁻¹'
        {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
          IsUnit (boundaryHam T fr p.1 p.2).det ∧
            resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr)
              ((L : ℝ) ^ (5 * Db + 2))}) :=
      measurable_prodMk_right hGm
    calc _ ≤ ∫⁻ ω in layerBox ((L : ℝ) ^ (-Db)) ∩ (fun ω : LayerVar → ℝ => (ω, β)) ⁻¹'
          {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
            IsUnit (boundaryHam T fr p.1 p.2).det ∧
              resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr)
                ((L : ℝ) ^ (5 * Db + 2))},
          ENNReal.ofReal (boundaryWeight T fr k ω β) := by
          refine lintegral_mono_set (Set.inter_subset_inter_right _ fun ω hω => ?_)
          exact ⟨hω.1, marked_resOpLe_mono ht0 htt hω.2⟩
      _ = _ := by
          rw [Set.inter_comm, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
          exact lintegral_congr fun ω => rfl
  -- average over the bumps
  rw [← lintegral_indicator hGm, boundaryLaw, lintegral_prod_symm _ hfm.aemeasurable,
    lintegral_prod_symm _ (hfm.indicator hGm).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun β => ?_
  rw [hκ, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_right (key β) κ

end Anderson2D.Boundary
