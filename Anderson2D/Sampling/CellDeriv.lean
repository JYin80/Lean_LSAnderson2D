module

public import Anderson2D.Sampling.Density
public import Anderson2D.Sampling.Bump
public import Anderson2D.Sampling.Calib
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Smooth versions of the branch densities, (39.2)

The relative densities `F₁ = p f/φ_M` and `F_c = p f_c/φ_M` of §39.1.1 have smooth versions
supported in the unit box, with equal root marginals and the derivative bounds (39.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-! ### The cell coordinates as a product -/

/-- `density_slotEquiv` agrees with `slotCoord`. -/
private theorem cellDens_slotEquiv_apply (L : ℕ)
    (p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ)) :
    density_slotEquiv L p = slotCoord L p := by
  funext s
  rcases s with _ | s | s
  · rfl
  · rfl
  · rfl

/-- The coordinate change of `slotCoord` preserves Lebesgue measure. -/
private theorem cellDens_slotEquiv_mp (L : ℕ) :
    MeasurePreserving (density_slotEquiv L) volume volume := by
  have h1 : MeasurePreserving (Prod.map (id : (punctSet L → ℝ) → _)
      (Prod.swap : ℝ × (LayerIdx (80 * L - 12) → ℝ) → _)) volume volume :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap)
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      (punctSet L → ℝ) × (LayerIdx (80 * L - 12) → ℝ) × ℝ → _) volume volume :=
    MeasurePreserving.symm _ ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have h3 : MeasurePreserving (Prod.map
      ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : punctSet L ⊕ LayerIdx (80 * L - 12) => ℝ)).symm) (id : ℝ → ℝ)) volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi_symm _).prod (MeasurePreserving.id _)
  have h4 : MeasurePreserving (MeasurableEquiv.piOptionEquivProd
      (fun _ : Option (punctSet L ⊕ LayerIdx (80 * L - 12)) => ℝ)).symm volume volume :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable, Measure.pi_map_piOptionEquivProd
      (fun _ => volume)⟩
  exact (h4.comp (h3.comp (h2.comp h1)))

/-! ### Generic measure-theoretic facts -/

/-- The image of a measure with density under a measurable equivalence. -/
private theorem cellDens_map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  simp

/-- Products of one-dimensional laws with real densities have the product density. -/
private theorem cellDens_pi_ofReal_withDensity {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ) (hg0 : ∀ i x,
    0 ≤ g i x)
    (hgi : ∀ i, Integrable (g i)) :
    Measure.pi (fun i => volume.withDensity fun x => ENNReal.ofReal (g i x)) =
      volume.withDensity fun z : ι → ℝ => ENNReal.ofReal (∏ i, g i (z i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, g i (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (g i) (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator (g i)) := fun i => (hgi i).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (g i) x :=
    fun i x => Set.indicator_nonneg (fun y _ => hg0 i y) x
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-! ### The bump -/

/-- `F_*` has compact support. -/
private theorem cellDens_bumpF_compact : HasCompactSupport bumpF := by
  obtain ⟨-, -, h3, -⟩ := bumpF_spec
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun y hy => h3 y ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- `F_*` is bounded by a constant at least one. -/
private theorem cellDens_bumpF_sup : ∃ K : ℝ, 1 ≤ K ∧ ∀ y, bumpF y ≤ K := by
  obtain ⟨-, h2, -, h4⟩ := bumpF_spec
  obtain ⟨K, hK⟩ := (h4 0).continuous.bounded_above_of_compact_support cellDens_bumpF_compact
  refine ⟨max K 1, le_max_right _ _, fun y => ?_⟩
  have := hK y
  rw [Real.norm_eq_abs, abs_of_nonneg (h2 y)] at this
  exact this.trans (le_max_left _ _)

/-- A second difference of a `C²` function with second derivative bounded by `K` is at most
`K t²`. -/
private theorem cellDens_second_diff_le {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {K : ℝ}
    (hK : ∀ x, |deriv (deriv F) x| ≤ K) (u t : ℝ) :
    |F (u + t) + F (u - t) - 2 * F u| ≤ K * t ^ 2 := by
  have hd1 : ∀ x, DifferentiableAt ℝ F x := fun x =>
    (hF.differentiable (by norm_num)) x
  have h1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.1 hF).2.2
  have hd2 : ∀ x, DifferentiableAt ℝ (deriv F) x := fun x => (h1.differentiable (by norm_num)) x
  wlog ht : 0 ≤ t generalizing t
  · have := this (-t) (by linarith)
    simpa [sub_eq_add_neg, add_comm, add_left_comm] using this
  have hlip : ∀ x y, |deriv F y - deriv F x| ≤ K * |y - x| := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv F) (C := K) (s := Set.univ)
      (fun x _ => hd2 x) (fun x _ => by simpa using hK x) convex_univ (Set.mem_univ x)
      (Set.mem_univ y)
    simpa using this
  let φ : ℝ → ℝ := fun s => F (u + s) + F (u - s) - 2 * F u
  have hφ : ∀ s, HasDerivAt φ (deriv F (u + s) - deriv F (u - s)) s := fun s => by
    have h1 : HasDerivAt (fun s => F (u + s)) (deriv F (u + s)) s :=
      (hd1 (u + s)).hasDerivAt.comp_const_add u s
    have h2 : HasDerivAt (fun s => F (u - s)) (-deriv F (u - s)) s :=
      (hd1 (u - s)).hasDerivAt.comp_const_sub u s
    have := (h1.add h2).sub_const (2 * F u)
    convert this using 1
  have hB : ∀ s : ℝ, HasDerivAt (fun s => K * s ^ 2) (2 * K * s) s := fun s => by
    have := (hasDerivAt_pow 2 s).const_mul K
    convert this using 1
    simp; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := φ) (f' := fun s => deriv F (u + s) - deriv F (u - s)) (a := 0) (b := t)
    (B := fun s => K * s ^ 2) (B' := fun s => 2 * K * s)
    (fun s _ => (hφ s).continuousAt.continuousWithinAt)
    (fun s _ => (hφ s).hasDerivWithinAt) (by simp [φ]; ring_nf) hB
    (fun s hs => by
      have h := hlip (u - s) (u + s)
      have hs0 : 0 ≤ s := hs.1
      rw [Real.norm_eq_abs]
      calc |deriv F (u + s) - deriv F (u - s)| ≤ K * |u + s - (u - s)| := h
        _ = 2 * K * s := by
          rw [show u + s - (u - s) = 2 * s by ring, abs_of_nonneg (by linarith)]; ring)
  have := key (x := t) ⟨ht, le_rfl⟩
  simpa [φ, Real.norm_eq_abs] using this

/-! ### The layer coordinates -/

section LayerCoords

variable {m : ℕ}

/-- `n_a` is nonzero and `|1 / n_a| = √3`. -/
private theorem cellDens_layerNormal_ne (a : Fin 3) : layerNormal a ≠ 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases a <;> simp [layerNormal]

/-- Each coordinate of the corner normal `n` has `|1 / n_a| = √3`. -/
private theorem cellDens_layerNormal_inv_abs (a : Fin 3) : |1 / layerNormal a| = Real.sqrt 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases a <;> simp [layerNormal, abs_div, abs_of_pos h3]

/-- The corner normal `n = (-1, -1, 1) / √3` has unit length. -/
private theorem cellDens_layerNormal_dot_self : layerNormal ⬝ᵥ layerNormal = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  simp [layerNormal, dotProduct, Fin.sum_univ_three]
  field_simp
  linarith

/-- `density_layerT fr` is the matrix of the bump diagonal `β ↦ bumpDiag fr β`. -/
private theorem cellDens_layerT_mulVec (fr : LayerFrame) (β : LayerIdx m → ℝ) :
    density_layerT fr *ᵥ β = bumpDiag fr β := by
  funext p
  rw [density_layerT, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rcases p with i | ⟨ν, a⟩
  · simp [density_layerD, density_layerW, Matrix.mulVec, dotProduct, bumpDiag, Fintype.sum_sum_type]
  · have hn := cellDens_layerNormal_ne a
    simp only [density_layerD, density_layerW, Matrix.mulVec, dotProduct, bumpDiag,
        Fintype.sum_sum_type,
      Sum.elim_inr, Matrix.of_apply]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three]
    field_simp

/-- The columns of `density_layerW fr` are orthonormal. -/
private theorem cellDens_layerW_gram (fr : LayerFrame) : (density_layerW (m := m) fr)ᵀ *
    density_layerW fr = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rcases q with i | ⟨ν, j⟩ <;> rcases q' with i' | ⟨ν', j'⟩
  · simp [density_layerW, eq_comm]
  · simp [density_layerW]
  · simp [density_layerW]
  · by_cases hν : ν = ν'
    · subst hν
      have h00 := fr.orthonormal ν 0 0
      have h01 := fr.orthonormal ν 0 1
      have h11 := fr.orthonormal ν 1 1
      have h10 := fr.orthonormal ν 1 0
      have hp0 := fr.perp ν 0
      have hp1 := fr.perp ν 1
      have hnn := cellDens_layerNormal_dot_self
      simp only [dotProduct, Fin.sum_univ_three] at h00 h01 h11 h10 hp0 hp1 hnn
      fin_cases j <;> fin_cases j' <;>
        simp [density_layerW, Fintype.sum_prod_type, Fin.sum_univ_three] <;>
            simp at h00 h01 h11 h10 <;>
        nlinarith
    · simp only [density_layerW, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, of_apply,
        mul_zero, Finset.sum_const_zero, mul_ite, ite_mul, zero_mul, Fintype.sum_prod_type,
        Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add,
        Sum.inr.injEq, Prod.mk.injEq, hν, false_and, ite_eq_right_iff]
      intro h
      exact absurd h.symm hν

/-- The matrix of the bump diagonal has determinant of modulus at least one. -/
private theorem cellDens_layerT_det (fr : LayerFrame) : 1 ≤ |(density_layerT (m := m) fr).det| := by
  have hW : |(density_layerW (m := m) fr).det| = 1 := by
    have h := congrArg Matrix.det (cellDens_layerW_gram (m := m) fr)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have : |(density_layerW (m := m) fr).det| * |(density_layerW (m := m) fr).det| = 1 := by
      rw [← abs_mul, h]; simp
    nlinarith [abs_nonneg (density_layerW (m := m) fr).det]
  rw [density_layerT, Matrix.det_mul, Matrix.det_diagonal, abs_mul, hW, mul_one, Finset.abs_prod]
  refine Finset.one_le_prod₀ fun q _ => ?_
  rcases q with i | ⟨ν, a⟩
  · simp [density_layerD]
  · simp only [density_layerD, Sum.elim_inr]
    rw [cellDens_layerNormal_inv_abs]
    rw [Real.one_le_sqrt]; norm_num

end LayerCoords

/-! ### Bounds for the bump laws -/

/-- The bump law of positive half-width has the density `F_*(y / w) / w`. -/
private theorem cellDens_bumpLaw_eq (w : ℝ) :
    bumpLaw w = volume.withDensity fun y => ENNReal.ofReal (bumpF (y / w) / w) := rfl

/-- The density of the bump law is integrable. -/
private theorem cellDens_bumpDens_integrable {w : ℝ} (hw : 0 < w) :
    Integrable fun y : ℝ => bumpF (y / w) / w := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  exact (hi.comp_div hw.ne').div_const w

/-! ### The layer law -/

section LayerLaw

variable {m : ℕ}

/-- The entries of the plane bases are at most one. -/
private theorem cellDens_frame_abs_le (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (a : Fin 3) :
    |fr.r ν j a| ≤ 1 := by
  have h1 : ∑ a, fr.r ν j a * fr.r ν j a = 1 := by
    simpa [dotProduct] using fr.orthonormal ν j j
  have h2 := Finset.single_le_sum (f := fun a => fr.r ν j a * fr.r ν j a)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
  rw [h1] at h2
  exact abs_le_one_iff_mul_self_le_one.2 h2

/-- A corner combination of three coefficients of modulus at most `h` has modulus at most `5h`. -/
private theorem cellDens_corner_abs_le (fr : LayerFrame) {h : ℝ} (hh : 0 ≤ h) (ν : Fin 4)
    (a : Fin 3)
    {x₀ x₁ x₂ : ℝ} (h₀ : |x₀| ≤ h) (h₁ : |x₁| ≤ h) (h₂ : |x₂| ≤ h) :
    |x₀ + x₁ * fr.r ν 0 a / layerNormal a + x₂ * fr.r ν 1 a / layerNormal a| ≤ 5 * h := by
  have hs : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hn : |1 / layerNormal a| ≤ 2 := (cellDens_layerNormal_inv_abs a).le.trans hs
  have e1 : |x₁ * fr.r ν 0 a / layerNormal a| ≤ 2 * h := by
    rw [show x₁ * fr.r ν 0 a / layerNormal a = x₁ * fr.r ν 0 a * (1 / layerNormal a) by ring,
      abs_mul, abs_mul]
    have := cellDens_frame_abs_le fr ν 0 a
    calc |x₁| * |fr.r ν 0 a| * |1 / layerNormal a| ≤ h * 1 * 2 :=
        mul_le_mul (mul_le_mul h₁ this (abs_nonneg _) hh) hn (abs_nonneg _) (by positivity)
      _ = 2 * h := by ring
  have e2 : |x₂ * fr.r ν 1 a / layerNormal a| ≤ 2 * h := by
    rw [show x₂ * fr.r ν 1 a / layerNormal a = x₂ * fr.r ν 1 a * (1 / layerNormal a) by ring,
      abs_mul, abs_mul]
    have := cellDens_frame_abs_le fr ν 1 a
    calc |x₂| * |fr.r ν 1 a| * |1 / layerNormal a| ≤ h * 1 * 2 :=
        mul_le_mul (mul_le_mul h₂ this (abs_nonneg _) hh) hn (abs_nonneg _) (by positivity)
      _ = 2 * h := by ring
  calc _ ≤ |x₀ + x₁ * fr.r ν 0 a / layerNormal a| + |x₂ * fr.r ν 1 a / layerNormal a| :=
        abs_add_le _ _
    _ ≤ |x₀| + |x₁ * fr.r ν 0 a / layerNormal a| + |x₂ * fr.r ν 1 a / layerNormal a| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 5 * h := by linarith

/-- The layer coordinates are the side shift plus the bump diagonal. -/
private theorem cellDens_layerOf_eq (fr : LayerFrame) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    density_layerOf fr ω β = density_layerShift fr ω + bumpDiag fr β := rfl

/-- The bump diagonal of coordinates of modulus at most `h` has modulus at most `5 h`. -/
private theorem cellDens_bumpDiag_abs_le (fr : LayerFrame) {h : ℝ} (hh : 0 ≤ h) {β : LayerIdx m → ℝ}
    (hβ : ∀ q, |β q| ≤ h) (q : LayerIdx m) : |bumpDiag fr β q| ≤ 5 * h := by
  rcases q with i | ⟨ν, a⟩
  · simp only [bumpDiag, Sum.elim_inl]
    linarith [hβ (Sum.inl i)]
  · simp only [bumpDiag, Sum.elim_inr]
    exact cellDens_corner_abs_le fr hh ν a (hβ _) (hβ _) (hβ _)

/-- The layer shift of boundary uniforms of modulus at most `h` has modulus at most
`5 h`. -/
private theorem cellDens_layerShift_abs_le (fr : LayerFrame) {h : ℝ} (hh : 0 ≤ h) {ω : LayerVar → ℝ}
    (hω : ∀ c, |ω c| ≤ h) (q : LayerIdx m) : |density_layerShift fr ω q| ≤ 5 * h := by
  rcases q with i | ⟨ν, a⟩
  · simp only [density_layerShift, cornerDiag, Sum.elim_inl, Sum.isLeft_inl, ite_true, add_zero]
    linarith [hω none]
  · have : (Sum.inr (ν, a) : LayerIdx m).isLeft = false := rfl
    simp only [density_layerShift, cornerDiag, Sum.elim_inr, this, Bool.false_eq_true, ite_false,
      zero_add]
    exact cellDens_corner_abs_le fr hh ν a (hω _) (hω _) (hω _)

end LayerLaw

section LayerLaw2

variable {m : ℕ}

/-- The bump law of positive half-width is a probability measure. -/
private theorem cellDens_bumpLaw_prob {w : ℝ} (hw : 0 < w) : IsProbabilityMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  refine ⟨?_⟩
  rw [cellDens_bumpLaw_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (cellDens_bumpDens_integrable hw)
      (Filter.Eventually.of_forall fun y => div_nonneg (h2 _) hw.le),
    integral_div, Measure.integral_comp_div, h1, smul_eq_mul, abs_of_pos hw, mul_one,
    div_self hw.ne', ENNReal.ofReal_one]

/-- `bumpDiag fr` is the linear map of the matrix `density_layerT fr`. -/
private theorem cellDens_bumpDiag_eq_toLin (fr : LayerFrame) :
    (bumpDiag fr : (LayerIdx m → ℝ) → LayerIdx m → ℝ) = ⇑(Matrix.toLin' (density_layerT fr)) := by
  funext β
  rw [Matrix.toLin'_apply, cellDens_layerT_mulVec]

/-- `bumpDiag fr` is continuous. -/
private theorem cellDens_bumpDiag_cont (fr : LayerFrame) :
    Continuous (bumpDiag fr : (LayerIdx m → ℝ) → LayerIdx m → ℝ) := by
  rw [cellDens_bumpDiag_eq_toLin]
  exact LinearMap.continuous_of_finiteDimensional _

/-- `density_layerShift fr` is continuous. -/
private theorem cellDens_layerShift_cont (fr : LayerFrame) : Continuous (density_layerShift (m :=
    m) fr) := by
  refine continuous_pi fun q => ?_
  rcases q with i | ⟨ν, a⟩
  · simp only [density_layerShift, cornerDiag, Sum.elim_inl, Sum.isLeft_inl, ite_true, add_zero]
    fun_prop
  · have : (Sum.inr (ν, a) : LayerIdx m).isLeft = false := rfl
    simp only [density_layerShift, cornerDiag, Sum.elim_inr, this, Bool.false_eq_true, ite_false,
      zero_add]
    fun_prop

/-- The layer coordinates are a measurable function of the boundary variables. -/
private theorem cellDens_layerOf_meas (fr : LayerFrame) :
    Measurable fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => density_layerOf fr p.1 p.2 := by
  simp only [cellDens_layerOf_eq]
  exact ((cellDens_layerShift_cont fr).comp continuous_fst).add
    ((cellDens_bumpDiag_cont fr).comp continuous_snd) |>.measurable

/-- The uniform law on `[-h, h]` with `h > 0` is a probability measure. -/
private theorem cellDens_unifLaw_prob {h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (unifLaw h) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> simp [ENNReal.ofReal_eq_zero, hh]

/-- The uniform law on `[-h, h]` lives on `|x| ≤ h`. -/
private theorem cellDens_unifLaw_ae {h : ℝ} : ∀ᵐ x ∂unifLaw h, |x| ≤ h := by
  have := ae_cond_mem (μ := (volume : Measure ℝ)) (s := Set.Icc (-h) h) measurableSet_Icc
  filter_upwards [this] with x hx
  exact abs_le.2 hx

/-- A product of uniform laws on `[-h, h]` lives on the cube `|ω_c| ≤ h`. -/
private theorem cellDens_pi_unifLaw_ae {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ι => unifLaw h), ∀ c, |ω c| ≤ h := by
  have := cellDens_unifLaw_prob hh
  rw [ae_all_iff]
  intro c
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => unifLaw h) (i := c)).eventually
    cellDens_unifLaw_ae

end LayerLaw2

/-! ### The interior law and the root -/

section Interior

variable {α n 𝕜 : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] [Field 𝕜]
  [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableInv 𝕜]

omit [MeasurableInv 𝕜] in
/-- The determinant of a measurably varying matrix is measurable. -/
private theorem cellDens_meas_det {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) : Measurable fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem cellDens_meas_inv {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (i j : n) : Measurable fun a => (M a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (cellDens_meas_det hM).inv.mul (cellDens_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

/-- The coordinates of `A⁻¹ v` are measurable in a measurable family `A`. -/
private theorem cellDens_meas_inv_mulVec {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (v : n → 𝕜) (i : n) :
    Measurable fun a => ((M a)⁻¹ *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (cellDens_meas_inv hM i j).mul_const _

end Interior

/-- The calibrated root is a measurable function of the interior potential. -/
private theorem cellDens_calRoot_meas (L : ℕ) (E : ℝ) : Measurable fun v : punctSet L → ℝ =>
    calRoot L v E := by
  unfold calRoot
  refine measurable_const.add ?_
  simp only [dotProduct]
  refine Finset.measurable_sum _ fun x _ => (cellDens_meas_inv_mulVec
    (fun i j => ?_) (rootCol L) x).const_mul _
  simp only [cellMat, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> fun_prop

/-- `branchPot` is the profile `density_rimProfile` plus the jitter. -/
private theorem cellDens_branchPot_eq (L : ℕ) (v₀ : punctSet L → ℝ) (υ : ℝ) (ζ : punctSet L → ℝ) :
    branchPot L v₀ υ ζ = density_rimProfile L v₀ υ + ζ := rfl

/-- The profile `υ ↦ v⁰ + υ 1_{Z⁺}` is measurable. -/
private theorem cellDens_rimProfile_meas (L : ℕ) (v₀ : punctSet L → ℝ) :
    Measurable (density_rimProfile L v₀) := by
  refine measurable_pi_iff.2 fun x => ?_
  simp only [density_rimProfile]
  split_ifs <;> fun_prop

/-- The interior potential of the marked branch is measurable in `(υ, ζ)`. -/
private theorem cellDens_branchPot_meas (L : ℕ) (v₀ : punctSet L → ℝ) :
    Measurable fun p : ℝ × (punctSet L → ℝ) => branchPot L v₀ p.1 p.2 := by
  simp only [cellDens_branchPot_eq]
  exact ((cellDens_rimProfile_meas L v₀).comp measurable_fst).add measurable_snd

/-! ### The marked law as a sheared product -/

/-- The shear `density_rootShear` preserves Lebesgue measure. -/
private theorem cellDens_rootShear_mp (L : ℕ) (E : ℝ) : MeasurePreserving (density_rootShear L E)
    volume volume := by
  have hg : Measurable (Function.uncurry fun (yJ : punctSet L → ℝ)
      (r : ℝ × (LayerIdx (80 * L - 12) → ℝ)) => (calRoot L yJ E + r.1, r.2)) := by
    have := cellDens_calRoot_meas L E
    fun_prop
  exact MeasurePreserving.skew_product (μa := (volume : Measure (punctSet L → ℝ)))
    (μb := volume) (μc := (volume : Measure (ℝ × (LayerIdx (80 * L - 12) → ℝ)))) (μd := volume)
    (f := id) (MeasurePreserving.id _)
    (g := fun yJ r => (calRoot L yJ E + r.1, r.2)) hg
    (ae_of_all _ fun yJ => ((measurePreserving_add_left volume (calRoot L yJ E)).prod
      (MeasurePreserving.id _)).map_eq)

/-- The jitter widths are positive for positive `w` and `ε`. -/
private theorem cellDens_jitterWidth_pos (L : ℕ) {w ε : ℝ} (hw : 0 < w) (hε : 0 <
    ε) (x : punctSet L) :
    0 < jitterWidth L w ε x := by
  unfold jitterWidth
  split_ifs
  · exact mul_pos hε hw
  · exact hw

/-- The marked law is the shear of the product of the interior law, the scaled root bump and
the layer law. -/
private theorem cellDens_markedLaw_eq (L : ℕ) (hL : 0 < L) (fr : LayerFrame) (v₀ : punctSet L →
    ℝ) (E D₁ D₂ Db : ℝ)
    (hε : 0 < shellResp L v₀ E) :
    markedLaw L fr v₀ E D₁ D₂ Db =
      ((density_interiorLaw L v₀ D₁ D₂ (shellResp L v₀ E)).prod
        (((bumpLaw 1).map fun b => shellResp L v₀ E ^ 2 * b).prod
          (density_layerLaw (80 * L - 12) fr ((L : ℝ) ^ (-Db))))).map (density_rootShear L E) := by
  set e := shellResp L v₀ E ^ 2 with he
  set μ1 := unifLaw ((L : ℝ) ^ (-D₁))
  set μ2 := Measure.pi fun x => bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)
  set μ3 := bumpLaw 1
  set μ4 := boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))
  let F : ((ℝ × (punctSet L → ℝ)) × (ℝ × ((LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ)))) →
      (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) := fun q =>
    (branchPot L v₀ q.1.1 q.1.2, e * q.2.1, density_layerOf fr q.2.2.1 q.2.2.2)
  have hF : Measurable F := by
    have h1 := cellDens_branchPot_meas L v₀
    have h2 := cellDens_layerOf_meas (m := 80 * L - 12) fr
    fun_prop
  have hmark : markedSample L fr v₀ E =
      (density_rootShear L E) ∘ F ∘ (MeasurableEquiv.prodAssoc.symm :
        MarkedVar L → (ℝ × (punctSet L → ℝ)) × (ℝ × ((LayerVar → ℝ) ×
          (LayerIdx (80 * L - 12) → ℝ)))) := rfl
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have : IsProbabilityMeasure μ1 := cellDens_unifLaw_prob (Real.rpow_pos_of_pos hLpos _)
  have : ∀ x,
      IsProbabilityMeasure (bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)) :=
    fun x => cellDens_bumpLaw_prob (cellDens_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x)
  have : IsProbabilityMeasure μ3 := cellDens_bumpLaw_prob one_pos
  have : IsProbabilityMeasure μ4 := by
    have h0 := cellDens_unifLaw_prob (Real.rpow_pos_of_pos hLpos (-Db))
    have h1 := cellDens_bumpLaw_prob (Real.rpow_pos_of_pos hLpos (-Db))
    change IsProbabilityMeasure ((Measure.pi fun _ : LayerVar => unifLaw ((L : ℝ) ^ (-Db))).prod
      (Measure.pi fun _ : LayerIdx (80 * L - 12) => bumpLaw ((L : ℝ) ^ (-Db))))
    infer_instance
  have hassoc : (μ1.prod (μ2.prod (μ3.prod μ4))).map (MeasurableEquiv.prodAssoc.symm) =
      (μ1.prod μ2).prod (μ3.prod μ4) := by
    have := MeasurableEquiv.map_symm_map (μ :=
        (μ1.prod μ2).prod (μ3.prod μ4)) MeasurableEquiv.prodAssoc
    rw [Measure.prodAssoc_prod] at this
    exact this
  have hf1 : Measurable fun p : ℝ × (punctSet L → ℝ) => branchPot L v₀ p.1 p.2 :=
    cellDens_branchPot_meas L v₀
  have hf2 : Measurable fun b : ℝ => e * b := measurable_const.mul measurable_id
  have hf3 := cellDens_layerOf_meas (m := 80 * L - 12) fr
  have hFeq : F = Prod.map (fun p : ℝ × (punctSet L → ℝ) => branchPot L v₀ p.1 p.2)
      (Prod.map (fun b : ℝ => e * b)
        (fun p : (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ) => density_layerOf fr p.1 p.2)) :=
            rfl
  unfold markedLaw markedPrior
  rw [hmark, ← Measure.map_map (density_rootShear L E).measurable (hF.comp
    MeasurableEquiv.prodAssoc.symm.measurable), ← Measure.map_map hF
    MeasurableEquiv.prodAssoc.symm.measurable, hassoc]
  congr 1
  rw [hFeq, ← Measure.map_prod_map _ _ hf1 (hf2.prodMap hf3),
    ← Measure.map_prod_map _ _ hf2 hf3]
  rfl

/-! ### The density of the marked law -/

/-- The root density is measurable. -/
private theorem cellDens_rootDens_meas (e : ℝ) : Measurable (density_rootDens e) := by
  have := (bumpF_spec.2.2.2 0).continuous
  unfold density_rootDens
  fun_prop

/-- The scaled root bump. -/
private theorem cellDens_bumpLaw_scale {e : ℝ} (he : 0 < e) :
    (bumpLaw 1).map (fun b => e * b) =
      volume.withDensity fun s => ENNReal.ofReal (density_rootDens e s) := by
  have hmeas : Measurable fun y : ℝ => ENNReal.ofReal (bumpF (y / 1) / 1) := by
    have := (bumpF_spec.2.2.2 0).continuous
    fun_prop
  have h1 :=
      cellDens_map_withDensity_equiv (volume : Measure ℝ) (MeasurableEquiv.mulLeft₀ e he.ne') hmeas
  have e1 : (fun b : ℝ => e * b) = ⇑(MeasurableEquiv.mulLeft₀ e he.ne') := rfl
  rw [cellDens_bumpLaw_eq, e1, h1, MeasurableEquiv.coe_mulLeft₀, Real.map_volume_mul_left he.ne',
    withDensity_smul_measure, ← withDensity_smul _ (by
      have := (bumpF_spec.2.2.2 0).continuous
      fun_prop)]
  congr 1
  funext s
  simp only [Pi.smul_apply, Function.comp, MeasurableEquiv.symm_mulLeft₀, density_rootDens,
    smul_eq_mul, MeasurableEquiv.coe_mulLeft₀, div_one]
  rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (inv_pos.2 he)]
  congr 1
  field_simp

/-- Once the interior and layer laws have densities `k_J`, `k_L`, the marked law in cell
coordinates has the density `k_J(y_J) R(y₀ - c(y_J)) k_L(y_L)`, §39.1.1. -/
private theorem cellDens_cellMarked_eq (L : ℕ) (hL : 0 < L) (fr : LayerFrame) (v₀ : punctSet L → ℝ)
    (E D₁ D₂ Db : ℝ) (hε : 0 < shellResp L v₀ E) (kJ : (punctSet L → ℝ) → ℝ)
    (kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ) (hkJ : Measurable kJ) (hkL : Measurable kL)
    (hJ : density_interiorLaw L v₀ D₁ D₂ (shellResp L v₀ E) =
      volume.withDensity fun x => ENNReal.ofReal (kJ x))
    (hLay : density_layerLaw (80 * L - 12) fr ((L : ℝ) ^ (-Db)) =
      volume.withDensity fun x => ENNReal.ofReal (kL x)) :
    (markedLaw L fr v₀ E D₁ D₂ Db).map (slotCoord L) =
      volume.withDensity fun y : CellCoord L =>
        ENNReal.ofReal (kJ (density_cellJ L y)) *
          (ENNReal.ofReal (density_rootDens (shellResp L v₀ E ^ 2) (y none -
              calRoot L (density_cellJ L y) E)) *
            ENNReal.ofReal (kL (density_cellL L y))) := by
  set R := density_rootDens (shellResp L v₀ E ^ 2) with hR
  have hRm : Measurable fun s => ENNReal.ofReal (R s) :=
    (cellDens_rootDens_meas _).ennreal_ofReal
  have hLm : Measurable fun x => ENNReal.ofReal (kL x) := hkL.ennreal_ofReal
  have hJm : Measurable fun x => ENNReal.ofReal (kJ x) := hkJ.ennreal_ofReal
  have hRL : Measurable fun z : ℝ × (LayerIdx (80 * L - 12) → ℝ) =>
      ENNReal.ofReal (R z.1) * ENNReal.ofReal (kL z.2) :=
    (hRm.comp measurable_fst).mul (hLm.comp measurable_snd)
  rw [cellDens_markedLaw_eq L hL fr v₀ E D₁ D₂ Db hε, hJ, hLay,
    cellDens_bumpLaw_scale (pow_pos hε 2),
    prod_withDensity hRm hLm, prod_withDensity hJm hRL]
  have hG : Measurable fun p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) =>
      ENNReal.ofReal (kJ p.1) * (ENNReal.ofReal (R p.2.1) * ENNReal.ofReal (kL p.2.2)) :=
    (hJm.comp measurable_fst).mul ((hRm.comp (measurable_fst.comp measurable_snd)).mul
      (hLm.comp (measurable_snd.comp measurable_snd)))
  have hv : ((volume : Measure (punctSet L → ℝ)).prod
      ((volume : Measure ℝ).prod (volume : Measure (LayerIdx (80 * L - 12) → ℝ)))) = volume := rfl
  rw [hv, cellDens_map_withDensity_equiv volume (density_rootShear L E) hG,
      (cellDens_rootShear_mp L E).map_eq]
  have hG2 : Measurable ((fun p : (punctSet L → ℝ) × ℝ × (LayerIdx (80 * L - 12) → ℝ) =>
      ENNReal.ofReal (kJ p.1) * (ENNReal.ofReal (R p.2.1) * ENNReal.ofReal (kL p.2.2))) ∘
        (density_rootShear L E).symm) := hG.comp (density_rootShear L E).symm.measurable
  have hc : slotCoord L = ⇑(density_slotEquiv L) := funext fun p =>
      (cellDens_slotEquiv_apply L p).symm
  rw [hc, cellDens_map_withDensity_equiv volume (density_slotEquiv L) hG2,
      (cellDens_slotEquiv_mp L).map_eq]
  congr 1

/-! ### The law (37.3) of one root shift -/

section ShiftLaw

variable {χ : ℝ → ℝ}

/-- A shift cutoff takes values in `[0, 1]`. -/
private theorem cellDens_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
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

/-- A shift cutoff is measurable. -/
private theorem cellDens_chi_meas (hχ : IsShiftCutoff χ) : Measurable χ := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact hK.continuous.measurable

/-- The Cauchy law centred at `0` is symmetric. -/
private theorem cellDens_cauchy_symm (b : ℝ≥0) : (cauchyMeasure 0 b).map Neg.neg =
    cauchyMeasure 0 b := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.map_dirac' measurable_neg, neg_zero]
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb]
    have h := cellDens_map_withDensity_equiv (volume : Measure ℝ) (MeasurableEquiv.neg ℝ)
      (measurable_cauchyPDF 0 b)
    have e : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) = Neg.neg := rfl
    rw [e] at h
    rw [h]
    have h2 : (volume : Measure ℝ).map Neg.neg = volume := Measure.map_neg_eq_self _
    rw [h2]
    congr 1
    funext x
    simp only [Function.comp, MeasurableEquiv.symm_neg, cauchyPDF_def, cauchyPDFReal_def]
    have e' : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) x = -x := rfl
    rw [e']
    congr 1
    simp

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem cellDens_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The unnormalised law (37.3). -/
private theorem cellDens_shiftMass_ne_zero (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠ 0 := by
  intro h0
  have hsub : Set.Icc (-(A / 2)) (A / 2) ⊆ Set.univ := Set.subset_univ _
  have h1 := measure_mono_null hsub h0
  rw [withDensity_apply _ measurableSet_Icc,
    setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
      simp only
      rw [hχ.2.2.2.1 (y / A) (by
        rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
        have := abs_le.2 ⟨hy.1, hy.2⟩
        linarith), ENNReal.ofReal_one])] at h1
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    at h1
  exact cellDens_cauchy_Icc_ne (by linarith) b h1

/-- The mass of `χ(y / A)` under the Cauchy law is finite. -/
private theorem cellDens_shiftMass_ne_top (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠ ⊤ := by
  rw [withDensity_apply _ MeasurableSet.univ]
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (cellDens_chi_mem hχ _).2

/-- The law (37.3) is a probability measure. -/
private theorem cellDens_shiftLaw_prob (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (cellDens_shiftMass_ne_zero hχ hA b)
    (cellDens_shiftMass_ne_top hχ A b)

/-- The law (37.3) gives no mass to `|y| > A`. -/
private theorem cellDens_shiftLaw_support (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    shiftLaw χ A b {y | A < |y|} = 0 := by
  have hs : MeasurableSet {y : ℝ | A < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  unfold shiftLaw
  simp only
  rw [smul_apply, withDensity_apply _ hs, smul_eq_mul]
  have h0 : ∫⁻ y in {y | A < |y|}, ENNReal.ofReal (χ (y / A)) ∂cauchyMeasure 0 b = 0 := by
    rw [setLIntegral_congr_fun hs (g := fun _ => 0)
      (fun y hy => by
        simp only
        rw [hχ.2.2.2.2 (y / A) (by
          rw [abs_div, abs_of_pos hA, lt_div_iff₀ hA]; simpa using hy), ENNReal.ofReal_zero])]
    simp
  rw [h0, mul_zero]

/-- The law (37.3) is symmetric. -/
private theorem cellDens_shiftLaw_symm (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    (shiftLaw χ A b).map Neg.neg = shiftLaw χ A b := by
  unfold shiftLaw
  simp only
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A)) :=
    ((cellDens_chi_meas hχ).comp (measurable_id.div_const A)).ennreal_ofReal
  rw [Measure.map_smul _ measurable_neg.aemeasurable]
  have h := cellDens_map_withDensity_equiv (cauchyMeasure 0 b) (MeasurableEquiv.neg ℝ) hm
  have e : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) = Neg.neg := rfl
  rw [e] at h
  have hmap : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))).map
      Neg.neg = (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) := by
    rw [h, cellDens_cauchy_symm b]
    congr 1
    funext y
    have e' : (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) y = -y := rfl
    simp only [Function.comp, MeasurableEquiv.symm_neg, e']
    rw [neg_div, hχ.1]
  rw [hmap]

end ShiftLaw

/-! ### The conditioned total shift -/

section Total

variable {χ : ℝ → ℝ}

/-- The sum of the coordinates is measurable. -/
private theorem cellDens_totalShiftRaw_meas {n : ℕ} :
    Measurable fun y : Fin n → ℝ => ∑ k, y k :=
  Finset.measurable_sum _ fun k _ => measurable_pi_apply k

/-- The total shift is symmetric when every shift is. -/
private theorem cellDens_totalShiftRaw_symm (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {n : ℕ}
    (b : Fin n → ℝ≥0) :
    (density_totalShiftRaw χ A b).map Neg.neg = density_totalShiftRaw χ A b := by
  have := fun k => cellDens_shiftLaw_prob hχ hA (b k)
  have : ∀ k, IsProbabilityMeasure ((shiftLaw χ A (b k)).map (Neg.neg : ℝ → ℝ)) := fun k =>
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  unfold density_totalShiftRaw
  rw [Measure.map_map measurable_neg cellDens_totalShiftRaw_meas]
  have hn : (Neg.neg ∘ fun y : Fin n → ℝ => ∑ k, y k) =
      (fun y : Fin n → ℝ => ∑ k, y k) ∘ (fun y i => (Neg.neg : ℝ → ℝ) (y i)) := by
    funext y
    simp [Finset.sum_neg_distrib]
  rw [hn, ← Measure.map_map cellDens_totalShiftRaw_meas (by fun_prop),
    Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  congr 2
  funext k
  exact cellDens_shiftLaw_symm hχ A (b k)

/-- The total shift is almost surely bounded by `n A`. -/
private theorem cellDens_totalShiftRaw_ae (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {n : ℕ}
    (b : Fin n → ℝ≥0) : ∀ᵐ y ∂(Measure.pi fun k => shiftLaw χ A (b k)), |∑ k, y k| ≤ n * A := by
  have := fun k => cellDens_shiftLaw_prob hχ hA (b k)
  have h : ∀ᵐ y ∂(Measure.pi fun k => shiftLaw χ A (b k)), ∀ k, |y k| ≤ A := by
    rw [ae_all_iff]
    intro k
    have := (Measure.tendsto_eval_ae_ae (μ := fun k => shiftLaw χ A (b k)) (i := k)).eventually
      (show ∀ᵐ x ∂(shiftLaw χ A (b k)), |x| ≤ A from by
        filter_upwards
            [measure_eq_zero_iff_ae_notMem.1 (cellDens_shiftLaw_support hχ hA (b k))] with x hx
        simpa using hx)
    exact this
  filter_upwards [h] with y hy
  calc |∑ k, y k| ≤ ∑ k, |y k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, A := Finset.sum_le_sum fun k _ => hy k
    _ = n * A := by simp

/-- The facts on the conditioned total shift used by the completion. -/
private theorem cellDens_totalShift_facts (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (b : Fin n → ℝ≥0) (σ A d : ℝ), 0 < A → 0 < d →
      (∑ k, (b k : ℝ)) ≤ σ → σ ≤ A → C * (σ / d) ≤ 1 / 2 →
      IsProbabilityMeasure (totalShiftLaw χ A d b) ∧
      (totalShiftLaw χ A d b).map Neg.neg = totalShiftLaw χ A d b ∧
      totalShiftLaw χ A d b {x | d < |x|} = 0 ∧
      ∫ x, x ^ 2 ∂(totalShiftLaw χ A d b) ≤ 2 * (C * σ * A) := by
  obtain ⟨C, hC, H⟩ := shift_sum_tail hχ
  refine ⟨C, hC, fun n b σ A d hA hd hsum hσA hsmall => ?_⟩
  have := fun k => cellDens_shiftLaw_prob hχ hA (b k)
  have : IsProbabilityMeasure (density_totalShiftRaw χ A b) := by
    unfold density_totalShiftRaw
    exact (Measure.isProbabilityMeasure_map_iff cellDens_totalShiftRaw_meas.aemeasurable).2
        inferInstance
  obtain ⟨htail, hmom⟩ := H n b σ A d hA hsum hσA hd Finset.univ
  set S : Set ℝ := {x | |x| ≤ d} with hS
  have hSm : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have hσ0 : 0 ≤ σ := (Finset.sum_nonneg fun k _ => (b k).coe_nonneg).trans hsum
  have hhalf : 1 / 2 ≤ (density_totalShiftRaw χ A b).real S := by
    have hc : (density_totalShiftRaw χ A b).real Sᶜ ≤ 1 / 2 := by
      have : (density_totalShiftRaw χ A b).real Sᶜ =
          (Measure.pi fun k => shiftLaw χ A (b k)).real {y | d < |∑ k ∈ Finset.univ, y k|} := by
        unfold Measure.real
        congr 1
        unfold density_totalShiftRaw
        rw [Measure.map_apply cellDens_totalShiftRaw_meas hSm.compl]
        congr 1
        ext y
        simp [hS]
      rw [this]
      refine htail.trans ?_
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans hsmall
    rw [probReal_compl_eq_one_sub hSm] at hc
    linarith
  have hint : Integrable (fun x : ℝ => x ^ 2) (density_totalShiftRaw χ A b) := by
    unfold density_totalShiftRaw
    refine (integrable_map_measure (by fun_prop) cellDens_totalShiftRaw_meas.aemeasurable).2 ?_
    refine Integrable.of_bound (C := (n * A) ^ 2) (by fun_prop) ?_
    filter_upwards [cellDens_totalShiftRaw_ae hχ hA b] with y hy
    rw [Function.comp, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  obtain ⟨hsymm, hm2⟩ :=
      cond_symm_moment (density_totalShiftRaw χ A b) (cellDens_totalShiftRaw_symm hχ hA b) d hhalf
      hint
  have hpos : density_totalShiftRaw χ A b S ≠ 0 := by
    intro h0
    have : (density_totalShiftRaw χ A b).real S = 0 := by simp [Measure.real, h0]
    linarith
  refine ⟨cond_isProbabilityMeasure_of_finite hpos (measure_ne_top _ _), hsymm, ?_, ?_⟩
  · unfold totalShiftLaw
    rw [cond_apply hSm]
    have : S ∩ {x : ℝ | d < |x|} = ∅ := by
      ext x; simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this]; simp
  · refine hm2.trans ?_
    have : ∫ x, x ^ 2 ∂(density_totalShiftRaw χ A b) ≤ C * σ * A := by
      unfold density_totalShiftRaw
      rw [integral_map cellDens_totalShiftRaw_meas.aemeasurable (by fun_prop)]
      exact hmom
    linarith

end Total

/-! ### The completed law as a convolution at the root -/

private theorem cellDens_rootShift_eq (L : ℕ) (d : ℝ) (y : CellCoord L) :
    rootShift L d y = y + Pi.single none d := by
  funext s
  cases s with
  | none => simp [rootShift]
  | some t => simp [rootShift]

/-- `rootShift` preserves Lebesgue measure. -/
private theorem cellDens_rootShift_mp (L : ℕ) (d : ℝ) :
    MeasurePreserving (fun y : CellCoord L => rootShift L d y) volume volume := by
  have h := measurePreserving_add_right (volume : Measure (CellCoord L)) (Pi.single none d)
  have e : (fun y : CellCoord L => rootShift L d y) = fun y => y + Pi.single none d := by
    funext y; exact cellDens_rootShift_eq L d y
  rw [e]; exact h

/-- Adding an independent shift `d ~ ν` to the root of a law with density `F` gives the density
`y ↦ ∫ F(y - d e₀) dν(d)`. -/
private theorem cellDens_completion_formula (L : ℕ) {F : CellCoord L →
    ℝ≥0∞} (hF : Measurable F) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    ((volume.withDensity F).prod ν).map (fun p : CellCoord L × ℝ => rootShift L p.2 p.1) =
      volume.withDensity fun y => ∫⁻ d, F (rootShift L (-d) y) ∂ν := by
  have hjoint : Measurable fun q : ℝ × CellCoord L => F (rootShift L (-q.1) q.2) :=
    hF.comp ((density_rootShift_meas L).comp (measurable_snd.prodMk measurable_fst.neg))
  ext S hS
  rw [Measure.map_apply (density_rootShift_meas L) hS,
      Measure.prod_apply_symm ((density_rootShift_meas L) hS)]
  have h1 : ∀ d : ℝ, (volume.withDensity F) ((fun x : CellCoord L => (x, d)) ⁻¹'
      ((fun p : CellCoord L × ℝ => rootShift L p.2 p.1) ⁻¹' S)) =
      ∫⁻ y in S, F (rootShift L (-d) y) ∂volume := by
    intro d
    have h2 : (fun x : CellCoord L => (x, d)) ⁻¹'
        ((fun p : CellCoord L × ℝ => rootShift L p.2 p.1) ⁻¹' S) = (density_rootEquiv L d) ⁻¹' S :=
            rfl
    have h3 : (volume : Measure (CellCoord L)).map (density_rootEquiv L d) = volume :=
      (cellDens_rootShift_mp L d).map_eq
    rw [h2, ← MeasurableEquiv.map_apply,
        cellDens_map_withDensity_equiv volume (density_rootEquiv L d) hF, h3,
      withDensity_apply _ hS]
    rfl
  simp_rw [h1]
  rw [withDensity_apply _ hS]
  exact lintegral_lintegral_swap (hjoint.aemeasurable)

/-! ### The root bump and its convolution with the total shift -/

section RootBump

/-- The root density is nonnegative. -/
private theorem cellDens_rootDens_nonneg {e : ℝ} (he : 0 < e) (s : ℝ) : 0 ≤ density_rootDens e s :=
  div_nonneg (bumpF_spec.2.1 _) he.le

/-- The root density is at most `K / e`. -/
private theorem cellDens_rootDens_le {e K : ℝ} (hK : ∀ y, bumpF y ≤ K) (he : 0 < e) (s : ℝ) :
    density_rootDens e s ≤ K / e :=
  div_le_div_of_nonneg_right (hK _) he.le

/-- The root density vanishes for `e ≤ |s|`. -/
private theorem cellDens_rootDens_zero {e : ℝ} (he : 0 < e) {s : ℝ} (hs : e ≤
    |s|) : density_rootDens e s = 0 := by
  unfold density_rootDens
  rw [bumpF_spec.2.2.1 _ (by rw [abs_div, abs_of_pos he, le_div_iff₀ he]; simpa using hs),
    zero_div]

/-- The root density is continuous. -/
private theorem cellDens_rootDens_cont (e : ℝ) : Continuous (density_rootDens e) := by
  have := (bumpF_spec.2.2.2 0).continuous
  unfold density_rootDens
  fun_prop

variable {e : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The translated root density `d ↦ R(u - d)` is integrable under a probability measure. -/
private theorem cellDens_rootDens_integrable (e u : ℝ) {K : ℝ} (he : 0 < e)
    (hK : ∀ y, bumpF y ≤ K) :
    Integrable (fun d => density_rootDens e (u - d)) ν :=
  Integrable.of_bound (C := K / e)
    ((cellDens_rootDens_cont e).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun d => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cellDens_rootDens_nonneg he _)]
      exact cellDens_rootDens_le hK he _)

omit [IsProbabilityMeasure ν] in
/-- The convolved root density is nonnegative. -/
private theorem cellDens_rootConv_nonneg (he : 0 < e) (u : ℝ) : 0 ≤ density_rootConv e ν u :=
  integral_nonneg fun _ => cellDens_rootDens_nonneg he _

omit [IsProbabilityMeasure ν] in
/-- The convolved root density vanishes for `|u| > e + d_*` when the shift law lives on
`|d| ≤ d_*`. -/
private theorem cellDens_rootConv_zero {dstar : ℝ} (he : 0 < e) (hsupp : ν {d | dstar < |d|} =
    0) {u : ℝ}
    (hu : e + dstar < |u|) : density_rootConv e ν u = 0 := by
  unfold density_rootConv
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsupp] with d hd
  have hd' : |d| ≤ dstar := by simpa using hd
  have : e ≤ |u - d| := by
    have := abs_sub_abs_le_abs_sub u d
    linarith
  exact cellDens_rootDens_zero he this

/-- The convolved root density is measurable. -/
private theorem cellDens_rootConv_meas (e : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (density_rootConv e ν) := by
  have h : Continuous fun q : ℝ × ℝ => density_rootDens e (q.1 - q.2) :=
    (cellDens_rootDens_cont e).comp (continuous_fst.sub continuous_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

end RootBump

/-! ### Explicit densities of the marked and completed laws -/

/-- `density_cellJ` is measurable. -/
private theorem cellDens_cellJ_meas (L : ℕ) : Measurable (density_cellJ L) :=
  measurable_pi_iff.2 fun x => measurable_pi_apply (some (Sum.inl x))

/-- `density_cellL` is measurable. -/
private theorem cellDens_cellL_meas (L : ℕ) : Measurable (density_cellL L) :=
  measurable_pi_iff.2 fun q => measurable_pi_apply (some (Sum.inr q))

/-- `density_densM` is measurable. -/
private theorem cellDens_densM_meas (L : ℕ) (E e : ℝ) {kJ : (punctSet L → ℝ) → ℝ}
    {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ} (hJ : Measurable kJ) (hL : Measurable kL) :
    Measurable (density_densM L E e kJ kL) := by
  have hc := cellDens_calRoot_meas L E
  unfold density_densM
  exact ((hJ.comp (cellDens_cellJ_meas L)).mul ((cellDens_rootDens_cont e).measurable.comp
    ((measurable_pi_apply none).sub (hc.comp (cellDens_cellJ_meas L))))).mul (hL.comp
        (cellDens_cellL_meas L))

/-- `density_densC` is measurable. -/
private theorem cellDens_densC_meas (L : ℕ) (E e : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {kJ : (punctSet L → ℝ) → ℝ} {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ} (hJ : Measurable kJ)
    (hL : Measurable kL) : Measurable (density_densC L E e ν kJ kL) := by
  have hc := cellDens_calRoot_meas L E
  unfold density_densC
  exact ((hJ.comp (cellDens_cellJ_meas L)).mul ((cellDens_rootConv_meas e ν).comp
    ((measurable_pi_apply none).sub (hc.comp (cellDens_cellJ_meas L))))).mul (hL.comp
        (cellDens_cellL_meas L))

/-- A root shift does not change the interior coordinates. -/
private theorem cellDens_cellJ_rootShift (L : ℕ) (d : ℝ) (y : CellCoord L) : density_cellJ L
    (rootShift L d y) = density_cellJ L y := by
  funext x; simp [density_cellJ, rootShift]

/-- A root shift does not change the layer coordinates. -/
private theorem cellDens_cellL_rootShift (L : ℕ) (d : ℝ) (y : CellCoord L) : density_cellL L
    (rootShift L d y) = density_cellL L y := by
  funext x; simp [density_cellL, rootShift]

/-- A root shift by `d` moves the root coordinate by `d`. -/
private theorem cellDens_rootShift_none (L : ℕ) (d : ℝ) (y : CellCoord L) : rootShift L d y none =
    y none + d := by
  simp [rootShift]

/-- Adding the total shift to the root of the density `density_densM` gives the density
`density_densC`. -/
private theorem cellDens_completed_eq (L : ℕ) (E e : ℝ) (he : 0 < e) {K : ℝ} (hK : ∀ y, bumpF y ≤ K)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {kJ : (punctSet L → ℝ) → ℝ} {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ} (hJ : Measurable kJ)
    (hL : Measurable kL) (hJ0 : ∀ x, 0 ≤ kJ x) :
    ((volume.withDensity fun y => ENNReal.ofReal (density_densM L E e kJ kL y)).prod ν).map
        (fun p : CellCoord L × ℝ => rootShift L p.2 p.1) =
      volume.withDensity fun y => ENNReal.ofReal (density_densC L E e ν kJ kL y) := by
  have hM := (cellDens_densM_meas L E e hJ hL).ennreal_ofReal
  rw [cellDens_completion_formula L hM ν]
  congr 1
  funext y
  have h1 : ∀ d : ℝ, ENNReal.ofReal (density_densM L E e kJ kL (rootShift L (-d) y)) =
      ENNReal.ofReal (kJ (density_cellJ L y)) * (ENNReal.ofReal (density_rootDens e (y none -
          calRoot L (density_cellJ L y) E - d)) *
        ENNReal.ofReal (kL (density_cellL L y))) := by
    intro d
    unfold density_densM
    rw [cellDens_cellJ_rootShift, cellDens_cellL_rootShift, cellDens_rootShift_none,
      ENNReal.ofReal_mul (mul_nonneg (hJ0 _) (cellDens_rootDens_nonneg he _)),
      ENNReal.ofReal_mul (hJ0 _)]
    have : y none + -d - calRoot L (density_cellJ L y) E = y none -
        calRoot L (density_cellJ L y) E - d := by ring
    rw [this, mul_assoc]
  simp_rw [h1]
  have hmeasR : Measurable fun d : ℝ => ENNReal.ofReal (density_rootDens e (y none -
      calRoot L (density_cellJ L y) E - d)) :=
    ((cellDens_rootDens_cont e).measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_const_mul _ (hmeasR.mul_const _), lintegral_mul_const _ hmeasR]
  have h2 : ∫⁻ d, ENNReal.ofReal (density_rootDens e (y none - calRoot L (density_cellJ L y) E -
      d)) ∂ν =
      ENNReal.ofReal (density_rootConv e ν (y none - calRoot L (density_cellJ L y) E)) := by
    unfold density_rootConv
    rw [ofReal_integral_eq_lintegral_ofReal (cellDens_rootDens_integrable e _ he hK)
      (ae_of_all _ fun d => cellDens_rootDens_nonneg he _)]
  rw [h2]
  unfold density_densC
  rw [ENNReal.ofReal_mul (mul_nonneg (hJ0 _) (cellDens_rootConv_nonneg he _)),
    ENNReal.ofReal_mul (hJ0 _)]
  ring

/-! ### Sizes of the index sets -/

private theorem cellDens_card_punct_le (L : ℕ) : Fintype.card (punctSet L) ≤ (20 * L + 1) ^ 2 := by
  rw [Fintype.card_coe]
  unfold punctSet cellSet
  refine (Finset.card_erase_le).trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_product, Int.card_Icc, sq]
  have : ((10 * (L : ℤ) + 1 - -(10 * (L : ℤ))).toNat) = 20 * L + 1 := by omega
  rw [this]

/-- The exterior layer has `80 L` coordinates. -/
private theorem cellDens_card_layer (L : ℕ) (hL : 1 ≤ L) : Fintype.card (LayerIdx (80 * L - 12)) =
    80 * L := by
  simp only [LayerIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  omega

/-! ### The squared norm on the support box -/

private theorem cellDens_sq_le_of_abs_le' {x b : ℝ} (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

/-- On `density_plusBox` the squared norm of the cell coordinates is at most the cost of the profile
plus small corrections, §39.1.1. -/
private theorem cellDens_sqNorm_le {L : ℕ} (hL : 1 ≤ L) (v₀ : punctSet L →
    ℝ) (E : ℝ) {a W h dstar b₀ : ℝ}
    (hε1 : shellResp L v₀ E ≤ 1) (hε0 : 0 ≤ shellResp L v₀ E) (hW0 : 0 ≤ W)
    (ha : a ≤ b₀) (hW : W ≤ b₀) {y : CellCoord L}
    (hy : y ∈ density_plusBox L v₀ E a (jitterWidth L W (shellResp L v₀ E)) dstar
      (shellResp L v₀ E ^ 2) h) :
    ∑ s, y s ^ 2 ≤ 4 * (calRoot L v₀ E ^ 2 + ∑ x, v₀ x ^ 2) + 18 * shellResp L v₀ E ^ 2 +
      6 * dstar ^ 2 + 8 * (20 * L + 1) ^ 2 * b₀ ^ 2 + 8000 * L * h ^ 2 := by
  obtain ⟨⟨hJx, hJc⟩, hLq, hn⟩ := hy
  set ε := shellResp L v₀ E with hε
  set r₀ := calRoot L v₀ E with hr₀
  set c := calRoot L (density_cellJ L y) E with hc
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  have hnone : y none ^ 2 ≤ 3 * r₀ ^ 2 + 18 * ε ^ 2 + 6 * dstar ^ 2 := by
    have h1 : |y none - c| ≤ ε ^ 2 + dstar := hn
    have h2 : |c - r₀| ≤ 2 * ε := hJc
    have p := cellDens_sq_le_of_abs_le' h1
    have q := cellDens_sq_le_of_abs_le' h2
    have e1 : y none = (y none - c) + (c - r₀) + r₀ := by ring
    have e2 : (ε ^ 2 + dstar) ^ 2 ≤ 2 * ε ^ 2 * ε ^ 2 + 2 * dstar ^ 2 := by
      nlinarith [sq_nonneg (ε ^ 2 - dstar)]
    have e3 : ε ^ 2 * ε ^ 2 ≤ ε ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg ε) (by nlinarith)
    rw [e1]
    nlinarith [sq_nonneg (y none - c - (c - r₀)), sq_nonneg (c - r₀ - r₀),
      sq_nonneg (y none - c - r₀)]
  have hJsum : ∑ x, y (some (Sum.inl x)) ^ 2 ≤
      2 * (∑ x, v₀ x ^ 2) + 8 * (20 * L + 1) ^ 2 * b₀ ^ 2 := by
    have hb0 : 0 ≤ b₀ := (hW0.trans hW)
    calc ∑ x, y (some (Sum.inl x)) ^ 2 ≤ ∑ x : punctSet L, (2 * v₀ x ^ 2 + 8 * b₀ ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : |y (some (Sum.inl x)) - v₀ x| ≤ 2 * b₀ := by
            refine (hJx x).trans ?_
            have : jitterWidth L W ε x ≤ W := by
              unfold jitterWidth
              split_ifs
              · nlinarith
              · exact le_rfl
            linarith
          have p := cellDens_sq_le_of_abs_le' h1
          nlinarith [sq_nonneg (y (some (Sum.inl x)) - 2 * v₀ x)]
      _ = 2 * (∑ x, v₀ x ^ 2) + (Fintype.card (punctSet L) : ℝ) * (8 * b₀ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
      _ ≤ 2 * (∑ x, v₀ x ^ 2) + 8 * (20 * L + 1) ^ 2 * b₀ ^ 2 := by
          have : (Fintype.card (punctSet L) : ℝ) ≤ (20 * L + 1) ^ 2 := by
              exact_mod_cast cellDens_card_punct_le L
          nlinarith [sq_nonneg b₀]
  have hLsum : ∑ q, y (some (Sum.inr q)) ^ 2 ≤ 8000 * L * h ^ 2 := by
    calc ∑ q, y (some (Sum.inr q)) ^ 2 ≤ ∑ _q : LayerIdx (80 * L - 12), (10 * h) ^ 2 :=
          Finset.sum_le_sum fun q _ => cellDens_sq_le_of_abs_le' (hLq q)
      _ = 8000 * L * h ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, cellDens_card_layer L hL]
          simp only [nsmul_eq_mul]
          push_cast
          ring
  have hs : 0 ≤ ∑ x, v₀ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  nlinarith [sq_nonneg r₀]

/-! ### The Gaussian density from below -/

private theorem cellDens_gaussDens_ge {ι : Type*} [Fintype ι] {M : ℝ} (hM : 2 * Real.pi ≤ M)
    (y : ι → ℝ) :
    Real.exp (-(M / 2 * ∑ i, y i ^ 2)) ≤ gaussDens M y := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  unfold gaussDens
  have h1 : ∀ i, Real.exp (-(M / 2 * y i ^ 2)) ≤ gaussianPDFReal 0 (Real.toNNReal M⁻¹) (y i) := by
    intro i
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ (inv_nonneg.2 hM0.le)]
    have hs : 1 ≤ (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ := by
      rw [one_le_inv₀ (Real.sqrt_pos.2 (by positivity))]
      rw [Real.sqrt_le_one]
      rw [mul_inv_le_iff₀ hM0]; linarith
    calc Real.exp (-(M / 2 * y i ^ 2)) = 1 * Real.exp (-(y i - 0) ^ 2 / (2 * M⁻¹)) := by
          rw [one_mul]; congr 1; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
  calc Real.exp (-(M / 2 * ∑ i, y i ^ 2)) = ∏ i, Real.exp (-(M / 2 * y i ^ 2)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => h1 i

/-! ### The size of the sup bound -/

/-! ### The pointwise comparison with the Gaussian -/

/-- The Radon–Nikodym derivative of a law with a nonnegative measurable density is that
density almost everywhere. -/
private theorem cellDens_toReal_rnDeriv_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (fun x => ((μ.withDensity fun x => ENNReal.ofReal (f x)).rnDeriv μ x).toReal) =ᵐ[μ] f := by
  filter_upwards [Measure.rnDeriv_withDensity μ hf.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal (hf0 x)]

/-! ### The density bound at one scale -/

/-! ### The cost of the support box, uniformly in the cell choice -/

/-- `e^{-x} ≤ x⁻¹` for `x > 0`. -/
private theorem cellDens_exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

/-- `M^{1/5} ≤ L_c`. -/
private theorem cellDens_cellSide_ge (M : ℝ) : M ^ (1 / 5 : ℝ) ≤ (cellSide M : ℝ) := Nat.le_ceil _

/-- `M^{s/5} ≤ L_c^s` for `s ≥ 0`. -/
private theorem cellDens_cellSide_ge_rpow {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s) :
    M ^ (s / 5) ≤ (cellSide M : ℝ) ^ s := by
  calc M ^ (s / 5) = (M ^ (1 / 5 : ℝ)) ^ s := by
        rw [← Real.rpow_mul hM.le]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) (cellDens_cellSide_ge M) hs

/-- `L_c^{-s} ≤ M^{-s/5}` for `s ≥ 0`. -/
private theorem cellDens_cellSide_neg_rpow_le {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s) :
    (cellSide M : ℝ) ^ (-s) ≤ M ^ (-(s / 5)) := by
  have hL : (0 : ℝ) < cellSide M :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hM _) (cellDens_cellSide_ge M)
  rw [Real.rpow_neg hL.le, Real.rpow_neg hM.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hM _) (cellDens_cellSide_ge_rpow hM hs)

/-- The squared radius of the support box is at most a constant times `M^{-3/200}`, uniformly in
the admitted cell choices. -/
private theorem cellDens_Ysq_le {κ C₀ C c M Db : ℝ} (hc : 0 < c) (hDb : 4 ≤ Db) (hM : 1 ≤ M)
    (cc : CellChoice (cellSide M)) (hadm : CellAdmissible κ C₀ C c M cc) :
    4 * (calRoot (cellSide M) cc.v₀ cc.E ^ 2 + ∑ x, cc.v₀ x ^ 2) +
        18 * shellResp (cellSide M) cc.v₀ cc.E ^ 2 + 6 * totalCut M ^ 2 +
        8 * (20 * (cellSide M : ℝ) + 1) ^ 2 * ((cellSide M : ℝ) ^ (-(5 : ℝ))) ^ 2 +
        8000 * (cellSide M : ℝ) * ((cellSide M : ℝ) ^ (-Db)) ^ 2 ≤
      (4 * C + 9 / c + 11534) * M ^ (-(3 / 200 : ℝ)) := by
  have hM0 : 0 < M := by linarith
  have hL : (1 : ℝ) ≤ cellSide M := by
    exact_mod_cast Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hL0 : (0 : ℝ) < cellSide M := by linarith
  have hm3 : (0 : ℝ) < M ^ (-(3 / 200 : ℝ)) := Real.rpow_pos_of_pos hM0 _
  -- exponent comparison: `M^{-s} ≤ M^{-3/200}` for `s ≥ 3/200`
  have hmono : ∀ s : ℝ, 3 / 200 ≤ s → M ^ (-s) ≤ M ^ (-(3 / 200 : ℝ)) := fun s hs =>
    Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  -- term 1
  have h1 : 4 * (calRoot (cellSide M) cc.v₀ cc.E ^ 2 + ∑ x, cc.v₀ x ^ 2) ≤
      4 * C * M ^ (-(3 / 200 : ℝ)) := by
    have := hadm.cost
    nlinarith
  -- term 2
  have h2 : 18 * shellResp (cellSide M) cc.v₀ cc.E ^ 2 ≤ 9 / c * M ^ (-(3 / 200 : ℝ)) := by
    have hy : M ^ (1 / 50 : ℝ) ≤ (cellSide M : ℝ) ^ (1 / 10 : ℝ) := by
      have := cellDens_cellSide_ge_rpow hM0 (s := 1 / 10) (by norm_num)
      rwa [show (1 / 10 : ℝ) / 5 = 1 / 50 by norm_num] at this
    have hy0 : 0 < M ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hM0 _
    have hε0 : 0 ≤ shellResp (cellSide M) cc.v₀ cc.E :=
      (Real.exp_pos _).le.trans hadm.resp_lower
    have hsq : shellResp (cellSide M) cc.v₀ cc.E ^ 2 ≤ Real.exp (-(c *
        (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hε0 hadm.resp_upper 2
    have hexp : Real.exp (-(c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ^ 2 =
        Real.exp (-(2 * c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hpos : 0 < 2 * c * (cellSide M : ℝ) ^ (1 / 10 : ℝ) :=
      by have := Real.rpow_pos_of_pos hL0 (1 / 10 : ℝ); positivity
    have h3 := cellDens_exp_neg_le_inv hpos
    have h4 : (2 * c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))⁻¹ ≤ (2 * c * M ^ (1 / 50 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have h5 : (2 * c * M ^ (1 / 50 : ℝ))⁻¹ = 1 / (2 * c) * M ^ (-(1 / 50 : ℝ)) := by
      rw [Real.rpow_neg hM0.le]; field_simp
    have h6 := hmono (1 / 50) (by norm_num)
    calc 18 * shellResp (cellSide M) cc.v₀ cc.E ^ 2 ≤ 18 * (1 / (2 * c) * M ^ (-(1 / 50 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [← h5]; exact hsq.trans (hexp ▸ h3.trans h4)
      _ ≤ 18 * (1 / (2 * c) * M ^ (-(3 / 200 : ℝ))) := by
          gcongr
      _ = 9 / c * M ^ (-(3 / 200 : ℝ)) := by field_simp; ring
  -- term 3
  have h3 : 6 * totalCut M ^ 2 ≤ 6 * M ^ (-(3 / 200 : ℝ)) := by
    unfold totalCut
    have : (M ^ (-(1 / 20 : ℝ))) ^ 2 = M ^ (-(1 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    rw [this]
    have := hmono (1 / 10) (by norm_num)
    linarith
  -- term 4
  have h4 : 8 * (20 * (cellSide M : ℝ) + 1) ^ 2 * ((cellSide M : ℝ) ^ (-(5 : ℝ))) ^ 2 ≤
      3528 * M ^ (-(3 / 200 : ℝ)) := by
    have hsq5 : ((cellSide M : ℝ) ^ (-(5 : ℝ))) ^ 2 = (cellSide M : ℝ) ^ (-(10 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have hLL : (cellSide M : ℝ) ^ 2 * (cellSide M : ℝ) ^ (-(10 : ℝ)) =
        (cellSide M : ℝ) ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; norm_num
    have hb : (cellSide M : ℝ) ^ (-(8 : ℝ)) ≤ M ^ (-(3 / 200 : ℝ)) := by
      refine (cellDens_cellSide_neg_rpow_le hM0 (s := 8) (by norm_num)).trans ?_
      refine (hmono _ ?_)
      norm_num
    have hnn : 0 ≤ (cellSide M : ℝ) ^ (-(10 : ℝ)) := Real.rpow_nonneg hL0.le _
    rw [hsq5]
    calc 8 * (20 * (cellSide M : ℝ) + 1) ^ 2 * (cellSide M : ℝ) ^ (-(10 : ℝ))
        ≤ 8 * (441 * (cellSide M : ℝ) ^ 2) * (cellSide M : ℝ) ^ (-(10 : ℝ)) := by
          gcongr; nlinarith
      _ = 3528 * ((cellSide M : ℝ) ^ 2 * (cellSide M : ℝ) ^ (-(10 : ℝ))) := by ring
      _ = 3528 * (cellSide M : ℝ) ^ (-(8 : ℝ)) := by rw [hLL]
      _ ≤ 3528 * M ^ (-(3 / 200 : ℝ)) := by gcongr
  -- term 5
  have h5 : 8000 * (cellSide M : ℝ) * ((cellSide M : ℝ) ^ (-Db)) ^ 2 ≤
      8000 * M ^ (-(3 / 200 : ℝ)) := by
    have hsq : ((cellSide M : ℝ) ^ (-Db)) ^ 2 = (cellSide M : ℝ) ^ (-(2 * Db)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
    have hLL : (cellSide M : ℝ) * (cellSide M : ℝ) ^ (-(2 * Db)) =
        (cellSide M : ℝ) ^ (1 - 2 * Db) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one]
    have hb1 : (cellSide M : ℝ) ^ (1 - 2 * Db) ≤ (cellSide M : ℝ) ^ (-(7 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have hb2 : (cellSide M : ℝ) ^ (-(7 : ℝ)) ≤ M ^ (-(3 / 200 : ℝ)) := by
      refine (cellDens_cellSide_neg_rpow_le hM0 (s := 7) (by norm_num)).trans ?_
      refine (hmono _ ?_)
      norm_num
    rw [hsq, mul_assoc, hLL]
    have := hb1.trans hb2
    linarith
  have hsum : (4 * C + 9 / c + 11534) * M ^ (-(3 / 200 : ℝ)) =
      4 * C * M ^ (-(3 / 200 : ℝ)) + 9 / c * M ^ (-(3 / 200 : ℝ)) +
        6 * M ^ (-(3 / 200 : ℝ)) + 3528 * M ^ (-(3 / 200 : ℝ)) +
        8000 * M ^ (-(3 / 200 : ℝ)) := by ring
  rw [hsum]
  linarith

/-! ### The regime of large `M` -/

/-- `L_c ≤ M` once `M^{1/5} ≥ 2`. -/
private theorem cellDens_cellSide_le_self {M : ℝ} (hx : 2 ≤ M ^ (1 / 5 : ℝ)) (hM : 0 < M) :
    (cellSide M : ℝ) ≤ M := by
  have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hM.le (1 / 5 : ℝ))
  have h2 : (M ^ (1 / 5 : ℝ)) ^ 5 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  set x := M ^ (1 / 5 : ℝ) with hxdef
  have h3 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have h4 : x ^ 5 = x * x ^ 4 := by ring
  have : x + 1 ≤ M := by rw [← h2, h4]; nlinarith
  unfold cellSide at *
  linarith

/-- `C_ν σ / d_* ≤ 1/2` once `M^{9/20} ≥ 2 C_ν`, for `σ = e^{-P}` and `d_* = M^{-1/20}`. -/
private theorem cellDens_sigma_over_cut_le {Cν : ℝ} {M : ℝ} (hCν : 0 < Cν) (hM : 1 ≤ M)
    (h : 2 * Cν ≤ M ^ (9 / 20 : ℝ)) :
    Cν * (markProb M / totalCut M) ≤ 1 / 2 := by
  have hM0 : 0 < M := by linarith
  have hP : M ^ (1 / 2 : ℝ) ≤ transP M := by
    rw [transP_eq_rpow hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have hP0 : 0 < M ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have h1 : markProb M ≤ (M ^ (1 / 2 : ℝ))⁻¹ := by
    unfold markProb
    exact (cellDens_exp_neg_le_inv (hP0.trans_le hP)).trans (inv_anti₀ hP0 hP)
  have h2 : (M ^ (1 / 2 : ℝ))⁻¹ / totalCut M = (M ^ (9 / 20 : ℝ))⁻¹ := by
    unfold totalCut
    rw [Real.rpow_neg hM0.le, div_inv_eq_mul, ← Real.rpow_neg hM0.le,
      ← Real.rpow_add hM0]
    norm_num
    exact Real.rpow_neg hM0.le _
  have hcut : 0 < totalCut M := Real.rpow_pos_of_pos hM0 _
  have h9 : 0 < M ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hM0 _
  calc Cν * (markProb M / totalCut M) ≤ Cν * ((M ^ (1 / 2 : ℝ))⁻¹ / totalCut M) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hcut.le) hCν.le
    _ = Cν * (M ^ (9 / 20 : ℝ))⁻¹ := by rw [h2]
    _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ h9]; linarith

/-- For large `M`, `(M / 2) K_t M^{-3/200} ≤ (ε' / 4) P`: the quadratic cost of the support box
against `ε' P`, (39.4). -/
private theorem cellDens_ev_Y {Kt ε' : ℝ} (hε'0 : 0 < ε') :
    ∃ M₂ : ℝ, ∀ M : ℝ, M₂ ≤ M →
      M / 2 * (Kt * M ^ (-(3 / 200 : ℝ))) ≤ ε' / 4 * transP M := by
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2 * Kt / ε' ≤ M ^ (3 / 200 - 5 / 10 ^ 9 : ℝ) ∧ 1 ≤ M :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 200 - 5 / 10 ^ 9)).eventually_ge_atTop
      (2 * Kt / ε')).and (Filter.eventually_ge_atTop 1)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₂, fun M hM => ?_⟩
  obtain ⟨h1, h2⟩ := hM₂ M hM
  have hM0 : 0 < M := by linarith
  have e1 : M / 2 * (Kt * M ^ (-(3 / 200 : ℝ))) = Kt / 2 * M ^ (197 / 200 : ℝ) := by
    have : M ^ (197 / 200 : ℝ) = M * M ^ (-(3 / 200 : ℝ)) := by
      rw [show (197 / 200 : ℝ) = 1 + -(3 / 200) by norm_num, Real.rpow_add hM0, Real.rpow_one]
    rw [this]; ring
  have e2 : transP M = M ^ (197 / 200 : ℝ) * M ^ (3 / 200 - 5 / 10 ^ 9 : ℝ) := by
    rw [transP_eq_rpow hM0, ← Real.rpow_add hM0]; norm_num
  rw [e1, e2]
  have hpos : 0 < M ^ (197 / 200 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have h3 : 2 * Kt ≤ ε' * M ^ (3 / 200 - 5 / 10 ^ 9 : ℝ) := by
    rw [div_le_iff₀ hε'0] at h1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hpos.le]

/-! ### Large `M` -/

/-- `P ≥ 2` for large `M`. -/
private theorem cellDens_transP_ge_two_eventually : ∃ M₃ : ℝ, ∀ M : ℝ, M₃ ≤ M → 2 ≤ transP M := by
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2 ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) ∧ 0 < M :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 5 / 10 ^ 9)).eventually_ge_atTop 2).and
      (Filter.eventually_gt_atTop 0)
  obtain ⟨M₃, h⟩ := Filter.eventually_atTop.1 hev
  exact ⟨M₃, fun M hM => by rw [transP_eq_rpow (h M hM).2]; exact (h M hM).1⟩

/-! ### A shift cutoff -/

open scoped ContDiff

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Θ : Type*} [MeasurableSpace Θ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A compactly supported smooth function has bounded derivatives of each order. -/
theorem cellDeriv_bdd {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (n : ℕ) :
    ∃ B, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ B :=
  (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hgc.iteratedFDeriv n)

/-- Mixing a compactly supported smooth function over translations by a probability law keeps
it smooth, and the derivatives are the mixtures of the derivatives. -/
theorem cellDeriv_mix {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (μ : Measure Θ) [IsProbabilityMeasure μ] {S : Θ → E} (hS : Measurable S) :
    ContDiff ℝ ∞ (fun z => ∫ θ, g (z - S θ) ∂μ) ∧
      ∀ (n : ℕ) z, iteratedFDeriv ℝ n (fun z => ∫ θ, g (z - S θ) ∂μ) z =
        ∫ θ, iteratedFDeriv ℝ n g (z - S θ) ∂μ := by
  set p : E → FormalMultilinearSeries ℝ E ℝ := fun z n => ∫ θ, iteratedFDeriv ℝ n g (z - S θ) ∂μ
    with hp
  have hcont : ∀ n : ℕ, Continuous (fun x => iteratedFDeriv ℝ n g x) := fun n =>
    hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hmeas : ∀ (n : ℕ) z, AEStronglyMeasurable (fun θ => iteratedFDeriv ℝ n g (z - S θ)) μ :=
    fun n z => (hcont n).comp_aestronglyMeasurable (measurable_const.sub hS).aestronglyMeasurable
  have hint : ∀ (n : ℕ) z, Integrable (fun θ => iteratedFDeriv ℝ n g (z - S θ)) μ := fun n z => by
    obtain ⟨B, hB⟩ := cellDeriv_bdd hg hgc n
    exact Integrable.of_bound (hmeas n z) B (ae_of_all _ fun θ => hB _)
  have hderiv : ∀ (n : ℕ) x, HasFDerivAt (fun y => p y n) ((p x (n + 1)).curryLeft) x := by
    intro n x
    obtain ⟨B, hB⟩ := cellDeriv_bdd hg hgc (n + 1)
    have hdiff : Differentiable ℝ fun x => iteratedFDeriv ℝ n g x :=
      hg.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    have hfc : Continuous fun z => fderiv ℝ (iteratedFDeriv ℝ n g) z := by
      rw [fderiv_iteratedFDeriv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).continuous.comp
        (hcont (n + 1))
    have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := Set.univ) (x₀ := x)
      (F := fun y θ => iteratedFDeriv ℝ n g (y - S θ))
      (F' := fun y θ => fderiv ℝ (iteratedFDeriv ℝ n g) (y - S θ))
      (bound := fun _ => B) Filter.univ_mem (Filter.Eventually.of_forall fun y => hmeas n y)
      (hint n x)
      (hfc.comp_aestronglyMeasurable (measurable_const.sub hS).aestronglyMeasurable)
      (ae_of_all _ fun θ y _ => by
        rw [norm_fderiv_iteratedFDeriv]; exact hB _)
      (integrable_const B)
      (ae_of_all _ fun θ y _ => by
        have h1 := (hdiff (y - S θ)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : E => y - S θ) (ContinuousLinearMap.id ℝ E) y :=
          (hasFDerivAt_id y).sub_const _
        have h3 := h1.comp y h2
        rw [ContinuousLinearMap.comp_id] at h3
        exact h3)
    convert key using 1
    have e1 : ∀ z, fderiv ℝ (iteratedFDeriv ℝ n g) z =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).toContinuousLinearEquiv
          (iteratedFDeriv ℝ (n + 1) g z) := fun z => by
      rw [fderiv_iteratedFDeriv]; rfl
    simp_rw [e1]
    rw [ContinuousLinearEquiv.integral_comp_comm]
    rfl
  have hT : HasFTaylorSeriesUpTo ∞ (fun z => ∫ θ, g (z - S θ) ∂μ) p := by
    refine ⟨fun x => ?_, fun m _ x => hderiv m x, fun m _ => ?_⟩
    · change (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv (p x 0) = _
      rw [hp]
      simp only
      rw [← ContinuousLinearEquiv.integral_comp_comm]
      simp
    · exact continuous_iff_continuousAt.2 fun x => (hderiv m x).continuousAt
  refine ⟨hT.contDiff, fun n z => ?_⟩
  exact (hT.eq_iteratedFDeriv (by exact_mod_cast le_top) z).symm

end Generic

section Generic2

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Jensen's inequality for the concave power `t ↦ t^{1-θ}` under a probability law. -/
theorem cellDeriv_jensen (μ : Measure Θ) [IsProbabilityMeasure μ] {f : Θ → ℝ}
    (hf0 : ∀ θ, 0 ≤ f θ) (hf : Integrable f μ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hfr : Integrable (fun θ => f θ ^ (1 - t)) μ) :
    ∫ θ, f θ ^ (1 - t) ∂μ ≤ (∫ θ, f θ ∂μ) ^ (1 - t) := by
  set K := ∫ θ, f θ ∂μ with hK
  have hK0 : 0 ≤ K := integral_nonneg hf0
  rcases hK0.eq_or_lt with hK0 | hKpos
  · have hz : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf0 hf).1 hK0.symm
    have : ∫ θ, f θ ^ (1 - t) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with θ hθ
      simp only [Pi.zero_apply] at hθ
      rw [hθ, Real.zero_rpow (by linarith)]
      rfl
    rw [this, ← hK0, Real.zero_rpow (by linarith)]
  · have hpt : ∀ θ, f θ ^ (1 - t) * K ^ t ≤ (1 - t) * f θ + t * K := fun θ =>
      Real.geom_mean_le_arith_mean2_weighted (by linarith) ht0 (hf0 θ) hK0 (by ring)
    have hint : ∫ θ, f θ ^ (1 - t) * K ^ t ∂μ ≤ ∫ θ, ((1 - t) * f θ + t * K) ∂μ :=
      integral_mono (hfr.mul_const _) ((hf.const_mul _).add (integrable_const _)) hpt
    rw [integral_mul_const, integral_add (hf.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint
    have hKt : 0 < K ^ t := Real.rpow_pos_of_pos hKpos t
    have : ∫ θ, f θ ^ (1 - t) ∂μ ≤ K / K ^ t := by
      rw [le_div_iff₀ hKt]; linarith
    have e : K / K ^ t = K ^ (1 - t) := by
      rw [Real.rpow_sub hKpos, Real.rpow_one]
    rwa [e] at this
    
end Generic2

section Generic3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Θ : Type*} [MeasurableSpace Θ]

/-- The relative derivative bound `‖D^n g‖ ≤ A g^{1-t}` survives mixing over translations. -/
theorem cellDeriv_mix_rel {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hg0 : ∀ x, 0 ≤ g x) (μ : Measure Θ) [IsProbabilityMeasure μ] {S : Θ → E} (hS : Measurable S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ A * g x ^ (1 - t)) (z : E) :
    ‖iteratedFDeriv ℝ n (fun z => ∫ θ, g (z - S θ) ∂μ) z‖ ≤
      A * (∫ θ, g (z - S θ) ∂μ) ^ (1 - t) := by
  rw [(cellDeriv_mix hg hgc μ hS).2 n z]
  have hgcont : Continuous g := hg.continuous
  obtain ⟨B, hB⟩ := cellDeriv_bdd hg hgc 0
  have hgm : AEStronglyMeasurable (fun θ => g (z - S θ)) μ :=
    hgcont.comp_aestronglyMeasurable (measurable_const.sub hS).aestronglyMeasurable
  have hgi : Integrable (fun θ => g (z - S θ)) μ :=
    Integrable.of_bound hgm B (ae_of_all _ fun θ => by
      have := hB (z - S θ); rwa [norm_iteratedFDeriv_zero] at this)
  have hrc : Continuous fun x => g x ^ (1 - t) :=
    hgcont.rpow_const fun x => Or.inr (by linarith)
  have hri : Integrable (fun θ => g (z - S θ) ^ (1 - t)) μ := by
    refine Integrable.of_bound
      (hrc.comp_aestronglyMeasurable (measurable_const.sub hS).aestronglyMeasurable)
      (max B 0 ^ (1 - t)) (ae_of_all _ fun θ => ?_)
    have h1 := hB (z - S θ)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hg0 _)] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hg0 _) _)]
    exact Real.rpow_le_rpow (hg0 _) (h1.trans (le_max_left _ _)) (by linarith)
  calc ‖∫ θ, iteratedFDeriv ℝ n g (z - S θ) ∂μ‖
      ≤ ∫ θ, ‖iteratedFDeriv ℝ n g (z - S θ)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ, A * g (z - S θ) ^ (1 - t) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun θ => norm_nonneg _) (hri.const_mul A)
          (ae_of_all _ fun θ => hA _)
    _ = A * ∫ θ, g (z - S θ) ^ (1 - t) ∂μ := integral_const_mul _ _
    _ ≤ A * (∫ θ, g (z - S θ) ∂μ) ^ (1 - t) :=
        mul_le_mul_of_nonneg_left
          (cellDeriv_jensen μ (fun θ => hg0 _) hgi ht0 ht1 hri) hA0

end Generic3

section Generic4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product rule bound: if every factor has `‖D^k f_j(y)‖ ≤ Q^k b_j` for `k ≤ n`, then the
product has `‖D^m ∏ f_j (y)‖ ≤ (|u| Q)^m ∏ b_j` for `m ≤ n`. -/
theorem cellDeriv_prod_le {ι : Type*} (u : Finset ι) {f : ι → E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ j ∈ u, ContDiffOn ℝ ∞ (f j) U) {y : E} (hy : y ∈ U) {n : ℕ} {Q : ℝ}
    (hQ : 0 ≤ Q) {b : ι → ℝ}
    (hb : ∀ j ∈ u, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f j) y‖ ≤ Q ^ k * b j) :
    ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun z => ∏ j ∈ u, f j z) y‖ ≤
      ((u.card : ℝ) * Q) ^ m * ∏ j ∈ u, b j := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    intro m _
    simp only [Finset.prod_empty, Finset.card_empty, CharP.cast_eq_zero, zero_mul]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [iteratedFDeriv_const_of_ne h.ne']; simp
  | insert i u hi IH =>
    intro m hm
    have hfi : ContDiffOn ℝ ∞ (f i) U := hf i (Finset.mem_insert_self i u)
    have hfu : ∀ j ∈ u, ContDiffOn ℝ ∞ (f j) U := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hbi : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f i) y‖ ≤ Q ^ k * b i :=
      hb i (Finset.mem_insert_self i u)
    have hbu : ∀ j ∈ u, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f j) y‖ ≤ Q ^ k * b j :=
      fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have IH' := IH hfu hbu
    have hb0 : ∀ j ∈ insert i u, 0 ≤ b j := fun j hj => by
      have := hb j hj 0 (Nat.zero_le _)
      rw [pow_zero, one_mul] at this
      exact (norm_nonneg _).trans this
    have hPu : 0 ≤ ∏ j ∈ u, b j :=
      Finset.prod_nonneg fun j hj => hb0 j (Finset.mem_insert_of_mem hj)
    have hbi0 : 0 ≤ b i := hb0 i (Finset.mem_insert_self i u)
    have hprod : (fun z => ∏ j ∈ insert i u, f j z) = fun z => f i z * ∏ j ∈ u, f j z := by
      funext z; rw [Finset.prod_insert hi]
    have hPc : ContDiffOn ℝ ∞ (fun z => ∏ j ∈ u, f j z) U := contDiffOn_prod hfu
    have hwithin := norm_iteratedFDerivWithin_mul_le hfi hPc hU.uniqueDiffOn hy
      (n := m) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen m hU hy] at hwithin
    rw [hprod]
    refine hwithin.trans ?_
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k (f i) U y‖ *
          ‖iteratedFDerivWithin ℝ (m - k) (fun z => ∏ j ∈ u, f j z) U y‖ ≤
        (m.choose k : ℝ) * (Q ^ k * b i) * (((u.card : ℝ) * Q) ^ (m - k) * ∏ j ∈ u, b j) := by
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [iteratedFDerivWithin_of_isOpen k hU hy, iteratedFDerivWithin_of_isOpen (m - k) hU hy]
      have h1 := hbi k (hk'.trans hm)
      have h2 := IH' (m - k) ((Nat.sub_le m k).trans hm)
      gcongr
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    have : ((u.card + 1 : ℝ) * Q) ^ m = ∑ k ∈ Finset.range (m + 1),
        Q ^ k * ((u.card : ℝ) * Q) ^ (m - k) * (m.choose k : ℝ) := by
      rw [show (u.card + 1 : ℝ) * Q = Q + (u.card : ℝ) * Q by ring, add_pow]
    rw [this, Finset.prod_insert hi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- The derivatives of `z ↦ φ(ℓ z + c)` for a linear form `ℓ`. -/
theorem cellDeriv_comp_affine {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (k : ℕ)
    (z : E) :
    ‖iteratedFDeriv ℝ k (fun z => φ (ℓ z + c)) z‖ ≤ |iteratedDeriv k φ (ℓ z + c)| * ‖ℓ‖ ^ k := by
  have hψ : ContDiff ℝ ∞ (fun t => φ (t + c)) := hφ.comp (contDiff_id.add contDiff_const)
  have e : (fun z => φ (ℓ z + c)) = (fun t => φ (t + c)) ∘ ℓ := rfl
  rw [e, ℓ.iteratedFDeriv_comp_right hψ z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_add_const, Real.norm_eq_abs]

/-- The derivatives of `g ∘ ℓ` for a continuous linear map `ℓ`. -/
theorem cellDeriv_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ}
    (hg : ContDiff ℝ ∞ g) (ℓ : E →L[ℝ] F) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (g ∘ ℓ) z‖ ≤ ‖iteratedFDeriv ℝ k g (ℓ z)‖ * ‖ℓ‖ ^ k := by
  rw [ℓ.iteratedFDeriv_comp_right hg z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Generic4

/-! ### Smoothness of the calibrated root -/

section Calib

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The determinant of a smoothly varying matrix is smooth. -/
theorem cellDeriv_det_contDiff {M : V → Matrix n n ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun a => M a i j) :
    ContDiff ℝ ∞ fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM _ _)

/-- The entries of the inverse of a smoothly varying matrix are smooth where it is invertible. -/
theorem cellDeriv_inv_contDiffAt {M : V → Matrix n n ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun a => M a i j)
    {a₀ : V} (h0 : (M a₀).det ≠ 0) (i j : n) : ContDiffAt ℝ ∞ (fun a => (M a)⁻¹ i j) a₀ := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine ((cellDeriv_det_contDiff hM).contDiffAt.inv h0).mul ?_
  refine (cellDeriv_det_contDiff fun k l => ?_).contDiffAt
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact contDiff_const
  · simp only [h, ite_false]; exact hM _ _

end Calib

/-- The cell matrix depends smoothly on the potential. -/
theorem cellDeriv_cellMat_contDiff (L : ℕ) (E : ℝ) (i j : punctSet L) :
    ContDiff ℝ ∞ fun v : punctSet L → ℝ => cellMat L v E i j := by
  simp only [cellMat, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    exact (contDiff_const.add (contDiff_apply ℝ (fun _ : punctSet L => ℝ) i)).sub contDiff_const
  · exact (contDiff_const.add contDiff_const).sub contDiff_const

/-- The calibrated root is smooth wherever the cell matrix is invertible. -/
theorem cellDeriv_calRoot_contDiffAt (L : ℕ) (E : ℝ) {v : punctSet L → ℝ}
    (hv : IsUnit (cellMat L v E).det) : ContDiffAt ℝ ∞ (fun w => calRoot L w E) v := by
  unfold calRoot
  refine contDiffAt_const.add ?_
  simp only [dotProduct, Matrix.mulVec]
  refine ContDiffAt.sum fun x _ => contDiffAt_const.mul (ContDiffAt.sum fun y _ => ?_)
  exact (cellDeriv_inv_contDiffAt (cellDeriv_cellMat_contDiff L E) hv.ne_zero x y).mul
    contDiffAt_const

/-- The set of potentials where the cell matrix is invertible is open. -/
theorem cellDeriv_isOpen_unit (L : ℕ) (E : ℝ) :
    IsOpen {v : punctSet L → ℝ | IsUnit (cellMat L v E).det} := by
  have : {v : punctSet L → ℝ | IsUnit (cellMat L v E).det} =
      (fun v => (cellMat L v E).det) ⁻¹' {x | x ≠ 0} := by
    ext v; simp [isUnit_iff_ne_zero]
  rw [this]
  exact isOpen_ne.preimage (cellDeriv_det_contDiff (cellDeriv_cellMat_contDiff L E)).continuous

/-! ### The cell coordinates as linear maps -/

/-- The interior coordinates as a continuous linear map. -/
def cellDeriv_projJ (L : ℕ) : CellCoord L →L[ℝ] (punctSet L → ℝ) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (some (Sum.inl x))

/-- The layer coordinates as a continuous linear map. -/
def cellDeriv_projL (L : ℕ) : CellCoord L →L[ℝ] (LayerIdx (80 * L - 12) → ℝ) :=
  ContinuousLinearMap.pi fun q => ContinuousLinearMap.proj (some (Sum.inr q))

/-- The root coordinate as a continuous linear map. -/
def cellDeriv_proj0 (L : ℕ) : CellCoord L →L[ℝ] ℝ := ContinuousLinearMap.proj none

theorem cellDeriv_projJ_norm (L : ℕ) : ‖cellDeriv_projJ L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun x => norm_le_pi_norm y _

theorem cellDeriv_projL_norm (L : ℕ) : ‖cellDeriv_projL L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun q => norm_le_pi_norm y _

theorem cellDeriv_proj0_norm (L : ℕ) : ‖cellDeriv_proj0 L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y none

/-! ### The root argument `y₀ - c(y_J)` -/

/-- The cell coordinates where the cell matrix of the interior coordinates is invertible. -/
def cellDeriv_U (L : ℕ) (E : ℝ) : Set (CellCoord L) :=
  {y | IsUnit (cellMat L (density_cellJ L y) E).det}

theorem cellDeriv_U_open (L : ℕ) (E : ℝ) : IsOpen (cellDeriv_U L E) :=
  (cellDeriv_isOpen_unit L E).preimage (cellDeriv_projJ L).continuous

/-- The root argument. -/
def cellDeriv_arg (L : ℕ) (E : ℝ) (y : CellCoord L) : ℝ :=
  y none - calRoot L (density_cellJ L y) E

theorem cellDeriv_calJ_contDiffOn (L : ℕ) (E : ℝ) :
    ContDiffOn ℝ ∞ (fun y : CellCoord L => calRoot L (density_cellJ L y) E) (cellDeriv_U L E) :=
  fun y hy => ((cellDeriv_calRoot_contDiffAt L E hy).comp y
    (cellDeriv_projJ L).contDiff.contDiffAt).contDiffWithinAt

theorem cellDeriv_arg_contDiffOn (L : ℕ) (E : ℝ) :
    ContDiffOn ℝ ∞ (cellDeriv_arg L E) (cellDeriv_U L E) :=
  ((cellDeriv_proj0 L).contDiff.contDiffOn).sub (cellDeriv_calJ_contDiffOn L E)

/-- `|∂^i id| ≤ 1` for `i ≥ 1`. -/
theorem cellDeriv_iteratedDeriv_id_le (i : ℕ) (hi : 1 ≤ i) (s : ℝ) :
    |iteratedDeriv i (fun t : ℝ => t) s| ≤ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [iteratedDeriv_succ']
  rw [deriv_id'', iteratedDeriv_const]
  split_ifs <;> simp
    
/-- The derivatives of order `1 ≤ i` of the root argument at a point where `‖A⁻¹‖ ≤ t`. -/
theorem cellDeriv_arg_deriv_le (L : ℕ) (E : ℝ) {y : CellCoord L} (hy : y ∈ cellDeriv_U L E)
    {t : ℝ} (ht : 0 ≤ t) (hinv : resOpLe (cellMat L (density_cellJ L y) E)⁻¹ t) (i : ℕ)
    (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (cellDeriv_arg L E) y‖ ≤ 1 + 4 * i.factorial * t ^ (i + 1) := by
  have hU := cellDeriv_U_open L E
  have hV := cellDeriv_isOpen_unit L E
  have h0 : ContDiffAt ℝ i (fun z : CellCoord L => z none) y :=
    (cellDeriv_proj0 L).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ i (fun z : CellCoord L => calRoot L (density_cellJ L z) E) y :=
    ((cellDeriv_calJ_contDiffOn L E).contDiffAt (hU.mem_nhds hy)).of_le
      (by exact_mod_cast le_top)
  have e : cellDeriv_arg L E = (fun z : CellCoord L => z none) -
      fun z => calRoot L (density_cellJ L z) E := rfl
  rw [e, iteratedFDeriv_sub_apply h0 h1]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have := cellDeriv_comp_affine (contDiff_id) (cellDeriv_proj0 L) 0 i y
    simp only [add_zero, id] at this
    refine this.trans ?_
    calc |iteratedDeriv i (fun t : ℝ => t) _| * ‖cellDeriv_proj0 L‖ ^ i ≤ 1 * 1 ^ i := by
          gcongr
          · exact cellDeriv_iteratedDeriv_id_le i hi _
          · exact cellDeriv_proj0_norm L
      _ = 1 := by simp
  · have hc : ContDiffOn ℝ ∞ (fun v => calRoot L v E)
        {v : punctSet L → ℝ | IsUnit (cellMat L v E).det} :=
      fun v hv => (cellDeriv_calRoot_contDiffAt L E hv).contDiffWithinAt
    have hw := (cellDeriv_projJ L).iteratedFDerivWithin_comp_right hc hV.uniqueDiffOn
      (hV.preimage (cellDeriv_projJ L).continuous).uniqueDiffOn (x := y) hy
      (i := i) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen i (hV.preimage (cellDeriv_projJ L).continuous) hy,
      iteratedFDerivWithin_of_isOpen i hV (show cellDeriv_projJ L y ∈ _ from hy)] at hw
    have e2 : (fun z : CellCoord L => calRoot L (density_cellJ L z) E) =
        (fun v => calRoot L v E) ∘ cellDeriv_projJ L := rfl
    rw [e2, hw]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hd := calRoot_deriv L E t ht (density_cellJ L y) hy hinv i hi
    calc ‖iteratedFDeriv ℝ i (fun v => calRoot L v E) (cellDeriv_projJ L y)‖ *
          ‖cellDeriv_projJ L‖ ^ i ≤ (4 * i.factorial * t ^ (i + 1)) * 1 ^ i := by
          gcongr
          · exact hd
          · exact cellDeriv_projJ_norm L
      _ = 4 * i.factorial * t ^ (i + 1) := by simp

/-- `1 + 4 i! t^{i+1} ≤ (8 n t²)^i` for `1 ≤ i ≤ n` and `t ≥ 1`. -/
theorem cellDeriv_arg_pow_le {t : ℝ} (ht : 1 ≤ t) {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    1 + 4 * (i.factorial : ℝ) * t ^ (i + 1) ≤ (8 * n * t ^ 2) ^ i := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hi.trans hin
  have hfac : (i.factorial : ℝ) ≤ (n : ℝ) ^ i := by
    have h1 : i.factorial ≤ i ^ i := Nat.factorial_le_pow i
    have h2 : (i : ℝ) ^ i ≤ (n : ℝ) ^ i :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hin) i
    exact (by exact_mod_cast h1 : (i.factorial : ℝ) ≤ (i : ℝ) ^ i).trans h2
  have ht2 : t ^ (i + 1) ≤ (t ^ 2) ^ i := by
    rw [← pow_mul]; exact pow_le_pow_right₀ ht (by omega)
  have hnt : (1 : ℝ) ≤ (n * t ^ 2) ^ i := one_le_pow₀ (by nlinarith)
  have h8 : (5 : ℝ) ≤ 8 ^ i := by
    calc (5 : ℝ) ≤ 8 ^ 1 := by norm_num
      _ ≤ 8 ^ i := pow_le_pow_right₀ (by norm_num) hi
  have h4 : 4 * (i.factorial : ℝ) * t ^ (i + 1) ≤ 4 * (n * t ^ 2) ^ i := by
    rw [mul_pow, mul_assoc]
    gcongr
  calc 1 + 4 * (i.factorial : ℝ) * t ^ (i + 1) ≤ (n * t ^ 2) ^ i + 4 * (n * t ^ 2) ^ i := by
        linarith
    _ = 5 * (n * t ^ 2) ^ i := by ring
    _ ≤ 8 ^ i * (n * t ^ 2) ^ i := by gcongr
    _ = (8 * n * t ^ 2) ^ i := by rw [← mul_pow, mul_assoc]

/-- The chain rule bound for `ρ(y₀ - c(y_J))` at a point where `‖A⁻¹‖ ≤ t`, `t ≥ 1`. -/
theorem cellDeriv_root_comp (L : ℕ) (E : ℝ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {y : CellCoord L}
    (hy : y ∈ cellDeriv_U L E) {t : ℝ} (ht : 1 ≤ t)
    (hinv : resOpLe (cellMat L (density_cellJ L y) E)⁻¹ t) {n : ℕ} {C : ℝ}
    (hC : ∀ i ≤ n, |iteratedDeriv i ρ (cellDeriv_arg L E y)| ≤ C) :
    ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun z => ρ (cellDeriv_arg L E z)) y‖ ≤
      k.factorial * C * (8 * n * t ^ 2) ^ k := by
  intro k hk
  have hU := cellDeriv_U_open L E
  have h := norm_iteratedFDerivWithin_comp_le (g := ρ) (f := cellDeriv_arg L E) (n := k)
    (s := cellDeriv_U L E) (t := Set.univ) (x := y) (N := ∞) hρ.contDiffOn
    (cellDeriv_arg_contDiffOn L E) (by exact_mod_cast le_top) uniqueDiffOn_univ hU.uniqueDiffOn
    (Set.mapsTo_univ _ _) hy (C := C) (D := 8 * n * t ^ 2)
    (fun i hi => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hC i (hi.trans hk))
    (fun i hi hik => by
      rw [iteratedFDerivWithin_of_isOpen i hU hy]
      exact (cellDeriv_arg_deriv_le L E hy (by linarith) hinv i hi).trans
        (cellDeriv_arg_pow_le ht hi (hik.trans hk)))
  rw [iteratedFDerivWithin_of_isOpen k hU hy] at h
  exact h

/-! ### The Gaussian factor `1/φ_M` -/

/-- The derivatives of `t ↦ (M/2) t²`. -/
theorem cellDeriv_quad_deriv_le {M : ℝ} (hM : 1 ≤ M) (i : ℕ) (hi : 1 ≤ i) (t : ℝ) :
    |iteratedDeriv i (fun s : ℝ => M / 2 * s ^ 2) t| ≤ (M * (|t| + 1)) ^ i := by
  have d1 : deriv (fun s : ℝ => M / 2 * s ^ 2) = fun s => M * s := by
    funext s; simp; ring
  have d2 : deriv (fun s : ℝ => M * s) = fun _ => M := by
    funext s; simp
  have hM0 : 0 ≤ M := by linarith
  have ht : 1 ≤ |t| + 1 := by linarith [abs_nonneg t]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [iteratedDeriv_succ', d1]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    simp only [iteratedDeriv_zero, zero_add, pow_one, abs_mul, abs_of_nonneg hM0]
    nlinarith [abs_nonneg t]
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [iteratedDeriv_succ', d2, iteratedDeriv_const]
    split_ifs with hj
    · subst hj
      simp only [zero_add, abs_of_nonneg hM0]
      have h1 : M ≤ M * (|t| + 1) := le_mul_of_one_le_right hM0 ht
      have h2 : 1 ≤ M * (|t| + 1) := by nlinarith
      calc M ≤ M * (|t| + 1) := h1
        _ = (M * (|t| + 1)) ^ 1 := (pow_one _).symm
        _ ≤ (M * (|t| + 1)) ^ (1 + 1) := pow_le_pow_right₀ h2 (by norm_num)
    · simp only [abs_zero]; positivity

/-- The derivatives of `t ↦ exp((M/2) t²)`: at most `k! (M (|t| + 1))^k exp((M/2) t²)`. -/
theorem cellDeriv_gexp_deriv_le {M : ℝ} (hM : 1 ≤ M) (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (fun s : ℝ => Real.exp (M / 2 * s ^ 2)) t‖ ≤
      k.factorial * Real.exp (M / 2 * t ^ 2) * (M * (|t| + 1)) ^ k := by
  have h := norm_iteratedFDeriv_comp_le (g := Real.exp) (f := fun s : ℝ => M / 2 * s ^ 2)
    (n := k) (N := ∞) Real.contDiff_exp (by fun_prop) (by exact_mod_cast le_top) t
    (C := Real.exp (M / 2 * t ^ 2)) (D := M * (|t| + 1))
    (fun i _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    (fun i hi _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact cellDeriv_quad_deriv_le hM i hi t)
  exact h

/-- `‖D^n (c f)‖ = c ‖D^n f‖` for `c ≥ 0`. -/
theorem cellDeriv_norm_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x) {c : ℝ} (hc : 0 ≤ c) :
    ‖iteratedFDeriv ℝ n (fun y => c * f y) x‖ = c * ‖iteratedFDeriv ℝ n f x‖ := by
  have := iteratedFDeriv_const_smul_apply' (a := c) hf
  simp only [smul_eq_mul] at this
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

/-- The reciprocal Gaussian product as a product of exponentials. -/
theorem cellDeriv_inv_gauss {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) (y : ι → ℝ) :
    (gaussDens M y)⁻¹ = Real.sqrt (2 * Real.pi * M⁻¹) ^ Fintype.card ι *
      ∏ i, Real.exp (M / 2 * y i ^ 2) := by
  unfold gaussDens
  rw [← Finset.prod_inv_distrib, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ (inv_nonneg.2 hM.le), mul_inv, inv_inv,
    ← Real.exp_neg]
  congr 2
  field_simp
  ring

/-- The derivatives of `y ↦ ∏_s exp((M/2) y_s²)` relative to itself. -/
theorem cellDeriv_gprod_deriv_le {ι : Type*} [Fintype ι] {M : ℝ} (hM : 1 ≤ M)
    (n : ℕ) (y : ι → ℝ) :
    ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun z : ι → ℝ => ∏ i, Real.exp (M / 2 * z i ^ 2)) y‖ ≤
      ((Fintype.card ι : ℝ) * (n * (M * (‖y‖ + 1)))) ^ m * ∏ i, Real.exp (M / 2 * y i ^ 2) := by
  classical
  have hM0 : 0 ≤ M := by linarith
  have hsmooth : ContDiff ℝ ∞ fun s : ℝ => Real.exp (M / 2 * s ^ 2) := by fun_prop
  have h := cellDeriv_prod_le (Finset.univ : Finset ι)
    (f := fun i z => Real.exp (M / 2 * z i ^ 2)) isOpen_univ
    (fun i _ => ((hsmooth.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff)
      ).contDiffOn) (Set.mem_univ y) (n := n) (Q := n * (M * (‖y‖ + 1))) (by positivity)
    (b := fun i => Real.exp (M / 2 * y i ^ 2)) (fun i _ k hk => by
      have h1 := cellDeriv_comp_affine hsmooth (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ι => ℝ) i) 0 k y
      simp only [ContinuousLinearMap.proj_apply, add_zero] at h1
      rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)] at h1
      have h2 := cellDeriv_gexp_deriv_le hM k (y i)
      have hp : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
          rw [one_mul]; exact norm_le_pi_norm z i
      have hyi : |y i| ≤ ‖y‖ := by
        have := norm_le_pi_norm y i; rwa [Real.norm_eq_abs] at this
      have hfac : (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
        have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
        have h2 : (k : ℝ) ^ k ≤ (n : ℝ) ^ k := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast hk) k
        exact (by exact_mod_cast h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k).trans h2
      refine h1.trans ?_
      calc ‖iteratedFDeriv ℝ k (fun s : ℝ => Real.exp (M / 2 * s ^ 2)) (y i)‖ *
            ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i‖ ^ k
          ≤ (k.factorial * Real.exp (M / 2 * y i ^ 2) * (M * (|y i| + 1)) ^ k) * 1 ^ k := by
            gcongr
        _ ≤ ((n : ℝ) ^ k * Real.exp (M / 2 * y i ^ 2) * (M * (‖y‖ + 1)) ^ k) := by
            rw [one_pow, mul_one]
            gcongr
        _ = (n * (M * (‖y‖ + 1))) ^ k * Real.exp (M / 2 * y i ^ 2) := by
            simp only [mul_pow]; ring)
  simpa using h

/-! ### The bump factors -/

/-- The Cauchy estimate in the form used below: for orders `k ≤ N`,
`|F_*^{(k)}| ≤ B^k K^θ F_*^{1-θ}` with `B = ((N + 2)/θ)^{2C}`. -/
theorem cellDeriv_bump_pow {Cb : ℝ} (hCb : 0 < Cb)
    (hcau : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → ∀ (a : ℕ) (s : ℝ),
      |iteratedDeriv a bumpF s| ≤
        Real.exp (Cb * (a + 1) * Real.log ((a + 2) / θ)) * bumpF s ^ (1 - θ))
    {K : ℝ} (hK1 : 1 ≤ K) (hK : ∀ y, bumpF y ≤ K) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    {N k : ℕ} (hk : k ≤ N) (s : ℝ) :
    |iteratedDeriv k bumpF s| ≤ (((N + 2) / θ) ^ (2 * Cb)) ^ k * K ^ θ * bumpF s ^ (1 - θ) := by
  have hF0 : 0 ≤ bumpF s := bumpF_spec.2.1 s
  have hKθ : 1 ≤ K ^ θ := Real.one_le_rpow hK1 hθ0.le
  have hFr : 0 ≤ bumpF s ^ (1 - θ) := Real.rpow_nonneg hF0 _
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [iteratedDeriv_zero, pow_zero, one_mul, abs_of_nonneg hF0]
    rcases hF0.eq_or_lt with hz | hp
    · rw [← hz]; positivity
    · calc bumpF s = bumpF s ^ θ * bumpF s ^ (1 - θ) := by
            rw [← Real.rpow_add hp]; simp
        _ ≤ K ^ θ * bumpF s ^ (1 - θ) := by
            gcongr; exact hK s
  · have h := hcau θ hθ0 hθ1 k s
    refine h.trans ?_
    have hN : (0 : ℝ) < (N + 2) / θ := by positivity
    have hk2 : (1 : ℝ) < (k + 2) / θ := by
      rw [lt_div_iff₀ hθ0]; have : (0 : ℝ) ≤ k := by positivity
      linarith
    have hlog0 : 0 ≤ Real.log ((k + 2) / θ) := (Real.log_pos hk2).le
    have hlogle : Real.log ((k + 2) / θ) ≤ Real.log ((N + 2) / θ) :=
      Real.log_le_log (by linarith) (by
        apply div_le_div_of_nonneg_right _ hθ0.le
        have : (k : ℝ) ≤ N := by exact_mod_cast hk
        linarith)
    have hB : (((N + 2) / θ) ^ (2 * Cb)) ^ k = Real.exp (2 * Cb * k * Real.log ((N + 2) / θ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, Real.rpow_def_of_pos hN]
      congr 1; ring
    rw [hB]
    have hkk : ((k : ℝ) + 1) ≤ 2 * k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      linarith
    have hexp : Real.exp (Cb * (k + 1) * Real.log ((k + 2) / θ)) ≤
        Real.exp (2 * Cb * k * Real.log ((N + 2) / θ)) := by
      apply Real.exp_le_exp.2
      have h1 : Cb * (k + 1) * Real.log ((k + 2) / θ) ≤ Cb * (2 * k) * Real.log ((k + 2) / θ) := by
        gcongr
      have h2 : Cb * (2 * k) * Real.log ((k + 2) / θ) ≤ Cb * (2 * k) * Real.log ((N + 2) / θ) := by
        gcongr
      linarith
    calc Real.exp (Cb * (k + 1) * Real.log ((k + 2) / θ)) * bumpF s ^ (1 - θ)
        ≤ Real.exp (2 * Cb * k * Real.log ((N + 2) / θ)) * (K ^ θ * bumpF s ^ (1 - θ)) := by
          gcongr
          exact le_mul_of_one_le_left hFr hKθ
      _ = _ := by ring

section ScaledBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scaled bump `z ↦ F_*((ℓ z + c)/w)/w` has `‖D^k‖ ≤ (B λ/w)^k (K/w)^θ (value)^{1-θ}`. -/
theorem cellDeriv_sbump_le (ℓ : E →L[ℝ] ℝ) {lam : ℝ} (hℓ : ‖ℓ‖ ≤ lam) (c : ℝ) {w : ℝ}
    (hw : 0 < w) {B K θ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) {n : ℕ}
    (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (z : E) : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun z => bumpF ((ℓ z + c) / w) / w) z‖ ≤
      (B * lam / w) ^ k * ((K / w) ^ θ * (bumpF ((ℓ z + c) / w) / w) ^ (1 - θ)) := by
  intro k hk
  have hsm : ContDiff ℝ ∞ bumpF := contDiff_infty.2 fun n => bumpF_spec.2.2.2 n
  have e : (fun z => bumpF ((ℓ z + c) / w) / w) =
      fun z => w⁻¹ * bumpF ((w⁻¹ • ℓ) z + c / w) := by
    funext z
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show (ℓ z + c) / w = w⁻¹ * ℓ z + c / w by ring, div_eq_inv_mul _ w]
  have hca : ContDiffAt ℝ k (fun z => bumpF ((w⁻¹ • ℓ) z + c / w)) z :=
    ((hsm.comp ((w⁻¹ • ℓ).contDiff.add contDiff_const)).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e, cellDeriv_norm_const_mul hca (inv_nonneg.2 hw.le)]
  have h1 := cellDeriv_comp_affine hsm (w⁻¹ • ℓ) (c / w) k z
  have h2 := hbump k hk ((w⁻¹ • ℓ) z + c / w)
  have hl : ‖w⁻¹ • ℓ‖ ≤ w⁻¹ * lam := by
    refine (norm_smul_le (w⁻¹) ℓ).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw)]
    exact mul_le_mul_of_nonneg_left hℓ (inv_nonneg.2 hw.le)
  have harg : (w⁻¹ • ℓ) z + c / w = (ℓ z + c) / w := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [harg] at h1 h2
  set F := bumpF ((ℓ z + c) / w) with hF
  have hF0 : 0 ≤ F := bumpF_spec.2.1 _
  have hlam : 0 ≤ lam := (norm_nonneg _).trans hℓ
  calc w⁻¹ * ‖iteratedFDeriv ℝ k (fun z => bumpF ((w⁻¹ • ℓ) z + c / w)) z‖
      ≤ w⁻¹ * ((B ^ k * K ^ θ * F ^ (1 - θ)) * (w⁻¹ * lam) ^ k) := by
        gcongr
        refine h1.trans ?_
        gcongr
    _ = (B * lam / w) ^ k * ((K / w) ^ θ * (F / w) ^ (1 - θ)) := by
        rw [Real.div_rpow hK hw.le, Real.div_rpow hF0 hw.le]
        have hw1 : w ^ θ * w ^ (1 - θ) = w := by
          rw [← Real.rpow_add hw]; simp
        rw [div_mul_div_comm, hw1, div_pow, mul_pow, inv_pow]
        field_simp
        ring

end ScaledBump

/-! ### Densities of mixtures and of linear images -/

section MixDensity

variable {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]

/-- Translating a law with a bounded continuous density by a random vector and averaging gives
the averaged translated density. -/
theorem cellDeriv_mix_density (ρ : Measure Θ) [IsProbabilityMeasure ρ] {g : (ι → ℝ) → ℝ}
    (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z) {B : ℝ} (hgB : ∀ z, g z ≤ B) {a : Θ → ι → ℝ}
    (ha : Measurable a) :
    (ρ.prod (volume.withDensity fun z => ENNReal.ofReal (g z))).map (fun p => a p.1 + p.2) =
      volume.withDensity fun z => ENNReal.ofReal (∫ θ, g (z - a θ) ∂ρ) := by
  have hF : Measurable fun p : Θ × (ι → ℝ) => a p.1 + p.2 :=
    (ha.comp measurable_fst).add measurable_snd
  have hG : Measurable fun z => ENNReal.ofReal (g z) := hg.measurable.ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), withDensity_apply _ hs]
  have h1 : ∀ θ, (volume.withDensity fun z => ENNReal.ofReal (g z))
      (Prod.mk θ ⁻¹' ((fun p : Θ × (ι → ℝ) => a p.1 + p.2) ⁻¹' s)) =
      ∫⁻ w in s, ENNReal.ofReal (g (w - a θ)) := by
    intro θ
    have hm : MeasurableSet (Prod.mk θ ⁻¹' ((fun p : Θ × (ι → ℝ) => a p.1 + p.2) ⁻¹' s)) :=
      measurable_prodMk_left (hF hs)
    rw [withDensity_apply _ hm, ← lintegral_indicator hm, ← lintegral_indicator hs]
    have := lintegral_add_left_eq_self (μ := (volume : Measure (ι → ℝ)))
      (s.indicator fun w => ENNReal.ofReal (g (w - a θ))) (a θ)
    rw [← this]
    congr 1
    funext z
    by_cases hz : a θ + z ∈ s
    · rw [Set.indicator_of_mem (show z ∈ Prod.mk θ ⁻¹' ((fun p : Θ × (ι → ℝ) => a p.1 + p.2) ⁻¹'
        s) from hz), Set.indicator_of_mem hz]
      simp
    · rw [Set.indicator_of_notMem (show z ∉ Prod.mk θ ⁻¹' ((fun p : Θ × (ι → ℝ) => a p.1 + p.2) ⁻¹'
        s) from hz), Set.indicator_of_notMem hz]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun θ w => ENNReal.ofReal (g (w - a θ))) (μ := ρ)
    (ν := volume.restrict s)
    ((hg.measurable.comp (measurable_snd.sub (ha.comp measurable_fst))).ennreal_ofReal
      ).aemeasurable]
  refine setLIntegral_congr_fun hs fun w _ => ?_
  have hint : Integrable (fun θ => g (w - a θ)) ρ :=
    Integrable.of_bound ((hg.measurable.comp (measurable_const.sub ha)).aestronglyMeasurable) B
      (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hgB _)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ => hg0 _)]

end MixDensity

section LinDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The measurable equivalence `β ↦ T β` of an invertible matrix. -/
def cellDeriv_matEquiv (T : Matrix ι ι ℝ) (hT : IsUnit T.det) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun β := T *ᵥ β
  invFun z := T⁻¹ *ᵥ z
  left_inv β := by
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hT, Matrix.one_mulVec]
  right_inv z := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]
  measurable_toFun := (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  measurable_invFun := (Continuous.matrix_mulVec continuous_const continuous_id).measurable

/-- The image of a law with density `g` under an invertible matrix `T` has the density
`|det T|⁻¹ g(T⁻¹ z)`. -/
theorem cellDeriv_lin_density (T : Matrix ι ι ℝ) (hT : IsUnit T.det) {g : (ι → ℝ) → ℝ}
    (hg : Measurable g) :
    (volume.withDensity fun z => ENNReal.ofReal (g z)).map (fun β => T *ᵥ β) =
      volume.withDensity fun z => ENNReal.ofReal (|T.det|⁻¹ * g (T⁻¹ *ᵥ z)) := by
  have hGm : Measurable fun z => ENNReal.ofReal (g z) := hg.ennreal_ofReal
  have e1 : (fun β => T *ᵥ β) = ⇑(cellDeriv_matEquiv T hT) := rfl
  have hdet : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin']; exact hT.ne_zero
  have e2 : (volume : Measure (ι → ℝ)).map (cellDeriv_matEquiv T hT) =
      ENNReal.ofReal |T.det|⁻¹ • volume := by
    have : ⇑(cellDeriv_matEquiv T hT) = ⇑(Matrix.toLin' T) := by
      funext β; rw [Matrix.toLin'_apply]; rfl
    rw [this, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, LinearMap.det_toLin',
      abs_inv]
  rw [e1, cellDens_map_withDensity_equiv volume _ hGm, e2, withDensity_smul_measure,
    ← withDensity_smul _ (hGm.comp (cellDeriv_matEquiv T hT).symm.measurable)]
  congr 1
  funext z
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _))]
  rfl

end LinDensity

/-! ### Products of scaled bumps -/

/-- `F_*` is smooth. -/
theorem cellDeriv_bumpF_smooth : ContDiff ℝ ∞ bumpF := contDiff_infty.2 fun n => bumpF_spec.2.2.2 n

/-- The root bump `R_e(s) = F_*(s/e)/e` is smooth. -/
theorem cellDeriv_rootDens_smooth (e : ℝ) : ContDiff ℝ ∞ (density_rootDens e) := by
  have : density_rootDens e = fun s => bumpF (s / e) / e := rfl
  rw [this]
  exact (cellDeriv_bumpF_smooth.comp (contDiff_id.div_const e)).div_const e

/-- The root bump of positive width has compact support. -/
theorem cellDeriv_rootDens_compact {e : ℝ} (he : 0 < e) : HasCompactSupport (density_rootDens e) :=
  HasCompactSupport.intro (isCompact_Icc (a := -e) (b := e)) fun s hs => by
    refine cellDens_rootDens_zero he ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

section BumpProd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- A product of scaled bumps `∏_j R_{w_j}(ℓ_j z)` has
`‖D^m‖ ≤ (|ι| B λ / w_min)^m (∏_j K/w_j)^θ (value)^{1-θ}`. -/
theorem cellDeriv_bprod_rel (ℓ : ι → E →L[ℝ] ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (hℓ : ∀ j, ‖ℓ j‖ ≤ lam)
    (w : ι → ℝ)
    (hw : ∀ j, 0 < w j) {wmin : ℝ} (hwmin : 0 < wmin) (hwle : ∀ j, wmin ≤ w j) {B K θ : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) {n : ℕ}
    (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (z : E) : ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (fun z => ∏ j, density_rootDens (w j) (ℓ j z)) z‖ ≤
        ((Fintype.card ι : ℝ) * (B * lam / wmin)) ^ m *
          ((∏ j, K / w j) ^ θ * (∏ j, density_rootDens (w j) (ℓ j z)) ^ (1 - θ)) := by
  classical
  intro m hm
  have h := cellDeriv_prod_le (Finset.univ : Finset ι)
    (f := fun j z => density_rootDens (w j) (ℓ j z)) isOpen_univ
    (fun j _ => ((cellDeriv_rootDens_smooth (w j)).comp (ℓ j).contDiff).contDiffOn)
    (Set.mem_univ z) (n := n) (Q := B * lam / wmin) (div_nonneg (mul_nonneg hB hlam) hwmin.le)
    (b := fun j => (K / w j) ^ θ * density_rootDens (w j) (ℓ j z) ^ (1 - θ))
    (fun j _ k hk => by
      have h1 := cellDeriv_sbump_le (ℓ j) (hℓ j) 0 (hw j) hB hK hbump z k hk
      simp only [add_zero] at h1
      refine h1.trans ?_
      have hq : B * lam / w j ≤ B * lam / wmin :=
        div_le_div_of_nonneg_left (by positivity) hwmin (hwle j)
      have h0 : 0 ≤ (K / w j) ^ θ * (bumpF (ℓ j z / w j) / w j) ^ (1 - θ) := by
        have := (hw j).le
        have : 0 ≤ bumpF (ℓ j z / w j) / w j := div_nonneg (bumpF_spec.2.1 _) (hw j).le
        positivity
      calc (B * lam / w j) ^ k * ((K / w j) ^ θ * (bumpF (ℓ j z / w j) / w j) ^ (1 - θ))
          ≤ (B * lam / wmin) ^ k * ((K / w j) ^ θ * (bumpF (ℓ j z / w j) / w j) ^ (1 - θ)) := by
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (div_nonneg (mul_nonneg hB hlam) (hw j).le) hq k) h0
        _ = _ := rfl) m hm
  simp only [Finset.card_univ] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun j _ => div_nonneg hK (hw j).le),
    Real.finsetProd_rpow _ _ (fun j _ => cellDens_rootDens_nonneg (hw j) _)]

end BumpProd

/-! ### Explicit densities of the interior and layer laws -/

/-- The product of the jitter bumps `∏_x R_{w_x}(z_x)`. -/
def cellDeriv_gJ {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∏ x, density_rootDens (w x) (z x)

/-- The density of the interior law of §39.1.1: the jitter bumps averaged over the rim
shift `υ`. -/
def cellDeriv_kJ (L : ℕ) (v₀ : punctSet L → ℝ) (a : ℝ) (w : punctSet L → ℝ)
    (z : punctSet L → ℝ) : ℝ :=
  ∫ υ, cellDeriv_gJ w (z - density_rimProfile L v₀ υ) ∂unifLaw a

/-- The density of the bump diagonal: `|det T|⁻¹ ∏_q R_h((T⁻¹ z)_q)`. -/
def cellDeriv_gL {m : ℕ} (fr : LayerFrame) (h : ℝ) (z : LayerIdx m → ℝ) : ℝ :=
  |(density_layerT (m := m) fr).det|⁻¹ *
    ∏ q, density_rootDens h (((density_layerT (m := m) fr)⁻¹ *ᵥ z) q)

/-- The density of the layer law of §39.1.1: the bump diagonal density averaged over the
boundary uniforms. -/
def cellDeriv_kL (m : ℕ) (fr : LayerFrame) (h : ℝ) (z : LayerIdx m → ℝ) : ℝ :=
  ∫ u, cellDeriv_gL fr h (z - density_layerShift fr u) ∂(Measure.pi fun _ : LayerVar => unifLaw h)

theorem cellDeriv_gJ_cont {ι : Type*} [Fintype ι] (w : ι → ℝ) : Continuous (cellDeriv_gJ w) :=
  continuous_finsetProd _ fun x _ => (cellDens_rootDens_cont (w x)).comp (continuous_apply x)

theorem cellDeriv_gJ_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ x, 0 < w x) (z : ι → ℝ) :
    0 ≤ cellDeriv_gJ w z :=
  Finset.prod_nonneg fun x _ => cellDens_rootDens_nonneg (hw x) _

theorem cellDeriv_gJ_le {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ x, 0 < w x) {K : ℝ}
    (hK : ∀ y, bumpF y ≤ K) (z : ι → ℝ) : cellDeriv_gJ w z ≤ ∏ x, K / w x :=
  Finset.prod_le_prod₀ (fun x _ => cellDens_rootDens_nonneg (hw x) _)
    fun x _ => cellDens_rootDens_le hK (hw x) _

/-- The interior law has the density `cellDeriv_kJ`. -/
theorem cellDeriv_interiorLaw_eq (L : ℕ) (hL : 0 < L) (v₀ : punctSet L → ℝ) (D₁ D₂ ε : ℝ)
    (hε : 0 < ε) :
    density_interiorLaw L v₀ D₁ D₂ ε = volume.withDensity fun z => ENNReal.ofReal
      (cellDeriv_kJ L v₀ ((L : ℝ) ^ (-D₁)) (jitterWidth L ((L : ℝ) ^ (-D₂)) ε) z) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set w := jitterWidth L ((L : ℝ) ^ (-D₂)) ε with hwdef
  have hw : ∀ x, 0 < w x := fun x => cellDens_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x
  obtain ⟨K, -, hK⟩ := cellDens_bumpF_sup
  have := cellDens_unifLaw_prob (Real.rpow_pos_of_pos hLpos (-D₁))
  have hpi : Measure.pi (fun x => bumpLaw (w x)) =
      volume.withDensity fun z => ENNReal.ofReal (cellDeriv_gJ w z) :=
    cellDens_pi_ofReal_withDensity (fun x y => bumpF (y / w x) / w x)
      (fun x y => div_nonneg (bumpF_spec.2.1 _) (hw x).le)
      (fun x => cellDens_bumpDens_integrable (hw x))
  unfold density_interiorLaw
  rw [← hwdef, hpi]
  exact cellDeriv_mix_density _ (cellDeriv_gJ_cont w) (cellDeriv_gJ_nonneg hw)
    (cellDeriv_gJ_le hw hK) (cellDens_rimProfile_meas L v₀)

section Layer

variable {m : ℕ}

theorem cellDeriv_layerT_unit (fr : LayerFrame) : IsUnit (density_layerT (m := m) fr).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  have := cellDens_layerT_det (m := m) fr
  rw [h0] at this; norm_num at this

theorem cellDeriv_gL_cont (fr : LayerFrame) (h : ℝ) : Continuous (cellDeriv_gL (m := m) fr h) :=
  continuous_const.mul (continuous_finsetProd _ fun q _ => (cellDens_rootDens_cont h).comp
    ((continuous_apply q).comp (Continuous.matrix_mulVec continuous_const continuous_id)))

theorem cellDeriv_gL_nonneg (fr : LayerFrame) {h : ℝ} (hh : 0 < h) (z : LayerIdx m → ℝ) :
    0 ≤ cellDeriv_gL fr h z :=
  mul_nonneg (inv_nonneg.2 (abs_nonneg _))
    (Finset.prod_nonneg fun _ _ => cellDens_rootDens_nonneg hh _)

theorem cellDeriv_gL_le (fr : LayerFrame) {h : ℝ} (hh : 0 < h) {K : ℝ} (hK : ∀ y, bumpF y ≤ K)
    (z : LayerIdx m → ℝ) : cellDeriv_gL fr h z ≤ ∏ _q : LayerIdx m, K / h := by
  have h1 : |(density_layerT (m := m) fr).det|⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (cellDens_layerT_det fr)
  have h2 : ∏ q, density_rootDens h (((density_layerT (m := m) fr)⁻¹ *ᵥ z) q) ≤
      ∏ _q : LayerIdx m, K / h :=
    Finset.prod_le_prod₀ (fun q _ => cellDens_rootDens_nonneg hh _)
      fun q _ => cellDens_rootDens_le hK hh _
  have h3 : 0 ≤ ∏ q, density_rootDens h (((density_layerT (m := m) fr)⁻¹ *ᵥ z) q) :=
    Finset.prod_nonneg fun q _ => cellDens_rootDens_nonneg hh _
  calc cellDeriv_gL fr h z ≤
        1 * ∏ q, density_rootDens h (((density_layerT (m := m) fr)⁻¹ *ᵥ z) q) :=
        mul_le_mul_of_nonneg_right h1 h3
    _ ≤ _ := by rw [one_mul]; exact h2

/-- The layer law has the density `cellDeriv_kL`. -/
theorem cellDeriv_layerLaw_eq (fr : LayerFrame) {h : ℝ} (hh : 0 < h) :
    density_layerLaw m fr h =
      volume.withDensity fun z => ENNReal.ofReal (cellDeriv_kL m fr h z) := by
  obtain ⟨K, -, hK⟩ := cellDens_bumpF_sup
  have : ∀ _ : LayerVar, IsProbabilityMeasure (unifLaw h) := fun _ => cellDens_unifLaw_prob hh
  have : ∀ _ : LayerIdx m, IsProbabilityMeasure (bumpLaw h) := fun _ => cellDens_bumpLaw_prob hh
  have hpi : Measure.pi (fun _ : LayerIdx m => bumpLaw h) =
      volume.withDensity fun z => ENNReal.ofReal (∏ q, density_rootDens h (z q)) :=
    cellDens_pi_ofReal_withDensity (fun _ y => bumpF (y / h) / h)
      (fun _ y => div_nonneg (bumpF_spec.2.1 _) hh.le) (fun _ => cellDens_bumpDens_integrable hh)
  have hT : (bumpDiag fr : (LayerIdx m → ℝ) → LayerIdx m → ℝ) =
      fun β => density_layerT fr *ᵥ β := funext fun β => (cellDens_layerT_mulVec fr β).symm
  have hgm : Measurable fun z : LayerIdx m → ℝ => ∏ q, density_rootDens h (z q) :=
    (continuous_finsetProd _ fun q _ => (cellDens_rootDens_cont h).comp
      (continuous_apply q)).measurable
  have hlin : (Measure.pi fun _ : LayerIdx m => bumpLaw h).map (bumpDiag fr) =
      volume.withDensity fun z => ENNReal.ofReal (cellDeriv_gL fr h z) := by
    rw [hpi, hT, cellDeriv_lin_density _ (cellDeriv_layerT_unit fr) hgm]
    rfl
  have hcont := cellDens_layerShift_cont (m := m) fr
  have e1 : (Measure.pi fun _ : LayerVar => unifLaw h).prod
      ((Measure.pi fun _ : LayerIdx m => bumpLaw h).map (bumpDiag fr)) =
      ((Measure.pi fun _ : LayerVar => unifLaw h).prod
        (Measure.pi fun _ : LayerIdx m => bumpLaw h)).map (Prod.map id (bumpDiag fr)) := by
    rw [← Measure.map_prod_map _ _ measurable_id
      (hT ▸ (Continuous.matrix_mulVec continuous_const continuous_id).measurable), Measure.map_id]
  have hg : Measurable fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => density_layerShift fr p.1 +
      p.2 := (hcont.measurable.comp measurable_fst).add measurable_snd
  have hF : Measurable (Prod.map (id : (LayerVar → ℝ) → _)
      (bumpDiag fr : (LayerIdx m → ℝ) → LayerIdx m → ℝ)) :=
    measurable_id.prodMap
      (hT ▸ (Continuous.matrix_mulVec continuous_const continuous_id).measurable)
  have e2 : density_layerLaw m fr h =
      (((Measure.pi fun _ : LayerVar => unifLaw h).prod
        ((Measure.pi fun _ : LayerIdx m => bumpLaw h).map (bumpDiag fr))).map
          fun p => density_layerShift fr p.1 + p.2) := by
    rw [e1, Measure.map_map hg hF]
    rfl
  rw [e2, hlin]
  exact cellDeriv_mix_density (Measure.pi fun _ : LayerVar => unifLaw h) (cellDeriv_gL_cont fr h)
    (cellDeriv_gL_nonneg fr hh)
    (cellDeriv_gL_le fr hh hK) hcont.measurable

end Layer

/-! ### Smoothness and derivative bounds of the interior and layer densities -/

/-- The row `z ↦ (A z)_q` of a matrix as a continuous linear form. -/
def cellDeriv_row {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (q : ι) :
    (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj q).comp (Matrix.toLin' A))

theorem cellDeriv_row_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (q : ι)
    (z : ι → ℝ) : cellDeriv_row A q z = (A *ᵥ z) q := by
  simp [cellDeriv_row, Matrix.toLin'_apply]

/-- A row with entries of modulus at most one has norm at most the number of entries. -/
theorem cellDeriv_row_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ q p, |A q p| ≤ 1) (q : ι) : ‖cellDeriv_row A q‖ ≤ Fintype.card ι := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [cellDeriv_row_apply, Real.norm_eq_abs]
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ p, A q p * z p| ≤ ∑ p, |A q p * z p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : ι, ‖z‖ := Finset.sum_le_sum fun p _ => by
        rw [abs_mul]
        have h1 : |z p| ≤ ‖z‖ := by
          have := norm_le_pi_norm z p; rwa [Real.norm_eq_abs] at this
        calc |A q p| * |z p| ≤ 1 * ‖z‖ := mul_le_mul (hA q p) h1 (abs_nonneg _) zero_le_one
          _ = ‖z‖ := one_mul _
    _ = Fintype.card ι * ‖z‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section LayerInv

variable {m : ℕ}

/-- The entries of `T⁻¹ = Wᵀ diag(1/D)` have modulus at most one. -/
theorem cellDeriv_layerTinv_entry (fr : LayerFrame) (q p : LayerIdx m) :
    |(density_layerT (m := m) fr)⁻¹ q p| ≤ 1 := by
  set W := density_layerW (m := m) fr
  have hg : Wᵀ * W = 1 := cellDens_layerW_gram fr
  have hg' : W * Wᵀ = 1 := mul_eq_one_comm.1 hg
  have hD : ∀ p : LayerIdx m, density_layerD p ≠ 0 := by
    intro p; rcases p with i | ⟨ν, a⟩
    · simp [density_layerD]
    · simp [density_layerD, cellDens_layerNormal_ne a]
  have hinv : (density_layerT (m := m) fr)⁻¹ =
      Wᵀ * Matrix.diagonal fun p => 1 / density_layerD p := by
    refine Matrix.inv_eq_right_inv ?_
    rw [density_layerT, Matrix.mul_assoc, ← Matrix.mul_assoc W, hg', Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext p; field_simp [hD p]
  rw [hinv, Matrix.mul_diagonal, Matrix.transpose_apply, abs_mul]
  have hW : |W p q| ≤ 1 := by
    have h1 : ∑ x, W x q * W x q = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hg q) q
    have h2 := Finset.single_le_sum (f := fun r => Wᵀ q r * W r q)
      (fun r _ => by rw [Matrix.transpose_apply]; exact mul_self_nonneg _) (Finset.mem_univ p)
    simp only [Matrix.transpose_apply] at h2
    rw [h1] at h2
    exact abs_le_one_iff_mul_self_le_one.2 h2
  have hd : |1 / density_layerD p| ≤ 1 := by
    rcases p with i | ⟨ν, a⟩
    · simp [density_layerD]
    · simp only [density_layerD, Sum.elim_inr, one_div_one_div]
      have h3 := cellDens_layerNormal_inv_abs a
      have hs : 1 ≤ Real.sqrt 3 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [abs_div, abs_one] at h3
      have hn : 0 < |layerNormal a| := abs_pos.2 (cellDens_layerNormal_ne a)
      rw [div_eq_iff hn.ne'] at h3
      nlinarith
  calc |W p q| * |1 / density_layerD p| ≤ 1 * 1 :=
        mul_le_mul hW hd (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem cellDeriv_gL_eq (fr : LayerFrame) (h : ℝ) :
    cellDeriv_gL (m := m) fr h = fun z => |(density_layerT (m := m) fr).det|⁻¹ *
      ∏ q, density_rootDens h (cellDeriv_row (density_layerT (m := m) fr)⁻¹ q z) := by
  funext z; simp only [cellDeriv_gL, cellDeriv_row_apply]

theorem cellDeriv_gL_smooth (fr : LayerFrame) (h : ℝ) :
    ContDiff ℝ ∞ (cellDeriv_gL (m := m) fr h) := by
  rw [cellDeriv_gL_eq]
  exact contDiff_const.mul (contDiff_prod fun q _ =>
    (cellDeriv_rootDens_smooth h).comp (cellDeriv_row _ q).contDiff)

theorem cellDeriv_gL_compact (fr : LayerFrame) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (cellDeriv_gL (m := m) fr h) := by
  set T := density_layerT (m := m) fr
  have hU := cellDeriv_layerT_unit (m := m) fr
  refine HasCompactSupport.intro ((isCompact_univ_pi fun _ : LayerIdx m =>
    isCompact_Icc (a := -h) (b := h)).image
      (Continuous.matrix_mulVec (A := fun _ : LayerIdx m → ℝ => T) continuous_const continuous_id))
    fun z hz => ?_
  have : ¬ ∀ q, |(T⁻¹ *ᵥ z) q| < h := by
    intro hq
    refine hz ⟨T⁻¹ *ᵥ z, fun q _ => ?_, ?_⟩
    · exact abs_le.1 (hq q).le
    · change T *ᵥ (T⁻¹ *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  simp only [not_forall, not_lt] at this
  obtain ⟨q, hq⟩ := this
  simp only [cellDeriv_gL]
  rw [Finset.prod_eq_zero (Finset.mem_univ q) (cellDens_rootDens_zero hh hq), mul_zero]

/-- The relative derivative bound of the bump diagonal density. -/
theorem cellDeriv_gL_rel (fr : LayerFrame) {h : ℝ} (hh : 0 < h) {B K θ : ℝ} (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) {n : ℕ}
    (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (z : LayerIdx m → ℝ) : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (cellDeriv_gL (m := m) fr h) z‖ ≤
      ((Fintype.card (LayerIdx m) : ℝ) * (B * Fintype.card (LayerIdx m) / h)) ^ k *
        ((∏ _q : LayerIdx m, K / h) ^ θ * cellDeriv_gL fr h z ^ (1 - θ)) := by
  intro k hk
  set T := density_layerT (m := m) fr
  set c := |T.det|⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (abs_nonneg _)
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (cellDens_layerT_det fr)
  have hP := cellDeriv_bprod_rel (fun q => cellDeriv_row T⁻¹ q) (lam := Fintype.card (LayerIdx m))
    (by positivity) (fun q => cellDeriv_row_norm (cellDeriv_layerTinv_entry fr) q)
    (fun _ => h) (fun _ => hh) hh (fun _ => le_rfl) hB hK hbump z k hk
  have hsm : ContDiff ℝ ∞ fun z => ∏ q, density_rootDens h (cellDeriv_row T⁻¹ q z) :=
    contDiff_prod fun q _ => (cellDeriv_rootDens_smooth h).comp (cellDeriv_row _ q).contDiff
  rw [cellDeriv_gL_eq, cellDeriv_norm_const_mul (hsm.contDiffAt.of_le (by exact_mod_cast le_top))
    hc0]
  have hp0 : 0 ≤ ∏ q, density_rootDens h (cellDeriv_row T⁻¹ q z) :=
    Finset.prod_nonneg fun _ _ => cellDens_rootDens_nonneg hh _
  have hcr : c ≤ c ^ (1 - θ) := Real.self_le_rpow_of_le_one hc0 hc1 (by linarith)
  rw [Real.mul_rpow hc0 hp0]
  have hX : 0 ≤ ((Fintype.card (LayerIdx m) : ℝ) * (B * Fintype.card (LayerIdx m) / h)) ^ k *
      ((∏ _q : LayerIdx m, K / h) ^ θ) := by positivity
  calc c * ‖iteratedFDeriv ℝ k (fun z => ∏ q, density_rootDens h (cellDeriv_row T⁻¹ q z)) z‖
      ≤ c * (((Fintype.card (LayerIdx m) : ℝ) * (B * Fintype.card (LayerIdx m) / h)) ^ k *
        ((∏ _q : LayerIdx m, K / h) ^ θ *
          (∏ q, density_rootDens h (cellDeriv_row T⁻¹ q z)) ^ (1 - θ))) :=
        mul_le_mul_of_nonneg_left hP hc0
    _ = (((Fintype.card (LayerIdx m) : ℝ) * (B * Fintype.card (LayerIdx m) / h)) ^ k *
        ((∏ _q : LayerIdx m, K / h) ^ θ)) *
          (c * (∏ q, density_rootDens h (cellDeriv_row T⁻¹ q z)) ^ (1 - θ)) := by ring
    _ ≤ (((Fintype.card (LayerIdx m) : ℝ) * (B * Fintype.card (LayerIdx m) / h)) ^ k *
        ((∏ _q : LayerIdx m, K / h) ^ θ)) *
          (c ^ (1 - θ) * (∏ q, density_rootDens h (cellDeriv_row T⁻¹ q z)) ^ (1 - θ)) := by
        gcongr
    _ = _ := by ring

end LayerInv

section KJL

variable {ι : Type*} [Fintype ι]

theorem cellDeriv_gJ_eq (w : ι → ℝ) : cellDeriv_gJ w =
    fun z => ∏ x, density_rootDens (w x) (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) x z) := rfl

theorem cellDeriv_gJ_smooth (w : ι → ℝ) : ContDiff ℝ ∞ (cellDeriv_gJ w) := by
  rw [cellDeriv_gJ_eq]
  exact contDiff_prod fun x _ => (cellDeriv_rootDens_smooth (w x)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x).contDiff

theorem cellDeriv_gJ_compact {w : ι → ℝ} (hw : ∀ x, 0 < w x) : HasCompactSupport (cellDeriv_gJ w) :=
  HasCompactSupport.intro (isCompact_univ_pi fun x => isCompact_Icc (a := -w x) (b := w x))
    fun z hz => by
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall, Set.mem_Icc] at hz
      obtain ⟨x, hx⟩ := hz
      have : w x ≤ |z x| := by
        rw [← abs_le] at hx
        exact (lt_of_not_ge hx).le
      exact Finset.prod_eq_zero (Finset.mem_univ x) (cellDens_rootDens_zero (hw x) this)

/-- The relative derivative bound of the product of the jitter bumps. -/
theorem cellDeriv_gJ_rel {w : ι → ℝ} (hw : ∀ x, 0 < w x) {wmin : ℝ}
    (hwmin : 0 < wmin)
    (hwle : ∀ x, wmin ≤ w x) {B K θ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) {n : ℕ}
    (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (z : ι → ℝ) : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (cellDeriv_gJ w) z‖ ≤
      ((Fintype.card ι : ℝ) * (B * 1 / wmin)) ^ k *
        ((∏ x, K / w x) ^ θ * cellDeriv_gJ w z ^ (1 - θ)) := by
  classical
  rw [cellDeriv_gJ_eq]
  exact cellDeriv_bprod_rel _ zero_le_one (fun x => by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]; exact norm_le_pi_norm z x) w hw hwmin hwle hB hK hbump z

end KJL

/-- The interior density is smooth, with derivatives the averaged derivatives. -/
theorem cellDeriv_kJ_smooth (L : ℕ) (v₀ : punctSet L → ℝ) {a : ℝ} (ha : 0 < a)
    {w : punctSet L → ℝ} (hw : ∀ x, 0 < w x) : ContDiff ℝ ∞ (cellDeriv_kJ L v₀ a w) := by
  have := cellDens_unifLaw_prob ha
  exact (cellDeriv_mix (cellDeriv_gJ_smooth w) (cellDeriv_gJ_compact hw) (unifLaw a)
    (cellDens_rimProfile_meas L v₀)).1

theorem cellDeriv_kJ_nonneg (L : ℕ) (v₀ : punctSet L → ℝ) (a : ℝ) {w : punctSet L → ℝ}
    (hw : ∀ x, 0 < w x) (z : punctSet L → ℝ) : 0 ≤ cellDeriv_kJ L v₀ a w z :=
  integral_nonneg fun _ => cellDeriv_gJ_nonneg hw _

/-- The relative derivative bound of the interior density. -/
theorem cellDeriv_kJ_rel (L : ℕ) (v₀ : punctSet L → ℝ) {a : ℝ} (ha : 0 < a)
    {w : punctSet L → ℝ} (hw : ∀ x, 0 < w x) {wmin : ℝ} (hwmin : 0 < wmin)
    (hwle : ∀ x, wmin ≤ w x) {B K θ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {n : ℕ} (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (z : punctSet L → ℝ) : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (cellDeriv_kJ L v₀ a w) z‖ ≤
      ((Fintype.card (punctSet L) : ℝ) * (B * 1 / wmin)) ^ k * (∏ x, K / w x) ^ θ *
        cellDeriv_kJ L v₀ a w z ^ (1 - θ) := by
  intro k hk
  have := cellDens_unifLaw_prob ha
  have hA0 : 0 ≤ ((Fintype.card (punctSet L) : ℝ) * (B * 1 / wmin)) ^ k * (∏ x, K / w x) ^ θ := by
    have : 0 ≤ ∏ x, K / w x := Finset.prod_nonneg fun x _ => div_nonneg hK (hw x).le
    positivity
  exact cellDeriv_mix_rel (cellDeriv_gJ_smooth w) (cellDeriv_gJ_compact hw)
    (cellDeriv_gJ_nonneg hw) (unifLaw a) (cellDens_rimProfile_meas L v₀) hθ0 hθ1 hA0
    (fun z => by
      have := cellDeriv_gJ_rel hw hwmin hwle hB hK hbump z k hk
      rwa [← mul_assoc] at this) z

/-- The interior density vanishes off the potentials `v⁰ + υ 1_{Z⁺} + ζ` with `|υ| ≤ a` and
`|ζ_x| ≤ w_x`. -/
theorem cellDeriv_kJ_eq_zero (L : ℕ) (v₀ : punctSet L → ℝ) {a : ℝ} {w : punctSet L → ℝ}
    (hw : ∀ x, 0 < w x) {z : punctSet L → ℝ}
    (hz : ∀ υ, |υ| ≤ a → ∀ ζ : punctSet L → ℝ, (∀ x, |ζ x| ≤ w x) →
      z ≠ density_rimProfile L v₀ υ + ζ) : cellDeriv_kJ L v₀ a w z = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [cellDens_unifLaw_ae (h := a)] with υ hυ
  have : ¬ ∀ x, |(z - density_rimProfile L v₀ υ) x| < w x := fun h =>
    hz υ hυ (z - density_rimProfile L v₀ υ) (fun x => (h x).le) (by abel)
  simp only [not_forall, not_lt] at this
  obtain ⟨x, hx⟩ := this
  exact Finset.prod_eq_zero (Finset.mem_univ x) (cellDens_rootDens_zero (hw x) hx)

section KL

variable {m : ℕ}

theorem cellDeriv_kL_smooth (fr : LayerFrame) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ ∞ (cellDeriv_kL m fr h) := by
  have : ∀ _ : LayerVar, IsProbabilityMeasure (unifLaw h) := fun _ => cellDens_unifLaw_prob hh
  exact (cellDeriv_mix (cellDeriv_gL_smooth fr h) (cellDeriv_gL_compact fr hh)
    (Measure.pi fun _ : LayerVar => unifLaw h) (cellDens_layerShift_cont fr).measurable).1

theorem cellDeriv_kL_nonneg (fr : LayerFrame) {h : ℝ} (hh : 0 < h) (z : LayerIdx m → ℝ) :
    0 ≤ cellDeriv_kL m fr h z :=
  integral_nonneg fun _ => cellDeriv_gL_nonneg fr hh _

/-- The relative derivative bound of the layer density. -/
theorem cellDeriv_kL_rel (fr : LayerFrame) {h : ℝ} (hh : 0 < h) {B K θ : ℝ} (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {n : ℕ}
    (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (z : LayerIdx m → ℝ) : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (cellDeriv_kL m fr h) z‖ ≤
      ((Fintype.card (LayerIdx m) : ℝ) * (B * Fintype.card (LayerIdx m) / h)) ^ k *
        (∏ _q : LayerIdx m, K / h) ^ θ * cellDeriv_kL m fr h z ^ (1 - θ) := by
  intro k hk
  have : ∀ _ : LayerVar, IsProbabilityMeasure (unifLaw h) := fun _ => cellDens_unifLaw_prob hh
  have hA0 : 0 ≤ ((Fintype.card (LayerIdx m) : ℝ) * (B * Fintype.card (LayerIdx m) / h)) ^ k *
      (∏ _q : LayerIdx m, K / h) ^ θ := by
    have : 0 ≤ ∏ _q : LayerIdx m, K / h := Finset.prod_nonneg fun _ _ => div_nonneg hK hh.le
    positivity
  exact cellDeriv_mix_rel (cellDeriv_gL_smooth fr h) (cellDeriv_gL_compact fr hh)
    (cellDeriv_gL_nonneg fr hh) (Measure.pi fun _ : LayerVar => unifLaw h)
    (cellDens_layerShift_cont fr).measurable hθ0 hθ1 hA0
    (fun z => by
      have := cellDeriv_gL_rel fr hh hB hK hθ0 hbump z k hk
      rwa [← mul_assoc] at this) z

/-- Where the bump diagonal density is nonzero, all coordinates are at most `5h`. -/
theorem cellDeriv_gL_ne_zero (fr : LayerFrame) {h : ℝ} (hh : 0 < h) {u : LayerIdx m → ℝ}
    (hu : cellDeriv_gL fr h u ≠ 0) (q : LayerIdx m) : |u q| ≤ 5 * h := by
  set T := density_layerT (m := m) fr
  have hU := cellDeriv_layerT_unit (m := m) fr
  have hβ : ∀ p, |(T⁻¹ *ᵥ u) p| ≤ h := by
    intro p
    by_contra hp
    refine hu ?_
    simp only [cellDeriv_gL]
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (cellDens_rootDens_zero hh (not_le.1 hp).le),
      mul_zero]
  have he : u = bumpDiag fr (T⁻¹ *ᵥ u) := by
    rw [← cellDens_layerT_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU,
      Matrix.one_mulVec]
  rw [he]
  exact cellDens_bumpDiag_abs_le fr hh.le hβ q

/-- The layer density vanishes off the box of side `10 h`. -/
theorem cellDeriv_kL_eq_zero (fr : LayerFrame) {h : ℝ} (hh : 0 < h) {z : LayerIdx m → ℝ}
    (hz : ¬ ∀ q, |z q| ≤ 10 * h) : cellDeriv_kL m fr h z = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [cellDens_pi_unifLaw_ae (ι := LayerVar) hh] with u hu
  by_contra hne
  refine hz fun q => ?_
  have h1 := cellDeriv_gL_ne_zero fr hh hne q
  have h2 := cellDens_layerShift_abs_le (m := m) fr hh.le hu q
  simp only [Pi.sub_apply] at h1
  calc |z q| = |(z q - density_layerShift fr u q) + density_layerShift fr u q| := by ring_nf
    _ ≤ |z q - density_layerShift fr u q| + |density_layerShift fr u q| := abs_add_le _ _
    _ ≤ 10 * h := by linarith

end KL

/-! ### The root factors `R_e`, `R_e * ν` and their difference -/

/-- `‖D^n f(u)‖ = |f^{(n)}(u)|` on the line. -/
theorem cellDeriv_norm_line {f : ℝ → ℝ} (n : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ n f u‖ = |iteratedDeriv n f u| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

/-- The relative derivative bound of the root bump. -/
theorem cellDeriv_rootDens_rel {e : ℝ} (he : 0 < e) {B K θ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) {n : ℕ}
    (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (u : ℝ) : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (density_rootDens e) u‖ ≤
      (B / e) ^ k * (K / e) ^ θ * density_rootDens e u ^ (1 - θ) := by
  intro k hk
  have h := cellDeriv_sbump_le (ContinuousLinearMap.id ℝ ℝ) (lam := 1)
    ContinuousLinearMap.norm_id_le 0 he hB hK hbump u k hk
  simp only [ContinuousLinearMap.coe_id', id, add_zero, mul_one] at h
  rw [← mul_assoc] at h
  exact h

/-- The absolute derivative bound of the root bump. -/
theorem cellDeriv_rootDens_abs {e : ℝ} (he : 0 < e) {B K θ : ℝ} (hB : 0 ≤ B)
    (hKb : ∀ y, bumpF y ≤ K) (hθ1 : θ ≤ 1) {n : ℕ}
    (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (u : ℝ) : ∀ k ≤ n, |iteratedDeriv k (density_rootDens e) u| ≤ (B / e) ^ k * (K / e) := by
  intro k hk
  have hK : 0 ≤ K := (bumpF_spec.2.1 0).trans (hKb 0)
  have h := cellDeriv_rootDens_rel he hB hK hbump u k hk
  rw [cellDeriv_norm_line] at h
  refine h.trans ?_
  have hR0 := cellDens_rootDens_nonneg he u
  have hRK := cellDens_rootDens_le hKb he u
  have hKe : 0 ≤ K / e := div_nonneg hK he.le
  have : (K / e) ^ θ * density_rootDens e u ^ (1 - θ) ≤ K / e := by
    calc (K / e) ^ θ * density_rootDens e u ^ (1 - θ) ≤ (K / e) ^ θ * (K / e) ^ (1 - θ) := by
          gcongr
      _ = K / e := by
          rw [← Real.rpow_add' hKe (by ring_nf; norm_num : θ + (1 - θ) ≠ 0)]; simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left this (by positivity)

section Conv

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- The convolved root bump `R_e * ν` is smooth, with averaged derivatives. -/
theorem cellDeriv_rootConv_smooth {e : ℝ} (he : 0 < e) :
    ContDiff ℝ ∞ (density_rootConv e ν) ∧ ∀ (n : ℕ) u,
      iteratedFDeriv ℝ n (density_rootConv e ν) u =
        ∫ d, iteratedFDeriv ℝ n (density_rootDens e) (u - d) ∂ν :=
  cellDeriv_mix (cellDeriv_rootDens_smooth e) (cellDeriv_rootDens_compact he) ν measurable_id

/-- The relative derivative bound of `R_e * ν`. -/
theorem cellDeriv_rootConv_rel {e : ℝ} (he : 0 < e) {B K θ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {n : ℕ}
    (hbump : ∀ k ≤ n, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (u : ℝ) : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (density_rootConv e ν) u‖ ≤
      (B / e) ^ k * (K / e) ^ θ * density_rootConv e ν u ^ (1 - θ) := by
  intro k hk
  have hA0 : 0 ≤ (B / e) ^ k * (K / e) ^ θ := by
    have := div_nonneg hK he.le; have := div_nonneg hB he.le; positivity
  exact cellDeriv_mix_rel (cellDeriv_rootDens_smooth e) (cellDeriv_rootDens_compact he)
    (cellDens_rootDens_nonneg he) ν measurable_id hθ0 hθ1 hA0
    (fun s => cellDeriv_rootDens_rel he hB hK hbump s k hk) u

/-- The derivatives of `R_e * ν` on the line are the averaged derivatives of `R_e`. -/
theorem cellDeriv_rootConv_iteratedDeriv {e : ℝ} (he : 0 < e) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (density_rootConv e ν) u =
      ∫ d, iteratedDeriv n (density_rootDens e) (u - d) ∂ν := by
  obtain ⟨B, hB⟩ := cellDeriv_bdd (cellDeriv_rootDens_smooth e) (cellDeriv_rootDens_compact he) n
  have hint : Integrable (fun d => iteratedFDeriv ℝ n (density_rootDens e) (u - d)) ν :=
    Integrable.of_bound (((cellDeriv_rootDens_smooth e).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable B
      (ae_of_all _ fun d => hB _)
  rw [iteratedDeriv_eq_iteratedFDeriv, (cellDeriv_rootConv_smooth ν he).2 n u,
    ContinuousMultilinearMap.integral_apply hint]
  simp only [iteratedDeriv_eq_iteratedFDeriv]

end Conv

/-- For a symmetric law `ν` on `|d| ≤ d_*` with second moment at most `m₂`, a `C²` bounded
function has `|f(u) - ∫ f(u - d) dν| ≤ K₂ m₂ / 2` when `|f''| ≤ K₂`. -/
theorem cellDeriv_second_mean {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {K0 K2 : ℝ}
    (hf0 : ∀ x, |f x| ≤ K0) (hf2 : ∀ x, |deriv (deriv f) x| ≤ K2) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map Neg.neg = ν) {dstar m2 : ℝ}
    (hsupp : ν {d | dstar < |d|} = 0) (hmom : ∫ d, d ^ 2 ∂ν ≤ m2) (u : ℝ) :
    |f u - ∫ d, f (u - d) ∂ν| ≤ K2 * m2 / 2 := by
  have hfc : Continuous f := hf.continuous
  have hI1 : Integrable (fun d => f (u - d)) ν :=
    Integrable.of_bound (hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable K0
      (ae_of_all _ fun d => by rw [Real.norm_eq_abs]; exact hf0 _)
  have hI2 : Integrable (fun d => f (u + d)) ν :=
    Integrable.of_bound (hfc.comp (continuous_const.add continuous_id)).aestronglyMeasurable K0
      (ae_of_all _ fun d => by rw [Real.norm_eq_abs]; exact hf0 _)
  have hE : ∫ d, f (u + d) ∂ν = ∫ d, f (u - d) ∂ν := by
    conv_rhs => rw [← hsymm]
    rw [integral_map (φ := Neg.neg) (f := fun d => f (u - d)) measurable_neg.aemeasurable
      (hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
    simp [sub_neg_eq_add]
  have hbd : ∀ᵐ d ∂ν, |d| ≤ dstar := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsupp] with d hd
    simpa using hd
  have hK0 : 0 ≤ K2 := (abs_nonneg _).trans (hf2 0)
  have hRI : Integrable (fun d : ℝ => K2 * d ^ 2) ν :=
    Integrable.of_bound (C := K2 * dstar ^ 2)
      (by fun_prop : Measurable fun d : ℝ => K2 * d ^ 2).aestronglyMeasurable
      (by
        filter_upwards [hbd] with d hd
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : d ^ 2 ≤ dstar ^ 2 := by
          rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        gcongr)
  have hsum : Integrable (fun d => f (u + d) + f (u - d)) ν := hI2.add hI1
  have hint : ∫ d, (f (u + d) + f (u - d) - 2 * f u) ∂ν = 2 * (∫ d, f (u - d) ∂ν - f u) := by
    rw [integral_sub hsum (integrable_const _), integral_add hI2 hI1, hE]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    ring
  have hle : |∫ d, (f (u + d) + f (u - d) - 2 * f u) ∂ν| ≤ ∫ d, K2 * d ^ 2 ∂ν := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hRI (ae_of_all _ fun d => ?_)
    rw [Real.norm_eq_abs]
    exact cellDens_second_diff_le hf hf2 u d
  rw [hint, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), integral_const_mul] at hle
  have h4 : K2 * ∫ d, d ^ 2 ∂ν ≤ K2 * m2 := mul_le_mul_of_nonneg_left hmom hK0
  rw [abs_sub_comm]
  linarith

/-- The derivatives of `R_e - R_e * ν` are at most `(B/e)^{k+2} (K/e) m₂ / 2`. -/
theorem cellDeriv_rootDiff_abs {e : ℝ} (he : 0 < e) {B K θ : ℝ} (hB : 0 ≤ B)
    (hKb : ∀ y, bumpF y ≤ K) (hθ1 : θ ≤ 1) {n : ℕ}
    (hbump : ∀ k ≤ n + 2, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map Neg.neg = ν) {dstar m2 : ℝ}
    (hsupp : ν {d | dstar < |d|} = 0) (hmom : ∫ d, d ^ 2 ∂ν ≤ m2) (u : ℝ) :
    ∀ k ≤ n, |iteratedDeriv k (density_rootDens e - density_rootConv e ν) u| ≤
      (B / e) ^ (k + 2) * (K / e) * m2 / 2 := by
  intro k hk
  have hR := cellDeriv_rootDens_smooth e
  have hC := (cellDeriv_rootConv_smooth ν he).1
  rw [iteratedDeriv_sub (hR.contDiffAt.of_le (by exact_mod_cast le_top))
    (hC.contDiffAt.of_le (by exact_mod_cast le_top)), cellDeriv_rootConv_iteratedDeriv ν he]
  have hf : ContDiff ℝ ∞ (iteratedDeriv k (density_rootDens e)) := by
    rw [iteratedDeriv_eq_iterate]; exact hR.iterate_deriv k
  have h2 : ∀ x, |deriv (deriv (iteratedDeriv k (density_rootDens e))) x| ≤
      (B / e) ^ (k + 2) * (K / e) := fun x => by
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
    exact cellDeriv_rootDens_abs he hB hKb hθ1 hbump x (k + 2) (by omega)
  have h0 : ∀ x, |iteratedDeriv k (density_rootDens e) x| ≤ (B / e) ^ k * (K / e) := fun x =>
    cellDeriv_rootDens_abs he hB hKb hθ1 hbump x k (by omega)
  have := cellDeriv_second_mean (contDiff_infty.1 hf 2) h0 h2 ν hsymm hsupp hmom u
  linarith

/-! ### The four factors `φ_M⁻¹ σ`, `k_J`, the root factor and `k_L` -/

/-- The product of the Gaussian factor, the interior density, the root factor and the layer
density, in cell coordinates. -/
def cellDeriv_four (L : ℕ) (E : ℝ) (G : CellCoord L → ℝ) (kJ : (punctSet L → ℝ) → ℝ)
    (ρ : ℝ → ℝ) (kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ) (y : CellCoord L) : ℝ :=
  G y * kJ (density_cellJ L y) * ρ (cellDeriv_arg L E y) * kL (density_cellL L y)

section Four

variable {L : ℕ} {E : ℝ} {G : CellCoord L → ℝ} {kJ : (punctSet L → ℝ) → ℝ} {ρ : ℝ → ℝ}
  {kL : (LayerIdx (80 * L - 12) → ℝ) → ℝ}

theorem cellDeriv_four_contDiffOn (hG : ContDiff ℝ ∞ G) (hJ : ContDiff ℝ ∞ kJ)
    (hρ : ContDiff ℝ ∞ ρ) (hL : ContDiff ℝ ∞ kL) :
    ContDiffOn ℝ ∞ (cellDeriv_four L E G kJ ρ kL) (cellDeriv_U L E) :=
  (((hG.contDiffOn.mul (hJ.comp (cellDeriv_projJ L).contDiff).contDiffOn).mul
    (hρ.comp_contDiffOn (cellDeriv_arg_contDiffOn L E))).mul
      (hL.comp (cellDeriv_projL L).contDiff).contDiffOn)

/-- Near a point whose interior coordinates lie off a closed set `Z` off which `k_J`
vanishes, the product vanishes. -/
theorem cellDeriv_four_zero {Z : Set (punctSet L → ℝ)} (hZ : IsClosed Z)
    (hJZ : ∀ z, z ∉ Z → kJ z = 0) {y : CellCoord L} (hy : density_cellJ L y ∉ Z) :
    cellDeriv_four L E G kJ ρ kL =ᶠ[nhds y] fun _ => 0 := by
  have hopen : IsOpen {y : CellCoord L | density_cellJ L y ∉ Z} :=
    hZ.isOpen_compl.preimage (cellDeriv_projJ L).continuous
  filter_upwards [hopen.mem_nhds hy] with y' hy'
  simp [cellDeriv_four, hJZ _ hy']

/-- The product is smooth when `k_J` vanishes off a closed set of invertible cell matrices. -/
theorem cellDeriv_four_smooth (hG : ContDiff ℝ ∞ G) (hJ : ContDiff ℝ ∞ kJ)
    (hρ : ContDiff ℝ ∞ ρ) (hL : ContDiff ℝ ∞ kL) {Z : Set (punctSet L → ℝ)} (hZ : IsClosed Z)
    (hJZ : ∀ z, z ∉ Z → kJ z = 0) (hZU : ∀ z ∈ Z, IsUnit (cellMat L z E).det) :
    ContDiff ℝ ∞ (cellDeriv_four L E G kJ ρ kL) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : density_cellJ L y ∈ Z
  · exact (cellDeriv_four_contDiffOn hG hJ hρ hL).contDiffAt
      ((cellDeriv_U_open L E).mem_nhds (hZU _ hy))
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (cellDeriv_four_zero hZ hJZ hy)

/-- Off the closed set the derivatives of the product vanish. -/
theorem cellDeriv_four_deriv_zero {Z : Set (punctSet L → ℝ)} (hZ : IsClosed Z)
    (hJZ : ∀ z, z ∉ Z → kJ z = 0) {y : CellCoord L} (hy : density_cellJ L y ∉ Z) (k : ℕ) :
    iteratedFDeriv ℝ k (cellDeriv_four L E G kJ ρ kL) y = 0 := by
  rw [(cellDeriv_four_zero (G := G) (ρ := ρ) (kL := kL) (E := E) hZ hJZ hy).iteratedFDeriv ℝ k
    |>.eq_of_nhds]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; ext; simp
  · exact iteratedFDeriv_const_of_ne h0.ne' 0 |> fun h => congrFun h y

/-- The derivative bound of the product at a point of `U` where `‖A⁻¹‖ ≤ t`, from bounds
`Q^i b` on the derivatives of the four factors. -/
theorem cellDeriv_four_le (hG : ContDiff ℝ ∞ G) (hJ : ContDiff ℝ ∞ kJ)
    (hρ : ContDiff ℝ ∞ ρ) (hL : ContDiff ℝ ∞ kL) {y : CellCoord L}
    (hy : y ∈ cellDeriv_U L E) {t : ℝ} (ht : 1 ≤ t)
    (hinv : resOpLe (cellMat L (density_cellJ L y) E)⁻¹ t) {n : ℕ} (hn : 1 ≤ n) {Q : ℝ}
    (hQ : 1 ≤ Q) {bG bJ bρ bL : ℝ}
    (hbG : ∀ i ≤ n, ‖iteratedFDeriv ℝ i G y‖ ≤ Q ^ i * bG)
    (hbJ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i kJ (density_cellJ L y)‖ ≤ Q ^ i * bJ)
    (hbρ : ∀ i ≤ n, |iteratedDeriv i ρ (cellDeriv_arg L E y)| ≤ Q ^ i * bρ)
    (hbL : ∀ i ≤ n, ‖iteratedFDeriv ℝ i kL (density_cellL L y)‖ ≤ Q ^ i * bL) :
    ∀ k ≤ n, ‖iteratedFDeriv ℝ k (cellDeriv_four L E G kJ ρ kL) y‖ ≤
      (4 * (8 * n ^ 2 * t ^ 2 * Q)) ^ k * (bG * bJ * bρ * bL) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ0 : 0 ≤ Q := by linarith
  set Q' := 8 * (n : ℝ) ^ 2 * t ^ 2 * Q with hQ'
  have hQQ : Q ≤ Q' := by
    have : (1 : ℝ) ≤ 8 * (n : ℝ) ^ 2 * t ^ 2 := by
      have := one_le_pow₀ (n := 2) hn1; have := one_le_pow₀ (n := 2) ht; nlinarith
    nlinarith
  have hQ'0 : 0 ≤ Q' := by linarith
  have hpow : ∀ i, Q ^ i ≤ Q' ^ i := fun i => pow_le_pow_left₀ hQ0 hQQ i
  have hb0 : ∀ {b : ℝ} {f : ℕ → ℝ}, (∀ i ≤ n, f i ≤ Q ^ i * b) → (∀ i, 0 ≤ f i) → 0 ≤ b :=
    fun {b f} h h0 => by
      have := h 0 (Nat.zero_le _); rw [pow_zero, one_mul] at this; exact (h0 0).trans this
  have hbG0 : 0 ≤ bG := hb0 hbG fun _ => norm_nonneg _
  have hbJ0 : 0 ≤ bJ := hb0 hbJ fun _ => norm_nonneg _
  have hbρ0 : 0 ≤ bρ := hb0 hbρ fun _ => abs_nonneg _
  have hbL0 : 0 ≤ bL := hb0 hbL fun _ => norm_nonneg _
  let f : Fin 4 → CellCoord L → ℝ := ![G, fun z => kJ (density_cellJ L z),
    fun z => ρ (cellDeriv_arg L E z), fun z => kL (density_cellL L z)]
  let b : Fin 4 → ℝ := ![bG, bJ, bρ, bL]
  have hF : cellDeriv_four L E G kJ ρ kL = fun z => ∏ j, f j z := by
    funext z; simp [cellDeriv_four, f, Fin.prod_univ_four]
  have hfs : ∀ j ∈ (Finset.univ : Finset (Fin 4)), ContDiffOn ℝ ∞ (f j) (cellDeriv_U L E) := by
    intro j _
    fin_cases j
    · exact hG.contDiffOn
    · exact (hJ.comp (cellDeriv_projJ L).contDiff).contDiffOn
    · exact hρ.comp_contDiffOn (cellDeriv_arg_contDiffOn L E)
    · exact (hL.comp (cellDeriv_projL L).contDiff).contDiffOn
  have hfb : ∀ j ∈ (Finset.univ : Finset (Fin 4)), ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (f j) y‖ ≤ Q' ^ i * b j := by
    intro j _ i hi
    fin_cases j
    · exact (hbG i hi).trans (mul_le_mul_of_nonneg_right (hpow i) hbG0)
    · have h1 := cellDeriv_comp_clm hJ (cellDeriv_projJ L) i y
      calc _ ≤ ‖iteratedFDeriv ℝ i kJ (density_cellJ L y)‖ * ‖cellDeriv_projJ L‖ ^ i := h1
        _ ≤ (Q ^ i * bJ) * 1 ^ i := by
            gcongr
            · exact hbJ i hi
            · exact cellDeriv_projJ_norm L
        _ ≤ Q' ^ i * bJ := by rw [one_pow, mul_one]; exact mul_le_mul_of_nonneg_right (hpow i) hbJ0
    · have h1 := cellDeriv_root_comp L E hρ hy ht hinv (n := i) (C := Q ^ i * bρ)
        (fun i' hi' => (hbρ i' (hi'.trans hi)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ hi') hbρ0)) i le_rfl
      refine h1.trans ?_
      have hfac : (i.factorial : ℝ) ≤ (n : ℝ) ^ i := by
        have e1 : i.factorial ≤ i ^ i := Nat.factorial_le_pow i
        have e2 : (i : ℝ) ^ i ≤ (n : ℝ) ^ i := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast hi) i
        exact (by exact_mod_cast e1 : (i.factorial : ℝ) ≤ (i : ℝ) ^ i).trans e2
      have h8 : (8 * (i : ℝ) * t ^ 2) ^ i ≤ (8 * (n : ℝ) * t ^ 2) ^ i :=
        pow_le_pow_left₀ (by positivity) (by gcongr) i
      calc (i.factorial : ℝ) * (Q ^ i * bρ) * (8 * (i : ℝ) * t ^ 2) ^ i
          ≤ (n : ℝ) ^ i * (Q ^ i * bρ) * (8 * (n : ℝ) * t ^ 2) ^ i := by gcongr
        _ = Q' ^ i * bρ := by rw [hQ']; simp only [mul_pow]; ring
    · have h1 := cellDeriv_comp_clm hL (cellDeriv_projL L) i y
      calc _ ≤ ‖iteratedFDeriv ℝ i kL (density_cellL L y)‖ * ‖cellDeriv_projL L‖ ^ i := h1
        _ ≤ (Q ^ i * bL) * 1 ^ i := by
            gcongr
            · exact hbL i hi
            · exact cellDeriv_projL_norm L
        _ ≤ Q' ^ i * bL := by rw [one_pow, mul_one]; exact mul_le_mul_of_nonneg_right (hpow i) hbL0
  intro k hk
  have := cellDeriv_prod_le Finset.univ (cellDeriv_U_open L E) hfs hy hQ'0 hfb k hk
  rw [hF]
  refine this.trans (le_of_eq ?_)
  simp [b, Fin.prod_univ_four]

end Four

/-- For large `M` the scale relations independent of the cell choice hold: `2π ≤ M`,
`L₀ ≤ L_c`, `log L_c ≤ log M`, `1 ≤ log M`, `σ ≤ A_*`, `C_ν σ / d_* ≤ 1/2` and the loss
(39.1). -/
private theorem cellDens_ev_free (L₀ : ℕ) {Cν C_s : ℝ} (hCν : 0 < Cν) (hCs : 0 <
    C_s) {ε' : ℝ} (hε'0 : 0 < ε')
    (hε'1 : ε' ≤ 1 / 2) :
    ∃ M₁ : ℝ, ∀ M : ℝ, M₁ ≤ M →
      2 * Real.pi ≤ M ∧ L₀ ≤ cellSide M ∧ Real.log (cellSide M) ≤ Real.log M ∧
        1 ≤ Real.log M ∧ markProb M ≤ shiftCut M ∧
        Cν * (markProb M / totalCut M) ≤ 1 / 2 ∧
        C_s * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤
          ε' / 5 * transP M / Real.log M := by
  obtain ⟨Ms, hMs⟩ := scales_eventually C_s hCs (ε' / 5) (by positivity) (by linarith)
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2 * Real.pi ≤ M ∧ (L₀ : ℝ) ≤ M ^ (1 / 5 : ℝ) ∧
      2 ≤ M ^ (1 / 5 : ℝ) ∧ 1 ≤ Real.log M ∧ 2 * Cν ≤ M ^ (9 / 20 : ℝ) ∧ 1 ≤ M ∧ Ms ≤ M :=
    (Filter.eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop (L₀ : ℝ)).and
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop 2).and
          ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
            (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_ge_atTop
                (2 * Cν)).and
              ((Filter.eventually_ge_atTop (1 : ℝ)).and (Filter.eventually_ge_atTop Ms))))))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hM₁ M hM
  have hM0 : 0 < M := by linarith
  have hs := hMs M h7
  refine ⟨h1, ?_, ?_, h4, hs.1, cellDens_sigma_over_cut_le hCν h6 h5, hs.2.2.2.2.2.2.2.2.1⟩
  · exact_mod_cast h2.trans (cellDens_cellSide_ge M)
  · have hLpos : (0 : ℝ) < cellSide M :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hM0 _) (cellDens_cellSide_ge M)
    exact Real.log_le_log hLpos (cellDens_cellSide_le_self h3 hM0)

/-! ### The smooth versions at one scale -/

/-- The Gaussian factor `σ/φ_M = σ (2π/M)^{n/2} ∏_s e^{M y_s²/2}`. -/
def cellDeriv_G (L : ℕ) (M : ℝ) (y : CellCoord L) : ℝ :=
  markProb M * (Real.sqrt (2 * Real.pi * M⁻¹) ^ Fintype.card (CellSlot L) *
    ∏ s, Real.exp (M / 2 * y s ^ 2))

/-- The smooth version `σ k_J(y_J) ρ(y₀ - c(y_J)) k_L(y_L)/φ_M(y)` of a branch density with root
factor `ρ`, §39.1.1. -/
def cellDeriv_F (L : ℕ) (M : ℝ) (cc : CellChoice L) (D₁ D₂ Db : ℝ) (ρ : ℝ → ℝ) :
    CellCoord L → ℝ :=
  cellDeriv_four L cc.E (cellDeriv_G L M)
    (cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁))
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)))
    ρ (cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)))

/-- The interior potentials `v⁰ + υ 1_{Z⁺} + ζ` with `|υ| ≤ a`, `|ζ_x| ≤ w_x`. -/
def cellDeriv_Z (L : ℕ) (v₀ : punctSet L → ℝ) (a : ℝ) (w : punctSet L → ℝ) :
    Set (punctSet L → ℝ) :=
  {z | ∃ υ : ℝ, ∃ ζ : punctSet L → ℝ, |υ| ≤ a ∧ (∀ x, |ζ x| ≤ w x) ∧
    z = density_rimProfile L v₀ υ + ζ}

theorem cellDeriv_G_eq (L : ℕ) {M : ℝ} (hM : 0 < M) (y : CellCoord L) :
    cellDeriv_G L M y = markProb M * (gaussDens M y)⁻¹ := by
  rw [cellDeriv_G, cellDeriv_inv_gauss hM]

theorem cellDeriv_G_smooth (L : ℕ) (M : ℝ) : ContDiff ℝ ∞ (cellDeriv_G L M) := by
  unfold cellDeriv_G
  refine contDiff_const.mul (contDiff_const.mul (contDiff_prod fun s _ => ?_))
  exact Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_apply ℝ
    (fun _ : CellSlot L => ℝ) s).pow 2))

theorem cellDeriv_G_nonneg (L : ℕ) (M : ℝ) (y : CellCoord L) : 0 ≤ cellDeriv_G L M y := by
  unfold cellDeriv_G
  have : 0 ≤ ∏ s, Real.exp (M / 2 * y s ^ 2) := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have : 0 ≤ markProb M := (Real.exp_pos _).le
  positivity

/-- `‖D^i (σ/φ_M)‖ ≤ (|S| n M (‖y‖ + 1))^i σ/φ_M` for `i ≤ n`. -/
theorem cellDeriv_G_deriv (L : ℕ) {M : ℝ} (hM : 1 ≤ M) (n : ℕ) (y : CellCoord L) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (cellDeriv_G L M) y‖ ≤
      ((Fintype.card (CellSlot L) : ℝ) * (n * (M * (‖y‖ + 1)))) ^ i * cellDeriv_G L M y := by
  intro i hi
  have hc : 0 ≤ markProb M * Real.sqrt (2 * Real.pi * M⁻¹) ^ Fintype.card (CellSlot L) := by
    have : 0 ≤ markProb M := (Real.exp_pos _).le
    positivity
  have hsm : ContDiff ℝ ∞ fun z : CellCoord L => ∏ s, Real.exp (M / 2 * z s ^ 2) :=
    contDiff_prod fun s _ => Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_apply ℝ
      (fun _ : CellSlot L => ℝ) s).pow 2))
  have e : cellDeriv_G L M = fun z => (markProb M * Real.sqrt (2 * Real.pi * M⁻¹) ^
      Fintype.card (CellSlot L)) * ∏ s, Real.exp (M / 2 * z s ^ 2) := by
    funext z; unfold cellDeriv_G; ring
  rw [e, cellDeriv_norm_const_mul (hsm.contDiffAt.of_le (by exact_mod_cast le_top)) hc]
  have := cellDeriv_gprod_deriv_le hM n y i hi
  calc _ ≤ (markProb M * Real.sqrt (2 * Real.pi * M⁻¹) ^ Fintype.card (CellSlot L)) *
        (((Fintype.card (CellSlot L) : ℝ) * (n * (M * (‖y‖ + 1)))) ^ i *
          ∏ s, Real.exp (M / 2 * y s ^ 2)) := mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

theorem cellDeriv_Z_closed (L : ℕ) (v₀ : punctSet L → ℝ) (a : ℝ) (w : punctSet L → ℝ) :
    IsClosed (cellDeriv_Z L v₀ a w) := by
  have hc : Continuous fun p : ℝ × (punctSet L → ℝ) => density_rimProfile L v₀ p.1 + p.2 := by
    refine Continuous.add (continuous_pi fun x => ?_) continuous_snd
    simp only [density_rimProfile]
    split_ifs
    · exact continuous_const.add continuous_fst
    · exact continuous_const.add continuous_const
  have hK : IsCompact (Set.Icc (-a) a ×ˢ Set.univ.pi fun x => Set.Icc (-w x) (w x)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have he : cellDeriv_Z L v₀ a w = (fun p : ℝ × (punctSet L → ℝ) =>
      density_rimProfile L v₀ p.1 + p.2) '' (Set.Icc (-a) a ×ˢ Set.univ.pi fun x =>
        Set.Icc (-w x) (w x)) := by
    ext z
    constructor
    · rintro ⟨υ, ζ, hυ, hζ, rfl⟩
      exact ⟨(υ, ζ), ⟨abs_le.1 hυ, fun x _ => abs_le.1 (hζ x)⟩, rfl⟩
    · rintro ⟨⟨υ, ζ⟩, ⟨hυ, hζ⟩, rfl⟩
      exact ⟨υ, ζ, abs_le.2 hυ, fun x => abs_le.2 (hζ x (Set.mem_univ x)), rfl⟩
  rw [he]
  exact (hK.image hc).isClosed

theorem cellDeriv_kJ_Z (L : ℕ) (v₀ : punctSet L → ℝ) (a : ℝ) {w : punctSet L → ℝ}
    (hw : ∀ x, 0 < w x) (z : punctSet L → ℝ) (hz : z ∉ cellDeriv_Z L v₀ a w) :
    cellDeriv_kJ L v₀ a w z = 0 :=
  cellDeriv_kJ_eq_zero L v₀ hw fun υ hυ ζ hζ he => hz ⟨υ, ζ, hυ, hζ, he⟩

section Fixed

variable {L : ℕ} {M : ℝ} {cc : CellChoice L} {D₁ D₂ Db : ℝ}

/-- `F` with root factor `ρ` is `σ k_J ρ k_L / φ_M`. -/
theorem cellDeriv_F_eq (hM : 0 < M) (ρ : ℝ → ℝ) (y : CellCoord L) :
    cellDeriv_F L M cc D₁ D₂ Db ρ y = markProb M *
      (cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁))
        (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) (density_cellJ L y) *
        ρ (y none - calRoot L (density_cellJ L y) cc.E) *
        cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)) (density_cellL L y)) /
          gaussDens M y := by
  rw [cellDeriv_F, cellDeriv_four, cellDeriv_G_eq L hM, cellDeriv_arg]
  ring

/-- The smooth versions agree almost everywhere with `σ f/φ_M` and `σ f_c/φ_M`. -/
theorem cellDeriv_F_ae (hL : 0 < L) (hM : 0 < M) (χ : ℝ → ℝ)
    (hε : 0 < shellResp L cc.v₀ cc.E)
    [IsProbabilityMeasure (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b)] :
    (∀ᵐ y, cellDeriv_F L M cc D₁ D₂ Db (density_rootDens (shellResp L cc.v₀ cc.E ^ 2)) y =
      markProb M * markedDens L D₁ D₂ Db cc y / gaussDens M y) ∧
    (∀ᵐ y, cellDeriv_F L M cc D₁ D₂ Db (density_rootConv (shellResp L cc.v₀ cc.E ^ 2)
        (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b)) y =
      markProb M * completedDens L χ M D₁ D₂ Db cc y / gaussDens M y) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set ε := shellResp L cc.v₀ cc.E
  set e := ε ^ 2 with he
  have he0 : 0 < e := pow_pos hε 2
  set ν := totalShiftLaw χ (shiftCut M) (totalCut M) cc.b
  set w := jitterWidth L ((L : ℝ) ^ (-D₂)) ε
  have hw : ∀ x, 0 < w x := fun x => cellDens_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x
  have ha : 0 < (L : ℝ) ^ (-D₁) := Real.rpow_pos_of_pos hLpos _
  have hh : 0 < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  set kJ := cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁)) w
  set kL := cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db))
  have hJm : Measurable kJ := (cellDeriv_kJ_smooth L cc.v₀ ha hw).continuous.measurable
  have hLm : Measurable kL := (cellDeriv_kL_smooth cc.fr hh).continuous.measurable
  have hJ0 : ∀ z, 0 ≤ kJ z := cellDeriv_kJ_nonneg L cc.v₀ _ hw
  have hL0 : ∀ z, 0 ≤ kL z := cellDeriv_kL_nonneg cc.fr hh
  obtain ⟨K, -, hK⟩ := cellDens_bumpF_sup
  have hmk := cellDens_cellMarked_eq L hL cc.fr cc.v₀ cc.E D₁ D₂ Db hε kJ kL hJm hLm
    (cellDeriv_interiorLaw_eq L hL cc.v₀ D₁ D₂ ε hε) (cellDeriv_layerLaw_eq cc.fr hh)
  have hmark : cellMarked L D₁ D₂ Db cc = volume.withDensity (fun y =>
      ENNReal.ofReal (density_densM L cc.E e kJ kL y)) := by
    unfold cellMarked
    rw [hmk]
    congr 1
    funext y
    unfold density_densM
    rw [ENNReal.ofReal_mul (mul_nonneg (hJ0 _) (cellDens_rootDens_nonneg he0 _)),
      ENNReal.ofReal_mul (hJ0 _), mul_assoc]
  have hcomp : cellCompleted L χ M D₁ D₂ Db cc = volume.withDensity (fun y =>
      ENNReal.ofReal (density_densC L cc.E e ν kJ kL y)) := by
    unfold cellCompleted
    rw [hmark]
    exact cellDens_completed_eq L cc.E e he0 hK ν hJm hLm hJ0
  have hdM : ∀ y, 0 ≤ density_densM L cc.E e kJ kL y := fun y =>
    mul_nonneg (mul_nonneg (hJ0 _) (cellDens_rootDens_nonneg he0 _)) (hL0 _)
  have hdC : ∀ y, 0 ≤ density_densC L cc.E e ν kJ kL y := fun y =>
    mul_nonneg (mul_nonneg (hJ0 _) (cellDens_rootConv_nonneg he0 _)) (hL0 _)
  have hmd : (fun y => markedDens L D₁ D₂ Db cc y) =ᵐ[volume] density_densM L cc.E e kJ kL := by
    have := cellDens_toReal_rnDeriv_ae volume (cellDens_densM_meas L cc.E e hJm hLm) hdM
    rw [← hmark] at this; exact this
  have hcd : (fun y => completedDens L χ M D₁ D₂ Db cc y) =ᵐ[volume]
      density_densC L cc.E e ν kJ kL := by
    have := cellDens_toReal_rnDeriv_ae volume (cellDens_densC_meas L cc.E e ν hJm hLm) hdC
    rw [← hcomp] at this; exact this
  refine ⟨?_, ?_⟩
  · filter_upwards [hmd] with y hy
    rw [cellDeriv_F_eq hM, hy]
    rfl
  · filter_upwards [hcd] with y hy
    rw [cellDeriv_F_eq hM, hy]
    rfl

end Fixed

/-- `∫ R_e(s - c) ds = 1`. -/
theorem cellDeriv_int_rootDens {e : ℝ} (he : 0 < e) (c : ℝ) :
    ∫ s, density_rootDens e (s - c) = 1 := by
  rw [integral_sub_right_eq_self (fun s => density_rootDens e s) c]
  have : density_rootDens e = fun s => bumpF (s / e) / e := rfl
  rw [this, integral_div, Measure.integral_comp_div, bumpF_spec.1, smul_eq_mul, abs_of_pos he,
    mul_one, div_self he.ne']

theorem cellDeriv_rootDens_integrable {e : ℝ} (he : 0 < e) : Integrable (density_rootDens e) :=
  (cellDeriv_rootDens_smooth e).continuous.integrable_of_hasCompactSupport
    (cellDeriv_rootDens_compact he)

/-- `(u, d) ↦ R_e(u - d)` is integrable for Lebesgue measure times a probability law. -/
theorem cellDeriv_conv_integrable {e : ℝ} (he : 0 < e) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun p : ℝ × ℝ => density_rootDens e (p.1 - p.2)) (volume.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => density_rootDens e (p.1 - p.2))
      (volume.prod ν) :=
    ((cellDens_rootDens_cont e).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun d =>
    (cellDeriv_rootDens_integrable he).comp_sub_right d, ?_⟩
  have : (fun d => ∫ u, ‖density_rootDens e (u - d)‖) = fun _ => 1 := by
    funext d
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (cellDens_rootDens_nonneg he _)]
    exact cellDeriv_int_rootDens he d
  rw [this]
  exact integrable_const _

/-- `∫ (R_e * ν)(s - c) ds = 1`. -/
theorem cellDeriv_int_rootConv {e : ℝ} (he : 0 < e) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c : ℝ) : ∫ s, density_rootConv e ν (s - c) = 1 := by
  rw [integral_sub_right_eq_self (fun s => density_rootConv e ν s) c]
  unfold density_rootConv
  rw [integral_integral_swap (f := fun u d => density_rootDens e (u - d))
    (cellDeriv_conv_integrable he ν)]
  simp_rw [cellDeriv_int_rootDens he]
  simp

theorem cellDeriv_rootConv_integrable {e : ℝ} (he : 0 < e) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (c : ℝ) : Integrable (fun s => density_rootConv e ν (s - c)) := by
  have := (cellDeriv_conv_integrable he ν).integral_prod_left
  exact this.comp_sub_right c

section Fixed2

variable {L : ℕ} {M : ℝ} {cc : CellChoice L} {D₁ D₂ Db : ℝ}

theorem cellDeriv_cellJ_update (y : CellCoord L) (s : ℝ) :
    density_cellJ L (Function.update y none s) = density_cellJ L y := by
  funext x; simp [density_cellJ]

theorem cellDeriv_cellL_update (y : CellCoord L) (s : ℝ) :
    density_cellL L (Function.update y none s) = density_cellL L y := by
  funext x; simp [density_cellL]

/-- The root marginals of the two smooth versions agree: (39.1.1). -/
theorem cellDeriv_F_marginal (hM : 0 < M) {e : ℝ} (he : 0 < e) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (y : CellCoord L) :
    ∫ s, (cellDeriv_F L M cc D₁ D₂ Db (density_rootDens e) (Function.update y none s) -
      cellDeriv_F L M cc D₁ D₂ Db (density_rootConv e ν) (Function.update y none s)) *
        gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0 := by
  set φ := gaussianPDFReal 0 (Real.toNNReal M⁻¹)
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by simp [hM]
  have hφ : ∀ s, 0 < φ s := fun s => gaussianPDFReal_pos _ _ _ hv
  set P := ∏ a : punctSet L ⊕ LayerIdx (80 * L - 12), φ (y (some a))
  have hP : 0 < P := Finset.prod_pos fun a _ => hφ _
  have hg : ∀ s, gaussDens M (Function.update y none s) = φ s * P := by
    intro s
    unfold gaussDens
    rw [Fintype.prod_option]
    simp [Function.update, P, φ]
  set kJ := cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁))
    (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) (density_cellJ L y)
  set kL := cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)) (density_cellL L y)
  set c := calRoot L (density_cellJ L y) cc.E
  have key : ∀ s, (cellDeriv_F L M cc D₁ D₂ Db (density_rootDens e) (Function.update y none s) -
      cellDeriv_F L M cc D₁ D₂ Db (density_rootConv e ν) (Function.update y none s)) * φ s =
      markProb M * kJ * kL / P * (density_rootDens e (s - c) - density_rootConv e ν (s - c)) := by
    intro s
    rw [cellDeriv_F_eq hM, cellDeriv_F_eq hM, cellDeriv_cellJ_update, cellDeriv_cellL_update, hg]
    simp only [Function.update_self]
    have := (hφ s).ne'
    field_simp
    ring
  simp_rw [key]
  rw [integral_const_mul, integral_sub ((cellDeriv_rootDens_integrable he).comp_sub_right c)
    (cellDeriv_rootConv_integrable he ν c), cellDeriv_int_rootDens he, cellDeriv_int_rootConv he,
    sub_self, mul_zero]

theorem cellDeriv_G_pos (hM : 0 < M) (y : CellCoord L) : 0 < cellDeriv_G L M y := by
  unfold cellDeriv_G
  have : 0 < ∏ s, Real.exp (M / 2 * y s ^ 2) := Finset.prod_pos fun _ _ => Real.exp_pos _
  have : 0 < Real.sqrt (2 * Real.pi * M⁻¹) := Real.sqrt_pos.2 (by positivity)
  have : 0 < markProb M := Real.exp_pos _
  positivity

/-- Moving the root coordinate changes `σ/φ_M` by `e^{M (y₀² - r²)/2}`. -/
theorem cellDeriv_G_update (y : CellCoord L) (r : ℝ) :
    cellDeriv_G L M y = cellDeriv_G L M (Function.update y none r) *
      Real.exp (M / 2 * (y none ^ 2 - r ^ 2)) := by
  unfold cellDeriv_G
  rw [Fintype.prod_option, Fintype.prod_option]
  simp only [Function.update_self]
  have e1 : ∀ a, Function.update y none r (some a) = y (some a) := fun a => by simp
  simp_rw [e1]
  have : Real.exp (M / 2 * y none ^ 2) =
      Real.exp (M / 2 * r ^ 2) * Real.exp (M / 2 * (y none ^ 2 - r ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

/-- Where a smooth version is nonzero, the point lies in the support box of §39.1.1. -/
theorem cellDeriv_F_mem (hL : 0 < L) (hε : 0 < shellResp L cc.v₀ cc.E)
    (hbr : ∀ υ ζ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) →
      |calRoot L (branchPot L cc.v₀ υ ζ) cc.E - calRoot L cc.v₀ cc.E| ≤
        2 * shellResp L cc.v₀ cc.E)
    {ρ : ℝ → ℝ} {e dstar : ℝ} (hρ : ∀ u, ρ u ≠ 0 → |u| ≤ e + dstar) {y : CellCoord L}
    (hy : cellDeriv_F L M cc D₁ D₂ Db ρ y ≠ 0) :
    y ∈ density_plusBox L cc.v₀ cc.E ((L : ℝ) ^ (-D₁))
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) dstar e ((L : ℝ) ^ (-Db)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hw : ∀ x, 0 < jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x := fun x =>
    cellDens_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x
  have hh : 0 < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  simp only [cellDeriv_F, cellDeriv_four, mul_ne_zero_iff] at hy
  obtain ⟨⟨⟨-, hJ⟩, hρy⟩, hLy⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · by_contra hz
    refine hJ (cellDeriv_kJ_Z L cc.v₀ _ hw _ fun hZ => hz ?_)
    obtain ⟨υ, ζ, hυ, hζ, he⟩ := hZ
    refine ⟨fun x => ?_, ?_⟩
    · rw [he]
      simp only [Pi.add_apply, density_rimProfile]
      have h1 : |(if (x : Plane) ∈ rimPlus L then υ else 0)| ≤ (L : ℝ) ^ (-D₁) := by
        split_ifs
        · exact hυ
        · simpa using (Real.rpow_pos_of_pos hLpos (-D₁)).le
      calc |cc.v₀ x + (if (x : Plane) ∈ rimPlus L then υ else 0) + ζ x - cc.v₀ x|
          = |(if (x : Plane) ∈ rimPlus L then υ else 0) + ζ x| := by ring_nf
        _ ≤ |(if (x : Plane) ∈ rimPlus L then υ else 0)| + |ζ x| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 (hζ x)
    · rw [he]; exact hbr υ ζ hυ hζ
  · by_contra hz
    exact hLy (cellDeriv_kL_eq_zero cc.fr hh hz)
  · exact hρ _ hρy

end Fixed2

/-- A continuous inequality that holds almost everywhere for a measure charging open sets
holds everywhere. -/
theorem cellDeriv_le_of_ae {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ᵐ x ∂μ, f x ≤ g x) (x : X) : f x ≤ g x := by
  by_contra hx
  have hU : IsOpen {x | g x < f x} := isOpen_lt hg hf
  have hpos := hU.measure_pos μ ⟨x, lt_of_not_ge hx⟩
  have h0 : μ {x | g x < f x} = 0 := by
    rw [ae_iff] at h; simpa [not_le] using h
  exact hpos.ne' h0

/-! ### Derivative bounds at one scale -/

section Fixed3

variable {L : ℕ} {M : ℝ} {cc : CellChoice L} {D₁ D₂ Db : ℝ}

/-- The base of the derivative bounds at one scale. -/
def cellDeriv_Qs (L : ℕ) (M : ℝ) (N : ℕ) (B e wmin h : ℝ) : ℝ :=
  max (max ((Fintype.card (CellSlot L) : ℝ) * (N * (M * 2)))
    ((Fintype.card (punctSet L) : ℝ) * (B * 1 / wmin)))
    (max (B / e) (max ((Fintype.card (LayerIdx (80 * L - 12)) : ℝ) *
      (B * Fintype.card (LayerIdx (80 * L - 12)) / h)) 1))

/-- At a point `y` with interior coordinates in `Z`, the four factors satisfy bounds with base
`Q(y)` and the product bound follows; `Q(y) = Q_s` when `‖y‖ ≤ 1`. -/
theorem cellDeriv_F_le_core (hL : 0 < L) (hM1 : 1 ≤ M) (hε : 0 < shellResp L cc.v₀ cc.E)
    {t : ℝ} (ht : 1 ≤ t)
    (hbr : ∀ υ ζ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) →
      IsUnit (cellMat L (branchPot L cc.v₀ υ ζ) cc.E).det ∧
      resOpLe (cellMat L (branchPot L cc.v₀ υ ζ) cc.E)⁻¹ t)
    {ρ : ℝ → ℝ} (hρs : ContDiff ℝ ∞ ρ) {N : ℕ} (hN : 1 ≤ N) {B K θ e : ℝ} (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hbump : ∀ k ≤ N, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (he : 0 < e) {bρ : CellCoord L → ℝ} (hρ : ∀ y : CellCoord L, ∀ i ≤ N,
      |iteratedDeriv i ρ (cellDeriv_arg L cc.E y)| ≤ (B / e) ^ i * bρ y)
    {wmin : ℝ} (hwmin : 0 < wmin)
    (hwle : ∀ x, wmin ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x)
    (y : CellCoord L) (hZ : density_cellJ L y ∈ cellDeriv_Z L cc.v₀ ((L : ℝ) ^ (-D₁))
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E))) :
    ∀ k ≤ N, ‖iteratedFDeriv ℝ k (cellDeriv_F L M cc D₁ D₂ Db ρ) y‖ ≤
      (4 * (8 * N ^ 2 * t ^ 2 * max (cellDeriv_Qs L M N B e wmin ((L : ℝ) ^ (-Db)))
        ((Fintype.card (CellSlot L) : ℝ) * (N * (M * (‖y‖ + 1)))))) ^ k *
      (cellDeriv_G L M y *
        ((∏ x, K / jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) ^ θ *
          cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁))
            (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) (density_cellJ L y) ^
              (1 - θ)) * bρ y *
        ((∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db)) ^ θ *
          cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)) (density_cellL L y) ^ (1 - θ))) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set w := jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) with hwdef
  have hw : ∀ x, 0 < w x := fun x => cellDens_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x
  have ha : 0 < (L : ℝ) ^ (-D₁) := Real.rpow_pos_of_pos hLpos _
  have hh : 0 < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  obtain ⟨υ, ζ, hυ, hζ, hJy⟩ := hZ
  obtain ⟨hU, hinv⟩ := hbr υ ζ hυ hζ
  have hyU : y ∈ cellDeriv_U L cc.E := by
    change IsUnit (cellMat L (density_cellJ L y) cc.E).det
    rw [hJy]; exact hU
  have hinv' : resOpLe (cellMat L (density_cellJ L y) cc.E)⁻¹ t := by rw [hJy]; exact hinv
  set Q := max (cellDeriv_Qs L M N B e wmin ((L : ℝ) ^ (-Db)))
    ((Fintype.card (CellSlot L) : ℝ) * (N * (M * (‖y‖ + 1))))
  have hQ1 : 1 ≤ Q := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_left _ _)))
  have hQ0 : 0 ≤ Q := by linarith
  have hQG : (Fintype.card (CellSlot L) : ℝ) * (N * (M * (‖y‖ + 1))) ≤ Q := le_max_right _ _
  have hQJ : (Fintype.card (punctSet L) : ℝ) * (B * 1 / wmin) ≤ Q :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hQρ : B / e ≤ Q := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hQL : (Fintype.card (LayerIdx (80 * L - 12)) : ℝ) *
      (B * Fintype.card (LayerIdx (80 * L - 12)) / (L : ℝ) ^ (-Db)) ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_left _ _)))
  have hpw : ∀ {x : ℝ} (i : ℕ), 0 ≤ x → x ≤ Q → x ^ i ≤ Q ^ i := fun i h0 h1 =>
    pow_le_pow_left₀ h0 h1 i
  have hbρ0 : 0 ≤ bρ y := by
    have := hρ y 0 (Nat.zero_le _); rw [pow_zero, one_mul] at this
    exact (abs_nonneg _).trans this
  refine cellDeriv_four_le (cellDeriv_G_smooth L M) (cellDeriv_kJ_smooth L cc.v₀ ha hw)
    hρs (cellDeriv_kL_smooth cc.fr hh) hyU ht hinv' hN hQ1 ?_ ?_ ?_ ?_
  · intro i hi
    refine (cellDeriv_G_deriv L hM1 N y i hi).trans ?_
    exact mul_le_mul_of_nonneg_right (hpw i (by positivity) hQG) (cellDeriv_G_nonneg L M y)
  · intro i hi
    refine (cellDeriv_kJ_rel L cc.v₀ ha hw hwmin hwle hB hK hθ0 hθ1 hbump _ i hi).trans ?_
    have h0 : 0 ≤ (∏ x, K / w x) ^ θ *
        cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁)) w (density_cellJ L y) ^ (1 - θ) := by
      have : 0 ≤ ∏ x, K / w x := Finset.prod_nonneg fun x _ => div_nonneg hK (hw x).le
      have := cellDeriv_kJ_nonneg L cc.v₀ ((L : ℝ) ^ (-D₁)) hw (density_cellJ L y)
      positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpw i (by positivity) hQJ) h0
  · intro i hi
    refine (hρ y i hi).trans ?_
    have : 0 ≤ B / e := div_nonneg hB he.le
    exact mul_le_mul_of_nonneg_right (hpw i this hQρ) hbρ0
  · intro i hi
    refine (cellDeriv_kL_rel cc.fr hh hB hK hθ0 hθ1 hbump _ i hi).trans ?_
    have h0 : 0 ≤ (∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db)) ^ θ *
        cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)) (density_cellL L y) ^ (1 - θ) := by
      have : 0 ≤ ∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db) :=
        Finset.prod_nonneg fun _ _ => div_nonneg hK hh.le
      have := cellDeriv_kL_nonneg cc.fr hh (density_cellL L y)
      positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpw i (by positivity) hQL) h0

end Fixed3

section Fixed4

variable {L : ℕ} {M : ℝ} {cc : CellChoice L} {D₁ D₂ Db : ℝ}

theorem cellDeriv_Qs_one (L : ℕ) (M : ℝ) (N : ℕ) (B e wmin h : ℝ) :
    1 ≤ cellDeriv_Qs L M N B e wmin h :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The base `4 (8 N² t² Q)` is at most its value at `Q_s` when `‖y‖ ≤ 1`, raised to `N`. -/
theorem cellDeriv_base_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 1 ≤ t) {M : ℝ} (hM : 0 ≤ M)
    {B e wmin h : ℝ} {y : CellCoord L} (hy : ‖y‖ ≤ 1) {k : ℕ} (hk : k ≤ N) :
    (4 * (8 * N ^ 2 * t ^ 2 * max (cellDeriv_Qs L M N B e wmin h)
        ((Fintype.card (CellSlot L) : ℝ) * (N * (M * (‖y‖ + 1)))))) ^ k ≤
      (4 * (8 * N ^ 2 * t ^ 2 * cellDeriv_Qs L M N B e wmin h)) ^ N := by
  have hQ : max (cellDeriv_Qs L M N B e wmin h)
      ((Fintype.card (CellSlot L) : ℝ) * (N * (M * (‖y‖ + 1)))) =
        cellDeriv_Qs L M N B e wmin h := by
    refine max_eq_left ((?_ : _ ≤ (Fintype.card (CellSlot L) : ℝ) * (N * (M * 2))).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
    gcongr; linarith
  rw [hQ]
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 ≤ 4 * (8 * (N : ℝ) ^ 2 * t ^ 2 * cellDeriv_Qs L M N B e wmin h) := by
    have := cellDeriv_Qs_one L M N B e wmin h
    have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hn1
    have : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht
    have : (1 : ℝ) ≤ (N : ℝ) ^ 2 * t ^ 2 := by nlinarith
    nlinarith
  exact pow_le_pow_right₀ h1 hk

/-- The relative bound `‖D^k F‖ ≤ X F^{1-θ}` at one scale for a nonnegative root factor with
relative derivative bounds. -/
theorem cellDeriv_F_rel (hL : 0 < L) (hM1 : 1 ≤ M) (hε : 0 < shellResp L cc.v₀ cc.E)
    {t : ℝ} (ht : 1 ≤ t)
    (hbr : ∀ υ ζ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) →
      IsUnit (cellMat L (branchPot L cc.v₀ υ ζ) cc.E).det ∧
      resOpLe (cellMat L (branchPot L cc.v₀ υ ζ) cc.E)⁻¹ t ∧
      |calRoot L (branchPot L cc.v₀ υ ζ) cc.E - calRoot L cc.v₀ cc.E| ≤
        2 * shellResp L cc.v₀ cc.E)
    {ρ : ℝ → ℝ} (hρs : ContDiff ℝ ∞ ρ) (hρ0 : ∀ u, 0 ≤ ρ u) {e dstar : ℝ} (he : 0 < e)
    (hρz : ∀ u, ρ u ≠ 0 → |u| ≤ e + dstar) {N : ℕ} (hN : 1 ≤ N) {B K θ : ℝ} (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hbump : ∀ k ≤ N, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    (hρrel : ∀ u, ∀ i ≤ N, |iteratedDeriv i ρ u| ≤ (B / e) ^ i * ((K / e) ^ θ * ρ u ^ (1 - θ)))
    {wmin : ℝ} (hwmin : 0 < wmin)
    (hwle : ∀ x, wmin ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x)
    (hbox : ∀ y ∈ density_plusBox L cc.v₀ cc.E ((L : ℝ) ^ (-D₁))
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) dstar e ((L : ℝ) ^ (-Db)),
      ‖y‖ ≤ 1 ∧ cellDeriv_G L M y ≤ 1) :
    ∀ k ≤ N, ∀ y, ‖iteratedFDeriv ℝ k (cellDeriv_F L M cc D₁ D₂ Db ρ) y‖ ≤
      (4 * (8 * N ^ 2 * t ^ 2 * cellDeriv_Qs L M N B e wmin ((L : ℝ) ^ (-Db)))) ^ N *
        ((∏ x, K / jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) ^ θ *
          (K / e) ^ θ * (∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db)) ^ θ) *
        cellDeriv_F L M cc D₁ D₂ Db ρ y ^ (1 - θ) := by
  intro k hk y
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hM0 : 0 < M := by linarith
  set w := jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) with hwdef
  have hw : ∀ x, 0 < w x := fun x => cellDens_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x
  have hh : 0 < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  set F := cellDeriv_F L M cc D₁ D₂ Db ρ
  set X := (4 * (8 * N ^ 2 * t ^ 2 * cellDeriv_Qs L M N B e wmin ((L : ℝ) ^ (-Db)))) ^ N
  set AJ := (∏ x, K / w x) ^ θ
  set Aρ := (K / e) ^ θ
  set AL := (∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db)) ^ θ
  have hAJ : 0 ≤ AJ := Real.rpow_nonneg (Finset.prod_nonneg fun x _ => div_nonneg hK (hw x).le) _
  have hAρ : 0 ≤ Aρ := Real.rpow_nonneg (div_nonneg hK he.le) _
  have hAL : 0 ≤ AL := Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg hK hh.le) _
  have hX0 : 0 ≤ X := by
    have := cellDeriv_Qs_one L M N B e wmin ((L : ℝ) ^ (-Db)); positivity
  have hF0 : 0 ≤ F y := by
    simp only [F, cellDeriv_F, cellDeriv_four]
    have := cellDeriv_G_nonneg L M y
    have := cellDeriv_kJ_nonneg L cc.v₀ ((L : ℝ) ^ (-D₁)) hw (density_cellJ L y)
    have := hρ0 (cellDeriv_arg L cc.E y)
    have := cellDeriv_kL_nonneg cc.fr hh (density_cellL L y)
    positivity
  have hRHS : 0 ≤ X * (AJ * Aρ * AL) * F y ^ (1 - θ) := by
    have := Real.rpow_nonneg hF0 (1 - θ); positivity
  by_cases hZ : density_cellJ L y ∈ cellDeriv_Z L cc.v₀ ((L : ℝ) ^ (-D₁)) w
  swap
  · simp only [F, cellDeriv_F]
    rw [cellDeriv_four_deriv_zero (cellDeriv_Z_closed L cc.v₀ _ w)
      (cellDeriv_kJ_Z L cc.v₀ _ hw) hZ k, norm_zero]
    exact hRHS
  have hcore := cellDeriv_F_le_core (D₁ := D₁) (Db := Db) hL hM1 hε ht
    (fun υ ζ h1 h2 => ⟨(hbr υ ζ h1 h2).1, (hbr υ ζ h1 h2).2.1⟩) hρs hN hB hK hθ0 hθ1 hbump he
    (bρ := fun y => (K / e) ^ θ * ρ (cellDeriv_arg L cc.E y) ^ (1 - θ))
    (fun y i hi => hρrel _ i hi) hwmin hwle y hZ k hk
  refine hcore.trans ?_
  set Gv := cellDeriv_G L M y
  set kJv := cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁)) w (density_cellJ L y)
  set ρv := ρ (cellDeriv_arg L cc.E y)
  set kLv := cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)) (density_cellL L y)
  have hG0 : 0 ≤ Gv := cellDeriv_G_nonneg L M y
  have hJ0 : 0 ≤ kJv := cellDeriv_kJ_nonneg L cc.v₀ _ hw _
  have hρv : 0 ≤ ρv := hρ0 _
  have hL0 : 0 ≤ kLv := cellDeriv_kL_nonneg cc.fr hh _
  have hFy : F y = Gv * kJv * ρv * kLv := rfl
  have hprod : Gv * (AJ * kJv ^ (1 - θ)) * ((K / e) ^ θ * ρv ^ (1 - θ)) * (AL * kLv ^ (1 - θ)) =
      AJ * Aρ * AL * Gv * (kJv * ρv * kLv) ^ (1 - θ) := by
    rw [Real.mul_rpow (mul_nonneg hJ0 hρv) hL0, Real.mul_rpow hJ0 hρv]; ring
  rw [hprod]
  by_cases hFz : F y = 0
  · have : kJv * ρv * kLv = 0 := by
      have hGp := cellDeriv_G_pos hM0 y
      rw [hFy, mul_assoc, mul_assoc] at hFz
      rcases mul_eq_zero.1 hFz with h | h
      · exact absurd h hGp.ne'
      · rw [mul_assoc]; exact h
    rw [this, Real.zero_rpow (by linarith), mul_zero, mul_zero]
    exact hRHS
  · have hmem := cellDeriv_F_mem (D₁ := D₁) (D₂ := D₂) (Db := Db) hL hε
      (fun υ ζ h1 h2 => (hbr υ ζ h1 h2).2.2) hρz hFz
    obtain ⟨hyn, hG1⟩ := hbox y hmem
    have hbase := cellDeriv_base_le (L := L) hN ht hM0.le (B := B) (e := e) (wmin := wmin)
      (h := (L : ℝ) ^ (-Db)) hyn hk
    have hGr : Gv ≤ Gv ^ (1 - θ) := Real.self_le_rpow_of_le_one hG0 hG1 (by linarith)
    have hFr : F y ^ (1 - θ) = Gv ^ (1 - θ) * (kJv * ρv * kLv) ^ (1 - θ) := by
      rw [hFy, show Gv * kJv * ρv * kLv = Gv * (kJv * ρv * kLv) by ring,
        Real.mul_rpow hG0 (by positivity)]
    rw [hFr]
    have hp : 0 ≤ (kJv * ρv * kLv) ^ (1 - θ) := Real.rpow_nonneg (by positivity) _
    have hb0 : 0 ≤ AJ * Aρ * AL * Gv * (kJv * ρv * kLv) ^ (1 - θ) := by positivity
    calc _ ≤ X * (AJ * Aρ * AL * Gv * (kJv * ρv * kLv) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_right hbase hb0
      _ ≤ X * (AJ * Aρ * AL * Gv ^ (1 - θ) * (kJv * ρv * kLv) ^ (1 - θ)) := by gcongr
      _ = _ := by ring

end Fixed4

section Fixed5

variable {L : ℕ} {M : ℝ} {cc : CellChoice L} {D₁ D₂ Db : ℝ}

/-- The product `σ/φ_M · k_J · k_L` at `y` is controlled by the marked smooth version at the
point with root coordinate moved to `c(y_J) + e s₀`, where `F_*(s₀) > 0`. -/
theorem cellDeriv_lower (hM : 0 ≤ M) (hL : 0 < L) (hε : 0 < shellResp L cc.v₀ cc.E) {e : ℝ}
    (he : 0 < e) {s₀ : ℝ} (hs₀ : 0 < bumpF s₀)
    (y : CellCoord L) :
    cellDeriv_G L M y * cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁))
        (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) (density_cellJ L y) *
      cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)) (density_cellL L y) ≤
    Real.exp (M / 2 * y none ^ 2) * (e / bumpF s₀) *
      cellDeriv_F L M cc D₁ D₂ Db (density_rootDens e) (Function.update y none
        (calRoot L (density_cellJ L y) cc.E + e * s₀)) := by
  set r := calRoot L (density_cellJ L y) cc.E + e * s₀
  set y' := Function.update y none r
  set kJv := cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁))
    (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) (density_cellJ L y)
  set kLv := cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)) (density_cellL L y)
  have hF : cellDeriv_F L M cc D₁ D₂ Db (density_rootDens e) y' =
      cellDeriv_G L M y' * kJv * (bumpF s₀ / e) * kLv := by
    simp only [cellDeriv_F, cellDeriv_four, cellDeriv_arg, y', cellDeriv_cellJ_update,
      cellDeriv_cellL_update, Function.update_self, kJv, kLv, r]
    congr 2
    rw [density_rootDens, add_sub_cancel_left, mul_div_cancel_left₀ _ he.ne']
  have hG := cellDeriv_G_update (L := L) (M := M) y r
  have hG' : cellDeriv_G L M y ≤ cellDeriv_G L M y' * Real.exp (M / 2 * y none ^ 2) := by
    rw [hG]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (cellDeriv_G_nonneg L M _)
    have : 0 ≤ M / 2 * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
    nlinarith
  rw [hF]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hJ0 : 0 ≤ kJv := cellDeriv_kJ_nonneg L cc.v₀ _
    (fun x => cellDens_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x) _
  have hL0 : 0 ≤ kLv := cellDeriv_kL_nonneg cc.fr (Real.rpow_pos_of_pos hLpos _) _
  calc cellDeriv_G L M y * kJv * kLv
      ≤ (cellDeriv_G L M y' * Real.exp (M / 2 * y none ^ 2)) * kJv * kLv := by gcongr
    _ = _ := by field_simp

end Fixed5

section Fixed6

variable {L : ℕ} {M : ℝ} {cc : CellChoice L} {D₁ D₂ Db : ℝ}

/-- `R_e - R_e * ν` vanishes with all derivatives where `|u| > e + d_*`. -/
theorem cellDeriv_rootDiff_zero {e : ℝ} (he : 0 < e) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {dstar : ℝ} (hd : 0 ≤ dstar) (hsupp : ν {d | dstar < |d|} = 0) {u : ℝ}
    (hu : e + dstar < |u|) (i : ℕ) :
    iteratedDeriv i (density_rootDens e - density_rootConv e ν) u = 0 := by
  have hev : (density_rootDens e - density_rootConv e ν) =ᶠ[nhds u] 0 := by
    have hopen : IsOpen {v : ℝ | e + dstar < |v|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hu] with v hv
    simp only [Pi.sub_apply, Pi.zero_apply]
    have hv' : e + dstar < |v| := hv
    rw [cellDens_rootDens_zero he (by linarith), cellDens_rootConv_zero he hsupp hv', sub_zero]
  rw [(hev.iteratedDeriv i).eq_of_nhds, iteratedDeriv_const_zero]

/-- The difference bound `‖D^k(F - F_c)‖` at one scale. -/
theorem cellDeriv_F_diff (hL : 0 < L) (hM1 : 1 ≤ M) (hε : 0 < shellResp L cc.v₀ cc.E)
    {t : ℝ} (ht : 1 ≤ t)
    (hbr : ∀ υ ζ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) →
      IsUnit (cellMat L (branchPot L cc.v₀ υ ζ) cc.E).det ∧
      resOpLe (cellMat L (branchPot L cc.v₀ υ ζ) cc.E)⁻¹ t ∧
      |calRoot L (branchPot L cc.v₀ υ ζ) cc.E - calRoot L cc.v₀ cc.E| ≤
        2 * shellResp L cc.v₀ cc.E)
    {e : ℝ} (he : 0 < e) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map Neg.neg = ν)
    {dstar m2 : ℝ} (hd : 0 ≤ dstar) (hsupp : ν {d | dstar < |d|} = 0)
    (hmom : ∫ d, d ^ 2 ∂ν ≤ m2) {N : ℕ} (hN : 1 ≤ N) {B K θ : ℝ} (hB : 0 ≤ B)
    (hKb : ∀ y, bumpF y ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hbump : ∀ k ≤ N + 2, ∀ s, |iteratedDeriv k bumpF s| ≤ B ^ k * K ^ θ * bumpF s ^ (1 - θ))
    {wmin : ℝ} (hwmin : 0 < wmin)
    (hwle : ∀ x, wmin ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x)
    {Ey Fsup s₀ : ℝ} (hEy : 0 ≤ Ey) (hs₀ : 0 < bumpF s₀)
    (hFs : ∀ y, cellDeriv_F L M cc D₁ D₂ Db (density_rootDens e) y ≤ Fsup)
    (hbox : ∀ y ∈ density_plusBox L cc.v₀ cc.E ((L : ℝ) ^ (-D₁))
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) dstar e ((L : ℝ) ^ (-Db)),
      ‖y‖ ≤ 1 ∧ cellDeriv_G L M y ≤ 1 ∧ Real.exp (M / 2 * y none ^ 2) ≤ Ey) :
    ∀ k ≤ N, ∀ y, ‖iteratedFDeriv ℝ k (cellDeriv_F L M cc D₁ D₂ Db (density_rootDens e) -
        cellDeriv_F L M cc D₁ D₂ Db (density_rootConv e ν)) y‖ ≤
      (4 * (8 * N ^ 2 * t ^ 2 * cellDeriv_Qs L M N B e wmin ((L : ℝ) ^ (-Db)))) ^ N *
        ((∏ x, K / jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) ^ θ *
          (∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db)) ^ θ) *
        ((B / e) ^ 2 * (K / e) * m2 / 2) * (Ey * (e / bumpF s₀) * Fsup) ^ (1 - θ) := by
  intro k hk y
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hM0 : 0 < M := by linarith
  have hK : 0 ≤ K := (bumpF_spec.2.1 0).trans (hKb 0)
  set w := jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) with hwdef
  have hw : ∀ x, 0 < w x := fun x => cellDens_jitterWidth_pos L (Real.rpow_pos_of_pos hLpos _) hε x
  have hh : 0 < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  set ρ := density_rootDens e - density_rootConv e ν with hρdef
  have hdiff : cellDeriv_F L M cc D₁ D₂ Db (density_rootDens e) -
      cellDeriv_F L M cc D₁ D₂ Db (density_rootConv e ν) = cellDeriv_F L M cc D₁ D₂ Db ρ := by
    funext z; simp only [Pi.sub_apply, cellDeriv_F, cellDeriv_four, ρ]; ring
  rw [hdiff]
  have hρs : ContDiff ℝ ∞ ρ :=
    (cellDeriv_rootDens_smooth e).sub (cellDeriv_rootConv_smooth ν he).1
  set Dd := (B / e) ^ 2 * (K / e) * m2 / 2
  have hm0 : 0 ≤ m2 := (integral_nonneg fun d => sq_nonneg d).trans hmom
  have hDd : 0 ≤ Dd := by have := div_nonneg hK he.le; have := div_nonneg hB he.le; positivity
  set X := (4 * (8 * N ^ 2 * t ^ 2 * cellDeriv_Qs L M N B e wmin ((L : ℝ) ^ (-Db)))) ^ N
  set AJ := (∏ x, K / w x) ^ θ
  set AL := (∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db)) ^ θ
  have hAJ : 0 ≤ AJ := Real.rpow_nonneg (Finset.prod_nonneg fun x _ => div_nonneg hK (hw x).le) _
  have hAL : 0 ≤ AL := Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg hK hh.le) _
  have hX0 : 0 ≤ X := by
    have := cellDeriv_Qs_one L M N B e wmin ((L : ℝ) ^ (-Db)); positivity
  have hFs0 : 0 ≤ Fsup := by
    refine le_trans ?_ (hFs y)
    simp only [cellDeriv_F, cellDeriv_four]
    have := cellDeriv_G_nonneg L M y
    have := cellDeriv_kJ_nonneg L cc.v₀ ((L : ℝ) ^ (-D₁)) hw (density_cellJ L y)
    have := cellDens_rootDens_nonneg he (cellDeriv_arg L cc.E y)
    have := cellDeriv_kL_nonneg cc.fr hh (density_cellL L y)
    positivity
  have hbase0 : 0 ≤ Ey * (e / bumpF s₀) * Fsup := by
    have := div_nonneg he.le hs₀.le; positivity
  have hRHS : 0 ≤ X * (AJ * AL) * Dd * (Ey * (e / bumpF s₀) * Fsup) ^ (1 - θ) := by
    have := Real.rpow_nonneg hbase0 (1 - θ); positivity
  by_cases hZ : density_cellJ L y ∈ cellDeriv_Z L cc.v₀ ((L : ℝ) ^ (-D₁)) w
  swap
  · simp only [cellDeriv_F]
    rw [cellDeriv_four_deriv_zero (cellDeriv_Z_closed L cc.v₀ _ w)
      (cellDeriv_kJ_Z L cc.v₀ _ hw) hZ k, norm_zero]
    exact hRHS
  set bρ : CellCoord L → ℝ := fun z => if |cellDeriv_arg L cc.E z| ≤ e + dstar then Dd else 0
  have hρ : ∀ z : CellCoord L, ∀ i ≤ N,
      |iteratedDeriv i ρ (cellDeriv_arg L cc.E z)| ≤ (B / e) ^ i * bρ z := by
    intro z i hi
    by_cases ha : |cellDeriv_arg L cc.E z| ≤ e + dstar
    · simp only [bρ, ite_eq_left ha]
      have := cellDeriv_rootDiff_abs he hB hKb hθ1.le (n := N) hbump ν hsymm hsupp hmom
        (cellDeriv_arg L cc.E z) i hi
      refine this.trans (le_of_eq ?_)
      simp only [Dd, pow_add]; ring
    · simp only [bρ, ite_eq_right ha, mul_zero]
      rw [cellDeriv_rootDiff_zero he ν hd hsupp (not_le.1 ha) i, abs_zero]
  have hcore := cellDeriv_F_le_core (D₁ := D₁) (Db := Db) hL hM1 hε ht
    (fun υ ζ h1 h2 => ⟨(hbr υ ζ h1 h2).1, (hbr υ ζ h1 h2).2.1⟩) hρs hN hB hK hθ0 hθ1
    (fun k hk' => hbump k (by omega)) he hρ hwmin hwle y hZ k hk
  refine hcore.trans ?_
  set Gv := cellDeriv_G L M y
  set kJv := cellDeriv_kJ L cc.v₀ ((L : ℝ) ^ (-D₁)) w (density_cellJ L y)
  set kLv := cellDeriv_kL (80 * L - 12) cc.fr ((L : ℝ) ^ (-Db)) (density_cellL L y)
  have hG0 : 0 ≤ Gv := cellDeriv_G_nonneg L M y
  have hJ0 : 0 ≤ kJv := cellDeriv_kJ_nonneg L cc.v₀ _ hw _
  have hL0 : 0 ≤ kLv := cellDeriv_kL_nonneg cc.fr hh _
  have hprod : Gv * (AJ * kJv ^ (1 - θ)) * bρ y * (AL * kLv ^ (1 - θ)) =
      AJ * AL * bρ y * Gv * (kJv * kLv) ^ (1 - θ) := by
    rw [Real.mul_rpow hJ0 hL0]; ring
  rw [hprod]
  by_cases hnz : bρ y ≠ 0 ∧ kJv ≠ 0 ∧ kLv ≠ 0
  · obtain ⟨hb, hJn, hLn⟩ := hnz
    have ha : |cellDeriv_arg L cc.E y| ≤ e + dstar := by
      by_contra ha; exact hb (by simp only [bρ, ite_eq_right ha])
    have hbv : bρ y = Dd := by simp only [bρ, ite_eq_left ha]
    have hmem := cellDeriv_F_mem (D₁ := D₁) (D₂ := D₂) (Db := Db) (M := M) hL hε
      (fun υ ζ h1 h2 => (hbr υ ζ h1 h2).2.2)
      (ρ := fun u => if |u| ≤ e + dstar then (1 : ℝ) else 0) (e := e) (dstar := dstar)
      (fun u hu => by by_contra h; exact hu (by simp only [ite_eq_right h])) (y := y) (by
        simp only [cellDeriv_F, cellDeriv_four, ite_eq_left ha, mul_one]
        exact mul_ne_zero (mul_ne_zero (cellDeriv_G_pos hM0 y).ne' hJn) hLn)
    obtain ⟨hyn, hG1, hEyy⟩ := hbox y hmem
    have hbase := cellDeriv_base_le (L := L) hN ht hM0.le (B := B) (e := e) (wmin := wmin)
      (h := (L : ℝ) ^ (-Db)) hyn hk
    have hGr : Gv ≤ Gv ^ (1 - θ) := Real.self_le_rpow_of_le_one hG0 hG1 (by linarith)
    have hlow := cellDeriv_lower (D₁ := D₁) (D₂ := D₂) (Db := Db) hM0.le hL hε he hs₀ y
    have hlow' : Gv * kJv * kLv ≤ Ey * (e / bumpF s₀) * Fsup := by
      refine hlow.trans ?_
      have h1 : 0 ≤ e / bumpF s₀ := div_nonneg he.le hs₀.le
      have h2 := hFs (Function.update y none (calRoot L (density_cellJ L y) cc.E + e * s₀))
      have h3 : 0 ≤ Real.exp (M / 2 * y none ^ 2) * (e / bumpF s₀) := by positivity
      exact (mul_le_mul_of_nonneg_left h2 h3).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEyy h1) hFs0)
    have hp : Gv ^ (1 - θ) * (kJv * kLv) ^ (1 - θ) ≤ (Ey * (e / bumpF s₀) * Fsup) ^ (1 - θ) := by
      rw [← Real.mul_rpow hG0 (mul_nonneg hJ0 hL0), ← mul_assoc]
      exact Real.rpow_le_rpow (by positivity) hlow' (by linarith)
    rw [hbv]
    have hq : 0 ≤ (kJv * kLv) ^ (1 - θ) := Real.rpow_nonneg (mul_nonneg hJ0 hL0) _
    calc _ ≤ X * (AJ * AL * Dd * Gv * (kJv * kLv) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
      _ ≤ X * (AJ * AL * Dd * (Gv ^ (1 - θ) * (kJv * kLv) ^ (1 - θ))) := by
          rw [show AJ * AL * Dd * Gv * (kJv * kLv) ^ (1 - θ) =
            AJ * AL * Dd * (Gv * (kJv * kLv) ^ (1 - θ)) by ring]
          gcongr
      _ ≤ X * (AJ * AL * Dd * (Ey * (e / bumpF s₀) * Fsup) ^ (1 - θ)) := by gcongr
      _ = _ := by ring
  · have hz : AJ * AL * bρ y * Gv * (kJv * kLv) ^ (1 - θ) = 0 := by
      simp only [not_and_or, not_not] at hnz
      rcases hnz with h | h | h
      · rw [h]; ring
      · rw [h, zero_mul, Real.zero_rpow (by linarith), mul_zero]
      · rw [h, mul_zero, Real.zero_rpow (by linarith), mul_zero]
    rw [hz, mul_zero]
    exact hRHS

end Fixed6

/-! ### The size of the constants at scale `M` -/

theorem cellDeriv_em {x y a b Ξ : ℝ} (hx : x ≤ Real.exp (a * Ξ)) (hy0 : 0 ≤ y)
    (hy : y ≤ Real.exp (b * Ξ)) : x * y ≤ Real.exp ((a + b) * Ξ) := by
  rw [add_mul, Real.exp_add]; exact mul_le_mul hx hy hy0 (Real.exp_pos _).le

theorem cellDeriv_ep {x a Ξ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.exp (a * Ξ)) (n : ℕ) :
    x ^ n ≤ Real.exp (n * a * Ξ) := by
  rw [mul_assoc, Real.exp_natCast_mul]; exact pow_le_pow_left₀ hx0 hx n

theorem cellDeriv_emono {x a b Ξ : ℝ} (hx : x ≤ Real.exp (a * Ξ)) (hab : a ≤ b) (hΞ : 0 ≤ Ξ) :
    x ≤ Real.exp (b * Ξ) :=
  hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hΞ))

theorem cellDeriv_self_le {x Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hx : 0 ≤ x) : x ≤ Real.exp (x * Ξ) :=
  (by linarith [Real.add_one_le_exp x] : x ≤ Real.exp x).trans
    (Real.exp_le_exp.2 (le_mul_of_one_le_right hx hΞ))

/-- The coefficient of the constant bound. -/
def cellDeriv_Cs (Cb C C₀ D₂ Db K Cν c₁ : ℝ) : ℝ :=
  150015 * (120046 + 2 * C₀ + (61137 + 220020 * Cb + 2 * C + D₂ + Db)) +
    441 * (K + C + D₂) + 80 * (K + Db) + 2 * (K + 2 * C) + 2 * (220020 * Cb + 2 * C) + Cν + c₁

/-- All constants at scale `M` are at most `exp(C_s L² (log M + L^{1/10}))`. -/
theorem cellDeriv_master {Λ ℓ Lr M θ B t εc K Cb C C₀ D₂ Db Cν c₁ : ℝ} {N cS cJ cL : ℕ}
    (hΛ : 1 ≤ Λ) (hℓ : 0 ≤ ℓ) (hL1 : 1 ≤ Lr) (hLΛ : Real.log Lr ≤ Λ) (hΛL : Λ ≤ 5 / 2 * Lr ^ 2)
    (hM0 : 0 ≤ M) (hM : M ≤ Real.exp Λ) (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 60006 * Λ)
    (hθ : θ = (50000 * Λ)⁻¹) (hB : B = ((N + 4 : ℝ) / θ) ^ (2 * Cb)) (hCb : 0 < Cb)
    (ht : t = 2 * Lr ^ C₀) (hC₀ : 0 ≤ C₀) (hε1 : Real.exp (-(C * ℓ)) ≤ εc)
    (hC : 0 < C) (hK : 1 ≤ K) (hD₂ : 0 ≤ D₂) (hDb : 0 ≤ Db) (hCν : 1 ≤ Cν) (hc₁ : 1 ≤ c₁)
    (hcS : (cS : ℝ) ≤ 522 * Lr ^ 2) (hcJ : (cJ : ℝ) ≤ 441 * Lr ^ 2) (hcL : (cL : ℝ) ≤ 80 * Lr) :
    (4 * (8 * N ^ 2 * t ^ 2 * max (max ((cS : ℝ) * (N * (M * 2)))
        ((cJ : ℝ) * (B * 1 / (εc * Lr ^ (-D₂))))) (max (B / εc ^ 2)
          (max ((cL : ℝ) * (B * cL / Lr ^ (-Db))) 1)))) ^ N *
      (K / (εc * Lr ^ (-D₂))) ^ cJ * (K / εc ^ 2) * (K / Lr ^ (-Db)) ^ cL * (B / εc ^ 2) ^ 2 *
      (K / εc ^ 2) * Cν * c₁ ≤
      Real.exp (cellDeriv_Cs Cb C C₀ D₂ Db K Cν c₁ * Lr ^ 2 * (Λ + ℓ)) := by
  set Ξ := Λ + ℓ with hΞdef
  have hΞ : 1 ≤ Ξ := by linarith
  have hΞ0 : 0 ≤ Ξ := by linarith
  have hΛΞ : Λ ≤ Ξ := by linarith
  have hℓΞ : ℓ ≤ Ξ := by linarith
  have hL0 : 0 < Lr := by linarith
  have hε0 : 0 < εc := lt_of_lt_of_le (Real.exp_pos _) hε1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  -- basic exponential bounds
  have bLr : Lr ≤ Real.exp (1 * Ξ) := by
    rw [one_mul, ← Real.exp_log hL0]; exact Real.exp_le_exp.2 (hLΛ.trans hΛΞ)
  have bLpow : ∀ s : ℝ, 0 ≤ s → Lr ^ s ≤ Real.exp (s * Ξ) := fun s hs => by
    rw [Real.rpow_def_of_pos hL0, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hLΛ.trans hΛΞ) hs)
  have bLneg : ∀ s : ℝ, 0 ≤ s → 1 / Lr ^ (-s) ≤ Real.exp (s * Ξ) := fun s hs => by
    rw [Real.rpow_neg hL0.le, one_div, inv_inv]; exact bLpow s hs
  have bεinv : 1 / εc ≤ Real.exp (C * Ξ) := by
    rw [one_div]
    calc εc⁻¹ ≤ (Real.exp (-(C * ℓ)))⁻¹ := inv_anti₀ (Real.exp_pos _) hε1
      _ = Real.exp (C * ℓ) := by rw [Real.exp_neg, inv_inv]
      _ ≤ Real.exp (C * Ξ) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hℓΞ hC.le)
  have bN : (N : ℝ) ≤ Real.exp (60006 * Ξ) :=
    hN.trans ((cellDeriv_self_le le_rfl (by linarith)).trans (by
      rw [mul_one]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΛΞ (by norm_num))))
  have bN4 : (N + 4 : ℝ) ≤ Real.exp (60010 * Ξ) := by
    have : (N + 4 : ℝ) ≤ 60010 * Λ := by linarith
    exact this.trans ((cellDeriv_self_le le_rfl (by linarith)).trans (by
      rw [mul_one]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΛΞ (by norm_num))))
  have bθinv : 1 / θ ≤ Real.exp (50000 * Ξ) := by
    rw [hθ, one_div, inv_inv]
    exact (cellDeriv_self_le le_rfl (by linarith)).trans (by
      rw [mul_one]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΛΞ (by norm_num)))
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have bNθ : (N + 4 : ℝ) / θ ≤ Real.exp (110010 * Ξ) := by
    rw [div_eq_mul_one_div, show (110010 : ℝ) = 60010 + 50000 by norm_num]
    exact cellDeriv_em bN4 (by positivity) bθinv
  have hB0 : 0 ≤ B := by rw [hB]; exact Real.rpow_nonneg (by positivity) _
  have bB : B ≤ Real.exp (220020 * Cb * Ξ) := by
    rw [hB]
    calc ((N + 4 : ℝ) / θ) ^ (2 * Cb) ≤ (Real.exp (110010 * Ξ)) ^ (2 * Cb) :=
          Real.rpow_le_rpow (by positivity) bNθ (by positivity)
      _ = Real.exp (220020 * Cb * Ξ) := by rw [← Real.exp_mul]; ring_nf
  have be : 1 / εc ^ 2 ≤ Real.exp ((C + C) * Ξ) := by
    rw [show 1 / εc ^ 2 = 1 / εc * (1 / εc) by ring]
    exact cellDeriv_em bεinv (by positivity) bεinv
  have bw : 1 / (εc * Lr ^ (-D₂)) ≤ Real.exp ((C + D₂) * Ξ) := by
    rw [show 1 / (εc * Lr ^ (-D₂)) = 1 / εc * (1 / Lr ^ (-D₂)) by rw [one_div_mul_one_div]]
    exact cellDeriv_em bεinv (by positivity) (bLneg D₂ hD₂)
  have bh : 1 / Lr ^ (-Db) ≤ Real.exp (Db * Ξ) := bLneg Db hDb
  have bK : K ≤ Real.exp (K * Ξ) := cellDeriv_self_le hΞ (by linarith)
  have bCν : Cν ≤ Real.exp (Cν * Ξ) := cellDeriv_self_le hΞ (by linarith)
  have bc₁ : c₁ ≤ Real.exp (c₁ * Ξ) := cellDeriv_self_le hΞ (by linarith)
  have bc : ∀ c : ℝ, 0 ≤ c → c ≤ Real.exp (c * Ξ) := fun c hc => cellDeriv_self_le hΞ hc
  have bL2 : Lr ^ 2 ≤ Real.exp (2 * 1 * Ξ) := by
    have := cellDeriv_ep hL0.le bLr 2; push_cast at this; exact this
  have bcS : (cS : ℝ) ≤ Real.exp ((522 + 2 * 1) * Ξ) :=
    hcS.trans (cellDeriv_em (bc 522 (by norm_num)) (by positivity) bL2)
  have bcJ : (cJ : ℝ) ≤ Real.exp ((441 + 2 * 1) * Ξ) :=
    hcJ.trans (cellDeriv_em (bc 441 (by norm_num)) (by positivity) bL2)
  have bcL : (cL : ℝ) ≤ Real.exp ((80 + 1) * Ξ) :=
    hcL.trans (cellDeriv_em (bc 80 (by norm_num)) hL0.le bLr)
  have bM2 : M * 2 ≤ Real.exp ((1 + 2) * Ξ) :=
    cellDeriv_em (hM.trans (Real.exp_le_exp.2 (by linarith))) (by norm_num) (bc 2 (by norm_num))
  have bt : t ≤ Real.exp ((2 + C₀) * Ξ) := by
    rw [ht]; exact cellDeriv_em (bc 2 (by norm_num)) (by positivity) (bLpow C₀ hC₀)
  set aQ := 61137 + 220020 * Cb + 2 * C + D₂ + Db with haQ
  have hCb0 : 0 ≤ 220020 * Cb := by positivity
  set Qm := max (max ((cS : ℝ) * (N * (M * 2))) ((cJ : ℝ) * (B * 1 / (εc * Lr ^ (-D₂)))))
    (max (B / εc ^ 2) (max ((cL : ℝ) * (B * cL / Lr ^ (-Db))) 1))
  have bQ : Qm ≤ Real.exp (aQ * Ξ) := by
    refine max_le (max_le ?_ ?_) (max_le ?_ (max_le ?_ ?_))
    · refine cellDeriv_emono (cellDeriv_em bcS (by positivity)
        (cellDeriv_em bN (by positivity) bM2)) ?_ hΞ0
      linarith
    · rw [show B * 1 / (εc * Lr ^ (-D₂)) = B * (1 / (εc * Lr ^ (-D₂))) by ring]
      refine cellDeriv_emono (cellDeriv_em bcJ (by positivity)
        (cellDeriv_em bB (by positivity) bw)) ?_ hΞ0
      linarith
    · rw [div_eq_mul_one_div]
      exact cellDeriv_emono (cellDeriv_em bB (by positivity) be) (by linarith) hΞ0
    · rw [show B * cL / Lr ^ (-Db) = B * (cL * (1 / Lr ^ (-Db))) by ring]
      refine cellDeriv_emono (cellDeriv_em bcL (by positivity)
        (cellDeriv_em bB (by positivity) (cellDeriv_em bcL (by positivity) bh))) ?_ hΞ0
      linarith
    · exact (Real.one_le_exp (by positivity))
  set a1 := 120046 + 2 * C₀ + aQ with ha1
  have bbase : 4 * (8 * N ^ 2 * t ^ 2 * Qm) ≤ Real.exp (a1 * Ξ) := by
    have bN2 := cellDeriv_ep hN0.le bN 2
    have bt2 := cellDeriv_ep (by rw [ht]; positivity) bt 2
    push_cast at bN2 bt2
    refine cellDeriv_emono (cellDeriv_em (bc 4 (by norm_num)) (by positivity)
      (cellDeriv_em (cellDeriv_em (cellDeriv_em (bc 8 (by norm_num)) (by positivity) bN2)
        (by positivity) bt2) (by positivity) bQ)) ?_ hΞ0
    linarith
  have hbase0 : 0 ≤ 4 * (8 * N ^ 2 * t ^ 2 * Qm) := by positivity
  have bbN : (4 * (8 * N ^ 2 * t ^ 2 * Qm)) ^ N ≤ Real.exp ((150015 * Lr ^ 2 * a1) * Ξ) := by
    refine cellDeriv_emono (cellDeriv_ep hbase0 bbase N) ?_ hΞ0
    have ha10 : 0 ≤ a1 := by rw [ha1, haQ]; positivity
    have hNL : (N : ℝ) ≤ 150015 * Lr ^ 2 := hN.trans (by
      linarith [mul_le_mul_of_nonneg_left hΛL (by norm_num : (0 : ℝ) ≤ 60006)])
    have := mul_le_mul_of_nonneg_right hNL ha10
    linarith
  have bA1 : (K / (εc * Lr ^ (-D₂))) ^ cJ ≤ Real.exp ((441 * Lr ^ 2 * (K + (C + D₂))) * Ξ) := by
    rw [div_eq_mul_one_div]
    refine cellDeriv_emono (cellDeriv_ep (by positivity) (cellDeriv_em bK (by positivity) bw) cJ)
      ?_ hΞ0
    have h0 : 0 ≤ K + (C + D₂) := by positivity
    have := mul_le_mul_of_nonneg_right hcJ h0
    linarith
  have bA2 : K / εc ^ 2 ≤ Real.exp ((K + (C + C)) * Ξ) := by
    rw [div_eq_mul_one_div]; exact cellDeriv_em bK (by positivity) be
  have bA3 : (K / Lr ^ (-Db)) ^ cL ≤ Real.exp ((80 * Lr ^ 2 * (K + Db)) * Ξ) := by
    rw [div_eq_mul_one_div]
    refine cellDeriv_emono (cellDeriv_ep (by positivity) (cellDeriv_em bK (by positivity) bh) cL)
      ?_ hΞ0
    have h0 : 0 ≤ K + Db := by positivity
    have hcL' : (cL : ℝ) ≤ 80 * Lr ^ 2 := hcL.trans (by nlinarith)
    have := mul_le_mul_of_nonneg_right hcL' h0
    linarith
  have bA4 : (B / εc ^ 2) ^ 2 ≤ Real.exp ((2 * (220020 * Cb + (C + C))) * Ξ) := by
    have hb : B / εc ^ 2 ≤ Real.exp ((220020 * Cb + (C + C)) * Ξ) := by
      rw [div_eq_mul_one_div]
      exact cellDeriv_em bB (by positivity) be
    have := cellDeriv_ep (by positivity) hb 2
    push_cast at this; exact this
  have hfin := cellDeriv_em (cellDeriv_em (cellDeriv_em (cellDeriv_em (cellDeriv_em
    (cellDeriv_em (cellDeriv_em bbN (by positivity) bA1) (by positivity) bA2) (by positivity) bA3)
      (by positivity) bA4) (by positivity) bA2) (by positivity) bCν) (by positivity) bc₁
  refine cellDeriv_emono hfin ?_ hΞ0
  have hL2 : 1 ≤ Lr ^ 2 := one_le_pow₀ hL1
  simp only [cellDeriv_Cs]
  have hbr : 0 ≤ 2 * (K + 2 * C) + 2 * (220020 * Cb + 2 * C) + Cν + c₁ := by positivity
  have key := le_mul_of_one_le_right hbr hL2
  rw [ha1, haQ] at *
  linarith

/-! ### Eventual relations of the scales -/

/-- `F_*` is positive somewhere. -/
theorem cellDeriv_bump_pos : ∃ s₀ : ℝ, 0 < bumpF s₀ := by
  by_contra h
  push Not at h
  have h0 : bumpF = fun _ => 0 := funext fun s => le_antisymm (h s) (bumpF_spec.2.1 s)
  have := bumpF_spec.1
  rw [h0] at this
  simp at this

/-- For large `M`: `M > 0`, `K_t M^{-3/200} ≤ 1`, `θ ≤ ε₁/4`. -/
theorem cellDeriv_ev_small {Kt ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ M₄ : ℝ, ∀ M : ℝ, M₄ ≤ M →
      0 < M ∧ Kt * M ^ (-(3 / 200 : ℝ)) ≤ 1 ∧ powerLoss M ≤ ε₁ / 4 := by
  have hev : ∀ᶠ M : ℝ in Filter.atTop, Kt ≤ M ^ (3 / 200 : ℝ) ∧
      4 / (50000 * ε₁) ≤ Real.log M ∧ 1 ≤ M :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 200)).eventually_ge_atTop Kt).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and (Filter.eventually_ge_atTop 1))
  obtain ⟨M₄, h⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₄, fun M hM => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h M hM
  have hM0 : 0 < M := by linarith
  refine ⟨hM0, ?_, ?_⟩
  · rw [Real.rpow_neg hM0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hM0 _)]
    exact h1
  · have hl : 0 < Real.log M := lt_of_lt_of_le (by positivity) h2
    unfold powerLoss
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h2
    calc (ε₁ / 4)⁻¹ = 4 / ε₁ := by field_simp
      _ ≤ 50000 * Real.log M := by rw [div_le_iff₀ hε₁]; linarith

/-- `k_* ≤ 60006 log M`. -/
theorem cellDeriv_N_le {M : ℝ} (hΛ : 1 ≤ Real.log M) : (derivOrder M : ℝ) ≤ 60006 * Real.log M := by
  unfold derivOrder revOrder
  have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 30000 * Real.log M)
  push_cast
  linarith

/-- `log M ≤ (5/2) L_c²`. -/
theorem cellDeriv_log_le_L2 {M : ℝ} (hM : 0 < M) :
    Real.log M ≤ 5 / 2 * (cellSide M : ℝ) ^ 2 := by
  have h1 := Real.log_le_rpow_div hM.le (by norm_num : (0 : ℝ) < 2 / 5)
  have h2 : M ^ (2 / 5 : ℝ) = (M ^ (1 / 5 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  have h3 : (M ^ (1 / 5 : ℝ)) ^ 2 ≤ (cellSide M : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hM.le _) (cellDens_cellSide_ge M) 2
  rw [h2] at h1
  linarith

/-- `(∏_x K/w_x)^θ ≤ (K/w_min)^{|ι|}`. -/
theorem cellDeriv_prod_rpow_le {ι : Type*} [Fintype ι] {K θ wmin : ℝ} {w : ι → ℝ} (hK : 1 ≤ K)
    (hθ1 : θ ≤ 1) (hwmin : 0 < wmin) (hwle : ∀ x, wmin ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
    (∏ x, K / w x) ^ θ ≤ (K / wmin) ^ Fintype.card ι := by
  have hw : ∀ x, 0 < w x := fun x => lt_of_lt_of_le hwmin (hwle x)
  have h1 : 1 ≤ ∏ x, K / w x := Finset.one_le_prod₀ fun x _ => by
    rw [le_div_iff₀ (hw x)]; linarith [hw1 x]
  calc (∏ x, K / w x) ^ θ ≤ (∏ x, K / w x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 hθ1
    _ = ∏ x, K / w x := Real.rpow_one _
    _ ≤ ∏ _x : ι, K / wmin := Finset.prod_le_prod₀ (fun x _ => div_nonneg (by linarith) (hw x).le)
        fun x _ => div_le_div_of_nonneg_left (by linarith) hwmin (hwle x)
    _ = (K / wmin) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

/-- `x^θ ≤ x` for `x ≥ 1`, `θ ≤ 1`. -/
theorem cellDeriv_rpow_le_self {x θ : ℝ} (hx : 1 ≤ x) (hθ : θ ≤ 1) : x ^ θ ≤ x := by
  calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hθ
    _ = x := Real.rpow_one x

/-- `x^{1-θ} ≤ c e^{-Q+θQ}` for `0 ≤ x ≤ c e^{-Q}`, `c ≥ 1`, `0 ≤ θ ≤ 1`. -/
theorem cellDeriv_rpow_exp_le {x c Q θ : ℝ} (hx0 : 0 ≤ x) (hc : 1 ≤ c)
    (hx : x ≤ c * Real.exp (-Q)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ^ (1 - θ) ≤ c * Real.exp (-Q + θ * Q) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  calc x ^ (1 - θ) ≤ (c * Real.exp (-Q)) ^ (1 - θ) := Real.rpow_le_rpow hx0 hx h1θ
    _ = c ^ (1 - θ) * Real.exp (-Q * (1 - θ)) := by
        rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]
    _ ≤ c * Real.exp (-Q + θ * Q) := by
        refine mul_le_mul ?_ (le_of_eq (by ring_nf)) (Real.exp_pos _).le (by linarith)
        calc c ^ (1 - θ) ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
          _ = c := Real.rpow_one c

/-- The constants of the relative bound are dominated by those of the master bound. -/
theorem cellDeriv_theta_le {ι κ : Type*} [Fintype ι] [Fintype κ] {K θ e wmin h : ℝ}
    {w : ι → ℝ} (hK : 1 ≤ K) (hθ1 : θ ≤ 1) (he0 : 0 < e) (he1 : e ≤ 1)
    (hwmin : 0 < wmin) (hwle : ∀ x, wmin ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hh0 : 0 < h)
    (hh1 : h ≤ 1) :
    (∏ x, K / w x) ^ θ * (K / e) ^ θ * (∏ _q : κ, K / h) ^ θ ≤
      (K / wmin) ^ Fintype.card ι * (K / e) * (K / h) ^ Fintype.card κ ∧
    (∏ x, K / w x) ^ θ * (∏ _q : κ, K / h) ^ θ ≤
      (K / wmin) ^ Fintype.card ι * (K / h) ^ Fintype.card κ := by
  have h1 := cellDeriv_prod_rpow_le hK hθ1 hwmin hwle hw1
  have h3 := cellDeriv_prod_rpow_le (w := fun _ : κ => h) hK hθ1 hh0 (fun _ => le_rfl)
    (fun _ => hh1)
  have hKe : 1 ≤ K / e := by rw [le_div_iff₀ he0]; linarith
  have h2 := cellDeriv_rpow_le_self hKe hθ1
  have hp1 : 0 ≤ (∏ x, K / w x) ^ θ := Real.rpow_nonneg (Finset.prod_nonneg fun x _ =>
    div_nonneg (by linarith) (lt_of_lt_of_le hwmin (hwle x)).le) _
  have hp3 : 0 ≤ (∏ _q : κ, K / h) ^ θ := Real.rpow_nonneg (Finset.prod_nonneg fun _ _ =>
    div_nonneg (by linarith) hh0.le) _
  have hA1 : 0 ≤ (K / wmin) ^ Fintype.card ι := by positivity
  refine ⟨mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) hA1) h3 hp3
    (by positivity), mul_le_mul h1 h3 hp3 hA1⟩

/-- The absolute bound: `X F^{1-θ} ≤ e^{-P+εP}` from `X ≤ e^a`, `a ≤ ε'P/5`,
`F ≤ e^{-P+ε'P}`, `θ, ε' ≤ ε/4`. -/
theorem cellDeriv_fin_abs {X F a P ε ε' θ : ℝ} (hX : X ≤ Real.exp a) (ha : a ≤ ε' / 5 * P)
    (hF0 : 0 ≤ F) (hF : F ≤ Real.exp (-P + ε' * P)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθε : θ ≤ ε / 4) (hε' : ε' ≤ ε / 4) (hε'0 : 0 ≤ ε') (hP : 0 ≤ P) :
    X * F ^ (1 - θ) ≤ Real.exp (-P + ε * P) := by
  have h1 := cellDeriv_rpow_exp_le (c := 1) (Q := P - ε' * P) hF0 le_rfl
    (by rw [one_mul, show -(P - ε' * P) = -P + ε' * P by ring]; exact hF) hθ0 hθ1
  have e1 : θ * P ≤ ε / 4 * P := mul_le_mul_of_nonneg_right hθε hP
  have e2 : 0 ≤ θ * (ε' * P) := mul_nonneg hθ0 (mul_nonneg hε'0 hP)
  have e3 : ε' * P ≤ ε / 4 * P := mul_le_mul_of_nonneg_right hε' hP
  calc X * F ^ (1 - θ) ≤ Real.exp a * (1 * Real.exp (-(P - ε' * P) + θ * (P - ε' * P))) :=
        mul_le_mul hX h1 (Real.rpow_nonneg hF0 _) (Real.exp_pos _).le
    _ = Real.exp (a + (-(P - ε' * P) + θ * (P - ε' * P))) := by rw [one_mul, ← Real.exp_add]
    _ ≤ Real.exp (-P + ε * P) := Real.exp_le_exp.2 (by nlinarith)

/-- The difference bound: `Z x^{1-θ} ≤ e^{-P+εP}` from `Z c₁ ≤ e^a`, `a ≤ ε'P/5`,
`x ≤ c₁ e^{-(P - ε'P - ε'P/4)}`, `θ, ε' ≤ ε/4`. -/
theorem cellDeriv_fin_diff {Z x c₁ a P ε ε' θ : ℝ} (hZ : Z * c₁ ≤ Real.exp a) (hZ0 : 0 ≤ Z)
    (ha : a ≤ ε' / 5 * P) (hc₁ : 1 ≤ c₁) (hx0 : 0 ≤ x)
    (hx : x ≤ c₁ * Real.exp (-(P - ε' * P - ε' / 4 * P))) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθε : θ ≤ ε / 4) (hε' : ε' ≤ ε / 4) (hε'0 : 0 ≤ ε') (hP : 0 ≤ P) :
    Z * x ^ (1 - θ) ≤ Real.exp (-P + ε * P) := by
  have h1 := cellDeriv_rpow_exp_le hx0 hc₁ hx hθ0 hθ1
  have e1 : θ * P ≤ ε / 4 * P := mul_le_mul_of_nonneg_right hθε hP
  have e2 : 0 ≤ θ * (ε' * P) := mul_nonneg hθ0 (mul_nonneg hε'0 hP)
  have e3 : ε' * P ≤ ε / 4 * P := mul_le_mul_of_nonneg_right hε' hP
  calc Z * x ^ (1 - θ) ≤ Z * (c₁ * Real.exp (-(P - ε' * P - ε' / 4 * P) +
        θ * (P - ε' * P - ε' / 4 * P))) := mul_le_mul_of_nonneg_left h1 hZ0
    _ = Z * c₁ * Real.exp (-(P - ε' * P - ε' / 4 * P) + θ * (P - ε' * P - ε' / 4 * P)) := by
        ring
    _ ≤ Real.exp a * Real.exp (-(P - ε' * P - ε' / 4 * P) + θ * (P - ε' * P - ε' / 4 * P)) :=
        mul_le_mul_of_nonneg_right hZ (Real.exp_pos _).le
    _ = Real.exp (a + (-(P - ε' * P - ε' / 4 * P) + θ * (P - ε' * P - ε' / 4 * P))) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp (-P + ε * P) := Real.exp_le_exp.2 (by nlinarith)

/-- The numbers of coordinates: `|J| ≤ 441 L²`, `|layers| ≤ 80 L`, `|slots| ≤ 522 L²`. -/
theorem cellDeriv_card_bounds (L : ℕ) (hL : 1 ≤ L) :
    (Fintype.card (punctSet L) : ℝ) ≤ 441 * (L : ℝ) ^ 2 ∧
    (Fintype.card (LayerIdx (80 * L - 12)) : ℝ) ≤ 80 * (L : ℝ) ∧
    (Fintype.card (CellSlot L) : ℝ) ≤ 522 * (L : ℝ) ^ 2 := by
  have hJ := cellDens_card_punct_le L
  have hLy := cellDens_card_layer L hL
  have hS : Fintype.card (CellSlot L) = Fintype.card (punctSet L) +
      Fintype.card (LayerIdx (80 * L - 12)) + 1 := by
    simp only [CellSlot, Fintype.card_option, Fintype.card_sum]
  refine ⟨?_, ?_, ?_⟩
  · have : Fintype.card (punctSet L) ≤ 441 * L ^ 2 := hJ.trans (by nlinarith)
    exact_mod_cast this
  · rw [hLy]; push_cast; exact le_rfl
  · have : Fintype.card (CellSlot L) ≤ 522 * L ^ 2 := by rw [hS, hLy]; nlinarith
    exact_mod_cast this

section Fixed7

variable {L : ℕ} {M : ℝ} {cc : CellChoice L} {D₁ D₂ Db : ℝ}

/-- The derivative bounds of (39.2) at a fixed scale, from the bounds on the constants. -/
theorem cellDeriv_core_deriv {C C₀ K Cb Cν₀ Cν c₁ ε ε' s₀ dstar A : ℝ}
    (hL1 : 1 ≤ L) (hM1 : 1 ≤ M) (hΛ : 1 ≤ Real.log M)
    (hLM : Real.log L ≤ Real.log M) (hΛL : Real.log M ≤ 5 / 2 * (L : ℝ) ^ 2)
    (hP0 : 0 ≤ transP M) (hεc0 : 0 < shellResp L cc.v₀ cc.E) (hεc1 : shellResp L cc.v₀ cc.E ≤ 1)
    (hεcl : Real.exp (-(C * (L : ℝ) ^ (1 / 10 : ℝ))) ≤ shellResp L cc.v₀ cc.E) (hC : 0 < C)
    (hC₀ : 0 ≤ C₀) (hD₂ : 0 ≤ D₂) (hDb : 0 ≤ Db) (hK1 : 1 ≤ K) (hK : ∀ y, bumpF y ≤ K)
    (hCb : 0 < Cb)
    (hcau : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → ∀ (a : ℕ) (s : ℝ),
      |iteratedDeriv a bumpF s| ≤
        Real.exp (Cb * (a + 1) * Real.log ((a + 2) / θ)) * bumpF s ^ (1 - θ))
    (hs₀ : 0 < bumpF s₀) (hc₁ : 1 / bumpF s₀ ≤ c₁) (hc₁1 : 1 ≤ c₁) (hCν1 : 1 ≤ Cν)
    (hCνle : Cν₀ ≤ Cν) (hε'0 : 0 < ε') (hε'4 : ε' ≤ ε / 4) (hε'1 : ε' ≤ 1 / 2)
    (hθε : powerLoss M ≤ ε / 4)
    (hscale : cellDeriv_Cs Cb C C₀ D₂ Db K Cν c₁ * (L : ℝ) ^ 2 *
      (Real.log M + (L : ℝ) ^ (1 / 10 : ℝ)) ≤ ε' / 5 * transP M / Real.log M)
    (hbr : ∀ υ ζ, |υ| ≤ (L : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) →
      IsUnit (cellMat L (branchPot L cc.v₀ υ ζ) cc.E).det ∧
      resOpLe (cellMat L (branchPot L cc.v₀ υ ζ) cc.E)⁻¹ (2 * (L : ℝ) ^ C₀) ∧
      |calRoot L (branchPot L cc.v₀ υ ζ) cc.E - calRoot L cc.v₀ cc.E| ≤
        2 * shellResp L cc.v₀ cc.E)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map Neg.neg = ν) (hd : 0 ≤ dstar)
    (hsupp : ν {d | dstar < |d|} = 0) (hAle : A ≤ 1)
    (hmom : ∫ d, d ^ 2 ∂ν ≤ 2 * (Cν₀ * markProb M * A)) (hCν0 : 0 < Cν₀) (hA0 : 0 ≤ A)
    (hbox : ∀ y ∈ density_plusBox L cc.v₀ cc.E ((L : ℝ) ^ (-D₁))
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) dstar
      (shellResp L cc.v₀ cc.E ^ 2) ((L : ℝ) ^ (-Db)),
      ‖y‖ ≤ 1 ∧ cellDeriv_G L M y ≤ 1 ∧
        Real.exp (M / 2 * y none ^ 2) ≤ Real.exp (ε' / 4 * transP M))
    (hF1s : ∀ y, cellDeriv_F L M cc D₁ D₂ Db (density_rootDens (shellResp L cc.v₀ cc.E ^ 2)) y ≤
      Real.exp (-transP M + ε' * transP M))
    (hFcs : ∀ y, cellDeriv_F L M cc D₁ D₂ Db
      (density_rootConv (shellResp L cc.v₀ cc.E ^ 2) ν) y ≤ Real.exp (-transP M + ε' * transP M))
    (hF1z : ∀ y, 0 ≤ cellDeriv_F L M cc D₁ D₂ Db (density_rootDens (shellResp L cc.v₀ cc.E ^ 2)) y)
    (hFcz : ∀ y, 0 ≤ cellDeriv_F L M cc D₁ D₂ Db
      (density_rootConv (shellResp L cc.v₀ cc.E ^ 2) ν) y) :
    ∀ k : ℕ, k ≤ derivOrder M → ∀ y,
      ‖iteratedFDeriv ℝ k
        (cellDeriv_F L M cc D₁ D₂ Db (density_rootDens (shellResp L cc.v₀ cc.E ^ 2))) y‖ ≤
        Real.exp (-transP M + ε * transP M) ∧
      ‖iteratedFDeriv ℝ k
        (cellDeriv_F L M cc D₁ D₂ Db (density_rootConv (shellResp L cc.v₀ cc.E ^ 2) ν)) y‖ ≤
        Real.exp (-transP M + ε * transP M) ∧
      ‖iteratedFDeriv ℝ k
        (cellDeriv_F L M cc D₁ D₂ Db (density_rootDens (shellResp L cc.v₀ cc.E ^ 2)) -
          cellDeriv_F L M cc D₁ D₂ Db (density_rootConv (shellResp L cc.v₀ cc.E ^ 2) ν)) y‖ ≤
        markProb M * Real.exp (-transP M + ε * transP M) ∧
      ‖iteratedFDeriv ℝ k
        (cellDeriv_F L M cc D₁ D₂ Db (density_rootDens (shellResp L cc.v₀ cc.E ^ 2))) y‖ ≤
        Real.exp (ε * transP M / Real.log M) *
          cellDeriv_F L M cc D₁ D₂ Db (density_rootDens (shellResp L cc.v₀ cc.E ^ 2)) y ^
            (1 - powerLoss M) ∧
      ‖iteratedFDeriv ℝ k
        (cellDeriv_F L M cc D₁ D₂ Db (density_rootConv (shellResp L cc.v₀ cc.E ^ 2) ν)) y‖ ≤
        Real.exp (ε * transP M / Real.log M) *
          cellDeriv_F L M cc D₁ D₂ Db (density_rootConv (shellResp L cc.v₀ cc.E ^ 2) ν) y ^
            (1 - powerLoss M) := by
  have hM0 : 0 < M := by linarith
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : 0 < L := hL1
  have hL0' : (0 : ℝ) < L := by linarith
  have he0 : 0 < shellResp L cc.v₀ cc.E ^ 2 := pow_pos hεc0 2
  have he1 : shellResp L cc.v₀ cc.E ^ 2 ≤ 1 := pow_le_one₀ hεc0.le hεc1
  have hθ0 : 0 < powerLoss M := by unfold powerLoss; positivity
  have hθ12 : powerLoss M ≤ 1 / 2 := by
    unfold powerLoss
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hθ1 : powerLoss M < 1 := by linarith
  have hN1 : 1 ≤ derivOrder M := by unfold derivOrder; omega
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = (((derivOrder M + 2 : ℕ) + 2 : ℝ) / powerLoss M) ^ (2 * Cb) :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Real.rpow_nonneg (by positivity) _
  have hbump : ∀ k ≤ derivOrder M + 2, ∀ s, |iteratedDeriv k bumpF s| ≤
      B ^ k * K ^ powerLoss M * bumpF s ^ (1 - powerLoss M) := fun k hk s =>
    hB ▸ cellDeriv_bump_pow hCb hcau hK1 hK hθ0 hθ12 hk s
  have hbumpN : ∀ k ≤ derivOrder M, ∀ s, |iteratedDeriv k bumpF s| ≤
      B ^ k * K ^ powerLoss M * bumpF s ^ (1 - powerLoss M) := fun k hk => hbump k (by omega)
  have ht : 1 ≤ 2 * (L : ℝ) ^ C₀ := by
    have := Real.one_le_rpow hL1' hC₀; linarith
  have hw1' : (L : ℝ) ^ (-D₂) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1' (by linarith)
  have hwm0 : 0 < shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂) :=
    mul_pos hεc0 (Real.rpow_pos_of_pos hL0' _)
  have hwle : ∀ x, shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂) ≤
      jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x := by
    intro x; unfold jitterWidth; split_ifs
    · exact le_rfl
    · exact mul_le_of_le_one_left (Real.rpow_nonneg hL0'.le _) hεc1
  have hw1 : ∀ x, jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x ≤ 1 := by
    intro x; unfold jitterWidth; split_ifs
    · nlinarith [Real.rpow_nonneg hL0'.le (-D₂)]
    · exact hw1'
  have hρ0 := cellDens_rootDens_nonneg he0
  have hρc0 : ∀ u, 0 ≤ density_rootConv (shellResp L cc.v₀ cc.E ^ 2) ν u :=
    cellDens_rootConv_nonneg he0
  have hρ1 : ∀ u, density_rootDens (shellResp L cc.v₀ cc.E ^ 2) u ≠ 0 →
      |u| ≤ shellResp L cc.v₀ cc.E ^ 2 + dstar := fun u hu => by
    by_contra h
    exact hu (cellDens_rootDens_zero he0 (by linarith [not_le.1 h]))
  have hρc : ∀ u, density_rootConv (shellResp L cc.v₀ cc.E ^ 2) ν u ≠ 0 →
      |u| ≤ shellResp L cc.v₀ cc.E ^ 2 + dstar := fun u hu => by
    by_contra h
    exact hu (cellDens_rootConv_zero he0 hsupp (not_le.1 h))
  obtain ⟨hcJ, hcL, hcS⟩ := cellDeriv_card_bounds L hL1
  have hNθ : 1 ≤ ((derivOrder M + 2 : ℕ) + 2 : ℝ) / powerLoss M := by
    rw [le_div_iff₀ hθ0]; push_cast; linarith
  have hB1 : 1 ≤ B := hB ▸ Real.one_le_rpow hNθ (by positivity)
  have hmaster := cellDeriv_master (Λ := Real.log M) (ℓ := (L : ℝ) ^ (1 / 10 : ℝ))
    (Lr := L) (M := M) (θ := powerLoss M) (B := B) (t := 2 * (L : ℝ) ^ C₀)
    (εc := shellResp L cc.v₀ cc.E) (K := K) (Cb := Cb) (C := C) (C₀ := C₀)
    (D₂ := D₂) (Db := Db) (Cν := Cν) (c₁ := c₁) (N := derivOrder M)
    hΛ (Real.rpow_nonneg hL0'.le _) hL1' hLM hΛL hM0.le
    (Real.exp_log hM0).ge hN1 (cellDeriv_N_le hΛ) rfl (by rw [hB]; push_cast; ring_nf) hCb rfl
    hC₀ hεcl hC hK1 hD₂ hDb hCν1 hc₁1 hcS hcJ hcL
  have hM' := hmaster.trans (Real.exp_le_exp.2 hscale)
  have hεΛ : ε' / 5 * transP M / Real.log M ≤ ε * transP M / Real.log M :=
    div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  have haΛ : ε' / 5 * transP M / Real.log M ≤ ε' / 5 * transP M :=
    div_le_self (by positivity) hΛ
  have hh0 : (0 : ℝ) < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hL0' _
  have hh1 : (L : ℝ) ^ (-Db) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1' (by linarith)
  obtain ⟨hth1, hth2⟩ := cellDeriv_theta_le (κ := LayerIdx (80 * L - 12)) hK1 hθ1.le he0
    he1 hwm0 hwle hw1 hh0 hh1
  have hQ1 := cellDeriv_Qs_one L M (derivOrder M) B (shellResp L cc.v₀ cc.E ^ 2)
    (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂)) ((L : ℝ) ^ (-Db))
  have hbase0 : 0 ≤ (4 * (8 * (derivOrder M : ℝ) ^ 2 * (2 * (L : ℝ) ^ C₀) ^ 2 *
      cellDeriv_Qs L M (derivOrder M) B (shellResp L cc.v₀ cc.E ^ 2)
        (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂)) ((L : ℝ) ^ (-Db)))) ^ derivOrder M := by
    have : 0 ≤ cellDeriv_Qs L M (derivOrder M) B (shellResp L cc.v₀ cc.E ^ 2)
      (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂)) ((L : ℝ) ^ (-Db)) := by linarith
    positivity
  have hBe : 1 ≤ B / shellResp L cc.v₀ cc.E ^ 2 := by rw [le_div_iff₀ he0]; linarith
  have hKe : 1 ≤ K / shellResp L cc.v₀ cc.E ^ 2 := by rw [le_div_iff₀ he0]; linarith
  have hA1 : 0 ≤ (K / (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂))) ^
      Fintype.card (punctSet L) := by positivity
  have hA3 : 0 ≤ (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12)) := by positivity
  have hR1 : 1 ≤ (B / shellResp L cc.v₀ cc.E ^ 2) ^ 2 * (K / shellResp L cc.v₀ cc.E ^ 2) *
      Cν * c₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hBe) hKe) hCν1) hc₁1
  -- the constant of the relative bounds
  have hX : (4 * (8 * (derivOrder M : ℝ) ^ 2 * (2 * (L : ℝ) ^ C₀) ^ 2 *
      cellDeriv_Qs L M (derivOrder M) B (shellResp L cc.v₀ cc.E ^ 2)
        (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂)) ((L : ℝ) ^ (-Db)))) ^ derivOrder M *
      ((∏ x, K / jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) ^ powerLoss M *
        (K / shellResp L cc.v₀ cc.E ^ 2) ^ powerLoss M *
        (∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db)) ^ powerLoss M) ≤
      Real.exp (ε' / 5 * transP M / Real.log M) := by
    refine le_trans ?_ hM'
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hth1 hbase0
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hbase0 (by positivity)) hR1
      _ = _ := by unfold cellDeriv_Qs; ring
  -- the constant of the difference bound
  have hZ : (4 * (8 * (derivOrder M : ℝ) ^ 2 * (2 * (L : ℝ) ^ C₀) ^ 2 *
      cellDeriv_Qs L M (derivOrder M) B (shellResp L cc.v₀ cc.E ^ 2)
        (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂)) ((L : ℝ) ^ (-Db)))) ^ derivOrder M *
      ((K / (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂))) ^ Fintype.card (punctSet L) *
        (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12))) *
      ((B / shellResp L cc.v₀ cc.E ^ 2) ^ 2 * (K / shellResp L cc.v₀ cc.E ^ 2) * Cν) * c₁ ≤
      Real.exp (ε' / 5 * transP M / Real.log M) := by
    refine le_trans ?_ hM'
    calc _ ≤ _ := le_mul_of_one_le_right (by positivity) hKe
      _ = _ := by unfold cellDeriv_Qs; ring
  have hbox2 : ∀ y ∈ density_plusBox L cc.v₀ cc.E ((L : ℝ) ^ (-D₁))
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E)) dstar
      (shellResp L cc.v₀ cc.E ^ 2) ((L : ℝ) ^ (-Db)), ‖y‖ ≤ 1 ∧ cellDeriv_G L M y ≤ 1 :=
    fun y hy => ⟨(hbox y hy).1, (hbox y hy).2.1⟩
  have hrel1 := cellDeriv_F_rel hL0 hM1 hεc0 ht hbr (cellDeriv_rootDens_smooth _) hρ0 he0 hρ1
    hN1 hB0 (by linarith) hθ0.le hθ1 hbumpN (fun u i hi => by
      have := cellDeriv_rootDens_rel he0 hB0 (by linarith) hbumpN u i hi
      rw [cellDeriv_norm_line] at this
      rw [← mul_assoc]; exact this) hwm0 hwle hbox2
  have hrelc := cellDeriv_F_rel hL0 hM1 hεc0 ht hbr (cellDeriv_rootConv_smooth ν he0).1 hρc0 he0
    hρc hN1 hB0 (by linarith) hθ0.le hθ1 hbumpN (fun u i hi => by
      have := cellDeriv_rootConv_rel ν he0 hB0 (by linarith) hθ0.le hθ1 hbumpN u i hi
      rw [cellDeriv_norm_line] at this
      rw [← mul_assoc]; exact this) hwm0 hwle hbox2
  have hdiff := cellDeriv_F_diff hL0 hM1 hεc0 ht hbr he0 ν hsymm hd hsupp hmom hN1 hB0 hK
    hθ0.le hθ1 hbump hwm0 hwle (Real.exp_pos _).le hs₀ hF1s hbox
  intro k hk y
  have r1 := hrel1 k hk y
  have rc := hrelc k hk y
  have d1 := hdiff k hk y
  have hpow1 := Real.rpow_nonneg (hF1z y) (1 - powerLoss M)
  have hpowc := Real.rpow_nonneg (hFcz y) (1 - powerLoss M)
  refine ⟨r1.trans (cellDeriv_fin_abs hX haΛ (hF1z y) (hF1s y) hθ0.le hθ1.le hθε hε'4
      hε'0.le hP0),
    rc.trans (cellDeriv_fin_abs hX haΛ (hFcz y) (hFcs y) hθ0.le hθ1.le hθε hε'4 hε'0.le hP0),
    d1.trans ?_,
    r1.trans (mul_le_mul_of_nonneg_right (hX.trans (Real.exp_le_exp.2 hεΛ)) hpow1),
    rc.trans (mul_le_mul_of_nonneg_right (hX.trans (Real.exp_le_exp.2 hεΛ)) hpowc)⟩
  -- the difference bound
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  have hm2 : 2 * (Cν₀ * markProb M * A) / 2 ≤ Cν * markProb M := by
    have : Cν₀ * markProb M * A ≤ Cν * markProb M * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hCνle hσ0) hAle hA0 (by positivity)
    linarith
  have hx0 : 0 ≤ Real.exp (ε' / 4 * transP M) * (shellResp L cc.v₀ cc.E ^ 2 / bumpF s₀) *
      Real.exp (-transP M + ε' * transP M) := by positivity
  have hx : Real.exp (ε' / 4 * transP M) * (shellResp L cc.v₀ cc.E ^ 2 / bumpF s₀) *
      Real.exp (-transP M + ε' * transP M) ≤
      c₁ * Real.exp (-(transP M - ε' * transP M - ε' / 4 * transP M)) := by
    have h1 : shellResp L cc.v₀ cc.E ^ 2 / bumpF s₀ ≤ c₁ :=
      (div_le_div_of_nonneg_right he1 hs₀.le).trans hc₁
    calc _ = shellResp L cc.v₀ cc.E ^ 2 / bumpF s₀ *
          Real.exp (-(transP M - ε' * transP M - ε' / 4 * transP M)) := by
          rw [mul_comm (Real.exp _) (_ / _), mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hZ0 : 0 ≤ (4 * (8 * (derivOrder M : ℝ) ^ 2 * (2 * (L : ℝ) ^ C₀) ^ 2 *
      cellDeriv_Qs L M (derivOrder M) B (shellResp L cc.v₀ cc.E ^ 2)
        (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂)) ((L : ℝ) ^ (-Db)))) ^ derivOrder M *
      ((K / (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂))) ^ Fintype.card (punctSet L) *
        (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12))) *
      ((B / shellResp L cc.v₀ cc.E ^ 2) ^ 2 * (K / shellResp L cc.v₀ cc.E ^ 2) * Cν) := by
    have : 0 ≤ Cν := by linarith
    positivity
  have hfin := cellDeriv_fin_diff hZ hZ0 haΛ hc₁1 hx0 hx hθ0.le hθ1.le hθε hε'4 hε'0.le hP0
  have hT2 : 0 ≤ (∏ x, K / jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x) ^
      powerLoss M * (∏ _q : LayerIdx (80 * L - 12), K / (L : ℝ) ^ (-Db)) ^ powerLoss M := by
    have h1 : ∀ x, 0 < jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L cc.v₀ cc.E) x :=
      fun x => lt_of_lt_of_le hwm0 (hwle x)
    exact mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun x _ =>
      div_nonneg (by linarith) (h1 x).le) _) (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ =>
      div_nonneg (by linarith) hh0.le) _)
  have hBK : 0 ≤ (B / shellResp L cc.v₀ cc.E ^ 2) ^ 2 * (K / shellResp L cc.v₀ cc.E ^ 2) := by
    positivity
  calc _ ≤ (4 * (8 * (derivOrder M : ℝ) ^ 2 * (2 * (L : ℝ) ^ C₀) ^ 2 *
      cellDeriv_Qs L M (derivOrder M) B (shellResp L cc.v₀ cc.E ^ 2)
        (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂)) ((L : ℝ) ^ (-Db)))) ^ derivOrder M *
      ((K / (shellResp L cc.v₀ cc.E * (L : ℝ) ^ (-D₂))) ^ Fintype.card (punctSet L) *
        (K / (L : ℝ) ^ (-Db)) ^ Fintype.card (LayerIdx (80 * L - 12))) *
      ((B / shellResp L cc.v₀ cc.E ^ 2) ^ 2 * (K / shellResp L cc.v₀ cc.E ^ 2) *
        (Cν * markProb M)) *
      (Real.exp (ε' / 4 * transP M) * (shellResp L cc.v₀ cc.E ^ 2 / bumpF s₀) *
        Real.exp (-transP M + ε' * transP M)) ^ (1 - powerLoss M) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0 _)
        refine mul_le_mul (mul_le_mul_of_nonneg_left hth2 hbase0) ?_ (by positivity)
          (by positivity)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hm2 hBK
    _ = markProb M * (_ * (Real.exp (ε' / 4 * transP M) *
        (shellResp L cc.v₀ cc.E ^ 2 / bumpF s₀) * Real.exp (-transP M + ε' * transP M)) ^
          (1 - powerLoss M)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin hσ0

end Fixed7

/-- (39.2): smooth versions `F₁ = p f/φ_M`, `F_c = p f_c/φ_M`, supported in the unit
box, with `F_c ≤ 1/2`, equal root marginals, and for orders up to `k_*` the absolute bounds
`e^{-P+εP}`, the difference bound `σ e^{-P+εP}` and the relative bound
`e^{εP/log M} F^{1-θ}`. -/
theorem branch_smooth {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc →
      ∃ F₁ Fc : CellCoord (cellSide M) → ℝ, (∀ n : ℕ, ContDiff ℝ n F₁) ∧
        (∀ n : ℕ, ContDiff ℝ n Fc) ∧
        (∀ᵐ y, F₁ y = markProb M * markedDens (cellSide M) D₁ D₂ Db cc y / gaussDens M y) ∧
        (∀ᵐ y, Fc y =
          markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y / gaussDens M y) ∧
        tsupport F₁ ⊆ {y | ∀ s, |y s| ≤ 1} ∧ tsupport Fc ⊆ {y | ∀ s, |y s| ≤ 1} ∧
        (∀ y, 0 ≤ F₁ y) ∧ (∀ y, 0 ≤ Fc y ∧ Fc y ≤ 1 / 2) ∧
        (∀ y, ∫ s, (F₁ (Function.update y none s) - Fc (Function.update y none s)) *
          gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0) ∧
        ∀ k : ℕ, k ≤ derivOrder M → ∀ y,
          ‖iteratedFDeriv ℝ k F₁ y‖ ≤ Real.exp (-transP M + ε * transP M) ∧
          ‖iteratedFDeriv ℝ k Fc y‖ ≤ Real.exp (-transP M + ε * transP M) ∧
          ‖iteratedFDeriv ℝ k (F₁ - Fc) y‖ ≤
            markProb M * Real.exp (-transP M + ε * transP M) ∧
          ‖iteratedFDeriv ℝ k F₁ y‖ ≤
            Real.exp (ε * transP M / Real.log M) * F₁ y ^ (1 - powerLoss M) ∧
          ‖iteratedFDeriv ℝ k Fc y‖ ≤
            Real.exp (ε * transP M / Real.log M) * Fc y ^ (1 - powerLoss M) := by
  intro ε hε
  obtain ⟨K, hK1, hK⟩ := cellDens_bumpF_sup
  obtain ⟨Cb, hCb, hcau⟩ := bump_cauchy
  obtain ⟨Cν₀, hCν0, hCνf⟩ := cellDens_totalShift_facts hχ
  obtain ⟨L₀, hbr⟩ := branch_bounds C₀ D₁ D₂ hC₀ hD₁ hD₂
  obtain ⟨s₀, hs₀⟩ := cellDeriv_bump_pos
  obtain ⟨Cν, hCνd⟩ : ∃ x : ℝ, x = max Cν₀ 1 := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ x : ℝ, x = max 1 (1 / bumpF s₀) := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ x : ℝ, x = min (ε / 4) (1 / 8) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min (by linarith) (by norm_num)
  have hε'4 : ε' ≤ ε / 4 := hε' ▸ min_le_left _ _
  have hε'1 : ε' ≤ 1 / 2 := by have := hε' ▸ min_le_right (ε / 4) (1 / 8); linarith
  have hCs : 0 < cellDeriv_Cs Cb C C₀ D₂ Db K Cν c₁ := by
    have : 1 ≤ Cν := hCνd ▸ le_max_right _ _
    have : 1 ≤ c₁ := hc₁ ▸ le_max_left _ _
    unfold cellDeriv_Cs; linarith
  obtain ⟨Kt, hKt⟩ : ∃ x : ℝ, x = 4 * C + 9 / c + 11534 := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ := cellDens_ev_free L₀ hCν0 hCs hε'0 hε'1
  obtain ⟨M₂, hM₂⟩ := cellDens_ev_Y (Kt := Kt) hε'0
  obtain ⟨M₃, hM₃⟩ := cellDens_transP_ge_two_eventually
  obtain ⟨M₄, hM₄⟩ := cellDeriv_ev_small (Kt := Kt) hε
  obtain ⟨M₅, hM₅⟩ := density_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb ε' hε'0
  refine ⟨max (max M₁ M₂) (max M₃ (max M₄ M₅)), fun M hM cc hadm => ?_⟩
  have hMM₁ : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMM₂ : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMM₃ : M₃ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMM₄ : M₄ ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMM₅ : M₅ ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  obtain ⟨h2π, hL₀, hLM, hΛ, hσA, hσd, hscale⟩ := hM₁ M hMM₁
  have hP2 : 2 ≤ transP M := hM₃ M hMM₃
  obtain ⟨hM0, hYk, hθε⟩ := hM₄ M hMM₄
  have hYq := hM₂ M hMM₂
  obtain ⟨-, -, hdb⟩ := hM₅ M hMM₅ cc hadm
  have hM1 : 1 ≤ M := by have := Real.two_le_pi; linarith
  have hL1 : 1 ≤ cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hL1' : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hL1
  have hL0 : 0 < cellSide M := hL1
  have hL0' : (0 : ℝ) < cellSide M := by linarith
  have hεc0 : 0 < shellResp (cellSide M) cc.v₀ cc.E :=
    lt_of_lt_of_le (Real.exp_pos _) hadm.resp_lower
  have hεc1 : shellResp (cellSide M) cc.v₀ cc.E ≤ 1 :=
    hadm.resp_upper.trans (Real.exp_le_one_iff.2 (by
      have : 0 ≤ c * (cellSide M : ℝ) ^ (1 / 10 : ℝ) :=
        mul_nonneg hc.le (Real.rpow_nonneg hL0'.le _)
      linarith))
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM0 _
  have hA1 : shiftCut M ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hd : 0 < totalCut M := Real.rpow_pos_of_pos hM0 _
  obtain ⟨hprob, hsymm, hsupp, hmom⟩ := hCνf cc.n cc.b (markProb M) (shiftCut M) (totalCut M)
    hA hd hadm.strengths.le hσA hσd
  have : IsProbabilityMeasure (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b) := hprob
  obtain ⟨a₀, hdata⟩ := hadm.data
  have hcb := hbr (cellSide M) hL₀ cc.v₀ cc.E hdata.unit hdata.inv_le
  have he0 : 0 < shellResp (cellSide M) cc.v₀ cc.E ^ 2 := pow_pos hεc0 2
  have he1 : shellResp (cellSide M) cc.v₀ cc.E ^ 2 ≤ 1 := pow_le_one₀ hεc0.le hεc1
  have ht : 1 ≤ 2 * (cellSide M : ℝ) ^ C₀ := by
    have := Real.one_le_rpow hL1' hC₀; linarith
  have hbr3 : ∀ υ ζ, |υ| ≤ (cellSide M : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth (cellSide M) ((cellSide M : ℝ) ^ (-D₂))
        (shellResp (cellSide M) cc.v₀ cc.E) x) →
      IsUnit (cellMat (cellSide M) (branchPot (cellSide M) cc.v₀ υ ζ) cc.E).det ∧
      resOpLe (cellMat (cellSide M) (branchPot (cellSide M) cc.v₀ υ ζ) cc.E)⁻¹
        (2 * (cellSide M : ℝ) ^ C₀) ∧
      |calRoot (cellSide M) (branchPot (cellSide M) cc.v₀ υ ζ) cc.E -
        calRoot (cellSide M) cc.v₀ cc.E| ≤ 2 * shellResp (cellSide M) cc.v₀ cc.E :=
    fun υ ζ h1 h2 => ⟨(hcb υ ζ h1 h2).1, (hcb υ ζ h1 h2).2.1, (hcb υ ζ h1 h2).2.2.2.2.1⟩
  have hD₂0 : 0 ≤ D₂ := by linarith
  have hw1' : (cellSide M : ℝ) ^ (-D₂) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1' (by linarith)
  have hwm0 : 0 < shellResp (cellSide M) cc.v₀ cc.E * (cellSide M : ℝ) ^ (-D₂) :=
    mul_pos hεc0 (Real.rpow_pos_of_pos hL0' _)
  have hwle : ∀ x, shellResp (cellSide M) cc.v₀ cc.E * (cellSide M : ℝ) ^ (-D₂) ≤
      jitterWidth (cellSide M) ((cellSide M : ℝ) ^ (-D₂))
        (shellResp (cellSide M) cc.v₀ cc.E) x := by
    intro x; unfold jitterWidth; split_ifs
    · rw [mul_comm]
    · exact mul_le_of_le_one_left (Real.rpow_nonneg hL0'.le _) hεc1
  have hw1 : ∀ x, jitterWidth (cellSide M) ((cellSide M : ℝ) ^ (-D₂))
      (shellResp (cellSide M) cc.v₀ cc.E) x ≤ 1 := by
    intro x; unfold jitterWidth; split_ifs
    · nlinarith [Real.rpow_nonneg hL0'.le (-D₂)]
    · exact hw1'
  have hw0 : ∀ x, 0 < jitterWidth (cellSide M) ((cellSide M : ℝ) ^ (-D₂))
      (shellResp (cellSide M) cc.v₀ cc.E) x := fun x => lt_of_lt_of_le hwm0 (hwle x)
  have hD₁5 : (cellSide M : ℝ) ^ (-D₁) ≤ (cellSide M : ℝ) ^ (-(5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
  have hD₂5 : (cellSide M : ℝ) ^ (-D₂) ≤ (cellSide M : ℝ) ^ (-(5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
  have hYb : ∀ y ∈ density_plusBox (cellSide M) cc.v₀ cc.E ((cellSide M : ℝ) ^ (-D₁))
      (jitterWidth (cellSide M) ((cellSide M : ℝ) ^ (-D₂)) (shellResp (cellSide M) cc.v₀ cc.E))
      (totalCut M) (shellResp (cellSide M) cc.v₀ cc.E ^ 2) ((cellSide M : ℝ) ^ (-Db)),
      ∑ s, y s ^ 2 ≤ Kt * M ^ (-(3 / 200 : ℝ)) := fun y hy => by
    rw [hKt]
    exact (cellDens_sqNorm_le hL1 cc.v₀ cc.E hεc1 hεc0.le (Real.rpow_nonneg hL0'.le _) hD₁5
      hD₂5 hy).trans (cellDens_Ysq_le hc hDb hM1 cc hadm)
  have hsq : ∀ y : CellCoord (cellSide M), ∑ s, y s ^ 2 ≤ 1 → ∀ s, |y s| ≤ 1 := by
    intro y hy s
    exact sq_le_one_iff_abs_le_one _ |>.1 ((Finset.single_le_sum (fun i _ => sq_nonneg (y i))
      (Finset.mem_univ s)).trans hy)
  have hbox : ∀ y ∈ density_plusBox (cellSide M) cc.v₀ cc.E ((cellSide M : ℝ) ^ (-D₁))
      (jitterWidth (cellSide M) ((cellSide M : ℝ) ^ (-D₂)) (shellResp (cellSide M) cc.v₀ cc.E))
      (totalCut M) (shellResp (cellSide M) cc.v₀ cc.E ^ 2) ((cellSide M : ℝ) ^ (-Db)),
      ‖y‖ ≤ 1 ∧ cellDeriv_G (cellSide M) M y ≤ 1 ∧
        Real.exp (M / 2 * y none ^ 2) ≤ Real.exp (ε' / 4 * transP M) := by
    intro y hy
    have h1 := hYb y hy
    have hq : M / 2 * ∑ s, y s ^ 2 ≤ ε' / 4 * transP M :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hYq
    have hs := hsq y (h1.trans hYk)
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => by
      rw [Real.norm_eq_abs]; exact hs s, ?_, ?_⟩
    · rw [cellDeriv_G_eq _ hM0]
      have hg := cellDens_gaussDens_ge h2π y
      have hgi : (gaussDens M y)⁻¹ ≤ Real.exp (M / 2 * ∑ s, y s ^ 2) := by
        have := inv_anti₀ (Real.exp_pos _) hg
        rwa [Real.exp_neg, inv_inv] at this
      unfold markProb
      calc Real.exp (-transP M) * (gaussDens M y)⁻¹ ≤
            Real.exp (-transP M) * Real.exp (M / 2 * ∑ s, y s ^ 2) :=
          mul_le_mul_of_nonneg_left hgi (Real.exp_pos _).le
        _ = Real.exp (-transP M + M / 2 * ∑ s, y s ^ 2) := (Real.exp_add _ _).symm
        _ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    · refine Real.exp_le_exp.2 (le_trans ?_ hq)
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => sq_nonneg (y i))
        (Finset.mem_univ none)) (by positivity)
  have hbrR : ∀ υ ζ, |υ| ≤ (cellSide M : ℝ) ^ (-D₁) →
      (∀ x, |ζ x| ≤ jitterWidth (cellSide M) ((cellSide M : ℝ) ^ (-D₂))
        (shellResp (cellSide M) cc.v₀ cc.E) x) →
      |calRoot (cellSide M) (branchPot (cellSide M) cc.v₀ υ ζ) cc.E -
        calRoot (cellSide M) cc.v₀ cc.E| ≤ 2 * shellResp (cellSide M) cc.v₀ cc.E :=
    fun υ ζ h1 h2 => (hcb υ ζ h1 h2).2.2.2.2.1
  have hρ1 : ∀ u, density_rootDens (shellResp (cellSide M) cc.v₀ cc.E ^ 2) u ≠ 0 →
      |u| ≤ shellResp (cellSide M) cc.v₀ cc.E ^ 2 + totalCut M := fun u hu => by
    by_contra h
    exact hu (cellDens_rootDens_zero he0 (by linarith [not_le.1 h]))
  have hρc : ∀ u, density_rootConv (shellResp (cellSide M) cc.v₀ cc.E ^ 2)
      (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b) u ≠ 0 →
      |u| ≤ shellResp (cellSide M) cc.v₀ cc.E ^ 2 + totalCut M := fun u hu => by
    by_contra h
    exact hu (cellDens_rootConv_zero he0 hsupp (not_le.1 h))
  have htsupp : ∀ ρ : ℝ → ℝ,
      (∀ u, ρ u ≠ 0 → |u| ≤ shellResp (cellSide M) cc.v₀ cc.E ^ 2 + totalCut M) →
      tsupport (cellDeriv_F (cellSide M) M cc D₁ D₂ Db ρ) ⊆ {y | ∀ s, |y s| ≤ 1} := by
    intro ρ hρ
    refine (closure_minimal (t := {y : CellCoord (cellSide M) | ∑ s, y s ^ 2 ≤ 1}) ?_ ?_).trans
      fun y hy => hsq y hy
    · intro y hy
      exact (hYb y (cellDeriv_F_mem hL0 hεc0 hbrR hρ hy)).trans hYk
    · exact isClosed_le (continuous_finsetSum _ fun s _ => (continuous_apply s).pow 2)
        continuous_const
  have hsm : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ →
      ContDiff ℝ ∞ (cellDeriv_F (cellSide M) M cc D₁ D₂ Db ρ) := fun ρ hρ =>
    cellDeriv_four_smooth (cellDeriv_G_smooth _ _)
      (cellDeriv_kJ_smooth _ _ (Real.rpow_pos_of_pos hL0' _) hw0) hρ
      (cellDeriv_kL_smooth cc.fr (Real.rpow_pos_of_pos hL0' _)) (cellDeriv_Z_closed _ _ _ _)
      (cellDeriv_kJ_Z _ _ _ hw0) (by
        rintro z ⟨υ, ζ, hυ, hζ, rfl⟩
        exact (hcb υ ζ hυ hζ).1)
  have hF0 : ∀ ρ : ℝ → ℝ, (∀ u, 0 ≤ ρ u) → ∀ y, 0 ≤ cellDeriv_F (cellSide M) M cc D₁ D₂ Db ρ y :=
    fun ρ hρ y => mul_nonneg (mul_nonneg (mul_nonneg (cellDeriv_G_nonneg _ _ _)
      (cellDeriv_kJ_nonneg _ _ _ hw0 _)) (hρ _))
      (cellDeriv_kL_nonneg _ (Real.rpow_pos_of_pos hL0' _) _)
  have hρ0 := cellDens_rootDens_nonneg he0
  have hρc0 : ∀ u, 0 ≤ density_rootConv (shellResp (cellSide M) cc.v₀ cc.E ^ 2)
      (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b) u := cellDens_rootConv_nonneg he0
  have hs1 := hsm _ (cellDeriv_rootDens_smooth (shellResp (cellSide M) cc.v₀ cc.E ^ 2))
  have hsc := hsm _ (cellDeriv_rootConv_smooth (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b)
    he0).1
  obtain ⟨hae1, haec⟩ := cellDeriv_F_ae (cc := cc) (D₁ := D₁) (D₂ := D₂) (Db := Db) hL0 hM0 χ
    hεc0
  have hg : ∀ y : CellCoord (cellSide M), 0 < gaussDens M y := fun y =>
    lt_of_lt_of_le (Real.exp_pos _) (cellDens_gaussDens_ge h2π y)
  have hσ0 : 0 ≤ markProb M := (Real.exp_pos _).le
  have hsum : ∀ y, cellDeriv_F (cellSide M) M cc D₁ D₂ Db
      (density_rootDens (shellResp (cellSide M) cc.v₀ cc.E ^ 2)) y +
      cellDeriv_F (cellSide M) M cc D₁ D₂ Db (density_rootConv
        (shellResp (cellSide M) cc.v₀ cc.E ^ 2) (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b))
        y ≤ Real.exp (-transP M + ε' * transP M) := by
    refine cellDeriv_le_of_ae (μ := volume) (hs1.continuous.add hsc.continuous) continuous_const ?_
    filter_upwards [hae1, haec, hdb] with y h1 h2 h3
    rw [h1, h2, ← add_div, div_le_iff₀ (hg y), ← mul_add]
    calc markProb M * (markedDens (cellSide M) D₁ D₂ Db cc y +
          completedDens (cellSide M) χ M D₁ D₂ Db cc y) ≤
          markProb M * (Real.exp (ε' * transP M) * gaussDens M y) :=
        mul_le_mul_of_nonneg_left h3.1 hσ0
      _ = Real.exp (-transP M + ε' * transP M) * gaussDens M y := by
        unfold markProb; rw [Real.exp_add]; ring
  have hhalf : ∀ y, cellDeriv_F (cellSide M) M cc D₁ D₂ Db (density_rootConv
        (shellResp (cellSide M) cc.v₀ cc.E ^ 2) (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b))
        y ≤ 1 / 2 := by
    refine cellDeriv_le_of_ae (μ := volume) hsc.continuous continuous_const ?_
    filter_upwards [haec, hdb] with y h2 h3
    rw [h2, div_le_iff₀ (hg y)]
    linarith [h3.2.2.1]
  have hF1s : ∀ y, cellDeriv_F (cellSide M) M cc D₁ D₂ Db
      (density_rootDens (shellResp (cellSide M) cc.v₀ cc.E ^ 2)) y ≤
      Real.exp (-transP M + ε' * transP M) := fun y => by
    linarith [hsum y, hF0 _ hρc0 y]
  have hFcs : ∀ y, cellDeriv_F (cellSide M) M cc D₁ D₂ Db (density_rootConv
        (shellResp (cellSide M) cc.v₀ cc.E ^ 2) (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b))
        y ≤ Real.exp (-transP M + ε' * transP M) := fun y => by
    linarith [hsum y, hF0 _ hρ0 y]
  have hCν1 : 1 ≤ Cν := hCνd ▸ le_max_right _ _
  have hc₁1 : 1 ≤ c₁ := hc₁ ▸ le_max_left _ _
  refine ⟨_, _, fun n => contDiff_infty.1 hs1 n, fun n => contDiff_infty.1 hsc n, hae1, haec,
    htsupp _ hρ1, htsupp _ hρc, hF0 _ hρ0, fun y => ⟨hF0 _ hρc0 y, hhalf y⟩,
    fun y => cellDeriv_F_marginal hM0 he0 _ y, ?_⟩
  exact cellDeriv_core_deriv hL1 hM1 hΛ hLM (cellDeriv_log_le_L2 hM0) (by linarith) hεc0 hεc1
    hadm.resp_lower hC hC₀ (by linarith) (by linarith) hK1 hK hCb hcau hs₀
    (hc₁ ▸ le_max_right _ _) hc₁1 hCν1 (hCνd ▸ le_max_left _ _) hε'0 hε'4 hε'1 hθε hscale hbr3
    _ hsymm hd.le hsupp hA1 hmom hCν0 hA.le hbox hF1s hFcs (hF0 _ hρ0) (hF0 _ hρc0)

end Anderson2D.Sampling
