module

public import Anderson2D.Boundary.ShellMatrix
public import Anderson2D.Transmission.Resonant.Concat

/-!
# Lower transmission through a resonant cell, §38.2.4

The claim of §37.5.1 as a hypothesis for fixed constants, and the lower bound (38.23) on the
squared transmission amplitude averaged over the shift and the jitter, for a fixed exterior on the
retained boundary event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

/-- The conclusion of the claim of §37.5.1 for fixed `C₁, L₁`. -/
def ShellPathHyp (δ C₀ κ' Kd C₁ : ℝ) (L₁ : ℕ) : Prop :=
  ∀ L : ℕ, L₁ ≤ L → ∀ (e : ℝ) (A : Matrix (punctSet L) (punctSet L) ℂ),
    IsShellMatrix L C₀ κ' Kd e A → ∀ x y : punctSet L, (x : Plane) ∈ farShell L →
    (y : Plane) ∈ farShell L → ∃ s : ℕ, (s : ℝ) ≤ C₁ * (L : ℝ) ^ δ ∧
      IsGammaPath A⁻¹ ((L : ℝ) ^ (-C₁)) (fun p => (p : Plane) ∉ coreSet L) x y s

/-! ### Euclidean norms and operator bounds -/

section Norms

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- The Euclidean norm is the norm of `EuclideanSpace ℂ ι`. -/
private theorem transmission_nrm_eq (u : ι → ℂ) :
    shellMatrix_nrm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [shellMatrix_nrm]

private theorem transmission_nrm_nonneg (u : ι → ℂ) : 0 ≤ shellMatrix_nrm u :=
  Real.sqrt_nonneg _

private theorem transmission_nrm_sq (u : ι → ℂ) : shellMatrix_nrm u ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem transmission_nrm_add (u v : ι → ℂ) :
    shellMatrix_nrm (u + v) ≤ shellMatrix_nrm u + shellMatrix_nrm v := by
  simp only [transmission_nrm_eq]
  exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v)

private theorem transmission_nrm_smul (c : ℂ) (u : ι → ℂ) :
    shellMatrix_nrm (c • u) = ‖c‖ * shellMatrix_nrm u := by
  simp only [transmission_nrm_eq]
  rw [← norm_smul]
  rfl

private theorem transmission_nrm_neg (u : ι → ℂ) : shellMatrix_nrm (-u) = shellMatrix_nrm u := by
  have := transmission_nrm_smul (-1 : ℂ) u
  simpa using this

private theorem transmission_nrm_sub (u v : ι → ℂ) :
    shellMatrix_nrm (u - v) ≤ shellMatrix_nrm u + shellMatrix_nrm v := by
  have := transmission_nrm_add u (-v)
  rwa [transmission_nrm_neg, ← sub_eq_add_neg] at this

private theorem transmission_nrm_eq_zero {u : ι → ℂ} (h : shellMatrix_nrm u = 0) : u = 0 := by
  rw [transmission_nrm_eq, norm_eq_zero] at h
  have := congrArg WithLp.ofLp h
  simpa using this

private theorem transmission_entry_le (u : ι → ℂ) (i : ι) : ‖u i‖ ≤ shellMatrix_nrm u := by
  have h : ‖u i‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have := Real.abs_le_sqrt h
  rwa [abs_of_nonneg (norm_nonneg _)] at this

private theorem transmission_dot_le (u v : ι → ℂ) :
    ‖u ⬝ᵥ v‖ ≤ shellMatrix_nrm u * shellMatrix_nrm v := by
  calc ‖u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The norm of a vector on `ι ⊕ κ` squared is the sum of the two squared norms. -/
private theorem transmission_nrm_elim_sq (x : ι → ℂ) (y : κ → ℂ) :
    shellMatrix_nrm (Sum.elim x y) ^ 2 = shellMatrix_nrm x ^ 2 + shellMatrix_nrm y ^ 2 := by
  rw [transmission_nrm_sq, transmission_nrm_sq, transmission_nrm_sq, Fintype.sum_sum_type]
  simp

private theorem transmission_nrm_elim_le (x : ι → ℂ) (y : κ → ℂ) :
    shellMatrix_nrm (Sum.elim x y) ≤ shellMatrix_nrm x + shellMatrix_nrm y := by
  have h := transmission_nrm_elim_sq x y
  have hx := transmission_nrm_nonneg x
  have hy := transmission_nrm_nonneg y
  have hz := transmission_nrm_nonneg (Sum.elim x y)
  nlinarith

private theorem transmission_nrm_inl_le (u : ι ⊕ κ → ℂ) :
    shellMatrix_nrm (u ∘ Sum.inl) ≤ shellMatrix_nrm u := by
  have h := transmission_nrm_elim_sq (u ∘ Sum.inl) (u ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at h
  have := transmission_nrm_nonneg (u ∘ Sum.inr)
  have := transmission_nrm_nonneg (u ∘ Sum.inl)
  have := transmission_nrm_nonneg u
  nlinarith

private theorem transmission_nrm_inr_le (u : ι ⊕ κ → ℂ) :
    shellMatrix_nrm (u ∘ Sum.inr) ≤ shellMatrix_nrm u := by
  have h := transmission_nrm_elim_sq (u ∘ Sum.inl) (u ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at h
  have := transmission_nrm_nonneg (u ∘ Sum.inr)
  have := transmission_nrm_nonneg (u ∘ Sum.inl)
  have := transmission_nrm_nonneg u
  nlinarith

private theorem transmission_Op_mul {M : Matrix ι κ ℂ} {M' : Matrix κ ρ ℂ} {t t' : ℝ}
    (ht : 0 ≤ t) (h : shellMatrix_Op M t) (h' : shellMatrix_Op M' t') :
    shellMatrix_Op (M * M') (t * t') := by
  intro u
  rw [← Matrix.mulVec_mulVec]
  calc shellMatrix_nrm (M *ᵥ (M' *ᵥ u)) ≤ t * shellMatrix_nrm (M' *ᵥ u) := h _
    _ ≤ t * (t' * shellMatrix_nrm u) := mul_le_mul_of_nonneg_left (h' u) ht
    _ = t * t' * shellMatrix_nrm u := by ring

private theorem transmission_Op_mono {M : Matrix ι κ ℂ} {t t' : ℝ} (h : shellMatrix_Op M t)
    (htt : t ≤ t') : shellMatrix_Op M t' := fun u =>
  (h u).trans (mul_le_mul_of_nonneg_right htt (transmission_nrm_nonneg u))

/-- An operator bound bounds every entry. -/
private theorem transmission_Op_entry {M : Matrix ι κ ℂ} {t : ℝ}
    (h : shellMatrix_Op M t) (i : ι) (j : κ) : ‖M i j‖ ≤ t := by
  classical
  have h1 := h (Pi.single j 1)
  have h2 : shellMatrix_nrm (Pi.single j (1 : ℂ) : κ → ℂ) = 1 := by
    rw [shellMatrix_nrm]
    have : ∑ k, ‖(Pi.single j (1 : ℂ) : κ → ℂ) k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp
    rw [this, Real.sqrt_one]
  rw [h2, mul_one] at h1
  refine le_trans ?_ h1
  have := transmission_entry_le (M *ᵥ Pi.single j 1) i
  simpa [Matrix.mulVec_single_one] using this

/-- `resOpLe` with a nonnegative bound is an operator bound. -/
private theorem transmission_Op_of_res {M : Matrix ι ι ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : resOpLe M t) : shellMatrix_Op M t := by
  intro u
  have h1 := h u
  rw [← transmission_nrm_sq, ← transmission_nrm_sq] at h1
  have := transmission_nrm_nonneg (M *ᵥ u)
  have := transmission_nrm_nonneg u
  nlinarith [mul_nonneg ht (transmission_nrm_nonneg u)]

private theorem transmission_Op_diag [DecidableEq ι] (d : ι → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ i, ‖d i‖ ≤ t) : shellMatrix_Op (Matrix.diagonal d) t := by
  intro u
  have h1 : shellMatrix_nrm (Matrix.diagonal d *ᵥ u) ^ 2 ≤ (t * shellMatrix_nrm u) ^ 2 := by
    rw [mul_pow, transmission_nrm_sq, transmission_nrm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (transmission_nrm_nonneg _)
    (mul_nonneg ht (transmission_nrm_nonneg _)) two_ne_zero).1 h1

end Norms
/-! ### Inverses from lower bounds, perturbation and complexification -/

section Inverses

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A lower bound `‖u‖ ≤ c ‖M u‖` makes `M` invertible with `‖M⁻¹‖ ≤ c`. -/
private theorem transmission_inv_of_lower {M : Matrix ι ι ℂ} {c : ℝ}
    (h : ∀ u, shellMatrix_nrm u ≤ c * shellMatrix_nrm (M *ᵥ u)) :
    IsUnit M.det ∧ shellMatrix_Op M⁻¹ c := by
  have hinj : Function.Injective M.mulVec := by
    intro u v huv
    have h1 := h (u - v)
    rw [Matrix.mulVec_sub, huv, sub_self] at h1
    have h0 : shellMatrix_nrm (0 : ι → ℂ) = 0 := by simp [shellMatrix_nrm]
    rw [h0, mul_zero] at h1
    exact sub_eq_zero.1 (transmission_nrm_eq_zero (le_antisymm h1 (transmission_nrm_nonneg _)))
  have hu : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  refine ⟨hu, fun v => ?_⟩
  have := h (M⁻¹ *ᵥ v)
  rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at this

/-- The resolvent identity `K'⁻¹ - K⁻¹ = K'⁻¹ (K - K') K⁻¹`. -/
private theorem transmission_resolvent {K K' : Matrix ι ι ℂ} (hK : IsUnit K.det)
    (hK' : IsUnit K'.det) : K'⁻¹ - K⁻¹ = K'⁻¹ * (K - K') * K⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK,
    Matrix.mul_one, Matrix.nonsing_inv_mul _ hK', Matrix.one_mul]

/-- Perturbation: `‖K⁻¹‖ ≤ Λ`, `‖D‖ ≤ δ`, `δΛ ≤ 1/2` give `K + D` invertible with
`‖(K + D)⁻¹‖ ≤ 2Λ`. -/
private theorem transmission_perturb {K D : Matrix ι ι ℂ} {Λ δ : ℝ} (hK : IsUnit K.det)
    (hKi : shellMatrix_Op K⁻¹ Λ) (hD : shellMatrix_Op D δ) (hΛ : 0 ≤ Λ) (hδΛ : δ * Λ ≤ 1 / 2) :
    IsUnit (K + D).det ∧ shellMatrix_Op (K + D)⁻¹ (2 * Λ) := by
  refine transmission_inv_of_lower fun u => ?_
  have h1 : shellMatrix_nrm u ≤ Λ * shellMatrix_nrm (K *ᵥ u) := by
    have := hKi (K *ᵥ u)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec] at this
  have h2 : K *ᵥ u = (K + D) *ᵥ u - D *ᵥ u := by rw [Matrix.add_mulVec]; abel
  have h3 := transmission_nrm_sub ((K + D) *ᵥ u) (D *ᵥ u)
  rw [← h2] at h3
  have h4 := hD u
  have h5 : Λ * shellMatrix_nrm (K *ᵥ u) ≤
      Λ * shellMatrix_nrm ((K + D) *ᵥ u) + Λ * (δ * shellMatrix_nrm u) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h3.trans (by linarith)) hΛ
  nlinarith [transmission_nrm_nonneg u]

omit [DecidableEq ι] in
/-- The squared norm of the complexification splits into real and imaginary parts. -/
private theorem transmission_map_sq (M : Matrix κ ι ℝ) (u : ι → ℂ) :
    ∑ i, ‖((M.map fun t : ℝ => (t : ℂ)) *ᵥ u) i‖ ^ 2 =
      (∑ i, (M *ᵥ fun j => (u j).re) i ^ 2) + ∑ i, (M *ᵥ fun j => (u j).im) i ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((M.map fun t : ℝ => (t : ℂ)) *ᵥ u) i = ((M *ᵥ fun j => (u j).re) i : ℂ) +
      ((M *ᵥ fun j => (u j).im) i : ℂ) * Complex.I := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (u j)]
    ring
  rw [hre]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

omit [DecidableEq ι] in
private theorem transmission_sq_re_im (u : ι → ℂ) :
    ∑ j, ‖u j‖ ^ 2 = (∑ j, (u j).re ^ 2) + ∑ j, (u j).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

omit [DecidableEq ι] in
/-- A real upper quadratic bound passes to the complexification. -/
private theorem transmission_map_upper (M : Matrix κ ι ℝ) {c : ℝ}
    (h : ∀ v : ι → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ c * ∑ j, v j ^ 2) (u : ι → ℂ) :
    ∑ i, ‖((M.map fun t : ℝ => (t : ℂ)) *ᵥ u) i‖ ^ 2 ≤ c * ∑ j, ‖u j‖ ^ 2 := by
  rw [transmission_map_sq, transmission_sq_re_im, mul_add]
  exact add_le_add (h _) (h _)

omit [DecidableEq ι] in
/-- A real lower quadratic bound passes to the complexification. -/
private theorem transmission_map_lower (M : Matrix κ ι ℝ) {c : ℝ}
    (h : ∀ v : ι → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, (M *ᵥ v) i ^ 2) (u : ι → ℂ) :
    c * ∑ j, ‖u j‖ ^ 2 ≤ ∑ i, ‖((M.map fun t : ℝ => (t : ℂ)) *ᵥ u) i‖ ^ 2 := by
  rw [transmission_map_sq, transmission_sq_re_im, mul_add]
  exact add_le_add (h _) (h _)

omit [DecidableEq ι] in
/-- A real `resOpLe` bound gives an operator bound of the complexification. -/
private theorem transmission_Op_map_res {M : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : resOpLe M t) : shellMatrix_Op (M.map fun s : ℝ => (s : ℂ)) t := by
  refine transmission_Op_of_res ht fun u => ?_
  refine transmission_map_upper M (fun v => ?_) u
  have := h v
  simpa [Real.norm_eq_abs, sq_abs] using this

end Inverses
/-! ### Measurability of inverse entries -/

section Measurable

variable {α n 𝕜 : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] [Field 𝕜]
  [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableInv 𝕜]

omit [MeasurableInv 𝕜] in
private theorem transmission_measurable_det {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) : Measurable fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a measurable matrix family are measurable. -/
private theorem transmission_measurable_inv {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (i j : n) : Measurable fun a => (M a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (transmission_measurable_det hM).inv.mul (transmission_measurable_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

/-- The entries of `M⁻¹ v` are measurable. -/
private theorem transmission_measurable_inv_mulVec {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (v : n → 𝕜) (i : n) :
    Measurable fun a => ((M a)⁻¹ *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (transmission_measurable_inv hM i j).mul_const _

end Measurable
/-! ### The bump law of §38.2.2 -/

section Bump

private theorem transmission_bumpF_cont : Continuous bumpF :=
  (bumpF_spec.2.2.2 0).continuous

private theorem transmission_bumpF_supp : HasCompactSupport bumpF :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun y hy => by
    refine bumpF_spec.2.2.1 y ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- `F_*` is largest at `0`. -/
private theorem transmission_bumpF_le (y : ℝ) : bumpF y ≤ bumpF 0 := by
  unfold bumpF
  refine div_le_div_of_nonneg_right ?_ (integral_nonneg fun z => expNegInvGlue.nonneg _)
  exact expNegInvGlue.monotone (by nlinarith [sq_nonneg y])

/-- The bump law of positive half-width is a probability law. -/
private theorem transmission_bumpLaw_prob {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (bumpLaw w) := by
  constructor
  have hint : Integrable (fun y => bumpF (y / w) / w) := by
    have h1 : Integrable bumpF :=
      transmission_bumpF_cont.integrable_of_hasCompactSupport transmission_bumpF_supp
    exact (h1.comp_div hw.ne').div_const _
  have hnn : 0 ≤ᵐ[volume] fun y => bumpF (y / w) / w :=
    Filter.Eventually.of_forall fun y => div_nonneg (bumpF_spec.2.1 _) hw.le
  rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
    Measure.integral_comp_div (fun y => bumpF y) w, bumpF_spec.1, abs_of_pos hw]
  simp [hw.ne']

/-- The bump law of half-width `w` gives no mass outside the interval from `-w` to `w`. -/
private theorem transmission_bumpLaw_compl {w : ℝ} (hw : 0 < w) :
    bumpLaw w (Set.Icc (-w) w)ᶜ = 0 := by
  rw [bumpLaw, withDensity_apply _ measurableSet_Icc.compl]
  refine (setLIntegral_congr_fun measurableSet_Icc.compl fun y hy => ?_).trans (lintegral_zero)
  rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
  have : 1 ≤ |y / w| := by
    rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
    rcases hy with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simp [bumpF_spec.2.2.1 _ this]

/-- The bump law of an interval of length `2ℓ` is at most `2ℓ (F_*(0) + 1)/w`. -/
private theorem transmission_bumpLaw_Icc {w : ℝ} (hw : 0 < w) (c ℓ : ℝ) :
    bumpLaw w (Set.Icc (c - ℓ) (c + ℓ)) ≤ ENNReal.ofReal ((bumpF 0 + 1) * (2 * ℓ) / w) := by
  rw [bumpLaw, withDensity_apply _ measurableSet_Icc]
  calc ∫⁻ y in Set.Icc (c - ℓ) (c + ℓ), ENNReal.ofReal (bumpF (y / w) / w)
      ≤ ∫⁻ _ in Set.Icc (c - ℓ) (c + ℓ), ENNReal.ofReal ((bumpF 0 + 1) / w) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by linarith [transmission_bumpF_le (y / w)]) hw.le)
    _ = ENNReal.ofReal ((bumpF 0 + 1) / w) * ENNReal.ofReal (2 * ℓ) := by
        rw [setLIntegral_const, Real.volume_Icc]
        ring_nf
    _ = ENNReal.ofReal ((bumpF 0 + 1) * (2 * ℓ) / w) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (by linarith [bumpF_spec.2.1 0]) hw.le)]
        ring_nf

end Bump
/-! ### One jitter: the Möbius update of §38.2.4 -/

section Mobius

/-- `1/2 ≤ ‖1 + tγ‖ ≤ 3/2` when `|t| ‖γ‖ ≤ 1/2`. -/
private theorem transmission_one_add {t w : ℝ} {γ : ℂ} (ht : |t| ≤ w) (hγ : w * ‖γ‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖1 + (t : ℂ) * γ‖ ∧ ‖1 + (t : ℂ) * γ‖ ≤ 3 / 2 := by
  have h1 : ‖(t : ℂ) * γ‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) hγ
  constructor
  · have h2 : ‖(1 : ℂ)‖ ≤ ‖1 + (t : ℂ) * γ‖ + ‖(t : ℂ) * γ‖ := by
      have := norm_sub_le (1 + (t : ℂ) * γ) ((t : ℂ) * γ)
      simpa using this
    rw [norm_one] at h2
    linarith
  · have := norm_add_le (1 : ℂ) ((t : ℂ) * γ)
    rw [norm_one] at this
    linarith

/-- For `|t| ≤ w` with `w ‖γ‖ ≤ 1/2`, the set where `‖α - tβ/(1 + tγ)‖ < θ w ‖β‖` has bump
mass at most `9θ(F_*(0) + 1)`: two such `t` differ by less than `9θw/2`. -/
private theorem transmission_mobius {w θ : ℝ} (hw : 0 < w) (α β γ : ℂ)
    (hγ : w * ‖γ‖ ≤ 1 / 2) :
    bumpLaw w {t : ℝ | |t| ≤ w ∧ ‖α - (t : ℂ) * β / (1 + (t : ℂ) * γ)‖ < θ * w * ‖β‖} ≤
      ENNReal.ofReal (9 * θ * (bumpF 0 + 1)) := by
  set S := {t : ℝ | |t| ≤ w ∧ ‖α - (t : ℂ) * β / (1 + (t : ℂ) * γ)‖ < θ * w * ‖β‖} with hS
  rcases S.eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h, measure_empty]; simp
  have hβ : 0 < θ * w * ‖β‖ := lt_of_le_of_lt (norm_nonneg _) ht₀.2
  have hβ' : 0 < ‖β‖ := by
    by_contra h
    have : ‖β‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, mul_zero] at hβ
    exact lt_irrefl _ hβ
  have hsub : S ⊆ Set.Icc (t₀ - 9 * θ * w / 2) (t₀ + 9 * θ * w / 2) := by
    intro t ht
    obtain ⟨a1, a2⟩ := transmission_one_add ht.1 hγ
    obtain ⟨b1, b2⟩ := transmission_one_add ht₀.1 hγ
    have ha : (1 + (t : ℂ) * γ) ≠ 0 := fun h => by rw [h, norm_zero] at a1; linarith
    have hb : (1 + (t₀ : ℂ) * γ) ≠ 0 := fun h => by rw [h, norm_zero] at b1; linarith
    have e : (α - (t : ℂ) * β / (1 + (t : ℂ) * γ)) - (α - (t₀ : ℂ) * β / (1 + (t₀ : ℂ) * γ)) =
        -(β * ((t : ℂ) - t₀)) / ((1 + (t : ℂ) * γ) * (1 + (t₀ : ℂ) * γ)) := by
      generalize hA : (1 + (t : ℂ) * γ) = A at ha ⊢
      generalize hB : (1 + (t₀ : ℂ) * γ) = B at hb ⊢
      field_simp
      rw [← hA, ← hB]
      ring
    have hn := norm_sub_le (α - (t : ℂ) * β / (1 + (t : ℂ) * γ))
      (α - (t₀ : ℂ) * β / (1 + (t₀ : ℂ) * γ))
    rw [e, norm_div, norm_neg, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hn
    have hlt : ‖β‖ * |t - t₀| / (‖1 + (t : ℂ) * γ‖ * ‖1 + (t₀ : ℂ) * γ‖) <
        2 * (θ * w * ‖β‖) := by linarith [ht.2, ht₀.2]
    have hden : ‖1 + (t : ℂ) * γ‖ * ‖1 + (t₀ : ℂ) * γ‖ ≤ 9 / 4 := by nlinarith
    have hpos : 0 < ‖1 + (t : ℂ) * γ‖ * ‖1 + (t₀ : ℂ) * γ‖ := by positivity
    rw [div_lt_iff₀ hpos] at hlt
    have h3 : ‖β‖ * |t - t₀| < ‖β‖ * (9 * θ * w / 2) := by nlinarith
    have h4 := lt_of_mul_lt_mul_left h3 hβ'.le
    rw [abs_lt] at h4
    exact ⟨by linarith, by linarith⟩
  calc bumpLaw w S ≤ bumpLaw w (Set.Icc (t₀ - 9 * θ * w / 2) (t₀ + 9 * θ * w / 2)) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal ((bumpF 0 + 1) * (2 * (9 * θ * w / 2)) / w) :=
        transmission_bumpLaw_Icc hw _ _
    _ = ENNReal.ofReal (9 * θ * (bumpF 0 + 1)) := by
        congr 1
        field_simp

end Mobius

/-! ### A rank-one update of the inverse -/

section RankOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem transmission_diag_single_mulVec (i : ι) (c : ℂ) (v : ι → ℂ) :
    Matrix.diagonal (Pi.single i c) *ᵥ v = (c * v i) • (Pi.single i 1 : ι → ℂ) := by
  funext j
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The Sherman–Morrison formula for one diagonal update `K' = K + c e_i e_iᵀ`:
`φ·K'⁻¹k = φ·K⁻¹k - c (φ·K⁻¹e_i)(K⁻¹k)_i/(1 + c (K⁻¹)_{ii})`. -/
private theorem transmission_rank_one {K : Matrix ι ι ℂ} (i : ι) (c : ℂ) (hK : IsUnit K.det)
    (hK' : IsUnit (K + Matrix.diagonal (Pi.single i c)).det) (hc : 1 + c * K⁻¹ i i ≠ 0)
    (φ k : ι → ℂ) :
    φ ⬝ᵥ ((K + Matrix.diagonal (Pi.single i c))⁻¹ *ᵥ k) = φ ⬝ᵥ (K⁻¹ *ᵥ k) -
      c * (φ ⬝ᵥ (K⁻¹ *ᵥ Pi.single i 1)) * (K⁻¹ *ᵥ k) i / (1 + c * K⁻¹ i i) := by
  set K' := K + Matrix.diagonal (Pi.single i c) with hK'def
  have hres := transmission_resolvent hK hK'
  have hKK : K - K' = -Matrix.diagonal (Pi.single i c) := by rw [hK'def]; abel
  have hv : ∀ v, K'⁻¹ *ᵥ v = K⁻¹ *ᵥ v - (c * (K⁻¹ *ᵥ v) i) • (K'⁻¹ *ᵥ Pi.single i 1) := by
    intro v
    have h1 : K'⁻¹ *ᵥ v = K⁻¹ *ᵥ v + (K'⁻¹ - K⁻¹) *ᵥ v := by rw [Matrix.sub_mulVec]; abel
    rw [h1, hres, hKK, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, transmission_diag_single_mulVec, Matrix.mulVec_smul]
    abel
  have he := hv (Pi.single i 1)
  have hii : (K⁻¹ *ᵥ (Pi.single i 1 : ι → ℂ)) i = K⁻¹ i i := by
    simp
  rw [hii] at he
  have he2 : (1 + c * K⁻¹ i i) • (K'⁻¹ *ᵥ Pi.single i 1) = K⁻¹ *ᵥ Pi.single i 1 := by
    rw [add_smul, one_smul]
    nth_rewrite 1 [he]
    abel
  have hφ : φ ⬝ᵥ (K'⁻¹ *ᵥ Pi.single i 1) = φ ⬝ᵥ (K⁻¹ *ᵥ Pi.single i 1) / (1 + c * K⁻¹ i i) := by
    rw [eq_div_iff hc, ← he2, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [hv k, dotProduct_sub, dotProduct_smul, smul_eq_mul, hφ]
  ring

end RankOne
/-! ### Jitters on a path, revealed one at a time, §38.2.4 -/

/-- The matrix `K + diag ζ`: the jitter `ζ` added to the diagonal of the `J` block. -/
def transmission_jit {J P : Type*} [DecidableEq J] [DecidableEq P]
    (K : Matrix (J ⊕ P) (J ⊕ P) ℂ) (ζ : J → ℝ) : Matrix (J ⊕ P) (J ⊕ P) ℂ :=
  K + Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) 0)

/-- The jitter `ζ` with the path jitters `ζ_{p_{m'}}`, `m' ≥ m`, set to zero (the jitters ahead
in the revealing of §38.2.4). -/
def transmission_cut {J : Type*} [DecidableEq J] {s : ℕ} (pth : Fin (s + 1) → J) (m : ℕ)
    (ζ : J → ℝ) : J → ℝ :=
  fun y => if ∃ m' : Fin (s + 1), m ≤ (m' : ℕ) ∧ pth m' = y then 0 else ζ y

section Reveal

variable {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

omit [Fintype J] [Fintype P] in
private theorem transmission_jit_update (K : Matrix (J ⊕ P) (J ⊕ P) ℂ) {ζ : J → ℝ} {x : J}
    (hζ : ζ x = 0) (t : ℝ) :
    transmission_jit K (Function.update ζ x t) =
      transmission_jit K ζ + Matrix.diagonal (Pi.single (Sum.inl x) (t : ℂ)) := by
  unfold transmission_jit
  rw [add_assoc, Matrix.diagonal_add]
  congr 2
  funext i
  rcases i with y | y
  · by_cases h : y = x
    · subst h; simp [hζ]
    · simp [h]
  · simp

omit [Fintype J] in
private theorem transmission_cut_abs {s : ℕ} (pth : Fin (s + 1) → J) (m : ℕ) (ζ : J → ℝ)
    (y : J) : |transmission_cut pth m ζ y| ≤ |ζ y| := by
  unfold transmission_cut
  split_ifs <;> simp

omit [Fintype J] in
private theorem transmission_cut_at {s : ℕ} (pth : Fin (s + 1) → J) {m : ℕ} (hm : m < s + 1)
    (ζ : J → ℝ) : transmission_cut pth m ζ (pth ⟨m, hm⟩) = 0 := by
  unfold transmission_cut
  have hc : ∃ m' : Fin (s + 1), m ≤ (m' : ℕ) ∧ pth m' = pth ⟨m, hm⟩ := ⟨⟨m, hm⟩, le_rfl, rfl⟩
  simp only [hc, ite_true]

omit [Fintype J] in
private theorem transmission_cut_update {s : ℕ} (pth : Fin (s + 1) → J) {m : ℕ} (hm : m < s + 1)
    (ζ : J → ℝ) (t : ℝ) :
    transmission_cut pth m (Function.update ζ (pth ⟨m, hm⟩) t) = transmission_cut pth m ζ := by
  funext y
  unfold transmission_cut
  split_ifs with h
  · rfl
  · have : y ≠ pth ⟨m, hm⟩ := fun e => h ⟨⟨m, hm⟩, le_rfl, e.symm⟩
    rw [Function.update_of_ne this]

omit [Fintype J] in
private theorem transmission_cut_succ {s : ℕ} {pth : Fin (s + 1) → J}
    (hinj : Function.Injective pth) {m : ℕ} (hm : m < s + 1) (ζ : J → ℝ) :
    transmission_cut pth (m + 1) ζ =
      Function.update (transmission_cut pth m ζ) (pth ⟨m, hm⟩) (ζ (pth ⟨m, hm⟩)) := by
  funext y
  by_cases hy : y = pth ⟨m, hm⟩
  · subst hy
    rw [Function.update_self]
    unfold transmission_cut
    have hc : ¬ ∃ m' : Fin (s + 1), m + 1 ≤ (m' : ℕ) ∧ pth m' = pth ⟨m, hm⟩ := by
      rintro ⟨m', hm', e⟩
      have := hinj e
      rw [Fin.ext_iff] at this
      simp at this
      omega
    simp only [hc, ite_false]
  · rw [Function.update_of_ne hy]
    unfold transmission_cut
    by_cases h : ∃ m' : Fin (s + 1), m ≤ (m' : ℕ) ∧ pth m' = y
    · obtain ⟨m', hm', e⟩ := h
      have hne : (m' : ℕ) ≠ m := fun h' => hy (by rw [← e]; congr 1; exact Fin.ext h')
      have h1 : ∃ m' : Fin (s + 1), m + 1 ≤ (m' : ℕ) ∧ pth m' = y := ⟨m', by omega, e⟩
      have h2 : ∃ m' : Fin (s + 1), m ≤ (m' : ℕ) ∧ pth m' = y := ⟨m', hm', e⟩
      simp only [h1, h2, ite_true]
    · have h1 : ¬ ∃ m' : Fin (s + 1), m + 1 ≤ (m' : ℕ) ∧ pth m' = y :=
        fun ⟨m', hm', e⟩ => h ⟨m', by omega, e⟩
      simp only [h, h1, ite_false]

omit [Fintype J] in
private theorem transmission_cut_top {s : ℕ} (pth : Fin (s + 1) → J) (ζ : J → ℝ) :
    transmission_cut pth (s + 1) ζ = ζ := by
  funext y
  unfold transmission_cut
  have hc : ¬ ∃ m' : Fin (s + 1), s + 1 ≤ (m' : ℕ) ∧ pth m' = y := by
    rintro ⟨m', hm', -⟩
    have := m'.isLt
    omega
  simp only [hc, ite_false]

omit [Fintype J] in
private theorem transmission_cut_meas {s : ℕ} (pth : Fin (s + 1) → J) (m : ℕ) (y : J) :
    Measurable fun ζ : J → ℝ => transmission_cut pth m ζ y := by
  unfold transmission_cut
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply y

omit [Fintype J] [Fintype P] in
private theorem transmission_jit_meas (K : Matrix (J ⊕ P) (J ⊕ P) ℂ) {f : (J → ℝ) → J → ℝ}
    (hf : ∀ y, Measurable fun ζ => f ζ y) (i j : J ⊕ P) :
    Measurable fun ζ => transmission_jit K (f ζ) i j := by
  unfold transmission_jit
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  refine measurable_const.add ?_
  split_ifs with h
  · subst h
    rcases i with y | y
    · exact Complex.measurable_ofReal.comp (hf y)
    · exact measurable_const
  · exact measurable_const

/-- On a product of probability laws, a measurable set whose sections in the coordinate `x` all
have mass at most `c` has mass at most `c`. -/
private theorem transmission_pi_le (μ : J → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] (x : J)
    {S : Set (J → ℝ)} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (h : ∀ ζ, μ x {t | Function.update ζ x t ∈ S} ≤ c) : Measure.pi μ S ≤ c := by
  rw [← lintegral_indicator_one hS]
  calc ∫⁻ ζ, S.indicator 1 ζ ∂Measure.pi μ ≤ ∫⁻ _, c ∂Measure.pi μ := by
        refine lintegral_le_of_lmarginal_le {x} (measurable_one.indicator hS) measurable_const ?_
        intro ζ
        rw [lmarginal_singleton, lmarginal_singleton]
        simp only
        rw [lintegral_const, measure_univ, mul_one]
        have : (fun t => S.indicator 1 (Function.update ζ x t)) =
            ((Function.update ζ x) ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞) := by
          funext t
          rfl
        rw [this, lintegral_indicator_one (measurable_update ζ hS)]
        exact h ζ
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

omit [Fintype J] [DecidableEq J] in
private theorem transmission_box_meas [Finite J] (wd : J → ℝ) :
    MeasurableSet {ζ : J → ℝ | ∀ x, |ζ x| ≤ wd x} := by
  have : {ζ : J → ℝ | ∀ x, |ζ x| ≤ wd x} = ⋂ x, {ζ : J → ℝ | |ζ x| ≤ wd x} := by
    ext ζ; simp
  rw [this]
  exact MeasurableSet.iInter fun x =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply x)) measurable_const

private theorem transmission_dot_meas (K : Matrix (J ⊕ P) (J ⊕ P) ℂ) {f : (J → ℝ) → J → ℝ}
    (hf : ∀ y, Measurable fun ζ => f ζ y) (φ k : J ⊕ P → ℂ) :
    Measurable fun ζ => ‖φ ⬝ᵥ ((transmission_jit K (f ζ))⁻¹ *ᵥ k)‖ := by
  refine Measurable.norm ?_
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => (transmission_measurable_inv_mulVec
    (fun a b => transmission_jit_meas K hf a b) k i).const_mul _

/-- One step of the revealing: the jitters with the step at `x = p_m` failing have mass at
most `9θ(F_*(0)+1)`. -/
private theorem transmission_reveal_step (K0 : Matrix (J ⊕ P) (J ⊕ P) ℂ) (wd : J → ℝ)
    (hwd : ∀ x, 0 < wd x) {s : ℕ} (pth : Fin (s + 1) → J) (hinj : Function.Injective pth)
    {w : ℝ} (hw : ∀ m, wd (pth m) = w) (k : J ⊕ P → ℂ) {θ gm b : ℝ} (hθ : 0 ≤ θ)
    (hgm : 0 ≤ gm) (m : ℕ) (hm : m < s + 1) (φ : J ⊕ P → ℂ)
    (H1 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) → IsUnit (transmission_jit K0 ζ).det)
    (H5 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) → ∀ x,
      wd x * ‖(transmission_jit K0 ζ)⁻¹ (Sum.inl x) (Sum.inl x)‖ ≤ 1 / 2)
    (Hb : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) →
      b ≤ ‖φ ⬝ᵥ ((transmission_jit K0 ζ)⁻¹ *ᵥ Pi.single (Sum.inl (pth ⟨m, hm⟩)) 1)‖) :
    haveI := fun x => transmission_bumpLaw_prob (hwd x)
    Measure.pi (fun x => bumpLaw (wd x)) {ζ | (∀ x, |ζ x| ≤ wd x) ∧
      gm ≤ ‖((transmission_jit K0 (transmission_cut pth m ζ))⁻¹ *ᵥ k) (Sum.inl (pth ⟨m, hm⟩))‖ ∧
      ‖φ ⬝ᵥ ((transmission_jit K0 (transmission_cut pth (m + 1) ζ))⁻¹ *ᵥ k)‖ <
        gm * (θ * w * b)} ≤ ENNReal.ofReal (9 * θ * (bumpF 0 + 1)) := by
  have := fun x => transmission_bumpLaw_prob (hwd x)
  set x := pth ⟨m, hm⟩ with hx
  have hwx : wd x = w := hw _
  have hw0 : 0 < w := by rw [← hwx]; exact hwd x
  have hmeas : MeasurableSet {ζ : J → ℝ | (∀ x, |ζ x| ≤ wd x) ∧
      gm ≤ ‖((transmission_jit K0 (transmission_cut pth m ζ))⁻¹ *ᵥ k) (Sum.inl x)‖ ∧
      ‖φ ⬝ᵥ ((transmission_jit K0 (transmission_cut pth (m + 1) ζ))⁻¹ *ᵥ k)‖ <
        gm * (θ * w * b)} := by
    refine (transmission_box_meas wd).inter ((measurableSet_le (f := fun _ => gm)
      measurable_const ?_).inter
      (measurableSet_lt (transmission_dot_meas K0 (transmission_cut_meas pth (m + 1)) φ k)
        measurable_const))
    exact (transmission_measurable_inv_mulVec (fun a c => transmission_jit_meas K0
      (transmission_cut_meas pth m) a c) k _).norm
  refine transmission_pi_le _ x hmeas fun ζ => ?_
  set ζt := transmission_cut pth m ζ with hζt
  have hζt0 : ζt x = 0 := transmission_cut_at pth hm ζ
  have hcm : ∀ t, transmission_cut pth m (Function.update ζ x t) = ζt := fun t =>
    transmission_cut_update pth hm ζ t
  have hcm1 : ∀ t, transmission_cut pth (m + 1) (Function.update ζ x t) =
      Function.update ζt x t := by
    intro t
    rw [transmission_cut_succ hinj hm, transmission_cut_update pth hm, Function.update_self]
  by_cases hpre : ζt ∈ {ζ : J → ℝ | ∀ x, |ζ x| ≤ wd x} ∧
      gm ≤ ‖((transmission_jit K0 ζt)⁻¹ *ᵥ k) (Sum.inl x)‖
  swap
  · have : {t : ℝ | Function.update ζ x t ∈ {ζ : J → ℝ | (∀ x, |ζ x| ≤ wd x) ∧
        gm ≤ ‖((transmission_jit K0 (transmission_cut pth m ζ))⁻¹ *ᵥ k) (Sum.inl x)‖ ∧
        ‖φ ⬝ᵥ ((transmission_jit K0 (transmission_cut pth (m + 1) ζ))⁻¹ *ᵥ k)‖ <
          gm * (θ * w * b)}} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hb hg _
      rw [hcm] at hg
      refine hpre ⟨fun y => ?_, hg⟩
      by_cases hy : y = x
      · rw [hy, hζt0, abs_zero]; exact (hwd x).le
      · exact (transmission_cut_abs pth m ζ y).trans (by
          rw [← Function.update_of_ne hy t ζ]; exact hb y)
    rw [this, measure_empty]
    simp
  obtain ⟨hbox, hg⟩ := hpre
  set R := (transmission_jit K0 ζt)⁻¹ with hR
  set α := φ ⬝ᵥ (R *ᵥ k) with hα
  set β := (φ ⬝ᵥ (R *ᵥ Pi.single (Sum.inl x) 1)) * (R *ᵥ k) (Sum.inl x) with hβ
  set γ := R (Sum.inl x) (Sum.inl x) with hγ
  have hγw : w * ‖γ‖ ≤ 1 / 2 := hwx ▸ H5 ζt hbox x
  have hβb : gm * (θ * w * b) ≤ θ * w * ‖β‖ := by
    rw [hβ, norm_mul]
    have h1 := Hb ζt hbox
    have h2 : 0 ≤ θ * w := mul_nonneg hθ hw0.le
    calc gm * (θ * w * b) = θ * w * (b * gm) := by ring
      _ ≤ θ * w * (‖φ ⬝ᵥ (R *ᵥ Pi.single (Sum.inl x) 1)‖ * ‖(R *ᵥ k) (Sum.inl x)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ h2
          rcases le_or_gt 0 b with hb0 | hb0
          · exact mul_le_mul h1 hg hgm (norm_nonneg _)
          · nlinarith [norm_nonneg (φ ⬝ᵥ (R *ᵥ Pi.single (Sum.inl x) 1)),
              norm_nonneg ((R *ᵥ k) (Sum.inl x))]
  rw [hwx]
  refine le_trans (measure_mono ?_) (transmission_mobius (θ := θ) hw0 α β γ hγw)
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  obtain ⟨hb, -, hlt⟩ := ht
  have htw : |t| ≤ w := by
    have := hb x
    rwa [Function.update_self, hwx] at this
  refine ⟨htw, ?_⟩
  rw [hcm1] at hlt
  have hbox' : ∀ y, |Function.update ζt x t y| ≤ wd y := by
    intro y
    by_cases hy : y = x
    · rw [hy, Function.update_self, hwx]; exact htw
    · rw [Function.update_of_ne hy]; exact hbox y
  have hU := H1 ζt hbox
  have hU' := H1 _ hbox'
  rw [transmission_jit_update K0 hζt0] at hU'
  obtain ⟨c1, -⟩ := transmission_one_add htw hγw
  have hc : 1 + (t : ℂ) * γ ≠ 0 := fun h => by rw [h, norm_zero] at c1; linarith
  have key := transmission_rank_one (Sum.inl x) (t : ℂ) hU hU' hc φ k
  rw [transmission_jit_update K0 hζt0, key] at hlt
  have e : φ ⬝ᵥ (R *ᵥ k) - (t : ℂ) * (φ ⬝ᵥ (R *ᵥ Pi.single (Sum.inl x) 1)) *
      (R *ᵥ k) (Sum.inl x) / (1 + (t : ℂ) * γ) = α - (t : ℂ) * β / (1 + (t : ℂ) * γ) := by
    rw [hα, hβ, mul_assoc]
  rw [e] at hlt
  exact lt_of_lt_of_le hlt hβb

/-- The revealing of §38.2.4 along an injective path `p₀, …, p_s` of sites of width `w`: if,
for every jitter in the box, `‖(R k)_{p₀}‖ ≥ g₀`, `‖R_{p_{m+1} p_m}‖ ≥ τ`, `‖(qᵀR)_{p_s}‖ ≥ u`
and `w_x ‖R_{xx}‖ ≤ 1/2` for `R = (K + diag ζ)⁻¹`, then the jitters with
`‖qᵀ R k‖ < g₀ (θwτ)^s θ w u` have mass at most `9(s + 1)θ(F_*(0) + 1)`. -/
private theorem transmission_reveal (K0 : Matrix (J ⊕ P) (J ⊕ P) ℂ) (wd : J → ℝ)
    (hwd : ∀ x, 0 < wd x) {s : ℕ} (pth : Fin (s + 1) → J) (hinj : Function.Injective pth)
    {w : ℝ} (hw : ∀ m, wd (pth m) = w) (q k : J ⊕ P → ℂ) {g₀ τ uf θ : ℝ} (hθ : 0 ≤ θ)
    (hw0 : 0 ≤ w) (hτ : 0 ≤ τ) (hg : 0 ≤ g₀)
    (H1 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) → IsUnit (transmission_jit K0 ζ).det)
    (H2 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) →
      g₀ ≤ ‖((transmission_jit K0 ζ)⁻¹ *ᵥ k) (Sum.inl (pth 0))‖)
    (H3 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) → ∀ m : Fin s,
      τ ≤ ‖(transmission_jit K0 ζ)⁻¹ (Sum.inl (pth m.succ)) (Sum.inl (pth m.castSucc))‖)
    (H4 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) →
      uf ≤ ‖(q ᵥ* (transmission_jit K0 ζ)⁻¹) (Sum.inl (pth (Fin.last s)))‖)
    (H5 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) → ∀ x,
      wd x * ‖(transmission_jit K0 ζ)⁻¹ (Sum.inl x) (Sum.inl x)‖ ≤ 1 / 2) :
    Measure.pi (fun x => bumpLaw (wd x)) {ζ | (∀ x, |ζ x| ≤ wd x) ∧
      ‖q ⬝ᵥ ((transmission_jit K0 ζ)⁻¹ *ᵥ k)‖ < g₀ * (θ * w * τ) ^ s * (θ * w * uf)} ≤
      ENNReal.ofReal ((s + 1) * (9 * θ * (bumpF 0 + 1))) := by
  set g : ℕ → ℝ := fun m => g₀ * (θ * w * τ) ^ m with hgdef
  have hg0 : ∀ m, 0 ≤ g m := fun m => mul_nonneg hg (pow_nonneg (by positivity) m)
  set Bad : Fin s → Set (J → ℝ) := fun m => {ζ | (∀ x, |ζ x| ≤ wd x) ∧
      g m ≤ ‖((transmission_jit K0 (transmission_cut pth m ζ))⁻¹ *ᵥ k)
        (Sum.inl (pth ⟨m, by omega⟩))‖ ∧
      ‖Pi.single (Sum.inl (pth m.succ)) 1 ⬝ᵥ
        ((transmission_jit K0 (transmission_cut pth (m + 1) ζ))⁻¹ *ᵥ k)‖ <
        g m * (θ * w * τ)} with hBad
  set BadF : Set (J → ℝ) := {ζ | (∀ x, |ζ x| ≤ wd x) ∧
      g s ≤ ‖((transmission_jit K0 (transmission_cut pth s ζ))⁻¹ *ᵥ k)
        (Sum.inl (pth ⟨s, by omega⟩))‖ ∧
      ‖q ⬝ᵥ ((transmission_jit K0 (transmission_cut pth (s + 1) ζ))⁻¹ *ᵥ k)‖ <
        g s * (θ * w * uf)} with hBadF
  -- the chain of lower bounds off the bad sets
  have chain : ∀ ζ, (∀ x, |ζ x| ≤ wd x) → (∀ m : Fin s, ζ ∉ Bad m) →
      ∀ m (hm : m < s + 1), g m ≤
        ‖((transmission_jit K0 (transmission_cut pth m ζ))⁻¹ *ᵥ k) (Sum.inl (pth ⟨m, hm⟩))‖ := by
    intro ζ hζ hnb m
    induction m with
    | zero =>
      intro hm
      have := H2 (transmission_cut pth 0 ζ) fun x =>
        (transmission_cut_abs pth 0 ζ x).trans (hζ x)
      simpa [hgdef] using this
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hnb ⟨m, by omega⟩
      simp only [hBad, Set.mem_ofPred_eq, not_and, not_lt] at h2
      have h3 := h2 hζ h1
      rw [single_one_dotProduct] at h3
      have e : g (m + 1) = g m * (θ * w * τ) := by simp only [hgdef, pow_succ]; ring
      rw [e]
      exact h3
  have hsub : {ζ | (∀ x, |ζ x| ≤ wd x) ∧
      ‖q ⬝ᵥ ((transmission_jit K0 ζ)⁻¹ *ᵥ k)‖ < g₀ * (θ * w * τ) ^ s * (θ * w * uf)} ⊆
      (⋃ m, Bad m) ∪ BadF := by
    intro ζ ⟨hζ, hlt⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hc
    have h1 := chain ζ hζ hc.1 s (by omega)
    have h2 := hc.2
    simp only [hBadF, Set.mem_ofPred_eq, not_and, not_lt] at h2
    have h3 := h2 hζ h1
    rw [transmission_cut_top] at h3
    exact absurd hlt (not_lt.2 h3)
  have hBm : ∀ m : Fin s, Measure.pi (fun x => bumpLaw (wd x)) (Bad m) ≤
      ENNReal.ofReal (9 * θ * (bumpF 0 + 1)) := by
    intro m
    refine transmission_reveal_step K0 wd hwd pth hinj hw k hθ (hg0 m) m (by omega)
      (Pi.single (Sum.inl (pth m.succ)) 1) (b := τ) H1 H5 fun ζ hζ => ?_
    rw [single_one_dotProduct, Matrix.mulVec_single_one]
    exact H3 ζ hζ m
  have hBF : Measure.pi (fun x => bumpLaw (wd x)) BadF ≤
      ENNReal.ofReal (9 * θ * (bumpF 0 + 1)) := by
    refine transmission_reveal_step K0 wd hwd pth hinj hw k hθ (hg0 s) s (by omega) q (b := uf)
      H1 H5 fun ζ hζ => ?_
    rw [Matrix.dotProduct_mulVec, dotProduct_single_one]
    exact H4 ζ hζ
  calc Measure.pi (fun x => bumpLaw (wd x)) {ζ | (∀ x, |ζ x| ≤ wd x) ∧
        ‖q ⬝ᵥ ((transmission_jit K0 ζ)⁻¹ *ᵥ k)‖ < g₀ * (θ * w * τ) ^ s * (θ * w * uf)}
      ≤ Measure.pi (fun x => bumpLaw (wd x)) ((⋃ m, Bad m) ∪ BadF) := measure_mono hsub
    _ ≤ Measure.pi (fun x => bumpLaw (wd x)) (⋃ m, Bad m) +
        Measure.pi (fun x => bumpLaw (wd x)) BadF := measure_union_le _ _
    _ ≤ (∑ m, Measure.pi (fun x => bumpLaw (wd x)) (Bad m)) +
        Measure.pi (fun x => bumpLaw (wd x)) BadF :=
        add_le_add_left (measure_iUnion_fintype_le _ _) _
    _ ≤ (∑ _m : Fin s, ENNReal.ofReal (9 * θ * (bumpF 0 + 1))) +
        ENNReal.ofReal (9 * θ * (bumpF 0 + 1)) :=
        add_le_add (Finset.sum_le_sum fun m _ => hBm m) hBF
    _ = ENNReal.ofReal ((s + 1) * (9 * θ * (bumpF 0 + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1),
          ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one, add_mul, one_mul]

end Reveal
/-! ### The cell: geometry and the cell matrix -/

section Cell

private theorem transmission_adj_card (L : ℕ) (x : Plane) :
    (Finset.univ.filter fun y : punctSet L => planeAdj (x : Plane) y).card ≤ 4 := by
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

/-- A sum over the lattice neighbours in `J` of a point of terms at most `m` is at most `4m`. -/
private theorem transmission_adj_sum (L : ℕ) (x : Plane) (f : punctSet L → ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hf : ∀ y : punctSet L, planeAdj x y → f y ≤ m) :
    ∑ y : punctSet L, (if planeAdj x y then f y else 0) ≤ 4 * m := by
  calc ∑ y : punctSet L, (if planeAdj x y then f y else 0)
      ≤ ∑ y : punctSet L, (if planeAdj x y then m else 0) :=
        Finset.sum_le_sum fun y _ => by
          split_ifs with h
          · exact hf y h
          · exact le_rfl
    _ = (Finset.univ.filter fun y : punctSet L => planeAdj (x : Plane) y).card * m := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * m := mul_le_mul_of_nonneg_right (by exact_mod_cast transmission_adj_card L x) hm

private theorem transmission_card (L : ℕ) : (Fintype.card (punctSet L) : ℝ) ≤ (21 * L + 1) ^ 2 := by
  have h : (punctSet L).card ≤ (20 * L + 1) ^ 2 := by
    calc (punctSet L).card ≤ (cellSet L).card := Finset.card_erase_le
      _ ≤ (Finset.Icc (-(10 * L : ℤ)) (10 * L) ×ˢ Finset.Icc (-(10 * L : ℤ)) (10 * L)).card :=
          Finset.card_filter_le _ _
      _ = (20 * L + 1) ^ 2 := by
          rw [Finset.card_product, Int.card_Icc]
          have : ((10 * L : ℤ) + 1 - -(10 * L : ℤ)).toNat = 20 * L + 1 := by omega
          rw [this, sq]
  rw [Fintype.card_coe]
  have h2 : ((punctSet L).card : ℝ) ≤ ((20 * L + 1) ^ 2 : ℕ) := by exact_mod_cast h
  push_cast at h2
  nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

private theorem transmission_cellAdj_transpose (L : ℕ) :
    (cellAdj (punctSet L))ᵀ = cellAdj (punctSet L) := by
  ext x y
  simp only [Matrix.transpose_apply, cellAdj, Matrix.of_apply]
  have h : planeAdj (y : Plane) (x : Plane) ↔ planeAdj (x : Plane) (y : Plane) := by
    unfold planeAdj; omega
  simp only [h]

private theorem transmission_cellMat_transpose (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) :
    (cellMat L v E)ᵀ = cellMat L v E := by
  unfold cellMat
  rw [Matrix.transpose_sub, Matrix.transpose_add, transmission_cellAdj_transpose,
    Matrix.diagonal_transpose, Matrix.transpose_smul, Matrix.transpose_one]

private theorem transmission_cellMat_apply (L : ℕ) (v : punctSet L → ℝ) (E : ℝ)
    (x y : punctSet L) : cellMat L v E x y =
      (if planeAdj (x : Plane) y then 1 else 0) + (if x = y then v x - E else 0) := by
  simp only [cellMat, cellAdj, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp_all
  ring

/-- A row of the cell matrix: `(A z)_x = Σ_{y ∼ x} z_y + (v_x - E) z_x`. -/
private theorem transmission_cellMat_row (L : ℕ) (v : punctSet L → ℝ) (E : ℝ)
    (z : punctSet L → ℂ) (x : punctSet L) :
    (((cellMat L v E).map fun t : ℝ => (t : ℂ)) *ᵥ z) x =
      (∑ y : punctSet L, (if planeAdj (x : Plane) y then z y else 0)) +
        ((v x - E : ℝ) : ℂ) * z x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, transmission_cellMat_apply,
    Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  · rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp

/-- The row bound `‖(A z)_x‖ ≤ 4m + c ‖z_x‖` when the neighbours carry `‖z_y‖ ≤ m`. -/
private theorem transmission_row_bound (L : ℕ) (v : punctSet L → ℝ) (E : ℝ)
    (z : punctSet L → ℂ) (x : punctSet L) {m : ℝ} (hm : 0 ≤ m)
    (hz : ∀ y : punctSet L, planeAdj (x : Plane) y → ‖z y‖ ≤ m) :
    ‖(((cellMat L v E).map fun t : ℝ => (t : ℂ)) *ᵥ z) x‖ ≤ 4 * m + |v x - E| * ‖z x‖ := by
  rw [transmission_cellMat_row]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, Complex.norm_real,
    Real.norm_eq_abs]))
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun y _ => ?_)
    (transmission_adj_sum L x (fun y => ‖z y‖) hm hz)
  split_ifs <;> simp

private theorem transmission_rim_plus {L : ℕ} {x : Plane} (hx : x ∈ rimSet L) : x ∈ rimPlus L := by
  simp only [rimSet, rimPlus, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, by omega⟩

private theorem transmission_rim_adj {L : ℕ} {z w : Plane} (hz : z ∈ rimSet L)
    (hw : w ∈ cellSet L) (hzw : planeAdj z w) : w ∈ rimPlus L := by
  simp only [rimSet, rimPlus, Finset.mem_filter, planeDist, Prod.fst_zero, Prod.snd_zero,
    sub_zero] at hz ⊢
  unfold planeAdj at hzw
  exact ⟨hw, by omega⟩

private theorem transmission_rimPlus_far {L : ℕ} (hL : 1 ≤ L) {x : Plane}
    (hx : x ∈ rimPlus L) : x ∈ farShell L ∧ x ∉ coreSet L := by
  simp only [rimPlus, farShell, shellSet, coreSet, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_product, Finset.mem_Icc, planeDist, Prod.fst_zero, Prod.snd_zero,
    sub_zero] at hx ⊢
  refine ⟨⟨⟨hx.1, by omega⟩, by omega⟩, by omega⟩

private theorem transmission_mem_punct {L : ℕ} (x : punctSet L) : (x : Plane) ∈ cellSet L :=
  (Finset.mem_erase.1 x.property).2

/-- The outward neighbour at radius `L + 2` of a site at radius `L + 1`. -/
private theorem transmission_outward_plane {L : ℕ} (hL : 1 ≤ L) (x : Plane)
    (hx : planeDist x 0 = L + 1) :
    ∃ x' : Plane, planeAdj x' x ∧ planeDist x' 0 = L + 2 ∧
      ∀ y : Plane, planeAdj x' y → y ≠ x → L + 2 ≤ planeDist y 0 := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hx ⊢
  unfold planeAdj
  by_cases h1 : x.1 = L + 1
  · refine ⟨(x.1 + 1, x.2), by simp, by simp; omega, fun y hy hne => ?_⟩
    have : y.1 ≠ x.1 ∨ y.2 ≠ x.2 := by
      by_contra h; rw [not_or, not_not, not_not] at h; exact hne (Prod.ext h.1 h.2)
    simp at hy; omega
  by_cases h2 : x.1 = -(L + 1 : ℤ)
  · refine ⟨(x.1 - 1, x.2), by simp, by simp; omega, fun y hy hne => ?_⟩
    have : y.1 ≠ x.1 ∨ y.2 ≠ x.2 := by
      by_contra h; rw [not_or, not_not, not_not] at h; exact hne (Prod.ext h.1 h.2)
    simp at hy; omega
  by_cases h3 : x.2 = L + 1
  · refine ⟨(x.1, x.2 + 1), by simp, by simp; omega, fun y hy hne => ?_⟩
    have : y.1 ≠ x.1 ∨ y.2 ≠ x.2 := by
      by_contra h; rw [not_or, not_not, not_not] at h; exact hne (Prod.ext h.1 h.2)
    simp at hy; omega
  · refine ⟨(x.1, x.2 - 1), by simp, by simp; omega, fun y hy hne => ?_⟩
    have : y.1 ≠ x.1 ∨ y.2 ≠ x.2 := by
      by_contra h; rw [not_or, not_not, not_not] at h; exact hne (Prod.ext h.1 h.2)
    simp at hy; omega

end Cell
/-! ### The block matrix `K` with blocks `A`, `N_b`, `N_bᵀ`, `T̂` of §38.2.4 -/

/-- The block matrix with blocks `A`, `N_b`, `N_bᵀ`, `T̂` on `J ⊕ Π` of §38.2.4, whose inverse
is `R₀`. -/
def transmission_blk {J P : Type*} (A : Matrix J J ℝ) (N : Matrix J P ℝ) (Th : Matrix P P ℂ) :
    Matrix (J ⊕ P) (J ⊕ P) ℂ :=
  Matrix.fromBlocks (A.map fun t : ℝ => (t : ℂ)) (N.map fun t : ℝ => (t : ℂ))
    (Nᵀ.map fun t : ℝ => (t : ℂ)) Th

section Block

variable {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

omit [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] in
private theorem transmission_map_mul {K : Type*} [Fintype K] (M : Matrix J K ℝ)
    (M' : Matrix K P ℝ) :
    (M * M').map (fun t : ℝ => (t : ℂ)) =
      M.map (fun t : ℝ => (t : ℂ)) * M'.map (fun t : ℝ => (t : ℂ)) :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype P] [DecidableEq P] in
private theorem transmission_inv_map_mul {A : Matrix J J ℝ} (hA : IsUnit A.det) :
    (A⁻¹.map fun t : ℝ => (t : ℂ)) * (A.map fun t : ℝ => (t : ℂ)) = 1 := by
  rw [← transmission_map_mul, Matrix.nonsing_inv_mul _ hA]
  exact Matrix.map_one _ (by simp) (by simp)

omit [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] in
private theorem transmission_blk_symm {A : Matrix J J ℝ} (N : Matrix J P ℝ) {Th : Matrix P P ℂ}
    (hA : Aᵀ = A) (hT : Thᵀ = Th) : (transmission_blk A N Th)ᵀ = transmission_blk A N Th := by
  unfold transmission_blk
  rw [Matrix.fromBlocks_transpose, ← Matrix.transpose_map, ← Matrix.transpose_map,
    ← Matrix.transpose_map, hA, hT, Matrix.transpose_transpose]

private theorem transmission_blk_inv_symm {A : Matrix J J ℝ} (N : Matrix J P ℝ)
    {Th : Matrix P P ℂ} (hA : Aᵀ = A) (hT : Thᵀ = Th) :
    (transmission_blk A N Th)⁻¹ᵀ = (transmission_blk A N Th)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, transmission_blk_symm N hA hT]

/-- `u · (R v) = v · (R u)` for the symmetric `R = K⁻¹`. -/
private theorem transmission_blk_dot_comm {A : Matrix J J ℝ} (N : Matrix J P ℝ)
    {Th : Matrix P P ℂ} (hA : Aᵀ = A) (hT : Thᵀ = Th) (u v : J ⊕ P → ℂ) :
    u ⬝ᵥ ((transmission_blk A N Th)⁻¹ *ᵥ v) = v ⬝ᵥ ((transmission_blk A N Th)⁻¹ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transmission_blk_inv_symm N hA hT,
    dotProduct_comm]

omit [Fintype J] [Fintype P] in
/-- Adding the jitter to `A` adds it to the diagonal of `K`. -/
private theorem transmission_blk_jit (A : Matrix J J ℝ) (N : Matrix J P ℝ) (Th : Matrix P P ℂ)
    (ζ : J → ℝ) :
    transmission_blk (A + Matrix.diagonal ζ) N Th =
      transmission_jit (transmission_blk A N Th) ζ := by
  unfold transmission_blk transmission_jit
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.diagonal_apply, apply_ite (fun t : ℝ => (t : ℂ))]

omit [DecidableEq J] [DecidableEq P] in
/-- The `J ⊕ Π` blocks of `K u`. -/
private theorem transmission_blk_mulVec (A : Matrix J J ℝ) (N : Matrix J P ℝ) (Th : Matrix P P ℂ)
    (u : J ⊕ P → ℂ) :
    (transmission_blk A N Th *ᵥ u) ∘ Sum.inl = (A.map fun t : ℝ => (t : ℂ)) *ᵥ (u ∘ Sum.inl) +
      (N.map fun t : ℝ => (t : ℂ)) *ᵥ (u ∘ Sum.inr) ∧
    (transmission_blk A N Th *ᵥ u) ∘ Sum.inr = (Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ (u ∘ Sum.inl) +
      Th *ᵥ (u ∘ Sum.inr) := by
  unfold transmission_blk
  rw [Matrix.fromBlocks_mulVec]
  exact ⟨Sum.elim_comp_inl _ _, Sum.elim_comp_inr _ _⟩

omit [Fintype J] [Fintype P] in
private theorem transmission_elim_single (y : J) :
    (Sum.elim (Pi.single y 1) 0 : J ⊕ P → ℂ) = Pi.single (Sum.inl y) 1 := by
  funext i
  rcases i with i | i
  · by_cases h : i = y
    · subst h; simp
    · simp [h]
  · simp

/-- `R₀` is bounded through the Schur complement `𝓑 = T̂ - N_bᵀ A⁻¹ N_b`:
`‖R₀‖ ≤ X + Y(1 + 2X)²` when `‖A⁻¹‖ ≤ X`, `‖N_b‖ ≤ 2` and `‖𝓑⁻¹‖ ≤ Y`. -/
private theorem transmission_blk_inv_bound {A : Matrix J J ℝ} (N : Matrix J P ℝ)
    {Th : Matrix P P ℂ} (hA : IsUnit A.det) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hAi : shellMatrix_Op (A⁻¹.map fun t : ℝ => (t : ℂ)) X)
    (hN : shellMatrix_Op (N.map fun t : ℝ => (t : ℂ)) 2)
    (hNt : shellMatrix_Op (Nᵀ.map fun t : ℝ => (t : ℂ)) 2)
    (hB : IsUnit (Th - (Nᵀ * A⁻¹ * N).map fun t : ℝ => (t : ℂ)).det)
    (hBi : shellMatrix_Op (Th - (Nᵀ * A⁻¹ * N).map fun t : ℝ => (t : ℂ))⁻¹ Y) :
    IsUnit (transmission_blk A N Th).det ∧
      shellMatrix_Op (transmission_blk A N Th)⁻¹ (X + Y * (1 + 2 * X) * (1 + 2 * X)) := by
  refine transmission_inv_of_lower fun u => ?_
  obtain ⟨hf, hg⟩ := transmission_blk_mulVec A N Th u
  have hGA := transmission_inv_map_mul hA
  set Ac := A.map fun t : ℝ => (t : ℂ)
  set Gc := A⁻¹.map fun t : ℝ => (t : ℂ)
  set Nc := N.map fun t : ℝ => (t : ℂ)
  set Ntc := Nᵀ.map fun t : ℝ => (t : ℂ)
  set Bc := Th - (Nᵀ * A⁻¹ * N).map fun t : ℝ => (t : ℂ) with hBc
  set x := u ∘ Sum.inl
  set y := u ∘ Sum.inr
  set f := (transmission_blk A N Th *ᵥ u) ∘ Sum.inl
  set g := (transmission_blk A N Th *ᵥ u) ∘ Sum.inr
  have hBc' : Bc = Th - Ntc * Gc * Nc := by
    rw [hBc, transmission_map_mul, transmission_map_mul]
  have hx : x = Gc *ᵥ (f - Nc *ᵥ y) := by
    rw [hf, add_sub_cancel_right, Matrix.mulVec_mulVec, hGA, Matrix.one_mulVec]
  have hy : y = Bc⁻¹ *ᵥ (g - Ntc *ᵥ (Gc *ᵥ f)) := by
    have e : g - Ntc *ᵥ (Gc *ᵥ f) = Bc *ᵥ y := by
      have e3 : Gc *ᵥ (Ac *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hGA, Matrix.one_mulVec]
      have e4 : (Ntc * Gc * Nc) *ᵥ y = Ntc *ᵥ (Gc *ᵥ (Nc *ᵥ y)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hg, hf, hBc', Matrix.mulVec_add, Matrix.mulVec_add, e3, Matrix.sub_mulVec, e4]
      abel
    rw [e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
  have hfn := transmission_nrm_inl_le (transmission_blk A N Th *ᵥ u)
  have hgn := transmission_nrm_inr_le (transmission_blk A N Th *ᵥ u)
  set m := shellMatrix_nrm (transmission_blk A N Th *ᵥ u)
  have hyn : shellMatrix_nrm y ≤ Y * (1 + 2 * X) * m := by
    rw [hy]
    refine (hBi _).trans ?_
    have h1 := transmission_nrm_sub g (Ntc *ᵥ (Gc *ᵥ f))
    have h2 := hNt (Gc *ᵥ f)
    have h3 := hAi f
    have : shellMatrix_nrm (g - Ntc *ᵥ (Gc *ᵥ f)) ≤ (1 + 2 * X) * m := by nlinarith
    calc Y * shellMatrix_nrm (g - Ntc *ᵥ (Gc *ᵥ f)) ≤ Y * ((1 + 2 * X) * m) :=
          mul_le_mul_of_nonneg_left this hY
      _ = _ := by ring
  have hxn : shellMatrix_nrm x ≤ X * (m + 2 * (Y * (1 + 2 * X) * m)) := by
    rw [hx]
    refine (hAi _).trans (mul_le_mul_of_nonneg_left ?_ hX)
    have h1 := transmission_nrm_sub f (Nc *ᵥ y)
    have h2 := hN y
    linarith
  have hu : shellMatrix_nrm u ≤ shellMatrix_nrm x + shellMatrix_nrm y := by
    have := transmission_nrm_elim_le x y
    rwa [Sum.elim_comp_inl_inr] at this
  have hm : 0 ≤ m := transmission_nrm_nonneg _
  calc shellMatrix_nrm u ≤ X * (m + 2 * (Y * (1 + 2 * X) * m)) + Y * (1 + 2 * X) * m := by
        linarith
    _ = (X + Y * (1 + 2 * X) * (1 + 2 * X)) * m := by ring

/-- `R₀` on `J × J` is `Γ = (A - N_b T̂⁻¹ N_bᵀ)⁻¹`. -/
private theorem transmission_blk_inl {A : Matrix J J ℝ} (N : Matrix J P ℝ) {Th : Matrix P P ℂ}
    (hK : IsUnit (transmission_blk A N Th).det) (hT : IsUnit Th.det)
    (hS : IsUnit ((A.map fun t : ℝ => (t : ℂ)) - (N.map fun t : ℝ => (t : ℂ)) * Th⁻¹ *
      (Nᵀ.map fun t : ℝ => (t : ℂ))).det) (f : J → ℂ) :
    ((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim f 0) ∘ Sum.inl =
      ((A.map fun t : ℝ => (t : ℂ)) - (N.map fun t : ℝ => (t : ℂ)) * Th⁻¹ *
        (Nᵀ.map fun t : ℝ => (t : ℂ)))⁻¹ *ᵥ f := by
  set S := (A.map fun t : ℝ => (t : ℂ)) - (N.map fun t : ℝ => (t : ℂ)) * Th⁻¹ *
    (Nᵀ.map fun t : ℝ => (t : ℂ)) with hSdef
  set V : J ⊕ P → ℂ := Sum.elim (S⁻¹ *ᵥ f)
    (-((Th⁻¹ * (Nᵀ.map fun t : ℝ => (t : ℂ))) *ᵥ (S⁻¹ *ᵥ f))) with hV
  have hKV : transmission_blk A N Th *ᵥ V = Sum.elim f 0 := by
    obtain ⟨h1, h2⟩ := transmission_blk_mulVec A N Th V
    rw [← Sum.elim_comp_inl_inr (transmission_blk A N Th *ᵥ V), h1, h2]
    simp only [hV, Sum.elim_comp_inl, Sum.elim_comp_inr]
    set w := S⁻¹ *ᵥ f with hw
    congr 1
    · rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec w (N.map fun t : ℝ => (t : ℂ)),
        ← Matrix.mul_assoc, ← sub_eq_add_neg, ← Matrix.sub_mulVec, ← hSdef, hw,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS, Matrix.one_mulVec]
    · rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec w Th, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hT, Matrix.one_mul, add_neg_cancel]
  rw [← hKV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec, hV,
    Sum.elim_comp_inl]

private theorem transmission_blk_inl_entry {A : Matrix J J ℝ} (N : Matrix J P ℝ)
    {Th : Matrix P P ℂ} (hK : IsUnit (transmission_blk A N Th).det) (hT : IsUnit Th.det)
    (hS : IsUnit ((A.map fun t : ℝ => (t : ℂ)) - (N.map fun t : ℝ => (t : ℂ)) * Th⁻¹ *
      (Nᵀ.map fun t : ℝ => (t : ℂ))).det) (x y : J) :
    (transmission_blk A N Th)⁻¹ (Sum.inl x) (Sum.inl y) =
      ((A.map fun t : ℝ => (t : ℂ)) - (N.map fun t : ℝ => (t : ℂ)) * Th⁻¹ *
        (Nᵀ.map fun t : ℝ => (t : ℂ)))⁻¹ x y := by
  have h := congrFun (transmission_blk_inl N hK hT hS (Pi.single y 1)) x
  rw [transmission_elim_single, Function.comp_apply, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at h
  exact h

/-- The source side: `z = (R₀ k̂)_J` and `b = (R₀ k̂)_Π` satisfy `A z = -N_b b`, `𝓑 b = k̂`. -/
private theorem transmission_blk_src {A : Matrix J J ℝ} (N : Matrix J P ℝ) {Th : Matrix P P ℂ}
    (hK : IsUnit (transmission_blk A N Th).det) (hA : IsUnit A.det) (kh : P → ℂ) :
    (A.map fun t : ℝ => (t : ℂ)) *ᵥ (((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inl) =
        -((N.map fun t : ℝ => (t : ℂ)) *ᵥ
          (((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr)) ∧
      (Th - (Nᵀ * A⁻¹ * N).map fun t : ℝ => (t : ℂ)) *ᵥ
        (((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr) = kh := by
  set Z := (transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh
  have hKZ : transmission_blk A N Th *ᵥ Z = Sum.elim (0 : J → ℂ) kh := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec]
  obtain ⟨h1, h2⟩ := transmission_blk_mulVec A N Th Z
  rw [hKZ, Sum.elim_comp_inl] at h1
  rw [hKZ, Sum.elim_comp_inr] at h2
  have e1 : (A.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inl) =
      -((N.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inr)) :=
    eq_neg_of_add_eq_zero_left h1.symm
  refine ⟨e1, ?_⟩
  have hGA := transmission_inv_map_mul hA
  rw [transmission_map_mul, transmission_map_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  have e2 : (N.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inr) =
      -((A.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inl)) := by rw [e1, neg_neg]
  rw [e2, Matrix.mulVec_neg, Matrix.mulVec_neg]
  have e3 : (A⁻¹.map fun t : ℝ => (t : ℂ)) *ᵥ ((A.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inl)) =
      Z ∘ Sum.inl := by
    rw [Matrix.mulVec_mulVec, hGA, Matrix.one_mulVec]
  rw [e3, h2]
  change Th *ᵥ (Z ∘ Sum.inr) - -((Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inl)) = _
  abel

omit [Fintype P] [DecidableEq J] [DecidableEq P] in
private theorem transmission_map_mulVec (M : Matrix P J ℝ) (v : J → ℝ) :
    (M.map fun t : ℝ => (t : ℂ)) *ᵥ (fun x => (v x : ℂ)) = fun x => ((M *ᵥ v) x : ℂ) := by
  funext x
  simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

omit [Fintype P] [DecidableEq J] [DecidableEq P] in
/-- For real `S = Sᵀ`, `v^* S v` is real. -/
private theorem transmission_real_form (S : Matrix J J ℝ) (hS : Sᵀ = S) (v : J → ℂ) :
    (star v ⬝ᵥ ((S.map fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, map_sum, map_mul,
    Complex.conj_ofReal, Complex.star_def, Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : S j i = S i j := by
    conv_rhs => rw [← hS]
    rfl
  rw [this]
  ring

omit [DecidableEq J] [DecidableEq P] in
private theorem transmission_cross_form (N : Matrix J P ℝ) (x : J → ℂ) (y : P → ℂ) :
    (star x ⬝ᵥ ((N.map fun t : ℝ => (t : ℂ)) *ᵥ y) +
      star y ⬝ᵥ ((Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ x)).im = 0 := by
  have h : star y ⬝ᵥ ((Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ x) =
      (starRingEnd ℂ) (star x ⬝ᵥ ((N.map fun t : ℝ => (t : ℂ)) *ᵥ y)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.transpose_apply, Pi.star_apply,
      map_sum, map_mul, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, Complex.add_conj]
  simp

/-- `Im qᵀ R₀ q ≥ 0` for a real `q`, because `T̂` is passive. -/
private theorem transmission_blk_im {A : Matrix J J ℝ} (N : Matrix J P ℝ) {Th : Matrix P P ℂ}
    (hAs : Aᵀ = A) (hTp : IsPassive Th) (hK : IsUnit (transmission_blk A N Th).det)
    (q : J ⊕ P → ℂ) (hq : ∀ i, (q i).im = 0) :
    0 ≤ (q ⬝ᵥ ((transmission_blk A N Th)⁻¹ *ᵥ q)).im := by
  set y := (transmission_blk A N Th)⁻¹ *ᵥ q
  have hKy : transmission_blk A N Th *ᵥ y = q := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec]
  have hq' : ∀ i, (starRingEnd ℂ) (q i) = q i := fun i => Complex.conj_eq_iff_im.2 (hq i)
  have h1 : q ⬝ᵥ y = (starRingEnd ℂ) (star y ⬝ᵥ (transmission_blk A N Th *ᵥ y)) := by
    rw [hKy]
    simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj,
      hq']
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨h2, h3⟩ := transmission_blk_mulVec A N Th y
  have h4 : star y ⬝ᵥ (transmission_blk A N Th *ᵥ y) =
      star (y ∘ Sum.inl) ⬝ᵥ ((transmission_blk A N Th *ᵥ y) ∘ Sum.inl) +
        star (y ∘ Sum.inr) ⬝ᵥ ((transmission_blk A N Th *ᵥ y) ∘ Sum.inr) := by
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Function.comp_apply]
  rw [h2, h3, dotProduct_add, dotProduct_add] at h4
  have h5 := transmission_real_form A hAs (y ∘ Sum.inl)
  have h6 := transmission_cross_form N (y ∘ Sum.inl) (y ∘ Sum.inr)
  have h7 := hTp (y ∘ Sum.inr)
  rw [h1, Complex.conj_im, h4]
  simp only [Complex.add_im] at h6 ⊢
  linarith

/-- The root denominator: `qᵀ R₀ q = pᵀ A⁻¹ p + nᵀ R₀ n` with `n = N_bᵀ A⁻¹ p` on `Π`. -/
private theorem transmission_blk_den {A : Matrix J J ℝ} (N : Matrix J P ℝ) {Th : Matrix P P ℂ}
    (hAs : Aᵀ = A) (hT : Thᵀ = Th) (hK : IsUnit (transmission_blk A N Th).det)
    (hA : IsUnit A.det) (p : J → ℝ) :
    (Sum.elim (fun x => (p x : ℂ)) 0 : J ⊕ P → ℂ) ⬝ᵥ
        ((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim (fun x => (p x : ℂ)) 0) =
      ((p ⬝ᵥ (A⁻¹ *ᵥ p) : ℝ) : ℂ) +
        (Sum.elim 0 ((Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ fun x => ((A⁻¹ *ᵥ p) x : ℂ)) :
          J ⊕ P → ℂ) ⬝ᵥ ((transmission_blk A N Th)⁻¹ *ᵥ
            Sum.elim 0 ((Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ fun x => ((A⁻¹ *ᵥ p) x : ℂ))) := by
  set wc : J → ℂ := fun x => ((A⁻¹ *ᵥ p) x : ℂ) with hwc
  set q : J ⊕ P → ℂ := Sum.elim (fun x => (p x : ℂ)) 0 with hq
  set n : J ⊕ P → ℂ := Sum.elim 0 ((Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ wc) with hn
  set W : J ⊕ P → ℂ := Sum.elim wc 0 with hW
  set R := (transmission_blk A N Th)⁻¹
  have hKW : transmission_blk A N Th *ᵥ W = q + n := by
    obtain ⟨h1, h2⟩ := transmission_blk_mulVec A N Th W
    rw [← Sum.elim_comp_inl_inr (transmission_blk A N Th *ᵥ W), h1, h2]
    simp only [hW, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, hq, hn,
      hwc, transmission_map_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA,
      Matrix.one_mulVec]
    funext i
    rcases i with i | i <;> simp
  have hRq : R *ᵥ q = W - R *ᵥ n := by
    have : q = transmission_blk A N Th *ᵥ W - n := by rw [hKW]; abel
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK,
      Matrix.one_mulVec]
  have hqW : q ⬝ᵥ W = ((p ⬝ᵥ (A⁻¹ *ᵥ p) : ℝ) : ℂ) := by
    simp [hq, hW, hwc, dotProduct, Fintype.sum_sum_type]
  have hnW : n ⬝ᵥ W = 0 := by
    simp [hn, hW, dotProduct, Fintype.sum_sum_type]
  have hqn : q ⬝ᵥ (R *ᵥ n) = -(n ⬝ᵥ (R *ᵥ n)) := by
    rw [transmission_blk_dot_comm N hAs hT, hRq, dotProduct_sub, hnW, zero_sub]
  rw [hRq, dotProduct_sub, hqW, hqn, sub_neg_eq_add]

end Block
/-! ### The amplitude at the root, (38.21) and §38.2.4 -/

section Amplitude

variable {L : ℕ} {ιP : Type} [Fintype ιP] [DecidableEq ιP]

/-- Schur at the root: for `K` invertible and `D = r - E - ia - qᵀ R₀ q ≠ 0`, the amplitude is
`t = -√(a/κ) √κ (k̂ᵀ (R₀ q)_Π)/D`. -/
private theorem transmission_respAmp (v : punctSet L → ℝ) (E r a κ : ℝ)
    (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ)
    (hK : IsUnit (transmission_blk (cellMat L v E) N Th).det)
    (hD : ((r - E : ℝ) : ℂ) - Complex.I * a -
      (Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0 : punctSet L ⊕ ιP → ℂ) ⬝ᵥ
        ((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ
          Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0) ≠ 0) :
    respAmp L v E r a κ N Th kh =
      -((Real.sqrt (a / κ) * Real.sqrt κ : ℝ) : ℂ) *
        ((Sum.elim (0 : punctSet L → ℂ) kh) ⬝ᵥ ((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ
          Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0)) /
        (((r - E : ℝ) : ℂ) - Complex.I * a -
          (Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0 : punctSet L ⊕ ιP → ℂ) ⬝ᵥ
            ((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ
              Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0)) := by
  set q : punctSet L ⊕ ιP → ℂ := Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0 with hq
  set K := transmission_blk (cellMat L v E) N Th with hKdef
  set R := K⁻¹
  set D := ((r - E : ℝ) : ℂ) - Complex.I * a - q ⬝ᵥ (R *ᵥ q) with hDdef
  set M := respMat L v E r a N Th with hMdef
  have hM : M = Matrix.fromBlocks (Matrix.of fun _ _ => ((r - E : ℝ) : ℂ) - Complex.I * a)
      (Matrix.of fun _ j => q j) (Matrix.of fun j _ => q j) K := rfl
  let _ := K.invertibleOfIsUnitDet hK
  have hdet : M.det = K.det * D := by
    rw [hM, Matrix.det_fromBlocks₂₂, Matrix.det_unique (n := Unit), Matrix.invOf_eq_nonsing_inv]
    congr 1
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, hDdef, dotProduct,
      Matrix.mulVec]
    rw [sub_right_inj]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hMu : IsUnit M.det := by
    rw [hdet]; exact hK.mul (isUnit_iff_ne_zero.2 hD)
  set X : Unit ⊕ (punctSet L ⊕ ιP) → ℂ := Sum.elim (fun _ => D⁻¹) (-(D⁻¹ • (R *ᵥ q)))
    with hX
  have hKR : K *ᵥ (R *ᵥ q) = q := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec]
  have m1 : ∀ w : punctSet L ⊕ ιP → ℂ,
      ((Matrix.of fun (_ : Unit) j => q j) *ᵥ w) () = q ⬝ᵥ w := fun w => rfl
  have m2 : ∀ c : ℂ, ((Matrix.of fun (_ : Unit) (_ : Unit) => c) *ᵥ (fun _ => D⁻¹)) () =
      c * D⁻¹ := by
    intro c; simp [Matrix.mulVec, dotProduct]
  have m3 : ∀ c : ℂ, ((Matrix.of fun j (_ : Unit) => q j) *ᵥ (fun _ => c)) = c • q := by
    intro c; funext j; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hMX : M *ᵥ X = Pi.single (Sum.inl ()) 1 := by
    rw [hM, Matrix.fromBlocks_mulVec, hX, Sum.elim_comp_inl, Sum.elim_comp_inr]
    funext i
    rcases i with i | i
    · rw [Sum.elim_inl, Pi.add_apply, m2, m1, Pi.single_eq_same, dotProduct_neg,
        dotProduct_smul, smul_eq_mul]
      have hD0 : D ≠ 0 := hD
      have : ((r - E : ℝ) : ℂ) - Complex.I * a = D + q ⬝ᵥ (R *ᵥ q) := by rw [hDdef]; ring
      rw [this]
      field_simp
      ring
    · rw [Sum.elim_inr, m3, Matrix.mulVec_neg, Matrix.mulVec_smul, hKR]
      simp
  have hcol : ∀ j, M⁻¹ (Sum.inr j) (Sum.inl ()) = X (Sum.inr j) := by
    intro j
    have h := congrFun (congrArg (M⁻¹ *ᵥ ·) hMX) (Sum.inr j)
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMu, Matrix.one_mulVec,
      Matrix.mulVec_single_one] at h
    exact h.symm
  unfold respAmp
  rw [← hMdef]
  simp only [hcol, hX, Sum.elim_inr]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, Sum.elim_inr, Complex.ofReal_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have hD0 : D ≠ 0 := hD
  field_simp

end Amplitude
/-! ### The amplitude bound at a fixed jitter, (38.21) -/

section Point

variable {L : ℕ} {ιP : Type} [Fintype ιP] [DecidableEq ιP]

omit [DecidableEq ιP] in
/-- `‖N_bᵀ u‖² ≤ 3 ‖u‖²` from `‖N_b u‖² ≤ 3 ‖u‖²`. -/
private theorem transmission_layer_transpose {N : Matrix (punctSet L) ιP ℝ}
    (hN : IsLayerCoupling L N) (u : punctSet L → ℝ) :
    ∑ j, (Nᵀ *ᵥ u) j ^ 2 ≤ 3 * ∑ x, u x ^ 2 := by
  set y := Nᵀ *ᵥ u
  set S := ∑ j, y j ^ 2
  have h1 : S = u ⬝ᵥ (N *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [S, dotProduct, sq]
    rfl
  have h2 : (u ⬝ᵥ (N *ᵥ y)) ^ 2 ≤ (∑ x, u x ^ 2) * ∑ x, (N *ᵥ y) x ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 := hN.upper y
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← h1] at h2
  have h4 : S ^ 2 ≤ (∑ x, u x ^ 2) * (3 * S) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hU)
  rcases hS.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; positivity

omit [DecidableEq ιP] in
/-- `N_bᵀ` only sees `Z`. -/
private theorem transmission_layer_mask {N : Matrix (punctSet L) ιP ℝ}
    (hN : IsLayerCoupling L N) (u : punctSet L → ℝ) :
    Nᵀ *ᵥ u = Nᵀ *ᵥ fun x => if (x : Plane) ∈ rimSet L then u x else 0 := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (x : Plane) ∈ rimSet L
  · simp [h]
  · simp [h, hN.rim x j h]

omit [DecidableEq ιP] in
/-- `‖n‖² ≤ 3 ‖P_{Z⁺} A⁻¹ p‖²` for `n = N_bᵀ A⁻¹ p`. -/
private theorem transmission_n_sq {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N)
    (v : punctSet L → ℝ) (E : ℝ) :
    ∑ j, ‖((Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ
      fun x => (((cellMat L v E)⁻¹ *ᵥ rootCol L) x : ℂ)) j‖ ^ 2 ≤ 3 * rimResp L v E := by
  rw [transmission_map_mulVec]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [transmission_layer_mask hN]
  refine (transmission_layer_transpose hN _).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  by_cases h : (x : Plane) ∈ rimSet L
  · simp [h, transmission_rim_plus h]
  · simp only [h, ite_false]
    split_ifs <;> simp [sq_nonneg]

/-- (38.21) at a fixed potential: with `D = r - E - ia - qᵀ R q`, `|D| ≤ κ(2 + C_d + 12Λ)` and
`Im D ≤ -a`, so `|t|² ≥ a |qᵀ R k̂|² / (κ(2 + C_d + 12Λ))²`. -/
private theorem transmission_point (v : punctSet L → ℝ) (E κ a b₀ d Cd Λ : ℝ)
    (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ)
    (hN : IsLayerCoupling L N) (hTs : Thᵀ = Th) (hTp : IsPassive Th)
    (hA : IsUnit (cellMat L v E).det)
    (hK : IsUnit (transmission_blk (cellMat L v E) N Th).det)
    (hKi : shellMatrix_Op (transmission_blk (cellMat L v E) N Th)⁻¹ Λ)
    (hκ : 0 < κ) (ha : 0 < a) (haκ : a ≤ κ) (hb₀ : |b₀| ≤ 1) (hd : |d| ≤ Cd * κ)
    (hrim : rimResp L v E ≤ 4 * κ) (hΛ : 0 ≤ Λ) :
    a * ‖(Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0 : punctSet L ⊕ ιP → ℂ) ⬝ᵥ
        ((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ Sum.elim 0 kh)‖ ^ 2 /
        (κ * (2 + Cd + 12 * Λ)) ^ 2 ≤
      ‖respAmp L v E (rootPot L v E κ b₀ d) a κ N Th kh‖ ^ 2 := by
  set A := cellMat L v E with hAdef
  set K := transmission_blk A N Th with hKdef
  set R := K⁻¹
  set q : punctSet L ⊕ ιP → ℂ := Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0 with hq
  set k : punctSet L ⊕ ιP → ℂ := Sum.elim 0 kh with hk
  set n : punctSet L ⊕ ιP → ℂ := Sum.elim 0 ((Nᵀ.map fun t : ℝ => (t : ℂ)) *ᵥ
    fun x => ((A⁻¹ *ᵥ rootCol L) x : ℂ)) with hn
  have hAs : Aᵀ = A := transmission_cellMat_transpose L v E
  have hden := transmission_blk_den N hAs hTs hK hA (rootCol L)
  rw [← hn] at hden
  set D : ℂ := ((rootPot L v E κ b₀ d - E : ℝ) : ℂ) - Complex.I * a - q ⬝ᵥ (R *ᵥ q) with hDdef
  have hD' : D = ((κ * b₀ + d : ℝ) : ℂ) - Complex.I * a - n ⬝ᵥ (R *ᵥ n) := by
    rw [hDdef, hden]
    simp only [rootPot, calRoot]
    push_cast
    ring
  -- the size of `n`
  have hn2 : shellMatrix_nrm n ^ 2 ≤ 12 * κ := by
    rw [transmission_nrm_sq, hn, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, Sum.elim_inr]
    have := transmission_n_sq hN v E
    linarith
  have hnRn : ‖n ⬝ᵥ (R *ᵥ n)‖ ≤ 12 * κ * Λ := by
    refine (transmission_dot_le _ _).trans ?_
    have h1 := hKi n
    have h2 := transmission_nrm_nonneg n
    calc shellMatrix_nrm n * shellMatrix_nrm (R *ᵥ n) ≤
        shellMatrix_nrm n * (Λ * shellMatrix_nrm n) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = Λ * shellMatrix_nrm n ^ 2 := by ring
      _ ≤ Λ * (12 * κ) := mul_le_mul_of_nonneg_left hn2 hΛ
      _ = 12 * κ * Λ := by ring
  have hnreal : ∀ i, (n i).im = 0 := by
    intro i
    rcases i with i | i
    · simp [hn]
    · simp only [hn, Sum.elim_inr, transmission_map_mulVec, Complex.ofReal_im]
  have him := transmission_blk_im N hAs hTp hK n hnreal
  have hDim : D.im ≤ -a := by
    rw [hD']
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    linarith
  have hDpos : 0 < ‖D‖ := by
    have : a ≤ ‖D‖ := by
      have := Complex.abs_im_le_norm D
      rw [abs_le] at this
      linarith
    linarith
  have hDle : ‖D‖ ≤ κ * (2 + Cd + 12 * Λ) := by
    rw [hD']
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have h1 : |κ * b₀ + d| ≤ κ + Cd * κ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hd)
      rw [abs_mul, abs_of_pos hκ]
      nlinarith [abs_nonneg b₀]
    nlinarith
  have hD0 : D ≠ 0 := norm_pos_iff.1 hDpos
  have ht : respAmp L v E (rootPot L v E κ b₀ d) a κ N Th kh =
      -((Real.sqrt (a / κ) * Real.sqrt κ : ℝ) : ℂ) * (k ⬝ᵥ (R *ᵥ q)) / D :=
    transmission_respAmp v E (rootPot L v E κ b₀ d) a κ N Th kh hK hD0
  rw [ht]
  have hcomm : k ⬝ᵥ (R *ᵥ q) = q ⬝ᵥ (R *ᵥ k) := transmission_blk_dot_comm N hAs hTs k q
  rw [hcomm]
  have hs : Real.sqrt (a / κ) * Real.sqrt κ = Real.sqrt a := by
    rw [← Real.sqrt_mul (div_nonneg ha.le hκ.le), div_mul_cancel₀ _ hκ.ne']
  rw [hs, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow (Real.sqrt a), Real.sq_sqrt ha.le]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hDpos 2)
    (pow_le_pow_left₀ hDpos.le hDle 2)

end Point
/-! ### The fibre of a fixed shift, §38.2.4 -/

section Fiber

variable {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

omit [DecidableEq J] in
/-- The jitter law gives full mass to the box `|ζ_x| ≤ w_x`. -/
private theorem transmission_box_full (wd : J → ℝ) (hwd : ∀ x, 0 < wd x) :
    Measure.pi (fun x => bumpLaw (wd x)) {ζ | ¬ ∀ x, |ζ x| ≤ wd x} = 0 := by
  have := fun x => transmission_bumpLaw_prob (hwd x)
  have : {ζ : J → ℝ | ¬ ∀ x, |ζ x| ≤ wd x} =
      ⋃ x, Function.eval x ⁻¹' (Set.Icc (-wd x) (wd x))ᶜ := by
    ext ζ
    simp [abs_le]
  rw [this]
  exact measure_iUnion_null fun x => Measure.pi_eval_preimage_null _
    (transmission_bumpLaw_compl (hwd x))

/-- The revealing with `θ = 1/(18(s + 1)(F_*(0) + 1))`: the jitters in the box with
`‖qᵀ R k‖ ≥ g₀ (θwτ)^s θ w u` have mass at least `1/2`. -/
private theorem transmission_fiber (K0 : Matrix (J ⊕ P) (J ⊕ P) ℂ) (wd : J → ℝ)
    (hwd : ∀ x, 0 < wd x) {s : ℕ} (pth : Fin (s + 1) → J) (hinj : Function.Injective pth)
    {w : ℝ} (hw : ∀ m, wd (pth m) = w) (q k : J ⊕ P → ℂ) {g₀ τ uf : ℝ}
    (hw0 : 0 ≤ w) (hτ : 0 ≤ τ) (hg : 0 ≤ g₀)
    (H1 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) → IsUnit (transmission_jit K0 ζ).det)
    (H2 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) →
      g₀ ≤ ‖((transmission_jit K0 ζ)⁻¹ *ᵥ k) (Sum.inl (pth 0))‖)
    (H3 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) → ∀ m : Fin s,
      τ ≤ ‖(transmission_jit K0 ζ)⁻¹ (Sum.inl (pth m.succ)) (Sum.inl (pth m.castSucc))‖)
    (H4 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) →
      uf ≤ ‖(q ᵥ* (transmission_jit K0 ζ)⁻¹) (Sum.inl (pth (Fin.last s)))‖)
    (H5 : ∀ ζ : J → ℝ, (∀ x, |ζ x| ≤ wd x) → ∀ x,
      wd x * ‖(transmission_jit K0 ζ)⁻¹ (Sum.inl x) (Sum.inl x)‖ ≤ 1 / 2) :
    ENNReal.ofReal (1 / 2) ≤ Measure.pi (fun x => bumpLaw (wd x)) {ζ | (∀ x, |ζ x| ≤ wd x) ∧
      g₀ * ((1 / (18 * (s + 1) * (bumpF 0 + 1))) * w * τ) ^ s *
        ((1 / (18 * (s + 1) * (bumpF 0 + 1))) * w * uf) ≤
        ‖q ⬝ᵥ ((transmission_jit K0 ζ)⁻¹ *ᵥ k)‖} := by
  have := fun x => transmission_bumpLaw_prob (hwd x)
  set θ : ℝ := 1 / (18 * (s + 1) * (bumpF 0 + 1)) with hθdef
  have hF : 0 < bumpF 0 + 1 := by linarith [bumpF_spec.2.1 0]
  have hθ : 0 ≤ θ := by positivity
  have hrev := transmission_reveal K0 wd hwd pth hinj hw q k hθ hw0 hτ hg H1 H2 H3 H4 H5
  have hhalf : ((s : ℝ) + 1) * (9 * θ * (bumpF 0 + 1)) = 1 / 2 := by
    rw [hθdef]; field_simp; ring
  rw [hhalf] at hrev
  set ν := Measure.pi fun x => bumpLaw (wd x)
  set G := {ζ : J → ℝ | (∀ x, |ζ x| ≤ wd x) ∧
      g₀ * (θ * w * τ) ^ s * (θ * w * uf) ≤ ‖q ⬝ᵥ ((transmission_jit K0 ζ)⁻¹ *ᵥ k)‖}
  set B := {ζ : J → ℝ | (∀ x, |ζ x| ≤ wd x) ∧
      ‖q ⬝ᵥ ((transmission_jit K0 ζ)⁻¹ *ᵥ k)‖ < g₀ * (θ * w * τ) ^ s * (θ * w * uf)}
  have hcov : (Set.univ : Set (J → ℝ)) ⊆ (G ∪ B) ∪ {ζ | ¬ ∀ x, |ζ x| ≤ wd x} := by
    intro ζ _
    by_cases hb : ∀ x, |ζ x| ≤ wd x
    · by_cases hlt : ‖q ⬝ᵥ ((transmission_jit K0 ζ)⁻¹ *ᵥ k)‖ <
          g₀ * (θ * w * τ) ^ s * (θ * w * uf)
      · exact Or.inl (Or.inr ⟨hb, hlt⟩)
      · exact Or.inl (Or.inl ⟨hb, not_lt.1 hlt⟩)
    · exact Or.inr hb
  have h1 : (1 : ℝ≥0∞) ≤ ν G + ENNReal.ofReal (1 / 2) := by
    calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
      _ ≤ ν ((G ∪ B) ∪ {ζ | ¬ ∀ x, |ζ x| ≤ wd x}) := measure_mono hcov
      _ ≤ ν (G ∪ B) + ν {ζ | ¬ ∀ x, |ζ x| ≤ wd x} := measure_union_le _ _
      _ = ν (G ∪ B) := by rw [transmission_box_full wd hwd, add_zero]
      _ ≤ ν G + ν B := measure_union_le _ _
      _ ≤ ν G + ENNReal.ofReal (1 / 2) := add_le_add le_rfl hrev
  have h2 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h2] at h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1

/-- A diagonal jitter of size at most `δ` has operator norm at most `δ`. -/
private theorem transmission_jitdiag_Op (ζ : J → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, |ζ x| ≤ δ) :
    shellMatrix_Op (Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) (0 : P → ℂ))) δ := by
  refine transmission_Op_diag _ hδ fun i => ?_
  rcases i with i | i
  · simpa [Complex.norm_real] using h i
  · simpa using hδ

/-- Perturbation by a jitter: `R(ζ) - R⁰ = -R(ζ) diag(ζ) R⁰`. -/
private theorem transmission_jit_sub (K0 : Matrix (J ⊕ P) (J ⊕ P) ℂ) (ζ : J → ℝ)
    (hK : IsUnit K0.det) (hK' : IsUnit (transmission_jit K0 ζ).det) :
    (transmission_jit K0 ζ)⁻¹ - K0⁻¹ = (transmission_jit K0 ζ)⁻¹ *
      (-Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) 0)) * K0⁻¹ := by
  rw [transmission_resolvent hK hK']
  congr 2
  unfold transmission_jit
  abel

/-- For `‖R⁰‖ ≤ Λ`, `|ζ_x| ≤ δ`, `δΛ ≤ 1/4`: `R(ζ)` exists, `‖R(ζ)‖ ≤ 2Λ`,
`‖R(ζ) - R⁰‖ ≤ 2Λ²δ` and `‖R(ζ)v - R⁰v‖ ≤ 2Λ ‖diag(ζ) R⁰ v‖`. -/
private theorem transmission_jit_bounds (K0 : Matrix (J ⊕ P) (J ⊕ P) ℂ) {Λ δ : ℝ}
    (hK : IsUnit K0.det) (hKi : shellMatrix_Op K0⁻¹ Λ) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ)
    (hδΛ : δ * Λ ≤ 1 / 4) (ζ : J → ℝ) (hζ : ∀ x, |ζ x| ≤ δ) :
    IsUnit (transmission_jit K0 ζ).det ∧ shellMatrix_Op (transmission_jit K0 ζ)⁻¹ (2 * Λ) ∧
      (∀ i j, ‖(transmission_jit K0 ζ)⁻¹ i j - K0⁻¹ i j‖ ≤ 2 * Λ * δ * Λ) ∧
      ∀ v, shellMatrix_nrm ((transmission_jit K0 ζ)⁻¹ *ᵥ v - K0⁻¹ *ᵥ v) ≤
        2 * Λ * shellMatrix_nrm (Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) 0) *ᵥ
          (K0⁻¹ *ᵥ v)) := by
  have hD := transmission_jitdiag_Op (P := P) ζ hδ hζ
  obtain ⟨hu, hi⟩ := transmission_perturb hK hKi hD hΛ (by linarith)
  have hu' : IsUnit (transmission_jit K0 ζ).det := hu
  have hsub := transmission_jit_sub K0 ζ hK hu'
  refine ⟨hu', hi, fun i j => ?_, fun v => ?_⟩
  · rw [← Matrix.sub_apply, hsub]
    have hDn : shellMatrix_Op (-Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) (0 : P → ℂ))) δ := by
      intro u
      rw [Matrix.neg_mulVec, transmission_nrm_neg]
      exact hD u
    have hO := transmission_Op_mul (by positivity) (transmission_Op_mul (by positivity) hi hDn) hKi
    exact transmission_Op_entry hO i j
  · rw [← Matrix.sub_mulVec, hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.neg_mulVec, Matrix.mulVec_neg, transmission_nrm_neg]
    exact hi _

end Fiber
/-! ### The cell at zero jitter: geometry -/

section Geometry

private theorem transmission_mem_core {L : ℕ} (x : Plane) :
    x ∈ coreSet L ↔ planeDist x 0 ≤ L := by
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero]
  omega

private theorem transmission_mem_cell {L : ℕ} (x : Plane) (h : planeDist x 0 + 1 ≤ 10 * L) :
    x ∈ cellSet L := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, planeDist,
    Prod.fst_zero, Prod.snd_zero, sub_zero] at h ⊢
  omega

private theorem transmission_mem_punct' {L : ℕ} (x : Plane) (h0 : 1 ≤ planeDist x 0)
    (h : planeDist x 0 + 1 ≤ 10 * L) : x ∈ punctSet L := by
  refine Finset.mem_erase.2 ⟨fun hx => ?_, transmission_mem_cell x h⟩
  subst hx
  simp [planeDist] at h0

private theorem transmission_mem_far {L : ℕ} (x : Plane) (hx : x ∈ cellSet L)
    (h : L + 2 ≤ planeDist x 0) : x ∈ farShell L := by
  refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hx, fun hc => ?_⟩, h⟩
  have := (transmission_mem_core x).1 hc
  omega

private theorem transmission_far_dist {L : ℕ} {x : Plane} (hx : x ∈ farShell L) :
    L + 2 ≤ planeDist x 0 ∧ x ∉ coreSet L := by
  simp only [farShell, shellSet, Finset.mem_filter, Finset.mem_sdiff] at hx
  exact ⟨hx.2, hx.1.2⟩

private theorem transmission_rim_dist {L : ℕ} {x : Plane} (hx : x ∈ rimSet L) :
    planeDist x 0 = 10 * L := (Finset.mem_filter.1 hx).2

private theorem transmission_rootCol_far {L : ℕ} (x : punctSet L)
    (h : 2 ≤ planeDist (x : Plane) 0) : rootCol L x = 0 := by
  unfold rootCol
  have : ¬ planeAdj (x : Plane) 0 := by
    unfold planeAdj
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at h ⊢
    omega
  simp [this]

private theorem transmission_rootCol_sq (L : ℕ) : ∑ x : punctSet L, rootCol L x ^ 2 ≤ 4 := by
  have h := transmission_adj_sum L 0 (fun _ => (1 : ℝ)) zero_le_one (fun _ _ => le_rfl)
  rw [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : planeAdj (x : Plane) 0 ↔ planeAdj 0 (x : Plane) := by
    unfold planeAdj; omega
  unfold rootCol
  by_cases hx : planeAdj (x : Plane) 0
  · simp [hx, hs.1 hx]
  · simp [hx, mt hs.2 hx]

end Geometry

/-! ### The cell at zero jitter: operator bounds -/

section Zero

variable {L : ℕ} {ιP : Type} [Fintype ιP] [DecidableEq ιP]

private theorem transmission_Op_of_sq {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι κ ℂ}
    {c t : ℝ} (h : ∀ u, ∑ i, ‖(M *ᵥ u) i‖ ^ 2 ≤ c * ∑ j, ‖u j‖ ^ 2) (hc : c ≤ t ^ 2)
    (ht : 0 ≤ t) : shellMatrix_Op M t := by
  intro u
  have h1 := h u
  rw [← transmission_nrm_sq, ← transmission_nrm_sq] at h1
  have h2 : shellMatrix_nrm (M *ᵥ u) ^ 2 ≤ (t * shellMatrix_nrm u) ^ 2 := by
    rw [mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  exact (pow_le_pow_iff_left₀ (transmission_nrm_nonneg _)
    (mul_nonneg ht (transmission_nrm_nonneg _)) two_ne_zero).1 h2

omit [DecidableEq ιP] in
private theorem transmission_layer_Op {N : Matrix (punctSet L) ιP ℝ} (hN : IsLayerCoupling L N) :
    shellMatrix_Op (N.map fun t : ℝ => (t : ℂ)) 2 ∧
      shellMatrix_Op (Nᵀ.map fun t : ℝ => (t : ℂ)) 2 := by
  refine ⟨transmission_Op_of_sq (c := 3) (fun u => transmission_map_upper N hN.upper u)
    (by norm_num) (by norm_num),
    transmission_Op_of_sq (c := 3) (fun u => transmission_map_upper Nᵀ
      (transmission_layer_transpose hN) u) (by norm_num) (by norm_num)⟩

/-- `‖K⁰⁻¹‖ ≤ 27 X² Y` for `‖A⁻¹‖ ≤ 2X`, `‖𝓑⁻¹‖ ≤ Y`, `X, Y ≥ 1`. -/
private theorem transmission_K0_bound (v : punctSet L → ℝ) (E : ℝ) {N : Matrix (punctSet L) ιP ℝ}
    {Th : Matrix ιP ιP ℂ} (hN : IsLayerCoupling L N) {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hA : IsUnit (cellMat L v E).det) (hAi : resOpLe (cellMat L v E)⁻¹ (2 * X))
    (hB : IsUnit (schurB L v E N Th).det) (hBi : resOpLe (schurB L v E N Th)⁻¹ Y) :
    IsUnit (transmission_blk (cellMat L v E) N Th).det ∧
      shellMatrix_Op (transmission_blk (cellMat L v E) N Th)⁻¹ (27 * X ^ 2 * Y) := by
  obtain ⟨hN1, hN2⟩ := transmission_layer_Op hN
  have hAi' := transmission_Op_map_res (by linarith) hAi
  have hBi' := transmission_Op_of_res (by linarith) hBi
  obtain ⟨hu, hi⟩ := transmission_blk_inv_bound N hA (by linarith) (by linarith) hAi' hN1 hN2
    hB hBi'
  refine ⟨hu, transmission_Op_mono hi ?_⟩
  have h1 : X ≤ X ^ 2 := by nlinarith
  have h2 : 1 ≤ X ^ 2 := by nlinarith
  have h3 : X * Y ≤ X ^ 2 * Y := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : Y ≤ X ^ 2 * Y := by nlinarith
  have h5 : X ≤ X ^ 2 * Y := by nlinarith
  nlinarith

/-- `ε_c ≤ 2X` for `‖A⁻¹‖ ≤ X`. -/
private theorem transmission_eps_le (v : punctSet L → ℝ) (E : ℝ) {X : ℝ} (hX : 0 ≤ X)
    (hAi : resOpLe (cellMat L v E)⁻¹ X) : shellResp L v E ≤ 2 * X := by
  unfold shellResp
  rw [show 2 * X = Real.sqrt ((2 * X) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  refine Real.sqrt_le_sqrt ?_
  have h1 := hAi (rootCol L)
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h2 := transmission_rootCol_sq L
  calc ∑ x : punctSet L, (if (x : Plane) ∈ coreSet L then 0 else
        ((cellMat L v E)⁻¹ *ᵥ rootCol L) x ^ 2)
      ≤ ∑ x, ((cellMat L v E)⁻¹ *ᵥ rootCol L) x ^ 2 :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> simp [sq_nonneg]
    _ ≤ X ^ 2 * ∑ x, rootCol L x ^ 2 := h1
    _ ≤ X ^ 2 * 4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (2 * X) ^ 2 := by ring

/-- `‖(T̂ - i)⁻¹‖ ≤ 1` for a passive `T̂`. -/
private theorem transmission_Th_sub_I {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Th : Matrix ι ι ℂ} (hTp : IsPassive Th) :
    IsUnit (Th - Complex.I • 1).det ∧ shellMatrix_Op (Th - Complex.I • 1)⁻¹ 1 := by
  refine transmission_inv_of_lower fun u => ?_
  have h1 := hTp u
  have e : star u ⬝ᵥ ((Th - Complex.I • 1) *ᵥ u) =
      star u ⬝ᵥ (Th *ᵥ u) - Complex.I * ((shellMatrix_nrm u ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, transmission_nrm_sq]
    congr 2
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have h2 : shellMatrix_nrm u ^ 2 ≤ -(star u ⬝ᵥ ((Th - Complex.I • 1) *ᵥ u)).im := by
    rw [e]
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    linarith
  have h3 : -(star u ⬝ᵥ ((Th - Complex.I • 1) *ᵥ u)).im ≤
      shellMatrix_nrm u * shellMatrix_nrm ((Th - Complex.I • 1) *ᵥ u) := by
    refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
    refine (transmission_dot_le _ _).trans (le_of_eq ?_)
    congr 1
    simp [shellMatrix_nrm]
  have hn := transmission_nrm_nonneg u
  rcases hn.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero, one_mul]; exact transmission_nrm_nonneg _

end Zero
/-! ### The source and the target at zero jitter, (38.24) -/

section SourceTarget

variable {L : ℕ} {ιP : Type} [Fintype ιP] [DecidableEq ιP]

/-- The source: for `z = (R⁰ k̂)_J`, `b = (R⁰ k̂)_Π` there is `j ∈ Z⁺` with
`|z_j| ≥ ‖b‖/(420 L)`, because `A z = -N_b b` and `‖N_b b‖ ≥ ‖b‖` live on `Z`. -/
private theorem transmission_source (hL : 1 ≤ L) (v : punctSet L → ℝ) (E : ℝ)
    {N : Matrix (punctSet L) ιP ℝ} {Th : Matrix ιP ιP ℂ} (kh : ιP → ℂ)
    (hN : IsLayerCoupling L N) (hA : IsUnit (cellMat L v E).det)
    (hK : IsUnit (transmission_blk (cellMat L v E) N Th).det)
    (hv : ∀ x : punctSet L, (x : Plane) ∈ rimSet L → |v x - E| ≤ 5)
    (hb : 0 < shellMatrix_nrm
      (((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr)) :
    ∃ j : punctSet L, (j : Plane) ∈ rimPlus L ∧
      shellMatrix_nrm (((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr) /
          (420 * L) ≤
        ‖((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ Sum.elim 0 kh) (Sum.inl j)‖ := by
  set Z := (transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ Sum.elim 0 kh
  set β := shellMatrix_nrm (Z ∘ Sum.inr)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set m := β / (420 * L) with hm
  have hm0 : 0 ≤ m := by positivity
  by_contra hcon
  have hlt : ∀ j : punctSet L, (j : Plane) ∈ rimPlus L → ‖Z (Sum.inl j)‖ ≤ m := by
    intro j hj
    by_contra h
    exact hcon ⟨j, hj, (not_le.1 h).le⟩
  obtain ⟨hsrc, -⟩ := transmission_blk_src N hK hA kh
  -- the rows on `Z`
  have hrow : ∀ x : punctSet L, ‖((N.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inr)) x‖ ≤ 9 * m := by
    intro x
    by_cases hx : (x : Plane) ∈ rimSet L
    · have e : ((N.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inr)) x =
          -((((cellMat L v E).map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inl)) x) := by
        rw [hsrc, Pi.neg_apply, neg_neg]
      rw [e, norm_neg]
      have h1 := transmission_row_bound L v E (Z ∘ Sum.inl) x hm0 fun y hy =>
        hlt y (transmission_rim_adj hx (transmission_mem_punct y) hy)
      have h2 : |v x - E| * ‖(Z ∘ Sum.inl) x‖ ≤ 5 * m :=
        mul_le_mul (hv x hx) (hlt x (transmission_rim_plus hx)) (norm_nonneg _) (by norm_num)
      linarith
    · have : ((N.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inr)) x = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hN.rim x _ hx,
          Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
      rw [this, norm_zero]
      positivity
  have hlow := transmission_map_lower N (c := 1) (fun u => by rw [one_mul]; exact hN.lower u)
    (Z ∘ Sum.inr)
  rw [one_mul, ← transmission_nrm_sq] at hlow
  have hsum : ∑ x : punctSet L, ‖((N.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inr)) x‖ ^ 2 ≤
      (21 * L + 1) ^ 2 * (9 * m) ^ 2 := by
    calc _ ≤ ∑ _x : punctSet L, (9 * m) ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hrow x) 2
      _ = (Fintype.card (punctSet L) : ℝ) * (9 * m) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (transmission_card L) (sq_nonneg _)
  have h1 : β ^ 2 ≤ ((21 * L + 1) * (9 * m)) ^ 2 := by rw [mul_pow]; linarith
  have h2 : (21 * L + 1) * (9 * m) ≤ 198 / 420 * β := by
    rw [hm]
    rw [show (21 * (L : ℝ) + 1) * (9 * (β / (420 * L))) = (189 * L + 9) / L * β / 420 by
      field_simp; ring]
    have : (189 * (L : ℝ) + 9) / L ≤ 198 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_right this hb.le
    linarith
  have h3 : β ^ 2 ≤ (198 / 420 * β) ^ 2 :=
    h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
  nlinarith

/-- The target: if `𝒜 U = c p` and `‖P_Σ U‖ ≥ μ`, some `i ∈ Σ'` has `|U_i| ≥ μ/(420 L)`;
a point at radius `L + 1` is recovered from the row of `𝒜` at its outward neighbour. -/
private theorem transmission_target (hL : 1 ≤ L) {C₀ κ' e : ℝ}
    {M : Matrix (punctSet L) (punctSet L) ℂ} (hM : IsShellMatrix L C₀ κ' 6 e M)
    (U : punctSet L → ℂ) (c : ℂ) (hU : M *ᵥ U = c • fun x => ((rootCol L x : ℝ) : ℂ))
    {μ : ℝ} (hμ : 0 < μ)
    (hlow : μ ≤ Real.sqrt (∑ x : punctSet L,
      if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2)) :
    ∃ i : punctSet L, (i : Plane) ∈ farShell L ∧ μ / (420 * L) ≤ ‖U i‖ := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set m := μ / (420 * L) with hm
  have hm0 : 0 ≤ m := by positivity
  by_contra hcon
  have hlt : ∀ i : punctSet L, (i : Plane) ∈ farShell L → ‖U i‖ ≤ m := by
    intro i hi
    by_contra h
    exact hcon ⟨i, hi, (not_le.1 h).le⟩
  have hall : ∀ x : punctSet L, (x : Plane) ∉ coreSet L → ‖U x‖ ≤ 10 * m := by
    intro x hx
    by_cases hf : (x : Plane) ∈ farShell L
    · linarith [hlt x hf]
    have hd1 : L + 1 ≤ planeDist (x : Plane) 0 := by
      have := (transmission_mem_core (L := L) (x : Plane)).not.1 hx
      omega
    have hd2 : planeDist (x : Plane) 0 = L + 1 := by
      by_contra hne
      exact hf (transmission_mem_far _ (transmission_mem_punct x) (by omega))
    obtain ⟨x', hadj, hdist, hother⟩ := transmission_outward_plane hL _ hd2
    have hx'm : x' ∈ punctSet L := transmission_mem_punct' x' (by omega) (by omega)
    set y' : punctSet L := ⟨x', hx'm⟩ with hy'
    have hy'far : (y' : Plane) ∈ farShell L :=
      transmission_mem_far _ (transmission_mem_punct y') (by simp [hy', hdist])
    have hy'core : (y' : Plane) ∉ coreSet L := (transmission_far_dist hy'far).2
    have hy'rim : (y' : Plane) ∉ rimSet L := by
      intro hr
      have := transmission_rim_dist hr
      simp only [hy'] at this
      omega
    obtain ⟨d, hd, hrowd⟩ := hM.row_shell y' hy'core hy'rim
    have hzero : (M *ᵥ U) y' = 0 := by
      rw [hU, Pi.smul_apply, transmission_rootCol_far y' (by simp [hy', hdist])]
      simp
    have hexp : (M *ᵥ U) y' =
        (∑ y : punctSet L, (if planeAdj (y' : Plane) y then U y else 0)) + d * U y' := by
      simp only [Matrix.mulVec, dotProduct, hrowd, add_mul, Finset.sum_add_distrib, cellAdj,
        Matrix.of_apply]
      congr 1
      · refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      · rw [Finset.sum_eq_single y' (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
        simp
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (punctSet L))
      (fun y => if planeAdj (y' : Plane) y then U y else 0) (Finset.mem_univ x)
    have hxadj : planeAdj (y' : Plane) x := hadj
    simp only [hxadj, ite_true] at hsplit
    have hUx : U x = -(∑ y ∈ Finset.univ.erase x, (if planeAdj (y' : Plane) y then U y else 0)) -
        d * U y' := by
      rw [hexp, ← hsplit] at hzero
      linear_combination hzero
    have hb1 : ‖∑ y ∈ Finset.univ.erase x, (if planeAdj (y' : Plane) y then U y else 0)‖ ≤
        4 * m := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y ∈ Finset.univ.erase x, ‖if planeAdj (y' : Plane) y then U y else 0‖
          ≤ ∑ y ∈ Finset.univ.erase x, (if planeAdj (y' : Plane) y then m else 0) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyx : y ≠ x := Finset.ne_of_mem_erase hy
            by_cases hya : planeAdj (y' : Plane) y
            · simp only [hya, ite_true]
              exact hlt y (transmission_mem_far _ (transmission_mem_punct y)
                (hother _ hya fun h => hyx (Subtype.ext h)))
            · simp [hya]
        _ ≤ ∑ y : punctSet L, (if planeAdj (y' : Plane) y then m else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x _)
              (fun y _ _ => by
                by_cases hya : planeAdj (y' : Plane) y
                · simp only [hya, ite_true]; exact hm0
                · simp only [hya, ite_false]; exact le_rfl)
        _ ≤ 4 * m := transmission_adj_sum L (y' : Plane) (fun _ => m) hm0 fun _ _ => le_rfl
    have hb2 : ‖d * U y'‖ ≤ 6 * m := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hd (hlt y' hy'far) (norm_nonneg _) (by norm_num)
    rw [hUx]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith
  have hsum : ∑ x : punctSet L, (if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) ≤
      ((21 * L + 1) * (10 * m)) ^ 2 := by
    calc _ ≤ ∑ _x : punctSet L, (10 * m) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with hx
          · positivity
          · exact pow_le_pow_left₀ (norm_nonneg _) (hall x hx) 2
      _ = (Fintype.card (punctSet L) : ℝ) * (10 * m) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (21 * L + 1) ^ 2 * (10 * m) ^ 2 :=
          mul_le_mul_of_nonneg_right (transmission_card L) (sq_nonneg _)
      _ = _ := by ring
  have h1 : μ ≤ (21 * L + 1) * (10 * m) := by
    refine hlow.trans ?_
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (21 * L + 1) * (10 * m))]
    exact Real.sqrt_le_sqrt hsum
  have h2 : (21 * L + 1) * (10 * m) ≤ 220 / 420 * μ := by
    rw [hm]
    rw [show (21 * (L : ℝ) + 1) * (10 * (μ / (420 * L))) = (210 * L + 10) / L * μ / 420 by
      field_simp; ring]
    have : (210 * (L : ℝ) + 10) / L ≤ 220 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_right this hμ.le
    linarith
  linarith

end SourceTarget
/-! ### The weight `ρ` and the jittered matrix -/

section Rho

variable {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

/-- `√ρ = ‖(T̂ - i)⁻¹ k̂‖ ≤ 10 X ‖b‖` for `b = (R⁰ k̂)_Π`, since `k̂ = 𝓑 b`. -/
private theorem transmission_rho {A : Matrix J J ℝ} (N : Matrix J P ℝ) {Th : Matrix P P ℂ}
    (hA : IsUnit A.det) (hK : IsUnit (transmission_blk A N Th).det) (hTp : IsPassive Th)
    {X : ℝ} (hX : 1 ≤ X) (hAi : shellMatrix_Op (A⁻¹.map fun t : ℝ => (t : ℂ)) (2 * X))
    (hN : shellMatrix_Op (N.map fun t : ℝ => (t : ℂ)) 2)
    (hNt : shellMatrix_Op (Nᵀ.map fun t : ℝ => (t : ℂ)) 2) (kh : P → ℂ) :
    Real.sqrt (vecSq ((Th - Complex.I • 1)⁻¹ *ᵥ kh)) ≤
      10 * X * shellMatrix_nrm (((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr) := by
  set b := ((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr
  obtain ⟨-, hB⟩ := transmission_blk_src N hK hA kh
  obtain ⟨hWu, hWi⟩ := transmission_Th_sub_I hTp
  set W := Th - Complex.I • (1 : Matrix P P ℂ)
  set M := (Nᵀ * A⁻¹ * N).map fun t : ℝ => (t : ℂ)
  have hM : shellMatrix_Op M (2 * (2 * X) * 2) := by
    have e : M = (Nᵀ.map fun t : ℝ => (t : ℂ)) * (A⁻¹.map fun t : ℝ => (t : ℂ)) *
        (N.map fun t : ℝ => (t : ℂ)) := by
      simp only [M, transmission_map_mul]
    rw [e]
    exact transmission_Op_mul (by positivity) (transmission_Op_mul (by norm_num) hNt hAi) hN
  have hkh : kh = W *ᵥ b + (Complex.I • b - M *ᵥ b) := by
    rw [← hB]
    simp only [W, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  have e2 : W⁻¹ *ᵥ kh = b + W⁻¹ *ᵥ (Complex.I • b - M *ᵥ b) := by
    rw [hkh, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hWu,
      Matrix.one_mulVec]
  change shellMatrix_nrm (W⁻¹ *ᵥ kh) ≤ _
  rw [e2]
  have h1 := transmission_nrm_add b (W⁻¹ *ᵥ (Complex.I • b - M *ᵥ b))
  have h2 := hWi (Complex.I • b - M *ᵥ b)
  have h3 := transmission_nrm_sub (Complex.I • b) (M *ᵥ b)
  have h4 := hM b
  rw [transmission_nrm_smul, Complex.norm_I, one_mul] at h3
  have hb := transmission_nrm_nonneg b
  nlinarith

/-- `‖R⁰ k̂‖ ≤ 5X ‖b‖`: the `J` part is `-A⁻¹ N_b b`. -/
private theorem transmission_Z_bound {A : Matrix J J ℝ} (N : Matrix J P ℝ) {Th : Matrix P P ℂ}
    (hA : IsUnit A.det) (hK : IsUnit (transmission_blk A N Th).det)
    {X : ℝ} (hX : 1 ≤ X) (hAi : shellMatrix_Op (A⁻¹.map fun t : ℝ => (t : ℂ)) (2 * X))
    (hN : shellMatrix_Op (N.map fun t : ℝ => (t : ℂ)) 2) (kh : P → ℂ) :
    shellMatrix_nrm ((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh) ≤
      5 * X * shellMatrix_nrm (((transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr) := by
  set Z := (transmission_blk A N Th)⁻¹ *ᵥ Sum.elim 0 kh
  obtain ⟨hsrc, -⟩ := transmission_blk_src N hK hA kh
  have hGA := transmission_inv_map_mul hA
  have hz : Z ∘ Sum.inl = -((A⁻¹.map fun t : ℝ => (t : ℂ)) *ᵥ
      ((N.map fun t : ℝ => (t : ℂ)) *ᵥ (Z ∘ Sum.inr))) := by
    rw [← Matrix.mulVec_neg, ← hsrc, Matrix.mulVec_mulVec, hGA, Matrix.one_mulVec]
  have h1 : shellMatrix_nrm (Z ∘ Sum.inl) ≤ 2 * X * (2 * shellMatrix_nrm (Z ∘ Sum.inr)) := by
    rw [hz, transmission_nrm_neg]
    exact (hAi _).trans (mul_le_mul_of_nonneg_left (hN _) (by linarith))
  have h2 := transmission_nrm_elim_le (Z ∘ Sum.inl) (Z ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at h2
  have hb := transmission_nrm_nonneg (Z ∘ Sum.inr)
  nlinarith

/-- `‖diag(ζ) u‖² ≤ Σ_x w_x² |u_x|²` for `|ζ_x| ≤ w_x`. -/
private theorem transmission_diag_wd (ζ wd : J → ℝ) (hζ : ∀ x, |ζ x| ≤ wd x)
    (u : J ⊕ P → ℂ) :
    shellMatrix_nrm (Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) 0) *ᵥ u) ^ 2 ≤
      ∑ x, wd x ^ 2 * ‖u (Sum.inl x)‖ ^ 2 := by
  rw [transmission_nrm_sq, Fintype.sum_sum_type]
  simp only [Matrix.mulVec_diagonal, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h := hζ x
  have h0 : 0 ≤ wd x := (abs_nonneg _).trans h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end Rho

private theorem transmission_cellMat_jit (L : ℕ) (v₀ : punctSet L → ℝ) (υ : ℝ)
    (ζ : punctSet L → ℝ) (E : ℝ) :
    cellMat L (branchPot L v₀ υ ζ) E = cellMat L (branchPot L v₀ υ 0) E + Matrix.diagonal ζ := by
  ext x y
  simp only [cellMat, branchPot, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Pi.zero_apply, add_zero]
  split_ifs <;> ring
/-! ### The fibre of a retained shift, §38.2.4 -/

section CellFiber

variable {L : ℕ} {ιP : Type} [Fintype ιP] [DecidableEq ιP]

/-- For a retained shift (`𝓑` invertible with `‖𝓑⁻¹‖ ≤ Y`), the jitters with
`|qᵀ R k̂| ≥ (‖b‖/840L) (θ w τ₀/2)^s θ w ε L^{-C_U}/(840 L)` have mass at least `1/2`, where
`s ≤ S` is the length of a path of §37.5.1 from a source point of `Z⁺` to a target point of `Σ'`. -/
private theorem transmission_cell_fiber (hL : 1 ≤ L) (v : punctSet L → ℝ) (E ε X Y w CU τ₀ S : ℝ)
    {C₀' κ' e : ℝ} (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hw : 0 < w) (hε : 0 < ε) (hεX : ε ≤ 2 * X) (hτ₀ : 0 ≤ τ₀)
    (hN : IsLayerCoupling L N) (hTs : Thᵀ = Th) (hTu : IsUnit Th.det)
    (hA : IsUnit (cellMat L v E).det) (hAi : resOpLe (cellMat L v E)⁻¹ (2 * X))
    (hB : IsUnit (schurB L v E N Th).det) (hBi : resOpLe (schurB L v E N Th)⁻¹ Y)
    (hM : IsShellMatrix L C₀' κ' 6 e ((cellMat L v E).map (fun t : ℝ => (t : ℂ)) -
        N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ))))
    (hU : (L : ℝ) ^ (-CU) ≤ Real.sqrt (∑ x : punctSet L, if (x : Plane) ∈ coreSet L then 0 else
        ‖((ε : ℂ)⁻¹ • (((cellMat L v E).map (fun t : ℝ => (t : ℂ)) -
          N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹ *ᵥ
            fun x => ((rootCol L x : ℝ) : ℂ))) x‖ ^ 2))
    (hU' : Real.sqrt (∑ x : punctSet L, if (x : Plane) ∈ coreSet L then 0 else
        ‖((ε : ℂ)⁻¹ • (((cellMat L v E).map (fun t : ℝ => (t : ℂ)) -
          N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹ *ᵥ
            fun x => ((rootCol L x : ℝ) : ℂ))) x‖ ^ 2) ≤ (L : ℝ) ^ CU)
    (hv : ∀ x : punctSet L, (x : Plane) ∈ rimSet L → |v x - E| ≤ 5)
    (hpath : ∀ x y : punctSet L, (x : Plane) ∈ farShell L → (y : Plane) ∈ farShell L →
      ∃ s : ℕ, (s : ℝ) ≤ S ∧ IsGammaPath (((cellMat L v E).map (fun t : ℝ => (t : ℂ)) -
        N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹) τ₀
        (fun p => (p : Plane) ∉ coreSet L) x y s)
    (hb : 0 < shellMatrix_nrm
      (((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr))
    (S1 : 2 * X * w * (27 * X ^ 2 * Y) ≤ 1 / 4)
    (S2 : 2 * (27 * X ^ 2 * Y) * (2 * X * w) * (27 * X ^ 2 * Y) ≤ τ₀ / 2)
    (S3 : 2 * (27 * X ^ 2 * Y) * (2 * X * w) * (5 * X) * (840 * L) ≤ 1)
    (S4 : 2 * (27 * X ^ 2 * Y) * w * (2 * (27 * X ^ 2 * Y) + (L : ℝ) ^ CU) * (840 * L) ≤
      (L : ℝ) ^ (-CU)) :
    ∃ s : ℕ, (s : ℝ) ≤ S ∧ ENNReal.ofReal (1 / 2) ≤
      Measure.pi (fun x => bumpLaw (jitterWidth L w ε x)) {ζ |
        (∀ x, |ζ x| ≤ jitterWidth L w ε x) ∧
        shellMatrix_nrm (((transmission_blk (cellMat L v E) N Th)⁻¹ *ᵥ Sum.elim 0 kh) ∘
            Sum.inr) / (840 * L) *
          ((1 / (18 * (s + 1) * (bumpF 0 + 1))) * w * (τ₀ / 2)) ^ s *
          ((1 / (18 * (s + 1) * (bumpF 0 + 1))) * w * (ε * (L : ℝ) ^ (-CU) / (840 * L))) ≤
        ‖(Sum.elim (fun x => ((rootCol L x : ℝ) : ℂ)) 0 : punctSet L ⊕ ιP → ℂ) ⬝ᵥ
          ((transmission_jit (transmission_blk (cellMat L v E) N Th) ζ)⁻¹ *ᵥ
            Sum.elim 0 kh)‖} := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set A := cellMat L v E with hAdef
  set K0 := transmission_blk A N Th with hK0def
  set Λ := 27 * X ^ 2 * Y with hΛdef
  set δ := 2 * X * w with hδdef
  set Mx := (A.map (fun t : ℝ => (t : ℂ)) - N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ *
    Nᵀ.map (fun t : ℝ => (t : ℂ))) with hMxdef
  set pc : punctSet L → ℂ := fun x => ((rootCol L x : ℝ) : ℂ) with hpc
  set q : punctSet L ⊕ ιP → ℂ := Sum.elim pc 0 with hq
  set k : punctSet L ⊕ ιP → ℂ := Sum.elim 0 kh with hk
  set wd := jitterWidth L w ε with hwddef
  set β := shellMatrix_nrm ((K0⁻¹ *ᵥ k) ∘ Sum.inr) with hβ
  obtain ⟨hK, hKi⟩ : IsUnit K0.det ∧ shellMatrix_Op K0⁻¹ Λ :=
    transmission_K0_bound v E hN hX hY hA hAi hB hBi
  obtain ⟨hN1, -⟩ := transmission_layer_Op hN
  have hAi' := transmission_Op_map_res (by linarith) hAi
  have hΛ : 0 ≤ Λ := by positivity
  have hδ : 0 ≤ δ := by positivity
  have hwd : ∀ x, 0 < wd x := fun x => by
    simp only [hwddef, jitterWidth]; split_ifs <;> positivity
  have hwdδ : ∀ x, wd x ≤ δ := fun x => by
    simp only [hwddef, jitterWidth, hδdef]
    split_ifs
    · exact mul_le_mul_of_nonneg_right hεX hw.le
    · nlinarith
  have hbox : ∀ ζ : punctSet L → ℝ, (∀ x, |ζ x| ≤ wd x) → ∀ x, |ζ x| ≤ δ :=
    fun ζ hζ x => (hζ x).trans (hwdδ x)
  have JB := fun ζ hζ => transmission_jit_bounds K0 hK hKi hΛ hδ S1 ζ (hbox ζ hζ)
  have hAs : Aᵀ = A := transmission_cellMat_transpose L v E
  have hsymR : ∀ ζ : punctSet L → ℝ,
      ((transmission_jit K0 ζ)⁻¹)ᵀ = (transmission_jit K0 ζ)⁻¹ := by
    intro ζ
    rw [hK0def, ← transmission_blk_jit]
    refine transmission_blk_inv_symm N ?_ hTs
    rw [Matrix.transpose_add, hAs, Matrix.diagonal_transpose]
  have hMsym : Mx⁻¹ᵀ = Mx⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM.symm]
  have hR0 : ∀ a b, K0⁻¹ (Sum.inl a) (Sum.inl b) = Mx⁻¹ a b :=
    transmission_blk_inl_entry N hK hTu hM.unit
  have hR0q : (K0⁻¹ *ᵥ q) ∘ Sum.inl = Mx⁻¹ *ᵥ pc := transmission_blk_inl N hK hTu hM.unit pc
  -- the source
  obtain ⟨j, hjZ, hjb⟩ := transmission_source hL v E kh hN hA hK hv hb
  -- the target
  set U := (ε : ℂ)⁻¹ • (Mx⁻¹ *ᵥ pc) with hUdef
  have hMU : Mx *ᵥ U = (ε : ℂ)⁻¹ • pc := by
    rw [hUdef, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM.unit,
      Matrix.one_mulVec]
  obtain ⟨i, hiF, hiU⟩ := transmission_target hL hM U _ hMU (by positivity) hU
  -- the path
  obtain ⟨s, hsS, pth, hinj, hp0, hplast, hpS, hpτ⟩ :=
    hpath j i (transmission_rimPlus_far hL hjZ).1 hiF
  refine ⟨s, hsS, ?_⟩
  have hwp : ∀ m, wd (pth m) = w := fun m => by
    simp only [hwddef, jitterWidth]
    simp [hpS m]
  refine transmission_fiber K0 wd hwd pth hinj hwp q k hw.le (by positivity) (by positivity)
    (fun ζ hζ => (JB ζ hζ).1) ?_ ?_ ?_ ?_
  · -- the source bound
    intro ζ hζ
    obtain ⟨-, -, -, hvec⟩ := JB ζ hζ
    rw [hp0]
    have h1 := hvec k
    have h2 := transmission_jitdiag_Op (P := ιP) ζ hδ (hbox ζ hζ) (K0⁻¹ *ᵥ k)
    have h3 := transmission_Z_bound N hA hK hX hAi' hN1 kh
    have h4 := transmission_entry_le ((transmission_jit K0 ζ)⁻¹ *ᵥ k - K0⁻¹ *ᵥ k) (Sum.inl j)
    rw [Pi.sub_apply] at h4
    have h5 := norm_sub_norm_le ((K0⁻¹ *ᵥ k) (Sum.inl j))
      ((K0⁻¹ *ᵥ k) (Sum.inl j) - ((transmission_jit K0 ζ)⁻¹ *ᵥ k) (Sum.inl j))
    rw [sub_sub_cancel, norm_sub_rev] at h5
    have h6 : 2 * Λ * (δ * (5 * X * β)) ≤ β / (840 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right S3 hb.le
      nlinarith
    have h7 : β / (840 * L) = β / (420 * L) - β / (840 * L) := by field_simp; ring
    have h8 : 2 * Λ * shellMatrix_nrm (Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) 0) *ᵥ
        (K0⁻¹ *ᵥ k)) ≤ 2 * Λ * (δ * (5 * X * β)) := by
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left h3 hδ
    linarith
  · -- the path bounds
    intro ζ hζ m
    obtain ⟨-, -, hent, -⟩ := JB ζ hζ
    have h1 := hent (Sum.inl (pth m.succ)) (Sum.inl (pth m.castSucc))
    rw [hR0] at h1
    have h2 : Mx⁻¹ (pth m.succ) (pth m.castSucc) = Mx⁻¹ (pth m.castSucc) (pth m.succ) := by
      conv_lhs => rw [← hMsym]
      rfl
    rw [h2] at h1
    have h3 := hpτ m
    have h4 := norm_sub_norm_le (Mx⁻¹ (pth m.castSucc) (pth m.succ))
      (Mx⁻¹ (pth m.castSucc) (pth m.succ) -
        (transmission_jit K0 ζ)⁻¹ (Sum.inl (pth m.succ)) (Sum.inl (pth m.castSucc)))
    rw [sub_sub_cancel, norm_sub_rev] at h4
    linarith
  · -- the target bound
    intro ζ hζ
    obtain ⟨-, -, -, hvec⟩ := JB ζ hζ
    rw [hplast, ← Matrix.mulVec_transpose, hsymR]
    have h1 := hvec q
    have h4 := transmission_entry_le ((transmission_jit K0 ζ)⁻¹ *ᵥ q - K0⁻¹ *ᵥ q) (Sum.inl i)
    rw [Pi.sub_apply] at h4
    have h5 := norm_sub_norm_le ((K0⁻¹ *ᵥ q) (Sum.inl i))
      ((K0⁻¹ *ᵥ q) (Sum.inl i) - ((transmission_jit K0 ζ)⁻¹ *ᵥ q) (Sum.inl i))
    rw [sub_sub_cancel, norm_sub_rev] at h5
    -- the value at zero jitter
    have hval : (K0⁻¹ *ᵥ q) (Sum.inl i) = (ε : ℂ) * U i := by
      have := congrFun hR0q i
      simp only [Function.comp_apply] at this
      rw [this, hUdef, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hε.ne'), one_mul]
    have hval' : ε * ((L : ℝ) ^ (-CU) / (420 * L)) ≤ ‖(K0⁻¹ *ᵥ q) (Sum.inl i)‖ := by
      rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left hiU hε.le
    -- the jitter acting on `R⁰ q`
    have hq2 : shellMatrix_nrm q ≤ 2 := by
      have h := transmission_rootCol_sq L
      have e : shellMatrix_nrm q ^ 2 = ∑ x : punctSet L, rootCol L x ^ 2 := by
        rw [transmission_nrm_sq, hq, Fintype.sum_sum_type]
        simp [hpc, Complex.norm_real, sq_abs]
      have := transmission_nrm_nonneg q
      nlinarith
    have hR0qn : shellMatrix_nrm (K0⁻¹ *ᵥ q) ≤ 2 * Λ := by
      have := hKi q
      nlinarith
    have hdiag : shellMatrix_nrm (Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) 0) *ᵥ
        (K0⁻¹ *ᵥ q)) ≤ ε * w * (2 * Λ + (L : ℝ) ^ CU) := by
      have h := transmission_diag_wd ζ wd hζ (K0⁻¹ *ᵥ q)
      have e1 : ∀ x, wd x ^ 2 * ‖(K0⁻¹ *ᵥ q) (Sum.inl x)‖ ^ 2 ≤
          (ε * w) ^ 2 * ‖(K0⁻¹ *ᵥ q) (Sum.inl x)‖ ^ 2 +
          (ε * w) ^ 2 * (if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) := by
        intro x
        simp only [hwddef, jitterWidth]
        split_ifs with hc
        · simp
        · have : (K0⁻¹ *ᵥ q) (Sum.inl x) = (ε : ℂ) * U x := by
            have := congrFun hR0q x
            simp only [Function.comp_apply] at this
            rw [this, hUdef, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ (by exact_mod_cast hε.ne'), one_mul]
          rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
          nlinarith [sq_nonneg (ε * w * ‖U x‖), sq_nonneg ‖(ε : ℂ) * U x‖]
      have e2 : ∑ x : punctSet L, ‖(K0⁻¹ *ᵥ q) (Sum.inl x)‖ ^ 2 ≤ (2 * Λ) ^ 2 := by
        have h1 := transmission_nrm_inl_le (K0⁻¹ *ᵥ q)
        have h2 := transmission_nrm_sq ((K0⁻¹ *ᵥ q) ∘ Sum.inl)
        have h3 := transmission_nrm_nonneg ((K0⁻¹ *ᵥ q) ∘ Sum.inl)
        simp only [Function.comp_apply] at h2
        rw [← h2]
        exact pow_le_pow_left₀ h3 (h1.trans hR0qn) 2
      have e3 : ∑ x : punctSet L, (if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) ≤
          ((L : ℝ) ^ CU) ^ 2 := by
        have h0 : 0 ≤ ∑ x : punctSet L, (if (x : Plane) ∈ coreSet L then 0 else ‖U x‖ ^ 2) :=
          Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
        rw [← Real.sq_sqrt h0]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hU' 2
      have hsq : shellMatrix_nrm (Matrix.diagonal (Sum.elim (fun x => (ζ x : ℂ)) 0) *ᵥ
          (K0⁻¹ *ᵥ q)) ^ 2 ≤ (ε * w * (2 * Λ + (L : ℝ) ^ CU)) ^ 2 := by
        refine h.trans ((Finset.sum_le_sum fun x _ => e1 x).trans ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hcross : 0 ≤ (ε * w) ^ 2 * (2 * Λ * (L : ℝ) ^ CU) := by positivity
        have hid : (ε * w * (2 * Λ + (L : ℝ) ^ CU)) ^ 2 = (ε * w) ^ 2 * (2 * Λ) ^ 2 +
            (ε * w) ^ 2 * ((L : ℝ) ^ CU) ^ 2 + 2 * ((ε * w) ^ 2 * (2 * Λ * (L : ℝ) ^ CU)) := by
          ring
        have i1 := mul_le_mul_of_nonneg_left e2 (sq_nonneg (ε * w))
        have i2 := mul_le_mul_of_nonneg_left e3 (sq_nonneg (ε * w))
        linarith
      exact (pow_le_pow_iff_left₀ (transmission_nrm_nonneg _) (by positivity) two_ne_zero).1 hsq
    have h6 : 2 * Λ * (ε * w * (2 * Λ + (L : ℝ) ^ CU)) ≤ ε * (L : ℝ) ^ (-CU) / (840 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left S4 hε.le
      calc 2 * Λ * (ε * w * (2 * Λ + (L : ℝ) ^ CU)) * (840 * L) =
          ε * (2 * Λ * w * (2 * Λ + (L : ℝ) ^ CU) * (840 * L)) := by ring
        _ ≤ ε * (L : ℝ) ^ (-CU) := this
    have h7 : ε * (L : ℝ) ^ (-CU) / (840 * L) =
        ε * ((L : ℝ) ^ (-CU) / (420 * L)) - ε * (L : ℝ) ^ (-CU) / (840 * L) := by
      field_simp; ring
    have h8 := mul_le_mul_of_nonneg_left hdiag (by positivity : (0 : ℝ) ≤ 2 * Λ)
    linarith
  · -- the diagonal
    intro ζ hζ x
    obtain ⟨-, hOp, -, -⟩ := JB ζ hζ
    have h1 := transmission_Op_entry hOp (Sum.inl x) (Sum.inl x)
    have h2 := hwdδ x
    have h3 := (hwd x).le
    calc wd x * ‖(transmission_jit K0 ζ)⁻¹ (Sum.inl x) (Sum.inl x)‖ ≤ δ * (2 * Λ) :=
          mul_le_mul h2 h1 (norm_nonneg _) hδ
      _ ≤ 1 / 2 := by linarith

end CellFiber
/-! ### The amplitude on the fibre of a retained shift -/

section FiberAmp

variable {L : ℕ} {ιP : Type} [Fintype ιP] [DecidableEq ιP]

/-- On the fibre of a retained shift `υ`, the jitters with
`|t|² ≥ a Q_s² / (κ_c (2 + C_d + 24Λ))²` have mass at least `1/2`, `κ_c = ε_c²`, where `Q_s` is
the lower bound of the revealing along a path of length `s ≤ S`. -/
private theorem transmission_fiber_amp (hL : 1 ≤ L) (v₀ : punctSet L → ℝ)
    (υ E ε X Y w CU τ₀ S a b₀ d Cd : ℝ)
    {C₀' κ' e : ℝ} (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hw : 0 < w) (hε : 0 < ε) (hεX : ε ≤ 2 * X) (hτ₀ : 0 ≤ τ₀)
    (hN : IsLayerCoupling L N) (hTs : Thᵀ = Th) (hTp : IsPassive Th) (hTu : IsUnit Th.det)
    (hA : IsUnit (cellMat L (branchPot L v₀ υ 0) E).det)
    (hAi : resOpLe (cellMat L (branchPot L v₀ υ 0) E)⁻¹ (2 * X))
    (hB : IsUnit (schurB L (branchPot L v₀ υ 0) E N Th).det)
    (hBi : resOpLe (schurB L (branchPot L v₀ υ 0) E N Th)⁻¹ Y)
    (hM : IsShellMatrix L C₀' κ' 6 e ((cellMat L (branchPot L v₀ υ 0) E).map
        (fun t : ℝ => (t : ℂ)) - N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ *
          Nᵀ.map (fun t : ℝ => (t : ℂ))))
    (hU : (L : ℝ) ^ (-CU) ≤ Real.sqrt (∑ x : punctSet L, if (x : Plane) ∈ coreSet L then 0 else
        ‖((ε : ℂ)⁻¹ • (((cellMat L (branchPot L v₀ υ 0) E).map (fun t : ℝ => (t : ℂ)) -
          N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹ *ᵥ
            fun x => ((rootCol L x : ℝ) : ℂ))) x‖ ^ 2))
    (hU' : Real.sqrt (∑ x : punctSet L, if (x : Plane) ∈ coreSet L then 0 else
        ‖((ε : ℂ)⁻¹ • (((cellMat L (branchPot L v₀ υ 0) E).map (fun t : ℝ => (t : ℂ)) -
          N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ * Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹ *ᵥ
            fun x => ((rootCol L x : ℝ) : ℂ))) x‖ ^ 2) ≤ (L : ℝ) ^ CU)
    (hv : ∀ x : punctSet L, (x : Plane) ∈ rimSet L → |branchPot L v₀ υ 0 x - E| ≤ 5)
    (hpath : ∀ x y : punctSet L, (x : Plane) ∈ farShell L → (y : Plane) ∈ farShell L →
      ∃ s : ℕ, (s : ℝ) ≤ S ∧ IsGammaPath (((cellMat L (branchPot L v₀ υ 0) E).map
        (fun t : ℝ => (t : ℂ)) - N.map (fun t : ℝ => (t : ℂ)) * Th⁻¹ *
          Nᵀ.map (fun t : ℝ => (t : ℂ)))⁻¹) τ₀ (fun p => (p : Plane) ∉ coreSet L) x y s)
    (hb : 0 < shellMatrix_nrm (((transmission_blk (cellMat L (branchPot L v₀ υ 0) E) N Th)⁻¹ *ᵥ
      Sum.elim 0 kh) ∘ Sum.inr))
    (S1 : 2 * X * w * (27 * X ^ 2 * Y) ≤ 1 / 4)
    (S2 : 2 * (27 * X ^ 2 * Y) * (2 * X * w) * (27 * X ^ 2 * Y) ≤ τ₀ / 2)
    (S3 : 2 * (27 * X ^ 2 * Y) * (2 * X * w) * (5 * X) * (840 * L) ≤ 1)
    (S4 : 2 * (27 * X ^ 2 * Y) * w * (2 * (27 * X ^ 2 * Y) + (L : ℝ) ^ CU) * (840 * L) ≤
      (L : ℝ) ^ (-CU))
    (ha : 0 < a) (haκ : a ≤ ε ^ 2) (hb₀ : |b₀| ≤ 1) (hd : |d| ≤ Cd * ε ^ 2)
    (hjit : ∀ ζ : punctSet L → ℝ, (∀ x, |ζ x| ≤ jitterWidth L w ε x) →
      IsUnit (cellMat L (branchPot L v₀ υ ζ) E).det ∧
        rimResp L (branchPot L v₀ υ ζ) E ≤ 4 * ε ^ 2) :
    ∃ s : ℕ, (s : ℝ) ≤ S ∧ ENNReal.ofReal (1 / 2) ≤
      Measure.pi (fun x => bumpLaw (jitterWidth L w ε x)) {ζ |
        a * (shellMatrix_nrm (((transmission_blk (cellMat L (branchPot L v₀ υ 0) E) N Th)⁻¹ *ᵥ
            Sum.elim 0 kh) ∘ Sum.inr) / (840 * L) *
          ((1 / (18 * (s + 1) * (bumpF 0 + 1))) * w * (τ₀ / 2)) ^ s *
          ((1 / (18 * (s + 1) * (bumpF 0 + 1))) * w * (ε * (L : ℝ) ^ (-CU) / (840 * L)))) ^ 2 /
          (ε ^ 2 * (2 + Cd + 12 * (2 * (27 * X ^ 2 * Y)))) ^ 2 ≤
        ‖respAmp L (branchPot L v₀ υ ζ) E (rootPot L (branchPot L v₀ υ ζ) E (ε ^ 2) b₀ d) a
          (ε ^ 2) N Th kh‖ ^ 2} := by
  obtain ⟨s, hsS, hν⟩ := transmission_cell_fiber hL (branchPot L v₀ υ 0) E ε X Y w CU τ₀ S N Th
    kh hX hY hw hε hεX hτ₀ hN hTs hTu hA hAi hB hBi hM hU hU' hv hpath hb S1 S2 S3 S4
  refine ⟨s, hsS, hν.trans (measure_mono ?_)⟩
  rintro ζ ⟨hbox, hQ⟩
  set A := cellMat L (branchPot L v₀ υ 0) E
  set K0 := transmission_blk A N Th
  set Λ := 27 * X ^ 2 * Y with hΛdef
  set δ := 2 * X * w with hδdef
  obtain ⟨hK, hKi⟩ : IsUnit K0.det ∧ shellMatrix_Op K0⁻¹ Λ :=
    transmission_K0_bound _ E hN hX hY hA hAi hB hBi
  have hwdδ : ∀ x, jitterWidth L w ε x ≤ δ := fun x => by
    simp only [jitterWidth, hδdef]
    split_ifs
    · exact mul_le_mul_of_nonneg_right hεX hw.le
    · nlinarith
  obtain ⟨hu, hi, -, -⟩ := transmission_jit_bounds K0 hK hKi (by positivity) (by positivity) S1 ζ
    fun x => (hbox x).trans (hwdδ x)
  have hjK : transmission_jit K0 ζ =
      transmission_blk (cellMat L (branchPot L v₀ υ ζ) E) N Th := by
    rw [transmission_cellMat_jit L v₀ υ ζ E, transmission_blk_jit]
  rw [hjK] at hu hi hQ
  obtain ⟨hAζ, hrim⟩ := hjit ζ hbox
  have hp := transmission_point (branchPot L v₀ υ ζ) E (ε ^ 2) a b₀ d Cd (2 * Λ) N Th kh hN hTs
    hTp hAζ hu hi (by positivity) ha haκ hb₀ hd hrim (by positivity)
  refine le_trans ?_ hp
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ha.le) (sq_nonneg _)
  have hF : 0 < bumpF 0 + 1 := by linarith [bumpF_spec.2.1 0]
  have h0 : 0 ≤ shellMatrix_nrm ((K0⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr) / (840 * L) *
      ((1 / (18 * (s + 1) * (bumpF 0 + 1))) * w * (τ₀ / 2)) ^ s *
      ((1 / (18 * (s + 1) * (bumpF 0 + 1))) * w * (ε * (L : ℝ) ^ (-CU) / (840 * L))) := by
    have := transmission_nrm_nonneg ((K0⁻¹ *ᵥ Sum.elim 0 kh) ∘ Sum.inr)
    positivity
  exact pow_le_pow_left₀ h0 hQ 2

end FiberAmp
/-! ### Measurability and the double integral -/

section Integral

variable {L : ℕ} {ιP : Type} [Fintype ιP] [DecidableEq ιP]

private theorem transmission_meas_cellMat (v₀ : punctSet L → ℝ) (E : ℝ) (x y : punctSet L) :
    Measurable fun p : ℝ × (punctSet L → ℝ) => cellMat L (branchPot L v₀ p.1 p.2) E x y := by
  simp only [cellMat, branchPot, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> fun_prop

private theorem transmission_meas_calRoot (v₀ : punctSet L → ℝ) (E : ℝ) :
    Measurable fun p : ℝ × (punctSet L → ℝ) => calRoot L (branchPot L v₀ p.1 p.2) E := by
  unfold calRoot
  refine measurable_const.add ?_
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun x _ => (transmission_measurable_inv_mulVec
    (fun i j => transmission_meas_cellMat v₀ E i j) (rootCol L) x).const_mul _

omit [Fintype ιP] [DecidableEq ιP] in
private theorem transmission_meas_respMat (v₀ : punctSet L → ℝ) (E κ b₀ d a : ℝ)
    (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ)
    (i j : Unit ⊕ (punctSet L ⊕ ιP)) :
    Measurable fun p : ℝ × (punctSet L → ℝ) => respMat L (branchPot L v₀ p.1 p.2) E
      (rootPot L (branchPot L v₀ p.1 p.2) E κ b₀ d) a N Th i j := by
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [respMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.map_apply] <;>
    try exact measurable_const
  · refine (Complex.measurable_ofReal.comp ?_).sub_const _
    unfold rootPot
    exact (((transmission_meas_calRoot v₀ E).add_const _).add_const _).sub_const _
  · exact Complex.measurable_ofReal.comp (transmission_meas_cellMat v₀ E i j)

/-- The squared amplitude is a measurable function of `(υ, ζ)`. -/
private theorem transmission_meas_amp (v₀ : punctSet L → ℝ) (E κ b₀ d a : ℝ)
    (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ) :
    Measurable fun p : ℝ × (punctSet L → ℝ) => ENNReal.ofReal
      (‖respAmp L (branchPot L v₀ p.1 p.2) E (rootPot L (branchPot L v₀ p.1 p.2) E κ b₀ d) a κ
        N Th kh‖ ^ 2) := by
  refine ((Measurable.norm ?_).pow_const 2).ennreal_ofReal
  unfold respAmp
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul
    (measurable_const.mul ?_))
  exact transmission_measurable_inv
    (fun i j => transmission_meas_respMat v₀ E κ b₀ d a N Th i j) _ _

/-- A double integral is at least `c/4` when the shifts in a set of mass `≥ 1/2` have fibres on
which the integrand is `≥ c` with mass `≥ 1/2`. -/
private theorem transmission_lintegral_lower {J : Type*} [Fintype J] (μ : Measure ℝ)
    (wd : J → ℝ) (hwd : ∀ x, 0 < wd x) (f : ℝ × (J → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (G : Set ℝ) (hG : ENNReal.ofReal (1 / 2) ≤ μ G) (c : ℝ≥0∞)
    (hfib : ∀ υ ∈ G, ENNReal.ofReal (1 / 2) ≤
      Measure.pi (fun x => bumpLaw (wd x)) {ζ | c ≤ f (υ, ζ)}) :
    ENNReal.ofReal (1 / 4) * c ≤ ∫⁻ p, f p ∂μ.prod (Measure.pi fun x => bumpLaw (wd x)) := by
  have := fun x => transmission_bumpLaw_prob (hwd x)
  set ν := Measure.pi fun x => bumpLaw (wd x)
  rw [lintegral_prod _ hf.aemeasurable]
  have hg : Measurable fun υ => ∫⁻ ζ, f (υ, ζ) ∂ν := hf.lintegral_prod_right'
  have hin : ∀ υ ∈ G, ENNReal.ofReal (1 / 2) * c ≤ ∫⁻ ζ, f (υ, ζ) ∂ν := by
    intro υ hυ
    calc ENNReal.ofReal (1 / 2) * c ≤ c * ν {ζ | c ≤ f (υ, ζ)} := by
          rw [mul_comm]; exact mul_le_mul_right (hfib υ hυ) c
      _ ≤ ∫⁻ ζ, f (υ, ζ) ∂ν :=
          mul_meas_ge_le_lintegral₀ (hf.comp measurable_prodMk_left).aemeasurable c
  calc ENNReal.ofReal (1 / 4) * c = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 2) * c) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ (ENNReal.ofReal (1 / 2) * c) *
        μ {υ | ENNReal.ofReal (1 / 2) * c ≤ ∫⁻ ζ, f (υ, ζ) ∂ν} := by
          rw [mul_comm]; exact mul_le_mul_right (hG.trans (measure_mono fun υ hυ => hin υ hυ)) _
    _ ≤ _ := mul_meas_ge_le_lintegral₀ hg.aemeasurable _

/-- The uniform law gives mass at least `1/2` to a set whose complement in the interval from
`-r` to `r` lies in a set of length at most `c ≤ r`. -/
private theorem transmission_unif_good {r : ℝ} (hr : 0 < r) (G B : Set ℝ)
    (hGB : ∀ υ ∈ Set.Icc (-r) r, υ ∉ G → υ ∈ B) {c : ℝ}
    (hB : volume B ≤ ENNReal.ofReal c) (hc : c ≤ r) :
    ENNReal.ofReal (1 / 2) ≤ unifLaw r G := by
  set I := Set.Icc (-r) r
  have hI : volume I = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Icc]; ring_nf
  have hI0 : volume I ≠ 0 := by rw [hI]; simp [hr]
  have hIt : volume I ≠ ⊤ := by rw [hI]; exact ENNReal.ofReal_ne_top
  have huniv : unifLaw r Set.univ = 1 := by
    rw [unifLaw, ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_univ,
      ENNReal.inv_mul_cancel hI0 hIt]
  have hcov : (Set.univ : Set ℝ) ⊆ G ∪ (Iᶜ ∪ (I ∩ B)) := by
    intro υ _
    by_cases hg : υ ∈ G
    · exact Or.inl hg
    · by_cases hi : υ ∈ I
      · exact Or.inr (Or.inr ⟨hi, hGB υ hi hg⟩)
      · exact Or.inr (Or.inl hi)
  have hIc : unifLaw r Iᶜ = 0 := by
    rw [unifLaw, ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hIB : unifLaw r (I ∩ B) ≤ ENNReal.ofReal (1 / 2) := by
    rw [unifLaw, ProbabilityTheory.cond_apply measurableSet_Icc, ← Set.inter_assoc,
      Set.inter_self, hI]
    calc (ENNReal.ofReal (2 * r))⁻¹ * volume (I ∩ B) ≤
        ENNReal.ofReal ((2 * r)⁻¹) * ENNReal.ofReal c := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity)]
          exact mul_le_mul_right ((measure_mono Set.inter_subset_right).trans hB) _
      _ = ENNReal.ofReal ((2 * r)⁻¹ * c) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith
  have h1 : (1 : ℝ≥0∞) ≤ unifLaw r G + ENNReal.ofReal (1 / 2) := by
    calc (1 : ℝ≥0∞) = unifLaw r Set.univ := huniv.symm
      _ ≤ unifLaw r (G ∪ (Iᶜ ∪ (I ∩ B))) := measure_mono hcov
      _ ≤ unifLaw r G + (unifLaw r Iᶜ + unifLaw r (I ∩ B)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ unifLaw r G + ENNReal.ofReal (1 / 2) := by rw [hIc, zero_add]; exact add_le_add le_rfl hIB
  have h2 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h2] at h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1

end Integral
/-! ### The inequalities for large `L` -/

section Large

/-- `c L^{e₁} ≤ L^{e₂}` for `0 ≤ c ≤ L`, `e₁ + 1 ≤ e₂`, `L ≥ 1`. -/
private theorem transmission_absorb {Lr c e₁ e₂ : ℝ} (hL : 1 ≤ Lr) (hc : c ≤ Lr)
    (he : e₁ + 1 ≤ e₂) : c * Lr ^ e₁ ≤ Lr ^ e₂ := by
  have hL0 : 0 < Lr := by linarith
  calc c * Lr ^ e₁ ≤ Lr * Lr ^ e₁ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = Lr ^ (e₁ + 1) := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
    _ ≤ Lr ^ e₂ := Real.rpow_le_rpow_of_exponent_le hL he

/-- `400 e^{-L^{1/50}/2} L^{2m} ≤ L^{-2M(σ+1)}` for `0 ≤ σ ≤ c₁ L^{1/100}` and large `L`. -/
private theorem transmission_exp_small (m M c₁ : ℝ) (hm : 0 ≤ m) (hM : 0 ≤ M) (hc₁ : 0 ≤ c₁) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ σ : ℝ, 0 ≤ σ → σ ≤ c₁ * (L : ℝ) ^ (1 / 100 : ℝ) →
      400 * Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (L : ℝ) ^ (2 * m) ≤
        (L : ℝ) ^ (-(2 * M * (σ + 1))) := by
  set B := Real.log 400 + 2 * m + 2 * M * (c₁ + 1) with hB
  have hlog400 : 0 < Real.log 400 := Real.log_pos (by norm_num)
  have hBpos : 0 < B := by positivity
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound
      (by positivity : (0 : ℝ) < 1 / (6 * B)))
  refine ⟨max ⌈a⌉₊ 3, fun L hL σ hσ0 hσ => ?_⟩
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast le_of_max_le_right hL
  have hLa : a ≤ L := (Nat.le_ceil a).trans (by exact_mod_cast le_of_max_le_left hL)
  have hL0 : (0 : ℝ) < L := by linarith
  set ℓ := Real.log L with hℓ
  set u := (L : ℝ) ^ (1 / 100 : ℝ) with hu
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hL0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hL3
  have hu1 : 1 ≤ u := Real.one_le_rpow (by linarith) (by norm_num)
  have hlu : ℓ ≤ 1 / (6 * B) * u := by
    have := ha L hLa
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by positivity)] at this
  have hu2 : (L : ℝ) ^ (1 / 50 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hσ1 : σ + 1 ≤ (c₁ + 1) * u := by nlinarith
  have key : Real.log 400 + -(u ^ 2) / 2 + ℓ * (2 * m) ≤ ℓ * (-(2 * M * (σ + 1))) := by
    have hℓu : 1 ≤ ℓ * u := by nlinarith
    have h1 : Real.log 400 ≤ Real.log 400 * (ℓ * u) := by nlinarith
    have h2 : 2 * m * ℓ ≤ 2 * m * (ℓ * u) := by
      have : ℓ ≤ ℓ * u := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have h3 : 2 * M * ((σ + 1) * ℓ) ≤ 2 * M * (c₁ + 1) * (ℓ * u) := by
      have : (σ + 1) * ℓ ≤ (c₁ + 1) * u * ℓ := mul_le_mul_of_nonneg_right hσ1 (by linarith)
      calc 2 * M * ((σ + 1) * ℓ) ≤ 2 * M * ((c₁ + 1) * u * ℓ) :=
            mul_le_mul_of_nonneg_left this (by linarith)
        _ = 2 * M * (c₁ + 1) * (ℓ * u) := by ring
    have h4 : B * (ℓ * u) ≤ u ^ 2 / 6 := by
      have : ℓ * u ≤ 1 / (6 * B) * u * u := mul_le_mul_of_nonneg_right hlu (by linarith)
      calc B * (ℓ * u) ≤ B * (1 / (6 * B) * u * u) := mul_le_mul_of_nonneg_left this hBpos.le
        _ = u ^ 2 / 6 := by field_simp
    have h5 : B * (ℓ * u) = Real.log 400 * (ℓ * u) + 2 * m * (ℓ * u) +
        2 * M * (c₁ + 1) * (ℓ * u) := by rw [hB]; ring
    have h6 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith
  have e1 : 400 * Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (L : ℝ) ^ (2 * m) =
      Real.exp (Real.log 400 + -(u ^ 2) / 2 + ℓ * (2 * m)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), hu2,
      Real.rpow_def_of_pos hL0]
  rw [e1, Real.rpow_def_of_pos hL0]
  exact Real.exp_le_exp.2 key

/-- The smallness conditions of §38.2.4 for large `L`, with `X = L^{C₀}`, `Y = L^{C'}`,
`w = L^{-D₂}`, `C' = D₁ + 3`. -/
private theorem transmission_large_S (C₀ D₁ C₁ CU Cx D₂ : ℝ) (hC₀ : 0 ≤ C₀) (hD₁ : 0 ≤ D₁)
    (hD₂ : 7 * C₀ + 2 * (D₁ + 3) + |C₁| + 2 * |CU| + 10 ≤ D₂) {Lr : ℝ}
    (hL : 10 ^ 7 + 80 * Cx ≤ Lr) (hCx : 0 ≤ Cx) (X Y w : ℝ) (hX : X = Lr ^ C₀)
    (hY : Y = Lr ^ (D₁ + 3)) (hw : w = Lr ^ (-D₂)) :
    2 * X * w * (27 * X ^ 2 * Y) ≤ 1 / 4 ∧
    2 * (27 * X ^ 2 * Y) * (2 * X * w) * (27 * X ^ 2 * Y) ≤ Lr ^ (-C₁) / 2 ∧
    2 * (27 * X ^ 2 * Y) * (2 * X * w) * (5 * X) * (840 * Lr) ≤ 1 ∧
    2 * (27 * X ^ 2 * Y) * w * (2 * (27 * X ^ 2 * Y) + Lr ^ CU) * (840 * Lr) ≤ Lr ^ (-CU) ∧
    Cx * Lr ^ (-(D₁ + 3)) * (80 * Lr) ≤ Lr ^ (-D₁) := by
  have hL1 : 1 ≤ Lr := by linarith
  have hL0 : 0 < Lr := by linarith
  have ha1 := le_abs_self C₁
  have ha2 := le_abs_self CU
  have ha3 := neg_abs_le CU
  have ha4 := abs_nonneg C₁
  have ha5 := abs_nonneg CU
  subst hX hY hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : 2 * Lr ^ C₀ * Lr ^ (-D₂) * (27 * (Lr ^ C₀) ^ 2 * Lr ^ (D₁ + 3)) =
        54 * Lr ^ (C₀ + C₀ + C₀ + (D₁ + 3) + -D₂) := by
      simp only [Real.rpow_add hL0]; ring
    have := transmission_absorb (c := 216) (e₁ := C₀ + C₀ + C₀ + (D₁ + 3) + -D₂) (e₂ := 0) hL1
      (by linarith) (by linarith)
    rw [Real.rpow_zero] at this
    rw [e]; linarith
  · have e : 2 * (27 * (Lr ^ C₀) ^ 2 * Lr ^ (D₁ + 3)) * (2 * Lr ^ C₀ * Lr ^ (-D₂)) *
        (27 * (Lr ^ C₀) ^ 2 * Lr ^ (D₁ + 3)) =
        2916 * Lr ^ (C₀ + C₀ + C₀ + C₀ + C₀ + (D₁ + 3) + (D₁ + 3) + -D₂) := by
      simp only [Real.rpow_add hL0]; ring
    have := transmission_absorb (c := 5832)
      (e₁ := C₀ + C₀ + C₀ + C₀ + C₀ + (D₁ + 3) + (D₁ + 3) + -D₂) (e₂ := -C₁) hL1
      (by linarith) (by linarith)
    rw [e]; linarith
  · have e : 2 * (27 * (Lr ^ C₀) ^ 2 * Lr ^ (D₁ + 3)) * (2 * Lr ^ C₀ * Lr ^ (-D₂)) *
        (5 * Lr ^ C₀) * (840 * Lr) =
        453600 * Lr ^ (C₀ + C₀ + C₀ + C₀ + (D₁ + 3) + -D₂ + 1) := by
      simp only [Real.rpow_add hL0, Real.rpow_one]; ring
    have := transmission_absorb (c := 453600)
      (e₁ := C₀ + C₀ + C₀ + C₀ + (D₁ + 3) + -D₂ + 1) (e₂ := 0) hL1 (by linarith) (by linarith)
    rw [Real.rpow_zero] at this
    rw [e]; linarith
  · have e : 2 * (27 * (Lr ^ C₀) ^ 2 * Lr ^ (D₁ + 3)) * Lr ^ (-D₂) *
        (2 * (27 * (Lr ^ C₀) ^ 2 * Lr ^ (D₁ + 3)) + Lr ^ CU) * (840 * Lr) =
        2449440 * Lr ^ (C₀ + C₀ + C₀ + C₀ + (D₁ + 3) + (D₁ + 3) + -D₂ + 1) +
        45360 * Lr ^ (C₀ + C₀ + (D₁ + 3) + -D₂ + CU + 1) := by
      simp only [Real.rpow_add hL0, Real.rpow_one]; ring
    have h1 := transmission_absorb (c := 4898880)
      (e₁ := C₀ + C₀ + C₀ + C₀ + (D₁ + 3) + (D₁ + 3) + -D₂ + 1) (e₂ := -CU) hL1
      (by linarith) (by linarith)
    have h2 := transmission_absorb (c := 90720)
      (e₁ := C₀ + C₀ + (D₁ + 3) + -D₂ + CU + 1) (e₂ := -CU) hL1 (by linarith) (by linarith)
    rw [e]; linarith
  · have e : Cx * Lr ^ (-(D₁ + 3)) * (80 * Lr) = 80 * Cx * Lr ^ (-(D₁ + 3) + 1) := by
      simp only [Real.rpow_add hL0, Real.rpow_one]; ring
    rw [e]
    exact transmission_absorb hL1 (by linarith) (by linarith)

/-- The final inequality for large `L`: `400 e^{-L^{1/50}/2} X² C_D² ≤ Φ_s²` for every path
length `s ≤ C₁ L^{1/100}`, where `Φ_s = (θ w τ₀/2)^s θ w L^{-C_U}/(840 L)²`. -/
private theorem transmission_large_P (C₀ C' C₁ CU Cd D₂ : ℝ) (hC₀ : 0 ≤ C₀) (hC' : 0 ≤ C')
    (hCd : 0 ≤ Cd) (hD₂ : 0 ≤ D₂) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ s : ℕ, (s : ℝ) ≤ C₁ * (L : ℝ) ^ (1 / 100 : ℝ) →
      400 * Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * ((L : ℝ) ^ C₀) ^ 2 *
          (2 + Cd + 12 * (2 * (27 * ((L : ℝ) ^ C₀) ^ 2 * (L : ℝ) ^ C'))) ^ 2 ≤
        ((1 / (18 * (s + 1) * (bumpF 0 + 1)) * (L : ℝ) ^ (-D₂) * ((L : ℝ) ^ (-C₁) / 2)) ^ s *
          (1 / (18 * (s + 1) * (bumpF 0 + 1)) * (L : ℝ) ^ (-D₂) *
            ((L : ℝ) ^ (-CU) / (840 * L))) / (840 * L)) ^ 2 := by
  set m := 3 * C₀ + C' + 1 with hm
  set M := D₂ + |C₁| + |CU| + 5 with hM
  have hF : 0 < bumpF 0 + 1 := by linarith [bumpF_spec.2.1 0]
  obtain ⟨Le, hLe⟩ := transmission_exp_small m M |C₁| (by positivity) (by positivity)
    (abs_nonneg _)
  set T := 10 ^ 6 + 18 * (|C₁| + 1) * (bumpF 0 + 1) + Cd with hT
  refine ⟨max ⌈T⌉₊ Le, fun L hL s hs => ?_⟩
  have hLT : T ≤ (L : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast le_of_max_le_left hL)
  set Lr : ℝ := (L : ℝ) with hLr
  have hT1 : 10 ^ 6 ≤ T := by
    have : 0 ≤ 18 * (|C₁| + 1) * (bumpF 0 + 1) := by positivity
    linarith
  have hL1 : 1 ≤ Lr := by linarith
  have hL0 : 0 < Lr := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hu : Lr ^ (1 / 100 : ℝ) ≤ Lr := by
    calc Lr ^ (1 / 100 : ℝ) ≤ Lr ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = Lr := Real.rpow_one Lr
  have hu0 : 0 ≤ Lr ^ (1 / 100 : ℝ) := by positivity
  have hsa : (s : ℝ) ≤ |C₁| * Lr ^ (1 / 100 : ℝ) :=
    hs.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hu0)
  -- `θ ≥ L^{-2}`
  set θ := 1 / (18 * ((s : ℝ) + 1) * (bumpF 0 + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθL : Lr ^ (-2 : ℝ) ≤ θ := by
    rw [Real.rpow_neg hL0.le, hθ, ← one_div]
    have h2 : Lr ^ (2 : ℝ) = Lr * Lr := by rw [Real.rpow_two]; ring
    rw [h2]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h3 : (s : ℝ) + 1 ≤ (|C₁| + 1) * Lr := by
      have := mul_le_mul_of_nonneg_left hu (abs_nonneg C₁)
      nlinarith
    have h4 : 18 * (|C₁| + 1) * (bumpF 0 + 1) ≤ Lr := by
      have : 0 ≤ Cd := hCd
      linarith
    calc 18 * ((s : ℝ) + 1) * (bumpF 0 + 1) ≤ 18 * ((|C₁| + 1) * Lr) * (bumpF 0 + 1) := by
          gcongr
      _ = 18 * (|C₁| + 1) * (bumpF 0 + 1) * Lr := by ring
      _ ≤ Lr * Lr := mul_le_mul_of_nonneg_right h4 hL0.le
  -- the two factors
  have hf1 : Lr ^ (-M) ≤ θ * Lr ^ (-D₂) * (Lr ^ (-C₁) / 2) := by
    have h1 : Lr ^ (-|C₁|) ≤ Lr ^ (-C₁) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_abs_self C₁))
    have h2 : Lr ^ (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one]
      rw [inv_le_comm₀ hL0 (by norm_num)]
      linarith
    calc Lr ^ (-M) ≤ Lr ^ ((-2) + -D₂ + (-|C₁| + -1)) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hM]; linarith [abs_nonneg CU])
      _ = Lr ^ (-2 : ℝ) * Lr ^ (-D₂) * (Lr ^ (-|C₁|) * Lr ^ (-1 : ℝ)) := by
          simp only [Real.rpow_add hL0]
      _ ≤ θ * Lr ^ (-D₂) * (Lr ^ (-C₁) * (1 / 2)) := by gcongr
      _ = θ * Lr ^ (-D₂) * (Lr ^ (-C₁) / 2) := by ring
  have hf2 : Lr ^ (-M) ≤ θ * Lr ^ (-D₂) * (Lr ^ (-CU) / (840 * Lr)) / (840 * Lr) := by
    have h1 : Lr ^ (-|CU|) ≤ Lr ^ (-CU) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_abs_self CU))
    have h2 : Lr ^ (-3 : ℝ) ≤ 1 / ((840 * Lr) * (840 * Lr)) := by
      rw [Real.rpow_neg hL0.le]
      have h3 : Lr ^ (3 : ℝ) = Lr * Lr * Lr := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h3, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (840 : ℝ) * 840 ≤ Lr := by linarith
      nlinarith
    calc Lr ^ (-M) ≤ Lr ^ ((-2) + -D₂ + (-|CU| + -3)) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hM]; linarith [abs_nonneg C₁])
      _ = Lr ^ (-2 : ℝ) * Lr ^ (-D₂) * (Lr ^ (-|CU|) * Lr ^ (-3 : ℝ)) := by
          simp only [Real.rpow_add hL0]
      _ ≤ θ * Lr ^ (-D₂) * (Lr ^ (-CU) * (1 / ((840 * Lr) * (840 * Lr)))) := by gcongr
      _ = θ * Lr ^ (-D₂) * (Lr ^ (-CU) / (840 * Lr)) / (840 * Lr) := by field_simp
  have hΦ : Lr ^ (-(M * (s + 1))) ≤
      (θ * Lr ^ (-D₂) * (Lr ^ (-C₁) / 2)) ^ s *
        (θ * Lr ^ (-D₂) * (Lr ^ (-CU) / (840 * Lr)) / (840 * Lr)) := by
    have e : Lr ^ (-(M * (s + 1))) = (Lr ^ (-M)) ^ s * Lr ^ (-M) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]; ring_nf
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hf1 s) hf2 (by positivity)
      (by positivity)
  -- `X C_D ≤ L^m`
  have hXC : Lr ^ C₀ * (2 + Cd + 12 * (2 * (27 * (Lr ^ C₀) ^ 2 * Lr ^ C'))) ≤ Lr ^ m := by
    have hZ : 1 ≤ (Lr ^ C₀) ^ 2 * Lr ^ C' := by
      have := Real.one_le_rpow hL1 hC₀
      have := Real.one_le_rpow hL1 hC'
      nlinarith
    have h1 : 2 + Cd + 12 * (2 * (27 * (Lr ^ C₀) ^ 2 * Lr ^ C')) ≤
        Lr * ((Lr ^ C₀) ^ 2 * Lr ^ C') := by
      have : 650 + Cd ≤ Lr := by
        have : 0 ≤ 18 * (|C₁| + 1) * (bumpF 0 + 1) := by positivity
        linarith
      nlinarith
    have e : Lr ^ m = Lr ^ C₀ * (Lr * ((Lr ^ C₀) ^ 2 * Lr ^ C')) := by
      rw [hm, show 3 * C₀ + C' + 1 = C₀ + C₀ + C₀ + C' + 1 by ring]
      simp only [Real.rpow_add hL0, Real.rpow_one]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hexp := hLe L (le_of_max_le_right hL) s hs0 hsa
  have e2 : Lr ^ (-(2 * M * ((s : ℝ) + 1))) = (Lr ^ (-(M * (s + 1)))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have e3 : Lr ^ (2 * m) = (Lr ^ m) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  rw [e2, e3] at hexp
  have hXC2 := pow_le_pow_left₀ (by positivity) hXC 2
  have hΦ2 := pow_le_pow_left₀ (by positivity) hΦ 2
  have hE : 0 ≤ 400 * Real.exp (-(Lr ^ (1 / 50 : ℝ)) / 2) := by positivity
  calc 400 * Real.exp (-(Lr ^ (1 / 50 : ℝ)) / 2) * (Lr ^ C₀) ^ 2 *
        (2 + Cd + 12 * (2 * (27 * (Lr ^ C₀) ^ 2 * Lr ^ C'))) ^ 2 =
      400 * Real.exp (-(Lr ^ (1 / 50 : ℝ)) / 2) *
        (Lr ^ C₀ * (2 + Cd + 12 * (2 * (27 * (Lr ^ C₀) ^ 2 * Lr ^ C')))) ^ 2 := by ring
    _ ≤ 400 * Real.exp (-(Lr ^ (1 / 50 : ℝ)) / 2) * (Lr ^ m) ^ 2 :=
        mul_le_mul_of_nonneg_left hXC2 hE
    _ ≤ ((θ * Lr ^ (-D₂) * (Lr ^ (-C₁) / 2)) ^ s *
        (θ * Lr ^ (-D₂) * (Lr ^ (-CU) / (840 * Lr)) / (840 * Lr))) ^ 2 := hexp.trans hΦ2
    _ = _ := by ring

end Large
/-- The last step of (38.23): `4e (a/κ_c) ρ ≤ a (β ε Φ)² / (κ_c C_D)²` with `κ_c = ε²` when
`ρ ≤ (10 X β)²` and `400 e X² C_D² ≤ Φ²`. -/
private theorem transmission_final_alg {a ε ρ e X β Φ CD : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hCD : 0 < CD) (hρ : ρ ≤ (10 * X * β) ^ 2) (he : 0 ≤ e)
    (hP : 400 * e * X ^ 2 * CD ^ 2 ≤ Φ ^ 2) :
    4 * e * (a / ε ^ 2) * ρ ≤ a * (β * ε * Φ) ^ 2 / (ε ^ 2 * CD) ^ 2 := by
  have h1 : 4 * e * ρ * CD ^ 2 ≤ β ^ 2 * Φ ^ 2 := by
    have h2 : 4 * e * ρ * CD ^ 2 ≤ 4 * e * (10 * X * β) ^ 2 * CD ^ 2 := by
      have : 0 ≤ 4 * e * CD ^ 2 := by positivity
      nlinarith
    have h3 : 4 * e * (10 * X * β) ^ 2 * CD ^ 2 = β ^ 2 * (400 * e * X ^ 2 * CD ^ 2) := by ring
    have h4 := mul_le_mul_of_nonneg_left hP (sq_nonneg β)
    linarith
  have e1 : a * (β * ε * Φ) ^ 2 / (ε ^ 2 * CD) ^ 2 = a / ε ^ 2 * (β ^ 2 * Φ ^ 2 / CD ^ 2) := by
    field_simp
  have e2 : 4 * e * (a / ε ^ 2) * ρ = a / ε ^ 2 * (4 * e * ρ) := by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- (38.23) for a fixed exterior on the retained boundary event
`‖T̂⁻¹‖ ≤ L^{5D_b + 2}`: `E_{υ,ζ} |t|² ≥ e^{-L^{.02}/2} (a/κ_c) ρ`, given the claim of
§37.5.1 at the exponent `C₀'`. -/
theorem lower_transmission_fixed (κw C₀ D₁ Db C₀' C₁ Cd : ℝ) (L₁ : ℕ) (hκ : 0 < κw)
    (hC₀ : 0 ≤ C₀) (hD₁ : C₀ + 5 < D₁) (hDb : 4 ≤ Db) (h₁ : 5 * Db + 3 ≤ C₀')
    (h₂ : 2 * C₀ + D₁ + 4 ≤ C₀') (hCd : 0 ≤ Cd)
    (hpath : ShellPathHyp (1 / 100) C₀' (κw / 4) 6 C₁ L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (v₀ : punctSet L → ℝ) (E a₀ : ℝ), CellData L C₀ κw v₀ E a₀ →
      ∀ b₀ d a : ℝ, |b₀| ≤ 1 → |d| ≤ Cd * shellResp L v₀ E ^ 2 → 0 < a →
        a ≤ shellResp L v₀ E ^ 2 →
      ∀ {ιP : Type} [Fintype ιP] [DecidableEq ιP] (N : Matrix (punctSet L) ιP ℝ)
        (Th : Matrix ιP ιP ℂ) (kh : ιP → ℂ), IsLayerCoupling L N → Thᵀ = Th → IsPassive Th →
      IsUnit Th.det → resOpLe Th⁻¹ ((L : ℝ) ^ (5 * Db + 2)) →
        ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) *
            (a / shellResp L v₀ E ^ 2) * extWeight Th kh) ≤
          ∫⁻ p, ENNReal.ofReal (‖respAmp L (branchPot L v₀ p.1 p.2) E
              (rootPot L (branchPot L v₀ p.1 p.2) E (shellResp L v₀ E ^ 2) b₀ d) a
              (shellResp L v₀ E ^ 2) N Th kh‖ ^ 2)
            ∂(unifLaw ((L : ℝ) ^ (-D₁))).prod
              (Measure.pi fun x =>
                bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)) := by
  have hC' : (0 : ℝ) < D₁ + 3 := by linarith
  have hDb0 : (0 : ℝ) < Db := by linarith
  have hD₁0 : 0 ≤ D₁ := by linarith
  obtain ⟨CU, LU, hRB⟩ := shell_response_bounds κw C₀ D₁ Db (D₁ + 3) hκ hC₀ hD₁ hDb0 hC'
  obtain ⟨LS, hSM⟩ := shell_matrix_of_branch κw C₀ D₁ Db (D₁ + 3) C₀' hκ hC₀ hD₁ hDb0 hC' h₁
    (by linarith)
  obtain ⟨Cx, hCx, hEx⟩ := schurB_exceptional
  refine ⟨7 * C₀ + 2 * (D₁ + 3) + |C₁| + 2 * |CU| + 10, fun D₂ hD₂ => ?_⟩
  have hD₂0 : 0 ≤ D₂ := by linarith [abs_nonneg C₁, abs_nonneg CU]
  obtain ⟨LB, hBB⟩ := branch_bounds C₀ D₁ D₂ hC₀ hD₁ (by linarith [abs_nonneg C₁, abs_nonneg CU])
  obtain ⟨LP, hLP⟩ := transmission_large_P C₀ (D₁ + 3) C₁ CU Cd D₂ hC₀ hC'.le hCd hD₂0
  refine ⟨max (max (max LU LS) (max LB LP)) (max L₁ ⌈10 ^ 7 + 80 * Cx⌉₊), ?_⟩
  intro L hL v₀ E a₀ hcd b₀ d a hb₀ hd ha haε ιP _ _ N Th kh hN hTs hTp hTu hTn
  have hLU : LU ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hL)
  have hLS : LS ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hL)
  have hLB : LB ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hL)
  have hLP' : LP ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hL)
  have hL₁ : L₁ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hLT : 10 ^ 7 + 80 * Cx ≤ (L : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hLr1 : (1 : ℝ) ≤ L := by linarith
  have hL1 : 1 ≤ L := by exact_mod_cast hLr1
  have hL0 : (0 : ℝ) < L := by linarith
  set ε := shellResp L v₀ E with hεdef
  set ρ := extWeight Th kh with hρdef
  have hε : 0 < ε := by
    have h0 : 0 ≤ ε := Real.sqrt_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at haε; linarith
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hρ0.lt_or_eq with hρ | hρ
  swap
  · rw [← hρ, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  -- the scales
  set X := (L : ℝ) ^ C₀ with hXdef
  set Y := (L : ℝ) ^ (D₁ + 3) with hYdef
  set w := (L : ℝ) ^ (-D₂) with hwdef
  set r := (L : ℝ) ^ (-D₁) with hrdef
  have hX : 1 ≤ X := Real.one_le_rpow hLr1 hC₀
  have hY : 1 ≤ Y := Real.one_le_rpow hLr1 hC'.le
  have hw : 0 < w := by positivity
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLr1 (by linarith)
  obtain ⟨S1, S2, S3, S4, SE⟩ := transmission_large_S C₀ D₁ C₁ CU Cx D₂ hC₀ hD₁0 hD₂ hLT
    hCx.le X Y w rfl rfl rfl
  have hεX : ε ≤ 2 * X := transmission_eps_le v₀ E (by linarith) hcd.inv_le
  have hE4 : |a₀ - E| ≤ 4 := by
    rw [abs_sub_comm]; linarith [hcd.energy]
  -- the good shifts
  have hξ : ((L : ℝ) ^ (-(D₁ + 3)))⁻¹ = Y := by rw [Real.rpow_neg hL0.le, inv_inv]
  set G : Set ℝ := {υ | υ ∈ Set.Icc (-r) r ∧
    IsUnit (schurB L (branchPot L v₀ υ 0) E N Th).det ∧
    resOpLe (schurB L (branchPot L v₀ υ 0) E N Th)⁻¹ Y} with hGdef
  have hzero : ∀ x, |(0 : punctSet L → ℝ) x| ≤ jitterWidth L w ε x := fun x => by
    simp only [Pi.zero_apply, abs_zero, jitterWidth]
    split_ifs <;> positivity
  have hGmass : ENNReal.ofReal (1 / 2) ≤ unifLaw r G := by
    have hv7 : ∀ x : punctSet L, (x : Plane) ∈ rimPlus L →
        |v₀ x + (0 : punctSet L → ℝ) x - E| ≤ 7 := by
      intro x hx
      rw [hcd.shell_const x (transmission_rimPlus_far hL1 hx).2, Pi.zero_apply, add_zero]
      linarith
    have hAall : ∀ υ ∈ Set.Icc (-r) r,
        IsUnit (cellMat L (branchPot L v₀ υ 0) E).det := fun υ hυ =>
      (hBB L hLB v₀ E hcd.unit hcd.inv_le υ 0 (abs_le.2 hυ) hzero).1
    have hB := hEx L v₀ 0 E r ((L : ℝ) ^ (-(D₁ + 3))) (by positivity) hr1 hv7 N Th hN hTs hTp
      hAall
    rw [hξ] at hB
    refine transmission_unif_good hr G {υ ∈ Set.Icc (-r) r |
      ¬ (IsUnit (schurB L (branchPot L v₀ υ 0) E N Th).det ∧
        resOpLe (schurB L (branchPot L v₀ υ 0) E N Th)⁻¹ Y)}
      (fun υ hυ hG => ⟨hυ, fun h => hG ⟨hυ, h⟩⟩) hB ?_
    have hcard : (Fintype.card ιP : ℝ) ≤ 80 * L := by exact_mod_cast hN.card_le
    calc Cx * (L : ℝ) ^ (-(D₁ + 3)) * Fintype.card ιP ≤
        Cx * (L : ℝ) ^ (-(D₁ + 3)) * (80 * L) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
      _ ≤ r := SE
  -- the integral
  have hmeas := transmission_meas_amp v₀ E (ε ^ 2) b₀ d a N Th kh
  have hwd : ∀ x, 0 < jitterWidth L w ε x := fun x => by
    simp only [jitterWidth]; split_ifs <;> positivity
  have key := transmission_lintegral_lower (unifLaw r) (jitterWidth L w ε) hwd _ hmeas G hGmass
    (ENNReal.ofReal (4 * Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2) * ρ)) ?_
  · refine le_trans (le_of_eq ?_) key
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  -- the fibre of a good shift
  rintro υ ⟨hυI, hBu, hBi⟩
  have hυ : |υ| ≤ r := abs_le.2 hυI
  obtain ⟨hA, hAi, -, -, -, -, -⟩ := hBB L hLB v₀ E hcd.unit hcd.inv_le υ 0 hυ hzero
  have hjit : ∀ ζ : punctSet L → ℝ, (∀ x, |ζ x| ≤ jitterWidth L w ε x) →
      IsUnit (cellMat L (branchPot L v₀ υ ζ) E).det ∧
        rimResp L (branchPot L v₀ υ ζ) E ≤ 4 * ε ^ 2 := fun ζ hζ => by
    obtain ⟨h1, -, -, -, -, -, h7⟩ := hBB L hLB v₀ E hcd.unit hcd.inv_le υ ζ hυ hζ
    exact ⟨h1, h7⟩
  have hM := hSM L hLS v₀ E a₀ hcd υ hυ N Th hN hTs hTp hTu hTn hBu hBi
  obtain ⟨hU1, hU2⟩ := hRB L hLU v₀ E a₀ hcd hε υ hυ N Th hN hTs hTp hTu hTn hBu hBi
  have hpath' := fun x y hx hy => hpath L hL₁ (E - a₀) _ hM x y hx hy
  have hv : ∀ x : punctSet L, (x : Plane) ∈ rimSet L → |branchPot L v₀ υ 0 x - E| ≤ 5 := by
    intro x hx
    have hxp := transmission_rim_plus hx
    simp only [branchPot, hxp, ite_true, Pi.zero_apply, add_zero]
    rw [hcd.shell_const x (transmission_rimPlus_far hL1 hxp).2]
    calc |a₀ + υ - E| = |(a₀ - E) + υ| := by ring_nf
      _ ≤ |a₀ - E| + |υ| := abs_add_le _ _
      _ ≤ 4 + 1 := add_le_add hE4 (hυ.trans hr1)
      _ = 5 := by norm_num
  -- `β > 0`
  obtain ⟨hK, -⟩ := transmission_K0_bound (branchPot L v₀ υ 0) E hN hX hY hA hAi hBu hBi
  obtain ⟨hN1, hN2⟩ := transmission_layer_Op hN
  have hAi' := transmission_Op_map_res (by linarith) hAi
  have hrho := transmission_rho N hA hK hTp hX hAi' hN1 hN2 kh
  set β := shellMatrix_nrm (((transmission_blk (cellMat L (branchPot L v₀ υ 0) E) N Th)⁻¹ *ᵥ
    Sum.elim 0 kh) ∘ Sum.inr) with hβ
  have hsqρ : Real.sqrt ρ = Real.sqrt (vecSq ((Th - Complex.I • 1)⁻¹ *ᵥ kh)) := rfl
  have hb : 0 < β := by
    have h1 : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
    rw [hsqρ] at h1
    have h2 := lt_of_lt_of_le h1 hrho
    by_contra h
    have : β = 0 := le_antisymm (not_lt.1 h) (transmission_nrm_nonneg _)
    rw [this, mul_zero] at h2
    exact lt_irrefl _ h2
  have hρle : ρ ≤ (10 * X * β) ^ 2 := by
    rw [← Real.sq_sqrt hρ0, hsqρ]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrho 2
  obtain ⟨s, hsS, hν⟩ := transmission_fiber_amp hL1 v₀ υ E ε X Y w CU ((L : ℝ) ^ (-C₁))
    (C₁ * (L : ℝ) ^ (1 / 100 : ℝ)) a b₀ d Cd N Th kh hX hY hw hε hεX (by positivity) hN hTs hTp
    hTu hA hAi hBu hBi hM hU1 hU2 hv hpath' hb S1 S2 S3 S4 ha haε hb₀ hd hjit
  refine hν.trans (measure_mono fun ζ hζ => ?_)
  simp only [Set.mem_ofPred_eq] at hζ ⊢
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hζ)
  have hP := hLP L hLP' s hsS
  have hCD : 0 < 2 + Cd + 12 * (2 * (27 * X ^ 2 * Y)) := by positivity
  have := transmission_final_alg (a := a) (ε := ε) (ρ := ρ)
    (e := Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2)) (X := X) (β := β)
    (Φ := ((1 / (18 * (s + 1) * (bumpF 0 + 1)) * w * ((L : ℝ) ^ (-C₁) / 2)) ^ s *
      (1 / (18 * (s + 1) * (bumpF 0 + 1)) * w * ((L : ℝ) ^ (-CU) / (840 * L))) / (840 * L)))
    ha.le hε hCD hρle (Real.exp_pos _).le (by linarith)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · ring
  · congr 2
    ring

end Anderson2D.Boundary
