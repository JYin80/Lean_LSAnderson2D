module

public import AndersonEdge.Removal.Experiment
public import Anderson2D.Scatter.Trace
public import Anderson2D.Transmission.DiskIntegral
public import Anderson2D.Comparison.HaarClose
public import Anderson2D.Comparison.AngularTorus
public import Anderson2D.Model.Finite

/-!
# Passes over the contacts of a tile law

The state with given closed pieces, the insertion of a port and the energy along a pass (§57,
§59.1.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

open Anderson2D.Comparison

/-! ### The scattering matrix under a change at one site -/

section Scat

variable {N : ℕ} [NeZero N]

/-- The entries of the scattering matrix. -/
theorem masked_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (u v : Site N) : scatMatrix H a E 0 u v = (1 : Matrix (Site N) (Site N) ℂ) u v +
      2 * Complex.I * ((Real.sqrt (a u) : ℝ) : ℂ) * scatResolvent H a E 0 u v *
        ((Real.sqrt (a v) : ℝ) : ℂ) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- A singular argument gives the scattering matrix `1`. -/
private theorem masked_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- At nonnegative strengths the scattering matrix is unitary and symmetric. -/
theorem masked_scat_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) : scatMatrix H a E 0 ∈ unitaryGroup (Site N) ℂ ∧
      (scatMatrix H a E 0)ᵀ = scatMatrix H a E 0 := by
  refine ⟨?_, scatMatrix_transpose hH a E 0⟩
  by_cases h : IsUnit (scatArg H a E 0).det
  · exact scatMatrix_mem_unitaryGroup hH ha E h
  · rw [masked_scat_singular H a E h]; exact one_mem _

omit [NeZero N] in
/-- The argument after a change of the diagonal and of the strengths. -/
private theorem masked_scatArg_change (H : Matrix (Site N) (Site N) ℝ) (a a' d : Site N → ℝ)
    (E : ℝ) :
    scatArg (H + Matrix.diagonal d) a' E 0 = scatArg H a E 0 +
      Matrix.diagonal fun x => ((d x : ℝ) : ℂ) - Complex.I * ((a' x - a x : ℝ) : ℂ) := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [scatArg]
    ring
  · simp [scatArg, h]

/-- A null vector of the argument vanishes at every site of positive strength. -/
private theorem masked_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {v : Site N → ℂ} (hv : scatArg H a E 0 *ᵥ v = 0) (x : Site N)
    (hx : a x ≠ 0) : v x = 0 := by
  have h0 : star v ⬝ᵥ (scatArg H a E 0 *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  have h1 : (star v ⬝ᵥ ((H.map fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
    have hherm : (H.map fun t : ℝ => (t : ℂ)).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
      rw [← Matrix.transpose_apply H, hH]
    exact hherm.im_star_dotProduct_mulVec_self v
  have h2 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = -∑ x, a x * ‖v x‖ ^ 2 := by
    have e1 : scatArg H a E 0 *ᵥ v = (H.map fun t : ℝ => (t : ℂ)) *ᵥ v - (E : ℂ) • v -
        fun x => Complex.I * (a x : ℂ) * v x := by
      funext x
      simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
      push_cast
      ring
    rw [e1, dotProduct_sub, dotProduct_sub, Complex.sub_im, Complex.sub_im, h1]
    have e2 : (star v ⬝ᵥ ((E : ℂ) • v)).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have e3 : (star v ⬝ᵥ fun x => Complex.I * (a x : ℂ) * v x).im = ∑ x, a x * ‖v x‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [e2, e3]; ring
  rw [h0, Complex.zero_im] at h2
  have h3 : ∑ x, a x * ‖v x‖ ^ 2 = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (ha i) (sq_nonneg ‖v i‖)).1 h3 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h hx
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

/-- If the argument is singular it stays singular under every change at the sites of positive
strength. -/
private theorem masked_singular_change {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (a' d : Site N → ℝ)
    (hd : ∀ x, a x = 0 → d x = 0 ∧ a' x = 0) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ¬ IsUnit (scatArg (H + Matrix.diagonal d) a' E 0).det := by
  rw [isUnit_iff_ne_zero, not_not] at h ⊢
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩
  rw [masked_scatArg_change H a, Matrix.add_mulVec, hv, zero_add]
  funext x
  rw [Matrix.mulVec_diagonal]
  by_cases hx : a x = 0
  · simp [hd x hx, hx]
  · simp [masked_kernel hH ha E hv x hx]

/-- The change of the scattering matrix when the shift and the strength of one site change. -/
private theorem masked_rank_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (p : Site N)
    (hap : 0 < a p) (hinv : IsUnit (scatArg H a E 0).det) (δ g : ℝ) (hg : 0 ≤ g) (lam d : ℂ)
    (hlam : lam = (δ : ℂ) - Complex.I * ((g - a p : ℝ) : ℂ))
    (hd : d = 1 + lam * (scatMatrix H a E 0 p p - 1) / (2 * Complex.I * (a p : ℂ))) :
    (d = 0 → ¬ IsUnit (scatArg (H + Matrix.diagonal (Pi.single p δ)) (Function.update a p g)
      E 0).det) ∧
    (d ≠ 0 → IsUnit (scatArg (H + Matrix.diagonal (Pi.single p δ)) (Function.update a p g)
      E 0).det ∧
      (∀ u v, u ≠ p → v ≠ p →
        scatMatrix (H + Matrix.diagonal (Pi.single p δ)) (Function.update a p g) E 0 u v =
          scatMatrix H a E 0 u v + Complex.I * lam / (2 * (a p : ℂ) * d) *
            scatMatrix H a E 0 u p * scatMatrix H a E 0 p v) ∧
      (∀ u, u ≠ p →
        scatMatrix (H + Matrix.diagonal (Pi.single p δ)) (Function.update a p g) E 0 u p =
          ((Real.sqrt (g / a p) : ℝ) : ℂ) / d * scatMatrix H a E 0 u p) ∧
      ∀ u, u ≠ p →
        scatMatrix (H + Matrix.diagonal (Pi.single p δ)) (Function.update a p g) E 0 p u =
          ((Real.sqrt (g / a p) : ℝ) : ℂ) / d * scatMatrix H a E 0 p u) := by
  set A := scatArg H a E 0 with hA
  set G := A⁻¹ with hG
  have hap' : (a p : ℂ) ≠ 0 := by exact_mod_cast hap.ne'
  have hAG : A * G = 1 := Matrix.mul_nonsing_inv _ hinv
  have hrr : ((Real.sqrt (a p) : ℝ) : ℂ) * ((Real.sqrt (a p) : ℝ) : ℂ) = (a p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hap.le]
  have hr0 : ((Real.sqrt (a p) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hap).ne'
  have hS : ∀ u v, scatMatrix H a E 0 u v = (1 : Matrix (Site N) (Site N) ℂ) u v +
      2 * Complex.I * ((Real.sqrt (a u) : ℝ) : ℂ) * G u v * ((Real.sqrt (a v) : ℝ) : ℂ) :=
    fun u v => by rw [masked_scat_apply, scatResolvent_eq]
  have hd' : d = 1 + lam * G p p := by
    rw [hd, hS p p, Matrix.one_apply_eq]
    have hI := Complex.I_ne_zero
    field_simp
    linear_combination (2 * Complex.I * lam * G p p) * hrr
  set P : Matrix (Site N) (Site N) ℂ := Matrix.diagonal (Pi.single p lam) with hP
  have hA' : scatArg (H + Matrix.diagonal (Pi.single p δ)) (Function.update a p g) E 0 = A + P := by
    rw [masked_scatArg_change H a, hP]
    congr 2
    funext x
    by_cases hx : x = p
    · subst hx; simp [hlam]
    · simp [hx]
  have hPX : ∀ (X : Matrix (Site N) (Site N) ℂ) u v, (P * X) u v = if u = p then lam * X p v else 0
      :=
    fun X u v => by
    rw [hP, Matrix.diagonal_mul]
    by_cases h : u = p
    · subst h; simp
    · simp [h]
  constructor
  · intro h0
    rw [hA', isUnit_iff_ne_zero, not_not]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun u => G u p, fun h => ?_, ?_⟩
    · have h1 : (A * G) p p = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [show G k p = 0 from congrFun h k, mul_zero]
      rw [hAG, Matrix.one_apply_eq] at h1
      exact one_ne_zero h1
    · funext u
      have h1 : ((A + P) *ᵥ fun u => G u p) u = ((A + P) * G) u p := rfl
      rw [h1, Matrix.add_mul, Matrix.add_apply, hAG, hPX, Matrix.one_apply, Pi.zero_apply]
      split_ifs
      · rw [← hd', h0]
      · simp
  · intro h0
    set G' : Matrix (Site N) (Site N) ℂ := Matrix.of fun u v => G u v - lam / d * G u p * G p v
      with hG'
    have hmul : (A + P) * G' = 1 := by
      have e1 : G' = G - Matrix.of fun u v => lam / d * G u p * G p v := by
        ext u v; simp [hG']
      have e2 : A * (Matrix.of fun u v => lam / d * G u p * G p v) =
          Matrix.of fun u v => if u = p then lam / d * G p v else 0 := by
        ext u v
        rw [Matrix.mul_apply]
        have : ∑ k, A u k * G k p = if u = p then 1 else 0 := by
          rw [← Matrix.mul_apply, hAG, Matrix.one_apply]
        simp only [Matrix.of_apply]
        calc _ = (∑ k, A u k * G k p) * (lam / d * G p v) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [this]; split_ifs <;> simp
      rw [Matrix.add_mul]
      nth_rw 1 [e1]
      rw [Matrix.mul_sub, hAG, e2]
      have hG'a : ∀ u v, G' u v = G u v - lam / d * G u p * G p v := fun _ _ => rfl
      ext u v
      rw [Matrix.add_apply, Matrix.sub_apply, hPX, Matrix.of_apply, hG'a]
      split_ifs with h
      · have : lam * (G p v - lam / d * G p p * G p v) = lam / d * G p v * (d - lam * G p p) := by
          field_simp
        rw [this, hd']; ring
      · ring
    have hu : IsUnit (A + P).det := Matrix.isUnit_det_of_right_inverse hmul
    have hres : scatResolvent (H + Matrix.diagonal (Pi.single p δ)) (Function.update a p g) E 0 =
        G' := by
      rw [scatResolvent_eq, hA']; exact Matrix.inv_eq_right_inv hmul
    have hS' : ∀ u v, scatMatrix (H + Matrix.diagonal (Pi.single p δ)) (Function.update a p g) E 0
        u v = (1 : Matrix (Site N) (Site N) ℂ) u v +
        2 * Complex.I * ((Real.sqrt (Function.update a p g u) : ℝ) : ℂ) *
          (G u v - lam / d * G u p * G p v) *
          ((Real.sqrt (Function.update a p g v) : ℝ) : ℂ) := fun u v => by
      rw [masked_scat_apply, hres, hG', Matrix.of_apply]
    have hsq : ((Real.sqrt (g / a p) : ℝ) : ℂ) * ((Real.sqrt (a p) : ℝ) : ℂ) =
        ((Real.sqrt g : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hap.ne']
    refine ⟨by rw [hA']; exact hu, fun u v hu hv => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · rw [hS', hS u v, hS u p, hS p v, Matrix.one_apply_ne hu, Matrix.one_apply_ne (Ne.symm hv)]
      simp only [Function.update_of_ne hu, Function.update_of_ne hv]
      generalize ((Real.sqrt (a u) : ℝ) : ℂ) = su
      generalize ((Real.sqrt (a v) : ℝ) : ℂ) = sv
      have hk : Complex.I * lam / (2 * (a p : ℂ) * d) * ((2 * Complex.I) * (2 * Complex.I) *
          (((Real.sqrt (a p) : ℝ) : ℂ) * ((Real.sqrt (a p) : ℝ) : ℂ))) =
          -(2 * Complex.I * (lam / d)) := by
        rw [hrr]
        field_simp
        linear_combination lam * Complex.I_sq
      linear_combination (-(su * G u p * G p v * sv)) * hk
    · rw [hS', hS u p, Matrix.one_apply_ne hu]
      simp only [Function.update_of_ne hu, Function.update_self]
      rw [← hsq]
      have : G u p - lam / d * G u p * G p p = G u p / d := by
        field_simp; rw [hd']; ring
      rw [this]
      ring
    · rw [hS', hS p u, Matrix.one_apply_ne (Ne.symm hu)]
      simp only [Function.update_of_ne hu, Function.update_self]
      rw [← hsq]
      have : G p u - lam / d * G p p * G p u = G p u / d := by
        field_simp; rw [hd']; ring
      rw [this]
      ring

/-- The quadratic form of data that vanish at `c` when the block off `c` changes by
`k g gᵀ`. -/
private theorem masked_dataForm_step {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℂ}
    (hS : Sᵀ = S) (x : ι → ℝ) (c : ι) (hx : x c = 0) (k : ℂ)
    (hT : ∀ u v, u ≠ c → v ≠ c → T u v = S u v + k * S u c * S c v) :
    dataForm T x = dataForm S x + 2 * (k * traceQ S x c).re +
      ‖k‖ ^ 2 * (∑ i, x i * ‖S i c‖ ^ 2) ^ 2 := by
  have hterm : ∀ i j, x i * x j * ‖T i j‖ ^ 2 = x i * x j * ‖S i j‖ ^ 2 +
      2 * (k * (((x i * x j : ℝ) : ℂ) * (starRingEnd ℂ (S i j) * S i c * S c j))).re +
        ‖k‖ ^ 2 * ((x i * ‖S i c‖ ^ 2) * (x j * ‖S c j‖ ^ 2)) := by
    intro i j
    by_cases hi : i = c
    · rw [hi, hx]; simp
    by_cases hj : j = c
    · rw [hj, hx]; simp
    have hn : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (starRingEnd ℂ u * v).re + ‖v‖ ^ 2 := by
      intro u v
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have e1 : k * (((x i * x j : ℝ) : ℂ) * (starRingEnd ℂ (S i j) * S i c * S c j)) =
        ((x i * x j : ℝ) : ℂ) * (starRingEnd ℂ (S i j) * (k * S i c * S c j)) := by ring
    rw [hT i j hi hj, hn, e1, Complex.re_ofReal_mul, norm_mul, norm_mul, mul_pow, mul_pow]
    ring
  have hsy : ∀ j, ‖S c j‖ = ‖S j c‖ := fun j => by rw [← Matrix.transpose_apply S j c, hS]
  have h2 : ∑ i, ∑ j,
      2 * (k * (((x i * x j : ℝ) : ℂ) * (starRingEnd ℂ (S i j) * S i c * S c j))).re =
      2 * (k * traceQ S x c).re := by
    rw [traceQ, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  have h3 : ∑ i, ∑ j, ‖k‖ ^ 2 * ((x i * ‖S i c‖ ^ 2) * (x j * ‖S c j‖ ^ 2)) =
      ‖k‖ ^ 2 * (∑ i, x i * ‖S i c‖ ^ 2) ^ 2 := by
    rw [sq (∑ i, x i * ‖S i c‖ ^ 2), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hsy]
  unfold dataForm
  simp only [hterm, Finset.sum_add_distrib]
  rw [h2, h3]

/-- Off a decoupled site the row of a unitary matrix vanishes. -/
private theorem masked_row_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) (c : ι) (h : ‖S c c‖ = 1) {u : ι} (hu : u ≠ c) :
    S u c = 0 := by
  have hrow : ∑ j, ‖S c j‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hS) c) c
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : ∑ j, ((‖S c j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), h] at hrow
  have h0 : ∑ j ∈ Finset.univ.erase c, ‖S c j‖ ^ 2 = 0 := by linarith
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 u
    (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩)
  have h2 : S c u = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  rw [← Matrix.transpose_apply S c u, hsym, h2]

/-- The data energy is nonnegative. -/
private theorem masked_dataEnergy_nonneg {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ) (x : ι → ℝ) :
    0 ≤ dataEnergy S x := by unfold dataEnergy; positivity

/-- The data energy of the identity vanishes. -/
private theorem masked_dataEnergy_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    dataEnergy (1 : Matrix ι ι ℂ) x = 0 := by
  unfold dataEnergy
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-- The determinant of a measurably parametrised complex matrix is measurable. -/
private theorem masked_meas_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun t => M t i j) :
    Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

/-- The entries of the inverse of a measurably parametrised complex matrix are measurable. -/
private theorem masked_meas_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) :
    Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (masked_meas_det M hM).inv.mul (masked_meas_det _ fun a c => ?_)
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a c

/-- The entries of the scattering matrix are measurable in the parameters. -/
theorem masked_meas_scat {α : Type*} [MeasurableSpace α]
    (H : α → Matrix (Site N) (Site N) ℝ)
    (a : α → Site N → ℝ) (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j)
    (ha : ∀ x, Measurable fun t => a t x) (i j : Site N) :
    Measurable fun t => scatMatrix (H t) (a t) E 0 i j := by
  have hA : ∀ i j, Measurable fun t => scatArg (H t) (a t) E 0 i j := by
    intro i j
    have h1 := hH i j
    have h2 := ha i
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      fun_prop
  simp only [masked_scat_apply, scatResolvent_eq]
  have h3 := masked_meas_inv _ hA i j
  have hs : ∀ x, Measurable fun t => (((Real.sqrt (a t x) : ℝ)) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (ha x))
  exact measurable_const.add (((measurable_const.mul (hs i)).mul h3).mul (hs j))

/-- The data energy of a measurably parametrised matrix is measurable. -/
private theorem masked_meas_dataEnergy {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (S : α → Matrix ι ι ℂ) (hS : ∀ i j, Measurable fun t => S t i j) (x : ι → ℝ) :
    Measurable fun t => dataEnergy (S t) x := by
  unfold dataEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hS i j).norm.pow_const 2).mul measurable_const

/-- The update coefficient at a phase of modulus one. -/
private theorem masked_gamma_bound {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    1 - w * closePhase b y ≠ 0 ∧ ‖closeGamma w (closePhase b y)‖ ≤ 1 / (1 - ‖w‖) := by
  have h1 : 1 - ‖w‖ ≤ ‖1 - w * closePhase b y‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (w * closePhase b y)
    rwa [norm_one, norm_mul, norm_closePhase hb, mul_one] at h
  have h2 : 0 < 1 - ‖w‖ := by linarith
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, norm_zero] at h1; linarith
  · unfold closeGamma
    rw [norm_div, norm_closePhase hb]
    exact one_div_le_one_div_of_le h2 h1

/-- The scattering matrix after the closing of one piece of strength `b` with the shift `y`. -/
private theorem masked_piece_step (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ}
    (E : ℝ) (c : Site N) {b : ℝ} (hb : 0 < b) (hbc : b ≤ a c)
    (hinv : IsUnit (scatArg H a E 0).det) (y : ℝ) (w : ℂ)
    (hw : w = 1 + ((b / a c : ℝ) : ℂ) * (scatMatrix H a E 0 c c - 1)) :
    (1 - w * closePhase b y = 0 → scatMatrix (H + Matrix.diagonal (Pi.single c y))
        (Function.update a c (a c - b)) E 0 = 1) ∧
      (1 - w * closePhase b y ≠ 0 → ∀ u v, u ≠ c → v ≠ c →
        scatMatrix (H + Matrix.diagonal (Pi.single c y)) (Function.update a c (a c - b)) E 0 u v =
          scatMatrix H a E 0 u v + ((b / a c : ℝ) : ℂ) * closeGamma w (closePhase b y) *
            scatMatrix H a E 0 u c * scatMatrix H a E 0 c v) := by
  have hac : 0 < a c := hb.trans_le hbc
  have hy0 : ((y : ℂ) - b * Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact hb.ne' this
  have hac' : (a c : ℂ) ≠ 0 := by exact_mod_cast hac.ne'
  have hI := Complex.I_ne_zero
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h4 : closePhase b y = ((y : ℂ) + b * Complex.I) / ((y : ℂ) - b * Complex.I) := rfl
  obtain ⟨h1, h2⟩ := masked_rank_one H a E c hac hinv y (a c - b) (by linarith)
    ((y : ℂ) + b * Complex.I) (1 + ((y : ℂ) + b * Complex.I) * (scatMatrix H a E 0 c c - 1) /
      (2 * Complex.I * (a c : ℂ))) (by push_cast; ring) rfl
  have hkey : 1 + ((y : ℂ) + b * Complex.I) * (scatMatrix H a E 0 c c - 1) /
      (2 * Complex.I * (a c : ℂ)) =
      (1 - w * closePhase b y) * (((y : ℂ) - b * Complex.I) / (-(2 * Complex.I * b))) := by
    rw [hw, h4]
    push_cast
    generalize scatMatrix H a E 0 c c = r
    field_simp
    ring
  have hfac : ((y : ℂ) - b * Complex.I) / (-(2 * Complex.I * b)) ≠ 0 :=
    div_ne_zero hy0 (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hI) hb'))
  constructor
  · intro h0
    exact masked_scat_singular _ _ _ (h1 (by rw [hkey, h0, zero_mul]))
  · intro h0 u v hu hv
    rw [(h2 (by rw [hkey]; exact mul_ne_zero h0 hfac)).2.1 u v hu hv, hkey]
    congr 3
    unfold closeGamma
    generalize 1 - w * closePhase b y = q at h0 ⊢
    rw [h4]
    push_cast
    generalize (y : ℂ) - b * Complex.I = m at hy0 ⊢
    generalize (y : ℂ) + b * Complex.I = m'
    field_simp
    linear_combination (-m') * Complex.I_sq

/-- The mean change of the data energy under a family of steps at one site. -/
private theorem masked_drift_abstract {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hU : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) (S' : ℝ → Matrix ι ι ℂ)
    (hU' : ∀ y, S' y ∈ unitaryGroup ι ℂ) (c : ι) {b p : ℝ} (hb : 0 < b) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (w : ℂ) (hw : w = 1 + ((p : ℝ) : ℂ) * (S c c - 1))
    (hstep : ∀ y : ℝ, (1 - w * closePhase b y = 0 → S' y = 1) ∧
      (1 - w * closePhase b y ≠ 0 → ∀ u v, u ≠ c → v ≠ c → S' y u v = S u v +
        ((p : ℝ) : ℂ) * closeGamma w (closePhase b y) * S u c * S c v))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ι → ℝ) (hx : x c = 0) :
    ∫ y, dataEnergy (S' y) x ∂ν ≤ dataEnergy S x +
      4 * ‖closeMean ν b w‖ * p * ∑ u, ‖S c u‖ ^ 2 * (x c - x u) ^ 2 := by
  have hr1 : ‖S c c‖ ≤ 1 := entry_norm_bound_of_unitary hU c c
  have hw1 : ‖w‖ ≤ (1 - p) + p * ‖S c c‖ := by
    have : w = ((1 - p : ℝ) : ℂ) + ((p : ℝ) : ℂ) * S c c := by rw [hw]; push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp0.le,
      Real.norm_of_nonneg (by linarith)]
  have hRHS : 0 ≤ 4 * ‖closeMean ν b w‖ * p * ∑ u, ‖S c u‖ ^ 2 * (x c - x u) ^ 2 := by positivity
  have hform := fun y => dataEnergy_eq_form (hU' y) x
  have hformS := dataEnergy_eq_form hU x
  by_cases hr : ‖S c c‖ = 1
  · -- a decoupled site
    have hzero : ∀ u, x u ≠ 0 → S u c = 0 := fun u hu =>
      masked_row_zero hU hsym c hr fun h => hu (h ▸ hx)
    have hle : ∀ y, dataEnergy (S' y) x ≤ dataEnergy S x := by
      intro y
      by_cases h0 : 1 - w * closePhase b y = 0
      · rw [(hstep y).1 h0, masked_dataEnergy_one]; exact masked_dataEnergy_nonneg _ _
      · refine le_of_eq ?_
        rw [hform y, hformS]
        congr 2
        unfold dataForm
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases hu : x u = 0
        · simp [hu]
        by_cases hv : x v = 0
        · simp [hv]
        rw [(hstep y).2 h0 u v (fun h => hu (h ▸ hx)) (fun h => hv (h ▸ hx)), hzero u hu]
        simp
    have hi : ∫ y, dataEnergy (S' y) x ∂ν ≤ ∫ _, dataEnergy S x ∂ν :=
      integral_mono_of_nonneg (ae_of_all _ fun y => masked_dataEnergy_nonneg _ _)
        (integrable_const _) (ae_of_all _ hle)
    rw [integral_const, probReal_univ, one_smul] at hi
    linarith
  · have hr2 : ‖S c c‖ < 1 := lt_of_le_of_ne hr1 hr
    have hw2 : ‖w‖ < 1 := by nlinarith
    set γ := fun y : ℝ => closeGamma w (closePhase b y) with hγ
    have hγb := fun y => (masked_gamma_bound hb hw2 y).2
    have hγm : Measurable γ := by
      simp only [hγ, closeGamma, closePhase]
      fun_prop
    have hγi : Integrable γ ν :=
      Integrable.of_bound hγm.aestronglyMeasurable _ (ae_of_all _ hγb)
    have hμ : closeMean ν b w = ∫ y, γ y ∂ν := by simp [closeMean, hw2.ne, hγ]
    set Q := traceQ S x c with hQ
    have hle : ∀ y, dataEnergy (S' y) x ≤ dataEnergy S x - 4 * p * (γ y * Q).re := by
      intro y
      rw [hform y, hformS, masked_dataForm_step hsym x c hx (((p : ℝ) : ℂ) * γ y)
        ((hstep y).2 (masked_gamma_bound hb hw2 y).1)]
      have e1 : (((p : ℝ) : ℂ) * γ y * Q).re = p * (γ y * Q).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      rw [e1]
      have : 0 ≤ ‖((p : ℝ) : ℂ) * γ y‖ ^ 2 * (∑ i, x i * ‖S i c‖ ^ 2) ^ 2 := by positivity
      linarith
    have hre : Integrable (fun y => (γ y * Q).re) ν := (hγi.mul_const _).re
    have h1 : ∫ y, dataEnergy (S' y) x ∂ν ≤ ∫ y, (dataEnergy S x - 4 * p * (γ y * Q).re) ∂ν :=
      integral_mono_of_nonneg (ae_of_all _ fun y => masked_dataEnergy_nonneg _ _)
        ((integrable_const _).sub (hre.const_mul _)) (ae_of_all _ hle)
    have h2 : ∫ y, (dataEnergy S x - 4 * p * (γ y * Q).re) ∂ν =
        dataEnergy S x - 4 * p * (closeMean ν b w * Q).re := by
      rw [integral_sub (integrable_const _) (hre.const_mul _), integral_const, integral_const_mul,
        hμ, ← integral_mul_const]
      have h1 : ∫ y, (γ y * Q).re ∂ν = (∫ y, γ y * Q ∂ν).re := by
        have := integral_re (𝕜 := ℂ) (hγi.mul_const Q)
        simpa using this
      rw [h1]
      simp
    have h3 := norm_traceQ_le hU hsym x c
    have h4 : -(closeMean ν b w * Q).re ≤ ‖closeMean ν b w‖ * ∑ i, x i ^ 2 * ‖S i c‖ ^ 2 := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    have h5 : ∑ i, x i ^ 2 * ‖S i c‖ ^ 2 = ∑ u, ‖S c u‖ ^ 2 * (x c - x u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Matrix.transpose_apply S c u, hsym, hx]; ring
    rw [h5] at h4
    rw [h2] at h1
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * p by positivity)
    calc _ ≤ _ := h1
      _ ≤ dataEnergy S x + 4 * p * (‖closeMean ν b w‖ * ∑ u, ‖S c u‖ ^ 2 * (x c - x u) ^ 2) := by
        linarith
      _ = _ := by ring

/-- The closing of one piece of strength `b` at a site `c` with a shift drawn from `ν` raises the
data energy in mean by at most `4 |μ| (b/a_c) d_c(x)`. -/
private theorem masked_piece_drift {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (c : Site N) {b : ℝ} (hb : 0 < b) (hbc : b ≤ a c) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (x : Site N → ℝ) :
    ∫ y, dataEnergy (scatMatrix (H + Matrix.diagonal (Pi.single c y))
        (Function.update a c (a c - b)) E 0) x ∂ν ≤
      dataEnergy (scatMatrix H a E 0) x +
        4 * ‖closeMean ν b (1 + ((b / a c : ℝ) : ℂ) * (scatMatrix H a E 0 c c - 1))‖ * (b / a c) *
          ∑ u, ‖scatMatrix H a E 0 c u‖ ^ 2 * (x c - x u) ^ 2 := by
  wlog hx : x c = 0 generalizing x
  · have h := this (fun i => x i - x c) (sub_self _)
    simpa only [dataEnergy_sub_const, sub_sub_sub_cancel_right] using h
  have hac : 0 < a c := hb.trans_le hbc
  have ha' : ∀ u, 0 ≤ Function.update a c (a c - b) u := fun u => by
    by_cases h : u = c
    · subst h; simpa using hbc
    · simpa [Function.update_of_ne h] using ha u
  have hH' : ∀ y : ℝ, (H + Matrix.diagonal (Pi.single c y))ᵀ = H + Matrix.diagonal (Pi.single c y)
      :=
    fun y => by rw [Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  obtain ⟨hU, hsym⟩ := masked_scat_unitary hH ha E
  by_cases hinv : IsUnit (scatArg H a E 0).det
  swap
  · have h1 : ∀ y : ℝ, dataEnergy (scatMatrix (H + Matrix.diagonal (Pi.single c y))
        (Function.update a c (a c - b)) E 0) x = 0 := fun y => by
      rw [masked_scat_singular _ _ _ (masked_singular_change hH ha E _ _ (fun u hu => ?_) hinv),
        masked_dataEnergy_one]
      have : u ≠ c := fun h => hac.ne' (h ▸ hu)
      simp [this, hu]
    simp only [h1, integral_zero]
    have := masked_dataEnergy_nonneg (scatMatrix H a E 0) x
    have := hb.le
    positivity
  exact masked_drift_abstract hU hsym _ (fun y => (masked_scat_unitary (hH' y) ha' E).1) c hb
    (div_pos hb hac) ((div_le_one hac).2 hbc) _ rfl
    (fun y => masked_piece_step H E c hb hbc hinv y _ rfl) ν x hx

end Scat

/-! ### Insertion of one port (§59.1.1) -/

/-- The real shift at a probe of strength `g` that corresponds to the feedback `z`. -/
def masked_PortShift (g : ℝ) (z : ℂ) : ℝ := 2 * g * z.im / Complex.normSq (1 - z)

/-- The strength of a probe of strength `g` under the feedback `z`. -/
def masked_PortStr (g : ℝ) (z : ℂ) : ℝ := g * (1 - Complex.normSq z) / Complex.normSq (1 - z)

section Port

variable {N : ℕ} [NeZero N]

/-- A row of a unitary matrix has norm one. -/
theorem masked_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hS) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ∑ j, ((‖S i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h2

/-- The feedback at a probe is a change of its strength and shift, up to phases. -/
theorem masked_port {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (j : Site N) (haj : 0 < a j) {z : ℂ} (hz : ‖z‖ < 1) (u v : Site N)
    (huv : ¬ (u = j ∧ v = j)) :
    ‖scatMatrix (H + Matrix.diagonal (Pi.single j (masked_PortShift (a j) z)))
      (Function.update a j (masked_PortStr (a j) z)) E 0 u v‖ =
      ‖redheffer (scatMatrix H a E 0) j z u v‖ := by
  have hz2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hz1 : (1 : ℂ) - z ≠ 0 := fun h => by
    have : z = 1 := (sub_eq_zero.1 h).symm
    rw [this, norm_one] at hz; exact lt_irrefl _ hz
  have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 hz1
  have hg : 0 ≤ masked_PortStr (a j) z :=
    div_nonneg (mul_nonneg haj.le (by linarith)) hn.le
  obtain ⟨hU, -⟩ := masked_scat_unitary hH ha E
  have hden := redheffer_denom_ne_zero hU j hz
  by_cases hinv : IsUnit (scatArg H a E 0).det
  swap
  · rw [masked_scat_singular _ _ _ (masked_singular_change hH ha E _ _ (fun u hu => ?_) hinv),
      masked_scat_singular H a E hinv]
    · unfold redheffer
      by_cases hu : u = j
      · have hv : v ≠ j := fun h => huv ⟨hu, h⟩
        subst hu
        simp [hv, Matrix.one_apply_ne (Ne.symm hv)]
      · by_cases hv : v = j
        · subst hv
          simp [hu, Matrix.one_apply_ne hu]
        · simp [hu, hv, Matrix.one_apply_ne hu]
    · have : u ≠ j := fun h => haj.ne' (h ▸ hu)
      simp [this, hu]
  have hac' : (a j : ℂ) ≠ 0 := by exact_mod_cast haj.ne'
  have hI := Complex.I_ne_zero
  have hlam : (-(2 * Complex.I * (a j : ℂ) * z / (1 - z)) : ℂ) =
      ((masked_PortShift (a j) z : ℝ) : ℂ) -
        Complex.I * ((masked_PortStr (a j) z - a j : ℝ) : ℂ) := by
    have h1 : ((Complex.normSq (1 - z) : ℝ) : ℂ) = (1 - z) * (1 - starRingEnd ℂ z) := by
      rw [← Complex.mul_conj, map_sub, map_one]
    have h2 : ((Complex.normSq z : ℝ) : ℂ) = z * starRingEnd ℂ z := (Complex.mul_conj z).symm
    have h3 : (1 : ℂ) - starRingEnd ℂ z ≠ 0 := fun h => by
      refine hz1 ?_
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    have h4 : ((z.im : ℝ) : ℂ) = (z - starRingEnd ℂ z) / (2 * Complex.I) := by
      rw [Complex.sub_conj]; push_cast; field_simp
    unfold masked_PortShift masked_PortStr
    push_cast
    rw [h1, h2, h4]
    field_simp
    linear_combination (starRingEnd ℂ z - z) * Complex.I_sq
  obtain ⟨-, h2⟩ := masked_rank_one H a E j haj hinv (masked_PortShift (a j) z)
    (masked_PortStr (a j) z) hg _ (1 + (-(2 * Complex.I * (a j : ℂ) * z / (1 - z))) *
      (scatMatrix H a E 0 j j - 1) / (2 * Complex.I * (a j : ℂ))) hlam rfl
  have hd : 1 + (-(2 * Complex.I * (a j : ℂ) * z / (1 - z))) *
      (scatMatrix H a E 0 j j - 1) / (2 * Complex.I * (a j : ℂ)) =
      (1 - z * scatMatrix H a E 0 j j) / (1 - z) := by
    field_simp
    ring
  rw [hd] at h2
  obtain ⟨-, h3, h4, h5⟩ := h2 (div_ne_zero hden hz1)
  have hsq : ‖((Real.sqrt (masked_PortStr (a j) z / a j) : ℝ) : ℂ) /
      ((1 - z * scatMatrix H a E 0 j j) / (1 - z))‖ =
      ‖portTrans z / (1 - z * scatMatrix H a E 0 j j)‖ := by
    rw [norm_div, norm_div, norm_div, portTrans, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h6 : masked_PortStr (a j) z / a j = (1 - Complex.normSq z) / ‖1 - z‖ ^ 2 := by
      unfold masked_PortStr
      rw [Complex.normSq_eq_norm_sq (1 - z)]
      field_simp
    have h7 : ‖1 - z‖ ≠ 0 := norm_ne_zero_iff.2 hz1
    rw [h6, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    field_simp
  by_cases hu : u = j
  · have hv : v ≠ j := fun h => huv ⟨hu, h⟩
    subst hu
    have hR : redheffer (scatMatrix H a E 0) u z u v =
        portTrans z / (1 - z * scatMatrix H a E 0 u u) * scatMatrix H a E 0 u v := by
      unfold redheffer
      rw [ite_eq_left rfl, ite_eq_right hv]
      ring
    rw [h5 v hv, hR, norm_mul, norm_mul, hsq]
  · by_cases hv : v = j
    · subst hv
      have hR : redheffer (scatMatrix H a E 0) v z u v =
          portTrans z / (1 - z * scatMatrix H a E 0 v v) * scatMatrix H a E 0 u v := by
        unfold redheffer
        rw [ite_eq_right hu, ite_eq_left rfl]
        ring
      rw [h4 u hu, hR, norm_mul, norm_mul, hsq]
    · rw [h3 u v hu hv, redheffer_offLabel _ _ _ hu hv]
      have hk : Complex.I * -(2 * Complex.I * (a j : ℂ) * z / (1 - z)) /
          (2 * (a j : ℂ) * ((1 - z * scatMatrix H a E 0 j j) / (1 - z))) =
          closeGamma (scatMatrix H a E 0 j j) z := by
        unfold closeGamma
        rw [mul_comm (scatMatrix H a E 0 j j) z]
        generalize 1 - z * scatMatrix H a E 0 j j = q at hden ⊢
        field_simp
        linear_combination (-z) * Complex.I_sq
      rw [hk]

/-- The data energy of an indicator. -/
theorem masked_dataEnergy_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ}
    (hsym : Sᵀ = S) (Y : Finset ι) : dataEnergy S (fun u => if u ∈ Y then 1 else 0) =
      2 * ∑ u ∈ Y, ∑ v ∈ Yᶜ, ‖S u v‖ ^ 2 := by
  have hs : ∀ u v, ‖S u v‖ = ‖S v u‖ := fun u v => by rw [← Matrix.transpose_apply S u v, hsym]
  unfold dataEnergy
  have h1 : ∀ u v, ‖S u v‖ ^ 2 * ((if u ∈ Y then (1 : ℝ) else 0) - if v ∈ Y then 1 else 0) ^ 2 =
      (if u ∈ Y then if v ∈ Yᶜ then ‖S u v‖ ^ 2 else 0 else 0) +
        (if v ∈ Y then if u ∈ Yᶜ then ‖S v u‖ ^ 2 else 0 else 0) := fun u v => by
    rw [hs v u]
    by_cases hu : u ∈ Y <;> by_cases hv : v ∈ Y <;> simp [hu, hv]
  have h2 : ∑ u, ∑ v, (if u ∈ Y then if v ∈ Yᶜ then ‖S u v‖ ^ 2 else 0 else 0) =
      ∑ u ∈ Y, ∑ v ∈ Yᶜ, ‖S u v‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Y)]
    have h3 : ∑ u ∈ Finset.univ.filter (fun u => ¬ u ∈ Y),
        ∑ v, (if u ∈ Y then if v ∈ Yᶜ then ‖S u v‖ ^ 2 else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => by simp [(Finset.mem_filter.1 hu).2]
    rw [h3, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [hu, ite_true]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [h1, Finset.sum_add_distrib]
  have h3 : ∑ u, ∑ v, (if v ∈ Y then if u ∈ Yᶜ then ‖S v u‖ ^ 2 else 0 else 0) =
      ∑ u ∈ Y, ∑ v ∈ Yᶜ, ‖S u v‖ ^ 2 := by rw [Finset.sum_comm]; exact h2
  rw [h2, h3]
  ring

/-- The transmission at the probe under the feedback `z` (§59.1). -/
theorem masked_port_trans {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (j : Site N) (haj : 0 < a j) {z : ℂ} (hz : ‖z‖ < 1) :
    dataEnergy (scatMatrix (H + Matrix.diagonal (Pi.single j (masked_PortShift (a j) z)))
      (Function.update a j (masked_PortStr (a j) z)) E 0) (fun u => if u ∈ ({j} : Finset (Site N))
        then 1 else 0) = 2 * transFun z (scatMatrix H a E 0 j j) := by
  have hH' : (H + Matrix.diagonal (Pi.single j (masked_PortShift (a j) z)))ᵀ =
      H + Matrix.diagonal (Pi.single j (masked_PortShift (a j) z)) := by
    rw [Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  obtain ⟨hU, hsym⟩ := masked_scat_unitary hH ha E
  rw [masked_dataEnergy_indicator (scatMatrix_transpose hH' _ _ _),
    ← one_sub_normSq_redheffer_self hU j hz, Finset.sum_singleton]
  have hrow := masked_row_sum (redheffer_mem_unitaryGroup hU j hz) j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hrow
  have h1 : ∑ v ∈ ({j} : Finset (Site N))ᶜ,
      ‖scatMatrix (H + Matrix.diagonal (Pi.single j (masked_PortShift (a j) z)))
        (Function.update a j (masked_PortStr (a j) z)) E 0 j v‖ ^ 2 =
      ∑ v ∈ Finset.univ.erase j, ‖redheffer (scatMatrix H a E 0) j z j v‖ ^ 2 := by
    refine Finset.sum_congr (by ext; simp) fun v hv => ?_
    rw [masked_port hH ha E j haj hz j v fun h => (Finset.mem_erase.1 hv).1 h.2]
  rw [h1, Complex.normSq_eq_norm_sq]
  linarith

/-- The insertion of a probe changes the data energy by its aperture (§59.1.1). -/
theorem masked_insert {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (p : Site N) (hap : 0 < a p)
    (hinv : IsUnit (scatArg H (Function.update a p 0) E 0).det) (x : Site N → ℝ)
    (hx : ∀ u v, |x u - x v| ≤ 1) :
    dataEnergy (scatMatrix H a E 0) x ≤ 2 * dataEnergy (scatMatrix H (Function.update a p 0) E 0) x
      +
      10 * scatAlpha (scatMatrix H a E 0) p := by
  have hz : H + Matrix.diagonal (Pi.single p (0 : ℝ)) = H := by simp
  have hinv' : IsUnit (scatArg H a E 0).det := by
    by_contra h
    have := masked_singular_change hH ha E (Function.update a p 0) (Pi.single p 0) (fun u hu => by
      have : u ≠ p := fun h => hap.ne' (h ▸ hu)
      simp [this, hu]) h
    rw [hz] at this
    exact this hinv
  obtain ⟨hU, hsym⟩ := masked_scat_unitary hH ha E
  have hac' : (a p : ℂ) ≠ 0 := by exact_mod_cast hap.ne'
  have hI := Complex.I_ne_zero
  obtain ⟨h1, h2⟩ := masked_rank_one H a E p hap hinv' 0 0 le_rfl (Complex.I * (a p : ℂ))
    ((1 + scatMatrix H a E 0 p p) / 2) (by push_cast; ring) (by field_simp; ring)
  rw [hz] at h1 h2
  have hd : (1 + scatMatrix H a E 0 p p) / 2 ≠ 0 := fun h => h1 h hinv
  obtain ⟨-, h3, -, -⟩ := h2 hd
  have hα := scatAlpha_eq hU p
  set S := scatMatrix H a E 0 with hS
  set T := scatMatrix H (Function.update a p 0) E 0 with hT
  set r := S p p with hr
  have hr0 : 1 + r ≠ 0 := fun h => hd (by rw [h, zero_div])
  set e : Site N → ℝ := fun u => if u = p then 0 else ‖S u p‖ ^ 2 with he
  have he0 : ∀ u, 0 ≤ e u := fun u => by simp only [he]; split_ifs <;> positivity
  have hs : ∀ u v, ‖S u v‖ = ‖S v u‖ := fun u v => by rw [← Matrix.transpose_apply S u v, hsym]
  have hB : ∑ u, e u = 1 - ‖r‖ ^ 2 := by
    have hrow := masked_row_sum hU p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hrow
    have : ∑ u, e u = ∑ v ∈ Finset.univ.erase p, ‖S p v‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have h0 : e p = 0 := by simp [he]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [he, (Finset.mem_erase.1 hu).1, ite_false]
      rw [hs]
    rw [this]; linarith
  have hq : 0 < ‖1 + r‖ := norm_pos_iff.2 hr0
  have hentry : ∀ u v, ‖S u v‖ ^ 2 * (x u - x v) ^ 2 ≤ 2 * (‖T u v‖ ^ 2 * (x u - x v) ^ 2) +
      2 / ‖1 + r‖ ^ 2 * (e u * e v) + ((if u = p then e v else 0) + if v = p then e u else 0) := by
    intro u v
    have hx1 : (x u - x v) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hx u v)
    have hx0 := sq_nonneg (x u - x v)
    have hT0 : 0 ≤ ‖T u v‖ ^ 2 * (x u - x v) ^ 2 := by positivity
    have hE0 : 0 ≤ 2 / ‖1 + r‖ ^ 2 * (e u * e v) := by
      have := he0 u; have := he0 v; positivity
    by_cases hu : u = p
    · by_cases hv : v = p
      · rw [hu, hv]; rw [hu, hv] at hT0 hE0
        simp only [sub_self, ite_true]
        have := he0 p
        linarith
      · have : ‖S u v‖ ^ 2 = e v := by simp only [he, hv, ite_false]; rw [hu, hs]
        rw [this]
        simp only [hu, ite_true, hv, ite_false] at *
        have := he0 v
        nlinarith
    · by_cases hv : v = p
      · have : ‖S u v‖ ^ 2 = e u := by simp only [he, hu, ite_false]; rw [hv]
        rw [this]
        simp only [hu, ite_false, hv, ite_true] at *
        have := he0 u
        nlinarith
      · simp only [hu, hv, ite_false, add_zero]
        have hk : S u v = T u v + S u p * S p v / (1 + r) := by
          rw [h3 u v hu hv]
          field_simp
          linear_combination (-(S u p * S p v)) * Complex.I_sq
        have hn : ‖S u v‖ ^ 2 ≤ 2 * ‖T u v‖ ^ 2 + 2 * (e u * e v / ‖1 + r‖ ^ 2) := by
          have h4 : ‖S u v‖ ≤ ‖T u v‖ + ‖S u p‖ * ‖S v p‖ / ‖1 + r‖ := by
            nth_rw 1 [hk]
            refine (norm_add_le _ _).trans ?_
            rw [norm_div, norm_mul, hs p v]
          have h5 : e u * e v / ‖1 + r‖ ^ 2 = (‖S u p‖ * ‖S v p‖ / ‖1 + r‖) ^ 2 := by
            simp only [he, hu, hv, ite_false]; ring
          rw [h5]
          nlinarith [norm_nonneg (S u v), sq_nonneg (‖T u v‖ - ‖S u p‖ * ‖S v p‖ / ‖1 + r‖)]
        have h6 : 0 ≤ e u * e v / ‖1 + r‖ ^ 2 := by
          have := he0 u; have := he0 v; positivity
        calc _ ≤ (2 * ‖T u v‖ ^ 2 + 2 * (e u * e v / ‖1 + r‖ ^ 2)) * (x u - x v) ^ 2 :=
              mul_le_mul_of_nonneg_right hn hx0
          _ ≤ 2 * (‖T u v‖ ^ 2 * (x u - x v) ^ 2) + 2 * (e u * e v / ‖1 + r‖ ^ 2) := by
              nlinarith
          _ = _ := by ring
  have hsum : dataEnergy S x ≤ 2 * dataEnergy T x + 2 / ‖1 + r‖ ^ 2 * (∑ u, e u) ^ 2 +
      2 * ∑ u, e u := by
    have h7 : dataEnergy S x ≤ ∑ u, ∑ v, (2 * (‖T u v‖ ^ 2 * (x u - x v) ^ 2) +
        2 / ‖1 + r‖ ^ 2 * (e u * e v) + ((if u = p then e v else 0) + if v = p then e u else 0)) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry u v
    refine h7.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    have h8 : ∑ u, ∑ v, 2 * (‖T u v‖ ^ 2 * (x u - x v) ^ 2) = 2 * dataEnergy T x := by
      unfold dataEnergy; simp only [Finset.mul_sum]
    have h9 : ∑ u, ∑ v, 2 / ‖1 + r‖ ^ 2 * (e u * e v) = 2 / ‖1 + r‖ ^ 2 * (∑ u, e u) ^ 2 := by
      rw [sq (∑ u, e u), Finset.sum_mul_sum]; simp only [Finset.mul_sum]
    have h10 : ∑ u, ∑ v, (if u = p then e v else 0) = ∑ u, e u := by
      rw [Finset.sum_comm]; simp
    have h11 : ∑ u, ∑ v, (if v = p then e u else 0) = ∑ u, e u := by simp
    rw [h8, h9, h10, h11]; ring
  rw [hB] at hsum
  rw [hα]
  have hre : ((S - 1) p p).re = r.re - 1 := by simp [Matrix.sub_apply, hr]
  rw [hre]
  have hm : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hm1 : ‖1 + r‖ ^ 2 = (1 + r.re) ^ 2 + r.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hle : ‖r‖ ^ 2 ≤ 1 := by
    have : 0 ≤ ∑ u, e u := Finset.sum_nonneg fun u _ => he0 u
    linarith
  have hB1 : 1 - ‖r‖ ^ 2 ≤ 2 * (1 - r.re) := by nlinarith [sq_nonneg (1 - r.re), sq_nonneg r.im]
  have ht1 : r.re ≤ 1 := by nlinarith [sq_nonneg r.im, sq_nonneg (r.re - 1)]
  have ht2 : -1 ≤ r.re := by nlinarith [sq_nonneg r.im, sq_nonneg (r.re + 1)]
  have hB2 : 2 / ‖1 + r‖ ^ 2 * (1 - ‖r‖ ^ 2) ^ 2 ≤ 16 * (1 - r.re) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h12 : 1 - ‖r‖ ^ 2 ≤ (1 - r.re) * (1 + r.re) := by rw [hm]; nlinarith [sq_nonneg r.im]
    have h13 : (1 - ‖r‖ ^ 2) ^ 2 ≤ ((1 - r.re) * (1 + r.re)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h12 2
    have h14 : (1 + r.re) ^ 2 ≤ ‖1 + r‖ ^ 2 := by rw [hm1]; nlinarith [sq_nonneg r.im]
    have h15 : 0 ≤ 1 - r.re := by linarith
    calc 2 * (1 - ‖r‖ ^ 2) ^ 2 ≤ 2 * ((1 - r.re) * (1 + r.re)) ^ 2 := by linarith
      _ = (1 - r.re) * (2 * (1 - r.re)) * (1 + r.re) ^ 2 := by ring
      _ ≤ (1 - r.re) * 16 * ‖1 + r‖ ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h15) h14 (sq_nonneg _)
            (by positivity)
      _ = _ := by ring
  linarith

end Port

/-! ### Independent closures and rate-one clocks -/

/-- The mean of `g` over the random subset of `A` that contains each `a` independently with
probability `p a`. -/
def masked_Bern {Λ : Type*} [DecidableEq Λ] (A : Finset Λ) (p : Λ → ℝ) (g : Finset Λ → ℝ) : ℝ :=
  ∑ P ∈ A.powerset, (∏ a ∈ A, if a ∈ P then p a else 1 - p a) * g P

section Bern

variable {Λ : Type*} [DecidableEq Λ]

private theorem masked_bern_empty (p : Λ → ℝ) (g : Finset Λ → ℝ) : masked_Bern ∅ p g = g ∅ := by
  simp [masked_Bern]

/-- One more label. -/
private theorem masked_bern_insert {A : Finset Λ} {a : Λ} (ha : a ∉ A) (p : Λ → ℝ)
    (g : Finset Λ → ℝ) :
    masked_Bern (insert a A) p g =
      p a * masked_Bern A p (fun P => g (insert a P)) + (1 - p a) * masked_Bern A p g := by
  unfold masked_Bern
  rw [Finset.sum_powerset_insert ha, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finset.prod_insert ha, ite_eq_left (Finset.mem_insert_self a P), mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun x hx => ?_
    have : x ≠ a := fun h => ha (h ▸ hx)
    simp [this]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have : a ∉ P := fun h => ha (Finset.mem_powerset.1 hP h)
    rw [Finset.prod_insert ha, ite_eq_right this, mul_assoc]

theorem masked_bern_add (A : Finset Λ) (p : Λ → ℝ) (g g' : Finset Λ → ℝ) :
    masked_Bern A p (fun P => g P + g' P) = masked_Bern A p g + masked_Bern A p g' := by
  simp only [masked_Bern, mul_add, Finset.sum_add_distrib]

theorem masked_bern_mul (A : Finset Λ) (p : Λ → ℝ) (c : ℝ) (g : Finset Λ → ℝ) :
    masked_Bern A p (fun P => c * g P) = c * masked_Bern A p g := by
  simp only [masked_Bern, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem masked_bern_const (A : Finset Λ) (p : Λ → ℝ) (c : ℝ) :
    masked_Bern A p (fun _ => c) = c := by
  induction A using Finset.induction_on with
  | empty => exact masked_bern_empty _ _
  | insert a A ha ih => rw [masked_bern_insert ha, ih]; ring

theorem masked_bern_mono {A : Finset Λ} {p : Λ → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    {g g' : Finset Λ → ℝ} (h : ∀ P ⊆ A, g P ≤ g' P) : masked_Bern A p g ≤ masked_Bern A p g' :=
  Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (h P (Finset.mem_powerset.1 hP))
    (Finset.prod_nonneg fun a _ => by split_ifs <;> [exact (hp a).1; linarith [(hp a).2]])

/-- The mean number of the labels that are not chosen. -/
private theorem masked_bern_card (A : Finset Λ) (x : ℝ) :
    masked_Bern A (fun _ => 1 - x) (fun P => ((A \ P).card : ℝ)) = A.card * x := by
  have key : ∀ (B : Finset Λ), Disjoint A B → masked_Bern A (fun _ => 1 - x)
      (fun P => (((A ∪ B) \ P).card : ℝ)) = A.card * x + B.card := by
    induction A using Finset.induction_on with
    | empty => intro B _; rw [masked_bern_empty]; simp
    | insert a A ha ih =>
      intro B hB
      rw [Finset.disjoint_insert_left] at hB
      rw [masked_bern_insert ha]
      have h1 : masked_Bern A (fun _ => 1 - x) (fun P => (((insert a A ∪ B) \ insert a P).card : ℝ))
          =
          A.card * x + B.card := by
        rw [← ih B hB.2]
        unfold masked_Bern
        refine Finset.sum_congr rfl fun P hP => ?_
        have hset : (insert a A ∪ B) \ insert a P = (A ∪ B) \ P := ?_
        · dsimp only; rw [hset]
        ext y
        have haP : a ∉ P := fun h => ha (Finset.mem_powerset.1 hP h)
        have haB := hB.1
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
        by_cases hy : y = a
        · subst hy; simp [ha, haB]
        · simp [hy]
      have h2 : masked_Bern A (fun _ => 1 - x) (fun P => (((insert a A ∪ B) \ P).card : ℝ)) =
          A.card * x + (B.card + 1) := by
        have := ih (insert a B) (by
          rw [Finset.disjoint_insert_right]; exact ⟨ha, hB.2⟩)
        rw [Finset.card_insert_of_notMem hB.1] at this
        push_cast at this
        rw [← this]
        have hset : insert a A ∪ B = A ∪ insert a B := by
          ext y
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        rw [hset]
      rw [h1, h2, Finset.card_insert_of_notMem ha]
      push_cast
      ring
  have := key ∅ (Finset.disjoint_empty_right _)
  simpa using this

/-- The derivative in time: each label that is not yet chosen is chosen at rate one. -/
private theorem masked_bern_deriv (A : Finset Λ) (g : Finset Λ → ℝ) (s : ℝ) :
    HasDerivAt (fun s => masked_Bern A (fun _ => 1 - Real.exp (-s)) g)
      (masked_Bern A (fun _ => 1 - Real.exp (-s)) fun P =>
        ∑ a ∈ A \ P, (g (insert a P) - g P)) s := by
  induction A using Finset.induction_on generalizing g with
  | empty => simp only [masked_bern_empty]; simpa using hasDerivAt_const s (g ∅)
  | insert a A ha ih =>
    simp only [masked_bern_insert ha]
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have h1 := ((he.const_sub 1).mul (ih fun P => g (insert a P))).add
      (((he.const_sub 1).const_sub 1).mul (ih g))
    refine h1.congr_deriv ?_
    have e1 : masked_Bern A (fun _ => 1 - Real.exp (-s)) (fun P =>
        ∑ x ∈ insert a A \ insert a P, (g (insert x (insert a P)) - g (insert a P))) =
        masked_Bern A (fun _ => 1 - Real.exp (-s)) fun P =>
          ∑ x ∈ A \ P, (g (insert a (insert x P)) - g (insert a P)) := by
      unfold masked_Bern
      refine Finset.sum_congr rfl fun P hP => ?_
      have haP : a ∉ P := fun h => ha (Finset.mem_powerset.1 hP h)
      have : insert a A \ insert a P = A \ P := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hy : y = a
        · subst hy; simp [ha]
        · simp [hy]
      dsimp only
      rw [this]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.insert_comm]
    have e2 : masked_Bern A (fun _ => 1 - Real.exp (-s)) (fun P =>
        ∑ x ∈ insert a A \ P, (g (insert x P) - g P)) =
        masked_Bern A (fun _ => 1 - Real.exp (-s)) (fun P => g (insert a P)) -
          masked_Bern A (fun _ => 1 - Real.exp (-s)) g +
        masked_Bern A (fun _ => 1 - Real.exp (-s)) fun P => ∑ x ∈ A \ P, (g (insert x P) - g P) :=
          by
      unfold masked_Bern
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P hP => ?_
      have haP : a ∉ P := fun h => ha (Finset.mem_powerset.1 hP h)
      dsimp only
      rw [Finset.insert_sdiff_of_notMem _ haP, Finset.sum_insert (by simp [ha])]
      ring
    rw [e1, e2]
    ring

theorem masked_exp_mem {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 1 - Real.exp (-s) ∧ 1 - Real.exp (-s) ≤ 1 := by
  have h1 := Real.exp_pos (-s)
  have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor <;> linarith

private theorem masked_bern_zero (A : Finset Λ) (g : Finset Λ → ℝ) :
    masked_Bern A (fun _ => 1 - Real.exp (-(0 : ℝ))) g = g ∅ := by
  induction A using Finset.induction_on generalizing g with
  | empty => exact masked_bern_empty _ _
  | insert a A ha ih => rw [masked_bern_insert ha, ih, ih]; simp

/-- Integration in time of a bound on the rate. -/
private theorem masked_bern_ftc (A : Finset Λ) (g : Finset Λ → ℝ) {S : ℝ} (hS : 0 ≤ S) (k : ℝ → ℝ)
    (hk : IntervalIntegrable k volume 0 S)
    (h : ∀ s ∈ Set.Icc 0 S, masked_Bern A (fun _ => 1 - Real.exp (-s))
      (fun P => ∑ a ∈ A \ P, (g (insert a P) - g P)) ≤ k s) :
    masked_Bern A (fun _ => 1 - Real.exp (-S)) g ≤ g ∅ + ∫ s in (0 : ℝ)..S, k s := by
  have hc : Continuous fun s => masked_Bern A (fun _ => 1 - Real.exp (-s))
      (fun P => ∑ a ∈ A \ P, (g (insert a P) - g P)) :=
    continuous_iff_continuousAt.2 fun s => (masked_bern_deriv A _ s).continuousAt
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => masked_bern_deriv A g s) (hc.intervalIntegrable 0 S)
  rw [masked_bern_zero] at h1
  have h2 := intervalIntegral.integral_mono_on hS (hc.intervalIntegrable 0 S) hk h
  linarith

/-- Growth at a bounded relative rate. -/
private theorem masked_bern_gronwall (A : Finset Λ) (g : Finset Λ → ℝ) {S κ e : ℝ} (hS : 0 ≤ S)
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (hg : ∀ P ⊆ A, 0 ≤ g P)
    (h : ∀ P ⊆ A, ∑ a ∈ A \ P, (g (insert a P) - g P) ≤ κ * g P + e) :
    ∀ s ∈ Set.Icc 0 S, masked_Bern A (fun _ => 1 - Real.exp (-s)) g ≤
      Real.exp (κ * S) * (g ∅ + S * e) := by
  intro s hs
  set φ := fun s => masked_Bern A (fun _ => 1 - Real.exp (-s)) g with hφ
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-(κ * x)) * φ x - x * e)
      (Real.exp (-(κ * x)) * (-κ) * φ x + Real.exp (-(κ * x)) *
        masked_Bern A (fun _ => 1 - Real.exp (-x)) (fun P => ∑ a ∈ A \ P, (g (insert a P) - g P)) -
          e) x := fun x => by
    have h1 : HasDerivAt (fun x => Real.exp (-(κ * x))) (Real.exp (-(κ * x)) * (-κ)) x := by
      have := ((hasDerivAt_id x).const_mul κ).neg.exp
      simpa using this
    have h2 := (h1.mul (masked_bern_deriv A g x)).sub ((hasDerivAt_id x).mul_const e)
    rw [one_mul] at h2
    exact h2
  have hanti : AntitoneOn (fun x => Real.exp (-(κ * x)) * φ x - x * e) (Set.Icc 0 S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 S)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have h3 : masked_Bern A (fun _ => 1 - Real.exp (-x))
        (fun P => ∑ a ∈ A \ P, (g (insert a P) - g P)) ≤ κ * φ x + e := by
      have h4 := masked_bern_mono (fun _ => masked_exp_mem hx.1.le) h
      rw [masked_bern_add, masked_bern_mul, masked_bern_const] at h4
      exact h4
    have h5 : Real.exp (-(κ * x)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ hx.1.le))
    have h6 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(κ * x))).le
    nlinarith
  have h7 := hanti ⟨le_rfl, hS⟩ hs hs.1
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, zero_mul, sub_zero] at h7
  have h8 : φ 0 = g ∅ := masked_bern_zero A g
  rw [h8] at h7
  have h9 : 0 ≤ φ s := by
    have := masked_bern_mono (fun _ => masked_exp_mem hs.1) hg
    rwa [masked_bern_const] at this
  have h0 : 0 ≤ g ∅ := hg ∅ (Finset.empty_subset _)
  have h10 : φ s = Real.exp (κ * s) * (Real.exp (-(κ * s)) * φ s) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have h11 : Real.exp (-(κ * s)) * φ s ≤ g ∅ + S * e := by
    have := mul_le_mul_of_nonneg_right hs.2 he
    linarith
  change φ s ≤ _
  rw [h10]
  refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hκ)) h11 (by positivity)
    (Real.exp_pos _).le

/-- A choice followed by a second independent choice in `A`. -/
private theorem masked_bern_comp [Fintype Λ] (A : Finset Λ) (p r : Λ → ℝ) (g : Finset Λ → ℝ) :
    masked_Bern Finset.univ p (fun P => masked_Bern A r fun P' => g (P ∪ P')) =
      masked_Bern Finset.univ (fun a => if a ∈ A then p a + (1 - p a) * r a else p a) g := by
  have key : ∀ (B A : Finset Λ) (g : Finset Λ → ℝ), A ⊆ B →
      masked_Bern B p (fun P => masked_Bern A r fun P' => g (P ∪ P')) =
        masked_Bern B (fun a => if a ∈ A then p a + (1 - p a) * r a else p a) g := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro A g hA
      rw [Finset.subset_empty.1 hA, masked_bern_empty, masked_bern_empty, masked_bern_empty]
      simp
    | insert b B hb ih =>
      intro A g hA
      have hcongr : ∀ (A : Finset Λ), A ⊆ insert b B → ∀ g : Finset Λ → ℝ,
          masked_Bern B (fun a => if a ∈ A then p a + (1 - p a) * r a else p a) g =
          masked_Bern B (fun a => if a ∈ A.erase b then p a + (1 - p a) * r a else p a) g := by
        intro A _ g
        unfold masked_Bern
        refine Finset.sum_congr rfl fun P _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have : x ≠ b := fun h => hb (h ▸ hx)
        simp [this]
      have hAe : A.erase b ⊆ B := fun x hx => by
        have := hA (Finset.mem_of_mem_erase hx)
        exact (Finset.mem_insert.1 this).resolve_left (Finset.ne_of_mem_erase hx)
      rw [masked_bern_insert hb, masked_bern_insert hb, hcongr A hA, hcongr A hA]
      by_cases hbA : b ∈ A
      · have h1 : ∀ g : Finset Λ → ℝ, masked_Bern A r g =
            r b * masked_Bern (A.erase b) r (fun P => g (insert b P)) +
              (1 - r b) * masked_Bern (A.erase b) r g := fun g => by
          rw [← masked_bern_insert (Finset.notMem_erase b A), Finset.insert_erase hbA]
        simp only [h1, masked_bern_add, masked_bern_mul, Finset.union_insert, Finset.insert_union,
          Finset.insert_idem]
        rw [ih _ (fun P => g (insert b P)) hAe, ih _ g hAe]
        simp only [hbA, ite_true]
        ring
      · rw [Finset.erase_eq_of_notMem hbA]
        rw [Finset.erase_eq_of_notMem hbA] at hAe
        simp only [Finset.insert_union]
        rw [ih _ (fun P => g (insert b P)) hAe, ih _ g hAe]
        simp only [hbA, ite_false]
  exact key Finset.univ A g (Finset.subset_univ A)

/-- The labels whose independent rate-one clocks have rung by their times. -/
theorem masked_clock_law [Fintype Λ] (θ : Λ → ℝ) (hθ : ∀ a, 0 ≤ θ a) (g : Finset Λ → ℝ) :
    ∫ u, g (Finset.univ.filter fun a => u a ≤ θ a) ∂(Measure.pi fun _ : Λ => expMeasure 1) =
      masked_Bern Finset.univ (fun a => 1 - Real.exp (-θ a)) g := by
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hp : ∀ x : ℝ, 0 ≤ x → (expMeasure 1).real (Set.Iic x) = 1 - Real.exp (-x) := fun x hx => by
    have := cdf_expMeasure_eq (r := 1) one_pos x
    rw [cdf_eq_real] at this
    rw [this, ite_eq_left hx, one_mul]
  set φ : Finset Λ → Λ → ℝ → ℝ := fun P a x =>
    if a ∈ P then (Set.Iic (θ a)).indicator 1 x else (Set.Iic (θ a))ᶜ.indicator 1 x with hφ
  have h1 : ∀ u : Λ → ℝ, g (Finset.univ.filter fun a => u a ≤ θ a) =
      ∑ P : Finset Λ, (∏ a, φ P a (u a)) * g P := by
    intro u
    rw [Finset.sum_eq_single (Finset.univ.filter fun a => u a ≤ θ a)]
    · have : ∏ a, φ (Finset.univ.filter fun a => u a ≤ θ a) a (u a) = 1 := by
        refine Finset.prod_eq_one fun a _ => ?_
        by_cases h : u a ≤ θ a
        · simp [hφ, h]
        · simp [hφ, h, not_le.1 h]
      rw [this, one_mul]
    · intro P _ hP
      obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ P ↔ u a ≤ θ a) := by
        by_contra hcon
        push Not at hcon
        exact hP (by ext a; simp [hcon a])
      have : φ P a (u a) = 0 := by
        by_cases h : a ∈ P
        · have h2 : ¬ u a ≤ θ a := fun h' => ha ⟨fun _ => h', fun _ => h⟩
          simp [hφ, h, h2]
        · have h2 : u a ≤ θ a := by
            by_contra h'
            exact ha ⟨fun h'' => absurd h'' h, fun h'' => absurd h'' h'⟩
          simp [hφ, h, h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) this, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hφi : ∀ P a, Integrable (φ P a) (expMeasure 1) := fun P a => by
    by_cases h : a ∈ P
    · simp only [hφ, h, ite_true]
      exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    · simp only [hφ, h, ite_false]
      exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic.compl
  simp only [h1]
  rw [integral_finsetSum _ fun P _ => (Integrable.fintype_prod (fun a => hφi P a)).mul_const _]
  unfold masked_Bern
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [integral_mul_const, integral_fintype_prod_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases h : a ∈ P
  · simp only [hφ, h, ite_true]
    rw [integral_indicator_one measurableSet_Iic, hp _ (hθ a)]
  · simp only [hφ, h, ite_false]
    rw [integral_indicator_one measurableSet_Iic.compl, probReal_compl_eq_one_sub measurableSet_Iic,
      hp _ (hθ a)]

end Bern

/-! ### The state with given closed pieces -/

section Geo

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The site of the tile `c` with position `p`. -/
def masked_Site (b q m : ℕ) (c : Site m) (p : Fin (b * q) × Fin (b * q)) : Site (b * m * q) :=
  ((c.1.val * (b * q) + p.1.val : ℕ), (c.2.val * (b * q) + p.2.val : ℕ))

private theorem masked_coord_val (c : ZMod m) (p : Fin (b * q)) :
    ((c.val * (b * q) + p.val : ℕ) : ZMod (b * m * q)).val = c.val * (b * q) + p.val := by
  refine ZMod.val_natCast_of_lt ?_
  have h1 := ZMod.val_lt c
  calc c.val * (b * q) + p.val < c.val * (b * q) + b * q := Nat.add_lt_add_left p.2 _
    _ = (c.val + 1) * (b * q) := by ring
    _ ≤ m * (b * q) := Nat.mul_le_mul_right _ h1
    _ = b * m * q := by ring

theorem masked_tileOf_site (c : Site m) (p : Fin (b * q) × Fin (b * q)) :
    tileOf b q m (masked_Site b q m c p) = c := by
  have h0 : 0 < b * q := Nat.pos_of_neZero _
  have key : ∀ (c : ZMod m) (p : Fin (b * q)), (((c.val * (b * q) + p.val : ℕ) :
      ZMod (b * m * q)).val / (b * q) : ℕ) = c.val := fun c p => by
    rw [masked_coord_val, mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt p.2, add_zero]
  unfold tileOf masked_Site
  dsimp only
  rw [key, key]
  exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)

theorem masked_tilePos_site (c : Site m) (p : Fin (b * q) × Fin (b * q)) :
    tilePos b q m (masked_Site b q m c p) = p := by
  have key : ∀ (c : ZMod m) (p : Fin (b * q)), Fin.ofNat (b * q) (((c.val * (b * q) + p.val : ℕ) :
      ZMod (b * m * q)).val) = p := fun c p => by
    rw [masked_coord_val]
    apply Fin.ext
    simp [Fin.val_ofNat, Nat.add_mod, Nat.mod_eq_of_lt p.2]
  unfold tilePos masked_Site
  exact Prod.ext (key _ _) (key _ _)

theorem masked_site_tile (x : Site (b * m * q)) :
    masked_Site b q m (tileOf b q m x) (tilePos b q m x) = x := by
  have h0 : 0 < b * q := Nat.pos_of_neZero _
  have key : ∀ u : ZMod (b * m * q), ((((u.val / (b * q) : ℕ) : ZMod m).val * (b * q) +
      (Fin.ofNat (b * q) u.val).val : ℕ) : ZMod (b * m * q)) = u := fun u => by
    have hlt : u.val / (b * q) < m :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
    rw [ZMod.val_natCast_of_lt hlt, Fin.val_ofNat, Nat.div_add_mod', ZMod.natCast_zmod_val]
  exact Prod.ext (key _) (key _)

private theorem masked_site_injective (c : Site m) : Function.Injective (masked_Site b q m c) := by
  intro p p' h
  rw [← masked_tilePos_site c p, h, masked_tilePos_site]

private theorem masked_ctr_lt : b / 2 * q < b * q :=
  Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self (Nat.pos_of_neZero b) one_lt_two)
    (Nat.pos_of_neZero q)

theorem masked_centre (c : Site m) : centreSite b q m c = masked_Site b q m c (tileCtr b q)
    := by
  unfold centreSite masked_Site tileCtr
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt masked_ctr_lt]

theorem masked_centre_injective : Function.Injective (centreSite b q m) := by
  intro c c' h
  rw [masked_centre, masked_centre] at h
  rw [← masked_tileOf_site c (tileCtr b q), h, masked_tileOf_site]

theorem masked_atCentres_centre (f : Site m → ℝ) (c : Site m) :
    atCentres b q m f (centreSite b q m c) = f c := by
  unfold atCentres
  rw [masked_centre, masked_tilePos_site, masked_tileOf_site, ite_eq_left rfl]

theorem masked_atCentres_off (f : Site m → ℝ) {x : Site (b * m * q)}
    (hx : tilePos b q m x ≠ tileCtr b q) : atCentres b q m f x = 0 := by
  unfold atCentres; rw [ite_eq_right hx]

theorem masked_centre_iff (x : Site (b * m * q)) :
    tilePos b q m x = tileCtr b q ↔ x = centreSite b q m (tileOf b q m x) := by
  rw [masked_centre]
  constructor
  · intro h; rw [← h, masked_site_tile]
  · intro h; rw [h, masked_tilePos_site]

/-- Changing the value at one tile changes the function at its centre. -/
private theorem masked_atCentres_update (f f' : Site m → ℝ) (c : Site m)
    (h : ∀ c' ≠ c, f' c' = f c') :
    atCentres b q m f' = Function.update (atCentres b q m f) (centreSite b q m c) (f' c) := by
  funext x
  by_cases hx : tilePos b q m x = tileCtr b q
  · have hx' := (masked_centre_iff x).1 hx
    rw [hx', masked_atCentres_centre]
    by_cases hc : tileOf b q m x = c
    · rw [hc, Function.update_self]
    · rw [Function.update_of_ne (fun h => hc (masked_centre_injective h)), masked_atCentres_centre,
        h _ hc]
  · have : x ≠ centreSite b q m c := fun h' => hx (by
      rw [h', masked_centre, masked_tilePos_site])
    rw [Function.update_of_ne this, masked_atCentres_off _ hx, masked_atCentres_off _ hx]

end Geo

section Model

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- One tile with the shifts of its pieces. -/
abbrev masked_Red (t : Tile b q) (n : ℕ) : Type := t.Sample × (Option (Fin n) → ℝ)

/-- The law of one tile with the shifts of its pieces. -/
def masked_RedLaw (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ) (n : ℕ) :
    Measure (masked_Red t n) :=
  (t.law s ν).prod (Measure.pi fun k =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal)

/-- The strength at a centre with the closed pieces `P` and the completed contacts `R`. -/
def masked_Str (s : TileScale) (τ : ℝ) {t : Tile b q} (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) (c : Site m) : ℝ :=
  if (v c).1.1 = 1 then
    (if c ∈ R then 0 else
      s.p * (τ + copyBeta τ n * (Finset.univ.filter fun k => (c, k) ∉ P).card))
  else if (v c).1.1 = 2 then s.σ' else 0

/-- The real shift at a centre with the closed pieces `P` and the completed contacts `R`. -/
def masked_Shift {t : Tile b q} (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) (c : Site m) : ℝ :=
  if (v c).1.1 = 1 then
    (if c ∈ R then ∑ k, (v c).2 k else ∑ k, (if (c, k) ∈ P then (v c).2 (some k) else 0))
  else 0

/-- The real matrix of a state, with an additional real shift `dsp`. -/
def masked_Ham (s : TileScale) {t : Tile b q} (dsp : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) :
    Matrix (Site (b * m * q)) (Site (b * m * q)) ℝ :=
  torusHam (b * m * q) (gluePot b q m s.M (fun c => (v c).1.2.2) +
    atCentres b q m (masked_Shift R P v) + dsp)

/-- The strengths of a state, with the additional strengths `spec`. -/
def masked_Abs (s : TileScale) (τ : ℝ) {t : Tile b q} (spec : Site (b * m * q) → ℝ)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) :
    Site (b * m * q) → ℝ := atCentres b q m (masked_Str s τ R P v) + spec

/-- The scattering matrix with the closed pieces `P` and the completed contacts `R`. -/
def masked_Cst (s : TileScale) (τ : ℝ) {t : Tile b q} (spec dsp : Site (b * m * q) → ℝ)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) :
    Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  scatMatrix (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0


/-- The pieces closed by the times `θ`. -/
def masked_Set (θ : Site m → ℝ) (u : Site m × Fin n → ℝ) : Finset (Site m × Fin n) :=
  Finset.univ.filter fun a => u a ≤ θ a.1

variable {s : TileScale} {τ : ℝ} {t : Tile b q}


theorem masked_ham_symm (dsp : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) :
    (masked_Ham s dsp R P v)ᵀ = masked_Ham s dsp R P v := by
  unfold masked_Ham
  simpa [physHam] using physHam_symm (ncp := 0) (N := b * m * q) (gluePot b q m s.M
    (fun c => (v c).1.2.2) + atCentres b q m (masked_Shift R P v) + dsp) (fun _ => 0) ∅ (fun _ => 0)

theorem masked_beta_nonneg (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ n :=
  div_nonneg (by linarith) (Nat.cast_nonneg n)

private theorem masked_str_nonneg (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) (c : Site m) :
    0 ≤ masked_Str s τ R P v c := by
  have := masked_beta_nonneg (n := n) hτ1
  unfold masked_Str
  split_ifs <;> positivity

theorem masked_abs_nonneg (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {spec : Site (b * m * q) → ℝ} (hspec : ∀ x, 0 ≤ spec x)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n)
    (x : Site (b * m * q)) : 0 ≤ masked_Abs s τ spec R P v x := by
  unfold masked_Abs atCentres
  have := masked_str_nonneg (t := t) hp hσ hτ hτ1 R P v (tileOf b q m x)
  have := hspec x
  simp only [Pi.add_apply]
  split_ifs <;> linarith

theorem masked_cst_unitary (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {spec : Site (b * m * q) → ℝ} (hspec : ∀ x, 0 ≤ spec x) (dsp : Site (b * m * q) → ℝ)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) :
    masked_Cst s τ spec dsp R P v ∈ unitaryGroup (Site (b * m * q)) ℂ ∧
      (masked_Cst s τ spec dsp R P v)ᵀ = masked_Cst s τ spec dsp R P v :=
  masked_scat_unitary (masked_ham_symm dsp R P v)
    (masked_abs_nonneg hp hσ hτ hτ1 hspec R P v) s.E

/-! ### Measurability -/

private theorem masked_meas_status (c : Site m) (i : Fin 3) :
    MeasurableSet {v : Site m → masked_Red t n | (v c).1.1 = i} :=
  (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply c))) (measurableSet_singleton i)

private theorem masked_meas_shiftc (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (c : Site m)
    :
    Measurable fun v : Site m → masked_Red t n => masked_Shift R P v c := by
  unfold masked_Shift
  refine Measurable.ite (masked_meas_status c 1) ?_ measurable_const
  have h : ∀ k, Measurable fun v : Site m → masked_Red t n => (v c).2 k := fun k =>
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply c))
  split_ifs
  · exact Finset.measurable_sum _ fun k _ => h k
  · refine Finset.measurable_sum _ fun k _ => ?_
    split_ifs
    · exact h _
    · exact measurable_const

private theorem masked_meas_strc (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (c : Site m) :
    Measurable fun v : Site m → masked_Red t n => masked_Str s τ R P v c := by
  unfold masked_Str
  exact Measurable.ite (masked_meas_status c 1) measurable_const
    (Measurable.ite (masked_meas_status c 2) measurable_const measurable_const)

theorem masked_meas_atCentres {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Site m → ℝ)
    (hf : ∀ c, Measurable fun v => f v c) (x : Site (b * m * q)) :
    Measurable fun v => atCentres b q m (f v) x := by
  by_cases hx : tilePos b q m x = tileCtr b q
  · have : ∀ v, atCentres b q m (f v) x = f v (tileOf b q m x) := fun v => by
      unfold atCentres; rw [ite_eq_left hx]
    simpa only [this] using hf _
  · simp only [masked_atCentres_off _ hx]; exact measurable_const

private theorem masked_meas_ham (dsp : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) (x y : Site (b * m * q)) :
    Measurable fun v : Site m → masked_Red t n => masked_Ham s dsp R P v x y := by
  have h0 : Measurable fun v : Site m → masked_Red t n =>
      gluePot b q m s.M (fun c => (v c).1.2.2) x := by
    have h : Measurable fun v : Site m → masked_Red t n => (v (tileOf b q m x)).1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _)))
    exact ((measurable_pi_apply (tilePos b q m x)).comp h).div_const _
  have h1 : Measurable fun v : Site m → masked_Red t n =>
      (gluePot b q m s.M (fun c => (v c).1.2.2) + atCentres b q m (masked_Shift R P v) + dsp) x :=
        by
    simp only [Pi.add_apply]
    exact (h0.add (masked_meas_atCentres _ (masked_meas_shiftc R P) x)).add measurable_const
  by_cases h : x = y
  · subst h
    have : ∀ v : Site m → masked_Red t n, masked_Ham s dsp R P v x x =
        (Anderson2D.hopping (b * m * q)).map Complex.re x x +
          (gluePot b q m s.M (fun c => (v c).1.2.2) +
          atCentres b q m (masked_Shift R P v) + dsp) x := fun v => by
      unfold masked_Ham torusHam
      rw [Matrix.add_apply, Matrix.diagonal_apply_eq]
    simp only [this]
    exact measurable_const.add h1
  · have : ∀ v : Site m → masked_Red t n, masked_Ham s dsp R P v x y =
        (Anderson2D.hopping (b * m * q)).map Complex.re x y := fun v => by
      unfold masked_Ham torusHam
      rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero]
    simp only [this]
    exact measurable_const

private theorem masked_meas_abs (spec : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) (x : Site (b * m * q)) :
    Measurable fun v : Site m → masked_Red t n => masked_Abs s τ spec R P v x := by
  unfold masked_Abs
  simp only [Pi.add_apply]
  exact (masked_meas_atCentres _ (masked_meas_strc R P) x).add measurable_const

theorem masked_meas_cst (spec dsp : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) (x y : Site (b * m * q)) :
    Measurable fun v : Site m → masked_Red t n => masked_Cst s τ spec dsp R P v x y :=
  masked_meas_scat _ _ _ (masked_meas_ham dsp R P) (masked_meas_abs spec R P) x y

/-! ### Closing one piece -/

/-- Give the shift `y` to the piece `κ` of the contact `c`. -/
def masked_Put {t : Tile b q} (v : Site m → masked_Red t n) (c : Site m) (κ : Option (Fin n))
    (y : ℝ) : Site m → masked_Red t n :=
  Function.update v c ((v c).1, Function.update (v c).2 κ y)

private theorem masked_put_fst (v : Site m → masked_Red t n) (c : Site m) (κ : Option (Fin n))
    (y : ℝ)
    (c' : Site m) : (masked_Put v c κ y c').1 = (v c').1 := by
  unfold masked_Put
  by_cases h : c' = c
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem masked_put_of_ne (v : Site m → masked_Red t n) {c : Site m} (κ : Option (Fin n))
    (y : ℝ)
    {c' : Site m} (h : c' ≠ c) : masked_Put v c κ y c' = v c' := by
  unfold masked_Put
  exact Function.update_of_ne h _ _

private theorem masked_put_snd (v : Site m → masked_Red t n) (c : Site m) (κ : Option (Fin n))
    (y : ℝ) :
    (masked_Put v c κ y c).2 = Function.update (v c).2 κ y := by
  unfold masked_Put; rw [Function.update_self]

/-- The state only depends on the status, the fields, and the shifts and strengths at the
centres. -/
private theorem masked_ham_congr (dsp : Site (b * m * q) → ℝ) {R R' : Finset (Site m)}
    {P P' : Finset (Site m × Fin n)} {v v' : Site m → masked_Red t n}
    (h1 : ∀ c, (v c).1.2.2 = (v' c).1.2.2) (h2 : ∀ c, masked_Shift R P v c = masked_Shift R' P' v'
      c)
      :
    masked_Ham s dsp R P v = masked_Ham s dsp R' P' v' := by
  unfold masked_Ham
  rw [funext h2, show (fun c => (v c).1.2.2) = fun c => (v' c).1.2.2 from funext h1]

private theorem masked_abs_congr (spec : Site (b * m * q) → ℝ) {R R' : Finset (Site m)}
    {P P' : Finset (Site m × Fin n)} {v v' : Site m → masked_Red t n}
    (h2 : ∀ c, masked_Str s τ R P v c = masked_Str s τ R' P' v' c) :
    masked_Abs s τ spec R P v = masked_Abs s τ spec R' P' v' := by
  unfold masked_Abs
  rw [funext h2]

/-- The change of a state at one centre. -/
private theorem masked_cst_change (spec dsp : Site (b * m * q) → ℝ) {R R' : Finset (Site m)}
    {P P' : Finset (Site m × Fin n)} {v v' : Site m → masked_Red t n} (c : Site m) (y g : ℝ)
    (h0 : ∀ c', (v' c').1 = (v c').1)
    (h1 : ∀ c' ≠ c, masked_Shift R' P' v' c' = masked_Shift R P v c')
    (h2 : ∀ c' ≠ c, masked_Str s τ R' P' v' c' = masked_Str s τ R P v c')
    (h3 : masked_Shift R' P' v' c = masked_Shift R P v c + y)
    (h4 : masked_Str s τ R' P' v' c = masked_Str s τ R P v c - g) :
    masked_Cst s τ spec dsp R' P' v' =
      scatMatrix (masked_Ham s dsp R P v + Matrix.diagonal (Pi.single (centreSite b q m c) y))
        (Function.update (masked_Abs s τ spec R P v) (centreSite b q m c)
          (masked_Abs s τ spec R P v (centreSite b q m c) - g)) s.E 0 := by
  unfold masked_Cst
  congr 1
  · have hd : gluePot b q m s.M (fun c => (v' c).1.2.2) + atCentres b q m (masked_Shift R' P' v') +
        dsp = fun x => (gluePot b q m s.M (fun c => (v c).1.2.2) +
          atCentres b q m (masked_Shift R P v) + dsp) x +
            (Pi.single (centreSite b q m c) y : Site (b * m * q) → ℝ) x := by
      rw [show (fun c => (v' c).1.2.2) = fun c => (v c).1.2.2 from funext fun c => by rw [h0],
        masked_atCentres_update _ _ c h1, h3]
      funext x
      simp only [Pi.add_apply]
      by_cases hx : x = centreSite b q m c
      · subst hx; rw [Function.update_self, Pi.single_eq_same, masked_atCentres_centre]; ring
      · rw [Function.update_of_ne hx, Pi.single_eq_of_ne hx]; ring
    unfold masked_Ham torusHam
    rw [hd, ← Matrix.diagonal_add]
    exact (add_assoc _ _ _).symm
  · unfold masked_Abs
    rw [masked_atCentres_update _ _ c h2, h4]
    funext x
    simp only [Pi.add_apply]
    by_cases hx : x = centreSite b q m c
    · subst hx; rw [Function.update_self, Function.update_self, masked_atCentres_centre]; ring
    · rw [Function.update_of_ne hx, Function.update_of_ne hx, Pi.add_apply]

/-- The state after one ordinary piece of a marked contact has been closed with the shift `y`. -/
private theorem masked_cst_ordinary (spec dsp : Site (b * m * q) → ℝ) {R : Finset (Site m)}
    {P : Finset (Site m × Fin n)} (v : Site m → masked_Red t n) {c : Site m} {k : Fin n}
    (hc : c ∉ R) (hk : (c, k) ∉ P) (h1 : (v c).1.1 = 1) (y : ℝ) :
    masked_Cst s τ spec dsp R (insert (c, k) P) (masked_Put v c (some k) y) =
      scatMatrix (masked_Ham s dsp R P v + Matrix.diagonal (Pi.single (centreSite b q m c) y))
        (Function.update (masked_Abs s τ spec R P v) (centreSite b q m c)
          (masked_Abs s τ spec R P v (centreSite b q m c) - s.p * copyBeta τ n)) s.E 0 := by
  refine masked_cst_change spec dsp c y _ (masked_put_fst v c _ y) (fun c' hc' => ?_)
    (fun c' hc' => ?_) ?_ ?_
  · unfold masked_Shift
    simp [masked_put_of_ne v _ y hc', hc']
  · unfold masked_Str
    simp [masked_put_of_ne v _ y hc', hc']
  · unfold masked_Shift
    rw [masked_put_fst, masked_put_snd, ite_eq_left h1, ite_eq_left h1, ite_eq_right hc,
      ite_eq_right hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right hk, Function.update_self]
    rw [zero_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hne := (Finset.mem_erase.1 hk').1
    rw [Function.update_of_ne (by simpa using hne)]
    simp [hne]
  · unfold masked_Str
    rw [masked_put_fst, ite_eq_left h1, ite_eq_left h1, ite_eq_right hc, ite_eq_right hc]
    have : (Finset.univ.filter fun k' => (c, k') ∉ P) =
        insert k (Finset.univ.filter fun k' => (c, k') ∉ insert (c, k) P) := by
      ext k'
      by_cases h : k' = k
      · subst h; simp [hk]
      · simp [h]
    rw [this, Finset.card_insert_of_notMem (by simp)]
    push_cast
    ring

/-- The state after the residual piece of a marked contact with no other piece has been closed with
the shift `y`. -/
private theorem masked_cst_residual (spec dsp : Site (b * m * q) → ℝ) {R : Finset (Site m)}
    {P : Finset (Site m × Fin n)} (v : Site m → masked_Red t n) {c : Site m}
    (hc : c ∉ R) (hk : ∀ k, (c, k) ∈ P) (h1 : (v c).1.1 = 1) (y : ℝ) :
    masked_Cst s τ spec dsp (insert c R) P (masked_Put v c none y) =
      scatMatrix (masked_Ham s dsp R P v + Matrix.diagonal (Pi.single (centreSite b q m c) y))
        (Function.update (masked_Abs s τ spec R P v) (centreSite b q m c)
          (masked_Abs s τ spec R P v (centreSite b q m c) - s.p * τ)) s.E 0 := by
  refine masked_cst_change spec dsp c y _ (masked_put_fst v c _ y) (fun c' hc' => ?_)
    (fun c' hc' => ?_) ?_ ?_
  · unfold masked_Shift
    simp [masked_put_of_ne v _ y hc', hc']
  · unfold masked_Str
    simp [masked_put_of_ne v _ y hc', hc']
  · unfold masked_Shift
    rw [masked_put_fst, masked_put_snd, ite_eq_left h1, ite_eq_left h1, ite_eq_right hc,
      ite_eq_left (Finset.mem_insert_self _ _), Fintype.sum_option, Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Function.update_of_ne (by simp), ite_eq_left (hk k')]
  · unfold masked_Str
    rw [masked_put_fst, ite_eq_left h1, ite_eq_left h1, ite_eq_right hc,
      ite_eq_left (Finset.mem_insert_self _ _)]
    have : (Finset.univ.filter fun k' => (c, k') ∉ P) = ∅ := by
      ext k'; simp [hk k']
    rw [this]
    simp

/-- A state does not see the shifts of its open pieces. -/
theorem masked_cst_put (spec dsp : Site (b * m * q) → ℝ) {R : Finset (Site m)}
    {P : Finset (Site m × Fin n)} (v : Site m → masked_Red t n) {c : Site m} {κ : Option (Fin n)}
    (hc : c ∉ R) (hκ : ∀ k, κ = some k → (c, k) ∉ P) (y : ℝ) :
    masked_Cst s τ spec dsp R P (masked_Put v c κ y) = masked_Cst s τ spec dsp R P v := by
  unfold masked_Cst
  rw [masked_ham_congr dsp (R' := R) (P' := P) (v' := v) (fun c' => by rw [masked_put_fst])
      (fun c' => ?_),
    masked_abs_congr spec (R' := R) (P' := P) (v' := v) (fun c' => by
      unfold masked_Str; rw [masked_put_fst])]
  unfold masked_Shift
  rw [masked_put_fst]
  by_cases h : c' = c
  · subst h
    rw [masked_put_snd, ite_eq_right hc, ite_eq_right hc]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkP : (c', k) ∈ P
    · rw [ite_eq_left hkP, ite_eq_left hkP, Function.update_of_ne]
      intro h
      exact hκ k h.symm hkP
    · rw [ite_eq_right hkP, ite_eq_right hkP]
  · rw [masked_put_of_ne v _ y h]

/-- At a contact that is not marked nothing closes. -/
private theorem masked_cst_unmarked (spec dsp : Site (b * m * q) → ℝ) {R R' : Finset (Site m)}
    {P P' : Finset (Site m × Fin n)} {v : Site m → masked_Red t n} {c : Site m} (κ : Option (Fin n))
    (h1 : (v c).1.1 ≠ 1) (hR : ∀ c' ≠ c, (c' ∈ R' ↔ c' ∈ R))
    (hP : ∀ c' ≠ c, ∀ k, ((c', k) ∈ P' ↔ (c', k) ∈ P)) (y : ℝ) :
    masked_Cst s τ spec dsp R' P' (masked_Put v c κ y) = masked_Cst s τ spec dsp R P v := by
  unfold masked_Cst
  rw [masked_ham_congr dsp (R' := R) (P' := P) (v' := v) (fun c' => by rw [masked_put_fst])
      (fun c' => ?_),
    masked_abs_congr spec (R' := R) (P' := P) (v' := v) (fun c' => ?_)]
  · unfold masked_Str
    rw [masked_put_fst]
    by_cases h : c' = c
    · subst h; rw [ite_eq_right h1, ite_eq_right h1]
    · simp only [hR c' h, hP c' h]
  · unfold masked_Shift
    rw [masked_put_fst]
    by_cases h : c' = c
    · subst h; rw [ite_eq_right h1, ite_eq_right h1]
    · simp only [hR c' h, hP c' h, masked_put_of_ne v _ y h]

/-- The states agree when the closed pieces agree at the contacts that are not completed. -/
private theorem masked_cst_closed (spec dsp : Site (b * m * q) → ℝ) {R : Finset (Site m)}
    {P P' : Finset (Site m × Fin n)} (v : Site m → masked_Red t n)
    (hP : ∀ c ∉ R, ∀ k, ((c, k) ∈ P' ↔ (c, k) ∈ P)) :
    masked_Cst s τ spec dsp R P' v = masked_Cst s τ spec dsp R P v := by
  unfold masked_Cst
  rw [masked_ham_congr dsp (R' := R) (P' := P) (v' := v) (fun _ => rfl) (fun c' => ?_),
    masked_abs_congr spec (R' := R) (P' := P) (v' := v) (fun c' => ?_)]
  · unfold masked_Str
    by_cases h : c' ∈ R
    · simp only [h, ite_true]
    · simp only [h, hP c' h]
  · unfold masked_Shift
    by_cases h : c' ∈ R
    · simp only [h, ite_true]
    · simp only [h, hP c' h]

end Model

/-! ### Fresh shifts -/

section Laws

/-- The truncated Cauchy law is a probability law. -/
theorem masked_shift_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A b : ℝ) :
    IsProbabilityMeasure (shiftLaw χ A b.toNNReal) := by
  let e : Removal :=
    { χ := χ, Astar := A, sig := 1, E := 0, N := 1, Ω := Unit, law := 0, ham := fun _ => 0,
      str := fun _ => 0, ncp := 1, τ := 1 - b }
  have h : IsProbabilityMeasure (shiftLaw χ (A / 1) (copyBeta (1 - b) 1).toNNReal) :=
    e.shift_isProb hχ
  have h2 : copyBeta (1 - b) 1 = b := by unfold copyBeta; simp
  rwa [h2, div_one] at h

/-- A bounded measurable function is integrable. -/
theorem masked_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- A partial integral of a measurable function is measurable. -/
private theorem masked_meas_partial {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β}
    [SFinite μ] {f : α → β → ℝ} (hf : Measurable fun p : α × β => f p.1 p.2) :
    Measurable fun x => ∫ y, f x y ∂μ :=
  (hf.stronglyMeasurable.integral_prod_right').measurable

/-- A partial integral of a bounded function is bounded. -/
private theorem masked_partial_le {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {f : β → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |∫ y, f y ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  simpa using this

section Pi

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β]

private theorem masked_meas_update (c : ι) :
    Measurable fun p : (ι → β) × β => Function.update p.1 c p.2 := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = c
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

/-- Replacing one coordinate by an independent copy preserves a product law. -/
private theorem masked_resample (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)] (c : ι) :
    MeasurePreserving (fun p : (ι → β) × β => Function.update p.1 c p.2)
      ((Measure.pi μ).prod (μ c)) (Measure.pi μ) := by
  refine ⟨masked_meas_update c, (Measure.pi_eq fun B hB => ?_).symm⟩
  rw [Measure.map_apply (masked_meas_update c) (.univ_pi hB)]
  have : (fun p : (ι → β) × β => Function.update p.1 c p.2) ⁻¹' Set.univ.pi B =
      (Set.univ.pi (Function.update B c Set.univ)) ×ˢ B c := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h c⟩
      by_cases hj : j = c
      · subst hj; simp
      · have := h j
        rw [Function.update_of_ne hj] at this ⊢
        exact this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = c
      · subst hj; simpa using h2
      · have := h1 j
        rw [Function.update_of_ne hj] at this ⊢
        exact this
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
    ← Finset.mul_prod_erase _ (fun i => μ i (B i)) (Finset.mem_univ c), Function.update_self,
    measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]

/-- Replacing one coordinate by a function of it and of an independent variable, when the law of the
coordinate is kept, preserves a product law. -/
private theorem masked_resample_map {γ : Type*} [MeasurableSpace γ] (μ : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] (ρ : Measure γ) [IsProbabilityMeasure ρ] (c : ι)
    {φ : β × γ → β} (hφ : MeasurePreserving φ ((μ c).prod ρ) (μ c)) :
    MeasurePreserving (fun p : (ι → β) × γ => Function.update p.1 c (φ (p.1 c, p.2)))
      ((Measure.pi μ).prod ρ) (Measure.pi μ) := by
  have hm : Measurable fun p : (ι → β) × γ => Function.update p.1 c (φ (p.1 c, p.2)) :=
    (masked_meas_update c).comp (measurable_fst.prodMk
      (hφ.measurable.comp (((measurable_pi_apply c).comp measurable_fst).prodMk measurable_snd)))
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hu := masked_meas_update (β := β) c
  have hrs : ∀ F : (ι → β) → ℝ≥0∞, Measurable F →
      ∫⁻ v, ∫⁻ x, F (Function.update v c x) ∂μ c ∂Measure.pi μ = ∫⁻ v, F v ∂Measure.pi μ := by
    intro F hF
    rw [← (masked_resample μ c).lintegral_comp hF]
    exact (lintegral_prod _ (hF.comp hu).aemeasurable).symm
  rw [lintegral_map hf hm]
  refine (lintegral_prod _ (hf.comp hm).aemeasurable).trans ?_
  have h1 : Measurable fun v : ι → β => ∫⁻ y, f (Function.update v c (φ (v c, y))) ∂ρ :=
    (hf.comp hm).lintegral_prod_right'
  refine (hrs _ h1).symm.trans ?_
  rw [← hrs f hf]
  refine lintegral_congr fun v => ?_
  simp only [Function.update_self, Function.update_idem]
  have h2 : Measurable fun x : β => f (Function.update v c x) :=
    hf.comp (hu.comp (measurable_const.prodMk measurable_id))
  rw [← hφ.lintegral_comp h2]
  exact (lintegral_prod _ (h2.comp hφ.measurable).aemeasurable).symm

end Pi

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

/-- The scale of the shift of a piece. -/
def masked_Scale (s : TileScale) (τ : ℝ) (n : ℕ) (κ : Option (Fin n)) : ℝ :=
  κ.elim (s.p * τ) fun _ => s.p * copyBeta τ n

theorem masked_red_prob (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν)) :
    IsProbabilityMeasure (masked_RedLaw χ s A τ t ν n) := by
  have := fun b => masked_shift_prob hχ A b
  unfold masked_RedLaw
  infer_instance

private theorem masked_meas_put (c : Site m) (κ : Option (Fin n)) :
    Measurable fun p : (Site m → masked_Red t n) × ℝ => masked_Put p.1 c κ p.2 := by
  unfold masked_Put
  refine (masked_meas_update c).comp (measurable_fst.prodMk ?_)
  have h : Measurable fun p : (Site m → masked_Red t n) × ℝ => p.1 c :=
    (measurable_pi_apply c).comp measurable_fst
  exact (measurable_fst.comp h).prodMk
    ((masked_meas_update κ).comp ((measurable_snd.comp h).prodMk measurable_snd))

/-- A fresh shift for one piece preserves the law of the tiles. -/
private theorem masked_put_preserving (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (c : Site m) (κ : Option (Fin n)) :
    MeasurePreserving (fun p : (Site m → masked_Red t n) × ℝ => masked_Put p.1 c κ p.2)
      ((Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n).prod
        (shiftLaw χ A (masked_Scale s τ n κ).toNNReal))
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := fun b => masked_shift_prob hχ A b
  have := masked_red_prob (A := A) (τ := τ) (n := n) hχ hl
  have h1 := masked_resample (fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal) κ
  have h2 := (MeasurePreserving.id (t.law s ν)).prod h1
  have h3 := h2.comp (measurePreserving_prodAssoc (t.law s ν) (Measure.pi fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal)
      (shiftLaw χ A (masked_Scale s τ n κ).toNNReal))
  exact masked_resample_map (fun _ : Site m => masked_RedLaw χ s A τ t ν n) _ c h3

/-- The mean with a fresh shift for one piece. -/
private theorem masked_put_integral (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (c : Site m) (κ : Option (Fin n)) {F : (Site m → masked_Red t n) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ v, |F v| ≤ C) :
    ∫ v, F v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) =
      ∫ v, ∫ y, F (masked_Put v c κ y) ∂shiftLaw χ A (masked_Scale s τ n κ).toNNReal
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := fun b => masked_shift_prob hχ A b
  have := masked_red_prob (A := A) (τ := τ) (n := n) hχ hl
  have hp := masked_put_preserving (A := A) (τ := τ) (n := n) (m := m) hχ hl c κ
  have h1 : ∫ v, F v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) =
      ∫ p, F (masked_Put p.1 c κ p.2) ∂((Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν
        n).prod
        (shiftLaw χ A (masked_Scale s τ n κ).toNNReal)) := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, hp.map_eq]
  rw [h1]
  exact integral_prod _ (masked_integrable (hF.comp hp.measurable) fun p => hC _)

end Laws

/-! ### The standing assumptions of a pass -/

/-- The part of the data energy in the row `x`. -/
def masked_Row {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ) (f : ι → ℝ) (x : ι) : ℝ :=
  ∑ u, ‖S x u‖ ^ 2 * (f x - f u) ^ 2

section Row

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem masked_row_nonneg (S : Matrix ι ι ℂ) (f : ι → ℝ) (x : ι) : 0 ≤ masked_Row S f x :=
    by
  unfold masked_Row; positivity

private theorem masked_row_le_one {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {f : ι → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ 1) (x : ι) : masked_Row S f x ≤ 1 := by
  rw [← masked_row_sum hS x]
  refine Finset.sum_le_sum fun u _ => ?_
  have : (f x - f u) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hf x u)
  nlinarith [sq_nonneg ‖S x u‖]

private theorem masked_dataEnergy_eq_rows (S : Matrix ι ι ℂ) (f : ι → ℝ) :
    dataEnergy S f = ∑ x, masked_Row S f x := rfl

/-- Off the diagonal the scattering matrix lives on the sites with positive strength. -/
theorem masked_scat_off {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) {x y : Site N} (hxy : x ≠ y) (h : a x = 0 ∨ a y = 0) : scatMatrix H a E 0 x y = 0 := by
  rw [masked_scat_apply, Matrix.one_apply_ne hxy]
  rcases h with h | h <;> simp [h]

/-- The data energy is at most the number of the sites with positive strength. -/
private theorem masked_dataEnergy_le {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ}
    (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) {f : Site N → ℝ} (hf : ∀ x y, |f x - f y| ≤ 1)
    (X : Finset (Site N)) (hX : ∀ x ∉ X, a x = 0) :
    dataEnergy (scatMatrix H a E 0) f ≤ X.card := by
  rw [masked_dataEnergy_eq_rows, ← Finset.sum_subset (Finset.subset_univ X)]
  · refine (Finset.sum_le_card_nsmul X _ 1 fun x _ =>
      masked_row_le_one (masked_scat_unitary hH ha E).1 hf x).trans ?_
    simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h : x = u
    · subst h; simp
    · rw [masked_scat_off H a E h (Or.inl (hX x hx))]; simp

/-- The entries of the scattering matrix are measurable in the shift at one site. -/
private theorem masked_meas_shifted {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ)
    (a : Site N → ℝ)
    (E : ℝ) (c i j : Site N) :
    Measurable fun y : ℝ => scatMatrix (H + Matrix.diagonal (Pi.single c y)) a E 0 i j := by
  refine masked_meas_scat (fun y : ℝ => H + Matrix.diagonal (Pi.single c y)) (fun _ => a) E
    (fun i j => ?_) (fun x => measurable_const) i j
  have h1 : Measurable fun y : ℝ => Matrix.diagonal (Pi.single c y : Site N → ℝ) i j := by
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      by_cases hc : i = c
      · subst hc; simp only [Pi.single_eq_same]; exact measurable_id
      · simp only [Pi.single_eq_of_ne hc]; exact measurable_const
    · simp only [Matrix.diagonal_apply_ne _ h]; exact measurable_const
  exact measurable_const.add h1

/-- A terminal closure with a truncated Cauchy shift. -/
private theorem masked_piece_terminal {N : ℕ} [NeZero N] {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ}
    (hA : 0 < A) {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (c : Site N) {b : ℝ} (hb : 0 < b) (hbc : b ≤ a c)
    {f : Site N → ℝ} (hf : ∀ x y, |f x - f y| ≤ 1) (X : Finset (Site N)) (hX : ∀ x ∉ X, a x = 0) :
    ∫ y, dataEnergy (scatMatrix (H + Matrix.diagonal (Pi.single c y))
        (Function.update a c (a c - b)) E 0) f ∂shiftLaw χ A b.toNNReal ≤
      dataEnergy (scatMatrix H a E 0) f + 3 * X.card * b / A := by
  have hac : 0 < a c := hb.trans_le hbc
  have hp : 0 < b / a c := div_pos hb hac
  have hp1 : b / a c ≤ 1 := (div_le_one hac).2 hbc
  have hcX : c ∈ X := by_contra fun h => hac.ne' (hX c h)
  have ha' : ∀ u, 0 ≤ Function.update a c (a c - b) u := fun u => by
    by_cases h : u = c
    · subst h; simpa using hbc
    · simpa [Function.update_of_ne h] using ha u
  have hX' : ∀ x ∉ X, Function.update a c (a c - b) x = 0 := fun x hx => by
    have : x ≠ c := by rintro rfl; exact hx hcX
    rw [Function.update_of_ne this]; exact hX x hx
  have hH' : ∀ y : ℝ, (H + Matrix.diagonal (Pi.single c y))ᵀ = H + Matrix.diagonal (Pi.single c y)
      :=
    fun y => by rw [Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have hm := masked_meas_dataEnergy _ (masked_meas_shifted H (Function.update a c (a c - b)) E c) f
  have h1 := shiftLaw_tv hχ hA b.toNNReal hm (K := X.card) (fun y => by
    rw [abs_of_nonneg (masked_dataEnergy_nonneg _ _)]
    exact masked_dataEnergy_le (hH' y) ha' E hf X hX')
  have h2 := masked_piece_drift hH ha E c hb hbc (cauchyMeasure 0 b.toNNReal) f
  have hw : ‖1 + ((b / a c : ℝ) : ℂ) * (scatMatrix H a E 0 c c - 1)‖ ≤ 1 := by
    have hr1 := entry_norm_bound_of_unitary (masked_scat_unitary hH ha E).1 c c
    have : 1 + ((b / a c : ℝ) : ℂ) * (scatMatrix H a E 0 c c - 1) =
        ((1 - b / a c : ℝ) : ℂ) + ((b / a c : ℝ) : ℂ) * scatMatrix H a E 0 c c := by
      push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  rw [closeMean_haar hb hw, norm_zero, mul_zero, zero_mul, zero_mul, add_zero] at h2
  rw [Real.coe_toNNReal _ hb.le] at h1
  have h3 := (abs_le.1 h1).2
  linarith

end Row

section Pass

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The standing assumptions on the parameters of a pass. -/
structure masked_Ctx (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ) (n : ℕ)
    (spec : Site (b * m * q) → ℝ) (Cm : ℝ) : Prop where
  /-- The cutoff. -/
  cut : IsShiftCutoff χ
  /-- The law of one tile has mass one. -/
  prob : IsProbabilityMeasure (t.law s ν)
  /-- The strength is positive. -/
  p_pos : 0 < s.p
  /-- The second strength is nonnegative. -/
  late : 0 ≤ s.σ'
  /-- The cutoff scale is positive. -/
  A_pos : 0 < A
  /-- The residual fraction is positive. -/
  tau_pos : 0 < τ
  /-- The residual fraction is less than one. -/
  tau_lt : τ < 1
  /-- There is an ordinary piece. -/
  n_pos : 0 < n
  /-- The additional strengths are nonnegative. -/
  spec_nonneg : ∀ x, 0 ≤ spec x
  /-- The mean update coefficient is bounded. -/
  mean : ∀ w : ℂ, ‖closeMean (shiftLaw χ A (s.p * copyBeta τ n).toNNReal) (s.p * copyBeta τ n) w‖ ≤
    Cm

/-- The sites that can carry a strength. -/
def masked_Chan (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (spec : Site (b * m * q) → ℝ) :
    Finset (Site (b * m * q)) :=
  Finset.univ.filter fun x => tilePos b q m x = tileCtr b q ∨ spec x ≠ 0

variable {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ}
  {spec dsp : Site (b * m * q) → ℝ} {Cm : ℝ} {f : Site (b * m * q) → ℝ}

private theorem masked_abs_off (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) {x : Site (b * m * q)} (hx : x ∉ masked_Chan b q m spec) :
    masked_Abs s τ spec R P v x = 0 := by
  unfold masked_Chan at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hx
  unfold masked_Abs
  rw [Pi.add_apply, masked_atCentres_off _ hx.1, hx.2, add_zero]

/-- The mean update coefficient at a marked contact with an open ordinary piece, times its row. -/
def masked_Ker (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) {t : Tile b q}
    (spec dsp : Site (b * m * q) → ℝ)
    (f : Site (b * m * q) → ℝ) (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) (c : Site m) : ℝ :=
  if (v c).1.1 = 1 then
    ‖closeMean (shiftLaw χ A (s.p * copyBeta τ n).toNNReal) (s.p * copyBeta τ n)
      (1 + ((s.p * copyBeta τ n / masked_Abs s τ spec R P v (centreSite b q m c) : ℝ) : ℂ) *
        (masked_Cst s τ spec dsp R P v (centreSite b q m c) (centreSite b q m c) - 1))‖ *
      masked_Row (masked_Cst s τ spec dsp R P v) f (centreSite b q m c)
  else 0

private theorem masked_meas_row {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (S : α → Matrix ι ι ℂ) (hS : ∀ i j, Measurable fun t => S t i j) (f : ι → ℝ) (x : ι) :
    Measurable fun t => masked_Row (S t) f x := by
  unfold masked_Row
  exact Finset.measurable_sum _ fun j _ => ((hS x j).norm.pow_const 2).mul measurable_const

theorem masked_meas_D (R : Finset (Site m)) (P : Finset (Site m × Fin n)) :
    Measurable fun v : Site m → masked_Red t n => dataEnergy (masked_Cst s τ spec dsp R P v) f :=
  masked_meas_dataEnergy _ (masked_meas_cst spec dsp R P) f

private theorem masked_meas_ker (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) (c : Site m) :
    Measurable fun v : Site m → masked_Red t n => masked_Ker χ s A τ spec dsp f R P v c := by
  have := masked_shift_prob h.cut A (s.p * copyBeta τ n)
  suffices hs : Measurable fun v : Site m → masked_Red t n =>
      closeMean (shiftLaw χ A (s.p * copyBeta τ n).toNNReal) (s.p * copyBeta τ n)
        (1 + ((s.p * copyBeta τ n / masked_Abs s τ spec R P v (centreSite b q m c) : ℝ) : ℂ) *
          (masked_Cst s τ spec dsp R P v (centreSite b q m c) (centreSite b q m c) - 1)) by
    exact Measurable.ite (masked_meas_status c 1)
      (hs.norm.mul (masked_meas_row _ (masked_meas_cst spec dsp R P) f _)) measurable_const
  refine (angularTorus_closeMean_meas _ _).comp (measurable_const.add (Measurable.mul ?_
    ((masked_meas_cst spec dsp R P _ _).sub measurable_const)))
  exact Complex.measurable_ofReal.comp (measurable_const.div (masked_meas_abs spec R P _))

section Facts

variable (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm) (hf : ∀ x y, |f x - f y| ≤ 1)

include h

private theorem masked_ctx_beta : 0 < copyBeta τ n :=
  div_pos (by linarith [h.tau_lt]) (Nat.cast_pos.2 h.n_pos)

theorem masked_ctx_unitary (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) :
    masked_Cst s τ spec dsp R P v ∈ unitaryGroup (Site (b * m * q)) ℂ ∧
      (masked_Cst s τ spec dsp R P v)ᵀ = masked_Cst s τ spec dsp R P v :=
  masked_cst_unitary h.p_pos.le h.late h.tau_pos.le h.tau_lt.le h.spec_nonneg dsp R P v

theorem masked_ctx_abs (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) (x) : 0 ≤ masked_Abs s τ spec R P v x :=
  masked_abs_nonneg h.p_pos.le h.late h.tau_pos.le h.tau_lt.le h.spec_nonneg R P v x

/-- The strength at a marked contact that is not completed. -/
private theorem masked_ctx_strength {R : Finset (Site m)} (P : Finset (Site m × Fin n))
    {v : Site m → masked_Red t n} {c : Site m} (hc : c ∉ R) (h1 : (v c).1.1 = 1) :
    s.p * (τ + copyBeta τ n * (Finset.univ.filter fun k => (c, k) ∉ P).card) ≤
      masked_Abs s τ spec R P v (centreSite b q m c) := by
  unfold masked_Abs masked_Str
  rw [Pi.add_apply, masked_atCentres_centre, ite_eq_left h1, ite_eq_right hc]
  linarith [h.spec_nonneg (centreSite b q m c)]

include hf

theorem masked_ctx_D (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) : 0 ≤ dataEnergy (masked_Cst s τ spec dsp R P v) f ∧
      dataEnergy (masked_Cst s τ spec dsp R P v) f ≤ (masked_Chan b q m spec).card :=
  ⟨masked_dataEnergy_nonneg _ _, masked_dataEnergy_le (masked_ham_symm dsp R P v)
    (masked_ctx_abs h R P v) s.E hf _ fun _ hx => masked_abs_off R P v hx⟩

private theorem masked_ctx_ker (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) (c : Site m) :
    0 ≤ masked_Ker χ s A τ spec dsp f R P v c ∧ masked_Ker χ s A τ spec dsp f R P v c ≤ Cm := by
  have h1 := masked_row_nonneg (masked_Cst s τ spec dsp R P v) f (centreSite b q m c)
  have h2 := masked_row_le_one (masked_ctx_unitary h (dsp := dsp) R P v).1 hf (centreSite b q m c)
  have h3 := (norm_nonneg _).trans (h.mean 0)
  unfold masked_Ker
  split_ifs
  · refine ⟨mul_nonneg (norm_nonneg _) h1, ?_⟩
    calc _ ≤ Cm * 1 := mul_le_mul (h.mean _) h2 h1 h3
      _ = Cm := mul_one _
  · exact ⟨le_rfl, h3⟩

variable {w : (Site m → masked_Red t n) → ℝ} (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1)

include hw hw1

private theorem masked_ctx_int (R : Finset (Site m)) (P : Finset (Site m × Fin n)) :
    Integrable (fun v => w v * dataEnergy (masked_Cst s τ spec dsp R P v) f)
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := masked_red_prob (A := A) (τ := τ) (n := n) h.cut h.prob
  refine masked_integrable (hw.mul (masked_meas_D R P))
    (C := (masked_Chan b q m spec).card) fun v => ?_
  obtain ⟨h1, h2⟩ := masked_ctx_D h hf (dsp := dsp) R P v
  rw [abs_of_nonneg (mul_nonneg (hw1 v).1 h1)]
  nlinarith [hw1 v]

private theorem masked_ctx_int_ker (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (c : Site m)
    :
    Integrable (fun v => w v * masked_Ker χ s A τ spec dsp f R P v c)
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := masked_red_prob (A := A) (τ := τ) (n := n) h.cut h.prob
  refine masked_integrable (hw.mul (masked_meas_ker h R P c)) (C := Cm) fun v => ?_
  obtain ⟨h1, h2⟩ := masked_ctx_ker h hf (dsp := dsp) R P v c
  rw [abs_of_nonneg (mul_nonneg (hw1 v).1 h1)]
  nlinarith [hw1 v]

/-- The mean with a fresh shift for the piece that is closed. -/
private theorem masked_closure_mean (R' : Finset (Site m)) (P' : Finset (Site m × Fin n))
    (c : Site m)
    (κ : Option (Fin n)) (hwc : ∀ v y, w (masked_Put v c κ y) = w v)
    {G : (Site m → masked_Red t n) → ℝ}
    (hG : Integrable G (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n))
    (hle : ∀ v, w v * ∫ y, dataEnergy (masked_Cst s τ spec dsp R' P' (masked_Put v c κ y)) f
      ∂shiftLaw χ A (masked_Scale s τ n κ).toNNReal ≤ G v) :
    ∫ v, w v * dataEnergy (masked_Cst s τ spec dsp R' P' v) f
      ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) ≤
      ∫ v, G v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := masked_red_prob (A := A) (τ := τ) (n := n) h.cut h.prob
  have := masked_shift_prob h.cut A (masked_Scale s τ n κ)
  have hbd : ∀ v, |w v * dataEnergy (masked_Cst s τ spec dsp R' P' v) f| ≤
      (masked_Chan b q m spec).card := fun v => by
    obtain ⟨h1, h2⟩ := masked_ctx_D h hf (dsp := dsp) R' P' v
    rw [abs_of_nonneg (mul_nonneg (hw1 v).1 h1)]
    nlinarith [hw1 v]
  have hm : Measurable fun v => w v * dataEnergy (masked_Cst s τ spec dsp R' P' v) f :=
    hw.mul (masked_meas_D R' P')
  rw [masked_put_integral h.cut h.prob c κ hm hbd]
  refine integral_mono (masked_integrable (masked_meas_partial (hm.comp (masked_meas_put c κ)))
    fun v => masked_partial_le fun y => hbd _) hG fun v => ?_
  simp only [hwc]
  rw [integral_const_mul]
  exact hle v

/-- The closing of one ordinary piece of `c`. -/
private theorem masked_ctx_ordinary {R : Finset (Site m)} {P : Finset (Site m × Fin n)} {c : Site m}
    {k : Fin n} (hc : c ∉ R) (hk : (c, k) ∉ P) (hwc : ∀ v y, w (masked_Put v c (some k) y) = w v) :
    ∫ v, w v * dataEnergy (masked_Cst s τ spec dsp R (insert (c, k) P) v) f
      ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) ≤
      ∫ v, w v * dataEnergy (masked_Cst s τ spec dsp R P v) f
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) +
      4 / (Finset.univ.filter fun k => (c, k) ∉ P).card *
        ∫ v, w v * masked_Ker χ s A τ spec dsp f R P v c
          ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have hβ := masked_ctx_beta h
  have hb : 0 < s.p * copyBeta τ n := mul_pos h.p_pos hβ
  set r := (Finset.univ.filter fun k => (c, k) ∉ P).card with hr
  have hr0 : (1 : ℝ) ≤ r := by
    have : 0 < r := Finset.card_pos.2 ⟨k, by simp [hk]⟩
    exact_mod_cast this
  have := masked_shift_prob h.cut A (masked_Scale s τ n (some k))
  rw [← integral_const_mul, ← integral_add (masked_ctx_int h hf hw hw1 R P)
    ((masked_ctx_int_ker h hf hw hw1 R P c).const_mul _)]
  refine masked_closure_mean h hf hw hw1 R _ c (some k) hwc
    ((masked_ctx_int h hf hw hw1 R P).add ((masked_ctx_int_ker h hf hw hw1 R P c).const_mul _))
    fun v => ?_
  by_cases h1 : (v c).1.1 = 1
  · simp only [masked_cst_ordinary spec dsp v hc hk h1]
    have hstr := masked_ctx_strength h P (spec := spec) hc h1
    rw [← hr] at hstr
    have hτ := h.tau_pos
    have hba : s.p * copyBeta τ n * r ≤ masked_Abs s τ spec R P v (centreSite b q m c) := by
      refine le_trans ?_ hstr
      nlinarith [mul_pos h.p_pos hτ]
    have hbc : s.p * copyBeta τ n ≤ masked_Abs s τ spec R P v (centreSite b q m c) := by
      nlinarith
    have hd := masked_piece_drift (masked_ham_symm (s := s) dsp R P v)
      (masked_ctx_abs h R P v) s.E (centreSite b q m c) hb hbc
      (shiftLaw χ A (masked_Scale s τ n (some k)).toNNReal) f
    have hle : s.p * copyBeta τ n / masked_Abs s τ spec R P v (centreSite b q m c) ≤ 1 / r := by
      rw [div_le_div_iff₀ (hb.trans_le hbc) (by linarith)]
      linarith
    have hker : masked_Ker χ s A τ spec dsp f R P v c = _ := ite_eq_left h1
    have hk0 := (masked_ctx_ker h hf (dsp := dsp) R P v c).1
    refine (mul_le_mul_of_nonneg_left hd (hw1 v).1).trans ?_
    have e1 : 4 * ‖closeMean (shiftLaw χ A (masked_Scale s τ n (some k)).toNNReal)
        (s.p * copyBeta τ n) (1 + ((s.p * copyBeta τ n /
          masked_Abs s τ spec R P v (centreSite b q m c) : ℝ) : ℂ) *
        (scatMatrix (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0
          (centreSite b q m c) (centreSite b q m c) - 1))‖ *
        (s.p * copyBeta τ n / masked_Abs s τ spec R P v (centreSite b q m c)) *
        ∑ u, ‖scatMatrix (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0
          (centreSite b q m c) u‖ ^ 2 * (f (centreSite b q m c) - f u) ^ 2 =
        4 * (s.p * copyBeta τ n / masked_Abs s τ spec R P v (centreSite b q m c)) *
          masked_Ker χ s A τ spec dsp f R P v c := by
      rw [hker]
      unfold masked_Cst masked_Row masked_Scale
      simp only [Option.elim]
      ring
    rw [e1]
    have h5 := mul_le_mul_of_nonneg_right hle hk0
    have h6 := mul_le_mul_of_nonneg_left h5 (hw1 v).1
    unfold masked_Cst at h6 ⊢
    calc _ = w v * dataEnergy (scatMatrix (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E
          0)
          f
          + 4 * (w v * (s.p * copyBeta τ n / masked_Abs s τ spec R P v (centreSite b q m c) *
            masked_Ker χ s A τ spec dsp f R P v c)) := by ring
      _ ≤ w v * dataEnergy (scatMatrix (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0) f
          + 4 * (w v * (1 / r * masked_Ker χ s A τ spec dsp f R P v c)) := by linarith
      _ = w v * dataEnergy (scatMatrix (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0) f
          + 4 / r * (w v * masked_Ker χ s A τ spec dsp f R P v c) := by ring
  · have hun : ∀ y, masked_Cst s τ spec dsp R (insert (c, k) P) (masked_Put v c (some k) y) =
        masked_Cst s τ spec dsp R P v := fun y =>
      masked_cst_unmarked spec dsp _ h1 (fun _ _ => Iff.rfl) (fun c' hc' k' => by simp [hc']) y
    simp only [hun, integral_const, probReal_univ, one_smul]
    have hk0 := (masked_ctx_ker h hf (dsp := dsp) R P v c).1
    have := mul_nonneg (hw1 v).1 hk0
    have h9 : 0 ≤ 4 / (r : ℝ) := by positivity
    nlinarith [mul_nonneg h9 this]

/-- A terminal closing of a piece of `c`. -/
private theorem masked_ctx_terminal {R R' : Finset (Site m)} {P P' : Finset (Site m × Fin n)}
    {c : Site m}
    {κ : Option (Fin n)} (hb : 0 < masked_Scale s τ n κ)
    (hR : ∀ c' ≠ c, (c' ∈ R' ↔ c' ∈ R)) (hP : ∀ c' ≠ c, ∀ k, ((c', k) ∈ P' ↔ (c', k) ∈ P))
    (hbc : ∀ v : Site m → masked_Red t n, (v c).1.1 = 1 →
      masked_Scale s τ n κ ≤ masked_Abs s τ spec R P v (centreSite b q m c))
    (hst : ∀ (v : Site m → masked_Red t n) (y : ℝ), (v c).1.1 = 1 →
      masked_Cst s τ spec dsp R' P' (masked_Put v c κ y) =
      scatMatrix (masked_Ham s dsp R P v + Matrix.diagonal (Pi.single (centreSite b q m c) y))
        (Function.update (masked_Abs s τ spec R P v) (centreSite b q m c)
          (masked_Abs s τ spec R P v (centreSite b q m c) - masked_Scale s τ n κ)) s.E 0)
    (hwc : ∀ v y, w (masked_Put v c κ y) = w v) :
    ∫ v, w v * dataEnergy (masked_Cst s τ spec dsp R' P' v) f
      ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) ≤
      ∫ v, w v * dataEnergy (masked_Cst s τ spec dsp R P v) f
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) +
      3 * (masked_Chan b q m spec).card * masked_Scale s τ n κ / A := by
  have := masked_red_prob (A := A) (τ := τ) (n := n) h.cut h.prob
  have := masked_shift_prob h.cut A (masked_Scale s τ n κ)
  have hA := h.A_pos
  have hE : 0 ≤ 3 * (masked_Chan b q m spec).card * masked_Scale s τ n κ / A := by positivity
  have hcst : ∫ _v : Site m → masked_Red t n, 3 * ((masked_Chan b q m spec).card : ℝ) *
      masked_Scale s τ n κ / A ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) =
      3 * (masked_Chan b q m spec).card * masked_Scale s τ n κ / A := by simp
  rw [← hcst, ← integral_add (masked_ctx_int h hf hw hw1 R P) (integrable_const _)]
  refine masked_closure_mean h hf hw hw1 R' P' c κ hwc
    ((masked_ctx_int h hf hw hw1 R P).add (integrable_const _)) fun v => ?_
  by_cases h1 : (v c).1.1 = 1
  · simp only [fun y => hst v y h1]
    have hd := masked_piece_terminal h.cut h.A_pos (masked_ham_symm (s := s) dsp R P v)
      (masked_ctx_abs h R P v) s.E (centreSite b q m c) hb (hbc v h1) hf
      (masked_Chan b q m spec) (fun x hx => masked_abs_off R P v hx)
    have h2 := mul_le_mul_of_nonneg_left hd (hw1 v).1
    have h3 := mul_le_mul_of_nonneg_right (hw1 v).2 hE
    unfold masked_Cst
    rw [mul_add] at h2
    linarith
  · have hun : ∀ y, masked_Cst s τ spec dsp R' P' (masked_Put v c κ y) =
        masked_Cst s τ spec dsp R P v := fun y => masked_cst_unmarked spec dsp _ h1 hR hP y
    simp only [hun, integral_const, probReal_univ, one_smul]
    linarith

end Facts

end Pass

/-! ### The rate of a pass over a set of contacts -/

section Pass

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

variable {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ}
  {spec dsp : Site (b * m * q) → ℝ} {Cm : ℝ} {f : Site (b * m * q) → ℝ}
  {w : (Site m → masked_Red t n) → ℝ}

/-- The weighted mean of the data energy of a state. -/
def masked_Mean (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) {t : Tile b q} (ν : Measure ℝ)
    (spec dsp : Site (b * m * q) → ℝ) (f : Site (b * m * q) → ℝ)
    (w : (Site m → masked_Red t n) → ℝ) (R : Finset (Site m)) (P : Finset (Site m × Fin n)) : ℝ :=
  ∫ v, w v * dataEnergy (masked_Cst s τ spec dsp R P v) f
    ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)

/-- The weighted mean of the drift at the contact `c`. -/
def masked_Drift (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) {t : Tile b q} (ν : Measure ℝ)
    (spec dsp : Site (b * m * q) → ℝ) (f : Site (b * m * q) → ℝ)
    (w : (Site m → masked_Red t n) → ℝ) (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (c : Site m) : ℝ :=
  ∫ v, w v * masked_Ker χ s A τ spec dsp f R P v c
    ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)

/-- The contacts with an open ordinary piece. -/
def masked_Open (B : Finset (Site m)) (P : Finset (Site m × Fin n)) : Finset (Site m) :=
  B.filter fun c => ∃ k, (c, k) ∉ P

/-- The rate of the mean when every open piece of the contacts `B` closes at rate one. -/
private theorem masked_rate (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (hf : ∀ x y, |f x - f y| ≤ 1)
    (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1) {R B : Finset (Site m)}
    (hB : Disjoint B R) {P₀ : Finset (Site m × Fin n)}
    (hwc : ∀ c ∈ B, ∀ k, (c, k) ∉ P₀ → ∀ v y, w (masked_Put v c (some k) y) = w v)
    (P : Finset (Site m × Fin n)) :
    ∑ a ∈ (B ×ˢ Finset.univ) \ P, (masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ insert a P) -
      masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P)) ≤
      4 * ∑ c ∈ masked_Open B (P₀ ∪ P), masked_Drift χ s A τ ν spec dsp f w R (P₀ ∪ P) c := by
  set r := fun c : Site m => (Finset.univ.filter fun k : Fin n => (c, k) ∉ P₀ ∪ P).card with hr
  set K := fun c : Site m => masked_Drift χ s A τ ν spec dsp f w R (P₀ ∪ P) c with hK
  have h1 : ∀ a ∈ B ×ˢ (Finset.univ : Finset (Fin n)), (if a ∈ P then 0 else
      (masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ insert a P) -
        masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P))) ≤
      if a ∈ P₀ ∪ P then 0 else 4 / r a.1 * K a.1 := by
    rintro ⟨c, k⟩ ha
    have hc := (Finset.mem_product.1 ha).1
    by_cases h2 : (c, k) ∈ P
    · rw [ite_eq_left h2, ite_eq_left (Finset.mem_union_right _ h2)]
    · rw [ite_eq_right h2]
      by_cases h3 : (c, k) ∈ P₀
      · rw [ite_eq_left (Finset.mem_union_left _ h3), Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ h3), sub_self]
      · have h4 : (c, k) ∉ P₀ ∪ P := by simp [h2, h3]
        rw [ite_eq_right h4, Finset.union_insert]
        have := masked_ctx_ordinary h hf (dsp := dsp) hw hw1
          (Finset.disjoint_left.1 hB hc) h4 (hwc c hc k h3)
        exact sub_le_iff_le_add'.2 this
  have h2 : ∑ a ∈ (B ×ˢ Finset.univ) \ P, (masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ insert a P) -
      masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P)) =
      ∑ a ∈ B ×ˢ (Finset.univ : Finset (Fin n)), if a ∈ P then 0 else
        (masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ insert a P) -
          masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P)) := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ P <;> simp [h]
  rw [h2]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_product, Finset.mul_sum]
  unfold masked_Open
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h3 : ∑ k : Fin n, (if (c, k) ∈ P₀ ∪ P then 0 else 4 / (r c : ℝ) * K c) =
      r c * (4 / (r c : ℝ) * K c) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by by_cases h : (c, k) ∈ P₀ ∪ P <;> simp [h]
  dsimp only
  rw [h3]
  split_ifs with h4
  · have : (r c : ℝ) ≠ 0 := by
      obtain ⟨k, hk⟩ := h4
      have : 0 < r c := Finset.card_pos.2 ⟨k, by simpa using hk⟩
      exact_mod_cast this.ne'
    change (r c : ℝ) * (4 / (r c : ℝ) * K c) = 4 * K c
    field_simp
  · have : r c = 0 := by
      push Not at h4
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ => not_not.2 (h4 k))
    rw [this, Nat.cast_zero, zero_mul]

/-- The terminal closing of the remaining pieces of the contacts `B`. -/
private theorem masked_complete (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (hf : ∀ x y, |f x - f y| ≤ 1)
    (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1) {R B : Finset (Site m)}
    (hB : Disjoint B R) {P₀ : Finset (Site m × Fin n)}
    (hwc : ∀ c ∈ B, ∀ κ, (∀ k, κ = some k → (c, k) ∉ P₀) → ∀ v y, w (masked_Put v c κ y) = w v)
    (P : Finset (Site m × Fin n)) (hP : P ⊆ B ×ˢ Finset.univ) :
    masked_Mean χ s A τ ν spec dsp f w (R ∪ B) P₀ ≤
      masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P) +
        3 * (masked_Chan b q m spec).card * s.p / A *
          (copyBeta τ n * ((B ×ˢ (Finset.univ : Finset (Fin n))) \ P).card + τ * B.card) := by
  have hβ := masked_ctx_beta h
  have hp := h.p_pos
  have hA := h.A_pos
  have hτ := h.tau_pos
  set M : ℝ := ((masked_Chan b q m spec).card : ℝ) with hM
  -- the ordinary pieces
  have h1 : ∀ X ⊆ B ×ˢ (Finset.univ : Finset (Fin n)),
      masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P ∪ X) ≤
        masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P) +
          X.card * (3 * M * (s.p * copyBeta τ n) / A) := by
    intro X
    induction X using Finset.induction_on with
    | empty => intro _; simp
    | insert a X ha ih =>
      intro hX
      have hih := ih ((Finset.subset_insert a X).trans hX)
      have haB := (Finset.mem_product.1 (hX (Finset.mem_insert_self a X))).1
      have he : 0 ≤ 3 * M * (s.p * copyBeta τ n) / A := by positivity
      rw [Finset.card_insert_of_notMem ha, Finset.union_insert]
      push_cast
      by_cases h2 : a ∈ P₀ ∪ P ∪ X
      · rw [Finset.insert_eq_of_mem h2]; linarith
      · obtain ⟨c, k⟩ := a
        have hc := Finset.disjoint_left.1 hB haB
        have h3 := masked_ctx_terminal h hf (dsp := dsp) hw hw1 (R := R) (R' := R)
          (P := P₀ ∪ P ∪ X) (P' := insert (c, k) (P₀ ∪ P ∪ X)) (c := c) (κ := some k)
          (mul_pos hp hβ) (fun _ _ => Iff.rfl) (fun c' hc' k' => by simp [hc'])
          (fun v h1 => by
            refine le_trans ?_ (masked_ctx_strength h _ hc h1)
            have h5 : (1 : ℝ) ≤ (Finset.univ.filter fun k' => (c, k') ∉ P₀ ∪ P ∪ X).card := by
              have : 0 < (Finset.univ.filter fun k' => (c, k') ∉ P₀ ∪ P ∪ X).card :=
                Finset.card_pos.2 ⟨k, by simpa using h2⟩
              exact_mod_cast this
            change s.p * copyBeta τ n ≤ _
            refine mul_le_mul_of_nonneg_left ?_ hp.le
            nlinarith)
          (fun v y h1 => masked_cst_ordinary spec dsp v hc h2 h1 y)
          (hwc c haB (some k) fun k' hk' => by
            obtain rfl := Option.some.inj hk'
            exact fun h => h2 (by simp [h]))
        have e : masked_Scale s τ n (some k) = s.p * copyBeta τ n := rfl
        rw [e] at h3
        unfold masked_Mean at hih ⊢
        linarith
  -- the residual pieces
  set P₁ := P₀ ∪ P ∪ ((B ×ˢ (Finset.univ : Finset (Fin n))) \ P) with hP₁
  have hall : ∀ c ∈ B, ∀ k, (c, k) ∈ P₁ := fun c hc k => by
    by_cases h2 : (c, k) ∈ P <;> simp [hP₁, h2, hc]
  have h2 : ∀ C ⊆ B, masked_Mean χ s A τ ν spec dsp f w (R ∪ C) P₁ ≤
      masked_Mean χ s A τ ν spec dsp f w R P₁ + C.card * (3 * M * (s.p * τ) / A) := by
    intro C
    induction C using Finset.induction_on with
    | empty => intro _; simp
    | insert c C hc ih =>
      intro hC
      have hih := ih ((Finset.subset_insert c C).trans hC)
      have hcB := hC (Finset.mem_insert_self c C)
      have hcR : c ∉ R ∪ C := by
        rw [Finset.mem_union, not_or]
        exact ⟨Finset.disjoint_left.1 hB hcB, hc⟩
      have h3 := masked_ctx_terminal h hf (dsp := dsp) hw hw1 (R := R ∪ C) (R' := insert c (R ∪ C))
        (P := P₁) (P' := P₁) (c := c) (κ := none) (mul_pos hp hτ)
        (fun c' hc' => by simp [hc']) (fun _ _ _ => Iff.rfl)
        (fun v h1 => by
          refine le_trans ?_ (masked_ctx_strength h _ hcR h1)
          change s.p * τ ≤ _
          refine mul_le_mul_of_nonneg_left ?_ hp.le
          have : 0 ≤ copyBeta τ n * ((Finset.univ.filter fun k' => (c, k') ∉ P₁).card : ℝ) := by
            positivity
          linarith)
        (fun v y h1 => masked_cst_residual spec dsp v hcR (hall c hcB) h1 y)
        (hwc c hcB none fun k' hk' => by simp at hk')
      have e : masked_Scale s τ n none = s.p * τ := rfl
      rw [e] at h3
      rw [Finset.card_insert_of_notMem hc, Finset.union_insert]
      push_cast
      unfold masked_Mean at hih ⊢
      linarith
  have h3 := h1 _ (Finset.sdiff_subset : (B ×ˢ (Finset.univ : Finset (Fin n))) \ P ⊆ _)
  have h4 := h2 B subset_rfl
  have h5 : masked_Mean χ s A τ ν spec dsp f w (R ∪ B) P₁ =
      masked_Mean χ s A τ ν spec dsp f w (R ∪ B) P₀ := by
    unfold masked_Mean
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [masked_cst_closed spec dsp v (P := P₀) (P' := P₁)]
    intro c hc k
    have hcB : c ∉ B := fun h => hc (Finset.mem_union_right _ h)
    have hcP : (c, k) ∉ P := fun h => hcB (Finset.mem_product.1 (hP h)).1
    simp [hP₁, hcB, hcP]
  rw [← h5]
  have e : 3 * M * s.p / A * (copyBeta τ n * ((B ×ˢ (Finset.univ : Finset (Fin n))) \ P).card +
      τ * B.card) = ((B ×ˢ (Finset.univ : Finset (Fin n))) \ P).card *
        (3 * M * (s.p * copyBeta τ n) / A) + B.card * (3 * M * (s.p * τ) / A) := by ring
  rw [e]
  linarith

/-- The end of a pass of length `S` in terms of the state at its ordinary time. -/
private theorem masked_pass_end (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (hf : ∀ x y, |f x - f y| ≤ 1)
    (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1) {R B : Finset (Site m)}
    (hB : Disjoint B R) {P₀ : Finset (Site m × Fin n)}
    (hwc : ∀ c ∈ B, ∀ κ, (∀ k, κ = some k → (c, k) ∉ P₀) → ∀ v y, w (masked_Put v c κ y) = w v)
    {S : ℝ} (hS : 0 ≤ S) :
    masked_Mean χ s A τ ν spec dsp f w (R ∪ B) P₀ ≤
      masked_Bern (B ×ˢ Finset.univ) (fun _ => 1 - Real.exp (-S))
        (fun P => masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P)) +
        3 * (masked_Chan b q m spec).card * s.p / A * (B.card * (Real.exp (-S) + τ)) := by
  have hA := h.A_pos
  have hp := h.p_pos
  have h1 := masked_bern_mono (A := B ×ˢ (Finset.univ : Finset (Fin n)))
    (fun _ => masked_exp_mem hS) fun P hP => masked_complete h hf (dsp := dsp) hw hw1 hB hwc P hP
  rw [masked_bern_const, masked_bern_add] at h1
  refine h1.trans ?_
  have h2 : masked_Bern (B ×ˢ (Finset.univ : Finset (Fin n))) (fun _ => 1 - Real.exp (-S))
      (fun P => 3 * (masked_Chan b q m spec).card * s.p / A *
        (copyBeta τ n * ((B ×ˢ (Finset.univ : Finset (Fin n))) \ P).card + τ * B.card)) =
      3 * (masked_Chan b q m spec).card * s.p / A *
        (copyBeta τ n * ((B.card * n : ℕ) * Real.exp (-S)) + τ * B.card) := by
    rw [masked_bern_mul, masked_bern_add, masked_bern_mul, masked_bern_card, masked_bern_const,
      Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [h2]
  have h3 : copyBeta τ n * ((B.card * n : ℕ) * Real.exp (-S)) ≤ B.card * Real.exp (-S) := by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.n_pos.ne'
    have : copyBeta τ n * ((B.card * n : ℕ) * Real.exp (-S)) =
        (1 - τ) * (B.card * Real.exp (-S)) := by
      unfold copyBeta; push_cast; field_simp
    rw [this]
    have h4 : 0 ≤ (B.card : ℝ) * Real.exp (-S) := by positivity
    nlinarith [h.tau_pos]
  have h4 : 0 ≤ 3 * ((masked_Chan b q m spec).card : ℝ) * s.p / A := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  linarith

end Pass

/-! ### Dissipation of a part of the sites -/

section

open scoped ComplexOrder

section Schur

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

private theorem masked_sum_split {M : Type*} [AddCommMonoid M] (κ : ι → V)
    (hκ : Function.Injective κ)
    [DecidablePred (· ∈ Set.range κ)] (F : V → M) :
    ∑ y, F y = (∑ j, F (κ j)) + ∑ y : ↥(Set.range κ)ᶜ, F y := by
  let e : ι ⊕ ↥(Set.range κ)ᶜ ≃ V :=
    ((Equiv.ofInjective κ hκ).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range κ))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1

/-- Schur complement: the inverse on the retained sites. -/
private theorem masked_schur (κ : ι → V) [DecidablePred (· ∈ Set.range κ)]
    (hκ : Function.Injective κ)
    (A : Matrix V V ℂ)
    (hu : IsUnit (A.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V)
      (Subtype.val : ↥(Set.range κ)ᶜ → V)).det) (i j : ι) :
    A⁻¹ (κ i) (κ j) = (A.submatrix κ κ - A.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V) *
      (A.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V) (Subtype.val : ↥(Set.range κ)ᶜ → V))⁻¹ *
        A.submatrix Subtype.val κ : Matrix ι ι ℂ)⁻¹ i j := by
  let e : ι ⊕ ↥(Set.range κ)ᶜ ≃ V :=
    ((Equiv.ofInjective κ hκ).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range κ))
  have e1 : ∀ i, e (Sum.inl i) = κ i := fun i => by simp [e]
  have e2 : ∀ x : ↥(Set.range κ)ᶜ, e (Sum.inr x) = x := fun x => by simp [e]
  set D := A.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V) (Subtype.val : ↥(Set.range κ)ᶜ → V)
    with hD
  let := Matrix.invertibleOfIsUnitDet D hu
  have hb : A.submatrix e e = fromBlocks (A.submatrix κ κ)
      (A.submatrix κ Subtype.val) (A.submatrix Subtype.val κ) D := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [e1, e2, hD]
  have hr : A⁻¹ (κ i) (κ j) = (A.submatrix e e)⁻¹ (Sum.inl i) (Sum.inl j) := by
    rw [inv_submatrix_equiv, submatrix_apply, e1, e1]
  rw [hr, hb]
  by_cases h : IsUnit (A.submatrix κ κ - A.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V) *
      ⅟D * A.submatrix Subtype.val κ)
  · let := h.invertible
    let := fromBlocks₂₂Invertible (A.submatrix κ κ) (A.submatrix κ Subtype.val)
      (A.submatrix Subtype.val κ) D
    rw [← invOf_eq_nonsing_inv (fromBlocks _ _ _ _), invOf_fromBlocks₂₂_eq, fromBlocks_apply₁₁]
    simp only [invOf_eq_nonsing_inv]
  · have h2 : ¬ IsUnit (fromBlocks (A.submatrix κ κ) (A.submatrix κ Subtype.val)
        (A.submatrix Subtype.val κ) D) := by rwa [isUnit_fromBlocks_iff_of_invertible₂₂]
    rw [invOf_eq_nonsing_inv] at h
    rw [nonsing_inv_apply_not_isUnit _ (by rwa [← isUnit_iff_isUnit_det]),
      nonsing_inv_apply_not_isUnit _ (by rwa [← isUnit_iff_isUnit_det])]
    rfl

private theorem masked_row_solve {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (D : Matrix ρ ρ ℂ)
    (hu : IsUnit D.det) (r : ρ → ℂ) (g : ι → ℂ) (B : Matrix ι ρ ℂ)
    (h : ∀ x, ∑ y, r y * D y x = -∑ j, g j * B j x) (x : ρ) :
    r x = -∑ j, g j * (B * D⁻¹) j x := by
  have h1 : r ᵥ* D = -(g ᵥ* B) := funext h
  have h2 : r = -(g ᵥ* (B * D⁻¹)) := by
    rw [← Matrix.vecMul_vecMul, ← Matrix.neg_vecMul, ← h1, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  exact congrFun h2 x

/-- The rows of the inverse off the retained sites. -/
private theorem masked_schur_row (κ : ι → V) [DecidablePred (· ∈ Set.range κ)]
    (hκ : Function.Injective κ)
    (A : Matrix V V ℂ) (D : Matrix ↥(Set.range κ)ᶜ ↥(Set.range κ)ᶜ ℂ)
    (hD : ∀ x y, D x y = A x y) (hu : IsUnit D.det) (G : Matrix ι ι ℂ)
    (key : ∀ i j, A⁻¹ (κ i) (κ j) = G i j) (i : ι) (x : ↥(Set.range κ)ᶜ) :
    A⁻¹ (κ i) x = -∑ j, G i j *
      (A.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V) * D⁻¹) j x := by
  by_cases hA : IsUnit A.det
  · have h1 : ∀ x : ↥(Set.range κ)ᶜ, ∑ y : ↥(Set.range κ)ᶜ, A⁻¹ (κ i) y * D y x =
        -∑ j, G i j * A (κ j) x := by
      intro x
      have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) (κ i)) (x : V)
      have h3 : (κ i : V) ≠ x := fun h => x.property ⟨i, h⟩
      rw [Matrix.mul_apply, Matrix.one_apply_ne h3, masked_sum_split κ hκ] at h2
      simp only [key] at h2
      simp only [hD]
      exact (eq_neg_of_add_eq_zero_right h2)
    exact masked_row_solve D hu (fun y => A⁻¹ (κ i) y) (G i) _ h1 x
  · have h0 : ∀ u v, A⁻¹ u v = 0 := fun u v => by
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hA]; rfl
    have h1 : ∀ j, G i j = 0 := fun j => by rw [← key, h0]
    rw [h0]
    simp [h1]

end Schur

section Passive

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

private theorem masked_real_adj {α β : Type*} (M : Matrix α β ℝ) :
    (M.map (fun r => (r : ℂ)))ᴴ = (M.map (fun r => (r : ℂ)))ᵀ := by
  ext i j; simp

private theorem masked_diag_adj {α : Type*} [DecidableEq α] (σ : α → ℝ) :
    (Complex.I • Matrix.diagonal fun x => (σ x : ℂ))ᴴ =
      -(Complex.I • Matrix.diagonal fun x => (σ x : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- The dissipation of an eliminated part. -/
private theorem masked_dissipation (X : Matrix ι ι ℝ) (hX : Xᵀ = X) (σ : ι → ℝ) (B : Matrix ι ρ ℝ)
    (Y : Matrix ρ ρ ℝ) (hY : Yᵀ = Y) (a : ρ → ℝ) (D : Matrix ρ ρ ℂ)
    (hD : D = Y.map (fun r => (r : ℂ)) - Complex.I • Matrix.diagonal fun x => (a x : ℂ))
    (hu : IsUnit D.det) (Z : Matrix ι ι ℂ)
    (hZ : Z = X.map (fun r => (r : ℂ)) - Complex.I • Matrix.diagonal (fun x => (σ x : ℂ)) -
      B.map (fun r => (r : ℂ)) * D⁻¹ * (B.map (fun r => (r : ℂ)))ᵀ) :
    (2 * Complex.I)⁻¹ • (Zᴴ - Z) = Matrix.diagonal (fun x => (σ x : ℂ)) +
      B.map (fun r => (r : ℂ)) * D⁻¹ * Matrix.diagonal (fun x => (a x : ℂ)) *
        (B.map (fun r => (r : ℂ)) * D⁻¹)ᴴ := by
  have hDD : Dᴴ - D = (2 * Complex.I) • Matrix.diagonal fun x => (a x : ℂ) := by
    rw [hD, conjTranspose_sub, masked_real_adj, masked_diag_adj, ← Matrix.transpose_map, hY,
        mul_smul, two_smul]
    abel
  have hu' : IsUnit Dᴴ.det := by rw [Matrix.det_conjTranspose]; exact hu.star
  have hres : D⁻¹ - (Dᴴ)⁻¹ = D⁻¹ * (Dᴴ - D) * (Dᴴ)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hu, one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu', mul_one]
  have hZH : Zᴴ - Z = (2 * Complex.I) • Matrix.diagonal (fun x => (σ x : ℂ)) +
      B.map (fun r => (r : ℂ)) * (D⁻¹ - (Dᴴ)⁻¹) * (B.map (fun r => (r : ℂ)))ᵀ := by
    have h1 : (B.map (fun r => (r : ℂ)) * D⁻¹ * (B.map (fun r => (r : ℂ)))ᵀ)ᴴ =
        B.map (fun r => (r : ℂ)) * (Dᴴ)⁻¹ * (B.map (fun r => (r : ℂ)))ᵀ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, ← masked_real_adj B,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hZ, conjTranspose_sub, conjTranspose_sub, h1, masked_real_adj, masked_diag_adj, ←
        Matrix.transpose_map, hX,
      Matrix.mul_sub, Matrix.sub_mul, mul_smul, two_smul]
    abel
  have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [hZH, hres, hDD, smul_add, smul_smul, inv_mul_cancel₀ h2I, one_smul, conjTranspose_mul,
    conjTranspose_nonsing_inv, masked_real_adj]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ h2I, one_smul,
    Matrix.mul_assoc]

private theorem masked_diag_psd {α : Type*} [Fintype α] [DecidableEq α] {σ : α → ℝ}
    (h : ∀ x, 0 ≤ σ x) :
    (Matrix.diagonal fun x => (σ x : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun x => by
    change (0 : ℂ) ≤ (σ x : ℂ)
    exact_mod_cast h x

/-- A source in the eliminated part is dominated by the dissipation. -/
private theorem masked_passive_out (σ : ι → ℝ) (hσ : ∀ x, 0 ≤ σ x) (a : ρ → ℝ) (ha : ∀ x, 0 ≤ a x)
    (M : Matrix ι ρ ℂ) (x : ρ) (g : ι → ℂ) (hg : ∀ i, g i = -(M i x * (Real.sqrt (a x) : ℂ))) :
    (Matrix.diagonal (fun x => (σ x : ℂ)) + M * Matrix.diagonal (fun x => (a x : ℂ)) * Mᴴ -
      vecMulVec g (star g)).PosSemidef := by
  have h1 : Matrix.diagonal (fun x => (σ x : ℂ)) + M * Matrix.diagonal (fun x => (a x : ℂ)) * Mᴴ -
      vecMulVec g (star g) = Matrix.diagonal (fun x => (σ x : ℂ)) +
        M * Matrix.diagonal (fun y => ((if y = x then 0 else a y : ℝ) : ℂ)) * Mᴴ := by
    rw [add_sub_assoc]
    congr 1
    ext i j
    have hs : ((Real.sqrt (a x) : ℝ) : ℂ) * ((Real.sqrt (a x) : ℝ) : ℂ) = (a x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha x)]
    rw [Matrix.sub_apply, vecMulVec_apply, Matrix.mul_apply, Matrix.mul_apply, Pi.star_apply, hg,
      hg]
    simp only [Matrix.mul_diagonal, conjTranspose_apply, RCLike.star_def, map_neg, map_mul,
      Complex.conj_ofReal]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase (a := x) _ (fun y => M i y * ((if y = x then 0 else a y : ℝ) : ℂ) *
        (starRingEnd ℂ) (M j y)) (Finset.mem_univ x)]
    have h2 : ∑ y ∈ Finset.univ.erase x, M i y * (a y : ℂ) * (starRingEnd ℂ) (M j y) =
        ∑ y ∈ Finset.univ.erase x, M i y * ((if y = x then 0 else a y : ℝ) : ℂ) *
          (starRingEnd ℂ) (M j y) := Finset.sum_congr rfl fun y hy => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hy)]
    rw [h2, ite_eq_left rfl, Complex.ofReal_zero]
    linear_combination (-(M i x * (starRingEnd ℂ) (M j x))) * hs
  rw [h1]
  exact (masked_diag_psd hσ).add ((masked_diag_psd fun y => by
    split_ifs <;> [exact le_rfl; exact ha y]).mul_mul_conjTranspose_same M)

/-- A source at a retained site is dominated by the dissipation. -/
private theorem masked_passive_in (σ : ι → ℝ) (hσ : ∀ x, 0 ≤ σ x) (a : ρ → ℝ) (ha : ∀ x, 0 ≤ a x)
    (M : Matrix ι ρ ℂ) (x : ι) :
    (Matrix.diagonal (fun x => (σ x : ℂ)) + M * Matrix.diagonal (fun x => (a x : ℂ)) * Mᴴ -
      vecMulVec (Pi.single x ((Real.sqrt (σ x) : ℝ) : ℂ))
        (star (Pi.single x ((Real.sqrt (σ x) : ℝ) : ℂ)))).PosSemidef := by
  have h1 : Matrix.diagonal (fun x => (σ x : ℂ)) + M * Matrix.diagonal (fun x => (a x : ℂ)) * Mᴴ -
      vecMulVec (Pi.single x ((Real.sqrt (σ x) : ℝ) : ℂ))
        (star (Pi.single x ((Real.sqrt (σ x) : ℝ) : ℂ))) =
      Matrix.diagonal (fun y => ((if y = x then 0 else σ y : ℝ) : ℂ)) +
        M * Matrix.diagonal (fun x => (a x : ℂ)) * Mᴴ := by
    rw [add_sub_right_comm]
    congr 1
    ext i j
    have hs : ((Real.sqrt (σ x) : ℝ) : ℂ) * ((Real.sqrt (σ x) : ℝ) : ℂ) = (σ x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ x)]
    rw [Matrix.sub_apply, vecMulVec_apply, Pi.star_apply]
    by_cases hi : i = x
    · by_cases hj : j = x
      · subst hi; subst hj
        simp [hs]
      · have : i ≠ j := fun h => hj (h ▸ hi)
        simp [Matrix.diagonal_apply_ne _ this, hj]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [Matrix.diagonal_apply_ne _ hij, hi]
  rw [h1]
  exact (masked_diag_psd fun y => by split_ifs <;> [exact le_rfl; exact hσ y]).add
    ((masked_diag_psd ha).mul_mul_conjTranspose_same M)

end Passive

section Hop

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- A coordinate of the core and its two neighbours stay inside the tile. -/
private theorem masked_core_coord {rc : ℕ} (hroom : rc + 1 ≤ b / 2 * q ∧ b / 2 * q + rc + 2 ≤ b * q)
    {p : Fin (b * q) × Fin (b * q)} (hp : p ∈ tileSquare b q rc) :
    (1 ≤ p.1.val ∧ p.1.val + 1 < b * q) ∧ (1 ≤ p.2.val ∧ p.2.val + 1 < b * q) := by
  have hc : ((tileCtr b q).1.val : ℤ) = (b / 2 * q : ℕ) ∧
      ((tileCtr b q).2.val : ℤ) = (b / 2 * q : ℕ) := by
    unfold tileCtr
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt masked_ctr_lt, and_self]
  simp only [tileSquare, Set.mem_ofPred_eq] at hp
  rw [hc.1, hc.2] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [abs_le] at h1 h2
  omega

/-- From a site of the core one hops to sites of the same tile, as in the square. -/
private theorem masked_hop_core {rc : ℕ} (hroom : rc + 1 ≤ b / 2 * q ∧ b / 2 * q + rc + 2 ≤ b * q)
    (c : Site m) {p : Fin (b * q) × Fin (b * q)} (hp : p ∈ tileSquare b q rc) :
    (∀ p', (Anderson2D.hopping (b * m * q)).map Complex.re (masked_Site b q m c p)
        (masked_Site b q m c p') = tileHop (b * q) p p') ∧
      ∀ x ∉ Set.range (masked_Site b q m c), (Anderson2D.hopping (b * m * q)).map Complex.re
        (masked_Site b q m c p) x = 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := masked_core_coord hroom hp
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := p
  simp only at h1 h2 h3 h4
  have n1 : masked_Site b q m c (⟨p1, hp1⟩, ⟨p2, hp2⟩) + (1, 0) =
      masked_Site b q m c (⟨p1 + 1, h2⟩, ⟨p2, hp2⟩) := by
    unfold masked_Site
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]; push_cast; ring
    · simp only [Prod.snd_add, add_zero]
  have n2 : masked_Site b q m c (⟨p1, hp1⟩, ⟨p2, hp2⟩) - (1, 0) =
      masked_Site b q m c (⟨p1 - 1, by omega⟩, ⟨p2, hp2⟩) := by
    unfold masked_Site
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub]; push_cast [Nat.cast_sub h1]; ring
    · simp only [Prod.snd_sub, sub_zero]
  have n3 : masked_Site b q m c (⟨p1, hp1⟩, ⟨p2, hp2⟩) + (0, 1) =
      masked_Site b q m c (⟨p1, hp1⟩, ⟨p2 + 1, h4⟩) := by
    unfold masked_Site
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, add_zero]
    · simp only [Prod.snd_add]; push_cast; ring
  have n4 : masked_Site b q m c (⟨p1, hp1⟩, ⟨p2, hp2⟩) - (0, 1) =
      masked_Site b q m c (⟨p1, hp1⟩, ⟨p2 - 1, by omega⟩) := by
    unfold masked_Site
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, sub_zero]
    · simp only [Prod.snd_sub]; push_cast [Nat.cast_sub h3]; ring
  constructor
  · intro p'
    obtain ⟨⟨p1', hp1'⟩, ⟨p2', hp2'⟩⟩ := p'
    simp only [Anderson2D.hopping, Matrix.map_apply, Matrix.of_apply, n1, n2, n3, n4,
      (masked_site_injective c).eq_iff, tileHop, Prod.mk.injEq, Fin.mk.injEq]
    have hk : ((if p1' = p1 + 1 ∧ p2' = p2 then (1 : ℂ) else 0) +
        (if p1' = p1 - 1 ∧ p2' = p2 then 1 else 0) + (if p1' = p1 ∧ p2' = p2 + 1 then 1 else 0) +
          if p1' = p1 ∧ p2' = p2 - 1 then 1 else 0) =
        if |(p1 : ℤ) - p1'| + |(p2 : ℤ) - p2'| = 1 then 1 else 0 := by
      have e1 : |(p1 : ℤ) - p1'| + |(p2 : ℤ) - p2'| = 1 ↔
          (p1' = p1 + 1 ∧ p2' = p2) ∨ (p1' = p1 - 1 ∧ p2' = p2) ∨ (p1' = p1 ∧ p2' = p2 + 1) ∨
            (p1' = p1 ∧ p2' = p2 - 1) := by
        rcases abs_cases ((p1 : ℤ) - p1') with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rcases abs_cases ((p2 : ℤ) - p2') with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
      by_cases a1 : p1' = p1 + 1 ∧ p2' = p2
      · rw [ite_eq_left a1, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (e1.2 (Or.inl a1))]; norm_num
      by_cases a2 : p1' = p1 - 1 ∧ p2' = p2
      · rw [ite_eq_right a1, ite_eq_left a2, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (e1.2 (Or.inr (Or.inl a2)))]; norm_num
      by_cases a3 : p1' = p1 ∧ p2' = p2 + 1
      · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left a3, ite_eq_right (by omega),
          ite_eq_left (e1.2 (Or.inr (Or.inr (Or.inl a3))))]; norm_num
      by_cases a4 : p1' = p1 ∧ p2' = p2 - 1
      · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_left a4,
          ite_eq_left (e1.2 (Or.inr (Or.inr (Or.inr a4))))]; norm_num
      rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_right a4, ite_eq_right
        (fun h => by rcases e1.1 h with h | h | h | h <;> contradiction)]; norm_num
    rw [hk]
    split_ifs <;> simp
  · intro x hx
    have hne : ∀ p', x ≠ masked_Site b q m c p' := fun p' h => hx ⟨p', h.symm⟩
    simp only [Anderson2D.hopping, Matrix.map_apply, Matrix.of_apply, n1, n2, n3, n4, hne,
      ite_false, add_zero, Complex.zero_re]

private theorem masked_hop_symm (L : ℕ) [NeZero L] : ((Anderson2D.hopping L).map Complex.re)ᵀ =
    (Anderson2D.hopping L).map Complex.re := by
  have h := physHam_symm (ncp := 0) (N := L) 0 (fun _ => 0) ∅ (fun _ => 0)
  simpa [physHam, torusHam] using h

private theorem masked_tileHop_symm (P : ℕ) : (tileHop P)ᵀ = tileHop P := by
  ext x y
  simp only [tileHop, Matrix.transpose_apply, Matrix.of_apply]
  rw [abs_sub_comm (y.1 : ℤ), abs_sub_comm (y.2 : ℤ)]

end Hop

end

/-! ### Elimination of the other tiles -/

section

open scoped ComplexOrder

section Exterior

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

private theorem masked_arg_apply {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ)
    (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) : scatArg H a E 0 x y =
      (H x y : ℂ) - if x = y then (E : ℂ) + Complex.I * (a x : ℂ) else 0 := by
  unfold scatArg
  by_cases h : x = y
  · subst h; simp; ring
  · simp [h, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- The hopping between two tiles positions and the sites off the tile `c`. -/
def masked_HopOut (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (c : Site m) :
    Matrix (Fin (b * q) × Fin (b * q)) ↥(Set.range (masked_Site b q m c))ᶜ ℝ :=
  ((Anderson2D.hopping (b * m * q)).map Complex.re).submatrix (masked_Site b q m c) Subtype.val

/-- The pencil off the tile `c`. -/
def masked_Out (s : TileScale) (τ : ℝ) {t : Tile b q} (spec dsp : Site (b * m * q) → ℝ)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) (c : Site m) :
    Matrix ↥(Set.range (masked_Site b q m c))ᶜ ↥(Set.range (masked_Site b q m c))ᶜ ℂ :=
  (scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0).submatrix Subtype.val
    Subtype.val

open Classical in
/-- The exterior term of the tile `c` after elimination of the other tiles. -/
def masked_Z (s : TileScale) (τ : ℝ) {t : Tile b q} (spec dsp : Site (b * m * q) → ℝ)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) (c : Site m) :
    Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ :=
  (((Anderson2D.hopping (b * m * q)).map Complex.re).submatrix (masked_Site b q m c)
      (masked_Site b q m c) - tileHop (b * q) +
        Matrix.diagonal (dsp ∘ masked_Site b q m c)).map (fun r => (r : ℂ)) -
    Complex.I • Matrix.diagonal (fun p => (spec (masked_Site b q m c p) : ℂ)) -
    (masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹ *
      ((masked_HopOut b q m c).map (fun r => (r : ℂ)))ᵀ

open Classical in
/-- The source at the tile `c` of the channel at the site `u`. -/
def masked_Src (s : TileScale) (τ : ℝ) {t : Tile b q} (spec dsp : Site (b * m * q) → ℝ)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) (c : Site m)
    (u : Site (b * m * q)) : Fin (b * q) × Fin (b * q) → ℂ :=
  if h : u ∈ (Set.range (masked_Site b q m c))ᶜ then fun p =>
    -(((masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹) p
      ⟨u, h⟩
      *
      ((Real.sqrt (masked_Abs s τ spec R P v u) : ℝ) : ℂ))
  else Pi.single (tilePos b q m u) ((Real.sqrt (spec u) : ℝ) : ℂ)

variable {s : TileScale} {τ : ℝ} {t : Tile b q} {spec dsp : Site (b * m * q) → ℝ}
  {R : Finset (Site m)} {P : Finset (Site m × Fin n)}

theorem masked_ham_apply (v : Site m → masked_Red t n) (x y : Site (b * m * q)) :
    masked_Ham s dsp R P v x y = (Anderson2D.hopping (b * m * q)).map Complex.re x y +
      if x = y then (v (tileOf b q m x)).1.2.2 (tilePos b q m x) / Real.sqrt s.M +
        atCentres b q m (masked_Shift R P v) x + dsp x else 0 := by
  unfold masked_Ham torusHam
  by_cases h : x = y
  · subst h
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq, ite_eq_left rfl]
    rfl
  · rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ h, ite_eq_right h]

private theorem masked_tileOf_out {c : Site m} {x : Site (b * m * q)}
    (hx : x ∉ Set.range (masked_Site b q m c)) : tileOf b q m x ≠ c := fun h =>
  hx ⟨tilePos b q m x, by rw [← h, masked_site_tile]⟩

private theorem masked_shift_other (v : Site m → masked_Red t n) {c c' : Site m} (h : c' ≠ c)
    (z : masked_Red t n) : masked_Shift R P (Function.update v c z) c' = masked_Shift R P v c' := by
  unfold masked_Shift; rw [Function.update_of_ne h]

private theorem masked_str_other (v : Site m → masked_Red t n) {c c' : Site m} (h : c' ≠ c)
    (z : masked_Red t n) : masked_Str s τ R P (Function.update v c z) c' = masked_Str s τ R P v c'
      :=
      by
  unfold masked_Str; rw [Function.update_of_ne h]

private theorem masked_abs_other (v : Site m → masked_Red t n) {c : Site m} (z : masked_Red t n)
    {x : Site (b * m * q)} (hx : x ∉ Set.range (masked_Site b q m c)) :
    masked_Abs s τ spec R P (Function.update v c z) x = masked_Abs s τ spec R P v x := by
  unfold masked_Abs atCentres
  simp only [Pi.add_apply, masked_str_other v (masked_tileOf_out hx)]

/-- The pencil off a tile does not depend on the tile. -/
private theorem masked_out_other (v : Site m → masked_Red t n) (c : Site m) (z : masked_Red t n) :
    masked_Out s τ spec dsp R P (Function.update v c z) c = masked_Out s τ spec dsp R P v c := by
  ext x y
  have hx := masked_tileOf_out x.property
  unfold masked_Out
  rw [submatrix_apply, submatrix_apply, masked_arg_apply, masked_arg_apply,
    masked_abs_other v z x.property, masked_ham_apply, masked_ham_apply, Function.update_of_ne hx]
  congr 3
  unfold atCentres
  simp only [masked_shift_other v hx]

private theorem masked_Z_other (v : Site m → masked_Red t n) (c : Site m) (z : masked_Red t n) :
    masked_Z s τ spec dsp R P (Function.update v c z) c = masked_Z s τ spec dsp R P v c := by
  unfold masked_Z; rw [masked_out_other]

private theorem masked_src_other (v : Site m → masked_Red t n) (c : Site m) (z : masked_Red t n)
    (u : Site (b * m * q)) :
    masked_Src s τ spec dsp R P (Function.update v c z) c u = masked_Src s τ spec dsp R P v c u :=
      by
  unfold masked_Src
  split_ifs with h
  · rw [masked_out_other, masked_abs_other v z h]
  · rfl

/-- The additional strengths and shifts vanish on the cores of the tiles. -/
def masked_OffCore (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (rc : ℕ)
    (f : Site (b * m * q) → ℝ) : Prop :=
  ∀ x, tilePos b q m x ∈ tileSquare b q rc → f x = 0

theorem masked_ctr_core (rc : ℕ) : tileCtr b q ∈ tileSquare b q rc := by
  simp only [tileSquare, Set.mem_ofPred_eq, sub_self, abs_zero]
  exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

private theorem masked_atCentres_site (f : Site m → ℝ) (c : Site m) (p : Fin (b * q) × Fin (b * q))
    :
    atCentres b q m f (masked_Site b q m c p) = if p = tileCtr b q then f c else 0 := by
  unfold atCentres; rw [masked_tilePos_site, masked_tileOf_site]

open Classical in
/-- The inverse of a state in the row of the tile `c` (§47.1). -/
private theorem masked_local (v : Site m → masked_Red t n)
    (c : Site m) (hD : IsUnit (masked_Out s τ spec dsp R P v c).det) :
    let G := localG s (v c).1.2.2 (masked_Shift R P v c) (masked_Str s τ R P v c)
      (masked_Z s τ spec dsp R P v c)
    (∀ p p', scatResolvent (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0
      (masked_Site b q m c p) (masked_Site b q m c p') = G p p') ∧
    ∀ p (x : ↥(Set.range (masked_Site b q m c))ᶜ), scatResolvent (masked_Ham s dsp R P v)
      (masked_Abs s τ spec R P v) s.E 0 (masked_Site b q m c p) x =
        -∑ j, G p j * ((masked_HopOut b q m c).map (fun r => (r : ℂ)) *
          (masked_Out s τ spec dsp R P v c)⁻¹) j x := by
  intro G
  have hB : (scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0).submatrix
      (masked_Site b q m c) (Subtype.val : ↥(Set.range (masked_Site b q m c))ᶜ → _) =
      (masked_HopOut b q m c).map (fun r => (r : ℂ)) := by
    ext p x
    have hne : masked_Site b q m c p ≠ x := fun h => x.property ⟨p, h⟩
    rw [submatrix_apply, masked_arg_apply, masked_ham_apply, ite_eq_right hne, ite_eq_right hne,
      add_zero, sub_zero]
    rfl
  have hB' : (scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0).submatrix
      (Subtype.val : ↥(Set.range (masked_Site b q m c))ᶜ → _) (masked_Site b q m c) =
      ((masked_HopOut b q m c).map (fun r => (r : ℂ)))ᵀ := by
    ext x p
    have hne : (x : Site (b * m * q)) ≠ masked_Site b q m c p := fun h => x.property ⟨p, h.symm⟩
    rw [submatrix_apply, masked_arg_apply, masked_ham_apply, ite_eq_right hne, ite_eq_right hne,
      add_zero, sub_zero]
    have := congrFun (congrFun (masked_hop_symm (b * m * q)) (masked_Site b q m c p)) x
    rw [Matrix.transpose_apply] at this
    rw [this]
    rfl
  have hin : (scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0).submatrix
      (masked_Site b q m c) (masked_Site b q m c) -
      (masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹ *
        ((masked_HopOut b q m c).map (fun r => (r : ℂ)))ᵀ =
      (tileHop (b * q) + Matrix.diagonal fun i => (v c).1.2.2 i / Real.sqrt s.M +
        if i = tileCtr b q then masked_Shift R P v c else 0).map (fun r => (r : ℂ)) -
          (s.E : ℂ) • 1 - Complex.I • Matrix.diagonal (fun i => if i = tileCtr b q then
            (masked_Str s τ R P v c : ℂ) else 0) + masked_Z s τ spec dsp R P v c := by
    unfold masked_Z
    generalize (masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹
        *
        ((masked_HopOut b q m c).map (fun r => (r : ℂ)))ᵀ = W
    ext p p'
    by_cases h : p = p'
    · subst h
      simp only [Matrix.sub_apply, Matrix.add_apply, submatrix_apply, masked_arg_apply,
        masked_ham_apply, ite_true, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, masked_tileOf_site, masked_tilePos_site, smul_eq_mul,
        Function.comp_apply, masked_Abs, Pi.add_apply, masked_atCentres_site]
      split_ifs <;> push_cast <;> ring
    · have h' : masked_Site b q m c p ≠ masked_Site b q m c p' := fun h' =>
        h (masked_site_injective c h')
      simp only [Matrix.sub_apply, Matrix.add_apply, submatrix_apply, masked_arg_apply,
        masked_ham_apply, h', ite_false, Matrix.map_apply, Matrix.smul_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      push_cast
      ring
  have key : ∀ p p', scatResolvent (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0
      (masked_Site b q m c p) (masked_Site b q m c p') = G p p' := by
    intro p p'
    rw [scatResolvent_eq, masked_schur (masked_Site b q m c) (masked_site_injective c) _ hD, hB,
        hB']
    change ((scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0).submatrix
      (masked_Site b q m c) (masked_Site b q m c) -
      (masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹ *
        ((masked_HopOut b q m c).map (fun r => (r : ℂ)))ᵀ)⁻¹ p p' = _
    rw [hin]
    rfl
  refine ⟨key, fun p x => ?_⟩
  have h2 := masked_schur_row (masked_Site b q m c) (masked_site_injective c)
    (scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0)
    (masked_Out s τ spec dsp R P v c) (fun _ _ => rfl) hD G (fun i j => by
      rw [← scatResolvent_eq]; exact key i j) p x
  rw [hB] at h2
  rw [scatResolvent_eq]
  exact h2

/-- The exterior term and the sources of a state are admissible (§47.1, §60.4). -/
private theorem masked_isExterior (hroom : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hspec : masked_OffCore b q m s.rc spec) (hdsp : masked_OffCore b q m s.rc dsp)
    (v : Site m → masked_Red t n) (c : Site m) (hD : IsUnit (masked_Out s τ spec dsp R P v c).det)
    (h0 : ∀ x, 0 ≤ spec x) (ha : ∀ x, 0 ≤ masked_Abs s τ spec R P v x) (u : Site (b * m * q))
    (hu : u ≠ centreSite b q m c) :
    IsExterior s (masked_Z s τ spec dsp R P v c) (masked_Src s τ spec dsp R P v c u) := by
  classical
  have hhop := masked_hop_symm (b * m * q)
  have hhop' : ∀ x y, (Anderson2D.hopping (b * m * q)).map Complex.re x y =
      (Anderson2D.hopping (b * m * q)).map Complex.re y x := fun x y => by
    have := congrFun (congrFun hhop y) x
    rwa [Matrix.transpose_apply] at this
  set X : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℝ :=
    ((Anderson2D.hopping (b * m * q)).map Complex.re).submatrix (masked_Site b q m c)
      (masked_Site b q m c) - tileHop (b * q) + Matrix.diagonal (dsp ∘ masked_Site b q m c) with hX
  have hXs : Xᵀ = X := by
    rw [hX, transpose_add, transpose_sub, masked_tileHop_symm, Matrix.diagonal_transpose,
      transpose_submatrix, hhop]
  set Y : Matrix ↥(Set.range (masked_Site b q m c))ᶜ ↥(Set.range (masked_Site b q m c))ᶜ ℝ :=
    (masked_Ham s dsp R P v).submatrix Subtype.val Subtype.val - s.E • 1 with hY
  have hYs : Yᵀ = Y := by
    rw [hY, transpose_sub, transpose_smul, transpose_one, transpose_submatrix, masked_ham_symm]
  have hDe : masked_Out s τ spec dsp R P v c = Y.map (fun r => (r : ℂ)) -
      Complex.I • Matrix.diagonal fun x : ↥(Set.range (masked_Site b q m c))ᶜ =>
        ((masked_Abs s τ spec R P v x : ℝ) : ℂ) := by
    ext x y
    unfold masked_Out
    rw [submatrix_apply, masked_arg_apply]
    by_cases h : x = y
    · subst h; simp [hY]; ring
    · have h' : (x : Site (b * m * q)) ≠ y := fun h' => h (Subtype.ext h')
      simp [hY, h', Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hZ : masked_Z s τ spec dsp R P v c = X.map (fun r => (r : ℂ)) -
      Complex.I • Matrix.diagonal (fun p => (spec (masked_Site b q m c p) : ℂ)) -
      (masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹ *
        ((masked_HopOut b q m c).map (fun r => (r : ℂ)))ᵀ := rfl
  have hdis := masked_dissipation X hXs (fun p => spec (masked_Site b q m c p))
    (masked_HopOut b q m c) Y hYs (fun x => masked_Abs s τ spec R P v x) _ hDe hD _ hZ
  have hDs : (masked_Out s τ spec dsp R P v c)ᵀ = masked_Out s τ spec dsp R P v c := by
    rw [hDe, transpose_sub, transpose_smul, Matrix.diagonal_transpose, ← Matrix.transpose_map, hYs]
  have hBcore : ∀ p ∈ tileSquare b q s.rc, ∀ x, masked_HopOut b q m c p x = 0 := fun p hp x =>
    (masked_hop_core hroom c hp).2 x x.property
  refine ⟨?_, fun p hp p' => ?_, fun p hp => ?_, ?_⟩
  · rw [hZ, transpose_sub, transpose_sub, transpose_smul, Matrix.diagonal_transpose,
      ← Matrix.transpose_map, hXs, transpose_mul, transpose_mul, transpose_transpose,
      Matrix.transpose_nonsing_inv, hDs, Matrix.mul_assoc]
  · have h1 : ((masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹
        *
        ((masked_HopOut b q m c).map (fun r => (r : ℂ)))ᵀ) p p' = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by rw [Matrix.map_apply, hBcore p hp x]; simp
    have h2 : spec (masked_Site b q m c p) = 0 := hspec _ (by rwa [masked_tilePos_site])
    have h3 : dsp (masked_Site b q m c p) = 0 := hdsp _ (by rwa [masked_tilePos_site])
    have h4 : X p p' = 0 := by
      rw [hX, Matrix.add_apply, Matrix.sub_apply, submatrix_apply, (masked_hop_core hroom c hp).1,
        sub_self, zero_add]
      by_cases h : p = p'
      · subst h; rw [Matrix.diagonal_apply_eq, Function.comp_apply, h3]
      · exact Matrix.diagonal_apply_ne _ h
    rw [hZ, Matrix.sub_apply, Matrix.sub_apply, h1, Matrix.map_apply, h4, Matrix.smul_apply]
    by_cases h : p = p'
    · subst h; rw [Matrix.diagonal_apply_eq, h2]; simp
    · rw [Matrix.diagonal_apply_ne _ h]; simp
  · unfold masked_Src
    split_ifs with h
    · have : ((masked_HopOut b q m c).map (fun r => (r : ℂ)) *
          (masked_Out s τ spec dsp R P v c)⁻¹) p ⟨u, h⟩ = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ => by rw [Matrix.map_apply, hBcore p hp x]; simp
      dsimp only
      rw [this, zero_mul, neg_zero]
    · by_cases hp' : p = tilePos b q m u
      · subst hp'
        rw [Pi.single_eq_same, hspec u hp, Real.sqrt_zero, Complex.ofReal_zero]
      · exact Pi.single_eq_of_ne hp' _
  · rw [hdis]
    by_cases h : u ∈ (Set.range (masked_Site b q m c))ᶜ
    · exact masked_passive_out (fun p => spec (masked_Site b q m c p)) (fun p => h0 _)
        (fun x : ↥(Set.range (masked_Site b q m c))ᶜ => masked_Abs s τ spec R P v x) (fun x => ha _)
        ((masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹)
        ⟨u, h⟩ (masked_Src s τ spec dsp R P v c u) fun p => by unfold masked_Src; rw
          [dite_eq_left h]
    · have hu' : u ∈ Set.range (masked_Site b q m c) := not_not.1 h
      obtain ⟨p, rfl⟩ := hu'
      have hsrc : masked_Src s τ spec dsp R P v c (masked_Site b q m c p) =
          Pi.single p ((Real.sqrt (spec (masked_Site b q m c p)) : ℝ) : ℂ) := by
        unfold masked_Src; rw [dite_eq_right h, masked_tilePos_site]
      rw [hsrc]
      exact masked_passive_in (fun p => spec (masked_Site b q m c p)) (fun p => h0 _)
        (fun x : ↥(Set.range (masked_Site b q m c))ᶜ => masked_Abs s τ spec R P v x) (fun x => ha _)
        ((masked_HopOut b q m c).map (fun r => (r : ℂ)) * (masked_Out s τ spec dsp R P v c)⁻¹) p

/-- The entries of a state in the row of a marked contact in terms of the local inverse. -/
private theorem masked_entry (hspec : masked_OffCore b q m s.rc spec)
    (v : Site m → masked_Red t n) (c : Site m) (hD : IsUnit (masked_Out s τ spec dsp R P v c).det)
    (ha : 0 ≤ masked_Str s τ R P v c) :
    let G := localG s (v c).1.2.2 (masked_Shift R P v c) (masked_Str s τ R P v c)
      (masked_Z s τ spec dsp R P v c)
    masked_Cst s τ spec dsp R P v (centreSite b q m c) (centreSite b q m c) =
        1 + 2 * Complex.I * (masked_Str s τ R P v c : ℂ) * G (tileCtr b q) (tileCtr b q) ∧
      ∀ u ≠ centreSite b q m c, ‖masked_Cst s τ spec dsp R P v (centreSite b q m c) u‖ ^ 2 =
        4 * masked_Str s τ R P v c *
          ‖∑ j, G (tileCtr b q) j * masked_Src s τ spec dsp R P v c u j‖ ^ 2 := by
  classical
  intro G
  obtain ⟨h1, h2⟩ := masked_local (dsp := dsp) (R := R) (P := P) (spec := spec) (τ := τ) v c hD
  have hsc : spec (centreSite b q m c) = 0 := hspec _ (by
    rw [masked_centre, masked_tilePos_site]; exact masked_ctr_core _)
  have hac : masked_Abs s τ spec R P v (centreSite b q m c) = masked_Str s τ R P v c := by
    unfold masked_Abs
    rw [Pi.add_apply, masked_atCentres_centre, hsc, add_zero]
  have hsq : ((Real.sqrt (masked_Str s τ R P v c) : ℝ) : ℂ) *
      ((Real.sqrt (masked_Str s τ R P v c) : ℝ) : ℂ) = (masked_Str s τ R P v c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  constructor
  · unfold masked_Cst
    rw [masked_scat_apply, Matrix.one_apply_eq, hac, masked_centre, h1]
    linear_combination (2 * Complex.I * G (tileCtr b q) (tileCtr b q)) * hsq
  · intro u hu
    have hsum : scatResolvent (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0
        (centreSite b q m c) u * ((Real.sqrt (masked_Abs s τ spec R P v u) : ℝ) : ℂ) =
        ∑ j, G (tileCtr b q) j * masked_Src s τ spec dsp R P v c u j := by
      unfold masked_Src
      split_ifs with h
      · rw [masked_centre, h2 (tileCtr b q) ⟨u, h⟩, neg_mul, Finset.sum_mul,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      · have hu' : u ∈ Set.range (masked_Site b q m c) := not_not.1 h
        obtain ⟨p, rfl⟩ := hu'
        have hp : p ≠ tileCtr b q := fun h => hu (by rw [masked_centre, h])
        have hau : masked_Abs s τ spec R P v (masked_Site b q m c p) = spec (masked_Site b q m c p)
            :=
            by
          unfold masked_Abs
          rw [Pi.add_apply, masked_atCentres_site, ite_eq_right hp, zero_add]
        rw [masked_centre, h1, masked_tilePos_site, hau, Finset.sum_eq_single p]
        · rw [Pi.single_eq_same]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, mul_zero]
        · exact fun h => absurd (Finset.mem_univ p) h
    unfold masked_Cst
    rw [masked_scat_apply, Matrix.one_apply_ne hu.symm, zero_add, hac, mul_assoc, hsum, norm_mul,
      norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha]
    norm_num

end Exterior

end

/-! ### Laws on one tile -/

section

open scoped ComplexOrder

/-- The image of a product law under an injective choice of coordinates is the product law. -/
theorem masked_pi_comp {α γ β : Type*} [Fintype α] [Fintype γ] [MeasurableSpace β]
    (μ : α → Measure β) [∀ a, IsProbabilityMeasure (μ a)] (f : γ → α) (hf : Function.Injective f) :
    MeasurePreserving (fun (x : α → β) c => x (f c)) (Measure.pi μ) (Measure.pi fun c => μ (f c))
      := by
  classical
  have hm : Measurable fun (x : α → β) (c : γ) => x (f c) :=
    Measurable.of_eval fun c => measurable_pi_apply (f c)
  refine ⟨hm, (Measure.pi_eq fun B hB => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hB)]
  set C : α → Set β := fun a => ⋂ c, ⋂ (_ : f c = a), B c with hC
  have hpre : (fun (x : α → β) (c : γ) => x (f c)) ⁻¹' Set.univ.pi B = Set.univ.pi C := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, hC, Set.mem_iInter]
    exact ⟨fun h a c hc => hc ▸ h c, fun h c => h (f c) c rfl⟩
  rw [hpre, Measure.pi_pi]
  refine (Fintype.prod_of_injective f hf _ _ (fun a ha => ?_) fun c => ?_).symm
  · have : C a = Set.univ := Set.eq_univ_of_forall fun y =>
      Set.mem_iInter₂.2 fun c hc => absurd ⟨c, hc⟩ ha
    rw [this, measure_univ]
  · have : C (f c) = B c := by
      ext y
      simp only [hC, Set.mem_iInter]
      exact ⟨fun h => h c rfl, fun h c' hc' => hf hc' ▸ h⟩
    rw [this]

section TileLaws

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

/-- The sum of the shifts of the closed pieces. -/
private theorem masked_closed_sum (hχ : IsShiftCutoff χ) (K : Finset (Fin n)) (r₀ b₀ : ℝ) :
    MeasurePreserving (fun y : Option (Fin n) → ℝ => ∑ k, if k ∈ K then y (some k) else 0)
      (Measure.pi fun κ : Option (Fin n) => shiftLaw χ A (κ.elim r₀ fun _ => b₀).toNNReal)
      (partialShift χ A b₀ K.card) := by
  have hprob := fun b => masked_shift_prob hχ A b
  let e : Fin K.card ≃ K := K.equivFin.symm
  have hf : Function.Injective fun i : Fin K.card => (some (e i).val : Option (Fin n)) :=
    fun i j h => e.injective (Subtype.ext (Option.some.inj h))
  have h1 := masked_pi_comp (fun κ : Option (Fin n) =>
    shiftLaw χ A (κ.elim r₀ fun _ => b₀).toNNReal) _ hf
  have h2 : MeasurePreserving (fun y : Fin K.card → ℝ => ∑ k, y k)
      (Measure.pi fun _ : Fin K.card => shiftLaw χ A b₀.toNNReal) (partialShift χ A b₀ K.card) :=
    ⟨by fun_prop, rfl⟩
  have h3 := h2.comp h1
  convert h3 using 1
  funext y
  simp only [Function.comp_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_coe_sort K, ← e.sum_comp]

/-- A mean over one tile that sees marked tiles only. -/
private theorem masked_law_marked (ht : t.IsTileLaw s) {g : t.Sample → ℝ} (hg : Measurable g)
    {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (h0 : ∀ x, x.1 ≠ 1 → g x = 0) :
    ∫ x, g x ∂t.law s ν = s.p * ∫ w, g (1, w) ∂t.present := by
  have hpr := ht.prior
  have hpres : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have hlate : IsProbabilityMeasure ((tileGauss (b * q)).withDensity t.lateIn) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ht.mass_late.1]⟩
  have habs : IsFiniteMeasure ((tileGauss (b * q)).withDensity (t.absent s ν)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_)
    refine (lintegral_mono fun x => (tsub_le_self : t.absent s ν x ≤ 1)).trans ?_
    simp
  have hint : ∀ μ : Measure t.Sample, IsFiniteMeasure μ → Integrable g μ := fun μ _ =>
    masked_integrable hg hC
  have hz : ∀ (i : Fin 3) (μ : Measure (t.Lab × TileField (b * q))) [IsFiniteMeasure μ],
      ∫ x, g x ∂(Measure.dirac i).prod μ = ∫ w, g (i, w) ∂μ := fun i μ _ => by
    rw [integral_prod _ (hint _ inferInstance), integral_dirac]
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal s.p • t.present) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal s.p' •
      t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold Tile.law
  rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
    integral_add_measure (hint _ inferInstance) (hint _ inferInstance), hz, hz, hz,
    integral_smul_measure, ENNReal.toReal_ofReal ht.p_pos.le]
  have h2 : ∀ w, g (2, w) = 0 := fun w => h0 (2, w) (show (2 : Fin 3) ≠ 1 by decide)
  have h3 : ∀ w, g (0, w) = 0 := fun w => h0 (0, w) (show (0 : Fin 3) ≠ 1 by decide)
  simp only [h2, h3, integral_zero, add_zero, smul_eq_mul]

/-- The mark probability is at most one. -/
private theorem masked_p_le_one (ht : t.IsTileLaw s) (hl : IsProbabilityMeasure (t.law s ν)) :
    s.p ≤ 1 := by
  have hpres : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  set g : t.Sample → ℝ := fun x => if x.1 = 1 then 1 else 0 with hg
  have hgm : Measurable g :=
    Measurable.ite (measurable_fst (measurableSet_singleton 1)) measurable_const measurable_const
  have hb : ∀ x, |g x| ≤ 1 := fun x => by simp only [hg]; split_ifs <;> simp
  have h1 := masked_law_marked (ν := ν) ht hgm hb (fun x hx => by simp [hg, hx])
  have h2 : ∫ w, g (1, w) ∂t.present = 1 := by simp [hg]
  rw [h2, mul_one] at h1
  rw [← h1]
  exact (le_abs_self _).trans (masked_partial_le hb)

/-- The mean of a function of one tile and its shifts that sees marked tiles only. -/
private theorem masked_red_marked (hχ : IsShiftCutoff χ) (ht : t.IsTileLaw s)
    (hl : IsProbabilityMeasure (t.law s ν)) {g : masked_Red t n → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (h0 : ∀ x, x.1.1 ≠ 1 → g x = 0) :
    ∫ x, g x ∂masked_RedLaw χ s A τ t ν n = s.p * ∫ w, ∫ y, g ((1, w), y)
      ∂(Measure.pi fun κ : Option (Fin n) =>
        shiftLaw χ A (κ.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal) ∂t.present := by
  have := fun b => masked_shift_prob hχ A b
  unfold masked_RedLaw
  rw [integral_prod _ (masked_integrable hg hC)]
  exact masked_law_marked ht (masked_meas_partial (f := fun x y => g (x, y)) hg)
    (fun x => masked_partial_le fun y => hC _) fun x hx => by
      have : ∀ y, g (x, y) = 0 := fun y => h0 (x, y) hx
      simp only [this, integral_zero]

/-- The mean update coefficient under a change of scale. -/
private theorem masked_closeMean_scale (hχ : IsShiftCutoff χ) {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (w : ℂ) :
    closeMean (shiftLaw χ A (σ * β).toNNReal) (σ * β) w =
      closeMean (shiftLaw χ (A / σ) β.toNNReal) β w := by
  have hχm : Measurable χ := by
    obtain ⟨K, hK⟩ := hχ.2.1
    exact hK.continuous.measurable
  unfold closeMean
  split_ifs
  · rfl
  · rw [← shiftLaw_map_mul χ hχm hσ hβ.le, integral_map (by fun_prop) ?_]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      congr 1
      unfold closePhase
      have h1 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      push_cast
      rw [show (σ : ℂ) * y + σ * β * Complex.I = σ * (y + β * Complex.I) by ring,
        show (σ : ℂ) * y - σ * β * Complex.I = σ * (y - β * Complex.I) by ring,
        mul_div_mul_left _ _ h1]
    · refine Measurable.aestronglyMeasurable ?_
      unfold closeGamma closePhase
      fun_prop

private theorem masked_meas_localG {Ω : Type*} [MeasurableSpace Ω] {x : Ω → TileField (b * q)}
    (hx : Measurable x) {y : Ω → ℝ} (hy : Measurable y)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ)
    (a : ℝ) (i j : Fin (b * q) × Fin (b * q)) :
    Measurable fun p : Ω => localG s (x p) (y p) a Z i j := by
  unfold localG
  refine masked_meas_inv _ (fun i j => ?_) i j
  have h1 : Measurable fun p : Ω => (Matrix.diagonal fun i =>
      x p i / Real.sqrt s.M + if i = tileCtr b q then y p else 0) i j := by
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      have h2 : Measurable fun p : Ω => x p i := (measurable_pi_apply i).comp hx
      have h3 : Measurable fun p : Ω => if i = tileCtr b q then y p else 0 := by
        by_cases hc : i = tileCtr b q
        · simp only [ite_eq_left hc]; exact hy
        · simp only [ite_eq_right hc]; exact measurable_const
      exact (h2.div_const _).add h3
    · simp only [Matrix.diagonal_apply_ne _ h]; exact measurable_const
  exact (((Complex.measurable_ofReal.comp (measurable_const.add h1)).sub measurable_const).sub
    measurable_const).add measurable_const

end TileLaws

end

/-! ### The incident average (44.2) [eq:A3] at one tile of a state -/

section

open scoped ComplexOrder

section Incident

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {spec dsp : Site (b * m * q) → ℝ} {Cm : ℝ}
  {f : Site (b * m * q) → ℝ} {R : Finset (Site m)} {P : Finset (Site m × Fin n)}

/-- The row of a contact in the data energy at a marked contact, zero otherwise. -/
def masked_Mark (s : TileScale) (τ : ℝ) {t : Tile b q} (spec dsp : Site (b * m * q) → ℝ)
    (f : Site (b * m * q) → ℝ) (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) (c : Site m) : ℝ :=
  if (v c).1.1 = 1 then masked_Row (masked_Cst s τ spec dsp R P v) f (centreSite b q m c) else 0

theorem masked_meas_mark (c : Site m) :
    Measurable fun v : Site m → masked_Red t n => masked_Mark s τ spec dsp f R P v c :=
  Measurable.ite (masked_meas_status c 1)
    (masked_meas_row _ (masked_meas_cst spec dsp R P) f _) measurable_const

theorem masked_mark_mem (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (hf : ∀ x y, |f x - f y| ≤ 1) (v : Site m → masked_Red t n) (c : Site m) :
    0 ≤ masked_Mark s τ spec dsp f R P v c ∧ masked_Mark s τ spec dsp f R P v c ≤ 1 := by
  unfold masked_Mark
  split_ifs
  · exact ⟨masked_row_nonneg _ _ _,
      masked_row_le_one (masked_ctx_unitary h (dsp := dsp) R P v).1 hf _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The rows of the marked contacts add up to at most the data energy. -/
private theorem masked_mark_sum (B : Finset (Site m)) (v : Site m → masked_Red t n) :
    ∑ c ∈ B, masked_Mark s τ spec dsp f R P v c ≤ dataEnergy (masked_Cst s τ spec dsp R P v) f := by
  rw [masked_dataEnergy_eq_rows]
  calc _ ≤ ∑ c ∈ B, masked_Row (masked_Cst s τ spec dsp R P v) f (centreSite b q m c) := by
        refine Finset.sum_le_sum fun c _ => ?_
        unfold masked_Mark
        split_ifs
        · exact le_rfl
        · exact masked_row_nonneg _ _ _
    _ = ∑ x ∈ B.image (centreSite b q m), masked_Row (masked_Cst s τ spec dsp R P v) f x :=
        (Finset.sum_image fun _ _ _ _ h => masked_centre_injective h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun x _ _ => masked_row_nonneg _ _ _

-- One long computation with many explicit integrals.
set_option maxHeartbeats 1000000 in
/-- (44.2) [eq:A3] at one tile of a state when the other tiles are fixed. -/
private theorem masked_tile_incident {ξ ε θ δ : ℝ} (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (ht : t.IsTileLaw s) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hspec : masked_OffCore b q m s.rc spec) (hdsp : masked_OffCore b q m s.rc dsp)
    (hf : ∀ x y, |f x - f y| ≤ 1) {c : Site m} (hc : c ∉ R) (hopen : ∃ k, (c, k) ∉ P)
    (v : Site m → masked_Red t n) (hD : IsUnit (masked_Out s τ spec dsp R P v c).det) :
    ∫ x, masked_Ker χ s A τ spec dsp f R P (Function.update v c x) c ∂masked_RedLaw χ s A τ t ν n ≤
      ε * ∫ x, masked_Mark s τ spec dsp f R P (Function.update v c x) c
        ∂masked_RedLaw χ s A τ t ν n + (masked_Chan b q m spec).card * δ := by
  classical
  have hpres : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  have hprob := fun b => masked_shift_prob h.cut A b
  have hβ := masked_ctx_beta h
  have hp := h.p_pos
  have hp1 := masked_p_le_one ht h.prob
  have hA := h.A_pos
  have hCm : 0 ≤ Cm := (norm_nonneg _).trans (h.mean 0)
  set o := tileCtr b q with ho
  set r := (Finset.univ.filter fun k => (c, k) ∉ P).card with hr
  set K := Finset.univ.filter fun k => (c, k) ∈ P with hK
  have hKr : K.card = n - r := by
    have : K.card + r = n := by
      rw [hK, hr, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hrn : r ≤ n := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun k => (c, k) ∉ P
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hr0 : 0 < r := by
    obtain ⟨k, hk⟩ := hopen
    exact Finset.card_pos.2 ⟨k, by simp [hk]⟩
  set a := s.p * (τ + copyBeta τ n * r) with ha
  have ha0 : 0 < a := by have := h.tau_pos; positivity
  set Z := masked_Z s τ spec dsp R P v c with hZ
  set G := fun (w : t.Lab × TileField (b * q)) (y : ℝ) => localG s w.2 y a Z with hG
  set μ := fun (w : t.Lab × TileField (b * q)) (y : ℝ) =>
    closeMean (shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) (copyBeta τ n)
      (1 + 2 * Complex.I * ((s.p * copyBeta τ n : ℝ) : ℂ) * G w y o o) with hμ
  set amp := fun (u : Site (b * m * q)) (w : t.Lab × TileField (b * q)) (y : ℝ) =>
    4 * a * ‖∑ j, G w y o j * masked_Src s τ spec dsp R P v c u j‖ ^ 2 with hamp
  set Y := fun y : Option (Fin n) → ℝ => ∑ k, if k ∈ K then y (some k) else 0 with hY
  set ρ := Measure.pi fun κ : Option (Fin n) =>
    shiftLaw χ A (κ.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal with hρ
  have hYm : MeasurePreserving Y ρ (partialShift χ A (s.p * copyBeta τ n) (n - r)) := by
    have := masked_closed_sum (A := A) h.cut K (s.p * τ) (s.p * copyBeta τ n)
    rwa [hKr] at this
  -- the state of the updated sample
  have hfield : ∀ w (y : Option (Fin n) → ℝ),
      (Function.update v c (((1, w), y) : masked_Red t n) c).1.2.2 = w.2 := fun w y => by
    rw [Function.update_self]
  have hsh : ∀ w (y : Option (Fin n) → ℝ),
      masked_Shift R P (Function.update v c (((1, w), y) : masked_Red t n)) c = Y y := fun w y => by
    unfold masked_Shift
    rw [Function.update_self, ite_eq_left rfl, ite_eq_right hc]
    simp only [hY, hK, Finset.mem_filter, Finset.mem_univ, true_and]
  have hst : ∀ w (y : Option (Fin n) → ℝ),
      masked_Str s τ R P (Function.update v c (((1, w), y) : masked_Red t n)) c = a := fun w y => by
    unfold masked_Str
    rw [Function.update_self, ite_eq_left rfl, ite_eq_right hc]
  have hent : ∀ w (y : Option (Fin n) → ℝ),
      masked_Cst s τ spec dsp R P (Function.update v c (((1, w), y) : masked_Red t n))
        (centreSite b q m c) (centreSite b q m c) = 1 + 2 * Complex.I * (a : ℂ) * G w (Y y) o o ∧
      ∀ u ≠ centreSite b q m c, ‖masked_Cst s τ spec dsp R P
        (Function.update v c (((1, w), y) : masked_Red t n)) (centreSite b q m c) u‖ ^ 2 =
          amp u w (Y y) := fun w y => by
    have h1 := masked_entry (R := R) (P := P) (τ := τ) (dsp := dsp) hspec
      (Function.update v c (((1, w), y) : masked_Red t n)) c (by rwa [masked_out_other])
      (by rw [hst]; exact ha0.le)
    simp only [hfield, hsh, hst, masked_Z_other, masked_src_other] at h1
    exact h1
  have hun := fun w (y : Option (Fin n) → ℝ) => (masked_ctx_unitary h (dsp := dsp) R P
    (Function.update v c (((1, w), y) : masked_Red t n))).1
  have habs : ∀ w (y : Option (Fin n) → ℝ),
      masked_Abs s τ spec R P (Function.update v c (((1, w), y) : masked_Red t n))
        (centreSite b q m c) = a := fun w y => by
    unfold masked_Abs
    rw [Pi.add_apply, masked_atCentres_centre, hst, hspec _ (by
      rw [masked_centre, masked_tilePos_site]; exact masked_ctr_core _), add_zero]
  have hsc := masked_closeMean_scale (A := A) h.cut hp hβ
  have hμe : ∀ w (y : Option (Fin n) → ℝ),
      closeMean (shiftLaw χ A (s.p * copyBeta τ n).toNNReal) (s.p * copyBeta τ n)
        (1 + ((s.p * copyBeta τ n / masked_Abs s τ spec R P
          (Function.update v c (((1, w), y) : masked_Red t n)) (centreSite b q m c) : ℝ) : ℂ) *
          (masked_Cst s τ spec dsp R P (Function.update v c (((1, w), y) : masked_Red t n))
            (centreSite b q m c) (centreSite b q m c) - 1)) = μ w (Y y) := fun w y => by
    rw [hsc, habs, (hent w y).1]
    simp only [hμ]
    congr 2
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    push_cast
    field_simp
    ring
  -- the sum over the channels
  set X := (masked_Chan b q m spec).erase (centreSite b q m c) with hX
  set φ := fun u : Site (b * m * q) => (f (centreSite b q m c) - f u) ^ 2 with hφ
  have hφ1 : ∀ u, 0 ≤ φ u ∧ φ u ≤ 1 := fun u =>
    ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 (hf _ _)⟩
  have hrow : ∀ w (y : Option (Fin n) → ℝ),
      masked_Row (masked_Cst s τ spec dsp R P (Function.update v c (((1, w), y) : masked_Red t n)))
        f
        (centreSite b q m c) = ∑ u ∈ X, φ u * amp u w (Y y) := fun w y => by
    unfold masked_Row
    rw [← Finset.sum_subset (Finset.subset_univ X)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [(hent w y).2 u (Finset.ne_of_mem_erase hu), mul_comm]
    · intro u _ hu
      by_cases h1 : u = centreSite b q m c
      · subst h1; simp
      · have h2 : u ∉ masked_Chan b q m spec := fun h2 => hu (Finset.mem_erase.2 ⟨h1, h2⟩)
        unfold masked_Cst
        rw [masked_scat_off _ _ _ (Ne.symm h1) (Or.inr (masked_abs_off R P _ h2))]
        simp
  have hamp1 : ∀ u ≠ centreSite b q m c, ∀ w (y : Option (Fin n) → ℝ),
      0 ≤ amp u w (Y y) ∧ amp u w (Y y) ≤ 1 := fun u hu w y => by
    rw [← (hent w y).2 u hu]
    have := entry_norm_bound_of_unitary (hun w y) (centreSite b q m c) u
    exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) this⟩
  have hIm : ∀ w (y : Option (Fin n) → ℝ), 1 ≤ ‖Complex.I + ξ * A * G w (Y y) o o‖ := fun w y => by
    have h1 := entry_norm_bound_of_unitary (hun w y) (centreSite b q m c) (centreSite b q m c)
    rw [(hent w y).1] at h1
    have h2 : 0 ≤ (G w (Y y) o o).im := by
      have h3 : ‖1 + 2 * Complex.I * (a : ℂ) * G w (Y y) o o‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) h1
      have h4 : ‖1 + 2 * Complex.I * (a : ℂ) * G w (Y y) o o‖ ^ 2 =
          1 - 4 * a * (G w (Y y) o o).im +
            4 * a ^ 2 * ((G w (Y y) o o).re ^ 2 + (G w (Y y) o o).im ^ 2) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      rw [h4] at h3
      by_contra hneg
      push Not at hneg
      have h5 : 0 ≤ 4 * a ^ 2 * ((G w (Y y) o o).re ^ 2 + (G w (Y y) o o).im ^ 2) := by positivity
      nlinarith [mul_pos ha0 (neg_pos.2 hneg)]
    have h3 : (Complex.I + ξ * A * G w (Y y) o o).im = 1 + ξ * A * (G w (Y y) o o).im := by
      have : (ξ * A * G w (Y y) o o : ℂ) = ((ξ * A : ℝ) : ℂ) * G w (Y y) o o := by push_cast; ring
      rw [this, Complex.add_im, Complex.I_im, Complex.im_ofReal_mul]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [h3]
    have : 0 ≤ ξ * A * (G w (Y y) o o).im := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  -- measurability
  have hGm : ∀ i j, Measurable fun p : (t.Lab × TileField (b * q)) × ℝ => G p.1 p.2 i j :=
    fun i j => masked_meas_localG (measurable_snd.comp measurable_fst) measurable_snd Z a i j
  have hμm : Measurable fun p : (t.Lab × TileField (b * q)) × ℝ => μ p.1 p.2 := by
    have := hprob
    have hpr : IsProbabilityMeasure (shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) :=
      masked_shift_prob h.cut _ _
    exact (angularTorus_closeMean_meas _ _).comp
      (measurable_const.add (measurable_const.mul (hGm o o)))
  have hampm : ∀ u, Measurable fun p : (t.Lab × TileField (b * q)) × ℝ => amp u p.1 p.2 := fun u =>
    ((Finset.measurable_sum _ fun j _ => (hGm o j).mul_const _).norm.pow_const 2).const_mul _
  have hYme : Measurable Y := hYm.measurable
  have hYp : Measurable fun p : (t.Lab × TileField (b * q)) × (Option (Fin n) → ℝ) =>
      (p.1, Y p.2) := measurable_fst.prodMk (hYme.comp measurable_snd)
  have hμY : Measurable fun p : (t.Lab × TileField (b * q)) × (Option (Fin n) → ℝ) =>
      μ p.1 (Y p.2) := by have h0 := hμm.comp hYp; exact h0
  have hampY : ∀ u, Measurable fun p : (t.Lab × TileField (b * q)) × (Option (Fin n) → ℝ) =>
      amp u p.1 (Y p.2) := fun u => by have h0 := (hampm u).comp hYp; exact h0
  have havg : ∀ F : (t.Lab × TileField (b * q)) → ℝ → ℝ,
      (Measurable fun p : (t.Lab × TileField (b * q)) × ℝ => F p.1 p.2) →
      ∫ w, ∫ y, F w y ∂partialShift χ A (s.p * copyBeta τ n) (n - r) ∂t.present =
        ∫ w, ∫ y, F w (Y y) ∂ρ ∂t.present := fun F hF => by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    have hFw : Measurable fun y => F w y := hF.comp (measurable_prodMk_left (x := w))
    rw [← hYm.map_eq, integral_map hYme.aemeasurable hFw.aestronglyMeasurable]
  have hρp : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  -- the average of one channel
  have hchan : ∀ u ∈ X, ∫ w, ∫ y, ‖μ w (Y y)‖ * amp u w (Y y) ∂ρ ∂t.present ≤
      ε * ∫ w, ∫ y, amp u w (Y y) ∂ρ ∂t.present + δ := by
    intro u hu
    have hu' := Finset.ne_of_mem_erase hu
    have h1 := hinc r hrn Z (masked_Src s τ spec dsp R P v c u)
      (masked_isExterior ht.room hspec hdsp v c hD h.spec_nonneg (masked_ctx_abs h R P v) u hu')
    set F := fun (w : t.Lab × TileField (b * q)) (y : ℝ) =>
      (‖μ w y‖ + (‖Complex.I + ξ * A * G w y o o‖ ^ 2)⁻¹ +
        if A * ‖G w y o o‖ ≤ θ then 1 else 0) * amp u w y with hF
    have hFm : Measurable fun p : (t.Lab × TileField (b * q)) × ℝ => F p.1 p.2 := by
      refine ((hμm.norm.add ((measurable_const.add
        ((hGm o o).const_mul _)).norm.pow_const 2).inv).add
          (Measurable.ite (measurableSet_le ((hGm o o).norm.const_mul _) measurable_const)
            measurable_const measurable_const)).mul (hampm u)
    have h2 : ∫ w, ∫ y, F w y ∂partialShift χ A (s.p * copyBeta τ n) (n - r) ∂t.present ≤
        ε * ∫ w, ∫ y, amp u w y ∂partialShift χ A (s.p * copyBeta τ n) (n - r) ∂t.present + δ := by
      have h3 := h1
      simp only [hr0, ite_true] at h3
      exact h3
    rw [havg F hFm, havg (amp u) (hampm u)] at h2
    refine le_trans ?_ h2
    have hb1 : ∀ w (y : Option (Fin n) → ℝ), 0 ≤ ‖μ w (Y y)‖ ∧ ‖μ w (Y y)‖ ≤ Cm := fun w y =>
      ⟨norm_nonneg _, by rw [← hμe]; exact h.mean _⟩
    have hb2 : ∀ w (y : Option (Fin n) → ℝ), ‖μ w (Y y)‖ * amp u w (Y y) ≤ F w (Y y) ∧
        F w (Y y) ≤ Cm + 2 := fun w y => by
      obtain ⟨a1, a2⟩ := hamp1 u hu' w y
      obtain ⟨b1, b2⟩ := hb1 w y
      have b3 : 0 ≤ (‖Complex.I + ξ * A * G w (Y y) o o‖ ^ 2)⁻¹ := by positivity
      have b4 : (‖Complex.I + ξ * A * G w (Y y) o o‖ ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (hIm w y))
      have b5 : (0 : ℝ) ≤ (if A * ‖G w (Y y) o o‖ ≤ θ then 1 else 0) ∧
          (if A * ‖G w (Y y) o o‖ ≤ θ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> simp
      simp only [hF]
      constructor
      · exact mul_le_mul_of_nonneg_right (by linarith [b5.1]) a1
      · nlinarith [b5.1, b5.2]
    have hm1 : Measurable fun p : (t.Lab × TileField (b * q)) × (Option (Fin n) → ℝ) =>
        ‖μ p.1 (Y p.2)‖ * amp u p.1 (Y p.2) := (hμY.norm).mul (hampY u)
    have hm2 : Measurable fun p : (t.Lab × TileField (b * q)) × (Option (Fin n) → ℝ) =>
        F p.1 (Y p.2) := by have h0 := hFm.comp hYp; exact h0
    have hc1 : ∀ w (y : Option (Fin n) → ℝ), |‖μ w (Y y)‖ * amp u w (Y y)| ≤ Cm + 2 := fun w y => by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (hamp1 u hu' w y).1)]
      exact (hb2 w y).1.trans (hb2 w y).2
    have hc2 : ∀ w (y : Option (Fin n) → ℝ), |F w (Y y)| ≤ Cm + 2 := fun w y => by
      rw [abs_of_nonneg ((mul_nonneg (norm_nonneg _) (hamp1 u hu' w y).1).trans (hb2 w y).1)]
      exact (hb2 w y).2
    have hi1 : ∀ w, Measurable fun y : Option (Fin n) → ℝ => ‖μ w (Y y)‖ * amp u w (Y y) :=
      fun w => by have h0 := hm1.comp (measurable_prodMk_left (x := w)); exact h0
    have hi2 : ∀ w, Measurable fun y : Option (Fin n) → ℝ => F w (Y y) :=
      fun w => by have h0 := hm2.comp (measurable_prodMk_left (x := w)); exact h0
    have hj1 := masked_meas_partial (μ := ρ) (f := fun w y => ‖μ w (Y y)‖ * amp u w (Y y)) hm1
    have hj2 := masked_meas_partial (μ := ρ) (f := fun w y => F w (Y y)) hm2
    refine integral_mono (masked_integrable hj1 fun w => masked_partial_le fun y => hc1 w y)
      (masked_integrable hj2 fun w => masked_partial_le fun y => hc2 w y) fun w => ?_
    exact integral_mono (masked_integrable (hi1 w) (hc1 w)) (masked_integrable (hi2 w) (hc2 w))
      fun y => (hb2 w y).1
  -- both sides on marked tiles
  have hup : Measurable fun x : masked_Red t n => Function.update v c x :=
    (masked_meas_update c).comp (measurable_const.prodMk measurable_id)
  have hnot : ∀ x : masked_Red t n, x.1.1 ≠ 1 → ¬ (Function.update v c x c).1.1 = 1 := fun x hx =>
      by
    rwa [Function.update_self]
  have hker := masked_red_marked (A := A) (τ := τ) (n := n) h.cut ht h.prob
    (g := fun x => masked_Ker χ s A τ spec dsp f R P (Function.update v c x) c)
    ((masked_meas_ker h R P c).comp hup) (C := Cm) (fun x => by
      obtain ⟨h1, h2⟩ := masked_ctx_ker h hf (dsp := dsp) R P (Function.update v c x) c
      rwa [abs_of_nonneg h1]) (fun x hx => by unfold masked_Ker; rw [ite_eq_right (hnot x hx)])
  have hmark := masked_red_marked (A := A) (τ := τ) (n := n) h.cut ht h.prob
    (g := fun x => masked_Mark s τ spec dsp f R P (Function.update v c x) c)
    ((masked_meas_mark c).comp hup) (C := 1) (fun x => by
      obtain ⟨h1, h2⟩ := masked_mark_mem h hf (dsp := dsp) (R := R) (P := P)
        (Function.update v c x) c
      rwa [abs_of_nonneg h1]) (fun x hx => by unfold masked_Mark; rw [ite_eq_right (hnot x hx)])
  have e1 : ∀ w (y : Option (Fin n) → ℝ), masked_Ker χ s A τ spec dsp f R P
      (Function.update v c (((1, w), y) : masked_Red t n)) c =
      ∑ u ∈ X, φ u * (‖μ w (Y y)‖ * amp u w (Y y)) := fun w y => by
    unfold masked_Ker
    rw [ite_eq_left (by rw [Function.update_self]), hμe, hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  have e2 : ∀ w (y : Option (Fin n) → ℝ), masked_Mark s τ spec dsp f R P
      (Function.update v c (((1, w), y) : masked_Red t n)) c =
      ∑ u ∈ X, φ u * amp u w (Y y) := fun w y => by
    unfold masked_Mark
    rw [ite_eq_left (by rw [Function.update_self]), hrow]
  -- sums and integrals
  have hswap : ∀ F : Site (b * m * q) → (t.Lab × TileField (b * q)) → (Option (Fin n) → ℝ) → ℝ,
      (∀ u ∈ X, Measurable fun p : (t.Lab × TileField (b * q)) × (Option (Fin n) → ℝ) =>
        F u p.1 p.2) → (∀ u ∈ X, ∃ C, ∀ w y, |F u w y| ≤ C) →
      ∫ w, ∫ y, ∑ u ∈ X, φ u * F u w y ∂ρ ∂t.present =
        ∑ u ∈ X, φ u * ∫ w, ∫ y, F u w y ∂ρ ∂t.present := by
    intro F hF hFb
    have h1 : ∀ w, ∫ y, ∑ u ∈ X, φ u * F u w y ∂ρ = ∑ u ∈ X, φ u * ∫ y, F u w y ∂ρ := fun w => by
      rw [integral_finsetSum _ fun u hu => ?_]
      · exact Finset.sum_congr rfl fun u _ => integral_const_mul _ _
      · obtain ⟨C, hC⟩ := hFb u hu
        have hi : Measurable fun y => F u w y := by
          have h0 := (hF u hu).comp (measurable_prodMk_left (x := w)); exact h0
        exact (masked_integrable hi (hC w)).const_mul _
    simp only [h1]
    rw [integral_finsetSum _ fun u hu => ?_]
    · exact Finset.sum_congr rfl fun u _ => integral_const_mul _ _
    · obtain ⟨C, hC⟩ := hFb u hu
      have hi := masked_meas_partial (μ := ρ) (f := fun w y => F u w y) (hF u hu)
      exact (masked_integrable hi fun w => masked_partial_le (hC w)).const_mul _
  rw [hker, hmark]
  simp only [e1, e2]
  rw [hswap (fun u w y => ‖μ w (Y y)‖ * amp u w (Y y))
      (fun u _ => hμY.norm.mul (hampY u)) (fun u hu => ⟨Cm, fun w y => by
        obtain ⟨a1, a2⟩ := hamp1 u (Finset.ne_of_mem_erase hu) w y
        have b2 : ‖μ w (Y y)‖ ≤ Cm := by rw [← hμe]; exact h.mean _
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) a1)]
        nlinarith [norm_nonneg (μ w (Y y))]⟩),
    hswap (fun u w y => amp u w (Y y)) (fun u _ => hampY u) (fun u hu => ⟨1, fun w y => by
        obtain ⟨a1, a2⟩ := hamp1 u (Finset.ne_of_mem_erase hu) w y
        rwa [abs_of_nonneg a1]⟩)]
  have h5 : ∑ u ∈ X, φ u * ∫ w, ∫ y, ‖μ w (Y y)‖ * amp u w (Y y) ∂ρ ∂t.present ≤
      ε * ∑ u ∈ X, φ u * ∫ w, ∫ y, amp u w (Y y) ∂ρ ∂t.present + X.card * δ := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have h6 := mul_le_mul_of_nonneg_left (hchan u hu) (hφ1 u).1
    have h7 := mul_le_mul_of_nonneg_right (hφ1 u).2 hδ
    nlinarith
  have h6 : (X.card : ℝ) ≤ (masked_Chan b q m spec).card := by
    exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
  have h7 := mul_le_mul_of_nonneg_left h5 hp.le
  have h8 : s.p * (X.card * δ) ≤ (masked_Chan b q m spec).card * δ := by
    have h9 : (X.card : ℝ) * δ ≤ (masked_Chan b q m spec).card * δ :=
      mul_le_mul_of_nonneg_right h6 hδ
    have h10 : 0 ≤ (X.card : ℝ) * δ := by positivity
    nlinarith
  linarith

end Incident

end

/-! ### Almost sure invertibility -/

section

open scoped ComplexOrder

section AbsCont

/-- Absolute continuity passes to powers over a finite index set. -/
private theorem masked_pi_ac {α β : Type*} [Fintype α] [MeasurableSpace β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν) :
    (Measure.pi fun _ : α => μ) ≪ Measure.pi fun _ : α => ν := by
  have hfin : ∀ n : ℕ, (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
    intro n
    induction n with
    | zero =>
      rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), Measure.pi_of_empty (fun _ : Fin 0 => ν)]
    | succ n ih =>
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm _).map_eq,
        ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm _).map_eq]
      exact (h.prod ih).map (MeasurableEquiv.measurable _)
  rw [← (measurePreserving_piCongrLeft (fun _ : α => μ) (Fintype.equivFin α).symm).map_eq,
    ← (measurePreserving_piCongrLeft (fun _ : α => ν) (Fintype.equivFin α).symm).map_eq]
  exact (hfin _).map (MeasurableEquiv.measurable _)

/-- An injective choice of coordinates among all coordinates of independent fields. -/
theorem masked_field_proj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : γ → α × β) (hf : Function.Injective f) :
    MeasurePreserving (fun (z : α → β → ℝ) i => z (f i).1 (f i).2)
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ)
      (Measure.pi fun _ : γ => μ) := by
  classical
  have hm : Measurable fun (z : α → β → ℝ) (i : γ) => z (f i).1 (f i).2 :=
    Measurable.of_eval fun i => (measurable_pi_apply (f i).2).comp (measurable_pi_apply (f i).1)
  refine ⟨hm, (Measure.pi_eq fun B hB => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hB)]
  set C : α × β → Set ℝ := fun x => ⋂ i, ⋂ (_ : f i = x), B i with hC
  have hpre : (fun (z : α → β → ℝ) (i : γ) => z (f i).1 (f i).2) ⁻¹' Set.univ.pi B =
      Set.univ.pi fun a => Set.univ.pi fun b => C (a, b) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, hC, Set.mem_iInter]
    refine ⟨fun h a b i hi => ?_, fun h i => h (f i).1 (f i).2 i rfl⟩
    have := h i
    rwa [hi] at this
  rw [hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (f := fun a b => μ (C (a, b)))]
  refine (Fintype.prod_of_injective f hf _ _ (fun x hx => ?_) fun i => ?_).symm
  · have : C x = Set.univ := Set.eq_univ_of_forall fun y =>
      Set.mem_iInter₂.2 fun i hi => absurd ⟨i, hi⟩ hx
    change μ (C x) = 1
    rw [this, measure_univ]
  · have : C (f i) = B i := by
      ext y
      simp only [hC, Set.mem_iInter]
      exact ⟨fun h => h i rfl, fun h i' hi' => hf hi' ▸ h⟩
    change μ (B i) = μ (C (f i))
    rw [this]

/-- Exchange of the last two factors. -/
private theorem masked_swap_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : (α × β) × γ => ((x.1.1, x.2), x.1.2)) ((μ.prod ν).prod ρ)
      ((μ.prod ρ).prod ν) := by
  have h1 := measurePreserving_prodAssoc μ ν ρ
  have h2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))
  have h3 := (measurePreserving_prodAssoc μ ρ ν).symm
  exact (h3.comp h2).comp h1

end AbsCont

section Generic

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

/-- The status, the labels and the shifts of a tile with its field. -/
def masked_Join (t : Tile b q) (n : ℕ)
    (x : ((Fin 3 × t.Lab) × (Option (Fin n) → ℝ)) × TileField (b * q)) : masked_Red t n :=
  ((x.1.1.1, (x.1.1.2, x.2)), x.1.2)

/-- The law of the tiles is absolutely continuous with respect to a law with independent Gaussian
fields. -/
private theorem masked_law_ac (hχ : IsShiftCutoff χ) (ht : t.IsTileLaw s)
    (hl : IsProbabilityMeasure (t.law s ν)) :
    ∃ μ₀ : Measure ((Fin 3 × t.Lab) × (Option (Fin n) → ℝ)), IsProbabilityMeasure μ₀ ∧
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) ≪
        ((Measure.pi fun _ : Site m => μ₀).prod (Measure.pi fun _ : Site m =>
          tileGauss (b * q))).map fun p c => masked_Join t n (p.1 c, p.2 c) := by
  have hprob := fun b => masked_shift_prob hχ A b
  have hprior := ht.prior
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  set σ : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count with hσ
  have hσp : IsProbabilityMeasure σ := ⟨by
    rw [hσ, smul_apply, Measure.count_univ, smul_eq_mul]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩
  have hσi : ∀ i, Measure.dirac i ≪ σ := fun i => by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    rw [hσ, smul_apply, smul_eq_mul, mul_eq_zero] at h0
    have h1 : B = ∅ := by
      rcases h0 with h0 | h0
      · simp at h0
      · exact Measure.count_eq_zero_iff.1 h0
    rw [h1, measure_empty]
  set S := Measure.pi fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal with hS
  have hSp : IsProbabilityMeasure S := by rw [hS]; infer_instance
  have hac1 : t.law s ν ≪ σ.prod (t.prior.prod (tileGauss (b * q))) := by
    unfold Tile.law
    refine Measure.AbsolutelyContinuous.add_left (Measure.AbsolutelyContinuous.add_left ?_ ?_) ?_
    · exact (hσi 1).prod ((withDensity_absolutelyContinuous _ _).smul_left _)
    · exact (hσi 2).prod
        ((Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _)).smul_left _)
    · exact (hσi 0).prod
        (Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _))
  have hac2 : masked_RedLaw χ s A τ t ν n ≪
      (σ.prod (t.prior.prod (tileGauss (b * q)))).prod S := hac1.prod
        Measure.AbsolutelyContinuous.rfl
  have hj : MeasurePreserving (masked_Join t n) (((σ.prod t.prior).prod S).prod (tileGauss (b * q)))
      ((σ.prod (t.prior.prod (tileGauss (b * q)))).prod S) := by
    have h1 := masked_swap_right (σ.prod t.prior) S (tileGauss (b * q))
    have h2 := (measurePreserving_prodAssoc σ t.prior (tileGauss (b * q))).prod
      (MeasurePreserving.id S)
    exact h2.comp h1
  refine ⟨(σ.prod t.prior).prod S, inferInstance, ?_⟩
  have := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  refine (masked_pi_ac (α := Site m) hac2).trans (le_of_eq ?_).absolutelyContinuous
  have h3 := measurePreserving_pi (fun _ : Site m => ((σ.prod t.prior).prod S).prod
    (tileGauss (b * q))) (fun _ => (σ.prod (t.prior.prod (tileGauss (b * q)))).prod S) fun _ => hj
  have h4 := (measurePreserving_arrowProdEquivProdArrow _ _ (Site m)
    (fun _ => (σ.prod t.prior).prod S) (fun _ => tileGauss (b * q))).symm
  exact (h3.comp h4).map_eq.symm

/-- Almost surely every principal block of the pencil of a state is invertible. -/
private theorem masked_det_ae (hχ : IsShiftCutoff χ) (ht : t.IsTileLaw s)
    (hl : IsProbabilityMeasure (t.law s ν)) (spec dsp : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Site (b * m * q)) (he : Function.Injective e) :
    ∀ᵐ v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n),
      IsUnit ((scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0).submatrix e
        e).det := by
  obtain ⟨μ₀, hμ₀, hac⟩ := masked_law_ac (m := m) (n := n) (A := A) (τ := τ) hχ ht hl
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have hset : MeasurableSet {v : Site m → masked_Red t n | IsUnit ((scatArg (masked_Ham s dsp R P v)
      (masked_Abs s τ spec R P v) s.E 0).submatrix e e).det} := by
    have h1 := masked_meas_det (fun v : Site m → masked_Red t n =>
      (scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0).submatrix e e)
      fun i j => by
        simp only [submatrix_apply, masked_arg_apply]
        refine (Complex.measurable_ofReal.comp (masked_meas_ham dsp R P _ _)).sub ?_
        by_cases h : e i = e j
        · simp only [ite_eq_left h]
          exact measurable_const.add (measurable_const.mul
            (Complex.measurable_ofReal.comp (masked_meas_abs spec R P _)))
        · simp only [ite_eq_right h]; exact measurable_const
    simp only [isUnit_iff_ne_zero]
    exact (h1 (measurableSet_singleton 0)).compl
  have hjm : Measurable fun (p : (Site m → (Fin 3 × t.Lab) × (Option (Fin n) → ℝ)) ×
      (Site m → TileField (b * q))) (c : Site m) => masked_Join t n (p.1 c, p.2 c) := by
    refine Measurable.of_eval fun c => ?_
    have h1 : Measurable fun p : (Site m → (Fin 3 × t.Lab) × (Option (Fin n) → ℝ)) ×
        (Site m → TileField (b * q)) => p.1 c := (measurable_pi_apply c).comp measurable_fst
    have h2 : Measurable fun p : (Site m → (Fin 3 × t.Lab) × (Option (Fin n) → ℝ)) ×
        (Site m → TileField (b * q)) => p.2 c := (measurable_pi_apply c).comp measurable_snd
    exact (((measurable_fst.comp (measurable_fst.comp h1))).prodMk
      ((measurable_snd.comp (measurable_fst.comp h1)).prodMk h2)).prodMk (measurable_snd.comp h1)
  refine hac.ae_le ((ae_map_iff hjm.aemeasurable hset).2 ?_)
  refine (Measure.ae_prod_iff_ae_ae (hjm hset)).2 (ae_of_all _ fun z => ?_)
  have hc : (Real.sqrt s.M)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 ht.M_pos).ne'
  have hproj := masked_field_proj (gaussianReal 0 1)
      (fun i => (tileOf b q m (e i), tilePos b q m (e i)))
    (fun i j h => he (by
      simp only [Prod.mk.injEq] at h
      rw [← masked_site_tile (e i), ← masked_site_tile (e j), h.1, h.2]))
  set v₀ : Site m → masked_Red t n := fun c => masked_Join t n (z c, 0) with hv₀
  have hfin := Anderson2D.finite_ae_isUnit_det
    ((scatArg (masked_Ham s dsp R P v₀) (masked_Abs s τ spec R P v₀) s.E 0).submatrix e e) hc
  have h5 := hproj.quasiMeasurePreserving.ae hfin
  change ∀ᵐ g ∂(Measure.pi fun _ : Site m => Measure.pi fun _ => gaussianReal 0 1), _
  filter_upwards [h5] with g hg
  convert hg using 2
  have hS : ∀ c, masked_Shift R P (fun c => masked_Join t n (z c, g c)) c = masked_Shift R P v₀ c :=
    fun c => rfl
  have hA : masked_Abs s τ spec R P (fun c => masked_Join t n (z c, g c)) =
      masked_Abs s τ spec R P v₀ := rfl
  ext i j
  rw [Matrix.add_apply, submatrix_apply, submatrix_apply, masked_arg_apply, masked_arg_apply, hA]
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, masked_ham_apply, masked_ham_apply]
    simp only [ite_true]
    have h6 : atCentres b q m (masked_Shift R P fun c => masked_Join t n (z c, g c)) (e i) =
      atCentres b q m (masked_Shift R P v₀) (e i) := rfl
    rw [h6]
    simp only [hv₀, masked_Join, Pi.zero_apply, zero_div, div_eq_inv_mul]
    push_cast
    ring
  · have h' : e i ≠ e j := fun h' => h (he h')
    rw [Matrix.diagonal_apply_ne _ h, masked_ham_apply, masked_ham_apply]
    simp only [ite_eq_right h', add_zero]

/-- Almost surely the pencil of a state is invertible. -/
theorem masked_arg_ae (hχ : IsShiftCutoff χ) (ht : t.IsTileLaw s)
    (hl : IsProbabilityMeasure (t.law s ν)) (spec dsp : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) :
    ∀ᵐ v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n),
      IsUnit (scatArg (masked_Ham s dsp R P v) (masked_Abs s τ spec R P v) s.E 0).det := by
  have := masked_det_ae (m := m) (n := n) (A := A) (τ := τ) hχ ht hl spec dsp R P id
    Function.injective_id
  simpa only [submatrix_id_id] using this

end Generic

end

/-! ### The rate in mean -/

section Drift

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {spec dsp : Site (b * m * q) → ℝ} {Cm : ℝ}
  {f : Site (b * m * q) → ℝ} {w : (Site m → masked_Red t n) → ℝ} {ξ ε θ δ : ℝ}

/-- The mean with one tile replaced by an independent one. -/
private theorem masked_tile_integral (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (c : Site m) {F : (Site m → masked_Red t n) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ v, |F v| ≤ C) :
    ∫ v, F v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) =
      ∫ v, ∫ x, F (Function.update v c x) ∂masked_RedLaw χ s A τ t ν n
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  have hmp := masked_resample (fun _ : Site m => masked_RedLaw χ s A τ t ν n) c
  have hFc : Measurable fun p : (Site m → masked_Red t n) × masked_Red t n =>
      F (Function.update p.1 c p.2) := hF.comp hmp.measurable
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq]
  exact integral_prod _ (masked_integrable hFc fun p => hC _)

/-- (44.2) [eq:A3] in mean, at a contact on which the weight does not depend. -/
private theorem masked_drift_le (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (ht : t.IsTileLaw s) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hspec : masked_OffCore b q m s.rc spec) (hdsp : masked_OffCore b q m s.rc dsp)
    (hf : ∀ x y, |f x - f y| ≤ 1) (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    {R : Finset (Site m)} {P : Finset (Site m × Fin n)} {c : Site m} (hc : c ∉ R)
    (hopen : ∃ k, (c, k) ∉ P) (hwc : ∀ v x, w (Function.update v c x) = w v) :
    masked_Drift χ s A τ ν spec dsp f w R P c ≤
      ε * ∫ v, w v * masked_Mark s τ spec dsp f R P v c
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) +
        (masked_Chan b q m spec).card * δ := by
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) h.cut h.prob
  have hCm : 0 ≤ Cm := (norm_nonneg _).trans (h.mean 0)
  have hk := fun v => masked_ctx_ker h hf (dsp := dsp) R P v c
  have hM := fun v => masked_mark_mem h hf (dsp := dsp) (R := R) (P := P) v c
  have hkm : Measurable fun v => w v * masked_Ker χ s A τ spec dsp f R P v c :=
    hw.mul (masked_meas_ker (dsp := dsp) (f := f) h R P c)
  have hMm : Measurable fun v => w v * masked_Mark s τ spec dsp f R P v c := hw.mul
      (masked_meas_mark (s := s) (τ := τ) (t := t) (spec := spec) (dsp := dsp)
    (f := f) (R := R) (P := P) c)
  have hkb : ∀ v, |w v * masked_Ker χ s A τ spec dsp f R P v c| ≤ Cm := fun v => by
    rw [abs_of_nonneg (mul_nonneg (hw1 v).1 (hk v).1)]
    nlinarith [hw1 v, hk v]
  have hMb : ∀ v, |w v * masked_Mark s τ spec dsp f R P v c| ≤ 1 := fun v => by
    rw [abs_of_nonneg (mul_nonneg (hw1 v).1 (hM v).1)]
    nlinarith [hw1 v, hM v]
  have hD : ∀ᵐ v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n),
      IsUnit (masked_Out s τ spec dsp R P v c).det :=
    masked_det_ae h.cut ht h.prob spec dsp R P _ Subtype.val_injective
  have hup : Measurable fun p : (Site m → masked_Red t n) × masked_Red t n =>
      Function.update p.1 c p.2 := masked_meas_update c
  unfold masked_Drift
  rw [masked_tile_integral h.cut h.prob c hkm hkb, masked_tile_integral h.cut h.prob c hMm hMb]
  simp only [hwc, integral_const_mul]
  have hi1 : Integrable (fun v => w v * ∫ x, masked_Ker χ s A τ spec dsp f R P
      (Function.update v c x) c ∂masked_RedLaw χ s A τ t ν n)
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
    refine masked_integrable (C := Cm) (hw.mul (masked_meas_partial
      ((masked_meas_ker h R P c).comp hup))) fun v => ?_
    have h1 := masked_partial_le (μ := masked_RedLaw χ s A τ t ν n)
      (f := fun x => w v * masked_Ker χ s A τ spec dsp f R P (Function.update v c x) c)
      (fun x => by have := hkb (Function.update v c x); rwa [hwc] at this)
    rwa [integral_const_mul] at h1
  have hi2 : Integrable (fun v => w v * ∫ x, masked_Mark s τ spec dsp f R P
      (Function.update v c x) c ∂masked_RedLaw χ s A τ t ν n)
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
    refine masked_integrable (C := 1) (hw.mul (masked_meas_partial
      ((masked_meas_mark c).comp hup))) fun v => ?_
    have h1 := masked_partial_le (μ := masked_RedLaw χ s A τ t ν n)
      (f := fun x => w v * masked_Mark s τ spec dsp f R P (Function.update v c x) c)
      (fun x => by have := hMb (Function.update v c x); rwa [hwc] at this)
    rwa [integral_const_mul] at h1
  have hc0 : 0 ≤ ((masked_Chan b q m spec).card : ℝ) * δ := by positivity
  calc _ ≤ ∫ v, (ε * (w v * ∫ x, masked_Mark s τ spec dsp f R P (Function.update v c x) c
        ∂masked_RedLaw χ s A τ t ν n) + (masked_Chan b q m spec).card * δ)
          ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
        refine integral_mono_ae hi1 ((hi2.const_mul ε).add (integrable_const _)) ?_
        filter_upwards [hD] with v hv
        have h1 := masked_tile_incident h ht hinc hξ hδ hspec hdsp hf hc hopen v hv
        have h2 := mul_le_mul_of_nonneg_left h1 (hw1 v).1
        nlinarith [mul_le_mul_of_nonneg_right (hw1 v).2 hc0]
    _ = _ := by
        rw [integral_add (hi2.const_mul ε) (integrable_const _), integral_const_mul]
        simp

/-- The drift at any contact, with the bound of the update coefficient. -/
private theorem masked_drift_row (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (hf : ∀ x y, |f x - f y| ≤ 1) (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (c : Site m) :
    masked_Drift χ s A τ ν spec dsp f w R P c ≤
      Cm * ∫ v, w v * masked_Mark s τ spec dsp f R P v c
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) h.cut h.prob
  have hM := fun v => masked_mark_mem h hf (dsp := dsp) (R := R) (P := P) v c
  have hMm := hw.mul (masked_meas_mark (s := s) (τ := τ) (t := t) (spec := spec) (dsp := dsp)
    (f := f) (R := R) (P := P) c)
  have hMb : ∀ v, |w v * masked_Mark s τ spec dsp f R P v c| ≤ 1 := fun v => by
    rw [abs_of_nonneg (mul_nonneg (hw1 v).1 (hM v).1)]
    nlinarith [hw1 v, hM v]
  rw [← integral_const_mul]
  refine integral_mono (masked_ctx_int_ker h hf hw hw1 R P c)
    ((masked_integrable hMm hMb).const_mul _) fun v => ?_
  have h0 : masked_Ker χ s A τ spec dsp f R P v c ≤ Cm * masked_Mark s τ spec dsp f R P v c := by
    unfold masked_Ker masked_Mark
    split_ifs
    · exact mul_le_mul_of_nonneg_right (h.mean _) (masked_row_nonneg _ _ _)
    · simp
  simp only
  nlinarith [mul_le_mul_of_nonneg_left h0 (hw1 v).1]

/-- The sum of the weighted rows of the marked contacts. -/
private theorem masked_mark_int (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (hf : ∀ x y, |f x - f y| ≤ 1) (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (R : Finset (Site m)) (P : Finset (Site m × Fin n)) (B : Finset (Site m)) :
    ∑ c ∈ B, ∫ v, w v * masked_Mark s τ spec dsp f R P v c
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) ≤
      masked_Mean χ s A τ ν spec dsp f w R P := by
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) h.cut h.prob
  have hi : ∀ c ∈ B, Integrable (fun v => w v * masked_Mark s τ spec dsp f R P v c)
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := fun c _ => by
    refine masked_integrable (C := 1) (hw.mul (masked_meas_mark c)) fun v => ?_
    have := masked_mark_mem h hf (dsp := dsp) (R := R) (P := P) v c
    rw [abs_of_nonneg (mul_nonneg (hw1 v).1 this.1)]
    nlinarith [hw1 v]
  unfold masked_Mean
  rw [← integral_finsetSum _ hi]
  refine integral_mono (integrable_finsetSum _ hi) (masked_ctx_int h hf hw hw1 R P) fun v => ?_
  simp only
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (masked_mark_sum B v) (hw1 v).1

/-- The rate of the mean when the weight does not depend on the closing contacts. -/
private theorem masked_rate_le (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (ht : t.IsTileLaw s) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hspec : masked_OffCore b q m s.rc spec) (hdsp : masked_OffCore b q m s.rc dsp)
    (hf : ∀ x y, |f x - f y| ≤ 1) (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    {R B : Finset (Site m)} (hB : Disjoint B R)
    (hwc : ∀ c ∈ B, ∀ v x, w (Function.update v c x) = w v) (P₀ P : Finset (Site m × Fin n)) :
    ∑ a ∈ (B ×ˢ Finset.univ) \ P, (masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ insert a P) -
      masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P)) ≤
      4 * ε * masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P) +
        4 * (B.card * ((masked_Chan b q m spec).card * δ)) := by
  refine (masked_rate h hf hw hw1 hB (fun c hc k _ v y => hwc c hc v _) P).trans ?_
  have hsub : masked_Open B (P₀ ∪ P) ⊆ B := Finset.filter_subset _ _
  have h1 : ∑ c ∈ masked_Open B (P₀ ∪ P), masked_Drift χ s A τ ν spec dsp f w R (P₀ ∪ P) c ≤
      ∑ c ∈ masked_Open B (P₀ ∪ P), (ε * ∫ v, w v * masked_Mark s τ spec dsp f R (P₀ ∪ P) v c
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) +
        (masked_Chan b q m spec).card * δ) := by
    refine Finset.sum_le_sum fun c hc => ?_
    have hcB := hsub hc
    exact masked_drift_le h ht hinc hξ hδ hspec hdsp hf hw hw1 (Finset.disjoint_left.1 hB hcB)
      (Finset.mem_filter.1 hc).2 (hwc c hcB)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (masked_mark_int (dsp := dsp) h hf hw hw1 R (P₀ ∪ P)
    (masked_Open B (P₀ ∪ P))) hε
  have h3 : ((masked_Open B (P₀ ∪ P)).card : ℝ) * ((masked_Chan b q m spec).card * δ) ≤
      B.card * ((masked_Chan b q m spec).card * δ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  nlinarith

end Drift

/-! ### The energy along a pass (§59.1.1) -/

section Bern

variable {Λ : Type*} [DecidableEq Λ]

private theorem masked_bern_swap (A B : Finset Λ) (p r : Λ → ℝ) (g : Finset Λ → Finset Λ → ℝ) :
    masked_Bern A p (fun P => masked_Bern B r fun P' => g P P') =
      masked_Bern B r fun P' => masked_Bern A p fun P => g P P' := by
  unfold masked_Bern
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem masked_bern_sum {κ : Type*} (I : Finset κ) (A : Finset Λ) (p : Λ → ℝ)
    (g : κ → Finset Λ → ℝ) :
    masked_Bern A p (fun P => ∑ k ∈ I, g k P) = ∑ k ∈ I, masked_Bern A p (g k) := by
  unfold masked_Bern
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem masked_bern_sub (A : Finset Λ) (p : Λ → ℝ) (g g' : Finset Λ → ℝ) :
    masked_Bern A p (fun P => g P - g' P) = masked_Bern A p g - masked_Bern A p g' := by
  unfold masked_Bern
  simp only [mul_sub, Finset.sum_sub_distrib]

end Bern

section Passes

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {spec dsp : Site (b * m * q) → ℝ} {Cm : ℝ}
  {f : Site (b * m * q) → ℝ} {w : (Site m → masked_Red t n) → ℝ} {ξ ε θ δ : ℝ}

private theorem masked_mean_nonneg (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) : 0 ≤ masked_Mean χ s A τ ν spec dsp f w R P :=
  integral_nonneg fun v => mul_nonneg (hw1 v).1 (masked_dataEnergy_nonneg _ _)

/-- The error of a pass over the contacts `B`: the terminal closures. -/
def masked_Term (s : TileScale) (A τ : ℝ) (spec : Site (b * m * q) → ℝ) (B : Finset (Site m))
    (S : ℝ) : ℝ :=
  3 * (masked_Chan b q m spec).card * s.p / A * (B.card * (Real.exp (-S) + τ))

/-- The additive rate of a pass over the contacts `B`. -/
def masked_Err (spec : Site (b * m * q) → ℝ) (B : Finset (Site m)) (δ : ℝ) : ℝ :=
  4 * (B.card * ((masked_Chan b q m spec).card * δ))

/-- A pass over contacts on which the weight does not depend. -/
theorem masked_pass_free (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (ht : t.IsTileLaw s) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hspec : masked_OffCore b q m s.rc spec) (hdsp : masked_OffCore b q m s.rc dsp)
    (hf : ∀ x y, |f x - f y| ≤ 1) (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    {R B : Finset (Site m)} (hB : Disjoint B R)
    (hwc : ∀ c ∈ B, ∀ v x, w (Function.update v c x) = w v) (P₀ : Finset (Site m × Fin n))
    {S : ℝ} (hS : 0 ≤ S) :
    masked_Mean χ s A τ ν spec dsp f w (R ∪ B) P₀ ≤ Real.exp (4 * ε * S) *
      (masked_Mean χ s A τ ν spec dsp f w R P₀ + S * masked_Err spec B δ) +
        masked_Term s A τ spec B S := by
  refine (masked_pass_end h hf hw hw1 hB (fun c hc κ _ v y => hwc c hc v _) hS).trans ?_
  refine add_le_add_left ?_ _
  have h1 := masked_bern_gronwall (B ×ˢ (Finset.univ : Finset (Fin n)))
    (fun P => masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P)) (κ := 4 * ε) (e := masked_Err spec B δ)
    hS (by positivity) (by unfold masked_Err; positivity)
    (fun P _ => masked_mean_nonneg hw1 _ _)
    (fun P _ => masked_rate_le h ht hinc hξ hε hδ hspec hdsp hf hw hw1 hB hwc P₀ P) S
    ⟨hS, le_rfl⟩
  rwa [Finset.union_empty] at h1

/-- A pass with a weight that depends on the past only: the weight is dropped in the drift. -/
theorem masked_pass_weight (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (ht : t.IsTileLaw s) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hspec : masked_OffCore b q m s.rc spec) (hdsp : masked_OffCore b q m s.rc dsp)
    (hf : ∀ x y, |f x - f y| ≤ 1) (hw : Measurable w) (hw1 : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    {R B : Finset (Site m)} (hB : Disjoint B R) {P₀ : Finset (Site m × Fin n)}
    (hwc : ∀ c ∈ B, ∀ κ, (∀ k, κ = some k → (c, k) ∉ P₀) → ∀ v y, w (masked_Put v c κ y) = w v)
    {S : ℝ} (hS : 0 ≤ S) :
    masked_Mean χ s A τ ν spec dsp f w (R ∪ B) P₀ ≤ masked_Mean χ s A τ ν spec dsp f w R P₀ +
      S * (4 * ε * (Real.exp (4 * ε * S) * (masked_Mean χ s A τ ν spec dsp f
        (fun _ : Site m → masked_Red t n => 1) R P₀ +
        S * masked_Err spec B δ)) + masked_Err spec B δ) + masked_Term s A τ spec B S := by
  refine (masked_pass_end h hf hw hw1 hB hwc hS).trans ?_
  refine add_le_add_left ?_ _
  have h01 : ∀ v : Site m → masked_Red t n, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hrate : ∀ P : Finset (Site m × Fin n), ∑ a ∈ (B ×ˢ Finset.univ) \ P,
      (masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ insert a P) -
        masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P)) ≤
      4 * ε * masked_Mean χ s A τ ν spec dsp f (fun _ : Site m → masked_Red t n => 1) R (P₀ ∪ P) +
        masked_Err spec B δ := by
    intro P
    refine (masked_rate h hf hw hw1 hB (fun c hc k hk v y => hwc c hc (some k)
      (fun k' hk' => by rw [← Option.some.inj hk']; exact hk) v y) P).trans ?_
    have hsub : masked_Open B (P₀ ∪ P) ⊆ B := Finset.filter_subset _ _
    have h1 : ∑ c ∈ masked_Open B (P₀ ∪ P), masked_Drift χ s A τ ν spec dsp f w R (P₀ ∪ P) c ≤
        ∑ c ∈ masked_Open B (P₀ ∪ P), (ε * ∫ v, 1 * masked_Mark s τ spec dsp f R (P₀ ∪ P) v c
          ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) +
          (masked_Chan b q m spec).card * δ) := by
      refine Finset.sum_le_sum fun c hc => le_trans ?_ (masked_drift_le h ht hinc hξ hδ hspec hdsp
        hf (w := fun _ => 1) measurable_const h01 (Finset.disjoint_left.1 hB (hsub hc))
        (Finset.mem_filter.1 hc).2 fun _ _ => rfl)
      refine integral_mono (masked_ctx_int_ker h hf hw hw1 R _ c)
        (masked_ctx_int_ker h hf measurable_const h01 R _ c) fun v => ?_
      exact mul_le_mul_of_nonneg_right (hw1 v).2 (masked_ctx_ker h hf R _ v c).1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (masked_mark_int (dsp := dsp) (w := fun _ => 1) h hf
      measurable_const h01 R (P₀ ∪ P) (masked_Open B (P₀ ∪ P))) hε
    have h3 : ((masked_Open B (P₀ ∪ P)).card : ℝ) * ((masked_Chan b q m spec).card * δ) ≤
        B.card * ((masked_Chan b q m spec).card * δ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    unfold masked_Err
    nlinarith
  have hg := masked_bern_gronwall (B ×ˢ (Finset.univ : Finset (Fin n)))
    (fun P => masked_Mean χ s A τ ν spec dsp f (fun _ : Site m → masked_Red t n => 1) R (P₀ ∪ P))
      (κ := 4 * ε)
    (e := masked_Err spec B δ) hS (by positivity) (by unfold masked_Err; positivity)
    (fun P _ => masked_mean_nonneg h01 _ _)
    (fun P _ => masked_rate_le h ht hinc hξ hε hδ hspec hdsp hf measurable_const h01 hB
      (fun _ _ _ _ => rfl) P₀ P)
  have h2 := masked_bern_ftc (B ×ˢ (Finset.univ : Finset (Fin n)))
    (fun P => masked_Mean χ s A τ ν spec dsp f w R (P₀ ∪ P)) hS
    (fun _ => 4 * ε * (Real.exp (4 * ε * S) * (masked_Mean χ s A τ ν spec dsp f
        (fun _ : Site m → masked_Red t n => 1) R P₀ +
        S * masked_Err spec B δ)) + masked_Err spec B δ) intervalIntegrable_const fun r hr => by
      refine (masked_bern_mono (fun _ => masked_exp_mem hr.1) fun P _ => hrate P).trans ?_
      rw [masked_bern_add, masked_bern_mul, masked_bern_const]
      have h3 := hg r hr
      rw [Finset.union_empty] at h3
      gcongr
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Finset.union_empty] at h2
  exact h2

/-- A pass started at the time `T`, averaged over the pieces closed by that time, when the rows of
the marked contacts are small at every later time. -/
theorem masked_pass_outer (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (hf : ∀ x y, |f x - f y| ≤ 1)
    {w : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ} (hw : ∀ P, Measurable (w P))
    (hw1 : ∀ P v, 0 ≤ w P v ∧ w P v ≤ 1) {R B : Finset (Site m)} (hB : Disjoint B R)
    (hwc : ∀ P₀, ∀ c ∈ B, ∀ κ, (∀ k, κ = some k → (c, k) ∉ P₀) → ∀ v y,
      w P₀ (masked_Put v c κ y) = w P₀ v)
    {S T k : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hk : ∀ r ∈ Set.Icc 0 S, masked_Bern (Finset.univ : Finset (Site m × Fin n))
      (fun a => 1 - Real.exp (-(if a.1 ∈ B then T + r else T)))
      (fun P => ∑ c ∈ B, ∫ v, masked_Mark s τ spec dsp f R P v c
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)) ≤ k) :
    masked_Bern Finset.univ (fun _ => 1 - Real.exp (-T))
        (fun P => masked_Mean χ s A τ ν spec dsp f (w P) (R ∪ B) P) ≤
      masked_Bern Finset.univ (fun _ => 1 - Real.exp (-T))
        (fun P => masked_Mean χ s A τ ν spec dsp f (w P) R P) + S * (4 * Cm * k) +
        masked_Term s A τ spec B S := by
  have hCm : 0 ≤ Cm := (norm_nonneg _).trans (h.mean 0)
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) h.cut h.prob
  have hpT : ∀ _ : Site m × Fin n, 0 ≤ 1 - Real.exp (-T) ∧ 1 - Real.exp (-T) ≤ 1 :=
    fun _ => masked_exp_mem hT
  have hmk : ∀ P (c : Site m), 0 ≤ ∫ v, masked_Mark s τ spec dsp f R P v c
      ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := fun P c =>
    integral_nonneg fun v => (masked_mark_mem h hf v c).1
  set G : Finset (Site m × Fin n) → ℝ := fun P => masked_Bern Finset.univ
    (fun _ => 1 - Real.exp (-T)) fun P₀ => masked_Mean χ s A τ ν spec dsp f (w P₀) R (P₀ ∪ P) with
      hG
  have h1 : masked_Bern Finset.univ (fun _ => 1 - Real.exp (-T))
      (fun P => masked_Mean χ s A τ ν spec dsp f (w P) (R ∪ B) P) ≤
      masked_Bern (B ×ˢ Finset.univ) (fun _ => 1 - Real.exp (-S)) G +
        masked_Term s A τ spec B S := by
    refine (masked_bern_mono hpT fun P₀ _ => masked_pass_end h hf (hw P₀) (hw1 P₀) hB
      (hwc P₀) hS).trans ?_
    rw [masked_bern_add, masked_bern_const, masked_bern_swap]
    rfl
  have hrate : ∀ P : Finset (Site m × Fin n), ∑ a ∈ (B ×ˢ Finset.univ) \ P, (G (insert a P) - G P) ≤
      4 * Cm * masked_Bern Finset.univ (fun _ => 1 - Real.exp (-T)) fun P₀ =>
        ∑ c ∈ B, ∫ v, masked_Mark s τ spec dsp f R (P₀ ∪ P) v c
          ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
    intro P
    simp only [hG, ← masked_bern_sub]
    rw [← masked_bern_sum, ← masked_bern_mul]
    refine masked_bern_mono hpT fun P₀ _ => ?_
    refine (masked_rate h hf (hw P₀) (hw1 P₀) hB (fun c hc k hk v y => hwc P₀ c hc (some k)
      (fun k' hk' => by rw [← Option.some.inj hk']; exact hk) v y) P).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun c _ => (masked_drift_row h hf (hw P₀) (hw1 P₀) R _ c).trans
      (mul_le_mul_of_nonneg_left ?_ hCm)).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun c _ _ => mul_nonneg hCm (hmk _ c))
    have hi : ∀ g : (Site m → masked_Red t n) → ℝ, Measurable g → (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
        Integrable (fun v => g v * masked_Mark s τ spec dsp f R (P₀ ∪ P) v c)
          (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := fun g hg hg1 => by
      refine masked_integrable (C := 1) (hg.mul (masked_meas_mark c)) fun v => ?_
      have := masked_mark_mem h hf (dsp := dsp) (R := R) (P := P₀ ∪ P) v c
      rw [abs_of_nonneg (mul_nonneg (hg1 v).1 this.1)]
      nlinarith [hg1 v]
    have h2 := hi (fun _ => 1) measurable_const fun _ => ⟨zero_le_one, le_rfl⟩
    simp only [one_mul] at h2
    refine integral_mono (hi _ (hw P₀) (hw1 P₀)) h2 fun v => ?_
    have := (masked_mark_mem h hf (dsp := dsp) (R := R) (P := P₀ ∪ P) v c).1
    simp only
    nlinarith [hw1 P₀ v]
  have h2 := masked_bern_ftc (B ×ˢ (Finset.univ : Finset (Fin n))) G hS (fun _ => 4 * Cm * k)
    intervalIntegrable_const fun r hr => by
      refine (masked_bern_mono (fun _ => masked_exp_mem hr.1) fun P _ => hrate P).trans ?_
      rw [masked_bern_mul, masked_bern_swap, masked_bern_comp _ _ _ fun P => ∑ c ∈ B, ∫ v,
        masked_Mark s τ spec dsp f R P v c
          ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)]
      refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (hk r hr)) (by positivity)
      congr 1
      funext a
      by_cases ha : a.1 ∈ B
      · rw [ite_eq_left (Finset.mem_product.2 ⟨ha, Finset.mem_univ _⟩), ite_eq_left ha, neg_add,
          Real.exp_add]
        ring
      · rw [ite_eq_right fun h' => ha (Finset.mem_product.1 h').1, ite_eq_right ha]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  have h3 : G ∅ = masked_Bern Finset.univ (fun _ => 1 - Real.exp (-T))
      (fun P => masked_Mean χ s A τ ν spec dsp f (w P) R P) := by
    simp only [hG, Finset.union_empty]
  linarith

end Passes

end AndersonEdge
