module

public import AndersonEdge.Incident.Exterior
public import AndersonEdge.Removal.Masked

/-!
# Removal of one alternative

The mixed law (64.2) [disp:recursion:2], (66.4) [disp:growing:4] has marked contacts, which have
clocks, and contacts of the second alternative, which are kept. The removal of the marked contacts
bounds the energy of the law with the second alternative alone, (64.3) [disp:recursion:3], at every
finite number of pieces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

section

variable {b q : ℕ} [NeZero b] [NeZero q]

/-- The energy `N⁻² E Σ d_i` in units at the time `r` of the marked contacts of a mixed law; the
contacts of the second alternative are kept (§64.2). -/
def mixEnergy (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ) (m n : ℕ)
    [NeZero m] (r : ℝ) : ℝ :=
  (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) /
    (q : ℝ) ^ 2 ∂fullLaw χ s A τ t ν m n

/-- The Hamiltonian and the strengths of a sample of the law with the second alternative alone. -/
def lateHam (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (w : Site m → t.Sample) :
    Matrix (Site (b * m * q)) (Site (b * m * q)) ℝ × (Site (b * m * q) → ℝ) :=
  (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2),
    atCentres b q m fun c => if (w c).1 = 2 then s.σ' else 0)

/-- The energy of the law with the second alternative alone, in units. -/
def lateEnergy (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] : ℝ :=
  (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy
    (scatMatrix (lateHam s t m w).1 (lateHam s t m w).2 s.E 0) / (q : ℝ) ^ 2
      ∂(Measure.pi fun _ : Site m => t.lateLaw s)

end

/-! ### The states with marked contacts -/

section States

open Anderson2D.Comparison

/-! ### The scattering matrix under a change at one site -/

section Scat

variable {N : ℕ} [NeZero N]

/-- A singular argument gives the scattering matrix `1`. -/
private theorem early_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

omit [NeZero N] in
/-- The argument after a change of the diagonal and of the strengths. -/
private theorem early_scatArg_change (H : Matrix (Site N) (Site N) ℝ) (a a' d : Site N → ℝ)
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
private theorem early_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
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
private theorem early_singular_change {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (a' d : Site N → ℝ)
    (hd : ∀ x, a x = 0 → d x = 0 ∧ a' x = 0) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ¬ IsUnit (scatArg (H + Matrix.diagonal d) a' E 0).det := by
  rw [isUnit_iff_ne_zero, not_not] at h ⊢
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩
  rw [early_scatArg_change H a, Matrix.add_mulVec, hv, zero_add]
  funext x
  rw [Matrix.mulVec_diagonal]
  by_cases hx : a x = 0
  · simp [hd x hx, hx]
  · simp [early_kernel hH ha E hv x hx]

/-- The change of the scattering matrix when the shift and the strength of one site change. -/
private theorem early_rank_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (p : Site N) (hap : 0 < a p) (hinv : IsUnit (scatArg H a E 0).det) (δ g : ℝ) (hg : 0 ≤ g)
    (lam d : ℂ) (hlam : lam = (δ : ℂ) - Complex.I * ((g - a p : ℝ) : ℂ))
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
  have hr0 : ((Real.sqrt (a p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hap).ne'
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
    rw [early_scatArg_change H a, hP]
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
      have e1 : G' = G - Matrix.of fun u v => lam / d * G u p * G p v := by ext u v; simp [hG']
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
      have : G u p - lam / d * G u p * G p p = G u p / d := by field_simp; rw [hd']; ring
      rw [this]
      ring
    · rw [hS', hS p u, Matrix.one_apply_ne (Ne.symm hu)]
      simp only [Function.update_of_ne hu, Function.update_self]
      rw [← hsq]
      have : G p u - lam / d * G p p * G p u = G p u / d := by field_simp; rw [hd']; ring
      rw [this]
      ring

/-- The quadratic form of data that vanish at `c` when the block off `c` changes by
`k g gᵀ`. -/
private theorem early_dataForm_step {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℂ}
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
private theorem early_row_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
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
private theorem early_dataEnergy_nonneg {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ) (x : ι → ℝ) :
    0 ≤ dataEnergy S x := by unfold dataEnergy; positivity

/-- The data energy of the identity vanishes. -/
private theorem early_dataEnergy_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    dataEnergy (1 : Matrix ι ι ℂ) x = 0 := by
  unfold dataEnergy
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-- The determinant of a measurably parametrised complex matrix is measurable. -/
private theorem early_meas_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun t => M t i j) :
    Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

/-- The entries of the inverse of a measurably parametrised complex matrix are measurable. -/
private theorem early_meas_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) :
    Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (early_meas_det M hM).inv.mul (early_meas_det _ fun a c => ?_)
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a c

/-- The data energy of a measurably parametrised matrix is measurable. -/
private theorem early_meas_dataEnergy {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (S : α → Matrix ι ι ℂ) (hS : ∀ i j, Measurable fun t => S t i j) (x : ι → ℝ) :
    Measurable fun t => dataEnergy (S t) x := by
  unfold dataEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hS i j).norm.pow_const 2).mul measurable_const

/-- The update coefficient at a phase of modulus one. -/
private theorem early_gamma_bound {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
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
private theorem early_piece_step (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ} (E : ℝ)
    (c : Site N) {b : ℝ} (hb : 0 < b) (hbc : b ≤ a c) (hinv : IsUnit (scatArg H a E 0).det) (y : ℝ)
    (w : ℂ) (hw : w = 1 + ((b / a c : ℝ) : ℂ) * (scatMatrix H a E 0 c c - 1)) :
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
  obtain ⟨h1, h2⟩ := early_rank_one H a E c hac hinv y (a c - b) (by linarith)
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
    exact early_scat_singular _ _ _ (h1 (by rw [hkey, h0, zero_mul]))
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
private theorem early_drift_abstract {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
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
      early_row_zero hU hsym c hr fun h => hu (h ▸ hx)
    have hle : ∀ y, dataEnergy (S' y) x ≤ dataEnergy S x := by
      intro y
      by_cases h0 : 1 - w * closePhase b y = 0
      · rw [(hstep y).1 h0, early_dataEnergy_one]; exact early_dataEnergy_nonneg _ _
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
      integral_mono_of_nonneg (ae_of_all _ fun y => early_dataEnergy_nonneg _ _)
        (integrable_const _) (ae_of_all _ hle)
    rw [integral_const, probReal_univ, one_smul] at hi
    linarith
  · have hr2 : ‖S c c‖ < 1 := lt_of_le_of_ne hr1 hr
    have hw2 : ‖w‖ < 1 := by nlinarith
    set γ := fun y : ℝ => closeGamma w (closePhase b y) with hγ
    have hγb := fun y => (early_gamma_bound hb hw2 y).2
    have hγm : Measurable γ := by
      simp only [hγ, closeGamma, closePhase]
      fun_prop
    have hγi : Integrable γ ν := Integrable.of_bound hγm.aestronglyMeasurable _ (ae_of_all _ hγb)
    have hμ : closeMean ν b w = ∫ y, γ y ∂ν := by simp [closeMean, hw2.ne, hγ]
    set Q := traceQ S x c with hQ
    have hle : ∀ y, dataEnergy (S' y) x ≤ dataEnergy S x - 4 * p * (γ y * Q).re := by
      intro y
      rw [hform y, hformS, early_dataForm_step hsym x c hx (((p : ℝ) : ℂ) * γ y)
        ((hstep y).2 (early_gamma_bound hb hw2 y).1)]
      have e1 : (((p : ℝ) : ℂ) * γ y * Q).re = p * (γ y * Q).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      rw [e1]
      have : 0 ≤ ‖((p : ℝ) : ℂ) * γ y‖ ^ 2 * (∑ i, x i * ‖S i c‖ ^ 2) ^ 2 := by positivity
      linarith
    have hre : Integrable (fun y => (γ y * Q).re) ν := (hγi.mul_const _).re
    have h1 : ∫ y, dataEnergy (S' y) x ∂ν ≤ ∫ y, (dataEnergy S x - 4 * p * (γ y * Q).re) ∂ν :=
      integral_mono_of_nonneg (ae_of_all _ fun y => early_dataEnergy_nonneg _ _)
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
private theorem early_piece_drift {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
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
      rw [early_scat_singular _ _ _ (early_singular_change hH ha E _ _ (fun u hu => ?_) hinv),
        early_dataEnergy_one]
      have : u ≠ c := fun h => hac.ne' (h ▸ hu)
      simp [this, hu]
    simp only [h1, integral_zero]
    have := early_dataEnergy_nonneg (scatMatrix H a E 0) x
    have := hb.le
    positivity
  exact early_drift_abstract hU hsym _ (fun y => (masked_scat_unitary (hH' y) ha' E).1) c hb
    (div_pos hb hac) ((div_le_one hac).2 hbc) _ rfl
    (fun y => early_piece_step H E c hb hbc hinv y _ rfl) ν x hx

end Scat

/-! ### Independent closures and rate-one clocks -/

section Bern

variable {Λ : Type*} [DecidableEq Λ]

private theorem early_bern_empty (p : Λ → ℝ) (g : Finset Λ → ℝ) : masked_Bern ∅ p g = g ∅ := by
  simp [masked_Bern]

/-- One more label. -/
private theorem early_bern_insert {A : Finset Λ} {a : Λ} (ha : a ∉ A) (p : Λ → ℝ)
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

private theorem early_bern_zero (A : Finset Λ) (g : Finset Λ → ℝ) :
    masked_Bern A (fun _ => 1 - Real.exp (-(0 : ℝ))) g = g ∅ := by
  induction A using Finset.induction_on generalizing g with
  | empty => exact early_bern_empty _ _
  | insert a A ha ih => rw [early_bern_insert ha, ih, ih]; simp

end Bern

/-! ### The state with given closed pieces -/

section Model

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

private theorem early_site_injective (c : Site m) : Function.Injective (masked_Site b q m c) := by
  intro p p' h
  rw [← masked_tilePos_site c p, h, masked_tilePos_site]

private theorem early_ctr_lt : b / 2 * q < b * q :=
  Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self (Nat.pos_of_neZero b) one_lt_two)
    (Nat.pos_of_neZero q)

/-- Changing the value at one tile changes the function at its centre. -/
private theorem early_atCentres_update (f f' : Site m → ℝ) (c : Site m)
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
  · have : x ≠ centreSite b q m c := fun h' => hx (by rw [h', masked_centre, masked_tilePos_site])
    rw [Function.update_of_ne this, masked_atCentres_off _ hx, masked_atCentres_off _ hx]

variable {s : TileScale} {τ : ℝ} {t : Tile b q}

/-! ### Closing one piece -/

private theorem early_put_fst (v : Site m → masked_Red t n) (c : Site m) (κ : Option (Fin n))
    (y : ℝ) (c' : Site m) : (masked_Put v c κ y c').1 = (v c').1 := by
  unfold masked_Put
  by_cases h : c' = c
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem early_put_snd (v : Site m → masked_Red t n) (c : Site m) (κ : Option (Fin n))
    (y : ℝ) : (masked_Put v c κ y c).2 = Function.update (v c).2 κ y := by
  unfold masked_Put; rw [Function.update_self]

/-- The state only depends on the status, the fields, and the shifts and strengths at the
centres. -/
private theorem early_ham_congr (dsp : Site (b * m * q) → ℝ) {R R' : Finset (Site m)}
    {P P' : Finset (Site m × Fin n)} {v v' : Site m → masked_Red t n}
    (h1 : ∀ c, (v c).1.2.2 = (v' c).1.2.2)
    (h2 : ∀ c, masked_Shift R P v c = masked_Shift R' P' v' c) :
    masked_Ham s dsp R P v = masked_Ham s dsp R' P' v' := by
  unfold masked_Ham
  rw [funext h2, show (fun c => (v c).1.2.2) = fun c => (v' c).1.2.2 from funext h1]

private theorem early_abs_congr (spec : Site (b * m * q) → ℝ) {R R' : Finset (Site m)}
    {P P' : Finset (Site m × Fin n)} {v v' : Site m → masked_Red t n}
    (h2 : ∀ c, masked_Str s τ R P v c = masked_Str s τ R' P' v' c) :
    masked_Abs s τ spec R P v = masked_Abs s τ spec R' P' v' := by
  unfold masked_Abs
  rw [funext h2]

/-- The change of a state at one centre. -/
private theorem early_cst_change (spec dsp : Site (b * m * q) → ℝ) {R R' : Finset (Site m)}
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
        early_atCentres_update _ _ c h1, h3]
      funext x
      simp only [Pi.add_apply]
      by_cases hx : x = centreSite b q m c
      · subst hx; rw [Function.update_self, Pi.single_eq_same, masked_atCentres_centre]; ring
      · rw [Function.update_of_ne hx, Pi.single_eq_of_ne hx]; ring
    unfold masked_Ham torusHam
    rw [hd, ← Matrix.diagonal_add]
    exact (add_assoc _ _ _).symm
  · unfold masked_Abs
    rw [early_atCentres_update _ _ c h2, h4]
    funext x
    simp only [Pi.add_apply]
    by_cases hx : x = centreSite b q m c
    · subst hx; rw [Function.update_self, Function.update_self, masked_atCentres_centre]; ring
    · rw [Function.update_of_ne hx, Function.update_of_ne hx, Pi.add_apply]

/-- The state after the residual piece of a marked contact with no other piece has been closed with
the shift `y`. -/
private theorem early_cst_residual (spec dsp : Site (b * m * q) → ℝ) {R : Finset (Site m)}
    {P : Finset (Site m × Fin n)} (v : Site m → masked_Red t n) {c : Site m}
    (hc : c ∉ R) (hk : ∀ k, (c, k) ∈ P) (h1 : (v c).1.1 = 1) (y : ℝ) :
    masked_Cst s τ spec dsp (insert c R) P (masked_Put v c none y) =
      scatMatrix (masked_Ham s dsp R P v + Matrix.diagonal (Pi.single (centreSite b q m c) y))
        (Function.update (masked_Abs s τ spec R P v) (centreSite b q m c)
          (masked_Abs s τ spec R P v (centreSite b q m c) - s.p * τ)) s.E 0 := by
  refine early_cst_change spec dsp c y _ (early_put_fst v c _ y) (fun c' hc' => ?_)
    (fun c' hc' => ?_) ?_ ?_
  · unfold masked_Shift
    simp [masked_put_of_ne v _ y hc', hc']
  · unfold masked_Str
    simp [masked_put_of_ne v _ y hc', hc']
  · unfold masked_Shift
    rw [early_put_fst, early_put_snd, ite_eq_left h1, ite_eq_left h1, ite_eq_right hc,
      ite_eq_left (Finset.mem_insert_self _ _), Fintype.sum_option, Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Function.update_of_ne (by simp), ite_eq_left (hk k')]
  · unfold masked_Str
    rw [early_put_fst, ite_eq_left h1, ite_eq_left h1, ite_eq_right hc,
      ite_eq_left (Finset.mem_insert_self _ _)]
    have : (Finset.univ.filter fun k' => (c, k') ∉ P) = ∅ := by ext k'; simp [hk k']
    rw [this]
    simp

/-- At a contact that is not marked nothing closes. -/
private theorem early_cst_unmarked (spec dsp : Site (b * m * q) → ℝ) {R R' : Finset (Site m)}
    {P P' : Finset (Site m × Fin n)} {v : Site m → masked_Red t n} {c : Site m} (κ : Option (Fin n))
    (h1 : (v c).1.1 ≠ 1) (hR : ∀ c' ≠ c, (c' ∈ R' ↔ c' ∈ R))
    (hP : ∀ c' ≠ c, ∀ k, ((c', k) ∈ P' ↔ (c', k) ∈ P)) (y : ℝ) :
    masked_Cst s τ spec dsp R' P' (masked_Put v c κ y) = masked_Cst s τ spec dsp R P v := by
  unfold masked_Cst
  rw [early_ham_congr dsp (R' := R) (P' := P) (v' := v) (fun c' => by rw [early_put_fst])
      (fun c' => ?_),
    early_abs_congr spec (R' := R) (P' := P) (v' := v) (fun c' => ?_)]
  · unfold masked_Str
    rw [early_put_fst]
    by_cases h : c' = c
    · subst h; rw [ite_eq_right h1, ite_eq_right h1]
    · simp only [hR c' h, hP c' h]
  · unfold masked_Shift
    rw [early_put_fst]
    by_cases h : c' = c
    · subst h; rw [ite_eq_right h1, ite_eq_right h1]
    · simp only [hR c' h, hP c' h, masked_put_of_ne v _ y h]

end Model

/-! ### Fresh shifts -/

section Laws

/-- A partial integral of a measurable function is measurable. -/
private theorem early_meas_partial {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {f : α → β → ℝ} (hf : Measurable fun p : α × β => f p.1 p.2) :
    Measurable fun x => ∫ y, f x y ∂μ :=
  (hf.stronglyMeasurable.integral_prod_right').measurable

/-- A partial integral of a bounded function is bounded. -/
private theorem early_partial_le {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {f : β → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |∫ y, f y ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  simpa using this

section Pi

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β]

private theorem early_meas_update (c : ι) :
    Measurable fun p : (ι → β) × β => Function.update p.1 c p.2 := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = c
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

/-- Replacing one coordinate by an independent copy preserves a product law. -/
private theorem early_resample (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)] (c : ι) :
    MeasurePreserving (fun p : (ι → β) × β => Function.update p.1 c p.2)
      ((Measure.pi μ).prod (μ c)) (Measure.pi μ) := by
  refine ⟨early_meas_update c, (Measure.pi_eq fun B hB => ?_).symm⟩
  rw [Measure.map_apply (early_meas_update c) (.univ_pi hB)]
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
private theorem early_resample_map {γ : Type*} [MeasurableSpace γ] (μ : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] (ρ : Measure γ) [IsProbabilityMeasure ρ] (c : ι)
    {φ : β × γ → β} (hφ : MeasurePreserving φ ((μ c).prod ρ) (μ c)) :
    MeasurePreserving (fun p : (ι → β) × γ => Function.update p.1 c (φ (p.1 c, p.2)))
      ((Measure.pi μ).prod ρ) (Measure.pi μ) := by
  have hm : Measurable fun p : (ι → β) × γ => Function.update p.1 c (φ (p.1 c, p.2)) :=
    (early_meas_update c).comp (measurable_fst.prodMk
      (hφ.measurable.comp (((measurable_pi_apply c).comp measurable_fst).prodMk measurable_snd)))
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hu := early_meas_update (β := β) c
  have hrs : ∀ F : (ι → β) → ℝ≥0∞, Measurable F →
      ∫⁻ v, ∫⁻ x, F (Function.update v c x) ∂μ c ∂Measure.pi μ = ∫⁻ v, F v ∂Measure.pi μ := by
    intro F hF
    rw [← (early_resample μ c).lintegral_comp hF]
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

private theorem early_meas_put (c : Site m) (κ : Option (Fin n)) :
    Measurable fun p : (Site m → masked_Red t n) × ℝ => masked_Put p.1 c κ p.2 := by
  unfold masked_Put
  refine (early_meas_update c).comp (measurable_fst.prodMk ?_)
  have h : Measurable fun p : (Site m → masked_Red t n) × ℝ => p.1 c :=
    (measurable_pi_apply c).comp measurable_fst
  exact (measurable_fst.comp h).prodMk
    ((early_meas_update κ).comp ((measurable_snd.comp h).prodMk measurable_snd))

/-- A fresh shift for one piece preserves the law of the tiles. -/
private theorem early_put_preserving (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (c : Site m) (κ : Option (Fin n)) :
    MeasurePreserving (fun p : (Site m → masked_Red t n) × ℝ => masked_Put p.1 c κ p.2)
      ((Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n).prod
        (shiftLaw χ A (masked_Scale s τ n κ).toNNReal))
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := fun b => masked_shift_prob hχ A b
  have := masked_red_prob (A := A) (τ := τ) (n := n) hχ hl
  have h1 := early_resample (fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal) κ
  have h2 := (MeasurePreserving.id (t.law s ν)).prod h1
  have h3 := h2.comp (measurePreserving_prodAssoc (t.law s ν) (Measure.pi fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal)
      (shiftLaw χ A (masked_Scale s τ n κ).toNNReal))
  exact early_resample_map (fun _ : Site m => masked_RedLaw χ s A τ t ν n) _ c h3

/-- The mean with a fresh shift for one piece. -/
private theorem early_put_integral (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (c : Site m) (κ : Option (Fin n)) {F : (Site m → masked_Red t n) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ v, |F v| ≤ C) :
    ∫ v, F v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) =
      ∫ v, ∫ y, F (masked_Put v c κ y) ∂shiftLaw χ A (masked_Scale s τ n κ).toNNReal
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := fun b => masked_shift_prob hχ A b
  have := masked_red_prob (A := A) (τ := τ) (n := n) hχ hl
  have hp := early_put_preserving (A := A) (τ := τ) (n := n) (m := m) hχ hl c κ
  have h1 : ∫ v, F v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) =
      ∫ p, F (masked_Put p.1 c κ p.2) ∂((Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν
        n).prod
        (shiftLaw χ A (masked_Scale s τ n κ).toNNReal)) := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, hp.map_eq]
  rw [h1]
  exact integral_prod _ (masked_integrable (hF.comp hp.measurable) fun p => hC _)

end Laws

/-! ### The standing assumptions of a pass -/

section Row

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem early_row_le_one {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {f : ι → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ 1) (x : ι) : masked_Row S f x ≤ 1 := by
  rw [← masked_row_sum hS x]
  refine Finset.sum_le_sum fun u _ => ?_
  have : (f x - f u) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hf x u)
  nlinarith [sq_nonneg ‖S x u‖]

private theorem early_dataEnergy_eq_rows (S : Matrix ι ι ℂ) (f : ι → ℝ) :
    dataEnergy S f = ∑ x, masked_Row S f x := rfl

/-- The data energy is at most the number of the sites with positive strength. -/
private theorem early_dataEnergy_le {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ}
    (hH : Hᵀ = H) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) {f : Site N → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ 1) (X : Finset (Site N)) (hX : ∀ x ∉ X, a x = 0) :
    dataEnergy (scatMatrix H a E 0) f ≤ X.card := by
  rw [early_dataEnergy_eq_rows, ← Finset.sum_subset (Finset.subset_univ X)]
  · refine (Finset.sum_le_card_nsmul X _ 1 fun x _ =>
      early_row_le_one (masked_scat_unitary hH ha E).1 hf x).trans ?_
    simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h : x = u
    · subst h; simp
    · rw [masked_scat_off H a E h (Or.inl (hX x hx))]; simp

/-- The entries of the scattering matrix are measurable in the shift at one site. -/
private theorem early_meas_shifted {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ)
    (a : Site N → ℝ) (E : ℝ) (c i j : Site N) :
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
private theorem early_piece_terminal {N : ℕ} [NeZero N] {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ}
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
  have hm := early_meas_dataEnergy _ (early_meas_shifted H (Function.update a c (a c - b)) E c) f
  have h1 := shiftLaw_tv hχ hA b.toNNReal hm (K := X.card) (fun y => by
    rw [abs_of_nonneg (early_dataEnergy_nonneg _ _)]
    exact early_dataEnergy_le (hH' y) ha' E hf X hX')
  have h2 := early_piece_drift hH ha E c hb hbc (cauchyMeasure 0 b.toNNReal) f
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

variable {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ}
  {spec dsp : Site (b * m * q) → ℝ} {Cm : ℝ} {f : Site (b * m * q) → ℝ}

private theorem early_abs_off (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) {x : Site (b * m * q)} (hx : x ∉ masked_Chan b q m spec) :
    masked_Abs s τ spec R P v x = 0 := by
  unfold masked_Chan at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hx
  unfold masked_Abs
  rw [Pi.add_apply, masked_atCentres_off _ hx.1, hx.2, add_zero]

end Pass

/-! ### Dissipation of a part of the sites -/

section

open scoped ComplexOrder

section Hop

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- A coordinate of the core and its two neighbours stay inside the tile. -/
private theorem early_core_coord {rc : ℕ} (hroom : rc + 1 ≤ b / 2 * q ∧ b / 2 * q + rc + 2 ≤ b * q)
    {p : Fin (b * q) × Fin (b * q)} (hp : p ∈ tileSquare b q rc) :
    (1 ≤ p.1.val ∧ p.1.val + 1 < b * q) ∧ (1 ≤ p.2.val ∧ p.2.val + 1 < b * q) := by
  have hc : ((tileCtr b q).1.val : ℤ) = (b / 2 * q : ℕ) ∧
      ((tileCtr b q).2.val : ℤ) = (b / 2 * q : ℕ) := by
    unfold tileCtr
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt early_ctr_lt, and_self]
  simp only [tileSquare, Set.mem_ofPred_eq] at hp
  rw [hc.1, hc.2] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [abs_le] at h1 h2
  omega

/-- From a site of the core one hops to sites of the same tile, as in the square. -/
private theorem early_hop_core {rc : ℕ} (hroom : rc + 1 ≤ b / 2 * q ∧ b / 2 * q + rc + 2 ≤ b * q)
    (c : Site m) {p : Fin (b * q) × Fin (b * q)} (hp : p ∈ tileSquare b q rc) :
    (∀ p', (Anderson2D.hopping (b * m * q)).map Complex.re (masked_Site b q m c p)
        (masked_Site b q m c p') = tileHop (b * q) p p') ∧
      ∀ x ∉ Set.range (masked_Site b q m c), (Anderson2D.hopping (b * m * q)).map Complex.re
        (masked_Site b q m c p) x = 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := early_core_coord hroom hp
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
      (early_site_injective c).eq_iff, tileHop, Prod.mk.injEq, Fin.mk.injEq]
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

private theorem early_hop_symm (L : ℕ) [NeZero L] : ((Anderson2D.hopping L).map Complex.re)ᵀ =
    (Anderson2D.hopping L).map Complex.re := by
  have h := physHam_symm (ncp := 0) (N := L) 0 (fun _ => 0) ∅ (fun _ => 0)
  simpa [physHam, torusHam] using h

end Hop

end

/-! ### Elimination of the other tiles -/

section Exterior

open scoped ComplexOrder

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

private theorem early_arg_apply {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) : scatArg H a E 0 x y =
      (H x y : ℂ) - if x = y then (E : ℂ) + Complex.I * (a x : ℂ) else 0 := by
  unfold scatArg
  by_cases h : x = y
  · subst h; simp; ring
  · simp [h, Matrix.one_apply_ne h]

end Exterior

/-! ### The full sample as clocks and tiles -/

section Full

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

/-- The states of §57 in these terms. -/
private theorem early_state_eq (spec : Site (b * m * q) → ℝ) (Q : Finset (Site m)) (θ : Site m → ℝ)
    (ω : Site m → FullSample t n) : maskState s τ t spec Q θ ω =
      masked_Cst s τ spec 0 Qᶜ (masked_Set θ fun a => (ω a.1).2.1 a.2) (masked_Part ω) := by
  have h1 : (fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c)) =
      masked_Shift Qᶜ (masked_Set θ fun a => (ω a.1).2.1 a.2) (masked_Part ω) := by
    funext c
    unfold fullShift masked_Shift masked_Part masked_Set
    by_cases h : c ∈ Q <;> simp [h]
  have h2 : (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) =
      masked_Str s τ Qᶜ (masked_Set θ fun a => (ω a.1).2.1 a.2) (masked_Part ω) := by
    funext c
    unfold fullStr masked_Str masked_Part masked_Set
    by_cases h : c ∈ Q <;> simp [h]
  have h3 : (fun c => (masked_Part ω c).1.2.2) = fun c => (ω c).1.2.2 := by
    funext c; simp only [masked_Part]
  unfold maskState masked_Cst masked_Ham masked_Abs
  rw [h1, h2, h3, add_zero]

private theorem early_exp_prob : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private theorem early_full_prob (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν)) :
    IsProbabilityMeasure (fullLaw χ s A τ t ν m n) := by
  have := early_exp_prob
  have := fun b => masked_shift_prob hχ A b
  unfold fullLaw fullTile
  infer_instance

/-- The clocks and the tiles of a full sample are independent. -/
private theorem early_full_split (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν)) :
    MeasurePreserving (fun ω : Site m → FullSample t n => (masked_Clk ω, masked_Part ω))
      (fullLaw χ s A τ t ν m n) ((Measure.pi fun _ : Site m × Fin n => expMeasure 1).prod
        (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)) := by
  have := early_exp_prob
  have hsh := fun b => masked_shift_prob hχ A b
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  set S := Measure.pi fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal with hS
  have h1 : MeasurePreserving (fun x : FullSample t n => (x.2.1, (x.1, x.2.2)))
      (fullTile χ s A τ t ν n)
      ((Measure.pi fun _ : Fin n => expMeasure 1).prod (masked_RedLaw χ s A τ t ν n)) := by
    have h2 := (measurePreserving_prodAssoc (t.law s ν) (Measure.pi fun _ : Fin n => expMeasure 1)
      S).symm
    have h3 := (Measure.measurePreserving_swap (μ := t.law s ν)
      (ν := Measure.pi fun _ : Fin n => expMeasure 1)).prod (MeasurePreserving.id S)
    have h4 := measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => expMeasure 1) (t.law s ν) S
    exact (h4.comp h3).comp h2
  have hft : IsProbabilityMeasure (fullTile χ s A τ t ν n) := by unfold fullTile; infer_instance
  have h5 := measurePreserving_pi (fun _ : Site m => fullTile χ s A τ t ν n)
    (fun _ => (Measure.pi fun _ : Fin n => expMeasure 1).prod (masked_RedLaw χ s A τ t ν n))
    fun _ => h1
  have h6 := measurePreserving_arrowProdEquivProdArrow _ _ (Site m)
    (fun _ => Measure.pi fun _ : Fin n => expMeasure 1) (fun _ => masked_RedLaw χ s A τ t ν n)
  have h7 := (masked_field_proj (expMeasure 1) (fun a : Site m × Fin n => a)
    Function.injective_id).prod (MeasurePreserving.id
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n))
  exact (h7.comp h6).comp h5

private theorem early_meas_set {F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ}
    (hF : ∀ P, Measurable (F P)) (θ : Site m → ℝ) :
    Measurable fun p : (Site m × Fin n → ℝ) × (Site m → masked_Red t n) =>
      F (masked_Set θ p.1) p.2 := by
  have h1 : (fun p : (Site m × Fin n → ℝ) × (Site m → masked_Red t n) => F (masked_Set θ p.1) p.2) =
      fun p => ∑ P : Finset (Site m × Fin n), if masked_Set θ p.1 = P then F P p.2 else 0 := by
    funext p; rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [h1]
  refine Finset.measurable_sum _ fun P _ => Measurable.ite ?_ ((hF P).comp measurable_snd)
    measurable_const
  have h2 : {p : (Site m × Fin n → ℝ) × (Site m → masked_Red t n) | masked_Set θ p.1 = P} =
      ⋂ a : Site m × Fin n, {p | p.1 a ≤ θ a.1 ↔ a ∈ P} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, masked_Set, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [h2]
  refine MeasurableSet.iInter fun a => ?_
  have h3 : MeasurableSet {p : (Site m × Fin n → ℝ) × (Site m → masked_Red t n) |
      p.1 a ≤ θ a.1} := measurableSet_le ((measurable_pi_apply a).comp measurable_fst)
    measurable_const
  by_cases ha : a ∈ P
  · simpa only [ha, iff_true] using h3
  · simp only [ha, iff_false]; exact h3.compl

private theorem early_meas_full (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    {F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ}
    (hF : ∀ P, Measurable (F P)) (θ : Site m → ℝ) :
    Measurable fun ω : Site m → FullSample t n => F (masked_Set θ (masked_Clk ω)) (masked_Part ω) :=
  (early_meas_set hF θ).comp
    (early_full_split (s := s) (A := 0) (τ := 0) (ν := ν) (χ := χ) hχ hl).measurable

/-- The mean over the full sample as a mean over the closed pieces. -/
private theorem early_full_integral (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    {F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ} (hF : ∀ P, Measurable (F P))
    {C : ℝ} (hC : ∀ P v, |F P v| ≤ C) {θ : Site m → ℝ} (hθ : ∀ c, 0 ≤ θ c) :
    ∫ ω, F (masked_Set θ (masked_Clk ω)) (masked_Part ω) ∂fullLaw χ s A τ t ν m n =
      masked_Bern Finset.univ (fun a => 1 - Real.exp (-θ a.1)) fun P =>
        ∫ v, F P v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := early_exp_prob
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  have hmp := early_full_split (m := m) (n := n) (A := A) (τ := τ) hχ hl
  have hm := early_meas_set hF θ
  have h1 : ∫ ω, F (masked_Set θ (masked_Clk ω)) (masked_Part ω) ∂fullLaw χ s A τ t ν m n =
      ∫ p, F (masked_Set θ p.1) p.2 ∂((Measure.pi fun _ : Site m × Fin n => expMeasure 1).prod
        (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable).symm
  rw [h1, integral_prod _ (masked_integrable hm fun p => hC _ _)]
  exact masked_clock_law (fun a : Site m × Fin n => θ a.1) (fun a => hθ a.1) fun P =>
    ∫ v, F P v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)

end Full

end States

/-! ### The mean update coefficient at a fixed scale -/

section Coefficient

private theorem early_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hχ
  have habs : χ |y| = χ y := by
    rcases abs_cases y with h | h <;> rw [h.1]
    exact h1 y
  have h0 : χ 0 = 1 := h4 0 (by norm_num)
  have h2 : χ 2 = 0 := h5 2 (by norm_num)
  have hm := h3 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (abs_nonneg y)) (abs_nonneg y)
  rw [← habs]
  refine ⟨?_, by linarith⟩
  rcases le_or_gt |y| 2 with h | h
  · have := h3 (Set.mem_Ici.2 (abs_nonneg y)) (Set.mem_Ici.2 zero_le_two) h
    linarith
  · rw [h5 _ (by rw [abs_abs]; linarith)]

/-- The mean under a truncated Cauchy law as a mean under the Cauchy law. -/
private theorem early_shift_integral {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    ∃ Z : ℝ, 0 ≤ Z ∧
      ∀ f : ℝ → ℂ, ∫ y, f y ∂shiftLaw χ A b = Z • ∫ y, χ (y / A) • f y ∂cauchyMeasure 0 b := by
  have hm : Measurable fun y => ENNReal.ofReal (χ (y / A)) :=
    (hχ.2.1.choose_spec.continuous.measurable.comp (measurable_id.div_const A)).ennreal_ofReal
  refine ⟨((cauchyMeasure 0 b).withDensity (fun y => ENNReal.ofReal (χ (y / A)))
    Set.univ)⁻¹.toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  unfold shiftLaw
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (early_chi_mem hχ _).1]

private theorem early_meas_gamma (b : ℝ) (w : ℂ) :
    Measurable fun y => closeGamma w (closePhase b y) := by
  unfold closeGamma closePhase
  fun_prop

/-- `|1 - w z| |y - iβ| = |(1 - w) y - iβ (1 + w)|`. -/
private theorem early_gamma_eq {b : ℝ} (hb : 0 < b) (w : ℂ) (y : ℝ) :
    ‖(1 : ℂ) - w * closePhase b y‖ * ‖(y - b * Complex.I : ℂ)‖ =
      ‖(1 - w) * y - b * Complex.I * (1 + w)‖ := by
  have hne : (y - b * Complex.I : ℂ) ≠ 0 := fun h => hb.ne' (by simpa using congrArg Complex.im h)
  rw [← norm_mul]
  congr 1
  unfold closePhase
  field_simp
  ring

private theorem early_gamma_norm {b : ℝ} (hb : 0 < b) (w : ℂ) (y : ℝ) :
    ‖closeGamma w (closePhase b y)‖ = ‖(1 : ℂ) - w * closePhase b y‖⁻¹ := by
  unfold closeGamma
  rw [norm_div, norm_closePhase hb, one_div]

/-- The mean update coefficient inside the disk is bounded at every fixed scale and cutoff. -/
private theorem early_mean_disk {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A b : ℝ} (hA : 0 < A)
    (hb : 0 < b) : ∃ C : ℝ, ∀ w : ℂ, ‖w‖ < 1 → ‖closeMean (shiftLaw χ A b.toNNReal) b w‖ ≤ C := by
  obtain ⟨Z, hZ, hint⟩ := early_shift_integral hχ A b.toNNReal
  obtain ⟨K, hK⟩ := hχ.2.1
  have hK0 : (0 : ℝ) ≤ K := K.2
  set κ := b / (A + b) with hκ
  have hκ0 : 0 < κ := by positivity
  set Y := 2 * b / κ + b with hY
  have hY0 : 0 < Y := by positivity
  set B := κ⁻¹ * (1 + K / A * Y) with hB
  have hB1 : κ⁻¹ ≤ B := by
    rw [hB]
    have : 0 ≤ κ⁻¹ * (K / A * Y) := by positivity
    linarith
  have hnormy : ∀ y : ℝ, ‖(y - b * Complex.I : ℂ)‖ ≤ |y| + b := fun y => by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_of_nonneg hb.le]
  refine ⟨Z * B, fun w hw => ?_⟩
  have hone : ∀ y, 0 < ‖(1 : ℂ) - w * closePhase b y‖ := fun y =>
    norm_pos_iff.2 (early_gamma_bound hb hw y).1
  have h0 : ∫ y, closeGamma w (closePhase b y) ∂cauchyMeasure 0 b.toNNReal = 0 := by
    have := closeMean_cauchy hb hw
    unfold closeMean at this
    rwa [ite_eq_right hw.ne] at this
  unfold closeMean
  rw [ite_eq_right hw.ne, hint, norm_smul, Real.norm_of_nonneg hZ]
  refine mul_le_mul_of_nonneg_left ?_ hZ
  have hγ : Integrable (fun y => closeGamma w (closePhase b y)) (cauchyMeasure 0 b.toNNReal) :=
    Integrable.of_bound (early_meas_gamma b w).aestronglyMeasurable _
      (ae_of_all _ fun y => (early_gamma_bound hb hw y).2)
  have hbound : ∀ f : ℝ → ℂ, (∀ y, ‖f y‖ ≤ B) → ‖∫ y, f y ∂cauchyMeasure 0 b.toNNReal‖ ≤ B :=
    fun f hf => by
      have := norm_integral_le_of_norm_le_const (μ := cauchyMeasure 0 b.toNNReal) (ae_of_all _ hf)
      simpa using this
  rcases le_or_gt ‖1 - w‖ κ with hc | hc
  · -- `w` near one: the phase stays away from one on the support of the law
    refine hbound _ fun y => ?_
    rw [norm_smul, Real.norm_of_nonneg (early_chi_mem hχ _).1]
    rcases le_or_gt |y| A with hy | hy
    · have h1 : κ ≤ ‖(1 : ℂ) - w * closePhase b y‖ := by
        have h2 : ‖(1 : ℂ) - closePhase b y‖ * ‖(y - b * Complex.I : ℂ)‖ = 2 * b := by
          have h3 := early_gamma_eq hb 1 y
          rw [one_mul] at h3
          rw [h3, sub_self, zero_mul, zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_I, Real.norm_of_nonneg hb.le, one_add_one_eq_two]
          norm_num
          ring
        have h4 : 2 * κ ≤ ‖(1 : ℂ) - closePhase b y‖ := by
          have h5 : ‖(y - b * Complex.I : ℂ)‖ ≤ A + b := (hnormy y).trans (by linarith)
          have h6 := mul_le_mul_of_nonneg_left h5 (norm_nonneg ((1 : ℂ) - closePhase b y))
          rw [h2] at h6
          rw [hκ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          exact h6
        have h7 : (1 : ℂ) - closePhase b y =
            (1 - w * closePhase b y) - (1 - w) * closePhase b y := by ring
        have h8 := norm_sub_le ((1 : ℂ) - w * closePhase b y) ((1 - w) * closePhase b y)
        rw [← h7, norm_mul, norm_closePhase hb, mul_one] at h8
        linarith
      rw [early_gamma_norm hb]
      refine le_trans ?_ hB1
      have h2 := inv_anti₀ hκ0 h1
      have h3 := early_chi_mem hχ (y / A)
      have h4 : 0 ≤ ‖(1 : ℂ) - w * closePhase b y‖⁻¹ := by positivity
      nlinarith
    · rw [hχ.2.2.2.2 (y / A) (by rwa [abs_div, abs_of_pos hA, one_lt_div hA]), zero_mul]
      exact (inv_pos.2 hκ0).le.trans hB1
  · -- `w` away from one: subtract the value of the cutoff at the real part of the pole
    have hw1 : (1 - w : ℂ) ≠ 0 := norm_pos_iff.1 (hκ0.trans hc)
    set p : ℂ := b * Complex.I * (1 + w) / (1 - w) with hp
    set y₀ := p.re with hy₀
    have hp1 : |y₀| ≤ 2 * b / κ := by
      refine (Complex.abs_re_le_norm p).trans ?_
      rw [hp, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hb.le]
      have h1 : ‖(1 : ℂ) + w‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      rw [mul_comm (2 : ℝ) b]
      gcongr
    have h2 : ∫ y, χ (y / A) • closeGamma w (closePhase b y) ∂cauchyMeasure 0 b.toNNReal =
        ∫ y, (χ (y / A) - χ (y₀ / A)) • closeGamma w (closePhase b y)
          ∂cauchyMeasure 0 b.toNNReal := by
      have hi1 : Integrable (fun y => χ (y / A) • closeGamma w (closePhase b y))
          (cauchyMeasure 0 b.toNNReal) := by
        refine Integrable.bdd_smul (φ := fun y => χ (y / A)) hγ 1 ?_ (ae_of_all _ fun y => ?_)
        · exact (hK.continuous.measurable.comp (measurable_id.div_const A)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (early_chi_mem hχ _).1]; exact (early_chi_mem hχ _).2
      have hi2 : Integrable (fun y => χ (y₀ / A) • closeGamma w (closePhase b y))
          (cauchyMeasure 0 b.toNNReal) := hγ.smul (χ (y₀ / A))
      simp only [sub_smul]
      rw [integral_sub hi1 hi2, integral_smul, h0, smul_zero, sub_zero]
    rw [h2]
    refine hbound _ fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne y y₀ with rfl | hy
    · rw [sub_self, abs_zero, zero_mul]
      exact (inv_pos.2 hκ0).le.trans hB1
    have hd : 0 < |y - y₀| := abs_pos.2 (sub_ne_zero.2 hy)
    set Δ := |χ (y / A) - χ (y₀ / A)| with hΔ
    have hΔ1 : Δ ≤ 1 := by
      have h3 := early_chi_mem hχ (y / A)
      have h4 := early_chi_mem hχ (y₀ / A)
      rw [hΔ, abs_le]
      constructor <;> linarith
    have hΔ2 : Δ ≤ K / A * |y - y₀| := by
      have := hK.dist_le_mul (y / A) (y₀ / A)
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hA] at this
      calc Δ ≤ K * (|y - y₀| / A) := this
        _ = K / A * |y - y₀| := by ring
    have h3 : κ * |y - y₀| ≤ ‖(1 : ℂ) - w * closePhase b y‖ * (|y - y₀| + Y) := by
      have h4 : ‖(1 - w) * y - b * Complex.I * (1 + w)‖ = ‖1 - w‖ * ‖(y : ℂ) - p‖ := by
        rw [← norm_mul]
        congr 1
        rw [hp]
        field_simp
      have h5 : |y - y₀| ≤ ‖(y : ℂ) - p‖ := by
        have := Complex.abs_re_le_norm ((y : ℂ) - p)
        rwa [Complex.sub_re, Complex.ofReal_re] at this
      have h6 : ‖(y - b * Complex.I : ℂ)‖ ≤ |y - y₀| + Y := by
        refine (hnormy y).trans ?_
        have : |y| ≤ |y - y₀| + |y₀| := by
          have := abs_add_le (y - y₀) y₀
          rwa [sub_add_cancel] at this
        rw [hY]
        linarith
      calc κ * |y - y₀| ≤ ‖1 - w‖ * ‖(y : ℂ) - p‖ :=
            mul_le_mul hc.le h5 hd.le (norm_nonneg _)
        _ = ‖(1 : ℂ) - w * closePhase b y‖ * ‖(y - b * Complex.I : ℂ)‖ := by
            rw [early_gamma_eq hb, h4]
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
    rw [early_gamma_norm hb, ← div_eq_mul_inv, div_le_iff₀ (hone y)]
    have h7 : Δ * (|y - y₀| + Y) ≤ (1 + K / A * Y) * |y - y₀| := by nlinarith
    have h8 : 0 ≤ Δ := abs_nonneg _
    have h9 : κ * (Δ * |y - y₀|) ≤
        ‖(1 : ℂ) - w * closePhase b y‖ * ((1 + K / A * Y) * |y - y₀|) := by
      calc κ * (Δ * |y - y₀|) = Δ * (κ * |y - y₀|) := by ring
        _ ≤ Δ * (‖(1 : ℂ) - w * closePhase b y‖ * (|y - y₀| + Y)) := mul_le_mul_of_nonneg_left h3 h8
        _ = ‖(1 : ℂ) - w * closePhase b y‖ * (Δ * (|y - y₀| + Y)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
    have h10 : κ * Δ ≤ ‖(1 : ℂ) - w * closePhase b y‖ * (1 + K / A * Y) := by
      refine le_of_mul_le_mul_right ?_ hd
      linarith
    rw [hB]
    calc Δ = κ⁻¹ * (κ * Δ) := by field_simp
      _ ≤ κ⁻¹ * (‖(1 : ℂ) - w * closePhase b y‖ * (1 + K / A * Y)) :=
          mul_le_mul_of_nonneg_left h10 (inv_pos.2 hκ0).le
      _ = _ := by ring

/-- The mean update coefficient outside the disk, by reflection in the circle. -/
private theorem early_mean_reflect {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β)
    {C : ℝ} (h : ∀ w : ℂ, ‖w‖ < 1 → ‖closeMean ν β w‖ ≤ C) (w : ℂ) : ‖closeMean ν β w‖ ≤ C + 1 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0 (by simp))
  rcases lt_trichotomy ‖w‖ 1 with hw | hw | hw
  · linarith [h w hw]
  · unfold closeMean; rw [ite_eq_left hw]; simp; linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  set v : ℂ := starRingEnd ℂ w⁻¹ with hv
  have hv1 : ‖v‖ < 1 := by rw [hv, RCLike.norm_conj, norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hne : ∀ y, 1 - v * closePhase β y ≠ 0 := fun y h0 => by
    have : ‖v * closePhase β y‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
    rw [norm_mul, norm_closePhase hβ, mul_one] at this
    linarith
  have h1 : ∀ y, closeGamma w (closePhase β y) =
      starRingEnd ℂ (-(v * (1 + v * closeGamma v (closePhase β y)))) := fun y => by
    have h2 := hne y
    have h3 := norm_closePhase hβ y
    set z := closePhase β y
    have hz : z ≠ 0 := norm_pos_iff.1 (by rw [h3]; exact one_pos)
    have hzc : starRingEnd ℂ z = z⁻¹ := (Complex.inv_eq_conj h3).symm
    have h4 : 1 + v * closeGamma v z = (1 - v * z)⁻¹ := by unfold closeGamma; field_simp; ring
    have hvc : starRingEnd ℂ v = w⁻¹ := by rw [hv, Complex.conj_conj]
    rw [h4]
    simp only [map_neg, map_mul, map_inv₀, map_sub, map_one, hzc, hvc]
    unfold closeGamma
    have h5 : 1 - w * z ≠ 0 := fun h0 => by
      have : ‖w * z‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
      rw [norm_mul, h3, mul_one] at this; linarith
    have h6 : w * z - 1 ≠ 0 := fun h0 => h5 (by linear_combination -h0)
    have h7 : 1 - w⁻¹ * z⁻¹ = (w * z - 1) / (w * z) := by field_simp
    have h8 : w⁻¹ * (w * z / (w * z - 1)) = z / (w * z - 1) := by
      rw [← mul_div_assoc, inv_mul_cancel_left₀ hw0]
    rw [h7, inv_div, h8, ← div_neg, neg_sub]
  have hint : Integrable (fun y => closeGamma v (closePhase β y)) ν := by
    refine Integrable.of_bound (C := (1 - ‖v‖)⁻¹) ?_ (ae_of_all _ fun y => ?_)
    · exact (early_meas_gamma β v).aestronglyMeasurable
    · unfold closeGamma
      rw [norm_div, norm_closePhase hβ, one_div]
      refine inv_anti₀ (by linarith) ?_
      have := norm_sub_norm_le (1 : ℂ) (v * closePhase β y)
      rwa [norm_one, norm_mul, norm_closePhase hβ, mul_one] at this
  have h2 : closeMean ν β w = starRingEnd ℂ (-(v * (1 + v * closeMean ν β v))) := by
    unfold closeMean
    rw [ite_eq_right hw.ne', ite_eq_right hv1.ne]
    simp only [h1]
    rw [integral_conj, integral_neg, integral_const_mul,
      integral_add (integrable_const _) (hint.const_mul _), integral_const_mul]
    simp
  rw [h2, RCLike.norm_conj, norm_neg, norm_mul]
  have h3 : ‖1 + v * closeMean ν β v‖ ≤ 1 + C := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    nlinarith [h v hv1, norm_nonneg v, norm_nonneg (closeMean ν β v)]
  nlinarith [norm_nonneg v, norm_nonneg (1 + v * closeMean ν β v)]

/-- The mean update coefficient is bounded at every fixed scale and cutoff. -/
private theorem early_mean_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A b : ℝ} (hA : 0 < A)
    (hb : 0 < b) : ∃ C : ℝ, ∀ w : ℂ, ‖closeMean (shiftLaw χ A b.toNNReal) b w‖ ≤ C := by
  obtain ⟨C, hC⟩ := early_mean_disk hχ hA hb
  have := masked_shift_prob hχ A b
  exact ⟨C + 1, early_mean_reflect hb hC⟩

end Coefficient

/-! ### The energies in coordinates -/

section Coordinates

/-- One coordinate of the chords in units of the side. -/
def early_Coord (L : ℕ) [NeZero L] (i : Fin 4) (x : Site L) : ℝ := chordCoord L i x / L

private theorem early_coord_diff {L : ℕ} [NeZero L] (i : Fin 4) (x y : Site L) :
    |early_Coord L i x - early_Coord L i y| ≤ 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have h1 : ∀ z : Site L, |early_Coord L i z| ≤ 1 / 2 := fun z => by
    have hπ := Real.two_le_pi
    have key : ∀ u : ℝ, |u| ≤ 1 → |(L : ℝ) / Real.pi * u / L| ≤ 1 / 2 := fun u hu => by
      have e : (L : ℝ) / Real.pi * u / L = u / Real.pi := by field_simp
      rw [e, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
      linarith
    unfold early_Coord chordCoord
    refine key _ ?_
    fin_cases i
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  refine (abs_sub _ _).trans ?_
  linarith [h1 x, h1 y]

/-- The transmission energy in units of the side as a sum of four data energies. -/
private theorem early_energy_coord {L : ℕ} [NeZero L] (S : Matrix (Site L) (Site L) ℂ) :
    transEnergy S / (L : ℝ) ^ 2 = ∑ i, dataEnergy S (early_Coord L i) := by
  rw [transEnergy_eq_sum_dataEnergy, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold dataEnergy early_Coord
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← sub_div, div_pow, mul_div_assoc]

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

private theorem early_units (I : ℝ) :
    (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * (I / (q : ℝ) ^ 2) = I / ((b * m * q : ℕ) : ℝ) ^ 2 := by
  push_cast
  rw [mul_pow _ (q : ℝ), div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- Without further strengths the channels are the centres of the tiles. -/
private theorem early_chan_card :
    ((masked_Chan b q m (0 : Site (b * m * q) → ℝ)).card : ℝ) = (m : ℝ) ^ 2 := by
  have h1 : masked_Chan b q m (0 : Site (b * m * q) → ℝ) =
      Finset.univ.image (centreSite b q m) := by
    ext x
    simp only [masked_Chan, Pi.zero_apply, ne_eq, not_true_eq_false, or_false, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · exact fun h => ⟨_, ((masked_centre_iff x).1 h).symm⟩
    · rintro ⟨c, rfl⟩
      rw [masked_centre, masked_tilePos_site]
  rw [h1, Finset.card_image_of_injective _ masked_centre_injective, Finset.card_univ]
  simp [Site, ZMod.card, sq]

private theorem early_D_mem (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {f : Site (b * m * q) → ℝ} (hf : ∀ x y, |f x - f y| ≤ 1) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n) :
    0 ≤ dataEnergy (masked_Cst s τ 0 0 R P v) f ∧
      dataEnergy (masked_Cst s τ 0 0 R P v) f ≤ (m : ℝ) ^ 2 := by
  refine ⟨early_dataEnergy_nonneg _ _, ?_⟩
  rw [← early_chan_card (b := b) (q := q)]
  exact early_dataEnergy_le (masked_ham_symm 0 R P v)
    (masked_abs_nonneg hp hσ hτ hτ1 (fun _ => le_rfl) R P v) s.E hf _
    fun _ hx => early_abs_off R P v hx

/-- The mean of a data energy of a state with the closed pieces `P` and the completed contacts
`R`. -/
def early_Mean (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ)
    (f : Site (b * m * q) → ℝ) (R : Finset (Site m)) (P : Finset (Site m × Fin n)) : ℝ :=
  masked_Mean χ s A τ ν (t := t) 0 0 f (fun _ => 1) R P

private theorem early_mean_eq (f : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) : early_Mean χ s A τ t ν f R P =
      ∫ v, dataEnergy (masked_Cst s τ 0 0 R P v) f
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  unfold early_Mean masked_Mean
  simp only [one_mul]

private theorem early_mean_nonneg' (f : Site (b * m * q) → ℝ) (R : Finset (Site m))
    (P : Finset (Site m × Fin n)) : 0 ≤ early_Mean χ s A τ t ν f R P := by
  rw [early_mean_eq]
  exact integral_nonneg fun v => early_dataEnergy_nonneg _ _

/-- The energy at the time `r` as a mean over the closed pieces. -/
private theorem early_mix_eq (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    mixEnergy χ s A τ t ν m n r = ∑ i, masked_Bern Finset.univ (fun _ => 1 - Real.exp (-r))
      fun P : Finset (Site m × Fin n) =>
        early_Mean χ s A τ t ν (early_Coord (b * m * q) i) ∅ P := by
  have hE : ∀ ω : Site m → FullSample t n, transEnergy (maskState s τ t 0 Finset.univ
      (fun _ => r) ω) / ((b * m * q : ℕ) : ℝ) ^ 2 = ∑ i, dataEnergy (masked_Cst s τ 0 0 ∅
        (masked_Set (fun _ => r) (masked_Clk ω)) (masked_Part ω)) (early_Coord (b * m * q) i) :=
    fun ω => by
      rw [early_energy_coord, early_state_eq, Finset.compl_univ]
      rfl
  have hF : ∀ i P, Measurable fun v : Site m → masked_Red t n =>
      dataEnergy (masked_Cst s τ 0 0 ∅ P v) (early_Coord (b * m * q) i) := fun i P =>
    masked_meas_D ∅ P
  have hC : ∀ i (P : Finset (Site m × Fin n)) (v : Site m → masked_Red t n),
      |dataEnergy (masked_Cst s τ 0 0 ∅ P v) (early_Coord (b * m * q) i)| ≤ (m : ℝ) ^ 2 :=
    fun i P v => by
      obtain ⟨h1, h2⟩ := early_D_mem hp hσ hτ hτ1 (early_coord_diff i) ∅ P v
      rwa [abs_of_nonneg h1]
  unfold mixEnergy
  rw [integral_div, early_units, ← integral_div]
  simp only [hE]
  have := early_full_prob (m := m) (s := s) (A := A) (τ := τ) (t := t) (ν := ν) (n := n) hχ hl
  rw [integral_finsetSum _ fun i _ => masked_integrable
    (early_meas_full (n := n) (ν := ν) (χ := χ) hχ hl (hF i) fun _ => r) fun ω => hC i _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [early_full_integral hχ hl (hF i) (hC i) (θ := fun _ => r) fun _ => hr]
  simp only [early_mean_eq]

/-! ### The standing assumptions -/

private theorem early_ctx (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hl : IsProbabilityMeasure (t.law s ν)) (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ < 1) (hn : 1 ≤ n) :
    ∃ Cm, masked_Ctx (m := m) χ s A τ t ν n 0 Cm := by
  have hβ : 0 < copyBeta τ n := div_pos (by linarith) (Nat.cast_pos.2 hn)
  obtain ⟨Cm, hC⟩ := early_mean_bound hχ hA (mul_pos h.p_pos hβ)
  exact ⟨Cm, hχ, hl, h.p_pos, h.late_nonneg.2, hA, hτ, hτ1, hn, fun _ => le_rfl, hC⟩

private theorem early_offCore (rc : ℕ) : masked_OffCore b q m rc 0 := fun _ _ => rfl

/-! ### A residual piece alone -/

/-- At `τ = 1` the ordinary pieces have shift zero. -/
private theorem early_shift_zero : ∀ᵐ y ∂shiftLaw χ A (s.p * copyBeta 1 n).toNNReal, y = 0 := by
  have h0 : (s.p * copyBeta 1 n).toNNReal = 0 := by unfold copyBeta; simp
  rw [h0]
  unfold shiftLaw
  refine Measure.ae_smul_measure ?_ _
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [cauchyMeasure_zero_scale]
  exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl

private theorem early_red_zero (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν)) :
    ∀ᵐ v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A 1 t ν n),
      ∀ c k, (v c).2 (some k) = 0 := by
  have hsh := fun b => masked_shift_prob hχ A b
  have hred := masked_red_prob (s := s) (A := A) (τ := 1) (n := n) hχ hl
  rw [ae_all_iff]
  intro c
  rw [ae_all_iff]
  intro k
  have h1 := Measure.quasiMeasurePreserving_eval (fun _ : Site m => masked_RedLaw χ s A 1 t ν n) c
  have h2 : QuasiMeasurePreserving (fun x : masked_Red t n => x.2)
      (masked_RedLaw χ s A 1 t ν n) _ := Measure.quasiMeasurePreserving_snd
  have h3 := Measure.quasiMeasurePreserving_eval (fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * 1) fun _ => s.p * copyBeta 1 n).toNNReal) (some k)
  exact ((h3.comp h2).comp h1).ae (early_shift_zero (χ := χ) (A := A) (s := s) (n := n))

/-- At `τ = 1` the states do not depend on the closed ordinary pieces. -/
private theorem early_mean_one (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (f : Site (b * m * q) → ℝ) (R : Finset (Site m)) (P P' : Finset (Site m × Fin n)) :
    early_Mean χ s A 1 t ν f R P = early_Mean χ s A 1 t ν f R P' := by
  rw [early_mean_eq, early_mean_eq]
  refine integral_congr_ae ?_
  filter_upwards [early_red_zero (m := m) (n := n) (s := s) (A := A) hχ hl] with v hv
  have hβ : copyBeta 1 n = 0 := by unfold copyBeta; simp
  have h1 : masked_Ham s 0 R P v = masked_Ham s 0 R P' v :=
    early_ham_congr 0 (fun _ => rfl) fun c => by
      unfold masked_Shift
      simp only [hv, ite_self]
  have h2 : masked_Abs s 1 0 R P v = masked_Abs s 1 0 R P' v := early_abs_congr 0 fun c => by
      unfold masked_Str
      simp only [hβ, zero_mul]
  unfold masked_Cst
  rw [h1, h2]

/-- The completion of one contact whose ordinary pieces are closed. -/
private theorem early_terminal (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (hp : 0 < s.p) (hσ : 0 ≤ s.σ') (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {f : Site (b * m * q) → ℝ} (hf : ∀ x y, |f x - f y| ≤ 1) {R : Finset (Site m)} {c : Site m}
    (hc : c ∉ R) : early_Mean (n := n) χ s A τ t ν f (insert c R) Finset.univ ≤
      early_Mean (n := n) χ s A τ t ν f R Finset.univ + 3 * (m : ℝ) ^ 2 * (s.p * τ) / A := by
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  have := masked_shift_prob hχ A (masked_Scale s τ n none)
  have hD := fun (R : Finset (Site m)) (v : Site m → masked_Red t n) =>
    early_D_mem hp.le hσ hτ.le hτ1 hf R Finset.univ v
  have hbd : ∀ (R : Finset (Site m)) (v : Site m → masked_Red t n),
      |dataEnergy (masked_Cst s τ 0 0 R Finset.univ v) f| ≤ (m : ℝ) ^ 2 := fun R v => by
    rw [abs_of_nonneg (hD R v).1]; exact (hD R v).2
  have hm : ∀ R : Finset (Site m), Measurable fun v : Site m → masked_Red t n =>
      dataEnergy (masked_Cst s τ 0 0 R Finset.univ v) f := fun R => masked_meas_D R _
  have he : 0 ≤ 3 * (m : ℝ) ^ 2 * (s.p * τ) / A := by positivity
  rw [early_mean_eq, early_mean_eq, early_put_integral hχ hl c none (hm _) (hbd _)]
  rw [show 3 * (m : ℝ) ^ 2 * (s.p * τ) / A = ∫ _v : Site m → masked_Red t n,
    3 * (m : ℝ) ^ 2 * (s.p * τ) / A ∂(Measure.pi fun _ => masked_RedLaw χ s A τ t ν n) by simp,
    ← integral_add (masked_integrable (hm R) (hbd R)) (integrable_const _)]
  refine integral_mono (masked_integrable (early_meas_partial ((hm _).comp (early_meas_put c none)))
    fun v => early_partial_le fun y => hbd _ _)
    ((masked_integrable (hm R) (hbd R)).add (integrable_const _)) fun v => ?_
  simp only
  by_cases h1 : (v c).1.1 = 1
  · have habs : s.p * τ ≤ masked_Abs s τ 0 R Finset.univ v (centreSite b q m c) := by
      unfold masked_Abs masked_Str
      rw [Pi.add_apply, masked_atCentres_centre, ite_eq_left h1, ite_eq_right hc]
      simp
    have hd := early_piece_terminal hχ hA (masked_ham_symm (s := s) 0 R Finset.univ v)
      (masked_abs_nonneg hp.le hσ hτ.le hτ1 (fun _ => le_rfl) R Finset.univ v) s.E
      (centreSite b q m c) (mul_pos hp hτ) habs hf (masked_Chan b q m 0)
      fun x hx => early_abs_off R Finset.univ v hx
    rw [early_chan_card] at hd
    simp only [early_cst_residual 0 0 v hc (fun _ => Finset.mem_univ _) h1]
    exact hd
  · have hun : ∀ y, masked_Cst s τ 0 0 (insert c R) Finset.univ (masked_Put v c none y) =
        masked_Cst s τ 0 0 R Finset.univ v := fun y =>
      early_cst_unmarked 0 0 _ h1 (fun c' hc' => by simp [hc']) (fun _ _ _ => Iff.rfl) y
    simp only [hun, integral_const, probReal_univ, one_smul]
    linarith

/-- The completion of all contacts whose ordinary pieces are closed. -/
private theorem early_terminal_all (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (hp : 0 < s.p) (hσ : 0 ≤ s.σ') (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {f : Site (b * m * q) → ℝ} (hf : ∀ x y, |f x - f y| ≤ 1) :
    early_Mean (n := n) χ s A τ t ν f Finset.univ Finset.univ ≤
      early_Mean (n := n) χ s A τ t ν f ∅ Finset.univ + 3 * (m : ℝ) ^ 4 * (s.p * τ) / A := by
  have key : ∀ C : Finset (Site m), early_Mean (n := n) χ s A τ t ν f C Finset.univ ≤
      early_Mean (n := n) χ s A τ t ν f ∅ Finset.univ +
        C.card * (3 * (m : ℝ) ^ 2 * (s.p * τ) / A) := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp
    | insert c C hc ih =>
      have := early_terminal (n := n) hχ hl hp hσ hA hτ hτ1 hf hc
      rw [Finset.card_insert_of_notMem hc]
      push_cast
      linarith
  refine (key Finset.univ).trans (le_of_eq ?_)
  rw [Finset.card_univ]
  simp only [Site, Fintype.card_prod, ZMod.card]
  push_cast
  ring

end Coordinates

/-! ### The removal of the marked contacts -/

section Removal

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale}
  {A τ ξ ε θ δ : ℝ} {t : Tile b q} {ν : Measure ℝ}

private theorem early_site_card : ((Finset.univ : Finset (Site m)).card : ℝ) = (m : ℝ) ^ 2 := by
  rw [Finset.card_univ]
  simp [Site, ZMod.card, sq]

/-- A tile has at least two units on a side. -/
private theorem early_side (h : t.IsTileLaw s) : 2 * (m : ℝ) ≤ ((b * m : ℕ) : ℝ) := by
  have hb : 2 ≤ b := by
    by_contra hb
    have h1 := h.room.1
    have h2 : b / 2 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h2, zero_mul] at h1
    omega
  have : 2 * m ≤ b * m := Nat.mul_le_mul_right _ hb
  exact_mod_cast this

private theorem early_side_four (h : t.IsTileLaw s) : 16 * (m : ℝ) ^ 4 ≤ ((b * m : ℕ) : ℝ) ^ 4 := by
  have h1 := pow_le_pow_left₀ (by positivity) (early_side (m := m) h) 4
  linarith [h1, show (2 * (m : ℝ)) ^ 4 = 16 * (m : ℝ) ^ 4 by ring]

private theorem early_mix_zero (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hl : IsProbabilityMeasure (t.law s ν)) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    mixEnergy χ s A τ t ν m n 0 =
      ∑ i, early_Mean (n := n) χ s A τ t ν (early_Coord (b * m * q) i) ∅ ∅ := by
  rw [early_mix_eq hχ hl h.p_pos.le h.late_nonneg.2 hτ.le hτ1 le_rfl]
  exact Finset.sum_congr rfl fun i _ => early_bern_zero _ _

private theorem early_err (h : t.IsTileLaw s) (hδ : 0 ≤ δ) :
    ∑ _i : Fin 4, 4 * (((Finset.univ : Finset (Site m)).card : ℝ) *
      ((masked_Chan b q m (0 : Site (b * m * q) → ℝ)).card * δ)) ≤
        4 * ((b * m : ℕ) : ℝ) ^ 4 * δ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, early_chan_card,
    early_site_card]
  have h2 := mul_le_mul_of_nonneg_right (early_side_four (m := m) h) hδ
  push_cast at h2 ⊢
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 4) hδ]

/-- The energy after the completion of all marked contacts. -/
private theorem early_pass (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hl : IsProbabilityMeasure (t.law s ν)) (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hξ : 0 < ξ) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) {r : ℝ}
    (hr : 0 ≤ r) : ∑ i, early_Mean (n := n) χ s A τ t ν (early_Coord (b * m * q) i)
        Finset.univ ∅ ≤ Real.exp (4 * ε * r) *
      (mixEnergy χ s A τ t ν m n 0 + 4 * r * ((b * m : ℕ) : ℝ) ^ 4 * δ) +
        ((b * m : ℕ) : ℝ) ^ 4 * (s.p / A * (Real.exp (-r) + τ)) := by
  have h0 := early_mix_zero (m := m) (n := n) (A := A) hχ h hl hτ hτ1
  have hp := h.p_pos
  have hN : 0 ≤ 4 * r * ((b * m : ℕ) : ℝ) ^ 4 * δ := by positivity
  have hm4 := early_side_four (m := m) h
  have hpA : 0 ≤ s.p / A * (Real.exp (-r) + τ) := by positivity
  have hterm := mul_le_mul_of_nonneg_right hm4 hpA
  have hm0 : 0 ≤ (m : ℝ) ^ 4 * (s.p / A * (Real.exp (-r) + τ)) := by positivity
  rcases hτ1.lt_or_eq with hlt | rfl
  · obtain ⟨Cm, hctx⟩ := early_ctx (m := m) hχ h hl hA hτ hlt hn
    set e : ℝ := 4 * (((Finset.univ : Finset (Site m)).card : ℝ) *
      ((masked_Chan b q m (0 : Site (b * m * q) → ℝ)).card * δ)) with he
    have key : ∀ i, early_Mean (n := n) χ s A τ t ν (early_Coord (b * m * q) i) Finset.univ ∅ ≤
        Real.exp (4 * ε * r) *
          (early_Mean (n := n) χ s A τ t ν (early_Coord (b * m * q) i) ∅ ∅ + r * e) +
            3 * ((m : ℝ) ^ 4 * (s.p / A * (Real.exp (-r) + τ))) := fun i => by
      have h1 := masked_pass_free hctx h hinc hξ hε hδ (early_offCore _) (early_offCore _)
        (early_coord_diff i) (w := fun _ => 1) measurable_const
        (fun _ => ⟨zero_le_one, le_rfl⟩) (Finset.disjoint_empty_right Finset.univ)
        (fun _ _ _ _ => rfl) ∅ hr
      rw [Finset.empty_union] at h1
      refine h1.trans (le_of_eq ?_)
      unfold masked_Err masked_Term early_Mean
      rw [early_chan_card, early_site_card, he, early_chan_card, early_site_card]
      ring
    refine (Finset.sum_le_sum fun i _ => key i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← h0, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (early_err (b := b) (q := q) (m := m) h hδ) hr
    have h2 : Real.exp (4 * ε * r) * (mixEnergy χ s A τ t ν m n 0 + r * ∑ _i : Fin 4, e) ≤
        Real.exp (4 * ε * r) * (mixEnergy χ s A τ t ν m n 0 + 4 * r * ((b * m : ℕ) : ℝ) ^ 4 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    refine add_le_add h2 ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at hterm ⊢
    linarith
  · have h2 : 0 ≤ mixEnergy χ s A 1 t ν m n 0 := by
      rw [h0]; exact Finset.sum_nonneg fun i _ => early_mean_nonneg' _ _ _
    have h3 : 1 ≤ Real.exp (4 * ε * r) := Real.one_le_exp (by positivity)
    have key : ∀ i, early_Mean (n := n) χ s A 1 t ν (early_Coord (b * m * q) i) Finset.univ ∅ ≤
        early_Mean (n := n) χ s A 1 t ν (early_Coord (b * m * q) i) ∅ ∅ +
          3 * ((m : ℝ) ^ 4 * (s.p / A * 1)) := fun i => by
      rw [early_mean_one hχ hl _ Finset.univ ∅ Finset.univ,
        early_mean_one hχ hl _ ∅ ∅ (Finset.univ : Finset (Site m × Fin n))]
      refine (early_terminal_all hχ hl hp h.late_nonneg.2 hA hτ hτ1
        (early_coord_diff i)).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun i _ => key i).trans ?_
    rw [Finset.sum_add_distrib, ← h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h4 : (m : ℝ) ^ 4 * (s.p / A * 1) ≤ (m : ℝ) ^ 4 * (s.p / A * (Real.exp (-r) + 1)) := by
      have := (Real.exp_pos (-r)).le
      gcongr
      linarith
    have h5 : mixEnergy χ s A 1 t ν m n 0 ≤ Real.exp (4 * ε * r) *
        (mixEnergy χ s A 1 t ν m n 0 + 4 * r * ((b * m : ℕ) : ℝ) ^ 4 * δ) := by nlinarith
    push_cast at hterm h5 ⊢
    linarith

end Removal

/-! ### Elimination of the central squares -/

section Elimination

variable {V O K J : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype K]
  [DecidableEq K] [Fintype J] [DecidableEq J]

/-- The compression of an inverse is a right inverse of the Schur complement. -/
private theorem early_kept (A X : Matrix V V ℂ) (W : Matrix O O ℂ) (e : O → V) (k : K → V)
    (hk : Function.Injective k) (hek : ∀ o i, e o ≠ k i)
    (hsum : ∀ f : V → ℂ, ∑ v, f v = (∑ o, f (e o)) + ∑ i, f (k i)) (hX : A * X = 1)
    (hW : A.submatrix e e * W = 1) :
    (A.submatrix k k - A.submatrix k e * W * A.submatrix e k) * X.submatrix k k = 1 := by
  have h1 : A.submatrix k e * X.submatrix e k + A.submatrix k k * X.submatrix k k = 1 := by
    ext i j
    have := congrFun (congrFun hX (k i)) (k j)
    rw [Matrix.mul_apply, hsum] at this
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine this.trans ?_
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun h' => h (hk h')]
  have h2 : A.submatrix e e * X.submatrix e k + A.submatrix e k * X.submatrix k k = 0 := by
    ext o j
    have := congrFun (congrFun hX (e o)) (k j)
    rw [Matrix.mul_apply, hsum] at this
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact this.trans (Matrix.one_apply_ne (hek o j))
  have hW' : W * A.submatrix e e = 1 := mul_eq_one_comm.1 hW
  have h3 : X.submatrix e k = -(W * (A.submatrix e k * X.submatrix k k)) := by
    calc X.submatrix e k = W * A.submatrix e e * X.submatrix e k := by rw [hW', Matrix.one_mul]
      _ = W * (A.submatrix e e * X.submatrix e k) := Matrix.mul_assoc _ _ _
      _ = W * -(A.submatrix e k * X.submatrix k k) := by rw [eq_neg_of_add_eq_zero_left h2]
      _ = _ := Matrix.mul_neg _ _
  rw [Matrix.sub_mul, ← h1, h3, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

/-- The inverses of two close matrices. -/
private theorem early_perturb {S₁ S₂ X₁ X₂ : Matrix K K ℂ} (h1 : S₁ * X₁ = 1) (h2 : S₂ * X₂ = 1)
    {e L : ℝ} (he : 0 ≤ e) (hS : ‖S₁ - S₂‖ ≤ e) (hX : ‖X₂‖ ≤ L) (hL : 2 * L * e ≤ 1) :
    ‖X₂ - X₁‖ ≤ 2 * L ^ 2 * e := by
  have h1' : X₁ * S₁ = 1 := mul_eq_one_comm.1 h1
  have hid : X₂ - X₁ = X₁ * (S₁ - S₂) * X₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h1', Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hX
  have h3 : ‖X₂ - X₁‖ ≤ ‖X₁‖ * e * L := by
    rw [hid]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans ?_) hX (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left hS (norm_nonneg _)
  have h4 : ‖X₁‖ ≤ L + ‖X₂ - X₁‖ := by
    have := norm_sub_le X₂ (X₂ - X₁)
    rw [sub_sub_cancel] at this
    linarith
  have h5 : ‖X₁‖ ≤ 2 * L := by
    have : ‖X₁‖ * (2 * L * e) ≤ ‖X₁‖ * 1 := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
    nlinarith
  calc ‖X₂ - X₁‖ ≤ ‖X₁‖ * e * L := h3
    _ ≤ 2 * L * e * L := by gcongr
    _ = _ := by ring

private theorem early_embed_norm (k : K → V) (hk : Function.Injective k) :
    ‖(1 : Matrix V V ℂ).submatrix id k‖ ≤ 1 := by
  have h1 : ((1 : Matrix V V ℂ).submatrix id k)ᴴ * (1 : Matrix V V ℂ).submatrix id k = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, submatrix_apply, id, Matrix.one_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hk.eq_iff]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self ((1 : Matrix V V ℂ).submatrix id k)
  rw [h1] at h2
  have h3 : ‖(1 : Matrix K K ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  nlinarith [norm_nonneg ((1 : Matrix V V ℂ).submatrix id k)]

private theorem early_embed_apply (k : K → V) (M : Matrix V V ℂ) :
    ((1 : Matrix V V ℂ).submatrix id k)ᴴ * M * (1 : Matrix V V ℂ).submatrix id k =
      M.submatrix k k := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

private theorem early_sandwich {F : Matrix V K ℂ} {G : Matrix K V ℂ} (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1)
    (M : Matrix K K ℂ) : ‖F * M * G‖ ≤ ‖M‖ :=
  calc _ ≤ ‖F‖ * ‖M‖ * ‖G‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

private theorem early_compress_norm (k : K → V) (hk : Function.Injective k) (M : Matrix V V ℂ) :
    ‖M.submatrix k k‖ ≤ ‖M‖ := by
  have h1 := early_embed_norm k hk
  rw [← early_embed_apply]
  exact early_sandwich (by rwa [Matrix.l2_opNorm_conjTranspose]) h1 M

/-- A matrix that vanishes off a set of indices has the norm of its compression. -/
private theorem early_support_norm (k : K → V) (hk : Function.Injective k) (M : Matrix V V ℂ)
    (h1 : ∀ x y, x ∉ Set.range k → M x y = 0) (h2 : ∀ x y, y ∉ Set.range k → M x y = 0) :
    ‖M‖ ≤ ‖M.submatrix k k‖ := by
  have h3 := early_embed_norm k hk
  set G := (1 : Matrix V V ℂ).submatrix id k with hG
  have hM : G * M.submatrix k k * Gᴴ = M := by
    have hGx : ∀ x i, G x i = if x = k i then 1 else 0 := fun x i => by
      rw [hG, submatrix_apply, Matrix.one_apply, id]
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hGx, submatrix_apply, ite_mul, one_mul,
      zero_mul, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
    by_cases hx : x ∈ Set.range k
    · obtain ⟨i, rfl⟩ := hx
      by_cases hy : y ∈ Set.range k
      · obtain ⟨j, rfl⟩ := hy
        simp only [hk.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · rw [h2 _ _ hy]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hy ⟨j, h.symm⟩
    · rw [h1 _ _ hx]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hx ⟨i, h.symm⟩, ite_self]
  conv_lhs => rw [← hM]
  exact early_sandwich h3 (by rwa [Matrix.l2_opNorm_conjTranspose]) _

private theorem early_real_mulVec (D : Matrix J J ℝ) (v : J → ℂ) :
    ∑ i, ‖∑ j, (D i j : ℂ) * v j‖ ^ 2 ≤ ‖D‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have key : ∀ u : J → ℝ, ∑ i, (∑ j, D i j * u j) ^ 2 ≤ ‖D‖ ^ 2 * ∑ j, u j ^ 2 := fun u => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec D (WithLp.toLp 2 u)) 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
    simpa [Matrix.mulVec, dotProduct, sq_abs] using h1
  have hz : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [hz, Finset.sum_add_distrib, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, mul_add]
  exact add_le_add (key _) (key _)

private theorem early_norm_le {M : Matrix K K ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ v : K → ℂ, ∑ i, ‖∑ j, M i j * v j‖ ^ 2 ≤ e ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖M‖ ≤ e := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ he fun v => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Matrix.mulVec, dotProduct] using h v.ofLp

/-- A direct sum of real matrices of norm at most `e`. -/
private theorem early_sum_norm (D : O → Matrix J J ℝ) {e : ℝ} (he : 0 ≤ e) (hD : ∀ c, ‖D c‖ ≤ e) :
    ‖Matrix.blockDiagonal fun c => (D c).map fun r => (r : ℂ)‖ ≤ e := by
  refine early_norm_le he fun v => ?_
  have h1 : ∀ i : J × O, ∑ j, Matrix.blockDiagonal (fun c => (D c).map fun r => (r : ℂ)) i j * v j =
      ∑ p, (D i.2 i.1 p : ℂ) * v (p, i.2) := fun i => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single i.2 (fun c _ hc => by
      rw [Matrix.blockDiagonal_apply, ite_eq_right (Ne.symm hc), zero_mul]) (by simp)]
    rw [Matrix.blockDiagonal_apply, ite_eq_left rfl, Matrix.map_apply]
  simp only [h1]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => (early_real_mulVec (D c) fun p => v (p, c)).trans ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (hD c) 2
  gcongr

private theorem early_entry_norm (M : Matrix K K ℂ) (i j : K) : ‖M i j‖ ≤ ‖M‖ := by
  have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
  have h2 : ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ K)‖ = 1 := by simp
  rw [h2, mul_one] at h1
  refine le_trans ?_ h1
  have h3 := PiLp.norm_apply_le
    ((EuclideanSpace.equiv K ℂ).symm (M *ᵥ (WithLp.toLp 2 (Pi.single j (1 : ℂ))).ofLp)) i
  simpa using h3

end Elimination

section Squares

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {s : TileScale}

/-- The pencil of the fields `x`, the central shifts `y` and the strengths `a`. -/
def early_Pen (s : TileScale) (x : Site m → TileField (b * q)) (y a : Site m → ℝ) :
    Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  scatArg (torusHam (b * m * q) (gluePot b q m s.M x + atCentres b q m y)) (atCentres b q m a) s.E 0

private theorem early_pen_apply (x : Site m → TileField (b * q)) (y a : Site m → ℝ)
    (u v : Site (b * m * q)) : early_Pen s x y a u v =
      (((Anderson2D.hopping (b * m * q)).map Complex.re u v : ℝ) : ℂ) + if u = v then
        ((x (tileOf b q m u) (tilePos b q m u) / Real.sqrt s.M + atCentres b q m y u : ℝ) : ℂ) -
          s.E - Complex.I * (atCentres b q m a u : ℝ) else 0 := by
  unfold early_Pen torusHam
  rw [early_arg_apply]
  by_cases h : u = v
  · subst h
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, ite_true, Pi.add_apply, gluePot]
    push_cast
    ring
  · simp [h]

open Classical in
/-- The sites of the central squares of the tiles in `T`. -/
def early_In (b q m r : ℕ) [NeZero b] [NeZero q] (T : Set (Site m))
    (i : ↥(tileSquare b q r) × ↥T) : Site (b * m * q) := masked_Site b q m i.2.1 i.1.1

private theorem early_in_injective (r : ℕ) (T : Set (Site m)) :
    Function.Injective (early_In b q m r T) := by
  rintro ⟨p, c⟩ ⟨p', c'⟩ h
  have h1 := congrArg (tileOf b q m) h
  have h2 := congrArg (tilePos b q m) h
  unfold early_In at h1 h2
  rw [masked_tileOf_site, masked_tileOf_site] at h1
  rw [masked_tilePos_site, masked_tilePos_site] at h2
  exact Prod.ext (Subtype.ext h2) (Subtype.ext h1)

private theorem early_in_iff (r : ℕ) (T : Set (Site m)) (u : Site (b * m * q)) :
    u ∈ Set.range (early_In b q m r T) ↔
      tileOf b q m u ∈ T ∧ tilePos b q m u ∈ tileSquare b q r := by
  constructor
  · rintro ⟨⟨p, c⟩, rfl⟩
    unfold early_In
    rw [masked_tileOf_site, masked_tilePos_site]
    exact ⟨c.2, p.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(⟨_, h2⟩, ⟨_, h1⟩), masked_site_tile u⟩

private theorem early_square_mono {r r' : ℕ} (h : r ≤ r') : tileSquare b q r ⊆ tileSquare b q r' :=
  fun _ hx => ⟨hx.1.trans (by exact_mod_cast h), hx.2.trans (by exact_mod_cast h)⟩

private theorem early_hop_site {r : ℕ} (hroom : r + 1 ≤ b / 2 * q ∧ b / 2 * q + r + 2 ≤ b * q)
    (c : Site m) {p : Fin (b * q) × Fin (b * q)} (hp : p ∈ tileSquare b q r)
    (u : Site (b * m * q)) : (Anderson2D.hopping (b * m * q)).map Complex.re
      (masked_Site b q m c p) u =
        if tileOf b q m u = c then tileHop (b * q) p (tilePos b q m u) else 0 := by
  obtain ⟨h1, h2⟩ := early_hop_core (m := m) hroom c hp
  by_cases h : tileOf b q m u = c
  · rw [ite_eq_left h, ← h1, ← h, masked_site_tile]
  · rw [ite_eq_right h]
    refine h2 u ?_
    rintro ⟨p', rfl⟩
    exact h (masked_tileOf_site _ _)

variable {x x' : Site m → TileField (b * q)} {y y' a : Site m → ℝ} {T : Set (Site m)}

open Classical in
/-- The pencil on the central squares is a direct sum. -/
private theorem early_pen_in
    (hroom : 16 * s.chartN + 1 ≤ b / 2 * q ∧ b / 2 * q + 16 * s.chartN + 2 ≤ b * q)
    (ha : ∀ c ∈ T, a c = 0) :
    (early_Pen s x y a).submatrix (early_In b q m (16 * s.chartN) T)
        (early_In b q m (16 * s.chartN) T) =
      Matrix.blockDiagonal fun c : ↥T =>
        (-squarePencil b q s (x c) (y c)).map fun r => (r : ℂ) := by
  ext ⟨p, c⟩ ⟨p', c'⟩
  rw [submatrix_apply, early_pen_apply, Matrix.blockDiagonal_apply]
  have hinj := (early_in_injective (b := b) (q := q) (m := m) (16 * s.chartN) T).eq_iff
    (a := (p, c)) (b := (p', c'))
  rw [ite_congr (propext hinj) (fun _ => rfl) fun _ => rfl]
  unfold early_In
  rw [early_hop_site hroom c.1 p.2, masked_tileOf_site, masked_tileOf_site, masked_tilePos_site,
    masked_tilePos_site]
  by_cases hc : c = c'
  · subst hc
    have h1 : atCentres b q m a (masked_Site b q m c.1 p.1) = 0 := by
      unfold atCentres
      rw [masked_tileOf_site, ha _ c.2, ite_self]
    have h2 : atCentres b q m y (masked_Site b q m c.1 p.1) =
        if p.1 = tileCtr b q then y c.1 else 0 := by
      unfold atCentres
      rw [masked_tileOf_site, masked_tilePos_site]
    rw [h1, h2, ite_eq_left rfl, ite_eq_left rfl, Matrix.map_apply, Matrix.neg_apply, squarePencil,
      Matrix.of_apply]
    by_cases hp : p = p'
    · subst hp
      simp only [ite_true]
      push_cast
      ring
    · have hne : (p, c) ≠ (p', c) := fun h => hp (congrArg Prod.fst h)
      rw [ite_eq_right hp, ite_eq_right hne]
      push_cast
      ring
  · have hne : (p, c) ≠ (p', c') := fun h => hc (congrArg Prod.snd h)
    rw [ite_eq_right hc, ite_eq_right hne, ite_eq_right fun h => hc (Subtype.ext h.symm)]
    simp

open Classical in
private theorem early_pen_in_inv
    (hroom : 16 * s.chartN + 1 ≤ b / 2 * q ∧ b / 2 * q + 16 * s.chartN + 2 ≤ b * q)
    (ha : ∀ c ∈ T, a c = 0) (hu : ∀ c ∈ T, IsUnit (squarePencil b q s (x c) (y c)).det) :
    (early_Pen s x y a).submatrix (early_In b q m (16 * s.chartN) T)
        (early_In b q m (16 * s.chartN) T) * Matrix.blockDiagonal (fun c : ↥T =>
          (-(squarePencil b q s (x c) (y c))⁻¹).map fun r => (r : ℂ)) = 1 := by
  rw [early_pen_in hroom ha, ← Matrix.blockDiagonal_mul]
  have h1 : ∀ c : ↥T, (-squarePencil b q s (x c) (y c)).map (fun r => (r : ℂ)) *
      (-(squarePencil b q s (x c) (y c))⁻¹).map (fun r => (r : ℂ)) = 1 := fun c => by
    have h2 := (Matrix.map_mul (L := -squarePencil b q s (x c) (y c))
      (M := -(squarePencil b q s (x c) (y c))⁻¹) (f := Complex.ofRealHom)).symm
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (hu c c.2),
      Matrix.map_one _ (map_zero _) (map_one _)] at h2
    exact h2
  simp only [h1]
  exact Matrix.blockDiagonal_one

private theorem early_ctr_mem (r : ℕ) {u : Site (b * m * q)}
    (h : tilePos b q m u ∉ tileSquare b q r) : tilePos b q m u ≠ tileCtr b q := fun h' =>
  h (h' ▸ masked_ctr_core r)

private theorem early_pen_ne (x : Site m → TileField (b * q)) (y a : Site m → ℝ)
    {u v : Site (b * m * q)} (h : u ≠ v) : early_Pen s x y a u v =
      (((Anderson2D.hopping (b * m * q)).map Complex.re u v : ℝ) : ℂ) := by
  rw [early_pen_apply, ite_eq_right h, add_zero]

/-- Off the central squares two states with the same fields there have the same pencil. -/
private theorem early_pen_out (hout : ∀ c ∉ T, x c = x' c ∧ y c = y' c)
    (hin : ∀ c ∈ T, ∀ p ∉ tileSquare b q (16 * s.chartN), x c p = x' c p)
    {u v : Site (b * m * q)} (hu : u ∉ Set.range (early_In b q m (16 * s.chartN) T)) :
    early_Pen s x y a u v = early_Pen s x' y' a u v := by
  rw [early_pen_apply, early_pen_apply]
  have h1 : x (tileOf b q m u) (tilePos b q m u) = x' (tileOf b q m u) (tilePos b q m u) ∧
      atCentres b q m y u = atCentres b q m y' u := by
    by_cases hc : tileOf b q m u ∈ T
    · have hp : tilePos b q m u ∉ tileSquare b q (16 * s.chartN) := fun hp =>
        hu ((early_in_iff _ _ _).2 ⟨hc, hp⟩)
      refine ⟨hin _ hc _ hp, ?_⟩
      rw [masked_atCentres_off _ (early_ctr_mem _ hp), masked_atCentres_off _ (early_ctr_mem _ hp)]
    · refine ⟨by rw [(hout _ hc).1], ?_⟩
      unfold atCentres
      rw [(hout _ hc).2]
  rw [h1.1, h1.2]

open Classical in
/-- The Schur complements of two states differ by the direct sum of the differences of the central
squares seen from their exteriors. -/
private theorem early_schur_diff
    (hroom : 16 * s.chartN + 1 ≤ b / 2 * q ∧ b / 2 * q + 16 * s.chartN + 2 ≤ b * q) {e : ℝ}
    (he : 0 ≤ e) (hS : ∀ c ∈ T,
      ‖squareSchur b q s (x' c) (y' c) - squareSchur b q s (x c) (y c)‖ ≤ e) :
    ‖(early_Pen s x y a).submatrix
          (Subtype.val : {u // u ∉ Set.range (early_In b q m (16 * s.chartN) T)} → _)
          (early_In b q m (16 * s.chartN) T) *
        (Matrix.blockDiagonal (fun c : ↥T =>
            (-(squarePencil b q s (x' c) (y' c))⁻¹).map fun r => (r : ℂ)) -
          Matrix.blockDiagonal (fun c : ↥T =>
            (-(squarePencil b q s (x c) (y c))⁻¹).map fun r => (r : ℂ))) *
        (early_Pen s x y a).submatrix (early_In b q m (16 * s.chartN) T)
          (Subtype.val : {u // u ∉ Set.range (early_In b q m (16 * s.chartN) T)} → _)‖ ≤ e := by
  set Q := tileSquare b q (16 * s.chartN) with hQ
  set ι := early_In b q m (16 * s.chartN) T with hι
  set B : Matrix ↥Q ↥Qᶜ ℝ := (tileHop (b * q)).submatrix Subtype.val Subtype.val with hB
  let j : ↥Qᶜ × ↥T → {u // u ∉ Set.range ι} := fun i =>
    ⟨masked_Site b q m i.2.1 i.1.1, fun h => i.1.2 (by
      have := ((early_in_iff _ _ _).1 h).2
      rwa [masked_tilePos_site] at this)⟩
  have hj : Function.Injective j := by
    rintro ⟨p, c⟩ ⟨p', c'⟩ h
    have h0 := congrArg Subtype.val h
    have h1 := congrArg (tileOf b q m) h0
    have h2 := congrArg (tilePos b q m) h0
    simp only [j, masked_tileOf_site, masked_tilePos_site] at h1 h2
    exact Prod.ext (Subtype.ext h2) (Subtype.ext h1)
  have hrow : ∀ (o : ↥Q × ↥T) (u : {u // u ∉ Set.range ι}), early_Pen s x y a (ι o) u =
      ((if tileOf b q m u.1 = o.2.1 then tileHop (b * q) o.1.1 (tilePos b q m u.1) else 0 : ℝ) :
        ℂ) := fun o u => by
    have hs : ι o = masked_Site b q m o.2.1 o.1.1 := by rw [hι]; unfold early_In; rfl
    rw [early_pen_ne x y a fun h => u.2 ⟨o, h⟩, hs, early_hop_site hroom o.2.1 o.1.2]
  have hsymm : ∀ u v, early_Pen s x y a u v = early_Pen s x y a v u := fun u v => by
    by_cases h : u = v
    · rw [h]
    · rw [early_pen_ne x y a h, early_pen_ne x y a (Ne.symm h)]
      have := congrFun (congrFun (early_hop_symm (b * m * q)) v) u
      rw [Matrix.transpose_apply] at this
      rw [this]
  have hE : ((early_Pen s x y a).submatrix ι Subtype.val).submatrix id j =
      Matrix.blockDiagonal fun _ : ↥T => B.map fun r => (r : ℂ) := by
    ext ⟨p, c⟩ ⟨p', c'⟩
    rw [submatrix_apply, submatrix_apply, id, hrow, Matrix.blockDiagonal_apply]
    simp only [j, masked_tileOf_site, masked_tilePos_site]
    by_cases h : c = c'
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, hB, Matrix.map_apply, submatrix_apply]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h'.symm), Complex.ofReal_zero]
  have hE' : ((early_Pen s x y a).submatrix (Subtype.val : {u // u ∉ Set.range ι} → _)
      ι).submatrix j id = Matrix.blockDiagonal fun _ : ↥T => Bᵀ.map fun r => (r : ℂ) := by
    have h1 := congrArg Matrix.transpose hE
    rw [Matrix.blockDiagonal_transpose] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · ext i o
      simp only [submatrix_apply, Matrix.transpose_apply]
      exact hsymm _ _
    · simp only [Matrix.transpose_map]
  refine (early_support_norm j hj _ (fun u v hu => ?_) fun u v hv => ?_).trans ?_
  · have hT : ∀ o : ↥Q × ↥T, tileOf b q m u.1 ≠ o.2.1 := fun o h => by
      refine hu ⟨(⟨tilePos b q m u.1, fun hp =>
        u.2 ((early_in_iff _ _ _).2 ⟨h ▸ o.2.2, hp⟩)⟩, o.2), Subtype.ext ?_⟩
      simp only [j, ← h, masked_site_tile]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [submatrix_apply, hsymm, hrow, ite_eq_right (hT o), Complex.ofReal_zero, zero_mul]
  · have hT : ∀ o : ↥Q × ↥T, tileOf b q m v.1 ≠ o.2.1 := fun o h => by
      refine hv ⟨(⟨tilePos b q m v.1, fun hp =>
        v.2 ((early_in_iff _ _ _).2 ⟨h ▸ o.2.2, hp⟩)⟩, o.2), Subtype.ext ?_⟩
      simp only [j, ← h, masked_site_tile]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [submatrix_apply, hrow, ite_eq_right (hT o), Complex.ofReal_zero, mul_zero]
  · have hsub : ∀ (F : Matrix {u // u ∉ Set.range ι} (↥Q × ↥T) ℂ)
        (U : Matrix (↥Q × ↥T) (↥Q × ↥T) ℂ) (G : Matrix (↥Q × ↥T) {u // u ∉ Set.range ι} ℂ),
        (F * U * G).submatrix j j = F.submatrix j id * U * G.submatrix id j := fun F U G => by
      ext i i'
      simp only [submatrix_apply, Matrix.mul_apply, id]
    have hmap : ∀ U : Matrix ↥Q ↥Q ℝ, (Bᵀ.map fun r => (r : ℂ)) * (U.map fun r => (r : ℂ)) *
        (B.map fun r => (r : ℂ)) = (Bᵀ * U * B).map fun r => (r : ℂ) := fun U => by
      have h1 := Matrix.map_mul (L := Bᵀ * U) (M := B) (f := Complex.ofRealHom)
      have h2 := Matrix.map_mul (L := Bᵀ) (M := U) (f := Complex.ofRealHom)
      rw [h2] at h1
      exact h1.symm
    rw [hsub, hE, hE', Matrix.mul_sub, Matrix.sub_mul, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_sub]
    have h2 : ((fun c : ↥T => (Bᵀ.map fun r => (r : ℂ)) *
          ((-(squarePencil b q s (x' c) (y' c))⁻¹).map fun r => (r : ℂ)) *
            (B.map fun r => (r : ℂ))) - fun c : ↥T => (Bᵀ.map fun r => (r : ℂ)) *
          ((-(squarePencil b q s (x c) (y c))⁻¹).map fun r => (r : ℂ)) *
            (B.map fun r => (r : ℂ))) = fun c : ↥T =>
        (squareSchur b q s (x c) (y c) - squareSchur b q s (x' c) (y' c)).map fun r => (r : ℂ) := by
      funext c
      rw [Pi.sub_apply, hmap, hmap]
      have hs : ∀ z w, squareSchur b q s z w = Bᵀ * (squarePencil b q s z w)⁻¹ * B := fun _ _ => rfl
      rw [hs, hs]
      ext i i'
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.neg_apply]
      push_cast
      ring
    rw [h2]
    refine early_sum_norm _ he fun c => ?_
    rw [norm_sub_rev]
    exact hS c c.2

open Classical in
/-- The entries of the inverses of two states off the central squares. -/
private theorem early_inverse_diff
    (hroom : 16 * s.chartN + 1 ≤ b / 2 * q ∧ b / 2 * q + 16 * s.chartN + 2 ≤ b * q)
    (ha : ∀ c ∈ T, a c = 0) (hout : ∀ c ∉ T, x c = x' c ∧ y c = y' c)
    (hin : ∀ c ∈ T, ∀ p ∉ tileSquare b q (16 * s.chartN), x c p = x' c p)
    (hu : ∀ c ∈ T, IsUnit (squarePencil b q s (x c) (y c)).det)
    (hu' : ∀ c ∈ T, IsUnit (squarePencil b q s (x' c) (y' c)).det) {e L : ℝ} (he : 0 ≤ e)
    (hS : ∀ c ∈ T, ‖squareSchur b q s (x' c) (y' c) - squareSchur b q s (x c) (y c)‖ ≤ e)
    (hd : IsUnit (early_Pen s x y a).det) (hd' : IsUnit (early_Pen s x' y' a).det)
    (hL : ‖(early_Pen s x' y' a)⁻¹‖ ≤ L) (hLe : 2 * L * e ≤ 1) {u v : Site (b * m * q)}
    (h1 : u ∉ Set.range (early_In b q m (16 * s.chartN) T))
    (h2 : v ∉ Set.range (early_In b q m (16 * s.chartN) T)) :
    ‖(early_Pen s x' y' a)⁻¹ u v - (early_Pen s x y a)⁻¹ u v‖ ≤ 2 * L ^ 2 * e := by
  set ι := early_In b q m (16 * s.chartN) T with hι
  have hinj : Function.Injective ι := early_in_injective _ _
  set k : {u // u ∉ Set.range ι} → Site (b * m * q) := Subtype.val with hk
  have hek : ∀ o i, ι o ≠ k i := fun o i h => i.2 ⟨o, h⟩
  have hsum : ∀ f : Site (b * m * q) → ℂ, ∑ v, f v = (∑ o, f (ι o)) + ∑ i, f (k i) := fun f => by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun u => u ∈ Set.range ι) f]
    congr 1
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.ofInjective ι hinj) fun u => f u.1).symm
    congr!
  have hAkk : (early_Pen s x y a).submatrix k k = (early_Pen s x' y' a).submatrix k k := by
    ext i j
    exact early_pen_out hout hin i.2
  have hAke : (early_Pen s x' y' a).submatrix k ι = (early_Pen s x y a).submatrix k ι := by
    ext i j
    exact (early_pen_out hout hin i.2).symm
  have hAek : (early_Pen s x' y' a).submatrix ι k = (early_Pen s x y a).submatrix ι k := by
    ext i j
    rw [submatrix_apply, submatrix_apply, early_pen_ne _ _ _ (hek i j),
      early_pen_ne _ _ _ (hek i j)]
  have k1 := early_kept _ _ _ ι k Subtype.val_injective hek hsum (Matrix.mul_nonsing_inv _ hd)
    (early_pen_in_inv hroom ha hu)
  have k2 := early_kept _ _ _ ι k Subtype.val_injective hek hsum (Matrix.mul_nonsing_inv _ hd')
    (early_pen_in_inv hroom ha hu')
  rw [hAke, hAek, ← hAkk] at k2
  have h3 := early_perturb k1 k2 he (e := e) (L := L) (by
    rw [sub_sub_sub_cancel_left, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact early_schur_diff hroom he hS)
    ((early_compress_norm k Subtype.val_injective _).trans hL) hLe
  refine le_trans ?_ h3
  exact early_entry_norm ((early_Pen s x' y' a)⁻¹.submatrix k k -
    (early_Pen s x y a)⁻¹.submatrix k k) ⟨u, h1⟩ ⟨v, h2⟩

/-- The data energies of two states with the same strengths, at the centres, and close
resolvents. -/
private theorem early_energy_diff {H H' : Matrix (Site (b * m * q)) (Site (b * m * q)) ℝ}
    (hH : Hᵀ = H) (hH' : H'ᵀ = H') {α : Site m → ℝ} (hα : ∀ c, 0 ≤ α c ∧ α c ≤ 1) {E η : ℝ}
    (hη : 0 ≤ η) (h : ∀ u v, atCentres b q m α u ≠ 0 → atCentres b q m α v ≠ 0 →
      ‖scatResolvent H' (atCentres b q m α) E 0 u v -
        scatResolvent H (atCentres b q m α) E 0 u v‖ ≤ η)
    {f : Site (b * m * q) → ℝ} (hf : ∀ u v, |f u - f v| ≤ 1) :
    dataEnergy (scatMatrix H' (atCentres b q m α) E 0) f ≤
      dataEnergy (scatMatrix H (atCentres b q m α) E 0) f + 4 * (m : ℝ) ^ 4 * η := by
  classical
  set A := atCentres b q m α with hA
  have hA0 : ∀ u, 0 ≤ A u ∧ A u ≤ 1 := fun u => by
    rw [hA]; unfold atCentres; split_ifs
    · exact hα _
    · exact ⟨le_rfl, zero_le_one⟩
  set F : Finset (Site (b * m * q)) := masked_Chan b q m 0 with hF
  have hFA : ∀ u, A u ≠ 0 → u ∈ F := fun u hu => by
    have hp : tilePos b q m u = tileCtr b q := by
      by_contra hp
      exact hu (masked_atCentres_off _ hp)
    simp only [hF, masked_Chan, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl hp
  have key : ∀ u v, ‖scatMatrix H' A E 0 u v‖ ^ 2 * (f u - f v) ^ 2 ≤
      ‖scatMatrix H A E 0 u v‖ ^ 2 * (f u - f v) ^ 2 +
        (if u ∈ F then 1 else 0) * ((if v ∈ F then 1 else 0) * (4 * η)) := fun u v => by
    have hr : 0 ≤ (if u ∈ F then (1 : ℝ) else 0) * ((if v ∈ F then 1 else 0) * (4 * η)) := by
      positivity
    by_cases huv : u = v
    · subst huv; simp only [sub_self]; nlinarith
    by_cases hz : A u = 0 ∨ A v = 0
    · rw [masked_scat_off H' A E huv hz, masked_scat_off H A E huv hz]
      linarith
    · push Not at hz
      rw [ite_eq_left (hFA u hz.1), ite_eq_left (hFA v hz.2), one_mul, one_mul]
      have h1 : ‖scatMatrix H' A E 0 u v‖ ≤ 1 := entry_norm_bound_of_unitary
        (masked_scat_unitary hH' (fun u => (hA0 u).1) E).1 u v
      have h2 : ‖scatMatrix H A E 0 u v‖ ≤ 1 := entry_norm_bound_of_unitary
        (masked_scat_unitary hH (fun u => (hA0 u).1) E).1 u v
      have hs : ∀ u, ‖((Real.sqrt (A u) : ℝ) : ℂ)‖ ≤ 1 := fun u => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.2 (hA0 u).2
      have h3 : ‖scatMatrix H' A E 0 u v - scatMatrix H A E 0 u v‖ ≤ 2 * η := by
        have : scatMatrix H' A E 0 u v - scatMatrix H A E 0 u v =
            2 * Complex.I * ((Real.sqrt (A u) : ℝ) : ℂ) * (scatResolvent H' A E 0 u v -
              scatResolvent H A E 0 u v) * ((Real.sqrt (A v) : ℝ) : ℂ) := by
          rw [masked_scat_apply, masked_scat_apply]
          ring
        rw [this, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I]
        have h4 := h u v hz.1 hz.2
        have h5 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h5]
        calc _ ≤ 2 * 1 * 1 * η * 1 := by
              gcongr
              · exact hs u
              · exact hs v
          _ = 2 * η := by ring
      have h4 := norm_sub_norm_le (scatMatrix H' A E 0 u v) (scatMatrix H A E 0 u v)
      have h5 : ‖scatMatrix H' A E 0 u v‖ ^ 2 ≤ ‖scatMatrix H A E 0 u v‖ ^ 2 + 4 * η := by
        nlinarith [norm_nonneg (scatMatrix H' A E 0 u v), norm_nonneg (scatMatrix H A E 0 u v)]
      have h6 : (f u - f v) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hf u v)
      nlinarith [sq_nonneg (f u - f v)]
  unfold dataEnergy
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => key u v).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  have h1 : ∑ u, (if u ∈ F then (1 : ℝ) else 0) = (m : ℝ) ^ 2 := by
    rw [← early_chan_card (b := b) (q := q) (m := m), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  ring

end Squares

/-! ### The central change of the field -/

section Change

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale}
  {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ}

/-- The strengths of the second alternative at the statuses `a`. -/
def early_Late (s : TileScale) (a : Site m → Fin 3) (c : Site m) : ℝ := if a c = 2 then s.σ' else 0

/-- The central shifts of the marked tiles. -/
def early_Move (a : Site m → Fin 3) (y : Site m → ℝ) (c : Site m) : ℝ := if a c = 1 then y c else 0

/-- The scattering matrix of the fields `x` and the central shifts `y` with the strengths of the
second alternative alone. -/
def early_Scat (s : TileScale) (a : Site m → Fin 3) (x : Site m → TileField (b * q))
    (y : Site m → ℝ) : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  scatMatrix (torusHam (b * m * q) (gluePot b q m s.M x + atCentres b q m y))
    (atCentres b q m (early_Late s a)) s.E 0

private theorem early_torus_symm (L : ℕ) [NeZero L] (V : Site L → ℝ) :
    (torusHam L V)ᵀ = torusHam L V := by
  unfold torusHam
  rw [Matrix.transpose_add, early_hop_symm, Matrix.diagonal_transpose]

private theorem early_at_zero : atCentres b q m (0 : Site m → ℝ) = 0 := by
  funext u
  unfold atCentres
  simp

private theorem early_late_mem (hσ : 0 ≤ s.σ') (hσ1 : s.σ' ≤ 1) (a : Site m → Fin 3) (c : Site m) :
    0 ≤ early_Late s a c ∧ early_Late s a c ≤ 1 := by
  unfold early_Late
  split_ifs
  · exact ⟨hσ, hσ1⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem early_scat_mem (hσ : 0 ≤ s.σ') (hσ1 : s.σ' ≤ 1) {f : Site (b * m * q) → ℝ}
    (hf : ∀ u v, |f u - f v| ≤ 1) (a : Site m → Fin 3) (x : Site m → TileField (b * q))
    (y : Site m → ℝ) : 0 ≤ dataEnergy (early_Scat s a x y) f ∧
      dataEnergy (early_Scat s a x y) f ≤ (m : ℝ) ^ 2 := by
  have h0 : ∀ u, 0 ≤ atCentres b q m (early_Late s a) u := fun u => by
    unfold atCentres; split_ifs
    · exact (early_late_mem hσ hσ1 a _).1
    · exact le_rfl
  refine ⟨early_dataEnergy_nonneg _ _, ?_⟩
  rw [← early_chan_card (b := b) (q := q)]
  refine early_dataEnergy_le (early_torus_symm _ _) h0 s.E hf _ fun u hu => ?_
  refine masked_atCentres_off _ fun h => hu ?_
  simp only [masked_Chan, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl h

/-- In the literal regime the central change of the field is the shift. -/
private theorem early_literal (h : t.IsTileLaw s) (hf : ¬ s.IsFine) (w : Site m → t.Sample)
    (y : Site m → ℝ) :
    gluePot b q m s.M (fun c => (t.complete (w c, y c)).2) + atCentres b q m 0 =
      gluePot b q m s.M (fun c => (w c).2.2) +
        atCentres b q m (early_Move (fun c => (w c).1) y) := by
  have hM : Real.sqrt s.M ≠ 0 := (Real.sqrt_pos.2 h.M_pos).ne'
  rw [early_at_zero, add_zero]
  funext u
  rw [Pi.add_apply]
  unfold gluePot atCentres early_Move Tile.complete
  by_cases h1 : (w (tileOf b q m u)).1 = 1
  · simp only [ite_eq_left h1, h.literal hf, Pi.add_apply, Pi.single_apply]
    by_cases h2 : tilePos b q m u = tileCtr b q
    · rw [ite_eq_left h2, ite_eq_left h2]
      field_simp
    · rw [ite_eq_right h2, ite_eq_right h2, add_zero, add_zero]
  · simp only [ite_eq_right h1, ite_self, add_zero]

private theorem early_complete_late (w : Site m → t.Sample) (y : Site m → ℝ) :
    early_Late s (fun c => (t.complete (w c, y c)).1) = early_Late s fun c => (w c).1 := by
  funext c
  unfold early_Late Tile.complete
  by_cases h1 : (w c).1 = 1
  · simp [h1]
  · simp only [ite_eq_right h1]

open Classical in
/-- The comparison of the completed state with the state after the central change of the field. -/
private theorem early_point (h : t.IsTileLaw s) (hσ1 : s.σ' ≤ 1) {L₁ : ℝ}
    (hL : 2 * L₁ * Real.exp (-(s.a₀ * s.v)) ≤ 1) {f : Site (b * m * q) → ℝ}
    (hf : ∀ u v, |f u - f v| ≤ 1) (w : Site m → t.Sample) (y : Site m → ℝ)
    (hy : ∀ c, |y c| ≤ s.R)
    (hext : s.IsFine → ∀ c, (w c).1 = 1 → t.ExteriorOK s (w c).2.1 (w c).2.2)
    (hinv : ‖scatResolvent (torusHam (b * m * q)
      (gluePot b q m s.M (fun c => (t.complete (w c, y c)).2) + atCentres b q m 0))
        (atCentres b q m (early_Late s fun c => (t.complete (w c, y c)).1)) s.E 0‖ ≤ L₁)
    (hdet : IsUnit (early_Pen s (fun c => (w c).2.2) (early_Move (fun c => (w c).1) y)
      (early_Late s fun c => (w c).1)).det) :
    dataEnergy (early_Scat s (fun c => (t.complete (w c, y c)).1)
        (fun c => (t.complete (w c, y c)).2) 0) f ≤
      dataEnergy (early_Scat s (fun c => (w c).1) (fun c => (w c).2.2)
        (early_Move (fun c => (w c).1) y)) f +
        8 * (m : ℝ) ^ 4 * (L₁ ^ 2 * Real.exp (-(s.a₀ * s.v))) := by
  set e := Real.exp (-(s.a₀ * s.v)) with he
  have he0 : 0 < e := Real.exp_pos _
  have herr : 0 ≤ 8 * (m : ℝ) ^ 4 * (L₁ ^ 2 * e) := by positivity
  rw [early_complete_late] at hinv
  by_cases hfine : s.IsFine
  swap
  · have h1 : early_Scat s (fun c => (t.complete (w c, y c)).1)
        (fun c => (t.complete (w c, y c)).2) 0 = early_Scat s (fun c => (w c).1)
          (fun c => (w c).2.2) (early_Move (fun c => (w c).1) y) := by
      unfold early_Scat
      rw [early_literal h hfine, early_complete_late]
    rw [h1]
    linarith
  set α := early_Late s fun c => (w c).1 with hα
  set x := fun c => (w c).2.2 with hx
  set x' := fun c => (t.complete (w c, y c)).2 with hx'
  set z := early_Move (fun c => (w c).1) y with hz
  have hnn : 0 ≤ dataEnergy (early_Scat s (fun c => (w c).1) x z) f := early_dataEnergy_nonneg _ _
  have hS : early_Scat s (fun c => (t.complete (w c, y c)).1) x' 0 =
      scatMatrix (torusHam (b * m * q) (gluePot b q m s.M x' + atCentres b q m 0))
        (atCentres b q m α) s.E 0 := by
    unfold early_Scat
    rw [early_complete_late]
  by_cases hdet' : IsUnit (early_Pen s x' 0 α).det
  swap
  · have h1 : early_Scat s (fun c => (t.complete (w c, y c)).1) x' 0 = 1 := by
      rw [hS]
      exact early_scat_singular _ _ _ hdet'
    rw [h1, early_dataEnergy_one]
    linarith
  set T : Set (Site m) := {c | (w c).1 = 1} with hT
  have hroom : 16 * s.chartN + 1 ≤ b / 2 * q ∧ b / 2 * q + 16 * s.chartN + 2 ≤ b * q := by
    have h1 := h.room
    have h2 := h.chart_core
    omega
  have hin1 : ∀ c ∈ T, x' c = t.chg (w c).2.1 (y c) (x c) ∧ z c = y c := fun c hc => by
    have hc' : (w c).1 = 1 := hc
    refine ⟨?_, ?_⟩
    · simp only [hx', hx, Tile.complete, ite_eq_left hc']
    · simp only [hz, early_Move, ite_eq_left hc']
  have hout : ∀ c ∉ T, x c = x' c ∧ z c = (0 : Site m → ℝ) c := fun c hc => by
    have hc' : ¬ (w c).1 = 1 := hc
    refine ⟨?_, ?_⟩
    · simp only [hx', hx, Tile.complete, ite_eq_right hc']
    · simp only [hz, early_Move, ite_eq_right hc', Pi.zero_apply]
  have ha : ∀ c ∈ T, α c = 0 := fun c hc => by
    have hc' : (w c).1 = 1 := hc
    simp only [hα, early_Late, hc']
    simp
  have hin : ∀ c ∈ T, ∀ p ∉ tileSquare b q (16 * s.chartN), x c p = x' c p := fun c hc p hp => by
    rw [(hin1 c hc).1]
    refine ((h.moves hfine (w c).2.1 (y c) (x c) (hy c)).1 p fun hp' => hp ?_).symm
    exact early_square_mono (by omega) hp'
  have hE : ∀ c ∈ T, IsUnit (squarePencil b q s (x' c) ((0 : Site m → ℝ) c)).det ∧
      IsUnit (squarePencil b q s (x c) (z c)).det ∧
        ‖squareSchur b q s (x' c) ((0 : Site m → ℝ) c) - squareSchur b q s (x c) (z c)‖ ≤ e :=
    fun c hc => by
      rw [(hin1 c hc).1, (hin1 c hc).2]
      exact hext hfine c hc (y c) (hy c)
  rw [hS]
  refine (early_energy_diff (H := torusHam (b * m * q) (gluePot b q m s.M x + atCentres b q m z))
    (early_torus_symm _ _) (early_torus_symm _ _)
    (fun c => early_late_mem h.late_nonneg.2 hσ1 _ c) (η := 2 * L₁ ^ 2 * e) (by positivity)
    (fun u v hu hv => ?_) hf).trans (le_of_eq ?_)
  · have hr : ∀ u : Site (b * m * q), atCentres b q m α u ≠ 0 →
        u ∉ Set.range (early_In b q m (16 * s.chartN) T) := fun u hu hu' => by
      refine hu ?_
      unfold atCentres
      rw [ha _ ((early_in_iff _ _ _).1 hu').1, ite_self]
    exact early_inverse_diff hroom ha hout hin (fun c hc => (hE c hc).2.1)
      (fun c hc => (hE c hc).1) he0.le (fun c hc => (hE c hc).2.2) hdet hdet' hinv hL
      (hr u hu) (hr v hv)
  · unfold early_Scat
    ring

/-! ### The laws -/

private theorem early_field_meas {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → Site m → TileField (b * q)} {y : Ω → Site m → ℝ} (hx : Measurable x)
    (hy : Measurable y) (u v : Site (b * m * q)) : Measurable fun ω =>
      torusHam (b * m * q) (gluePot b q m s.M (x ω) + atCentres b q m (y ω)) u v := by
  unfold torusHam
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.add_apply]
    refine measurable_const.add (Measurable.add ?_ ?_)
    · unfold gluePot
      exact (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hx))).div_const _
    · exact masked_meas_atCentres _ (fun c => (measurable_pi_apply c).comp hy) u
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ huv]
    exact measurable_const

private theorem early_late_meas {Ω : Type*} [MeasurableSpace Ω] {a : Ω → Site m → Fin 3}
    (ha : Measurable a) (u : Site (b * m * q)) :
    Measurable fun ω => atCentres b q m (early_Late s (a ω)) u := by
  refine masked_meas_atCentres _ (fun c => ?_) u
  exact Measurable.ite (((measurable_pi_apply c).comp ha) (measurableSet_singleton 2))
    measurable_const measurable_const

private theorem early_scat_meas {Ω : Type*} [MeasurableSpace Ω] {a : Ω → Site m → Fin 3}
    {x : Ω → Site m → TileField (b * q)} {y : Ω → Site m → ℝ} (ha : Measurable a)
    (hx : Measurable x) (hy : Measurable y) (f : Site (b * m * q) → ℝ) :
    Measurable fun ω => dataEnergy (early_Scat s (a ω) (x ω) (y ω)) f :=
  early_meas_dataEnergy _ (masked_meas_scat _ _ _ (early_field_meas hx hy) (early_late_meas ha)) f

private theorem early_pen_meas {Ω : Type*} [MeasurableSpace Ω] {a : Ω → Site m → Fin 3}
    {x : Ω → Site m → TileField (b * q)} {y : Ω → Site m → ℝ} (ha : Measurable a)
    (hx : Measurable x) (hy : Measurable y) (u v : Site (b * m * q)) :
    Measurable fun ω => early_Pen s (x ω) (y ω) (early_Late s (a ω)) u v := by
  unfold early_Pen
  simp only [early_arg_apply]
  refine (Complex.measurable_ofReal.comp (early_field_meas hx hy u v)).sub ?_
  by_cases huv : u = v
  · simp only [ite_eq_left huv]
    exact measurable_const.add
      (measurable_const.mul (Complex.measurable_ofReal.comp (early_late_meas ha u)))
  · simp only [ite_eq_right huv]
    exact measurable_const

private theorem early_norm_meas {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    {M : Ω → Matrix V V ℂ} (hM : ∀ u v, Measurable fun ω => M ω u v) :
    Measurable fun ω => ‖M ω‖ := by
  let φ : (V → V → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :=
    { toFun := fun M => Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (Matrix.of M)
      map_add' := fun M N => map_add (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ))
        (Matrix.of M) (Matrix.of N)
      map_smul' := fun c M => map_smul (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ)) c (Matrix.of M) }
  have h1 : Continuous fun M : V → V → ℂ => ‖φ M‖ :=
    (LinearMap.continuous_of_finiteDimensional φ).norm
  have h2 : Measurable fun ω => fun u v => M ω u v :=
    Measurable.of_eval fun u => Measurable.of_eval fun v => hM u v
  exact h1.measurable.comp h2

private theorem early_preimage_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {μ' : Measure β} {g : α → β} (hg : MeasurePreserving g μ μ') (S : Set β) :
    μ (g ⁻¹' S) ≤ μ' S := by
  refine (measure_mono (Set.preimage_mono (subset_toMeasurable μ' S))).trans ?_
  rw [hg.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet, measure_toMeasurable]

/-- Integration of a bound off a set. -/
private theorem early_mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {K c : ℝ}
    (hf1 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ K) (hg1 : ∀ ω, 0 ≤ g ω ∧ g ω ≤ K) (hc : 0 ≤ c) (S : Set Ω)
    (h : ∀ᵐ ω ∂P, ω ∉ S → f ω ≤ g ω + c) : ∫ ω, f ω ∂P ≤ ∫ ω, g ω ∂P + c + K * P.real S := by
  set S' := toMeasurable P S with hS'
  have hm : MeasurableSet S' := measurableSet_toMeasurable _ _
  have hif : Integrable f P := masked_integrable hf fun ω => by
    rw [abs_of_nonneg (hf1 ω).1]; exact (hf1 ω).2
  have hig : Integrable g P := masked_integrable hg fun ω => by
    rw [abs_of_nonneg (hg1 ω).1]; exact (hg1 ω).2
  have hgc : Integrable (fun ω => g ω + c) P := hig.add (integrable_const c)
  have hind : Integrable (S'.indicator fun _ => K) P := (integrable_const K).indicator hm
  have h1 : ∫ ω, f ω ∂P ≤ ∫ ω, (g ω + c + S'.indicator (fun _ => K) ω) ∂P := by
    refine integral_mono_ae hif (hgc.add hind) ?_
    filter_upwards [h] with ω hω
    by_cases hs : ω ∈ S'
    · rw [Set.indicator_of_mem hs]
      linarith [(hf1 ω).2, (hg1 ω).1]
    · rw [Set.indicator_of_notMem hs, add_zero]
      exact hω fun h' => hs (subset_toMeasurable _ _ h')
  refine h1.trans (le_of_eq ?_)
  rw [integral_add hgc hind, integral_add hig (integrable_const c), integral_indicator_const _ hm]
  have hSS : P.real S' = P.real S := by
    rw [measureReal_def, measureReal_def, hS', measure_toMeasurable]
  rw [hSS]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

private theorem early_mp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {μ' : Measure β} {g : α → β} (hg : MeasurePreserving g μ μ') {f : β → ℝ}
    (hf : Measurable f) : ∫ y, f y ∂μ' = ∫ x, f (g x) ∂μ := by
  rw [← hg.map_eq, integral_map hg.aemeasurable hf.aestronglyMeasurable]

/-- A mark on which the central change has no exterior estimate is improbable. -/
private theorem early_chart_bad (h : t.IsTileLaw s) {ν : Measure ℝ}
    (hl : IsProbabilityMeasure (t.law s ν)) (hf : s.IsFine) :
    t.law s ν {w | w.1 = 1 ∧ ¬ t.ExteriorOK s w.2.1 w.2.2} ≤
      ENNReal.ofReal (Real.exp (-(s.a₀ * s.v))) := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have := h.prior
  have key : ∀ B : Set (t.Lab × TileField (b * q)),
      t.law s ν (({1} : Set (Fin 3)) ×ˢ B) = ENNReal.ofReal s.p * t.present B := fun B => by
    simp [Tile.law, Measure.prod_prod]
  have hp : ENNReal.ofReal s.p ≤ 1 := by
    have h1 := key Set.univ
    rw [measure_univ, mul_one] at h1
    rw [← h1]
    exact prob_le_one
  have hset : {w : t.Sample | w.1 = 1 ∧ ¬ t.ExteriorOK s w.2.1 w.2.2} =
      ({1} : Set (Fin 3)) ×ˢ {w | ¬ t.ExteriorOK s w.1 w.2} := by
    ext w
    simp
  rw [hset, key]
  calc _ ≤ 1 * ENNReal.ofReal (Real.exp (-(s.a₀ * s.v))) := by
        gcongr
        exact h.exterior hf
    _ = _ := one_mul _

private theorem early_meas_complete (h : t.IsTileLaw s) : Measurable t.complete := by
  refine Measurable.ite ?_ ?_ ?_
  · exact (measurable_fst.comp measurable_fst) (measurableSet_singleton (1 : Fin 3))
  · exact measurable_const.prodMk (h.meas_chg.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  · exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).comp measurable_fst

/-- The completed state as a function of the tiles and of the total shifts. -/
private theorem early_completed (v : Site m → masked_Red t n) :
    masked_Cst s τ (0 : Site (b * m * q) → ℝ) 0 Finset.univ ∅ v =
      early_Scat s (fun c => (v c).1.1) (fun c => (v c).1.2.2)
        (early_Move (fun c => (v c).1.1) fun c => ∑ k, (v c).2 k) ∧
    scatArg (masked_Ham s 0 Finset.univ ∅ v) (masked_Abs s τ 0 Finset.univ ∅ v) s.E 0 =
      early_Pen s (fun c => (v c).1.2.2) (early_Move (fun c => (v c).1.1) fun c => ∑ k, (v c).2 k)
          (early_Late s fun c => (v c).1.1) := by
  have h1 : masked_Shift Finset.univ ∅ v =
      early_Move (fun c => (v c).1.1) fun c => ∑ k, (v c).2 k := by
    funext c
    unfold masked_Shift early_Move
    simp only [Finset.mem_univ, ite_true]
  have h2 : masked_Str s τ Finset.univ ∅ v = early_Late s fun c => (v c).1.1 := by
    funext c
    unfold masked_Str early_Late
    by_cases hc : (v c).1.1 = 1
    · simp [hc]
    · rw [ite_eq_right hc]
  have h3 : masked_Ham s 0 Finset.univ ∅ v = torusHam (b * m * q)
      (gluePot b q m s.M (fun c => (v c).1.2.2) + atCentres b q m
        (early_Move (fun c => (v c).1.1) fun c => ∑ k, (v c).2 k)) := by
    unfold masked_Ham
    rw [h1, add_zero]
  have h4 : masked_Abs s τ (0 : Site (b * m * q) → ℝ) Finset.univ ∅ v =
      atCentres b q m (early_Late s fun c => (v c).1.1) := by
    unfold masked_Abs
    rw [h2, add_zero]
  constructor
  · unfold masked_Cst early_Scat
    rw [h3, h4]
  · unfold early_Pen
    rw [h3, h4]

/-- The energy of the late law in four coordinates. -/
private theorem early_late_eq (h : t.IsTileLaw s) (hσ1 : s.σ' ≤ 1) :
    lateEnergy s t m = ∑ i, ∫ w, dataEnergy (early_Scat s (fun c => (w c).1)
      (fun c => (w c).2.2) 0) (early_Coord (b * m * q) i)
        ∂(Measure.pi fun _ : Site m => t.lateLaw s) := by
  have := t.lateLaw_isProbability h
  have hE : ∀ w : Site m → t.Sample, transEnergy (scatMatrix (lateHam s t m w).1
      (lateHam s t m w).2 s.E 0) / ((b * m * q : ℕ) : ℝ) ^ 2 =
        ∑ i, dataEnergy (early_Scat s (fun c => (w c).1) (fun c => (w c).2.2) 0)
          (early_Coord (b * m * q) i) := fun w => by
    rw [early_energy_coord]
    unfold early_Scat lateHam
    rw [early_at_zero, add_zero]
    rfl
  unfold lateEnergy
  rw [integral_div, early_units, ← integral_div]
  simp only [hE]
  refine integral_finsetSum _ fun i _ => masked_integrable (C := (m : ℝ) ^ 2) ?_ fun w => ?_
  · exact early_scat_meas (Measurable.of_eval fun c => measurable_fst.comp (measurable_pi_apply c))
      (Measurable.of_eval fun c =>
        (measurable_snd.comp measurable_snd).comp (measurable_pi_apply c)) measurable_const _
  · obtain ⟨h1, h2⟩ := early_scat_mem h.late_nonneg.2 hσ1 (early_coord_diff i)
      (fun c => (w c).1) (fun c => (w c).2.2) 0
    rwa [abs_of_nonneg h1]

private theorem early_late_set (L₁ : ℝ) (w : Site m → t.Sample) :
    (L₁ < ‖scatResolvent (torusHam (b * m * q)
      (gluePot b q m s.M (fun c => (w c).2.2) + atCentres b q m 0))
        (atCentres b q m (early_Late s fun c => (w c).1)) s.E 0‖) ↔
      L₁ < ‖scatResolvent (lateHam s t m w).1 (lateHam s t m w).2 s.E 0‖ := by
  unfold lateHam early_Late
  rw [early_at_zero, add_zero]

/-- The central change of the field at all marks together. -/
private theorem early_change (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s) (hσ1 : s.σ' ≤ 1)
    (hA : 4 * s.p ≤ A) (hR : 4 * A ≤ s.R) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) {L₁ ρ : ℝ}
    (hL1 : 1 ≤ L₁) (hL : 2 * L₁ * Real.exp (-(s.a₀ * s.v)) ≤ 1)
    (hρ : (Measure.pi fun _ : Site m => t.lateLaw s).real {w | L₁ <
        ‖scatResolvent (lateHam s t m w).1 (lateHam s t m w).2 s.E 0‖} ≤ ρ)
    {f : Site (b * m * q) → ℝ} (hf : ∀ u v, |f u - f v| ≤ 1) :
    ∫ w, dataEnergy (early_Scat s (fun c => (w c).1) (fun c => (w c).2.2) 0) f
        ∂(Measure.pi fun _ : Site m => t.lateLaw s) ≤
      early_Mean (n := n) χ s A τ t (cutShift χ A s.p τ n s.R) f Finset.univ ∅ +
        8 * (m : ℝ) ^ 4 * (L₁ ^ 2 * Real.exp (-(s.a₀ * s.v))) +
          (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (totalShift χ A s.p τ n).real {y | s.R < |y|} +
            (m : ℝ) ^ 2 * Real.exp (-(s.a₀ * s.v)) + ρ) := by
  classical
  set ν := cutShift χ A s.p τ n s.R with hν
  set Q := totalShift χ A s.p τ n with hQ
  set e := Real.exp (-(s.a₀ * s.v)) with he
  have hcs := cutShift_isCentralShift hχ h.p_pos hA hτ hτ1 hn hR
  have hνp : IsProbabilityMeasure ν := hcs.prob
  have hνR : ∀ᵐ y ∂ν, |y| ≤ s.R := hcs.support
  have hl : IsProbabilityMeasure (t.law s ν) := t.law_isProbability h hνp hνR
  have hll : IsProbabilityMeasure (t.lateLaw s) := t.lateLaw_isProbability h
  have hsh := fun b => masked_shift_prob hχ A b
  have hQp : IsProbabilityMeasure Q := by
    rw [hQ]; unfold totalShift
    infer_instance
  obtain ⟨κ, hκ1, hκ2, hκ3⟩ := exists_cutShift_coupling hχ h.p_pos hA hτ hτ1 hn hR
  have hκp : IsProbabilityMeasure κ := by
    refine ⟨?_⟩
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, hκ1]
    exact hQp.measure_univ
  set P := Measure.pi fun _ : Site m => (t.law s ν).prod κ with hP
  -- the completed state
  have hsum : MeasurePreserving (fun y : Option (Fin n) → ℝ => ∑ k, y k)
      (Measure.pi fun k : Option (Fin n) => shiftLaw χ A
        (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal) Q :=
    ⟨Finset.measurable_sum _ fun k _ => measurable_pi_apply k, rfl⟩
  have m1 : MeasurePreserving (fun (v : Site m → masked_Red t n) c => ((v c).1, ∑ k, (v c).2 k))
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)
      (Measure.pi fun _ : Site m => (t.law s ν).prod Q) :=
    measurePreserving_pi _ _ fun _ => (MeasurePreserving.id _).prod hsum
  have m2 : MeasurePreserving (fun (ω : Site m → t.Sample × (ℝ × ℝ)) c => ((ω c).1, (ω c).2.1)) P
      (Measure.pi fun _ : Site m => (t.law s ν).prod Q) :=
    measurePreserving_pi _ _ fun _ => (MeasurePreserving.id _).prod ⟨measurable_fst, hκ1⟩
  -- the late law
  have hg : Measurable fun w : t.Sample => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hgp : IsProbabilityMeasure ((t.lateLaw s).map fun w => (w.1, w.2.2)) := inferInstance
  have m3 : MeasurePreserving (fun (w : Site m → t.Sample) c => ((w c).1, (w c).2.2))
      (Measure.pi fun _ : Site m => t.lateLaw s)
      (Measure.pi fun _ : Site m => (t.lateLaw s).map fun w => (w.1, w.2.2)) :=
    measurePreserving_pi _ _ fun _ => ⟨hg, rfl⟩
  have m4 : MeasurePreserving (fun (ω : Site m → t.Sample × (ℝ × ℝ)) c =>
      t.complete ((ω c).1, (ω c).2.2)) P
      (Measure.pi fun _ : Site m => (t.lateLaw s).map fun w => (w.1, w.2.2)) :=
    measurePreserving_pi _ _ fun _ =>
      MeasurePreserving.comp ⟨early_meas_complete h, t.complete_law h hνp hνR⟩
        ((MeasurePreserving.id _).prod ⟨measurable_snd, hκ2⟩)
  -- the two integrals
  have hst : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ] {g : β → γ}, Measurable g →
      Measurable fun (z : Site m → β) c => g (z c) := fun hg =>
    Measurable.of_eval fun c => hg.comp (measurable_pi_apply c)
  have hF1 : Measurable fun z : Site m → t.Sample × ℝ => dataEnergy (early_Scat s
      (fun c => (z c).1.1) (fun c => (z c).1.2.2)
        (early_Move (fun c => (z c).1.1) fun c => (z c).2)) f :=
    early_scat_meas (hst (measurable_fst.comp measurable_fst))
      (hst ((measurable_snd.comp measurable_snd).comp measurable_fst))
      (Measurable.of_eval fun c => Measurable.ite
        (((measurable_fst.comp measurable_fst).comp (measurable_pi_apply c))
          (measurableSet_singleton 1))
        (measurable_snd.comp (measurable_pi_apply c)) measurable_const) f
  have hF2 : Measurable fun u : Site m → Fin 3 × TileField (b * q) => dataEnergy (early_Scat s
      (fun c => (u c).1) (fun c => (u c).2) 0) f :=
    early_scat_meas (hst measurable_fst) (hst measurable_snd) measurable_const f
  have i1 : early_Mean (n := n) χ s A τ t ν f Finset.univ ∅ =
      ∫ ω, dataEnergy (early_Scat s (fun c => (ω c).1.1) (fun c => (ω c).1.2.2)
        (early_Move (fun c => (ω c).1.1) fun c => (ω c).2.1)) f ∂P := by
    rw [early_mean_eq]
    simp only [(early_completed _).1]
    exact (early_mp_integral m1 hF1).symm.trans (early_mp_integral m2 hF1)
  have i2 : ∫ w, dataEnergy (early_Scat s (fun c => (w c).1) (fun c => (w c).2.2) 0) f
      ∂(Measure.pi fun _ : Site m => t.lateLaw s) =
      ∫ ω, dataEnergy (early_Scat s (fun c => (t.complete ((ω c).1, (ω c).2.2)).1)
        (fun c => (t.complete ((ω c).1, (ω c).2.2)).2) 0) f ∂P :=
    (early_mp_integral m3 hF2).symm.trans (early_mp_integral m4 hF2)
  -- the exceptional sets
  set S1 : Site m → Set (Site m → t.Sample × (ℝ × ℝ)) := fun c =>
    {ω | (ω c).2.1 ≠ (ω c).2.2} with hS1
  set S2 : Site m → Set (Site m → t.Sample × (ℝ × ℝ)) := fun c =>
    {ω | s.IsFine ∧ (ω c).1.1 = 1 ∧ ¬ t.ExteriorOK s (ω c).1.2.1 (ω c).1.2.2} with hS2
  set E : Set (Site m → Fin 3 × TileField (b * q)) := {u | L₁ < ‖scatResolvent
    (torusHam (b * m * q) (gluePot b q m s.M (fun c => (u c).2) + atCentres b q m 0))
      (atCentres b q m (early_Late s fun c => (u c).1)) s.E 0‖} with hE
  set S3 : Set (Site m → t.Sample × (ℝ × ℝ)) :=
    (fun ω c => t.complete ((ω c).1, (ω c).2.2)) ⁻¹' E with hS3
  have b1 : ∀ c, P.real (S1 c) ≤ Q.real {y | s.R < |y|} := fun c => by
    rw [← hκ3]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (early_preimage_le
      ((measurePreserving_snd (μ := t.law s ν) (ν := κ)).comp
        (measurePreserving_eval (fun _ : Site m => (t.law s ν).prod κ) c)) {z : ℝ × ℝ | z.1 ≠ z.2})
  have b2 : ∀ c, P.real (S2 c) ≤ e := fun c => by
    by_cases hf : s.IsFine
    · have h1 := (early_preimage_le ((measurePreserving_fst (μ := t.law s ν) (ν := κ)).comp
          (measurePreserving_eval (fun _ : Site m => (t.law s ν).prod κ) c))
            {w : t.Sample | w.1 = 1 ∧ ¬ t.ExteriorOK s w.2.1 w.2.2}).trans (early_chart_bad h hl hf)
      refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (le_trans (measure_mono ?_) h1)
      exact fun ω hω => hω.2
    · have h1 : S2 c = ∅ := by
        ext ω
        simp [hS2, hf]
      rw [h1, measureReal_empty]
      exact (Real.exp_pos _).le
  have b3 : P.real S3 ≤ ρ := by
    have hEm : MeasurableSet E := by
      refine measurableSet_lt measurable_const (early_norm_meas fun u v => ?_)
      simp only [scatResolvent_eq]
      exact early_meas_inv _ (early_pen_meas (y := fun _ => 0) (hst measurable_fst)
        (hst measurable_snd) measurable_const) u v
    have h1 : P S3 = _ := m4.measure_preimage hEm.nullMeasurableSet
    have h2 := m3.measure_preimage hEm.nullMeasurableSet
    have h3 : (fun (w : Site m → t.Sample) c => ((w c).1, (w c).2.2)) ⁻¹' E = {w | L₁ <
        ‖scatResolvent (lateHam s t m w).1 (lateHam s t m w).2 s.E 0‖} :=
      Set.ext fun w => early_late_set L₁ w
    rw [h3] at h2
    refine le_trans (le_of_eq ?_) hρ
    exact congrArg ENNReal.toReal (h1.trans h2.symm)
  -- the pencil of the completed state is invertible
  have hunit : ∀ᵐ ω ∂P, IsUnit (early_Pen s (fun c => (ω c).1.2.2)
      (early_Move (fun c => (ω c).1.1) fun c => (ω c).2.1)
        (early_Late s fun c => (ω c).1.1)).det := by
    have hset : MeasurableSet {z : Site m → t.Sample × ℝ | IsUnit (early_Pen s
        (fun c => (z c).1.2.2) (early_Move (fun c => (z c).1.1) fun c => (z c).2)
          (early_Late s fun c => (z c).1.1)).det} := by
      have h1 := early_meas_det _ (early_pen_meas (s := s) (b := b) (q := q) (m := m)
        (hst ((measurable_fst.comp measurable_fst : Measurable fun z : t.Sample × ℝ => z.1.1)))
        (hst ((measurable_snd.comp measurable_snd).comp measurable_fst :
          Measurable fun z : t.Sample × ℝ => z.1.2.2))
        (y := fun z : Site m → t.Sample × ℝ => early_Move (fun c => (z c).1.1) fun c => (z c).2)
        (Measurable.of_eval fun c => Measurable.ite
          (((measurable_fst.comp measurable_fst).comp (measurable_pi_apply c))
            (measurableSet_singleton 1))
          (measurable_snd.comp (measurable_pi_apply c)) measurable_const))
      simp only [isUnit_iff_ne_zero]
      exact h1 (measurableSet_singleton 0).compl
    have h1 := masked_arg_ae (m := m) (n := n) (A := A) (τ := τ) hχ h hl 0 0 Finset.univ ∅
    simp only [(early_completed _).2] at h1
    have h2 := (ae_map_iff m1.aemeasurable hset).2 h1
    rw [m1.map_eq, ← m2.map_eq] at h2
    exact (ae_map_iff m2.aemeasurable hset).1 h2
  have hrange : ∀ᵐ ω ∂P, ∀ c, |(ω c).2.2| ≤ s.R := by
    rw [ae_all_iff]
    intro c
    have h1 : MeasurePreserving (fun ω : Site m → t.Sample × (ℝ × ℝ) => (ω c).2.2) P ν :=
      (MeasurePreserving.comp ⟨measurable_snd, hκ2⟩
        (measurePreserving_snd (μ := t.law s ν) (ν := κ))).comp
          (measurePreserving_eval (fun _ : Site m => (t.law s ν).prod κ) c)
    exact h1.quasiMeasurePreserving.ae hνR
  rw [i1, i2]
  refine (early_mean_le (P := P) inferInstance (hF2.comp m4.measurable)
    (hF1.comp m2.measurable) (K := (m : ℝ) ^ 2)
    (c := 8 * (m : ℝ) ^ 4 * (L₁ ^ 2 * e))
    (fun ω => early_scat_mem h.late_nonneg.2 hσ1 hf _ _ _)
    (fun ω => early_scat_mem h.late_nonneg.2 hσ1 hf _ _ _) (by positivity)
    ((⋃ c, S1 c) ∪ (⋃ c, S2 c) ∪ S3) ?_).trans ?_
  · filter_upwards [hunit, hrange] with ω h1 h2 h3
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    have h7 : (fun c => (ω c).2.1) = fun c => (ω c).2.2 := by
      funext c
      by_contra hne
      exact h4 c hne
    simp only [Function.comp_apply]
    rw [h7] at h1 ⊢
    refine early_point h hσ1 hL hf (fun c => (ω c).1) (fun c => (ω c).2.2) h2
      (fun hfine c hc => ?_) (not_lt.1 h6) h1
    by_contra hne
    exact h5 c ⟨hfine, hc, hne⟩
  · have u1 : P.real (⋃ c, S1 c) ≤ (m : ℝ) ^ 2 * Q.real {y | s.R < |y|} := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun c _ => b1 c).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, early_site_card]
    have u2 : P.real (⋃ c, S2 c) ≤ (m : ℝ) ^ 2 * e := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun c _ => b2 c).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, early_site_card]
    have u3 : P.real ((⋃ c, S1 c) ∪ (⋃ c, S2 c) ∪ S3) ≤
        (m : ℝ) ^ 2 * Q.real {y | s.R < |y|} + (m : ℝ) ^ 2 * e + ρ :=
      (measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le _ _).trans (add_le_add u1 u2)) b3)
    exact add_le_add_right (mul_le_mul_of_nonneg_left u3 (by positivity)) _

end Change

/-! ### The removal of one alternative -/

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- (64.3) [disp:recursion:3] with explicit errors, at every number `n ≥ 1` of pieces: `F_c` is
defined by the total shift of the same `n` pieces restricted to `[-R, R]`, and `ρ` bounds the
probability that the inverse of the law with the second alternative alone exceeds `L₁`. -/
theorem early_removal {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) : ∃ C : ℝ, 0 < C ∧
    ∀ (b q m n : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (t : Tile b q)
      (A τ ξ ε θ δ r L₁ ρ : ℝ), t.IsTileLaw s → s.σ' ≤ 1 → 4 * s.p ≤ A → 4 * A ≤ s.R → 0 < τ →
      τ ≤ 1 → 1 ≤ n → 0 ≤ ε → 0 ≤ δ → 0 ≤ r → 1 ≤ L₁ →
      2 * L₁ * Real.exp (-(s.a₀ * s.v)) ≤ 1 → 0 < ξ →
      LocalIncident χ s A τ ξ ε θ δ t n →
      (Measure.pi fun _ : Site m => t.lateLaw s).real {w | L₁ <
        ‖scatResolvent (lateHam s t m w).1 (lateHam s t m w).2 s.E 0‖} ≤ ρ →
      let N : ℝ := (b * m : ℕ)
      let ν := cutShift χ A s.p τ n s.R
      lateEnergy s t m ≤
        Real.exp (4 * ε * r) * (mixEnergy χ s A τ t ν m n 0 + 4 * r * N ^ 4 * δ) +
          C * N ^ 4 * (s.p / A * (Real.exp (-r) + τ) +
            (totalShift χ A s.p τ n).real {y | s.R < |y|} + ρ +
            L₁ ^ 2 * Real.exp (-(s.a₀ * s.v))) := by
  refine ⟨3, by norm_num, ?_⟩
  intro b q m n _ _ _ s t A τ ξ ε θ δ r L₁ ρ h hσ1 hpA hAR hτ hτ1 hn hε hδ hr hL1 hL hξ hinc hρ N ν
  have hA : 0 < A := by linarith [h.p_pos]
  have hcs := cutShift_isCentralShift hχ h.p_pos hpA hτ hτ1 hn hAR
  have hl : IsProbabilityMeasure (t.law s ν) := t.law_isProbability h hcs.prob hcs.support
  have h1 := early_pass (m := m) hχ h hl hA hτ hτ1 hn hε hδ hξ hinc hr
  have h2 : lateEnergy s t m ≤ ∑ i : Fin 4,
      (early_Mean (n := n) χ s A τ t ν (early_Coord (b * m * q) i) Finset.univ ∅ +
        8 * (m : ℝ) ^ 4 * (L₁ ^ 2 * Real.exp (-(s.a₀ * s.v))) +
          (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (totalShift χ A s.p τ n).real {y | s.R < |y|} +
            (m : ℝ) ^ 2 * Real.exp (-(s.a₀ * s.v)) + ρ)) := by
    rw [early_late_eq h hσ1]
    exact Finset.sum_le_sum fun i _ =>
      early_change hχ h hσ1 hpA hAR hτ hτ1 hn hL1 hL hρ (early_coord_diff i)
  have hN : 16 * (m : ℝ) ^ 4 ≤ N ^ 4 := early_side_four h
  have hρ0 : 0 ≤ ρ := measureReal_nonneg.trans hρ
  set T := (totalShift χ A s.p τ n).real {y | s.R < |y|} with hT
  have hT0 : 0 ≤ T := measureReal_nonneg
  set e := Real.exp (-(s.a₀ * s.v)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hLe : e ≤ L₁ ^ 2 * e := by
    have : 1 ≤ L₁ ^ 2 := one_le_pow₀ hL1
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_neZero m
  have hm2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
  have hm4 : 0 ≤ (m : ℝ) ^ 4 := by positivity
  have hpt : 0 ≤ s.p / A * (Real.exp (-r) + τ) := by
    have := h.p_pos
    have := Real.exp_pos (-r)
    positivity
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h2
  have k1 : (m : ℝ) ^ 2 * ρ ≤ (m : ℝ) ^ 4 * ρ := mul_le_mul_of_nonneg_right hm2 hρ0
  have k2 : (m : ℝ) ^ 4 * e ≤ (m : ℝ) ^ 4 * (L₁ ^ 2 * e) := mul_le_mul_of_nonneg_left hLe hm4
  have k3 := mul_le_mul_of_nonneg_right hN hT0
  have k4 := mul_le_mul_of_nonneg_right hN hρ0
  have k5 := mul_le_mul_of_nonneg_right hN (he0.le.trans hLe)
  have k6 : 0 ≤ N ^ 4 * (s.p / A * (Real.exp (-r) + τ)) := by positivity
  have k7 : 0 ≤ (m : ℝ) ^ 4 * T := by positivity
  have k8 : 0 ≤ (m : ℝ) ^ 4 * ρ := by positivity
  have k9 : 0 ≤ (m : ℝ) ^ 4 * (L₁ ^ 2 * e) := by positivity
  have hexp : (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * T + (m : ℝ) ^ 2 * e + ρ) =
      (m : ℝ) ^ 4 * T + (m : ℝ) ^ 4 * e + (m : ℝ) ^ 2 * ρ := by ring
  rw [hexp] at h2
  push_cast at h2
  linarith

end AndersonEdge
