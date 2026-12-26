module

public import AndersonEdge.Chart.Form
public import AndersonEdge.Incident.Scalar
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The ideal pencil with literal pins

The two relations (47.4) [eq:P54], the bounds (47.5) [eq:P55], and the inverse of a dissipative
matrix with a Gaussian diagonal, §47.2 [sub:incident-2].
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Grid
open scoped ENNReal ComplexOrder

noncomputable section

namespace AndersonEdge.Incident

open Chart

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### The relations (47.4) [eq:P54] and the bounds (47.5) [eq:P55] -/

omit [DecidableEq ι] in
/-- The inverse with the shifts at the pins is symmetric. -/
private theorem ideal_pinG_symm {A : Matrix V V ℂ} (hA : Aᵀ = A) (pos : ι → V) (δ : ℝ)
    (θ : ι → ℝ) (u v : V) : pinG A pos δ θ u v = pinG A pos δ θ v u := by
  have h : (pinG A pos δ θ)ᵀ = pinG A pos δ θ := by
    rw [pinG, Matrix.transpose_nonsing_inv, pinned, Matrix.transpose_add, hA,
      Matrix.diagonal_transpose]
  exact congrFun (congrFun h v) u

/-- (47.4) [eq:P54]: a column relation `A w = J c + e + δ z₀ e_o`, `w(o) = 1`, for the matrix before
the pin shifts gives two relations for the response with the shifts, where
`R_j = c_j/δ + θ_j w(j)`. -/
theorem pin_relations {A : Matrix V V ℂ} (hA : Aᵀ = A) {pos : ι → V}
    (hpos : Function.Injective pos) {o : V} {δ : ℝ} (hδ : 0 < δ) {w e : V → ℂ} {c : ι → ℂ} {z₀ : ℂ}
    (hw : w o = 1) (hrel : ∀ v, (A *ᵥ w) v =
      (∑ j, if pos j = v then c j else 0) + e v + if v = o then (δ : ℂ) * z₀ else 0)
    {θ : ι → ℝ} (hu : IsUnit (pinned A pos δ θ).det) :
    let R : ι → ℂ := fun j => c j / δ + θ j * w (pos j)
    (∀ i, (∑ j, pinY A pos δ θ i j * R j) + z₀ * pinU A pos o δ θ i =
        w (pos i) - (pinG A pos δ θ *ᵥ e) (pos i)) ∧
      (∑ j, R j * pinU A pos o δ θ j) + z₀ * pinResp A pos o δ θ =
        1 - (pinG A pos δ θ *ᵥ e) o := by
  intro R
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hPw : pinned A pos δ θ *ᵥ w = (fun v => ∑ j, if pos j = v then (δ : ℂ) * R j else 0) + e +
      Pi.single o ((δ : ℂ) * z₀) := by
    funext v
    have h1 : (∑ j, if pos j = v then (δ : ℂ) * R j else 0) = (∑ j, if pos j = v then c j else 0) +
        (∑ j, if pos j = v then ((δ * θ j : ℝ) : ℂ) else 0) * w v := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · subst h
        simp only [R]
        push_cast
        field_simp
      · simp
    rw [pinned, Matrix.add_mulVec, Pi.add_apply, hrel v, Matrix.mulVec_diagonal, Pi.add_apply,
      Pi.add_apply, h1, Pi.single_apply]
    ring
  have hGw : ∀ u, w u = (∑ j, pinG A pos δ θ u (pos j) * ((δ : ℂ) * R j)) +
      (pinG A pos δ θ *ᵥ e) u + pinG A pos δ θ u o * ((δ : ℂ) * z₀) := by
    intro u
    have h1 : pinG A pos δ θ *ᵥ (pinned A pos δ θ *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, pinG, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    have h2 : (pinG A pos δ θ *ᵥ fun v => ∑ j, if pos j = v then (δ : ℂ) * R j else 0) u =
        ∑ j, pinG A pos δ θ u (pos j) * ((δ : ℂ) * R j) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp
    have h3 : (pinG A pos δ θ *ᵥ Pi.single o ((δ : ℂ) * z₀)) u =
        pinG A pos δ θ u o * ((δ : ℂ) * z₀) := by
      rw [Matrix.mulVec, dotProduct_single]
    conv_lhs => rw [← h1]
    rw [hPw, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, h2, h3]
  refine ⟨fun i => ?_, ?_⟩
  · have h1 : ∑ j, pinY A pos δ θ i j * R j =
        ∑ j, pinG A pos δ θ (pos i) (pos j) * ((δ : ℂ) * R j) :=
      Finset.sum_congr rfl fun j _ => by rw [pinY, Matrix.of_apply]; ring
    rw [h1, hGw (pos i), pinU]
    ring
  · have h1 : ∑ j, R j * pinU A pos o δ θ j =
        ∑ j, pinG A pos δ θ o (pos j) * ((δ : ℂ) * R j) :=
      Finset.sum_congr rfl fun j _ => by rw [pinU, ideal_pinG_symm hA pos δ θ (pos j) o]; ring
    rw [h1, pinResp]
    linear_combination hw - hGw o

/-- (47.5) [eq:P55] from (47.4) [eq:P54]: with `‖c‖₁ ≤ δ`, `|w| ≤ H`, `|z₀| ≤ 2` and `|G e| ≤ 1/4`
at the pins and at the centre, the data hold with `H₁ = 2 + H + n H` and every `q₀ ≤ 1/8`. -/
theorem pinData_of_relations {A : Matrix V V ℂ} (hA : Aᵀ = A) {pos : ι → V}
    (hpos : Function.Injective pos) {o : V} {δ H q₀ : ℝ} (hδ : 0 < δ) (hq : q₀ ≤ 1 / 8)
    {w e : V → ℂ} {c : ι → ℂ} {z₀ : ℂ} (hw : w o = 1) (hrel : ∀ v, (A *ᵥ w) v =
      (∑ j, if pos j = v then c j else 0) + e v + if v = o then (δ : ℂ) * z₀ else 0)
    (hc : ∑ j, ‖c j‖ ≤ δ) (hH0 : 0 ≤ H) (hH : ∀ j, ‖w (pos j)‖ ≤ H) (hz : ‖z₀‖ ≤ 2) {θ : ι → ℝ}
    (hθ : ∀ j, |θ j| ≤ 1) (hu : IsUnit (pinned A pos δ θ).det)
    (he : ‖(pinG A pos δ θ *ᵥ e) o‖ ≤ 1 / 4 ∧ ∀ j, ‖(pinG A pos δ θ *ᵥ e) (pos j)‖ ≤ 1 / 4) :
    PinData A pos o δ (2 + H + Fintype.card ι * H) q₀ z₀ (fun j => c j / δ + θ j * w (pos j)) θ :=
  by
  obtain ⟨h1, h2⟩ := pin_relations hA hpos hδ hw hrel hu
  have hnH : 0 ≤ (Fintype.card ι : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) hH0
  refine ⟨?_, by linarith, fun i => ?_, fun hg => ?_⟩
  · calc ∑ j, ‖c j / δ + θ j * w (pos j)‖ ≤ ∑ j, (‖c j‖ / δ + H) := by
          refine Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le]
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul (hθ j) (hH j) (norm_nonneg _) zero_le_one).trans_eq (one_mul H)
      _ = (∑ j, ‖c j‖) / δ + Fintype.card ι * H := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ ≤ 1 + Fintype.card ι * H := by
          gcongr
          exact (div_le_one hδ).2 hc
      _ ≤ _ := by linarith
  · rw [h1 i]
    refine (norm_sub_le _ _).trans ?_
    linarith [hH i, he.2 i]
  · have h3 : ∑ j, (c j / δ + θ j * w (pos j)) * pinU A pos o δ θ j =
        1 - ((pinG A pos δ θ *ᵥ e) o + z₀ * pinResp A pos o δ θ) := by
      linear_combination h2
    have h4 : ‖z₀ * pinResp A pos o δ θ‖ ≤ 1 / 4 := by
      rw [norm_mul]
      exact (mul_le_mul hz (hg.trans hq) (norm_nonneg _) zero_le_two).trans_eq (by norm_num)
    have h5 := norm_sub_norm_le (1 : ℂ) ((pinG A pos δ θ *ᵥ e) o + z₀ * pinResp A pos o δ θ)
    have h6 := norm_add_le ((pinG A pos δ θ *ᵥ e) o) (z₀ * pinResp A pos o δ θ)
    rw [norm_one] at h5
    rw [h3]
    linarith [he.1]

/-! ### The inverse of a dissipative matrix, §47.2 [sub:incident-2] -/

omit [DecidableEq V] in
/-- The norm `vlen` is the Euclidean norm. -/
private theorem ideal_vlen (u : V → ℂ) : vlen u = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ V)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

omit [DecidableEq V] in
/-- The square of the norm `vlen` is the sum of the squared moduli. -/
private theorem ideal_vlen_sq (u : V → ℂ) : vlen u ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq V] in
/-- The quadratic form of the identity. -/
private theorem ideal_star_dot (f : V → ℂ) : star f ⬝ᵥ f = ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- A matrix fails to have an inverse of norm at most `1/v` exactly when some vector is moved by
less than `v` times its length. -/
private theorem ideal_bad_iff (C : Matrix V V ℂ) {v : ℝ} (hv : 0 < v) :
    ¬ (IsUnit C.det ∧ OpLe C⁻¹ v⁻¹) ↔ ∃ f : V → ℂ, vlen (C *ᵥ f) < v * vlen f := by
  constructor
  · intro h
    by_cases hu : IsUnit C.det
    · have h1 : ¬ OpLe C⁻¹ v⁻¹ := fun h2 => h ⟨hu, h2⟩
      simp only [OpLe, not_forall, not_le] at h1
      obtain ⟨u, hu'⟩ := h1
      refine ⟨C⁻¹ *ᵥ u, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
      exact (inv_mul_lt_iff₀ hv).1 hu'
    · have h0 : C.det = 0 := by simpa [isUnit_iff_ne_zero] using hu
      obtain ⟨f, hf, hCf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      refine ⟨f, ?_⟩
      have h1 : 0 < vlen f := by
        rw [ideal_vlen]
        exact norm_pos_iff.2 (by simpa using hf)
      have h2 : vlen (0 : V → ℂ) = 0 := by simp [vlen]
      rw [hCf, h2]
      exact mul_pos hv h1
  · rintro ⟨f, hf⟩ ⟨hu, h⟩
    have h1 := h (C *ᵥ f)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h1
    exact absurd hf (not_lt.2 ((le_inv_mul_iff₀ hv).1 h1))

omit [DecidableEq V] in
/-- A dissipative matrix has a quadratic form with nonpositive imaginary part. -/
private theorem ideal_im_le {B : Matrix V V ℂ}
    (hB : ((2 * Complex.I)⁻¹ • (Bᴴ - B)).PosSemidef) (f : V → ℂ) :
    (star f ⬝ᵥ (B *ᵥ f)).im ≤ 0 := by
  have h := hB.dotProduct_mulVec_nonneg f
  have hH : star f ⬝ᵥ (Bᴴ *ᵥ f) = star (star f ⬝ᵥ (B *ᵥ f)) := by
    rw [Matrix.star_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec]
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, hH, smul_eq_mul] at h
  generalize star f ⬝ᵥ (B *ᵥ f) = z at h ⊢
  have e : (2 * Complex.I)⁻¹ * (star z - z) = ((-z.im : ℝ) : ℂ) := by
    have h1 : star z - z = (2 * Complex.I) * ((-z.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
      ring
    rw [h1, inv_mul_cancel_left₀ (by simp)]
  rw [e, Complex.zero_le_real] at h
  linarith

/-- The imaginary part of the quadratic form of `B + x - i v`. -/
private theorem ideal_form {B : Matrix V V ℂ}
    (hB : ((2 * Complex.I)⁻¹ • (Bᴴ - B)).PosSemidef) (x v : ℝ) (f : V → ℂ) :
    (star f ⬝ᵥ ((B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ)) *ᵥ f)).im ≤
      -(v * ∑ i, ‖f i‖ ^ 2) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    ideal_star_dot, smul_eq_mul, Complex.add_im, Complex.im_mul_ofReal]
  have h := ideal_im_le hB f
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_sub]
  linarith

/-- The matrix `B + x - i v` is invertible. -/
private theorem ideal_isUnit {B : Matrix V V ℂ}
    (hB : ((2 * Complex.I)⁻¹ • (Bᴴ - B)).PosSemidef) (x : ℝ) {v : ℝ} (hv : 0 < v) :
    IsUnit (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨f, hf, hTf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := ideal_form hB x v f
  rw [hTf, dotProduct_zero, Complex.zero_im] at h1
  have h2 : ∑ i, ‖f i‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hv
  refine hf (funext fun i => ?_)
  have h3 := (Finset.single_le_sum (f := fun i => ‖f i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h2
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h3 (sq_nonneg _)))

/-- `v ‖R‖²_HS ≤ Tr Im R` for `R = (B + x - i v)⁻¹`, §47.2. -/
private theorem ideal_hs {B : Matrix V V ℂ}
    (hB : ((2 * Complex.I)⁻¹ • (Bᴴ - B)).PosSemidef) (x : ℝ) {v : ℝ} (hv : 0 < v) :
    v * ∑ k, ∑ j, ‖(B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ))⁻¹ j k‖ ^ 2 ≤
      (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ))⁻¹.trace.im := by
  have hu := ideal_isUnit hB x hv
  rw [Finset.mul_sum, Matrix.trace, Complex.im_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := ideal_form hB x v
    (fun j => (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ))⁻¹ j k)
  have h2 : (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ)) *ᵥ
      (fun j => (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ))⁻¹ j k) =
      Pi.single k 1 := by
    funext i
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hu) i) k
    rw [Matrix.mul_apply] at h
    rw [Matrix.mulVec, dotProduct, h, Matrix.one_apply, Pi.single_apply]
  rw [h2, dotProduct_single, mul_one, Pi.star_apply, Complex.star_def, Complex.conj_im] at h1
  rw [Matrix.diag_apply]
  linarith

/-- A vector moved by less than `v` times its length forces `Tr Im (B + x - i v)⁻¹ ≥ 1/(4 v)`,
§47.2. -/
private theorem ideal_bad_trace {B : Matrix V V ℂ}
    (hB : ((2 * Complex.I)⁻¹ • (Bᴴ - B)).PosSemidef) (x : ℝ) {v : ℝ} (hv : 0 < v) (f : V → ℂ)
    (hf : vlen ((B + (x : ℂ) • (1 : Matrix V V ℂ)) *ᵥ f) < v * vlen f) :
    1 / (4 * v) ≤ (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ))⁻¹.trace.im := by
  have hu := ideal_isUnit hB x hv
  have hs := ideal_hs hB x hv
  have hw0 : (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ)) *ᵥ f =
      (B + (x : ℂ) • (1 : Matrix V V ℂ)) *ᵥ f - ((v : ℂ) * Complex.I) • f := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, sub_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, add_sub_assoc]
  have hfw : f = (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ))⁻¹ *ᵥ
      ((B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ)) *ᵥ f) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have hw : vlen ((B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ)) *ᵥ f) <
      2 * v * vlen f := by
    have h1 : vlen (((v : ℂ) * Complex.I) • f) = v * vlen f := by
      rw [ideal_vlen, ideal_vlen, WithLp.toLp_smul, norm_smul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hv.le]
    have h2 : vlen ((B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ)) *ᵥ f) ≤
        vlen ((B + (x : ℂ) • (1 : Matrix V V ℂ)) *ᵥ f) + vlen (((v : ℂ) * Complex.I) • f) := by
      rw [hw0, ideal_vlen, WithLp.toLp_sub, ideal_vlen, ideal_vlen]
      exact norm_sub_le _ _
    linarith
  generalize (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ)) *ᵥ f = u at hfw hw
  generalize (B + ((x : ℂ) - v * Complex.I) • (1 : Matrix V V ℂ))⁻¹ = R at hfw hs ⊢
  have hf0 : 0 < vlen f := by
    have h1 : 0 ≤ vlen u := Real.sqrt_nonneg _
    exact pos_of_mul_pos_right (h1.trans_lt hw) (by positivity)
  have hCS : vlen f ^ 2 ≤ (∑ k, ∑ j, ‖R j k‖ ^ 2) * vlen u ^ 2 := by
    rw [ideal_vlen_sq, ideal_vlen_sq, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : ‖f j‖ ≤ ∑ k, ‖R j k‖ * ‖u k‖ := by
      rw [show f j = (R *ᵥ u) j by rw [← hfw]]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h4 : 1 ≤ (∑ k, ∑ j, ‖R j k‖ ^ 2) * (4 * v ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hf0 2)
    have h5 : vlen u ^ 2 ≤ (2 * v * vlen f) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw.le 2
    have h6 := mul_le_mul_of_nonneg_left h5
      (show 0 ≤ ∑ k, ∑ j, ‖R j k‖ ^ 2 by positivity)
    rw [mul_one]
    exact (hCS.trans h6).trans_eq (by ring)
  refine le_trans ?_ hs
  rw [div_le_iff₀ (by positivity)]
  exact h4.trans_eq (by ring)

/-- The trace of a resolvent is the sum over the roots of the characteristic polynomial. -/
private theorem ideal_trace (M : Matrix V V ℂ) (z : ℂ) (h : (z • (1 : Matrix V V ℂ) + M).det ≠ 0) :
    (z • (1 : Matrix V V ℂ) + M)⁻¹.trace = ((-M).charpoly.roots.map fun μ => 1 / (z - μ)).sum := by
  have hp : ∀ r : ℂ, (-M).charpoly.eval r = (r • (1 : Matrix V V ℂ) + M).det := fun r => by
    rw [Matrix.eval_charpoly, sub_neg_eq_add, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  have hu : IsUnit (z • (1 : Matrix V V ℂ) + M).det := isUnit_iff_ne_zero.2 h
  have hcomp : (-M).charpoly.comp (Polynomial.X + Polynomial.C z) =
      Polynomial.C (z • (1 : Matrix V V ℂ) + M).det *
        (1 + (Polynomial.X : Polynomial ℂ) •
          (z • (1 : Matrix V V ℂ) + M)⁻¹.map Polynomial.C).det := by
    refine Polynomial.funext fun r => ?_
    have e : (Polynomial.evalRingHom r).mapMatrix (1 + (Polynomial.X : Polynomial ℂ) •
        (z • (1 : Matrix V V ℂ) + M)⁻¹.map Polynomial.C) =
        1 + r • (z • (1 : Matrix V V ℂ) + M)⁻¹ := by
      ext i j
      simp [Matrix.one_apply, apply_ite, mul_comm r]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C, hp, ← Polynomial.coe_evalRingHom, RingHom.map_det, e,
      ← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_nonsing_inv _ hu, add_smul]
    congr 1
    abel
  have hd := congrArg (fun q : Polynomial ℂ => q.derivative.eval 0) hcomp
  simp only [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, zero_add, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Matrix.derivative_det_one_add_X_smul] at hd
  have hz : (-M).charpoly.eval z ≠ 0 := by
    rw [hp]
    exact h
  have hsum := Polynomial.Splits.eval_derivative_div_eval_of_ne_zero
    (IsAlgClosed.splits (-M).charpoly) hz
  rw [hd, hp, mul_div_cancel_left₀ _ h] at hsum
  exact hsum

/-- The roots of the characteristic polynomial of `-B` lie in the upper half plane. -/
private theorem ideal_root_im {B : Matrix V V ℂ}
    (hB : ((2 * Complex.I)⁻¹ • (Bᴴ - B)).PosSemidef) {μ : ℂ} (hμ : μ ∈ (-B).charpoly.roots) :
    0 ≤ μ.im := by
  have h0 := (Polynomial.isRoot_of_mem_roots hμ).eq_zero
  rw [Matrix.eval_charpoly, sub_neg_eq_add] at h0
  obtain ⟨f, hf, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, add_comm] at h
  have h1 := ideal_im_le hB f
  rw [eq_neg_of_add_eq_zero_left h, dotProduct_neg, dotProduct_smul, ideal_star_dot, smul_eq_mul,
    Complex.neg_im, Complex.im_mul_ofReal] at h1
  have h2 : 0 < ∑ i, ‖f i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩
  exact nonneg_of_mul_nonneg_left (by linarith) h2

/-- The integral of the Cauchy kernel over the line is `π`. -/
private theorem ideal_cauchy (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ x : ℝ, ENNReal.ofReal (β / ((x - α) ^ 2 + β ^ 2)) = ENNReal.ofReal Real.pi := by
  have e : (fun x : ℝ => β / ((x - α) ^ 2 + β ^ 2)) =
      fun x => β⁻¹ * (1 + ((x - α) / β) ^ 2)⁻¹ := by
    funext x
    have : (x - α) ^ 2 + β ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < (x - α) ^ 2 + β ^ 2).ne'
    field_simp
    ring
  have hi : Integrable fun x : ℝ => (1 + ((x - α) / β) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_div hβ.ne').comp_sub_right α
  have hi' : Integrable fun x : ℝ => β / ((x - α) ^ 2 + β ^ 2) := by
    rw [e]
    exact hi.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall fun x => by positivity), e, integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ => (1 + (y / β) ^ 2)⁻¹) α,
    Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) β, integral_univ_inv_one_add_sq,
    abs_of_pos hβ, smul_eq_mul, inv_mul_cancel_left₀ hβ.ne']

/-- The integral of a finite sum of Cauchy kernels is at most `π` for each of them. -/
private theorem ideal_cauchy_sum {v : ℝ} (s : Multiset ℂ) (hs : ∀ μ ∈ s, 0 < v + μ.im) :
    ∫⁻ x : ℝ, ENNReal.ofReal
        (s.map fun μ => (v + μ.im) / ((x - μ.re) ^ 2 + (v + μ.im) ^ 2)).sum ≤
      s.card * ENNReal.ofReal Real.pi := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have h0 : ∀ x : ℝ, 0 ≤ (s.map fun μ => (v + μ.im) / ((x - μ.re) ^ 2 + (v + μ.im) ^ 2)).sum :=
      fun x => Multiset.sum_nonneg fun y hy => by
        obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hy
        have := hs μ (Multiset.mem_cons_of_mem hμ)
        positivity
    have h1 : ∀ x : ℝ, ENNReal.ofReal ((v + a.im) / ((x - a.re) ^ 2 + (v + a.im) ^ 2) +
        (s.map fun μ => (v + μ.im) / ((x - μ.re) ^ 2 + (v + μ.im) ^ 2)).sum) =
        ENNReal.ofReal ((v + a.im) / ((x - a.re) ^ 2 + (v + a.im) ^ 2)) + ENNReal.ofReal
          (s.map fun μ => (v + μ.im) / ((x - μ.re) ^ 2 + (v + μ.im) ^ 2)).sum := fun x =>
      ENNReal.ofReal_add (by positivity) (h0 x)
    simp only [Multiset.map_cons, Multiset.sum_cons, h1]
    rw [lintegral_add_left (by fun_prop), ideal_cauchy _ ha, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add (ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)) le_rfl

/-- The real shifts `x` at which a dissipative matrix `B + x` is singular or has an inverse of norm
larger than `1/v` have length at most `4 π v` times the dimension (§47.2). -/
theorem dissipative_shift (B : Matrix V V ℂ)
    (hB : ((2 * Complex.I)⁻¹ • (Bᴴ - B)).PosSemidef) {v : ℝ} (hv : 0 < v) :
    volume {x : ℝ | ¬ (IsUnit (B + (x : ℂ) • (1 : Matrix V V ℂ)).det ∧
      OpLe (B + (x : ℂ) • (1 : Matrix V V ℂ))⁻¹ v⁻¹)} ≤
    ENNReal.ofReal (4 * Real.pi * v * Fintype.card V) := by
  have him : ∀ μ ∈ (-B).charpoly.roots, 0 < v + μ.im := fun μ hμ => by
    linarith [ideal_root_im hB hμ]
  set g : ℝ → ℝ := fun x => ((-B).charpoly.roots.map
    fun μ => (v + μ.im) / ((x - μ.re) ^ 2 + (v + μ.im) ^ 2)).sum with hg
  have hgc : Continuous g := by
    refine continuous_multiset_sum _ fun μ hμ => ?_
    refine continuous_const.div (by fun_prop) fun x => ?_
    have := him μ hμ
    positivity
  have hsub : {x : ℝ | ¬ (IsUnit (B + (x : ℂ) • (1 : Matrix V V ℂ)).det ∧
      OpLe (B + (x : ℂ) • (1 : Matrix V V ℂ))⁻¹ v⁻¹)} ⊆
      {x | ENNReal.ofReal (1 / (4 * v)) ≤ ENNReal.ofReal (g x)} := by
    intro x hx
    obtain ⟨f, hf⟩ := (ideal_bad_iff _ hv).1 hx
    have h1 := ideal_bad_trace hB x hv f hf
    have hu := (ideal_isUnit hB x hv).ne_zero
    rw [add_comm B] at h1 hu
    rw [ideal_trace B _ hu] at h1
    have h2 : (((-B).charpoly.roots.map fun μ => 1 / (((x : ℂ) - v * Complex.I) - μ)).sum).im =
        g x := by
      have h3 := map_multiset_sum Complex.imAddGroupHom
        ((-B).charpoly.roots.map fun μ => 1 / (((x : ℂ) - v * Complex.I) - μ))
      rw [Multiset.map_map] at h3
      refine h3.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun μ _ => ?_))
      change (1 / (((x : ℂ) - v * Complex.I) - μ)).im = _
      rw [one_div, Complex.inv_im, Complex.normSq_apply]
      simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.mul_I_im, Complex.mul_I_re, neg_zero, sub_zero, zero_sub]
      ring
    exact ENNReal.ofReal_le_ofReal (h1.trans_eq h2)
  have h4v : 0 < 1 / (4 * v) := by positivity
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
    hgc.measurable.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.2 h4v).ne'
    ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right (ideal_cauchy_sum _ him) _).trans ?_
  have hcard : (-B).charpoly.roots.card ≤ Fintype.card V :=
    (Polynomial.card_roots' _).trans_eq (Matrix.charpoly_natDegree_eq_dim _)
  have h5 : ((-B).charpoly.roots.card : ℝ≥0∞) * ENNReal.ofReal Real.pi ≤
      ENNReal.ofReal (Fintype.card V * Real.pi) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul_left (by exact_mod_cast hcard) _
  refine (ENNReal.div_le_div_right h5 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos h4v]
  congr 1
  field_simp

/-! ### The Gaussian mean of the coordinates, §47.2 [sub:incident-2] -/

omit [DecidableEq V] in
/-- The standard Gaussian law on `ℝ^V` has the product density. -/
private theorem ideal_gauss_density :
    stdGauss V = volume.withDensity fun x : V → ℝ =>
      ENNReal.ofReal (∏ i, ProbabilityTheory.gaussianPDFReal 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hi : Integrable fun x : V → ℝ => ∏ i, ProbabilityTheory.gaussianPDFReal 0 1 (x i) :=
    Integrable.fintype_prod (μ := fun _ : V => (volume : Measure ℝ))
      fun _ => ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have h0 : ∀ x : V → ℝ, 0 ≤ ∏ i, ProbabilityTheory.gaussianPDFReal 0 1 (x i) := fun x =>
    Finset.prod_nonneg fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (Filter.Eventually.of_forall h0),
    volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ => ProbabilityTheory.gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun t =>
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun i _ =>
    (ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

omit [DecidableEq V] in
/-- A set whose sections along the diagonal direction have length at most `L` has Gaussian measure
at most `L (n / 2π)^(1/2)` in dimension `n`: the mean of the coordinates has a bounded density. -/
private theorem ideal_gauss_line [Nonempty V] {S : Set (V → ℝ)} (hS : MeasurableSet S) {L : ℝ≥0∞}
    (hL : ∀ x : V → ℝ, volume {s : ℝ | (x + fun _ => s) ∈ S} ≤ L) :
    stdGauss V S ≤ L * ENNReal.ofReal (Real.sqrt (Fintype.card V / (2 * Real.pi))) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set ρ : (V → ℝ) → ℝ := fun x => ∏ i, ProbabilityTheory.gaussianPDFReal 0 1 (x i) with hρ
  set τ : NNReal := (Fintype.card V : NNReal)⁻¹ with hτ
  set m : (V → ℝ) → ℝ := fun x => (∑ i, x i) / n with hm
  have hτ0 : τ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hτR : (τ : ℝ) = n⁻¹ := by rw [hτ, NNReal.coe_inv, NNReal.coe_natCast]
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x =>
    Finset.prod_nonneg fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  have hρm : Measurable ρ := Finset.measurable_fun_prod _ fun i _ =>
    (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)
  have hmm : Measurable m := by fun_prop
  have hρe : ∀ x, ρ x = (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card V *
      Real.exp (-(∑ i, x i ^ 2) / 2) := fun x => by
    have h1 : ∀ i, ProbabilityTheory.gaussianPDFReal 0 1 (x i) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x i ^ 2) / 2) := fun i => by
      rw [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero]
    simp only [hρ, h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib]
  have hφe : ∀ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 τ u =
      Real.sqrt (n / (2 * Real.pi)) * Real.exp (-(n * u ^ 2) / 2) := fun u => by
    rw [ProbabilityTheory.gaussianPDFReal, hτR, sub_zero, ← Real.sqrt_inv]
    congr 2
    · rw [mul_inv, inv_inv, ← div_eq_inv_mul]
    · field_simp
  have hkey : ∀ (x : V → ℝ) (s : ℝ), ρ (x + fun _ => s) * ProbabilityTheory.gaussianPDFReal 0 τ
      (m x) ≤ Real.sqrt (n / (2 * Real.pi)) * ρ x := by
    intro x s
    have h1 : ∑ i, x i = n * m x := by
      simp only [hm]
      field_simp
    have h2 : ∑ i, (x + fun _ => s : V → ℝ) i ^ 2 = (∑ i, x i ^ 2) + 2 * s * (n * m x) +
        n * s ^ 2 := by
      have h3 : ∀ i, (x + fun _ => s : V → ℝ) i ^ 2 = x i ^ 2 + 2 * s * x i + s ^ 2 := fun i => by
        rw [Pi.add_apply]
        ring
      simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hndef, h1]
    have h4 : Real.exp (-(∑ i, (x + fun _ => s : V → ℝ) i ^ 2) / 2) *
        Real.exp (-(n * m x ^ 2) / 2) ≤ Real.exp (-(∑ i, x i ^ 2) / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp, h2]
      nlinarith [mul_nonneg hn.le (sq_nonneg (s + m x))]
    rw [hρe, hρe, hφe]
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ Real.sqrt (n / (2 * Real.pi)) *
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card V by positivity)
    refine le_trans (le_of_eq ?_) (h5.trans_eq ?_) <;> ring
  set F : (V → ℝ) → ℝ≥0∞ := S.indicator fun x => ENNReal.ofReal (ρ x) with hF
  set φ : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 τ u) with hφ
  have hFm : Measurable F := hρm.ennreal_ofReal.indicator hS
  have hφm : Measurable φ :=
    (ProbabilityTheory.measurable_gaussianPDFReal 0 τ).ennreal_ofReal
  have hφ1 : ∀ a : ℝ, ∫⁻ s : ℝ, φ (a - s) = 1 := fun a => by
    rw [lintegral_sub_left_eq_self φ a]
    exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one 0 hτ0
  have hρ1 : ∫⁻ x, ENNReal.ofReal (ρ x) = 1 := by
    have : IsProbabilityMeasure (stdGauss V) := by unfold stdGauss; infer_instance
    have h := measure_univ (μ := stdGauss V)
    rwa [ideal_gauss_density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have h1 : stdGauss V S = ∫⁻ x, ∫⁻ s : ℝ, F x * φ (m x - s) := by
    rw [ideal_gauss_density, withDensity_apply _ hS, ← lintegral_indicator hS]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul (F x) (f := fun s => φ (m x - s)) (by fun_prop), hφ1, mul_one]
  have h2 : ∫⁻ x, ∫⁻ s : ℝ, F x * φ (m x - s) =
      ∫⁻ x, ∫⁻ s : ℝ, F (x + fun _ => s) * φ (m x) := by
    have hm1 : Measurable (Function.uncurry fun (x : V → ℝ) (s : ℝ) => F x * φ (m x - s)) :=
      (hFm.comp measurable_fst).mul
        (hφm.comp ((hmm.comp measurable_fst).sub measurable_snd))
    have hm2 : Measurable
        (Function.uncurry fun (x : V → ℝ) (s : ℝ) => F (x + fun _ => s) * φ (m x)) :=
      (hFm.comp (by fun_prop : Measurable fun p : (V → ℝ) × ℝ => p.1 + fun _ : V => p.2)).mul
        (hφm.comp (hmm.comp measurable_fst))
    rw [lintegral_lintegral_swap hm1.aemeasurable, lintegral_lintegral_swap hm2.aemeasurable]
    refine lintegral_congr fun s => ?_
    rw [← lintegral_add_right_eq_self (fun x : V → ℝ => F x * φ (m x - s)) (fun _ => s)]
    refine lintegral_congr fun x => ?_
    have h3 : m (x + fun _ => s) - s = m x := by
      simp only [hm, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hndef]
      field_simp
      ring
    rw [h3]
  have h4 : ∀ x : V → ℝ, ∫⁻ s : ℝ, F (x + fun _ => s) * φ (m x) ≤
      ENNReal.ofReal (Real.sqrt (n / (2 * Real.pi))) * L * ENNReal.ofReal (ρ x) := by
    intro x
    set T : Set ℝ := {s : ℝ | (x + fun _ => s) ∈ S} with hT
    have hTm : MeasurableSet T :=
      (by fun_prop : Measurable fun s : ℝ => x + fun _ : V => s) hS
    have h5 : ∀ s : ℝ, F (x + fun _ => s) * φ (m x) ≤ T.indicator
        (fun _ => ENNReal.ofReal (Real.sqrt (n / (2 * Real.pi)) * ρ x)) s := by
      intro s
      by_cases hs : (x + fun _ => s) ∈ S
      · rw [Set.indicator_of_mem (show s ∈ T from hs), hF, Set.indicator_of_mem hs]
        simp only [hφ]
        rw [← ENNReal.ofReal_mul (hρ0 _)]
        exact ENNReal.ofReal_le_ofReal (hkey x s)
      · rw [hF, Set.indicator_of_notMem hs, zero_mul]
        exact zero_le
    refine (lintegral_mono h5).trans ?_
    rw [lintegral_indicator_const hTm, ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_right_comm]
    exact mul_le_mul_left (mul_le_mul_right (hL x) _) _
  rw [h1, h2]
  refine (lintegral_mono h4).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ hρm.ennreal_ofReal, hρ1, mul_one, mul_comm]

/-- The set of real fields `x` at which `B + diag x / √M` has no inverse of norm at most `1/v` is
open. -/
private theorem ideal_gauss_open (B : Matrix V V ℂ) (M : ℝ) {v : ℝ} (hv : 0 < v) :
    IsOpen {x : V → ℝ | ¬ (IsUnit (B + Matrix.diagonal fun i =>
        ((x i / Real.sqrt M : ℝ) : ℂ)).det ∧
      OpLe (B + Matrix.diagonal fun i => ((x i / Real.sqrt M : ℝ) : ℂ))⁻¹ v⁻¹)} := by
  simp only [ideal_bad_iff _ hv, Set.ofPred_exists]
  refine isOpen_iUnion fun f => isOpen_lt ?_ continuous_const
  have hc : Continuous fun x : V → ℝ =>
      (B + Matrix.diagonal fun i => ((x i / Real.sqrt M : ℝ) : ℂ)) *ᵥ f :=
    Continuous.matrix_mulVec (continuous_const.add (Continuous.matrix_diagonal
      (continuous_pi fun i => by fun_prop))) continuous_const
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
  exact (((continuous_apply i).comp hc).norm).pow 2

/-- The same with an independent Gaussian diagonal of variance `1/M`, from the Gaussian mean of the
coordinates (§47.2). -/
theorem dissipative_gauss [Nonempty V] (B : Matrix V V ℂ)
    (hB : ((2 * Complex.I)⁻¹ • (Bᴴ - B)).PosSemidef) {M v : ℝ} (hM : 0 < M) (hv : 0 < v) :
    stdGauss V {x | ¬ (IsUnit (B + Matrix.diagonal fun i => ((x i / Real.sqrt M : ℝ) : ℂ)).det ∧
      OpLe (B + Matrix.diagonal fun i => ((x i / Real.sqrt M : ℝ) : ℂ))⁻¹ v⁻¹)} ≤
    ENNReal.ofReal (6 * v * Real.sqrt M * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hline : ∀ x : V → ℝ, volume {s : ℝ | (x + fun _ => s) ∈ {y : V → ℝ |
      ¬ (IsUnit (B + Matrix.diagonal fun i => ((y i / Real.sqrt M : ℝ) : ℂ)).det ∧
        OpLe (B + Matrix.diagonal fun i => ((y i / Real.sqrt M : ℝ) : ℂ))⁻¹ v⁻¹)}} ≤
      ENNReal.ofReal (Real.sqrt M) * ENNReal.ofReal (4 * Real.pi * v * Fintype.card V) := by
    intro x
    set B' : Matrix V V ℂ := B + Matrix.diagonal fun i => ((x i / Real.sqrt M : ℝ) : ℂ) with hB'
    have hd : B'ᴴ - B' = Bᴴ - B := by
      have h1 : (Matrix.diagonal fun i => ((x i / Real.sqrt M : ℝ) : ℂ))ᴴ =
          Matrix.diagonal fun i => ((x i / Real.sqrt M : ℝ) : ℂ) := by
        rw [Matrix.diagonal_conjTranspose]
        congr 1
        funext i
        exact Complex.conj_ofReal _
      rw [hB', Matrix.conjTranspose_add, h1]
      abel
    have hsh : ∀ s : ℝ, (B + Matrix.diagonal fun i =>
        (((x + fun _ => s : V → ℝ) i / Real.sqrt M : ℝ) : ℂ)) =
        B' + ((s * (Real.sqrt M)⁻¹ : ℝ) : ℂ) • (1 : Matrix V V ℂ) := fun s => by
      rw [hB', add_assoc, Matrix.smul_one_eq_diagonal, Matrix.diagonal_add]
      congr 2
      funext i
      rw [Pi.add_apply]
      push_cast
      ring
    have hset : {s : ℝ | (x + fun _ => s) ∈ {y : V → ℝ |
        ¬ (IsUnit (B + Matrix.diagonal fun i => ((y i / Real.sqrt M : ℝ) : ℂ)).det ∧
          OpLe (B + Matrix.diagonal fun i => ((y i / Real.sqrt M : ℝ) : ℂ))⁻¹ v⁻¹)}} =
        (fun s => s * (Real.sqrt M)⁻¹) ⁻¹' {t : ℝ |
          ¬ (IsUnit (B' + (t : ℂ) • (1 : Matrix V V ℂ)).det ∧
            OpLe (B' + (t : ℂ) • (1 : Matrix V V ℂ))⁻¹ v⁻¹)} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hsh]
    rw [hset, Real.volume_preimage_mul_right (inv_ne_zero hs.ne'), inv_inv, abs_of_pos hs]
    exact mul_le_mul_right (dissipative_shift B' (hd ▸ hB) hv) _
  refine (ideal_gauss_line (ideal_gauss_open B M hv).measurableSet hline).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h32 : (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) =
      Fintype.card V * Real.sqrt (Fintype.card V) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hπ : 4 * Real.pi ≤ 6 * Real.sqrt (2 * Real.pi) := by
    have h3 : 2 * Real.pi / 3 ≤ Real.sqrt (2 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_le_four, Real.pi_pos])
    linarith
  have hr : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [h32, Real.sqrt_div hn.le, ← mul_div_assoc, div_le_iff₀ hr]
  have h4 := mul_le_mul_of_nonneg_left hπ (show 0 ≤ v * Real.sqrt M * Fintype.card V *
    Real.sqrt (Fintype.card V) by positivity)
  refine le_trans (le_of_eq ?_) (h4.trans_eq ?_) <;> ring

end AndersonEdge.Incident
