module

public import AndersonEdge.Readings.Reconstruct
public import AndersonEdge.Readings.Square
public import AndersonEdge.Screen.Caps

/-!
# From sites to readings

The operator `E - H - i diag(a)` on the torus, and the passage from the pins at sites to the
readings of §49 [sec:readings] for the two arrays of §50 [sec:propagation], §51.2 [sub:screen-2].
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge.Screen

open Pins Readings

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `E - H - i diag(a) = h² (L_h + V) - i diag(a)`. -/
def siteForm (h : ℝ) (V a : Site N → ℝ) : Matrix (Site N) (Site N) ℂ :=
  latForm h V - Complex.I • diagonal fun x => (a x : ℂ)

/-- The source `√a_{x₀} e_{x₀}`. -/
def srcVec (a : Site N → ℝ) (x₀ : Site N) : Site N → ℂ := Pi.single x₀ (Real.sqrt (a x₀) : ℂ)

/-- The real coefficients of the readings for the shifts `t` of `H`: `-t/(1 - c t)`. -/
def hatPin (c t : κ → ℝ) (l : κ) : ℝ := -(t l) / (1 - c l * t l)

/-- The coefficient of the central reading for the strength `σ`: `-iσ/(1 - i c₀ σ)`. -/
def cenCoef (c₀ σ : ℝ) : ℂ := -(Complex.I * σ) / (1 - Complex.I * (c₀ * σ : ℝ))

/-- The second pencil, with the central reading in place of the mark. -/
def cenForm (p : Patch N κ) (a : Site N → ℝ) (c₀ σ : ℝ) : Matrix (Site N) (Site N) ℂ :=
  siteForm p.h p.V (Function.update a 0 0) +
    Matrix.of fun x y => cenCoef c₀ σ * (p.h ^ 4 * p.o x * p.o y : ℝ)

/-! ### The operator and the resolvent -/

omit [Fintype κ] [DecidableEq κ] in
/-- The steps of the torus are symmetric. -/
private lemma adapter_hop_symm (x y : Site N) : hopping N x y = hopping N y x := by
  have h1 : ∀ d : Site N, x = y + d ↔ y = x - d := fun d => by
    rw [eq_sub_iff_add_eq, eq_comm]
  have h2 : ∀ d : Site N, x = y - d ↔ y = x + d := fun d => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [hopping, Matrix.of_apply, h1, h2]
  ring

/-- The steps of the torus are real. -/
private lemma adapter_hop_star (x y : Site N) : star (hopping N x y) = hopping N x y := by
  simp only [hopping, Matrix.of_apply, star_add]
  split_ifs <;> simp

/-- The entries of `h² (L_h + V)`. -/
private lemma adapter_lat_apply (h : ℝ) (V : Site N → ℝ) (x y : Site N) :
    latForm h V x y = -hopping N x y + if x = y then (4 : ℂ) + (h ^ 2 * V x : ℝ) else 0 := by
  simp only [latForm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The entries of `siteForm`. -/
private lemma adapter_site_apply (h : ℝ) (V a : Site N → ℝ) (x y : Site N) :
    siteForm h V a x y = latForm h V x y - if x = y then Complex.I * a x else 0 := by
  simp only [siteForm, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    mul_ite, mul_zero]

private lemma adapter_lat_symm (h : ℝ) (V : Site N → ℝ) (x y : Site N) :
    latForm h V x y = latForm h V y x := by
  rw [adapter_lat_apply, adapter_lat_apply, adapter_hop_symm]
  by_cases hxy : x = y
  · rw [hxy]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

private lemma adapter_site_symm (h : ℝ) (V a : Site N → ℝ) (x y : Site N) :
    siteForm h V a x y = siteForm h V a y x := by
  rw [adapter_site_apply, adapter_site_apply, adapter_lat_symm]
  by_cases hxy : x = y
  · rw [hxy]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

/-- The entries of `H - E - i diag(a)`. -/
private lemma adapter_arg_apply (E : ℝ) (v a : Site N → ℝ) (x y : Site N) :
    Anderson2D.Transmission.scatArg (Anderson2D.Sampling.torusHam N v) a E 0 x y =
      hopping N x y + if x = y then (v x : ℂ) - E - Complex.I * a x else 0 := by
  have hre : ((Anderson2D.hopping N x y).re : ℂ) = hopping N x y := by
    simp only [Anderson2D.hopping, hopping, Matrix.of_apply]
    split_ifs <;> simp
  simp only [Anderson2D.Transmission.scatArg, Anderson2D.Sampling.torusHam, Matrix.sub_apply,
    Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Complex.ofReal_add, Complex.ofReal_zero, mul_zero, zero_smul,
    Matrix.zero_apply, sub_zero, hre, smul_eq_mul]
  split_ifs <;> simp
  ring

/-- The inverse of the negative conjugate. -/
private lemma adapter_inv_conj {V : Type*} [Fintype V] [DecidableEq V] {A Z : Matrix V V ℂ}
    (hZ : ∀ x y, Z x y = -star (A x y)) :
    (IsUnit A.det → IsUnit Z.det) ∧ ∀ x y, Z⁻¹ x y = -star (A⁻¹ x y) := by
  have e : Z = -(Aᴴ)ᵀ := by
    ext x y
    rw [hZ, Matrix.neg_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  have hd : Z.det = (-1) ^ Fintype.card V * star A.det := by
    rw [e, Matrix.det_neg, Matrix.det_transpose, Matrix.det_conjTranspose]
  have hu : IsUnit Z.det ↔ IsUnit A.det := by
    rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, hd]
    simp
  refine ⟨hu.2, fun x y => ?_⟩
  by_cases hA : IsUnit A.det
  · have h1 : Z * -((A⁻¹)ᴴ)ᵀ = 1 := by
      rw [e, neg_mul_neg, ← Matrix.transpose_mul, ← Matrix.conjTranspose_mul,
        Matrix.mul_nonsing_inv _ hA, Matrix.conjTranspose_one, Matrix.transpose_one]
    rw [Matrix.inv_eq_right_inv h1, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.nonsing_inv_apply_not_isUnit _ (fun h => hA (hu.1 h))]
    simp

/-- A matrix which is the negative conjugate of `H - E - i diag(a)`: its inverse has the same bound,
and its response to the source is the negative conjugate of the source column. -/
private lemma adapter_physical {E : ℝ} {v a : Site N → ℝ} {Z : Matrix (Site N) (Site N) ℂ}
    (hZ : ∀ x y, Z x y =
      -star (Anderson2D.Transmission.scatArg (Anderson2D.Sampling.torusHam N v) a E 0 x y)) :
    (∀ R, HasCap E R v a → InvLe Z R) ∧
      ∀ x₀ y, (Z⁻¹ *ᵥ srcVec a x₀) y = -star (srcCol E v a x₀ y) := by
  obtain ⟨h1, h2⟩ := adapter_inv_conj hZ
  refine ⟨fun R hR => ⟨h1 hR.1, fun w => ?_⟩, fun x₀ y => ?_⟩
  · have h3 := hR.2 (star w)
    have h4 : Chart.vlen (star w) = Chart.vlen w := by
      simp only [Chart.vlen, Pi.star_apply, norm_star]
    have h5 : ∀ x, (Z⁻¹ *ᵥ w) x = -star ((Anderson2D.Transmission.scatResolvent
        (Anderson2D.Sampling.torusHam N v) a E 0 *ᵥ star w) x) := fun x => by
      simp only [Anderson2D.Transmission.scatResolvent_eq, Matrix.mulVec, dotProduct, h2, star_sum,
        star_mul', Pi.star_apply, star_star, neg_mul, Finset.sum_neg_distrib]
    have h6 : Chart.vlen (Z⁻¹ *ᵥ w) = Chart.vlen (Anderson2D.Transmission.scatResolvent
        (Anderson2D.Sampling.torusHam N v) a E 0 *ᵥ star w) := by
      simp only [Chart.vlen, h5, norm_neg, norm_star]
    rw [h6, ← h4]
    exact h3
  · rw [srcVec, Matrix.mulVec_single, srcCol, Anderson2D.Transmission.scatResolvent_eq]
    simp only [Pi.smul_apply, Matrix.col_apply, h2, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring

omit [NeZero N] in
/-- `h² V - 4` is the potential minus the energy. -/
private lemma adapter_pot {u M E : ℝ} (hu : 0 < u) (hM : 0 < M) (X : Site N → ℝ) (x : Site N) :
    4 + Real.sqrt (u / M) ^ 2 * Readings.guardV (Real.sqrt (u / M)) u (4 - E) X x =
      E - X x / Real.sqrt M := by
  have h0 : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have h1 : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  rw [guardV, Real.sqrt_div hu.le]
  field_simp
  ring

/-- The operator with shifts of the potential, as the negative conjugate of `H - E - i diag(a)`. -/
private lemma adapter_shifted {u M E : ℝ} (hu : 0 < u) (hM : 0 < M) (X a s : Site N → ℝ)
    (x y : Site N) :
    siteForm (Real.sqrt (u / M)) (guardV (Real.sqrt (u / M)) u (4 - E) X) a x y -
        (if x = y then (s x : ℂ) else 0) =
      -star (Anderson2D.Transmission.scatArg (Anderson2D.Sampling.torusHam N
        fun x => X x / Real.sqrt M + s x) a E 0 x y) := by
  have h1 := congrArg (fun r : ℝ => (r : ℂ)) (adapter_pot (E := E) hu hM X x)
  rw [adapter_site_apply, adapter_lat_apply, adapter_arg_apply, star_add, adapter_hop_star]
  by_cases hxy : x = y
  · simp only [ite_eq_left hxy, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast at h1 ⊢
    linear_combination h1
  · simp only [ite_eq_right hxy, star_zero]
    ring

/-! ### Heights and the absorbed power -/

section Form

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype V] [DecidableEq V] in
/-- The entries of the array. -/
private lemma adapter_arr_apply (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (x y : V) :
    arrA A J z x y = A x y + ∑ i, (J x i : ℂ) * z i * J y i := by
  rw [arrA, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, colC, Matrix.map_apply]

omit [DecidableEq V] [DecidableEq ι] in
/-- The quadratic form of a sum of real dyads. -/
private lemma adapter_dyad_form (J : Matrix V ι ℝ) (z : ι → ℂ) (v : V → ℂ) :
    (star v ⬝ᵥ ((Matrix.of fun x y => ∑ i, (J x i : ℂ) * z i * J y i) *ᵥ v)).im =
      ∑ i, (z i).im * ‖∑ x, (J x i : ℂ) * v x‖ ^ 2 := by
  have e : star v ⬝ᵥ ((Matrix.of fun x y => ∑ i, (J x i : ℂ) * z i * J y i) *ᵥ v) =
      ∑ i, z i * ((‖∑ x, (J x i : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ i, ((‖∑ x, (J x i : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) =
        (∑ x, (J x i : ℂ) * star (v x)) * ∑ x, (J x i : ℂ) * v x := fun i => by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum]
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def]
    simp only [h1, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
      Pi.star_apply]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e, Complex.im_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.im_mul_ofReal _ _

end Form

/-- The imaginary part of the coefficient of the central reading. -/
private lemma adapter_cen_im (c₀ σ : ℝ) : (cenCoef c₀ σ).im = -(σ / (1 + (c₀ * σ) ^ 2)) := by
  have h0 : (1 : ℝ) + (c₀ * σ) ^ 2 ≠ 0 := by positivity
  have h1 : Complex.normSq (1 - Complex.I * (c₀ * σ : ℝ)) = 1 + (c₀ * σ) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [cenCoef, Complex.div_im, h1]
  simp only [Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

/-- The quadratic form of `h² (L_h + V)` is real. -/
private lemma adapter_lat_form (h : ℝ) (V : Site N → ℝ) (v : Site N → ℂ) :
    (star v ⬝ᵥ (latForm h V *ᵥ v)).im = 0 := by
  have hs : ∀ x y, star (latForm h V x y) = latForm h V y x := fun x y => by
    rw [adapter_lat_symm h V y x, adapter_lat_apply, star_add, star_neg, adapter_hop_star]
    refine congrArg (-hopping N x y + ·) ?_
    split_ifs
    · simp
    · exact star_zero _
  have e : star (star v ⬝ᵥ (latForm h V *ᵥ v)) = star v ⬝ᵥ (latForm h V *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
      Finset.mul_sum, hs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  exact Complex.conj_eq_iff_im.1 e

open scoped ComplexOrder in
/-- Passivity of the operator with nonnegative absorbers and one dyad with a coefficient in the
lower half plane. -/
private lemma adapter_passive {h : ℝ} {V a g : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) {w : ℂ}
    (hw : w.im ≤ 0) {Z : Matrix (Site N) (Site N) ℂ}
    (hZ : ∀ x y, Z x y = siteForm h V a x y + w * (g x * g y : ℝ)) : HasHeight 0 Z := by
  refine ⟨?_, ?_⟩
  · ext x y
    rw [Matrix.transpose_apply, hZ, hZ, adapter_site_symm, mul_comm (g y)]
  · have h1 : (diagonal fun x => (a x : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun x => by
        rw [Pi.zero_apply]
        exact Complex.zero_le_real.2 (ha x)
    have h2 := Matrix.posSemidef_vecMulVec_self_star
      fun x => ((Real.sqrt (-w.im) * g x : ℝ) : ℂ)
    have e : (2 * Complex.I)⁻¹ • (Zᴴ - Z) - ((0 : ℝ) : ℂ) • 1 = (diagonal fun x => (a x : ℂ)) +
        vecMulVec (fun x => ((Real.sqrt (-w.im) * g x : ℝ) : ℂ))
          (star fun x => ((Real.sqrt (-w.im) * g x : ℝ) : ℂ)) := by
      ext x y
      have hs : ((Real.sqrt (-w.im) : ℝ) : ℂ) * (Real.sqrt (-w.im) : ℝ) = -w.im := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_neg]
      have hc : star w - w = -(2 * Complex.I * w.im) := by
        rw [Complex.star_def, ← neg_sub, Complex.sub_conj]
        push_cast
        ring
      have hl : star (latForm h V y x) = latForm h V x y := by
        rw [adapter_lat_symm h V x y, adapter_lat_apply, star_add, star_neg, adapter_hop_star]
        refine congrArg (-hopping N y x + ·) ?_
        split_ifs
        · simp
        · exact star_zero _
      have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      have hr : ∀ r : ℝ, star (r : ℂ) = r := Complex.conj_ofReal
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
        Pi.star_apply, Matrix.conjTranspose_apply, hZ, adapter_site_apply, star_add, star_sub,
        star_mul', hl, smul_eq_mul, Complex.ofReal_zero, zero_mul, sub_zero, hr,
        Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [ite_true, star_mul', hr, Complex.star_def, Complex.conj_I]
        rw [Complex.star_def] at hc
        push_cast
        linear_combination ((a x : ℂ) - w.im * (g x * g x)) * hI +
          (2 * Complex.I)⁻¹ * (g x * g x) * hc - (g x * g x : ℂ) * hs
      · simp only [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), star_zero]
        push_cast
        linear_combination (-(w.im : ℂ) * (g x * g y)) * hI +
          (2 * Complex.I)⁻¹ * (g x * g y) * hc - (g x * g y : ℂ) * hs
    rw [e]
    exact h1.add h2

omit [NeZero N] [Fintype κ] [DecidableEq κ] in
/-- The pencil has the height `ε h²`. -/
private lemma adapter_matOf_height {ε : ℝ} (p : Patch N κ) {Z : Matrix (Site N) (Site N) ℂ}
    (hZ : HasHeight 0 Z) : HasHeight (ε * p.h ^ 2) (p.matOf ε Z) := by
  refine ⟨?_, ?_⟩
  · rw [Patch.matOf, Matrix.transpose_sub, hZ.symm, Matrix.transpose_smul, Matrix.transpose_one]
  · have e : (2 * Complex.I)⁻¹ • ((p.matOf ε Z)ᴴ - p.matOf ε Z) -
        ((ε * p.h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) =
        (2 * Complex.I)⁻¹ • (Zᴴ - Z) - ((0 : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) := by
      rw [Patch.matOf, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero, zero_mul,
        sub_zero]
      have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      linear_combination
        (((ε * p.h ^ 2 : ℝ) : ℂ) * (1 : Matrix (Site N) (Site N) ℂ) x y) * hI
    rw [e]
    exact hZ.height

omit [Fintype κ] [DecidableEq κ] in
/-- The second pencil is passive. -/
private lemma adapter_cen_height (p : Patch N κ) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) {c₀ σ : ℝ}
    (hσ : 0 ≤ σ) : HasHeight 0 (cenForm p a c₀ σ) := by
  refine adapter_passive (h := p.h) (V := p.V) (a := Function.update a 0 0)
    (g := fun x => p.h ^ 2 * p.o x) (w := cenCoef c₀ σ) (fun x => ?_) ?_ fun x y => ?_
  · rw [Function.update_apply]
    split_ifs
    · exact le_rfl
    · exact ha x
  · rw [adapter_cen_im, neg_nonpos]
    positivity
  · rw [cenForm, Matrix.add_apply, Matrix.of_apply]
    push_cast
    ring

/-- The power absorbed at the central reading is at most a constant at every height. -/
theorem central_passive (p : Patch N κ) (T : Finset κ) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x)
    {c₀ σ ε : ℝ} (hσ : 0 < σ) (hc : |c₀| * σ ≤ 1 / 2) (hε : 0 < ε) (hh : 0 < p.h) {z : κ → ℂ}
    (hz : ∀ l, (z l).im ≤ 0) {x₀ : Site N} (hx : x₀ ≠ 0) :
    σ * ‖arrV (p.matOf ε (cenForm p a c₀ σ)) (p.colsOf T) z (srcVec a x₀)
      fun x => p.h ^ 2 * p.o x‖ ^ 2 ≤ 2 := by
  have hH := adapter_matOf_height (ε := ε) p (adapter_cen_height (c₀ := c₀) p ha hσ.le)
  have hu := (arr_isUnit (by positivity) hH (p.colsOf T) hz).1
  set P := arrA (p.matOf ε (cenForm p a c₀ σ)) (p.colsOf T) z with hP
  set v := P⁻¹ *ᵥ srcVec a x₀ with hv
  have hPv : P *ᵥ v = srcVec a x₀ := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  set r : ℂ := ∑ x, ((p.h ^ 2 * p.o x : ℝ) : ℂ) * v x with hr
  have hV : arrV (p.matOf ε (cenForm p a c₀ σ)) (p.colsOf T) z (srcVec a x₀)
      (fun x => p.h ^ 2 * p.o x) = r := by
    rw [arrV, arrG, ← hP, ← hv, dotProduct]
  set d : Site N → ℂ := fun x =>
    -(Complex.I * (Function.update a 0 0 x : ℝ)) - ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I with hd
  have e : P = latForm p.h p.V + diagonal d +
      (Matrix.of fun x y => ∑ _i : Unit, ((p.h ^ 2 * p.o x : ℝ) : ℂ) * cenCoef c₀ σ *
        ((p.h ^ 2 * p.o y : ℝ) : ℂ)) +
      Matrix.of fun x y => ∑ l, (p.colsOf T x l : ℂ) * z l * p.colsOf T y l := by
    ext x y
    rw [hP, adapter_arr_apply]
    simp only [Matrix.add_apply, Matrix.of_apply, Patch.matOf, Matrix.sub_apply, cenForm,
      adapter_site_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, hd,
      Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have h1 : (star v ⬝ᵥ (P *ᵥ v)).im = (∑ x, (d x).im * ‖v x‖ ^ 2) +
      (cenCoef c₀ σ).im * ‖r‖ ^ 2 +
        ∑ l, (z l).im * ‖∑ x, (p.colsOf T x l : ℂ) * v x‖ ^ 2 := by
    have h2 := adapter_dyad_form (Matrix.of fun (x : Site N) (_ : Unit) => p.h ^ 2 * p.o x)
      (fun _ => cenCoef c₀ σ) v
    simp only [Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton] at h2
    have h3 := adapter_dyad_form (p.colsOf T) z v
    have h4 : (star v ⬝ᵥ (diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
      rw [dotProduct, Complex.im_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_mul_ofReal]
    rw [e, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add, dotProduct_add, Complex.add_im, Complex.add_im, Complex.add_im,
      adapter_lat_form, h4, h3]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [h2, zero_add]
  have h5 : (star v ⬝ᵥ (P *ᵥ v)).im = -(Real.sqrt (a x₀) * (v x₀).im) := by
    rw [hPv, srcVec, dotProduct_single, Pi.star_apply, Complex.star_def, Complex.im_mul_ofReal,
      Complex.conj_im]
    ring
  have hdim : ∀ x, (d x).im = -(Function.update a 0 0 x + ε * p.h ^ 2) := fun x => by
    simp only [hd, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hupd : ∀ x, 0 ≤ Function.update a 0 0 x := fun x => by
    rw [Function.update_apply]
    split_ifs
    · exact le_rfl
    · exact ha x
  have h6 : ∑ x, (d x).im * ‖v x‖ ^ 2 ≤ -(a x₀ * ‖v x₀‖ ^ 2) := by
    have h7 : a x₀ * ‖v x₀‖ ^ 2 ≤ ∑ x, (Function.update a 0 0 x + ε * p.h ^ 2) * ‖v x‖ ^ 2 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun x =>
        (Function.update a 0 0 x + ε * p.h ^ 2) * ‖v x‖ ^ 2) (fun x _ =>
          mul_nonneg (add_nonneg (hupd x) (by positivity)) (sq_nonneg _)) (Finset.mem_univ x₀))
      rw [Function.update_of_ne hx]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    simp only [hdim, neg_mul, Finset.sum_neg_distrib]
    exact neg_le_neg h7
  have h8 : ∑ l, (z l).im * ‖∑ x, (p.colsOf T x l : ℂ) * v x‖ ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun l _ => mul_nonpos_of_nonpos_of_nonneg (hz l) (sq_nonneg _)
  have h9 : (cenCoef c₀ σ).im ≤ -(4 / 5 * σ) := by
    rw [adapter_cen_im]
    have h10 : (c₀ * σ) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs, abs_mul, abs_of_pos hσ]
      calc (|c₀| * σ) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
        _ = 1 / 4 := by norm_num
    refine neg_le_neg ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h11 : (cenCoef c₀ σ).im * ‖r‖ ^ 2 ≤ -(4 / 5 * σ) * ‖r‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
  have h12 : (Real.sqrt (a x₀) * ‖v x₀‖) ^ 2 = a x₀ * ‖v x₀‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (ha x₀)]
  have h13 : Real.sqrt (a x₀) * (v x₀).im ≤ Real.sqrt (a x₀) * ‖v x₀‖ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      (Real.sqrt_nonneg _)
  rw [hV]
  nlinarith [sq_nonneg (Real.sqrt (a x₀) * ‖v x₀‖ - 1 / 2)]

/-! ### The loss of the inverse -/

section Loss

variable {V ι : Type*} [Fintype V] [Fintype ι]

private lemma adapter_vlen_eq (v : V → ℂ) : Chart.vlen v = ‖WithLp.toLp 2 v‖ := by
  rw [Chart.vlen, EuclideanSpace.norm_eq]

private lemma adapter_vlen_nonneg (v : V → ℂ) : 0 ≤ Chart.vlen v := Real.sqrt_nonneg _

private lemma adapter_vlen_add (v w : V → ℂ) :
    Chart.vlen (v + w) ≤ Chart.vlen v + Chart.vlen w := by
  rw [adapter_vlen_eq, adapter_vlen_eq, adapter_vlen_eq, WithLp.toLp_add]
  exact norm_add_le _ _

private lemma adapter_op_mul {V' : Type*} [Fintype V'] {A : Matrix V ι ℂ} {B : Matrix ι V' ℂ}
    {s t : ℝ} (hs : 0 ≤ s) (hA : Chart.OpLe A s) (hB : Chart.OpLe B t) :
    Chart.OpLe (A * B) (s * t) := fun v => by
  rw [← Matrix.mulVec_mulVec, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB v) hs)

private lemma adapter_op_one_add [DecidableEq V] {A : Matrix V V ℂ} {s : ℝ} (hA : Chart.OpLe A s) :
    Chart.OpLe (1 + A) (1 + s) := fun v => by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, add_mul, one_mul]
  exact (adapter_vlen_add _ _).trans (add_le_add_right (hA v) _)

private lemma adapter_op_mono {A : Matrix V ι ℂ} {s t : ℝ} (hst : s ≤ t) (hA : Chart.OpLe A s) :
    Chart.OpLe A t := fun v =>
  (hA v).trans (mul_le_mul_of_nonneg_right hst (adapter_vlen_nonneg v))

private lemma adapter_op_diag [DecidableEq ι] {z : ι → ℂ} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hz : ∀ i, ‖z i‖ ≤ ζ) : Chart.OpLe (diagonal z) ζ := fun v => by
  have h1 : ζ = Real.sqrt (ζ ^ 2) := (Real.sqrt_sq hζ).symm
  rw [Chart.vlen, Chart.vlen, h1, ← Real.sqrt_mul (sq_nonneg ζ), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz i) 2) (sq_nonneg _)

private lemma adapter_op_sum {A : Matrix V ι ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hA : ∑ i, ∑ k, ‖A i k‖ ^ 2 ≤ s ^ 2) : Chart.OpLe A s := fun v => by
  rw [Chart.vlen, Chart.vlen, ← Real.sqrt_sq hs, ← Real.sqrt_mul (sq_nonneg s)]
  refine Real.sqrt_le_sqrt (le_trans ?_ (mul_le_mul_of_nonneg_right hA
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(A *ᵥ v) i‖ ≤ ∑ k, ‖A i k‖ * ‖v k‖ := by
    rw [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The operator norm of real columns is at most the Hilbert–Schmidt norm. -/
private lemma adapter_op_hs {J : Matrix V ι ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hJ : ∑ i, ∑ x, J x i ^ 2 ≤ s ^ 2) :
    Chart.OpLe (colC J) s ∧ Chart.OpLe (colC J)ᵀ s := by
  have e : ∀ x i, ‖colC J x i‖ ^ 2 = J x i ^ 2 := fun x i => by
    rw [colC, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨adapter_op_sum hs ?_, adapter_op_sum hs ?_⟩
  · simp only [e]
    rw [Finset.sum_comm]
    exact hJ
  · simp only [Matrix.transpose_apply, e]
    exact hJ

variable [DecidableEq V] [DecidableEq ι]

/-- The bound of the inverse with the reading columns from the bound with the point columns, by
(49.3) [eq:P67]: the two outer factors are inverted. -/
private lemma adapter_loss {A : Matrix V V ℂ} {B J F : Matrix V ι ℝ} {f c : ι → ℝ}
    (hS : IsSubst A (colC B) (colC J) (colC F) (fun j => (f j : ℂ)) fun j => (c j : ℂ))
    {z : ι → ℂ} (hc : ∀ j, |c j| * ‖z j‖ ≤ 1 / 2 ∧ |f j| * ‖z j‖ ≤ 1 / 2) {R b s φ ζ : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hφ : 0 ≤ φ) (hζ : 0 ≤ ζ) (hR0 : 0 ≤ R)
    (hB : ∑ i, ∑ x, B x i ^ 2 ≤ b ^ 2) (hJ : ∑ i, ∑ x, J x i ^ 2 ≤ s ^ 2)
    (hF : ∑ i, ∑ x, F x i ^ 2 ≤ φ ^ 2) (hz : ∀ i, ‖z i‖ ≤ ζ) (hR : InvLe (arrA A B z) R) :
    InvLe (arrA A J (hatZ (fun j => (c j : ℂ)) z))
      ((1 + φ * ζ * b) * (R * (1 + s * (2 * ζ) * φ))) := by
  have small : ∀ (a : ℝ) (w : ℂ), |a| * ‖w‖ ≤ 1 / 2 → 1 / 2 ≤ ‖1 + (a : ℂ) * w‖ := by
    intro a w haw
    have h1 := norm_sub_norm_le (1 : ℂ) (-((a : ℂ) * w))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_one, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have ne : ∀ (a : ℝ) (w : ℂ), |a| * ‖w‖ ≤ 1 / 2 → 1 + (a : ℂ) * w ≠ 0 := fun a w haw h0 => by
    have := small a w haw
    rw [h0, norm_zero] at this
    linarith
  have hzc : ∀ j, 1 + (c j : ℂ) * z j ≠ 0 := fun j => ne _ _ (hc j).1
  have hzf : ∀ j, 1 + (f j : ℂ) * z j ≠ 0 := fun j => ne _ _ (hc j).2
  set Zh := hatZ (fun j => (c j : ℂ)) z with hZh
  set D : ι → ℂ := fun j => z j / (1 + (f j : ℂ) * z j) with hD
  have hid := substitution_identity hS hzc
  have hq0 : (colC F)ᵀ *ᵥ (0 : V → ℂ) = 0 := Matrix.mulVec_zero _
  have hd : (arrA A J Zh).det ≠ 0 :=
    (site_response hS (isUnit_iff_ne_zero.1 hR.1) hc hq0).1
  have hFJ : (colC F)ᵀ * colC J = diagonal fun j => (c j : ℂ) - f j := by
    have h1 := hS.const
    rw [hS.value] at h1
    have h2 : (colC J)ᵀ * colC F = diagonal fun j => (c j : ℂ) - f j := by
      rw [eq_sub_of_add_eq h1, Matrix.diagonal_sub]
    have h3 := congrArg Matrix.transpose h2
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] at h3
  have hR2 : (1 - colC J * diagonal Zh * (colC F)ᵀ) *
      (1 + colC J * diagonal D * (colC F)ᵀ) = 1 := by
    have h1 : colC J * diagonal Zh * (colC F)ᵀ * (colC J * diagonal D * (colC F)ᵀ) =
        colC J * diagonal (fun j => D j - Zh j) * (colC F)ᵀ := by
      have h2 : colC J * diagonal Zh * (colC F)ᵀ * (colC J * diagonal D * (colC F)ᵀ) =
          colC J * (diagonal Zh * ((colC F)ᵀ * colC J) * diagonal D) * (colC F)ᵀ := by
        simp only [Matrix.mul_assoc]
      rw [h2, hFJ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congrArg (fun d => colC J * diagonal d * (colC F)ᵀ) (funext fun j => ?_)
      have h3 := hzc j
      have h4 := hzf j
      simp only [hZh, hD, hatZ]
      rw [div_mul_eq_mul_div, div_mul_div_comm, div_sub_div _ _ h4 h3,
        div_eq_div_iff (mul_ne_zero h3 h4) (mul_ne_zero h4 h3)]
      ring
    rw [sub_mul, one_mul, mul_add, mul_one, h1, ← Matrix.diagonal_sub, Matrix.mul_sub,
      Matrix.sub_mul]
    abel
  have hinv : (arrA A J Zh)⁻¹ = (1 + colC F * diagonal z * (colC B)ᵀ) *
      ((arrA A B z)⁻¹ * (1 + colC J * diagonal D * (colC F)ᵀ)) := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : arrA A J Zh * (1 + colC F * diagonal z * (colC B)ᵀ) =
        (1 - colC J * diagonal Zh * (colC F)ᵀ) * arrA A B z := by
      rw [arrA, arrA]
      exact hid
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.mul_assoc (arrA A B z),
      Matrix.mul_nonsing_inv _ hR.1, Matrix.one_mul, hR2]
  have hDn : ∀ j, ‖D j‖ ≤ 2 * ζ := fun j => by
    have h1 := small _ _ (hc j).2
    rw [hD]
    dsimp only
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [hz j, norm_nonneg (z j)]
  refine ⟨isUnit_iff_ne_zero.2 hd, ?_⟩
  rw [hinv]
  have o1 := (adapter_op_hs hφ hF)
  have o2 := (adapter_op_hs hb hB)
  have o3 := (adapter_op_hs hs hJ)
  refine adapter_op_mul (by positivity) (adapter_op_one_add
    (adapter_op_mul (by positivity) (adapter_op_mul hφ o1.1 (adapter_op_diag hζ hz)) o2.2)) ?_
  exact adapter_op_mul hR0 hR.2 (adapter_op_one_add (adapter_op_mul (by positivity)
    (adapter_op_mul hs o3.1 (adapter_op_diag (by positivity) hDn)) o1.2))

end Loss

/-! ### The cutoff columns -/

omit [NeZero N] in
private lemma adapter_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

/-- Real functions in the complex norms. -/
private lemma adapter_real {h : ℝ} {Q : Finset (Site N)} {F e : Site N → ℝ}
    (hF : ∀ x ∉ Q, F x = 0) :
    massOn h (Q : Set (Site N)) (fun x => (F x : ℂ)) = Packet.latMass h F ∧
      bondOn Set.univ (fun x => (F x : ℂ)) = Packet.latGrad F ∧
      bondOn (Q : Set (Site N)) (fun x => (F x : ℂ)) ≤ Packet.latGrad F ∧
      ‖pairC h e fun x => (F x : ℂ)‖ = |Packet.latPair h e F| := by
  have h1 : ∀ x y, ‖(F x : ℂ) - F y‖ ^ 2 = (F x - F y) ^ 2 := fun x y => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [massOn, Packet.latMass]
    refine congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs with hx
    · rfl
    · rw [hF x hx, zero_pow two_ne_zero]
  · simp only [bondOn, Packet.latGrad, Set.mem_univ, and_self, ite_true, h1]
  · simp only [bondOn, Packet.latGrad, h1]
    refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_ <;> split_ifs <;>
      first | exact le_rfl | exact sq_nonneg _
  · have e1 : (pairC h e fun x => (F x : ℂ)) = ((Packet.latPair h e F : ℝ) : ℂ) := by
      rw [pairC, Packet.latPair]
      push_cast
      rfl
    rw [e1, Complex.norm_real, Real.norm_eq_abs]

/-- The mass and the value of a cutoff column at its pin are bounded by its constant: test the
equation of the column with the column. -/
private lemma adapter_energy : ∀ C : ℝ, 1 ≤ C → ∃ D : ℝ, 1 ≤ D ∧ ∀ (N : ℕ) [NeZero N]
    (h ρ θ c : ℝ) (Q : Finset (Site N)) (e F V : Site N → ℝ) (y : Site N), 0 < h → h ≤ ρ →
    ρ ≤ 1 → IsBox h ρ C Q → 2 * C ≤ h * N → IsReading h ρ C (1 / 2) Q e →
    (∀ x ∉ Q, F x = 0) →
    (∀ x, h ^ 2 * (Packet.latLap h F x + V x * F x) = (if x = y then 1 else 0) - h ^ 2 * e x) →
    c = F y + Packet.latPair h e F →
    |Packet.latPair h F fun x => V x * F x| ≤
      θ * (Packet.latGrad F + Packet.latMass h F / (ρ / 64) ^ 2) → 0 ≤ θ → θ * D ≤ 1 →
    Packet.latMass h F ≤ D * (|c| + 1) ∧ |F y| ≤ D * (|c| + 1) := by
  intro C hC
  obtain ⟨K₁, hK₁, H₁⟩ := cell_sampling C hC
  obtain ⟨K₂, hK₂, H₂⟩ := reading_dual C hC
  refine ⟨4 * (1 + 4096 * K₁ * (1 + K₂)) + K₁ * (1 + K₂) * (2 + 8 * K₂) +
    (2 + 2 * K₂ + 8 * K₂ ^ 2), ?_, ?_⟩
  · have a1 : 0 < K₁ * (1 + K₂) := by positivity
    have a2 : 0 < K₁ * (1 + K₂) * (2 + 8 * K₂) := by positivity
    nlinarith [sq_nonneg K₂]
  intro N _ h ρ θ c Q e F V y hh hhρ hρ1 hQ hN he hF heq hc hV hθ hθD
  have hρ : 0 < ρ := hh.trans_le hhρ
  obtain ⟨r1, r2, r3, r4⟩ := adapter_real (h := h) (e := e) hF
  have s1 := H₁ N h ρ ρ Q e hh hhρ le_rfl hQ he fun x => (F x : ℂ)
  have hCN : 2 * C * ρ ≤ h * N := by nlinarith
  have s2 := H₂ N h ρ ρ Q e hh hhρ le_rfl hQ hCN he.toIsBump (fun x => (F x : ℂ))
    fun x hx => by rw [hF x hx, Complex.ofReal_zero]
  rw [div_self hρ.ne', Real.log_one, add_zero] at s1 s2
  rw [r1, r4, one_mul] at s1
  rw [r2, r4, mul_one] at s2
  set G := Packet.latGrad F with hG
  set m := Packet.latMass h F with hm
  set P := Packet.latPair h e F with hP
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm1 : m ≤ K₁ * ρ ^ 2 * ((1 + K₂) * G) := by
    refine s1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hm2 : m / (ρ / 64) ^ 2 ≤ 4096 * K₁ * (1 + K₂) * G := by
    rw [div_le_iff₀ (by positivity)]
    refine hm1.trans_eq ?_
    ring
  have hm3 : m ≤ K₁ * (1 + K₂) * G := by
    refine hm1.trans ?_
    have h1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    have h2 : 0 ≤ K₁ * (1 + K₂) * G := by positivity
    calc K₁ * ρ ^ 2 * ((1 + K₂) * G) = ρ ^ 2 * (K₁ * (1 + K₂) * G) := by ring
      _ ≤ 1 * (K₁ * (1 + K₂) * G) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := one_mul _
  have hV2 : |Packet.latPair h F fun x => V x * F x| ≤ G / 4 := by
    have h1 : θ * (4 * (1 + 4096 * K₁ * (1 + K₂))) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hθ) hθD
      have a2 : 0 ≤ K₁ * (1 + K₂) * (2 + 8 * K₂) := by positivity
      have a3 : 0 ≤ 2 + 2 * K₂ + 8 * K₂ ^ 2 := by positivity
      linarith
    refine hV.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hm2 G) hθ).trans ?_)
    have h2 := mul_le_mul_of_nonneg_right h1 hG0
    linarith
  have hL : Packet.latPair h F (Packet.latLap h F) = G := by
    rw [Packet.latPair_latLap hh.ne', hG, Packet.latGrad]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hE : G + (Packet.latPair h F fun x => V x * F x) = F y - P := by
    have h1 : ∑ x, F x * (h ^ 2 * (Packet.latLap h F x + V x * F x)) =
        ∑ x, F x * ((if x = y then 1 else 0) - h ^ 2 * e x) :=
      Finset.sum_congr rfl fun x _ => by rw [heq]
    have h2 : ∑ x, F x * (h ^ 2 * (Packet.latLap h F x + V x * F x)) =
        Packet.latPair h F (Packet.latLap h F) + Packet.latPair h F fun x => V x * F x := by
      simp only [Packet.latPair, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h3 : ∑ x, F x * ((if x = y then 1 else 0) - h ^ 2 * e x) = F y - P := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hP, Packet.latPair, Finset.mul_sum]
      exact congrArg (F y - ·) (Finset.sum_congr rfl fun x _ => by ring)
    rw [← hL, ← h2, h1, h3]
  have hP2 : P ^ 2 ≤ K₂ * G := by rw [← sq_abs]; exact s2
  have hG1 : G ≤ 2 * |c| + 8 * K₂ := by
    have h1 := (abs_le.1 hV2).1
    have h2 := le_abs_self c
    have h3 : -(2 * P) ≤ G / 4 + 4 * K₂ := by
      have h4 : (P + 4 * K₂) ^ 2 ≤ 4 * K₂ * (G / 4 + 4 * K₂ + 2 * P) := by nlinarith
      by_contra h5
      have h6 : G / 4 + 4 * K₂ + 2 * P < 0 := by linarith
      nlinarith [sq_nonneg (P + 4 * K₂)]
    linarith
  have hc0 := abs_nonneg c
  refine ⟨?_, ?_⟩
  · refine hm3.trans ((mul_le_mul_of_nonneg_left hG1 (by positivity)).trans ?_)
    have a1 : 0 ≤ K₁ * (1 + K₂) := by positivity
    have a2 : 2 * |c| + 8 * K₂ ≤ (2 + 8 * K₂) * (|c| + 1) := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 a1
    have a4 : 0 ≤ (4 * (1 + 4096 * K₁ * (1 + K₂)) + (2 + 2 * K₂ + 8 * K₂ ^ 2)) * (|c| + 1) := by
      positivity
    linarith
  · have a0 : |F y| ≤ |c| + |P| := by
      have h1 : F y = c - P := by linarith
      rw [h1]
      exact abs_sub _ _
    have a1 : |P| ≤ 1 + K₂ * G := by
      have := sq_abs P
      nlinarith [sq_nonneg (|P| - 1)]
    have a2 := mul_le_mul_of_nonneg_left hG1 hK₂.le
    have a3 : |c| + (1 + K₂ * (2 * |c| + 8 * K₂)) ≤ (2 + 2 * K₂ + 8 * K₂ ^ 2) * (|c| + 1) := by
      nlinarith [mul_nonneg (sq_nonneg K₂) hc0]
    have a4 : 0 ≤ (4 * (1 + 4096 * K₁ * (1 + K₂)) + K₁ * (1 + K₂) * (2 + 8 * K₂)) *
        (|c| + 1) := by positivity
    linarith

/-- The relations for the lattice operator give them for every symmetric matrix with the same rows
on the supports of the cutoff columns of a set `S` of pins. -/
private lemma adapter_restrict {V ι : Type*} [Fintype V] [DecidableEq ι]
    {L A : Matrix V V ℂ} {B J F : Matrix V ι ℂ} {f c : ι → ℂ}
    (hL : IsSubst L B J F f c) (hA : Aᵀ = A) (S : Finset ι)
    (hloc : ∀ i ∈ S, ∀ x, F x i ≠ 0 → ∀ x', A x x' = L x x') :
    IsSubst A (Matrix.of fun x i => if i ∈ S then B x i else 0)
      (Matrix.of fun x i => if i ∈ S then J x i else 0)
      (Matrix.of fun x i => if i ∈ S then F x i else 0) (fun i => if i ∈ S then f i else 0)
      fun i => if i ∈ S then c i else 0 := by
  refine ⟨hA, ?_, ?_, ?_⟩
  · ext x i
    have h1 := congrFun (congrFun hL.eqn x) i
    rw [Matrix.mul_apply, Matrix.sub_apply] at h1 ⊢
    simp only [Matrix.of_apply]
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      rw [← h1]
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases h0 : F x' i = 0
      · rw [h0, mul_zero, mul_zero]
      · have e1 : A x x' = A x' x := by
          conv_lhs => rw [← hA]
          rw [Matrix.transpose_apply]
        have e2 : L x x' = L x' x := by
          conv_lhs => rw [← hL.symm]
          rw [Matrix.transpose_apply]
        rw [e1, e2, hloc i hi x' h0]
    · simp only [ite_eq_right hi, mul_zero, Finset.sum_const_zero, sub_zero]
  · ext i j
    have h1 := congrFun (congrFun hL.value i) j
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at h1 ⊢
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h1 ⊢
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [ite_eq_left hi, ite_eq_left hj]
      exact h1
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [ite_eq_right hj, mul_zero, Finset.sum_const_zero, ite_eq_right hij]
    · simp only [ite_eq_right hi, zero_mul, Finset.sum_const_zero, ite_self]
    · simp only [ite_eq_right hi, zero_mul, Finset.sum_const_zero, ite_self]
  · ext i j
    have h1 := congrFun (congrFun hL.const i) j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.diagonal_apply] at h1 ⊢
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h1 ⊢
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [ite_eq_left hi, ite_eq_left hj]
      exact h1
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [ite_eq_right hj, mul_zero, Finset.sum_const_zero, ite_eq_right hij, add_zero]
    · simp only [ite_eq_right hi, zero_mul, Finset.sum_const_zero, ite_self, add_zero]
    · simp only [ite_eq_right hi, zero_mul, Finset.sum_const_zero, ite_self, add_zero]

/-- The columns of a layout in both regimes: the pins `pos l` and the site `0`, with their readings,
cutoff columns and constants. In the literal regime the readings are the sites themselves and the
cutoff columns are zero. -/
private lemma adapter_cols : ∀ Cg Cn : ℝ, 1 ≤ Cg → 7 ≤ Cn → ∃ C u₀ : ℝ, 16 ≤ C ∧
    ∀ (u h ρ : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ]
    (cell : κ → Finset (Site N)) (pos : κ → Site N) (V : Site N → ℝ), u₀ ≤ u → 0 < h → h ≤ 1 →
    Real.exp (-(Cn * u)) ≤ h → IsLayout u Cn h ρ cell pos →
    GuardOK Cg 1 h {x | ∃ l, x ∈ cell l} V →
    ∃ (e F : Option κ → Site N → ℝ) (c : Option κ → ℝ),
      (∀ i l, i.elim 0 pos ∈ cell l → IsReading h ρ C u⁻¹ (cell l) (e i)) ∧
      (∀ l, cell l = {pos l} → ρ = h →
        ∀ i x, e i x = if x = i.elim 0 pos then (h ^ 2)⁻¹ else 0) ∧
      (∀ i, |c i| ≤ u ^ 2 ∧ |F i (i.elim 0 pos)| ≤ u ^ 2 ∧ Packet.latMass h (F i) ≤ u ^ 2 ∧
        Packet.latMass h (e i) ≤ (C / ρ) ^ 2) ∧
      (∀ i x, F i x ≠ 0 → 8 * h ≤ ρ ∧ sdist h x (i.elim 0 pos) ≤ ρ / 64 ∧ ∃ l, x ∈ cell l) ∧
      ∀ (S : Finset (Option κ)) (A : Matrix (Site N) (Site N) ℂ), Aᵀ = A →
        (∀ i ∈ S, ∀ x x', (∀ l, i.elim 0 pos ∈ cell l → x ∈ cell l) →
          A x x' = latForm h V x x') →
        IsSubst A
          (colC (Matrix.of fun x i => if i ∈ S then if x = i.elim 0 pos then 1 else 0 else 0))
          (colC (Matrix.of fun x i => if i ∈ S then h ^ 2 * e i x else 0))
          (colC (Matrix.of fun x i => if i ∈ S then F i x else 0))
          (fun i => ((if i ∈ S then F i (i.elim 0 pos) else 0 : ℝ) : ℂ))
          fun i => ((if i ∈ S then c i else 0 : ℝ) : ℂ) := by
  intro Cg Cn hCg hCn
  obtain ⟨c₁, K, hc₁, hK, H⟩ := columns_family
  set C := max 16 (64 * K) with hC
  have hC16 : 16 ≤ C := le_max_left _ _
  have hCK : 64 * K ≤ C := le_max_right _ _
  obtain ⟨D, hD, HD⟩ := adapter_energy C (by linarith)
  refine ⟨C, max 512 (max (Cg * Cn / c₁) (max (K * Cg * Cn) (max (D * (2 * K * Cn + 1))
    (max (Cg * D) (C ^ 2))))), hC16, ?_⟩
  intro u h ρ N _ κ _ _ cell pos V hu hh hh1 hmesh hL hG
  simp only [max_le_iff] at hu
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hu
  have u0 : 0 < u := by linarith
  set y : Option κ → Site N := fun i => i.elim 0 pos with hy
  -- the margin of a pin in its cell
  have hmar : ∀ i l, y i ∈ cell l → ∀ x ∉ cell l, ρ / 16 ≤ sdist h (y i) x := by
    intro i l hi x hx
    rcases i with _ | m
    · obtain ⟨l₀, h1, h2⟩ := hL.centre
      have : l₀ = l := by
        by_contra hne
        exact Finset.disjoint_left.1 (hL.disj l₀ l hne) h1 hi
      subst this
      exact h2 x hx
    · have : m = l := by
        by_contra hne
        exact Finset.disjoint_left.1 (hL.disj m l hne) (hL.pin m).1 hi
      subst this
      exact (hL.pin m).2 x hx
  have hcellof : ∀ i, ∃ l, y i ∈ cell l := by
    rintro (_ | m)
    · obtain ⟨l₀, h1, -⟩ := hL.centre
      exact ⟨l₀, h1⟩
    · exact ⟨m, (hL.pin m).1⟩
  have hboxC : ∀ l, 0 < ρ → IsBox h ρ C (cell l) := fun l hρ => by
    obtain ⟨a, m₁, m₂, e, i1, i2, i3, i4, i5, i6, i7, i8⟩ := hL.box l
    have a1 : ρ / C ≤ ρ / 4 := div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith)
    have a2 : 4 * ρ ≤ C * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    exact ⟨a, m₁, m₂, e, i1, i2, i3, i4, a1.trans i5, i6.trans a2, a1.trans i7, i8.trans a2⟩
  rcases hL.regime with ⟨hρ, hhu, hfar⟩ | ⟨hρ, -, hlit⟩
  · -- the fine regime
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have pw : ρ * u ^ 3 ≤ 1 := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_add u0]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hhuρ : h * u ≤ ρ := by
      calc h * u ≤ u ^ (-21 : ℝ) * u := mul_le_mul_of_nonneg_right hhu u0.le
        _ = ρ := by
          rw [hρ]
          nth_rewrite 2 [← Real.rpow_one u]
          rw [← Real.rpow_add u0]
          norm_num
    have u12 : 1 ≤ u := by linarith
    have pw2 : ρ * u ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ u12 (by norm_num)) hρ0.le) pw
    have pw1 : ρ * u ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ0.le) pw2
      nlinarith
    have hρ1 : ρ ≤ 1 := by nlinarith
    have h8 : 8 * h ≤ ρ / 64 := by nlinarith
    have hhρ : h ≤ ρ := by linarith
    have hρh : h ≠ ρ := by
      intro h0
      linarith
    set θ := Cg * 1 * (ρ / 64) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    set Λ := 1 + Real.log (ρ / 64 / h) with hΛ
    have hΛ1 : 1 ≤ Λ := by
      have : 0 ≤ Real.log (ρ / 64 / h) := Real.log_nonneg (by
        rw [le_div_iff₀ hh]
        linarith)
      linarith
    have hΛ2 : Λ ≤ 2 * Cn * u := by
      have h1 : Real.log (ρ / 64 / h) ≤ Cn * u := by
        rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hh]
        have h2 : 1 ≤ Real.exp (Cn * u) * h := by
          have h3 := mul_le_mul_of_nonneg_left hmesh (Real.exp_pos (Cn * u)).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
        linarith
      have h2 : 1 ≤ Cn * u := by nlinarith
      linarith
    have hsq : Real.sqrt Λ ≤ Λ := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hθΛ : θ * Real.sqrt Λ ≤ Cg * Cn * (ρ * u) := by
      calc θ * Real.sqrt Λ ≤ θ * (2 * Cn * u) :=
            mul_le_mul_of_nonneg_left (hsq.trans hΛ2) hθ0
        _ = Cg * Cn * (ρ * u) / 32 := by rw [hθ]; ring
        _ ≤ Cg * Cn * (ρ * u) := by
            have : 0 ≤ Cg * Cn * (ρ * u) := by positivity
            linarith
    have hN : 400 * Real.sqrt u ≤ h * N := hL.room
    have hsu : C ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ C)]
      exact Real.sqrt_le_sqrt u6
    have hball : ∀ i l, y i ∈ cell l → ∀ x, sdist h x (y i) ≤ ρ / 64 → x ∈ cell l := by
      intro i l hi x hx
      by_contra h0
      have h1 := hmar i l hi x h0
      rw [adapter_comm] at h1
      linarith
    have hsep0 : ∀ l, ρ / 16 ≤ sdist h (y (some l)) (y none) := hfar
    have hsep : ∀ i j, i ≠ j → 2 * (ρ / 64) < sdist h (y i) (y j) := by
      intro i j hij
      refine lt_of_lt_of_le (by linarith : 2 * (ρ / 64) < ρ / 16) ?_
      rcases i with _ | l <;> rcases j with _ | m
      · exact absurd rfl hij
      · rw [adapter_comm]
        exact hsep0 m
      · exact hsep0 l
      · have hlm : l ≠ m := fun h0 => hij (by rw [h0])
        exact (hL.pin l).2 _ fun h0 =>
          Finset.disjoint_left.1 (hL.disj l m hlm) h0 (hL.pin m).1
    have hform : ∀ i f, Packet.SuppIn {x | sdist h x (y i) ≤ ρ / 64} f →
        |Packet.latPair h f fun x => V x * f x| ≤
          θ * (Packet.latGrad f + Packet.latMass h f / (ρ / 64) ^ 2) := by
      intro i f hf
      obtain ⟨l, hl⟩ := hcellof i
      refine hG.small (ρ / 64) (by linarith) (by linarith) (y i) f fun x hx => hf x fun h0 => hx ?_
      exact ⟨⟨l, hball i l hl x h0⟩, h0⟩
    have hsmall : θ * Real.sqrt Λ ≤ c₁ := by
      refine hθΛ.trans ?_
      rw [div_le_iff₀ hc₁] at u2
      calc Cg * Cn * (ρ * u) ≤ u * c₁ * (ρ * u) := mul_le_mul_of_nonneg_right u2 (by positivity)
        _ = c₁ * (ρ * u ^ 2) := by ring
        _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left pw2 hc₁.le
        _ = c₁ := mul_one _
    obtain ⟨F, e, c, h1, h2⟩ := H N (Option κ) h (ρ / 64) θ y V hh h8 (by linarith)
      (by linarith) hθ0 hsmall hsep hform
    have hη : K * θ * Real.sqrt Λ ≤ u⁻¹ := by
      rw [← one_div, le_div_iff₀ u0]
      calc K * θ * Real.sqrt Λ * u = K * (θ * Real.sqrt Λ) * u := by ring
        _ ≤ K * (Cg * Cn * (ρ * u)) * u := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hθΛ hK.le) u0.le
        _ = K * Cg * Cn * (ρ * u ^ 2) := by ring
        _ ≤ u * (ρ * u ^ 2) := mul_le_mul_of_nonneg_right u3 (by positivity)
        _ = ρ * u ^ 3 := by ring
        _ ≤ 1 := pw
    have hread : ∀ i l, y i ∈ cell l → IsReading h ρ C u⁻¹ (cell l) (e i) := by
      intro i l hi
      obtain ⟨⟨⟨Q', hQ', ⟨a, m₁, m₂, e0, i1, i2, i3, i4, i5, i6, i7, i8⟩, h3⟩, h4⟩, h5, h6⟩ :=
        (h1 i).2.2 (cell l) (hball i l hi)
      have a1 : ρ / C ≤ ρ / 64 / K := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hρ0.le (by positivity) hCK
      have a2 : K * (ρ / 64) ≤ C * ρ := by nlinarith
      refine ⟨⟨⟨Q', hQ', ⟨a, m₁, m₂, e0, i1, i2, i3, i4, a1.trans i5, i6.trans a2, a1.trans i7,
        i8.trans a2⟩, h3⟩, h4.trans ?_⟩, h5.trans hη, fun x hx z hz => a1.trans (h6 x hx z hz)⟩
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_div_iff₀ (by positivity) hρ0]
      nlinarith
    have hLs : (latForm h V)ᵀ = latForm h V := by
      ext x x'
      exact adapter_lat_symm h V x' x
    have hB := h2 (latForm h V) hLs fun _ _ _ _ => rfl
    have hFs : ∀ i x, F i x ≠ 0 → sdist h x (y i) ≤ ρ / 64 := fun i x hx => by
      by_contra h0
      refine hx ((h1 i).2.1 x fun h3 => h0 ?_)
      have h3 : sdist h x (y i) ≤ ρ / 64 / 2 := h3
      linarith
    have hc : ∀ i, |c i| ≤ K * (2 * Cn * u) := fun i =>
      (h1 i).1.trans (mul_le_mul_of_nonneg_left hΛ2 hK.le)
    have hen : ∀ i, Packet.latMass h (F i) ≤ D * (|c i| + 1) ∧ |F i (y i)| ≤ D * (|c i| + 1) := by
      intro i
      obtain ⟨l, hl⟩ := hcellof i
      refine HD N h ρ θ (c i) (cell l) (e i) (F i) V (y i) hh hhρ hρ1 (hboxC l hρ0) ?_ ?_ ?_ ?_ ?_
        (hform i (F i) fun x hx => ?_) hθ0 ?_
      · linarith
      · obtain ⟨h3, h4, h5⟩ := hread i l hl
        refine ⟨h3, h4.trans ?_, h5⟩
        rw [inv_le_comm₀ u0 (by norm_num)]
        linarith
      · intro x hx
        by_contra h0
        exact hx (hball i l hl x (hFs i x h0))
      · intro x
        have h3 := congrFun (congrFun hB.eqn x) i
        rw [Matrix.mul_apply, Matrix.sub_apply] at h3
        simp only [Matrix.of_apply, adapter_lat_apply, hopping, add_mul, ite_mul, zero_mul,
          neg_mul, one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
        have h4 : ((h ^ 2 * (Packet.latLap h (F i) x + V x * F i x) : ℝ) : ℂ) =
            ((if x = y i then 1 else 0 : ℝ) : ℂ) - ((h ^ 2 * e i x : ℝ) : ℂ) := by
          have h5 : h ^ 2 * (Packet.latLap h (F i) x + V x * F i x) =
              4 * F i x - (F i (x + (1, 0)) + F i (x - (1, 0)) + F i (x + (0, 1)) +
                F i (x - (0, 1))) + h ^ 2 * V x * F i x := by
            rw [Packet.latLap]
            field_simp
          have h6 : ((if x = y i then 1 else 0 : ℝ) : ℂ) = if x = y i then 1 else 0 := by
            split_ifs <;> simp
          rw [h5, h6, ← h3]
          push_cast
          ring
        exact_mod_cast h4
      · have h3 := congrFun (congrFun hB.const i) i
        rw [hB.value, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
          Matrix.mul_apply] at h3
        simp only [Matrix.transpose_apply, Matrix.of_apply] at h3
        have h4 : ((F i (y i) + Packet.latPair h (e i) (F i) : ℝ) : ℂ) = c i := by
          rw [← h3, Packet.latPair, Finset.mul_sum]
          push_cast
          rw [add_comm]
          exact congrArg (· + _) (Finset.sum_congr rfl fun x _ => by ring)
        exact_mod_cast h4.symm
      · by_contra h0
        exact hx (hFs i x h0)
      · calc θ * D = (Cg * D) * ρ / 64 := by rw [hθ]; ring
          _ ≤ u * ρ / 64 := by
            have := mul_le_mul_of_nonneg_right u5 hρ0.le
            linarith
          _ ≤ 1 := by linarith
    have hDc : ∀ i, D * (|c i| + 1) ≤ u ^ 2 := fun i => by
      calc D * (|c i| + 1) ≤ D * (K * (2 * Cn * u) + u) :=
            mul_le_mul_of_nonneg_left (add_le_add (hc i) u12) (by linarith)
        _ = D * (2 * K * Cn + 1) * u := by ring
        _ ≤ u * u := mul_le_mul_of_nonneg_right u4 u0.le
        _ = u ^ 2 := by ring
    refine ⟨e, F, c, hread, fun _ _ h0 => absurd h0.symm hρh, fun i => ⟨?_, ?_, ?_, ?_⟩,
      fun i x hx => ⟨by linarith, hFs i x hx, ?_⟩, fun S A hA hloc => ?_⟩
    · refine le_trans ?_ (hDc i)
      nlinarith [abs_nonneg (c i)]
    · exact (hen i).2.trans (hDc i)
    · exact (hen i).1.trans (hDc i)
    · obtain ⟨l, hl⟩ := hcellof i
      exact (hread i l hl).mass
    · obtain ⟨l, hl⟩ := hcellof i
      exact ⟨l, hball i l hl x (hFs i x hx)⟩
    · have h3 := adapter_restrict hB hA S fun i hi x hx x' =>
        hloc i hi x x' fun l hl => hball i l hl x (hFs i x fun h0 => hx (by
          simp only [Matrix.of_apply, h0, Complex.ofReal_zero]))
      convert h3 using 1
      · ext x i
        simp only [colC, Matrix.map_apply, Matrix.of_apply, apply_ite Complex.ofReal,
          Complex.ofReal_one, Complex.ofReal_zero, hy]
      · ext x i
        simp only [colC, Matrix.map_apply, Matrix.of_apply, apply_ite Complex.ofReal,
          Complex.ofReal_zero]
      · ext x i
        simp only [colC, Matrix.map_apply, Matrix.of_apply, apply_ite Complex.ofReal,
          Complex.ofReal_zero]
      · funext i
        simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, hy]
      · funext i
        simp only [apply_ite Complex.ofReal, Complex.ofReal_zero]
  · -- the literal regime
    subst hρ
    have hρ0 := hh
    have h2 : (ρ ^ 2) * (ρ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hmass : ∀ z : Site N,
        Packet.latMass ρ (fun x => if x = z then (ρ ^ 2)⁻¹ else 0) ≤ (C / ρ) ^ 2 := fun z => by
      have h3 : Packet.latMass ρ (fun x => if x = z then (ρ ^ 2)⁻¹ else 0) = 1 / ρ ^ 2 := by
        simp only [Packet.latMass, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        field_simp
      rw [h3, div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    refine ⟨fun i x => if x = y i then (ρ ^ 2)⁻¹ else 0, fun _ _ => 0, fun _ => 0,
      fun i l hi => ?_, fun _ _ _ _ _ => rfl, fun i => ⟨?_, ?_, ?_, hmass (y i)⟩,
      fun _ _ h0 => absurd rfl h0, fun S A hA _ => ?_⟩
    · have hyc : ∀ x, x ∈ cell l ↔ x = y i := fun x => by
        have h3 : y i = pos l := by
          have := hi
          rwa [hlit l, Finset.mem_singleton] at this
        rw [hlit l, Finset.mem_singleton, h3]
      refine ⟨⟨⟨cell l, Finset.Subset.refl _, hboxC l hh, fun x hx => ?_⟩, hmass (y i)⟩, ?_,
        fun x hx z hz => ?_⟩
      · exact ite_eq_right fun h0 => hx ((hyc x).2 h0)
      · have h3 : Packet.latPair ρ (fun x => if x = y i then (ρ ^ 2)⁻¹ else 0)
            (fun _ => 1) = 1 := by
          simp only [Packet.latPair, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact h2
        rw [h3, sub_self, abs_zero]
        positivity
      · have h3 : x = y i := by
          by_contra h0
          exact hx (ite_eq_right h0)
        rw [h3]
        refine le_trans ?_ (hmar i l hi z hz)
        exact div_le_div_of_nonneg_left hh.le (by norm_num) hC16
    · rw [abs_zero]; positivity
    · rw [abs_zero]; positivity
    · simp only [Packet.latMass, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
      positivity
    · have e1 : (colC (Matrix.of fun (x : Site N) (i : Option κ) =>
          if i ∈ S then (0 : ℝ) else 0)) = 0 := by
        ext x i
        simp [colC]
      have e2 : (Matrix.of fun (x : Site N) (i : Option κ) =>
          if i ∈ S then ρ ^ 2 * (if x = y i then (ρ ^ 2)⁻¹ else 0) else 0) =
          Matrix.of fun x i => if i ∈ S then if x = y i then 1 else 0 else 0 := by
        ext x i
        simp only [Matrix.of_apply, mul_ite, mul_zero, h2]
      have e3 : (diagonal fun i : Option κ => ((if i ∈ S then (0 : ℝ) else 0 : ℝ) : ℂ)) = 0 := by
        ext i j
        simp
      rw [e1, e2]
      refine ⟨hA, ?_, ?_, ?_⟩
      · rw [Matrix.mul_zero, sub_self]
      · rw [Matrix.transpose_zero, Matrix.zero_mul, e3]
      · rw [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, e3]

/-- The response with the reading columns in terms of the response at the sites, for the columns of
a layout, with the loss `(1 + n u / h) (1 + 2 C n u / ρ)` of the bound of the inverse. -/
private lemma adapter_core {C u h ρ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : ι → Site N} {e F : ι → Site N → ℝ} {c : ι → ℝ} (hC : 0 ≤ C)
    (hu : 2 ≤ u) (hh : 0 < h) (hρ : 0 < ρ)
    (hb : ∀ i, |c i| ≤ u ^ 2 ∧ |F i (y i)| ≤ u ^ 2 ∧ Packet.latMass h (F i) ≤ u ^ 2 ∧
        Packet.latMass h (e i) ≤ (C / ρ) ^ 2)
    {S : Finset ι} {A : Matrix (Site N) (Site N) ℂ}
    (hS : IsSubst A (colC (Matrix.of fun x i => if i ∈ S then if x = y i then 1 else 0 else 0))
          (colC (Matrix.of fun x i => if i ∈ S then h ^ 2 * e i x else 0))
          (colC (Matrix.of fun x i => if i ∈ S then F i x else 0))
          (fun i => ((if i ∈ S then F i (y i) else 0 : ℝ) : ℂ))
          fun i => ((if i ∈ S then c i else 0 : ℝ) : ℂ))
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ u ^ (-5 : ℝ)) {R : ℝ} (hR : 1 ≤ R) {q : Site N → ℂ}
    (hq : ∀ i ∈ S, ∀ x, F i x ≠ 0 → q x = 0)
    (hcap : InvLe (arrA A (Matrix.of fun x i => if i ∈ S then if x = y i then 1 else 0 else 0) z)
      R) :
    let B : Matrix (Site N) ι ℝ :=
      Matrix.of fun x i => if i ∈ S then if x = y i then 1 else 0 else 0
    let J : Matrix (Site N) ι ℝ := Matrix.of fun x i => if i ∈ S then h ^ 2 * e i x else 0
    let w := hatZ (fun i => ((if i ∈ S then c i else 0 : ℝ) : ℂ)) z
    InvLe (arrA A J w) (R * ((1 + Fintype.card ι * (u / h)) *
        (1 + 2 * C * Fintype.card ι * (u / ρ)))) ∧
      (∀ x, (∀ i ∈ S, F i x = 0) → (arrG A J w *ᵥ q) x = (arrG A B z *ᵥ q) x) ∧
      ∀ j, arrR A J w q j = (1 + ((if j ∈ S then c j else 0 : ℝ) : ℂ) * z j) * arrR A B z q j := by
  intro B J w
  have u0 : 0 < u := by linarith
  have h5 : u ^ 2 * u ^ (-5 : ℝ) ≤ 1 / 2 := by
    have h1 : u ^ 2 * u ^ (-5 : ℝ) = u ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add u0]
      norm_num
    rw [h1, Real.rpow_neg u0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
    refine inv_anti₀ two_pos ?_
    nlinarith [pow_le_pow_left₀ (by norm_num) hu 3]
  have hz1 : ∀ i, ‖z i‖ ≤ 1 := fun i => (hz i).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hc : ∀ i, |if i ∈ S then c i else 0| * ‖z i‖ ≤ 1 / 2 ∧
      |if i ∈ S then F i (y i) else 0| * ‖z i‖ ≤ 1 / 2 := fun i => by
    have key : ∀ r : ℝ, |r| ≤ u ^ 2 → |r| * ‖z i‖ ≤ 1 / 2 := fun r hr =>
      (mul_le_mul hr (hz i) (norm_nonneg _) (sq_nonneg u)).trans h5
    split_ifs
    · exact ⟨key _ (hb i).1, key _ (hb i).2.1⟩
    · simp
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0
  have hcount : ∀ (G : ι → ℝ) (r : ℝ), (∀ i, G i ≤ r ^ 2) → ∑ i, G i ≤ (Real.sqrt n * r) ^ 2 := by
    intro G r hG
    rw [mul_pow, hsn, hn, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hG i
  have hBs : ∑ i, ∑ x, B x i ^ 2 ≤ (Real.sqrt n * 1) ^ 2 := by
    refine hcount _ _ fun i => ?_
    simp only [B, Matrix.of_apply]
    split_ifs
    · simp
    · simp
  have hJs : ∑ i, ∑ x, J x i ^ 2 ≤ (Real.sqrt n * (h * (C / ρ))) ^ 2 := by
    refine hcount _ _ fun i => ?_
    simp only [J, Matrix.of_apply]
    split_ifs
    · have h1 : ∑ x, (h ^ 2 * e i x) ^ 2 = h ^ 2 * Packet.latMass h (e i) := by
        simp only [Packet.latMass, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h1, mul_pow]
      exact mul_le_mul_of_nonneg_left (hb i).2.2.2 (sq_nonneg h)
    · simp only [zero_pow two_ne_zero, Finset.sum_const_zero]
      positivity
  have hFs : ∑ i, ∑ x, (Matrix.of fun (x : Site N) i => if i ∈ S then F i x else 0) x i ^ 2 ≤
      (Real.sqrt n * (u / h)) ^ 2 := by
    refine hcount _ _ fun i => ?_
    simp only [Matrix.of_apply]
    split_ifs
    · have h1 := (hb i).2.2.1
      rw [Packet.latMass] at h1
      rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
      exact h1
    · simp only [zero_pow two_ne_zero, Finset.sum_const_zero]
      positivity
  have hq0 : (colC (Matrix.of fun (x : Site N) i => if i ∈ S then F i x else 0))ᵀ *ᵥ q = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [Matrix.transpose_apply, colC, Matrix.map_apply, Matrix.of_apply]
    by_cases hi : i ∈ S
    · by_cases h0 : F i x = 0
      · rw [ite_eq_left hi, h0, Complex.ofReal_zero, zero_mul]
      · rw [hq i hi x h0, mul_zero]
    · rw [ite_eq_right hi, Complex.ofReal_zero, zero_mul]
  obtain ⟨-, r2, r3⟩ := site_response hS (isUnit_iff_ne_zero.1 hcap.1) hc hq0
  refine ⟨?_, fun x hx => ?_, r3⟩
  · have h1 := adapter_loss hS hc (by positivity) (by positivity) (by positivity) zero_le_one
      (by linarith) hBs hJs hFs hz1 hcap
    refine ⟨h1.1, adapter_op_mono (le_of_eq ?_) h1.2⟩
    have e1 : Real.sqrt n * (u / h) * 1 * (Real.sqrt n * 1) = n * (u / h) := by
      linear_combination (u / h) * hsn
    have e2 : Real.sqrt n * (h * (C / ρ)) * (2 * 1) * (Real.sqrt n * (u / h)) =
        2 * C * n * (u / ρ) := by
      have h2 : h * (C / ρ) * (u / h) = C * (u / ρ) := by field_simp
      linear_combination (2 * (h * (C / ρ) * (u / h))) * hsn + 2 * n * h2
    rw [e1, e2]
    ring
  · have h1 := r2 (Pi.single x 1) (by
      funext i
      simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, Matrix.transpose_apply,
        Matrix.of_apply, Pi.zero_apply]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, hx i hi, smul_zero]
      · rw [ite_eq_right hi, smul_zero])
    have h2 : (fun x' => ((Pi.single x 1 : Site N → ℝ) x' : ℂ)) = Pi.single x 1 := by
      funext x'
      by_cases h0 : x' = x
      · subst h0; simp
      · simp [h0]
    rw [arrV, arrV, h2, single_dotProduct, single_dotProduct, one_mul, one_mul] at h1
    exact h1

/-- The loss is at most `e^{(Cn + 1) u}`. -/
private lemma adapter_exp (C Cn : ℝ) (hC : 1 ≤ C) (hCn : 0 ≤ Cn) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ u h ρ n : ℝ, u₀ ≤ u → 0 < h → 0 < ρ → Real.exp (-(Cn * u)) ≤ h → u ^ (-(Cn + 20)) ≤ ρ →
      0 ≤ n → n ≤ u ^ Cn →
      (1 + (n + 1) * (u / h)) * (1 + 2 * C * (n + 1) * (u / ρ)) ≤ Real.exp ((Cn + 1) * u) := by
  have h1 := (isLittleO_rpow_exp_atTop (3 * Cn + 22)).bound (c := 1 / (15 * C)) (by positivity)
  obtain ⟨u₁, H⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max 2 u₁, le_max_left _ _, fun u h ρ n hu hh hρ hhu hρu hn0 hn => ?_⟩
  have u2 : 2 ≤ u := (le_max_left _ _).trans hu
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have h2 := H u ((le_max_right _ _).trans hu)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h2
  have p1 : 1 ≤ u ^ Cn := Real.one_le_rpow u1 hCn
  have p2 : 1 ≤ u ^ (Cn + 20) := Real.one_le_rpow u1 (by linarith)
  have a1 : 1 / h ≤ Real.exp (Cn * u) := by
    rw [div_le_iff₀ hh]
    have h3 := mul_le_mul_of_nonneg_left hhu (Real.exp_pos (Cn * u)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  have a2 : 1 / ρ ≤ u ^ (Cn + 20) := by
    rw [div_le_iff₀ hρ]
    have h3 := mul_le_mul_of_nonneg_left hρu (Real.rpow_pos_of_pos u0 (Cn + 20)).le
    rwa [← Real.rpow_add u0, add_neg_cancel, Real.rpow_zero] at h3
  have a3 : n + 1 ≤ 2 * u ^ Cn := by linarith
  have a4 : 1 ≤ Real.exp (Cn * u) := Real.one_le_exp (by positivity)
  have b1 : 1 + (n + 1) * (u / h) ≤ 3 * (u ^ Cn * u * Real.exp (Cn * u)) := by
    have h3 : (n + 1) * (u / h) ≤ 2 * u ^ Cn * (u * Real.exp (Cn * u)) := by
      refine mul_le_mul a3 ?_ (by positivity) (by positivity)
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left a1 u0.le
    have h4 : 1 ≤ u ^ Cn * u * Real.exp (Cn * u) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p1 u1) a4
    linarith
  have b2 : 1 + 2 * C * (n + 1) * (u / ρ) ≤ 5 * C * (u ^ Cn * u * u ^ (Cn + 20)) := by
    have h3 : 2 * C * (n + 1) * (u / ρ) ≤ 2 * C * (2 * u ^ Cn) * (u * u ^ (Cn + 20)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left a3 (by positivity)) ?_ (by positivity)
        (by positivity)
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left a2 u0.le
    have h4 : 1 ≤ C * (u ^ Cn * u * u ^ (Cn + 20)) := one_le_mul_of_one_le_of_one_le hC
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p1 u1) p2)
    linarith
  have e1 : u ^ (3 * Cn + 22) = (u ^ Cn * u) * (u ^ Cn * u * u ^ (Cn + 20)) := by
    have h3 : u ^ Cn * u = u ^ (Cn + 1) := by rw [Real.rpow_add u0, Real.rpow_one]
    rw [h3, ← Real.rpow_add u0, ← Real.rpow_add u0]
    ring_nf
  calc (1 + (n + 1) * (u / h)) * (1 + 2 * C * (n + 1) * (u / ρ))
      ≤ 3 * (u ^ Cn * u * Real.exp (Cn * u)) * (5 * C * (u ^ Cn * u * u ^ (Cn + 20))) :=
        mul_le_mul b1 b2 (by positivity) (by positivity)
    _ = u ^ (3 * Cn + 22) * (15 * C) * Real.exp (Cn * u) := by rw [e1]; ring
    _ ≤ Real.exp u * Real.exp (Cn * u) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp ((Cn + 1) * u) := by rw [← Real.exp_add]; ring_nf

/-! ### The two arrays -/

/-- The patch of readings of a square with pins at sites, §49.2 [sub:readings-2]: mesh, scale,
cells and potential are the given ones, and the constants `c_l`, `c₀` are at most `u²`. -/
structure IsReadings (C Cg Cn u M E ρ : ℝ) (cell : κ → Finset (Site N)) (X : Site N → ℝ)
    (p : Patch N κ) (c : κ → ℝ) (c₀ : ℝ) : Prop where
  /-- The square of §50. -/
  square : IsSquare C Cg Cn u u p
  /-- The mesh and the scale. -/
  scale : p.h = Real.sqrt (u / M) ∧ p.ρ = ρ
  /-- The cells. -/
  cells : p.cell = cell
  /-- The potential. -/
  pot : p.V = guardV p.h u (4 - E) X
  /-- The constants of the substitution. -/
  const : (∀ l, |c l| ≤ u ^ 2) ∧ |c₀| ≤ u ^ 2

omit [NeZero N] in
/-- The array with point columns adds the coefficients of the pins to the diagonal. -/
private lemma adapter_points {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Site N) (Site N) ℂ) (S : Finset ι) (y : ι → Site N) (z : ι → ℂ) (x x' : Site N) :
    arrA A (Matrix.of fun x i => if i ∈ S then if x = y i then 1 else 0 else 0) z x x' =
      A x x' + if x = x' then ∑ i, if i ∈ S then if x = y i then z i else 0 else 0 else 0 := by
  rw [adapter_arr_apply]
  refine congrArg (A x x' + ·) ?_
  by_cases hxx : x = x'
  · subst hxx
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.of_apply]
    split_ifs <;> simp
  · rw [ite_eq_right hxx]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.of_apply, Matrix.of_apply]
    by_cases h3 : x = y i
    · have h4 : ¬ x' = y i := fun h5 => hxx (h3.trans h5.symm)
      rw [ite_eq_right h4, ite_self, Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right h3, ite_self, Complex.ofReal_zero, zero_mul, zero_mul]

omit [DecidableEq κ] in
/-- A layout with its readings is a square of §50. -/
private lemma adapter_square {C Cg Cn u h ρ : ℝ} {cell : κ → Finset (Site N)} {pos : κ → Site N}
    {V : Site N → ℝ} {p : Patch N κ} (hC : 16 ≤ C) (hu : 8 ≤ u) (hh : 0 < h) (hh1 : h ≤ 1)
    (hmesh : Real.exp (-(Cn * u)) ≤ h) (hL : IsLayout u Cn h ρ cell pos)
    (hG : GuardOK Cg 1 h {x | ∃ l, x ∈ cell l} V) (ph : p.h = h) (pρ : p.ρ = ρ) (pV : p.V = V)
    (pc : p.cell = cell) (hread : ∀ l, IsReading h ρ C u⁻¹ (cell l) (p.e l))
    (hreado : ∀ l, 0 ∈ cell l → IsReading h ρ C u⁻¹ (cell l) p.o)
    (hlit : ∀ l, cell l = {pos l} → ρ = h →
      (∀ m x, p.e m x = if x = pos m then (h ^ 2)⁻¹ else 0) ∧
        ∀ x, p.o x = if x = 0 then (h ^ 2)⁻¹ else 0) :
    IsSquare C Cg Cn u u p := by
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 u1
  obtain ⟨l₀, h1, -⟩ := hL.centre
  have hreg : p.regionOf Finset.univ = {x | ∃ l, x ∈ cell l} := by
    ext x
    simp only [Patch.regionOf, Finset.mem_univ, true_and, Set.mem_ofPred_eq, pc]
  have hhρ : 0 < ρ ∧ h ≤ ρ ∧ ρ ≤ 1 := by
    rcases hL.regime with ⟨hρ, hhu, -⟩ | ⟨hρ, -⟩
    · rw [hρ]
      exact ⟨by positivity, hhu.trans (Real.rpow_le_rpow_of_exponent_le u1 (by norm_num)),
        Real.rpow_le_one_of_one_le_of_nonpos u1 (by norm_num)⟩
    · rw [hρ]
      exact ⟨hh, le_rfl, hh1⟩
  obtain ⟨hρ0, hhρ, hρ1⟩ := hhρ
  refine ⟨⟨by rw [ph]; exact hh, by rw [ph, pρ]; exact hhρ, by rw [pρ]; exact hρ1, ?_, fun l => ?_,
    ?_, fun l => ?_, ⟨l₀, ?_⟩, fun l x hx => ?_⟩, ?_, ⟨u1, le_rfl, ?_⟩, hL.card, ?_, fun x hx => ?_,
    fun x hx => ?_, ?_, ⟨l₀, ?_, ?_⟩, ?_⟩
  · rw [ph]
    linarith [hL.room]
  · rw [ph, pρ, pc]
    obtain ⟨a, m₁, m₂, e, i1, i2, i3, i4, i5, i6, i7, i8⟩ := hL.box l
    have a1 : ρ / C ≤ ρ / 4 := div_le_div_of_nonneg_left hρ0.le (by norm_num) (by linarith)
    have a2 : 4 * ρ ≤ C * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0.le
    exact ⟨a, m₁, m₂, e, i1, i2, i3, i4, a1.trans i5, i6.trans a2, a1.trans i7, i8.trans a2⟩
  · rw [pc]
    exact hL.disj
  · rw [ph, pρ, pc]
    exact hread l
  · rw [ph, pρ, pc]
    exact hreado l₀ h1
  · rw [pc] at hx
    have h2 := hL.upper l x hx
    have h3 := hL.room
    rw [sdist] at h2
    have h4 : h * (4 * (torusDist x 0 : ℝ)) < h * N := by linarith
    have h5 := lt_of_mul_lt_mul_left h4 hh.le
    exact_mod_cast h5
  · rw [hreg, ph, pV, div_self u0.ne', Real.sqrt_one]
    exact hG
  · calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ (20 / 19 : ℝ) := Real.rpow_le_rpow_of_exponent_le u1 (by norm_num)
  · rw [ph]
    exact hmesh
  · rw [hreg]
    rw [Patch.radOf, ph] at hx
    exact hL.lower x hx
  · rw [hreg] at hx
    obtain ⟨l, hl⟩ := hx
    rw [Patch.radOf, ph]
    exact hL.upper l x hl
  · rw [ph]
    exact hL.room
  · rw [pc]
    exact h1
  · rw [ph, pρ, pc]
    exact hreado l₀ h1
  · rcases hL.regime with ⟨hρ, hhu, -⟩ | ⟨hρ, hhu, hc⟩
    · exact Or.inl ⟨by rw [pρ, hρ], by rw [ph]; exact hhu⟩
    · obtain ⟨h2, h3⟩ := hlit l₀ (hc l₀) hρ
      have h4 : pos l₀ = 0 := by
        have h5 := h1
        rw [hc l₀, Finset.mem_singleton] at h5
        exact h5.symm
      refine Or.inr ⟨⟨by rw [pρ, ph, hρ], pos, fun l => by rw [pc, hc l], fun l x => ?_, l₀, h4,
        ?_⟩, by rw [ph]; exact hhu, ?_⟩
      · rw [h2, ph]
      · funext x
        rw [h2, h3, h4]
      · nlinarith

/-- The readings of a square and the response of the two arrays, (49.3) [eq:P67]: off the supports
the solutions with site pins and with readings agree, the central value changes by the factor
`1 - i c₀ σ`, and the bound of the inverse is lost by at most `e^{C' u}`. The first array has the
readings outside the radius `20 √u` only and may have any field and absorbers inside. The mesh is
at least `e^{-Cn u}`. -/
theorem exists_readings : ∀ Cg Cn : ℝ, 1 ≤ Cg → 7 ≤ Cn → ∃ C C' u₀ : ℝ, 1 ≤ C ∧
    ∀ (u M E ρ : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ]
    (cell : κ → Finset (Site N)) (pos : κ → Site N) (X : Site N → ℝ), u₀ ≤ u → u ≤ M →
    Real.log M ≤ 2 * Cn * u → let h := Real.sqrt (u / M)
    IsLayout u Cn h ρ cell pos → GuardOK Cg 1 h {x | ∃ l, x ∈ cell l} (guardV h u (4 - E) X) →
    ∃ (p : Patch N κ) (c : κ → ℝ) (c₀ : ℝ), IsReadings C Cg Cn u M E ρ cell X p c c₀ ∧
      ∀ (a : Site N → ℝ) (R : ℝ) (t : κ → ℝ) (x₀ : Site N), (∀ x, 0 ≤ a x) → 1 ≤ R →
      (∀ l, |t l| ≤ u ^ (-5 : ℝ)) → 80 * Real.sqrt u ≤ sdist h x₀ 0 →
      let z := pinC (hatPin c t)
      (∀ X₁ : Site N → ℝ, (∀ x, 20 * Real.sqrt u ≤ sdist h x 0 → X₁ x = X x) →
        (∀ l, IsOuter u h cell l → ∀ x ∈ cell l, a x = 0) →
        let v := shiftPot M X₁ pos (outerPins u h cell t)
        let T := p.cellsRing (20 * Real.sqrt u) (76 * Real.sqrt u)
        let Z := siteForm h (guardV h u (4 - E) X₁) a
        HasCap E R v a → p.IsExt T 0 Z ∧
          InvLe (arrA Z (p.colsOf T) z) (R * Real.exp (C' * u)) ∧
          ∀ y, (8 * h ≤ ρ → ∀ l, IsOuter u h cell l → ρ / 64 < sdist h y (pos l)) →
            (arrG Z (p.colsOf T) z *ᵥ srcVec a x₀) y = -star (srcCol E v a x₀ y)) ∧
      ((∀ l, ∀ x ∈ cell l, x ≠ 0 → a x = 0) → 0 < a 0 → a 0 ≤ u ^ (-5 : ℝ) →
        let v := shiftPot M X pos t
        let Z := cenForm p a c₀ (a 0)
        HasCap E R v a → p.IsExt Finset.univ (cenCoef c₀ (a 0)) Z ∧
          InvLe (arrA Z (p.colsOf Finset.univ) z) (R * Real.exp (C' * u)) ∧
          arrV Z (p.colsOf Finset.univ) z (srcVec a x₀) (fun x => p.h ^ 2 * p.o x) =
            -((1 - Complex.I * (c₀ * a 0 : ℝ)) * star (srcCol E v a x₀ 0))) := by
  intro Cg Cn hCg hCn
  obtain ⟨C, u₁, hC, H₁⟩ := adapter_cols Cg Cn hCg hCn
  obtain ⟨u₂, hu₂, H₂⟩ := adapter_exp C Cn (by linarith) (by linarith)
  refine ⟨C, Cn + 1, max 8 (max u₁ u₂), by linarith, ?_⟩
  intro u M E ρ N _ κ _ _ cell pos X hu huM hlog h hL hG
  simp only [max_le_iff] at hu
  obtain ⟨u8, hu1, hu2⟩ := hu
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have M0 : 0 < M := by linarith
  have hh : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hh1 : h ≤ 1 := Real.sqrt_le_one.2 ((div_le_one M0).2 huM)
  have hmesh : Real.exp (-(Cn * u)) ≤ h := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_natCast_mul, le_div_iff₀ M0]
    have h1 : M ≤ Real.exp (2 * Cn * u) := (Real.log_le_iff_le_exp M0).1 hlog
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (((2 : ℕ) : ℝ) * -(Cn * u))).le
    rw [← Real.exp_add, show ((2 : ℕ) : ℝ) * -(Cn * u) + 2 * Cn * u = 0 by push_cast; ring,
      Real.exp_zero] at h2
    linarith
  have hρ0 : 0 < ρ := by
    rcases hL.regime with ⟨hρ, -⟩ | ⟨hρ, -⟩
    · rw [hρ]; positivity
    · rw [hρ]; exact hh
  have hρu : u ^ (-(Cn + 20)) ≤ ρ := by
    rcases hL.regime with ⟨hρ, -⟩ | ⟨hρ, hhu, -⟩
    · rw [hρ]
      exact Real.rpow_le_rpow_of_exponent_le u1 (by linarith)
    · rw [hρ]
      exact (Real.rpow_le_rpow_of_exponent_le u1 (by linarith)).trans hhu
  obtain ⟨e, F, c, hread, hlit, hb, hF, hsub⟩ :=
    H₁ u h ρ N κ cell pos (guardV h u (4 - E) X) hu1 hh hh1 hmesh hL hG
  obtain ⟨p, ph, pρ, pV, pc, pe, po⟩ : ∃ p : Patch N κ, p.h = h ∧ p.ρ = ρ ∧
      p.V = guardV h u (4 - E) X ∧ p.cell = cell ∧ (∀ l, p.e l = e (some l)) ∧ p.o = e none :=
    ⟨⟨h, ρ, guardV h u (4 - E) X, cell, fun l => e (some l), e none⟩, rfl, rfl, rfl, rfl,
      fun _ => rfl, rfl⟩
  have hsq : IsSquare C Cg Cn u u p := by
    refine adapter_square hC u8 hh hh1 hmesh hL hG ph pρ pV pc (fun l => ?_) (fun l hl => ?_)
      fun l h1 h2 => ⟨fun m x => ?_, fun x => ?_⟩
    · rw [pe]
      exact hread (some l) l (hL.pin l).1
    · rw [po]
      exact hread none l hl
    · rw [pe, hlit l h1 h2]
      rfl
    · rw [po, hlit l h1 h2]
      rfl
  refine ⟨p, fun l => c (some l), c none, ⟨hsq, ⟨ph, pρ⟩, pc, by rw [ph]; exact pV,
    fun l => (hb (some l)).1, (hb none).1⟩, ?_⟩
  intro a R t x₀ ha hR ht hx₀ z
  -- the source is off the cells
  have hoff : ∀ l, x₀ ∉ cell l := fun l hl => by
    have h1 := hL.upper l x₀ hl
    have h2 : 0 < Real.sqrt u := Real.sqrt_pos.2 u0
    linarith
  have hsrc : ∀ i x, F i x ≠ 0 → srcVec a x₀ x = 0 := fun i x hx => by
    obtain ⟨-, -, l, hl⟩ := hF i x hx
    refine Pi.single_eq_of_ne (fun h0 => hoff l ?_) _
    rw [← h0]
    exact hl
  have hcard : (Fintype.card (Option κ) : ℝ) = (Fintype.card κ : ℝ) + 1 := by
    rw [Fintype.card_option]
    push_cast
    rfl
  have hloss : ∀ {A : Matrix (Site N) (Site N) ℂ}, InvLe A (R * ((1 + Fintype.card (Option κ) *
      (u / h)) * (1 + 2 * C * Fintype.card (Option κ) * (u / ρ)))) →
        InvLe A (R * Real.exp ((Cn + 1) * u)) := fun h1 => by
    refine ⟨h1.1, adapter_op_mono (mul_le_mul_of_nonneg_left ?_ (by linarith)) h1.2⟩
    rw [hcard]
    exact H₂ u h ρ _ hu2 hh hρ0 hmesh hρu (Nat.cast_nonneg _) hL.card
  have hhat : ∀ l, ((hatPin (fun l => c (some l)) t l : ℝ) : ℂ) =
      -(t l : ℂ) / (1 + (c (some l) : ℂ) * -(t l : ℂ)) := fun l => by
    rw [hatPin]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · -- the first array
    intro X₁ hX₁ hout v T Z hcap
    have hT : ∀ l, l ∈ T ↔ IsOuter u h cell l := fun l => by
      simp only [T, Patch.cellsRing, Finset.mem_filter, Finset.mem_univ, true_and, Patch.radOf,
        ph, pc, IsOuter]
      exact ⟨fun h1 x hx => (h1 x hx).1, fun h1 x hx => ⟨h1 x hx, hL.upper l x hx⟩⟩
    have hZ : ∀ x x', Z x x' = siteForm h (guardV h u (4 - E) X₁) a x x' := fun _ _ => rfl
    have hrow : ∀ l ∈ T, ∀ x ∈ cell l, ∀ x', Z x x' = latForm h (guardV h u (4 - E) X) x x' := by
      intro l hl x hx x'
      have h1 := (hT l).1 hl
      have h2 : guardV h u (4 - E) X₁ x = guardV h u (4 - E) X x := by
        rw [guardV, guardV, hX₁ x (h1 x hx)]
      rw [hZ, adapter_site_apply, hout l h1 x hx, adapter_lat_apply, adapter_lat_apply, h2,
        Complex.ofReal_zero, mul_zero, ite_self, sub_zero]
    set S : Finset (Option κ) := T.map Function.Embedding.some with hS
    have hSn : none ∉ S := by simp [hS]
    have hSs : ∀ l, some l ∈ S ↔ l ∈ T := fun l => by simp [hS]
    have hsym : Zᵀ = Z := by
      ext x x'
      exact adapter_site_symm h _ a x' x
    have hsubst := hsub S Z hsym fun i hi x x' hx => by
      rcases i with _ | l
      · exact absurd hi hSn
      · exact hrow l ((hSs l).1 hi) x (hx l (hL.pin l).1) x'
    set zz : Option κ → ℂ := fun i => i.elim 0 fun l => -(t l : ℂ) with hzz
    have hphys : ∀ x x', arrA Z (Matrix.of fun x i => if i ∈ S then
        if x = i.elim 0 pos then 1 else 0 else 0) zz x x' = -star
          (Anderson2D.Transmission.scatArg (Anderson2D.Sampling.torusHam N v) a E 0 x x') := by
      intro x x'
      have h1 := adapter_shifted (E := E) u0 M0 X₁ a
        (fun x => ∑ j, if pos j = x then outerPins u h cell t j else 0) x x'
      refine Eq.trans ?_ h1
      rw [adapter_points Z S (fun i => i.elim 0 pos) zz, sub_eq_add_neg]
      refine congrArg (Z x x' + ·) ?_
      by_cases hxx : x = x'
      · rw [ite_eq_left hxx, ite_eq_left hxx, Fintype.sum_option, ite_eq_right hSn, zero_add,
          Complex.ofReal_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [outerPins]
        by_cases h2 : IsOuter u h cell l
        · rw [ite_eq_left ((hSs l).2 ((hT l).2 h2)), ite_eq_left h2]
          by_cases h3 : x = pos l
          · refine (ite_eq_left h3).trans ?_
            rw [ite_eq_left h3.symm]
            rfl
          · refine (ite_eq_right h3).trans ?_
            rw [ite_eq_right (Ne.symm h3), Complex.ofReal_zero, neg_zero]
        · rw [ite_eq_right fun h3 => h2 ((hT l).1 ((hSs l).1 h3)), ite_eq_right h2, ite_self,
            Complex.ofReal_zero, neg_zero]
      · rw [ite_eq_right hxx, ite_eq_right hxx, neg_zero]
    have hcapB := (adapter_physical hphys).1 R hcap
    have hzn : ∀ i, ‖zz i‖ ≤ u ^ (-5 : ℝ) := by
      rintro (_ | l)
      · simp only [hzz, Option.elim, norm_zero]
        positivity
      · simp only [hzz, Option.elim, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact ht l
    obtain ⟨r1, r2, -⟩ := adapter_core (y := fun i : Option κ => i.elim 0 pos) (by linarith)
      (by linarith) hh hρ0 hb hsubst hzn hR (fun i _ => hsrc i) hcapB
    have harr : arrA Z (p.colsOf T) z = arrA Z (Matrix.of fun x i => if i ∈ S then
        h ^ 2 * e i x else 0) (hatZ (fun i => ((if i ∈ S then c i else 0 : ℝ) : ℂ)) zz) := by
      ext x x'
      rw [adapter_arr_apply, adapter_arr_apply, Fintype.sum_option]
      refine congrArg (Z x x' + ·) ?_
      simp only [Matrix.of_apply, ite_eq_right hSn, Complex.ofReal_zero, zero_mul, zero_add, hSs,
        Patch.colsOf, ph, pe]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ T
      · simp only [ite_eq_left hl, hatZ, hSs, z, pinC, hhat, hzz, Option.elim]
      · simp only [ite_eq_right hl, Complex.ofReal_zero, zero_mul]
    rw [← harr] at r1
    refine ⟨⟨adapter_passive (h := h) (V := guardV h u (4 - E) X₁) (g := fun _ => 0) (w := 0) ha
      le_rfl fun x x' => ?_,
      fun x hx x' => ?_⟩, hloss r1, fun x hx => ?_⟩
    · rw [hZ, zero_mul, add_zero]
    · obtain ⟨l, hl, hxl⟩ := hx
      rw [pc] at hxl
      rw [zero_mul, add_zero, ph, pV]
      exact hrow l hl x hxl x'
    · have h1 := r2 x fun i hi => by
        rcases i with _ | l
        · exact absurd hi hSn
        · by_contra h0
          obtain ⟨h2, h3, -⟩ := hF (some l) x h0
          exact absurd h3 (not_le.2 (hx h2 l ((hT l).1 ((hSs l).1 hi))))
      rw [arrG, harr]
      rw [arrG, arrG] at h1
      rw [h1]
      exact (adapter_physical hphys).2 x₀ x
  · -- the second array
    intro hin ha0 ha5 v Z hcap
    set A := siteForm h (guardV h u (4 - E) X) (Function.update a 0 0) with hA
    have hZ : ∀ x x', Z x x' = A x x' +
        cenCoef (c none) (a 0) * (h ^ 4 * e none x * e none x' : ℝ) := fun x x' => by
      simp only [Z, cenForm, Matrix.add_apply, Matrix.of_apply, ph, pV, po, hA]
    have hrow : ∀ l, ∀ x ∈ cell l, ∀ x', A x x' = latForm h (guardV h u (4 - E) X) x x' := by
      intro l x hx x'
      have h1 : Function.update a 0 0 x = 0 := by
        rw [Function.update_apply]
        split_ifs with h2
        · rfl
        · exact hin l x hx h2
      rw [hA, adapter_site_apply, h1, Complex.ofReal_zero, mul_zero, ite_self, sub_zero]
    obtain ⟨l₀, hl₀, -⟩ := hL.centre
    have hsym : Aᵀ = A := by
      ext x x'
      exact adapter_site_symm h _ _ x' x
    have hsubst := hsub Finset.univ A hsym fun i _ x x' hx => by
      rcases i with _ | l
      · exact hrow l₀ x (hx l₀ hl₀) x'
      · exact hrow l x (hx l (hL.pin l).1) x'
    set zz : Option κ → ℂ := fun i => i.elim (-(Complex.I * a 0)) fun l => -(t l : ℂ) with hzz
    have hphys : ∀ x x', arrA A (Matrix.of fun x i => if i ∈ (Finset.univ : Finset (Option κ)) then
        if x = i.elim 0 pos then 1 else 0 else 0) zz x x' = -star
          (Anderson2D.Transmission.scatArg (Anderson2D.Sampling.torusHam N v) a E 0 x x') := by
      intro x x'
      have h1 := adapter_shifted (E := E) u0 M0 X a
        (fun x => ∑ j, if pos j = x then t j else 0) x x'
      refine Eq.trans ?_ h1
      rw [adapter_points A Finset.univ (fun i => i.elim 0 pos) zz, hA, adapter_site_apply,
        adapter_site_apply]
      by_cases hxx : x = x'
      · simp only [ite_eq_left hxx, Finset.mem_univ, ite_true]
        rw [Fintype.sum_option]
        have h2 : (∑ l, if x = pos l then -(t l : ℂ) else 0) =
            -((∑ j, if pos j = x then t j else 0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases h3 : x = pos l
          · rw [ite_eq_left h3, ite_eq_left h3.symm]
          · rw [ite_eq_right h3, ite_eq_right (Ne.symm h3), Complex.ofReal_zero, neg_zero]
        have h4 : (if x = 0 then -(Complex.I * a 0) else 0) =
            Complex.I * (Function.update a 0 0 x : ℝ) - Complex.I * a x := by
          by_cases h0 : x = 0
          · rw [h0, ite_eq_left rfl, Function.update_self, Complex.ofReal_zero]
            ring
          · rw [ite_eq_right h0, Function.update_of_ne h0, sub_self]
        refine (congrArg₂ (fun r s => latForm h (guardV h u (4 - E) X) x x' -
          Complex.I * (Function.update a 0 0 x : ℝ) + (r + s)) h4 h2).trans ?_
        ring
      · simp only [ite_eq_right hxx]
        ring
    have hcapB := (adapter_physical hphys).1 R hcap
    have hzn : ∀ i, ‖zz i‖ ≤ u ^ (-5 : ℝ) := by
      rintro (_ | l)
      · simp only [hzz, Option.elim, norm_neg, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg ha0.le]
        exact ha5
      · simp only [hzz, Option.elim, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact ht l
    obtain ⟨r1, -, r3⟩ := adapter_core (y := fun i : Option κ => i.elim 0 pos) (by linarith)
      (by linarith) hh hρ0 hb hsubst hzn hR (fun i _ => hsrc i) hcapB
    have hcen : cenCoef (c none) (a 0) =
        -(Complex.I * a 0) / (1 + (c none : ℂ) * -(Complex.I * a 0)) := by
      rw [cenCoef]
      push_cast
      ring_nf
    have harr : arrA Z (p.colsOf Finset.univ) z = arrA A (Matrix.of fun x i =>
        if i ∈ (Finset.univ : Finset (Option κ)) then h ^ 2 * e i x else 0)
          (hatZ (fun i => ((if i ∈ (Finset.univ : Finset (Option κ)) then c i else 0 : ℝ) : ℂ))
            zz) := by
      ext x x'
      rw [adapter_arr_apply, adapter_arr_apply, Fintype.sum_option, hZ, add_assoc]
      refine congrArg (A x x' + ·) ?_
      simp only [Matrix.of_apply, Finset.mem_univ, ite_true, Patch.colsOf, ph, pe, hatZ, z, pinC,
        hhat, hzz, Option.elim, hcen]
      refine congrArg (· + _) ?_
      push_cast
      ring
    rw [← harr] at r1
    refine ⟨⟨adapter_cen_height p ha ha0.le, fun x hx x' => ?_⟩, hloss r1, ?_⟩
    · obtain ⟨l, -, hxl⟩ := hx
      rw [pc] at hxl
      rw [hZ, hrow l x hxl x', ph, pV, po]
    · have h1 := r3 none
      have h2 : arrV Z (p.colsOf Finset.univ) z (srcVec a x₀) (fun x => p.h ^ 2 * p.o x) =
          arrR A (Matrix.of fun x i => if i ∈ (Finset.univ : Finset (Option κ)) then
            h ^ 2 * e i x else 0) (hatZ (fun i => ((if i ∈ (Finset.univ : Finset (Option κ)) then
              c i else 0 : ℝ) : ℂ)) zz) (srcVec a x₀) none := by
        simp only [arrR, arrV, arrG, harr, ph, po, Matrix.of_apply, Finset.mem_univ, ite_true]
      rw [h2, h1]
      have h3 := (adapter_physical hphys).2 x₀ 0
      have h4 : arrR A (Matrix.of fun x i => if i ∈ (Finset.univ : Finset (Option κ)) then
          if x = i.elim 0 pos then 1 else 0 else 0) zz (srcVec a x₀) none =
            -star (srcCol E v a x₀ 0) := by
        rw [← h3, arrR, arrV, arrG, dotProduct, Finset.sum_eq_single 0]
        · simp
        · intro x _ hx
          simp [hx]
        · exact fun h5 => absurd (Finset.mem_univ _) h5
      rw [h4]
      simp only [Finset.mem_univ, ite_true, hzz, Option.elim]
      push_cast
      ring

end AndersonEdge.Screen
