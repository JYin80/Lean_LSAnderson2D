module

public import Anderson2D.Variation.VectorData
public import Anderson2D.Variation.Incident
public import Anderson2D.Profiles.Kernels

/-!
# The weighted transfer estimate, §41.2.2 [step:SB2], (41.11) [eq:SB6]

At every admissible physical state the copy generator raises the endpoint-weighted energy `𝓗`
by at least `c𝓡 − C𝓗` for arbitrary vector data, and on the experiment under the incident power
estimate (41.9) [eq:SB2] the time integral of `𝓡` is an `ε` fraction of the energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant


/-! ### The resolvent of a state and its modifications -/

section Resolvent

variable {N : ℕ} [NeZero N]

/-- The diagonal unit matrix `e_j e_jᵀ`. -/
def transfer_E (j : Site N) : Matrix (Site N) (Site N) ℂ :=
  Matrix.diagonal fun x => if x = j then (1 : ℂ) else 0

/-- The strengths with the extra absorption `ℓ` at `j`. -/
def transfer_bump (a : Site N → ℝ) (j : Site N) (ℓ : ℝ) : Site N → ℝ :=
  fun x => a x + if x = j then ℓ else 0

omit [NeZero N] in
/-- The argument is symmetric for a symmetric `H`. -/
private lemma tr_arg_transpose {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E : ℝ) : (scatArg H a E 0)ᵀ = scatArg H a E 0 := by
  simp only [scatArg, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.diagonal_transpose, ← Matrix.transpose_map, hH]

/-- The resolvent is symmetric. -/
private lemma tr_res_symm {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E : ℝ) (i k : Site N) : scatResolvent H a E 0 i k = scatResolvent H a E 0 k i := by
  have h : (scatResolvent H a E 0)ᵀ = scatResolvent H a E 0 := by
    rw [scatResolvent_eq, Matrix.transpose_nonsing_inv, tr_arg_transpose hH]
  rw [← Matrix.transpose_apply (scatResolvent H a E 0) k i, h]

omit [NeZero N] in
/-- The conjugate transpose of the argument adds `2i diag a`. -/
private lemma tr_star_arg {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E : ℝ) : star (scatArg H a E 0) =
      scatArg H a E 0 + (2 * Complex.I) • Matrix.diagonal fun x => ((a x : ℝ) : ℂ) := by
  ext x y
  simp only [scatArg, Matrix.star_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  have hxy : H y x = H x y := by rw [← Matrix.transpose_apply H x y, hH]
  by_cases h : x = y
  · subst h
    simp only [ite_true, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, map_one,
      Complex.conj_I]
    push_cast; ring
  · have h' : y ≠ x := fun e => h e.symm
    simp [h, h', hxy]

/-- The imaginary-part identity: `Im G_ii = Σ_k a_k |G_ik|²`. -/
private lemma tr_res_im {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ) (E : ℝ)
    (hK : IsUnit (scatArg H a E 0).det) (i : Site N) :
    (scatResolvent H a E 0 i i).im = ∑ k, a k * ‖scatResolvent H a E 0 i k‖ ^ 2 := by
  set M := scatArg H a E 0 with hM; set G := scatResolvent H a E 0 with hG
  have hGM : G = M⁻¹ := rfl
  have hstarU : IsUnit (star M).det := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]; exact hK.star
  have hstarG : star G = (star M)⁻¹ := by
    rw [hGM, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_nonsing_inv]
  have h1 : G * star M * star G = G := by
    rw [hstarG, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hstarU, Matrix.mul_one]
  have h2 : G * M * star G = star G := by
    rw [hGM, Matrix.nonsing_inv_mul _ hK, Matrix.one_mul]
  have h3 : G - star G =
      G * ((2 * Complex.I) • Matrix.diagonal fun x => ((a x : ℝ) : ℂ)) * star G := by
    calc G - star G = G * star M * star G - G * M * star G := by rw [h1, h2]
      _ = G * (star M - M) * star G := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by rw [hM, tr_star_arg hH a E, add_sub_cancel_left]
  have h4 := congrFun (congrFun h3 i) i
  simp only [Matrix.sub_apply, Matrix.star_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h4
  have h5 : ∑ k, G i k * (2 * Complex.I * ((a k : ℝ) : ℂ)) * star (G i k) =
      2 * Complex.I * ((∑ k, a k * ‖G i k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, mul_comm (G i k), mul_assoc, Complex.mul_conj']; ring
  rw [h5, Complex.star_def, Complex.sub_conj] at h4
  generalize (∑ k, a k * ‖G i k‖ ^ 2 : ℝ) = T at h4 ⊢
  have h6 := congrArg Complex.im h4; simp at h6; linarith

/-- `Im G_ii ≥ 0` for nonnegative strengths. -/
private lemma tr_res_im_nonneg {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (hK : IsUnit (scatArg H a E 0).det) (i : Site N) :
    0 ≤ (scatResolvent H a E 0 i i).im := by
  rw [tr_res_im hH a E hK]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (sq_nonneg _)

/-- `(transfer_E j * X) x y` picks row `j`. -/
private lemma tr_E_mul (j : Site N) (X : Matrix (Site N) (Site N) ℂ) (x y : Site N) :
    (transfer_E j * X) x y = if x = j then X x y else 0 := by
  rw [transfer_E, Matrix.diagonal_mul]
  split_ifs <;> simp

/-- The rank-one update: `(M + c e_je_jᵀ)⁻¹ = G − c/(1 + c G_jj) G e_j e_jᵀ G`. -/
private lemma tr_rank_one {M G : Matrix (Site N) (Site N) ℂ} (hMG : M * G = 1) (j : Site N)
    (c : ℂ) (hd : 1 + c * G j j ≠ 0) :
    (M + c • transfer_E j) * Matrix.of (fun x y => G x y - c / (1 + c * G j j) * G x j * G j y) =
        1 := by
  ext x y
  have hMGxy : ∀ x y, ∑ l, M x l * G l y = (1 : Matrix (Site N) (Site N) ℂ) x y := by
    intro x y; rw [← hMG, Matrix.mul_apply]
  rw [Matrix.add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, tr_E_mul,
    Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  have e1 : ∑ l, M x l * (c / (1 + c * G j j) * G l j * G j y) =
      c / (1 + c * G j j) * (∑ l, M x l * G l j) * G j y := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1, hMGxy, hMGxy]
  by_cases hx : x = j
  · subst hx
    simp only [Matrix.one_apply_eq, ite_true, smul_eq_mul]; field_simp; ring
  · simp [hx, Matrix.one_apply_ne hx]

/-- The rank-one update as the inverse. -/
private lemma tr_rank_one_inv {M : Matrix (Site N) (Site N) ℂ} (hM : IsUnit M.det) (j : Site N)
    (c : ℂ) (hd : 1 + c * M⁻¹ j j ≠ 0) :
    (M + c • transfer_E j)⁻¹ = Matrix.of (fun x y => M⁻¹ x y - c / (1 + c * M⁻¹ j j) * M⁻¹ x j *
      M⁻¹ j y) :=
  Matrix.inv_eq_right_inv (tr_rank_one (Matrix.mul_nonsing_inv M hM) j c hd)

/-- `e_je_jᵀ X e_je_jᵀ = X_jj e_je_jᵀ`. -/
private lemma tr_EXE (j : Site N) (X : Matrix (Site N) (Site N) ℂ) :
    transfer_E j * X * transfer_E j = X j j • transfer_E j := by
  ext x y
  simp only [transfer_E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hx : x = j <;> by_cases hy : y = j
  · subst hx; subst hy; simp
  · subst hx; simp [hy, Ne.symm hy]
  · simp [hx]
  · simp [hx]

/-- Invertibility of `M + c e_je_jᵀ` forces `1 + c G_jj ≠ 0`. -/
private lemma tr_rank_one_ne {M : Matrix (Site N) (Site N) ℂ} (hM : IsUnit M.det) (j : Site N)
    (c : ℂ) (hM' : IsUnit (M + c • transfer_E j).det) : 1 + c * M⁻¹ j j ≠ 0 := by
  intro h0; have hMG : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have h1 : (M + c • transfer_E j) * (M⁻¹ * transfer_E j) = 0 := by
    rw [Matrix.add_mul, ← Matrix.mul_assoc, hMG, Matrix.one_mul, Matrix.smul_mul,
      ← Matrix.mul_assoc, tr_EXE, smul_smul]
    have : transfer_E j + (c * M⁻¹ j j) • transfer_E j = (1 + c * M⁻¹ j j) • transfer_E j := by
      rw [add_smul, one_smul]
    rw [this, h0, zero_smul]
  have h2 : M⁻¹ * transfer_E j = 0 := by
    have := congrArg (fun X => (M + c • transfer_E j)⁻¹ * X) h1
    simp only [Matrix.mul_zero, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM',
      Matrix.one_mul] at this
    exact this
  have h3 : transfer_E j = 0 := by
    have := congrArg (fun X => M * X) h2
    simp only [← Matrix.mul_assoc, hMG, Matrix.one_mul, Matrix.mul_zero] at this; exact this
  have := congrFun (congrFun h3 j) j; simp [transfer_E] at this

omit [NeZero N] in
/-- The argument with extra absorption `ℓ` at `j`. -/
private lemma tr_arg_bump (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (j : Site N) (ℓ : ℝ) :
    scatArg H (transfer_bump a j ℓ) E 0 = scatArg H a E 0 + (-(Complex.I * ℓ)) • transfer_E j := by
  ext x y
  by_cases h : x = y
  · subst h
    by_cases hx : x = j
    · subst hx; simp [scatArg, transfer_bump, transfer_E]; ring
    · simp [scatArg, transfer_bump, transfer_E, hx]
  · simp [scatArg, transfer_bump, transfer_E, h]


/-- `F_j = (i + ℓ G_jj)⁻¹` for a matrix `G`. -/
def transfer_F (G : Matrix (Site N) (Site N) ℂ) (ℓ : ℝ) (j : Site N) : ℂ :=
  (Complex.I + (ℓ : ℂ) * G j j)⁻¹

/-- `i + ℓ G_jj ≠ 0` when `Im G_jj ≥ 0` and `ℓ ≥ 0`. -/
private lemma tr_F_den_ne {g : ℂ} {ℓ : ℝ} (hg : 0 ≤ g.im) (hℓ : 0 ≤ ℓ) :
    Complex.I + (ℓ : ℂ) * g ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; nlinarith

omit [NeZero N] in
/-- The extra absorption keeps the strengths nonnegative. -/
private lemma tr_bump_nonneg {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (j : Site N) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (x : Site N) : 0 ≤ transfer_bump a j ℓ x := by
  unfold transfer_bump
  split_ifs <;> linarith [ha x]

/-- The resolvent with extra absorption `ℓ` at `j`: `Ĝ = G − ℓ F_j G e_j e_jᵀ G`, and the
argument stays invertible. -/
private lemma tr_bump {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (hK : IsUnit (scatArg H a E 0).det) (j : Site N) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    IsUnit (scatArg H (transfer_bump a j ℓ) E 0).det ∧
        ∀ x y, scatResolvent H (transfer_bump a j ℓ) E 0 x y =
      scatResolvent H a E 0 x y - ℓ * transfer_F (scatResolvent H a E 0) ℓ j *
        scatResolvent H a E 0 x j * scatResolvent H a E 0 j y := by
  set M := scatArg H a E 0 with hM; set G := scatResolvent H a E 0 with hG
  have hGM : G = M⁻¹ := rfl; have him := tr_res_im_nonneg hH ha E hK j; rw [← hG] at him
  have hd : 1 + (-(Complex.I * ℓ)) * G j j ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; nlinarith
  have hR := tr_rank_one (Matrix.mul_nonsing_inv M hK) j (-(Complex.I * ℓ)) (by rwa [← hGM])
  rw [← tr_arg_bump] at hR
  refine ⟨Matrix.isUnit_det_of_right_inverse hR, fun x y => ?_⟩
  rw [scatResolvent_eq, Matrix.inv_eq_right_inv hR, Matrix.of_apply, ← hGM]
  have hF := tr_F_den_ne him hℓ
  have hc : -(Complex.I * ℓ) / (1 + -(Complex.I * ℓ) * G j j) = ℓ * transfer_F G ℓ j := by
    rw [transfer_F, ← div_eq_mul_inv, div_eq_div_iff hd hF]
    linear_combination (-(ℓ : ℂ)) * Complex.I_sq
  rw [hc]

omit [NeZero N] in
/-- `Ĝ_jk = i F_j G_jk` on the row of the extra absorption. -/
private lemma tr_bump_row {G : Matrix (Site N) (Site N) ℂ} {ℓ : ℝ} {j : Site N}
    (hden : Complex.I + (ℓ : ℂ) * G j j ≠ 0) (k : Site N) :
    G j k - ℓ * transfer_F G ℓ j * G j j * G j k = Complex.I * transfer_F G ℓ j * G j k := by
  rw [transfer_F]; field_simp; ring

/-- The entries of `S − 1 = 2i √a G √a`. -/
private lemma tr_S_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (k l : Site N) :
    (scatMatrix H a E 0 - 1) k l = 2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) *
      scatResolvent H a E 0 k l * ((Real.sqrt (a l) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- `W_kl = 4 a_k a_l |G_kl|²`. -/
private lemma tr_W (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x)
    (E : ℝ) (k l : Site N) :
    scatW (scatMatrix H a E 0) k l = 4 * a k * a l * ‖scatResolvent H a E 0 k l‖ ^ 2 := by
  rw [scatW, tr_S_sub_one]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (ha k), Real.sq_sqrt (ha l)]; ring

/-- `G_jj = B_jj/(2i a_j)` for `a_j > 0`. -/
private lemma tr_markG (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ} (E : ℝ) {j : Site N}
    (haj : 0 < a j) : markG (scatMatrix H a E 0) a j = scatResolvent H a E 0 j j := by
  rw [markG, tr_S_sub_one]
  have hs : ((Real.sqrt (a j) : ℝ) : ℂ) * ((Real.sqrt (a j) : ℝ) : ℂ) = (a j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt haj.le]
  have ha0 : (a j : ℂ) ≠ 0 := by exact_mod_cast haj.ne'
  rw [div_eq_iff (by simp [ha0, Complex.I_ne_zero])]
  linear_combination (2 * Complex.I * scatResolvent H a E 0 j j) * hs

/-- `𝓗 = Σ_j Σ_k 4 a_j a_k |Ĝ^{(j)}_jk|² r_jk²` with `Ĝ^{(j)}` the resolvent with extra
absorption `ℓ` at `j`. -/
private lemma tr_HH {F : Type*} [NormedAddCommGroup F] {H : Matrix (Site N) (Site N) ℝ}
    (hH : Hᵀ = H) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ)
    (hK : IsUnit (scatArg H a E 0).det) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (X : Site N → F) :
    markHH (scatMatrix H a E 0) a ℓ X = ∑ j, ∑ k, 4 * a j * a k *
      ‖scatResolvent H (transfer_bump a j ℓ) E 0 j k‖ ^ 2 * ‖X j - X k‖ ^ 2 := by
  unfold markHH rowEn
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tr_W H ha]; rcases (ha j).eq_or_lt with h0 | hpos
  · rw [← h0]; ring
  rw [(tr_bump hH ha E hK j hℓ).2, markM, markF, tr_markG H E hpos,
    tr_bump_row (tr_F_den_ne (tr_res_im_nonneg hH ha E hK j) hℓ), transfer_F]
  simp only [norm_mul, Complex.norm_I, one_mul, norm_inv]; ring

end Resolvent

/-! ### The closure of one copy -/

section Close

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- Closing the copy `(i, k₀)` leaves `n_x` unchanged at every `x ≠ i`. -/
private lemma tr_openCount_of_ne {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : openCount (insert (i, k₀) A) x = openCount A x := by
  unfold openCount; congr 1; ext k; simp [h]

omit [NeZero N] in
/-- Closing the open copy `(i, k₀)` lowers `n_i` by one. -/
private lemma tr_openCount_self {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) : openCount (insert (i, k₀) A) i + 1 = openCount A i := by
  unfold openCount
  have h : (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ insert (i, k₀) A) =
      (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      Prod.mk.injEq, true_and]
    tauto
  rw [h]
  exact Finset.card_erase_add_one (by simpa using ha)

omit [NeZero N] in
/-- The strengths after the closure of `(i, k₀)`: `a' = a − σ_i β e_i`. -/
private lemma tr_absorb_close (σ : Site N → ℝ) (τ : ℝ) {A : Finset (Site N × Fin ncp)}
    {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) (x : Site N) :
    physAbsorb σ τ (insert (i, k₀) A) x =
      physAbsorb σ τ A x - if x = i then σ i * copyBeta τ ncp else 0 := by
  unfold physAbsorb copyT
  by_cases hx : x = i
  · subst hx
    have h : (openCount A x : ℝ) = (openCount (insert (x, k₀) A) x : ℝ) + 1 := by
      exact_mod_cast (tr_openCount_self ha).symm
    rw [h]; simp only [ite_true]; ring
  · rw [tr_openCount_of_ne k₀ hx]
    simp [hx]

omit [NeZero N] in
/-- The Hamiltonian after the closure of `(i, k₀)` with shift `z`. -/
private lemma tr_ham_close (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physHam H σ (insert (i, k₀) A) (Function.update y (i, k₀) z) =
      physHam H σ A y + Matrix.diagonal fun x => if x = i then σ i * z else 0 := by
  unfold physHam; rw [add_assoc, Matrix.diagonal_add]; congr 2
  funext x
  have hk : ∀ k : Fin ncp, (if (x, k) ∈ insert (i, k₀) A then
      σ x * Function.update y (i, k₀) z (x, k) else 0) =
      (if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if k = k₀ then (if x = i then σ x * z else 0) else 0 := by
    intro k
    by_cases hx : x = i
    · subst hx
      by_cases hkk : k = k₀
      · subst hkk
        simp [ha]
      · simp [hkk]
    · simp [hx]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx]

omit [NeZero N] in
/-- Adding the shift `t` and removing the strength `s` at `i` adds `(t + is) e_ie_iᵀ`. -/
private lemma tr_arg_shift (H : Matrix (Site N) (Site N) ℝ) (b : Site N → ℝ) (E : ℝ)
    (i : Site N) (t s : ℝ) :
    scatArg (H + Matrix.diagonal fun x => if x = i then t else 0)
        (fun x => b x - if x = i then s else 0) E 0 =
      scatArg H b E 0 + ((t : ℂ) + (s : ℂ) * Complex.I) • transfer_E i := by
  ext x y
  by_cases h : x = y
  · subst h
    by_cases hx : x = i
    · subst hx; simp [scatArg, transfer_E]; ring
    · simp [scatArg, transfer_E, hx]
  · simp [scatArg, transfer_E, h]

omit [NeZero N] in
/-- The argument with extra absorption at `j` after the closure of `(i, k₀)` with shift `z`. -/
private lemma tr_arg_close (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (τ : ℝ)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (z E : ℝ) (j : Site N) (ℓ : ℝ) :
    scatArg (physHam H σ (insert (i, k₀) A) (Function.update y (i, k₀) z))
        (transfer_bump (physAbsorb σ τ (insert (i, k₀) A)) j ℓ) E 0 =
      scatArg (physHam H σ A y) (transfer_bump (physAbsorb σ τ A) j ℓ) E 0 +
        (((σ i * z : ℝ) : ℂ) + ((σ i * copyBeta τ ncp : ℝ) : ℂ) * Complex.I) • transfer_E i := by
  rw [tr_ham_close H σ ha y z, ← tr_arg_shift]; congr 1
  funext x
  unfold transfer_bump; rw [tr_absorb_close σ τ ha x]; ring

/-- `w/(1 + w g) = −2iσβ γ` with `γ = z/(1 − (1 + 2iβσg) z)`, `z = (y + iβ)/(y − iβ)` and
`w = σ(y + iβ)`. -/
private lemma tr_gamma {σ β : ℝ} (hβ : 0 < β) (y : ℝ) (g : ℂ) :
    (((σ * y : ℝ) : ℂ) + ((σ * β : ℝ) : ℂ) * Complex.I) /
        (1 + (((σ * y : ℝ) : ℂ) + ((σ * β : ℝ) : ℂ) * Complex.I) * g) =
      -(2 * Complex.I * ((σ * β : ℝ) : ℂ)) *
        closeGamma (1 + 2 * Complex.I * (β : ℂ) * ((σ : ℂ) * g)) (closePhase β y) := by
  have hy : (y : ℂ) - (β : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hkey : 1 - (1 + 2 * Complex.I * (β : ℂ) * ((σ : ℂ) * g)) *
      (((y : ℂ) + (β : ℂ) * Complex.I) / ((y : ℂ) - (β : ℂ) * Complex.I)) =
      -(2 * Complex.I * β) * (1 + (((σ * y : ℝ) : ℂ) + ((σ * β : ℝ) : ℂ) * Complex.I) * g) /
        ((y : ℂ) - (β : ℂ) * Complex.I) := by
    rw [mul_div_assoc', one_sub_div hy]; congr 1; push_cast; ring
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  rw [closeGamma, closePhase, hkey]; push_cast; field_simp

end Close

/-! ### The angular means under the truncated Cauchy law -/

section Angular

variable {χ : ℝ → ℝ}

/-- A cutoff is even: `χ(|y|) = χ(y)`. -/
private lemma trA_chi_abs (hχ : IsShiftCutoff χ) (y : ℝ) : χ |y| = χ y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, hχ.1]

/-- A cutoff vanishes on `|y| ≥ 1`. -/
private lemma trA_chi_eq_zero (hχ : IsShiftCutoff χ) {y : ℝ} (hy : 1 ≤ |y|) : χ y = 0 := by
  rcases hy.lt_or_eq with hy | hy
  · exact hχ.2.2.2.2 y hy
  obtain ⟨K, hK⟩ := hχ.2.1; by_contra hne; have hpos : 0 < |χ y| := abs_pos.2 hne
  set ε := |χ y| / (2 * ((K : ℝ) + 1)) with hε_def; have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hε : 0 < ε := by positivity
  have h1 : χ (y * (1 + ε)) = 0 := by
    apply hχ.2.2.2.2
    rw [abs_mul, ← hy, abs_of_pos (by linarith)]
    linarith
  have h2 := hK.dist_le_mul y (y * (1 + ε))
  rw [h1, Real.dist_eq, Real.dist_eq, sub_zero,
    show y - y * (1 + ε) = -(y * ε) by ring, abs_neg, abs_mul, ← hy, abs_of_pos hε, one_mul] at h2
  have h3 : (K : ℝ) * ε < |χ y| := by
    rw [hε_def, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- A cutoff takes values in `[0, 1]`. -/
private lemma trA_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  rw [← trA_chi_abs hχ y]; have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [trA_chi_eq_zero hχ (by rw [abs_of_nonneg h2]; linarith [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- A cutoff is measurable. -/
private lemma trA_chi_measurable (hχ : IsShiftCutoff χ) : Measurable χ := by
  obtain ⟨K, hK⟩ := hχ.2.1; exact hK.continuous.measurable

/-- The weight `χ(y/A)` is measurable. -/
private lemma trA_chiA_measurable (hχ : IsShiftCutoff χ) (A : ℝ) :
    Measurable fun y : ℝ => χ (y / A) :=
  (trA_chi_measurable hχ).comp (measurable_id.div_const A)

/-- `χ(y/A) = 1` for `|y| ≤ A/2`. -/
private lemma trA_chi_one (hχ : IsShiftCutoff χ) {A y : ℝ} (hA : 0 < A) (hy : |y| ≤ A / 2) :
    χ (y / A) = 1 := by
  apply hχ.2.2.2.1; rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]; linarith

/-- Integrals under the Cauchy law of positive scale against its density. -/
private lemma trA_cauchy_integral {b : NNReal} (hb : b ≠ 0) (f : ℝ → ℝ) :
    ∫ y, f y ∂(cauchyMeasure 0 b) = ∫ y, cauchyPDFReal 0 b y * f y := by
  rw [cauchyMeasure_of_scale_ne_zero 0 hb,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; ext y; rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hb y).le, smul_eq_mul]

/-- The Cauchy mass of `[-T, T]` is `(2/π) arctan(T/b)`. -/
private lemma trA_cauchy_core {b : NNReal} (hb : b ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ y, Set.indicator {y : ℝ | |y| ≤ T} (fun _ => (1 : ℝ)) y ∂(cauchyMeasure 0 b) =
      2 / Real.pi * Real.arctan (T / b) := by
  have hb0 : (0 : ℝ) < b := by positivity
  rw [trA_cauchy_integral hb]
  have hset : {y : ℝ | |y| ≤ T} = Set.Icc (-T) T := by
    ext y; simp [abs_le]
  have hfun : (fun y => cauchyPDFReal 0 b y * Set.indicator {y : ℝ | |y| ≤ T}
      (fun _ => (1 : ℝ)) y) = Set.indicator (Set.Icc (-T) T) (cauchyPDFReal 0 b) := by
    ext y; rw [hset]
    by_cases h : y ∈ Set.Icc (-T) T <;> simp [h]
  rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => Real.arctan (y / b) / Real.pi)]
  · simp only [neg_div, Real.arctan_neg]
    ring
  · intro y _
    have h1 := ((Real.hasDerivAt_arctan (y / b)).comp y
      ((hasDerivAt_id y).div_const (b : ℝ))).div_const Real.pi
    refine h1.congr_deriv ?_; rw [cauchyPDFReal_def, sub_zero]; field_simp; ring
  · exact (integrable_cauchyPDFReal 0).intervalIntegrable

/-- The Cauchy tail: `Pr(|y| > T) ≤ (2/π) b/T`. -/
private lemma trA_cauchy_tail (b : NNReal) {T : ℝ} (hT : 0 < T) :
    ∫ y, Set.indicator {y : ℝ | T < |y|} (fun _ => (1 : ℝ)) y ∂(cauchyMeasure 0 b) ≤
      2 / Real.pi * (b / T) := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, integral_dirac]; simp [not_lt.2 hT.le]
  have hfun : Set.indicator {y : ℝ | T < |y|} (fun _ => (1 : ℝ)) =
      fun y => 1 - Set.indicator {y : ℝ | |y| ≤ T} (fun _ => (1 : ℝ)) y := by
    ext y
    by_cases h : T < |y|
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have hmeas : MeasurableSet {y : ℝ | |y| ≤ T} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hfun, integral_sub (integrable_const _) ((integrable_const _).indicator hmeas),
    trA_cauchy_core hb hT.le, integral_const, probReal_univ, one_smul]
  have hb0 : (0 : ℝ) < b := by positivity
  have hinv := Real.arctan_inv_of_pos (div_pos hT hb0); rw [inv_div] at hinv
  have hle := Real.arctan_le_self (div_pos hb0 hT).le; have hπ := Real.pi_pos
  have : 1 - 2 / Real.pi * Real.arctan (T / b) = 2 / Real.pi * Real.arctan (b / T) := by
    rw [hinv]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- The weight `χ(y/A)` is integrable under the Cauchy law. -/
private lemma trA_chi_integrable (hχ : IsShiftCutoff χ) (A : ℝ) (b : NNReal) :
    Integrable (fun y => χ (y / A)) (cauchyMeasure 0 b) :=
  Integrable.of_bound (trA_chiA_measurable hχ A).aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (trA_chi_mem hχ _).1]; exact (trA_chi_mem hχ _).2)

/-- Integrals under the law (37.3): `∫ f dν = Z⁻¹ ∫ χ(y/A) f(y) dCauchy(0, b)`. -/
private lemma trA_shiftLaw_integral (hχ : IsShiftCutoff χ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : ℝ) (b : NNReal) (f : ℝ → E) :
    ∫ y, f y ∂(shiftLaw χ A b) =
      (angular_Z χ A b)⁻¹ • ∫ y, χ (y / A) • f y ∂(cauchyMeasure 0 b) := by
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A)) :=
    ENNReal.measurable_ofReal.comp (trA_chiA_measurable hχ A)
  have hZ : 0 ≤ angular_Z χ A b := integral_nonneg fun y => (trA_chi_mem hχ _).1
  unfold shiftLaw; simp only
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (trA_chi_integrable hχ A b)
      (ae_of_all _ fun y => (trA_chi_mem hχ _).1), ENNReal.toReal_inv]
  change (ENNReal.ofReal (angular_Z χ A b)).toReal⁻¹ • _ = _; rw [ENNReal.toReal_ofReal hZ]; congr 1
  congr 1; ext y; rw [ENNReal.toReal_ofReal (trA_chi_mem hχ _).1]

/-- The law (37.3) is a probability measure once `Z > 0`. -/
private lemma trA_isProb (hχ : IsShiftCutoff χ) {A : ℝ} {b : NNReal}
    (hZ : 0 < angular_Z χ A b) : IsProbabilityMeasure (shiftLaw χ A b) := by
  constructor; unfold shiftLaw
  simp only
  rw [smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (trA_chi_integrable hχ A b)
      (ae_of_all _ fun y => (trA_chi_mem hχ _).1), smul_eq_mul]
  change (ENNReal.ofReal (angular_Z χ A b))⁻¹ * ENNReal.ofReal (angular_Z χ A b) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top

/-- `Z ≥ 1 - (2/π)(2b/A)`. -/
private lemma trA_Z_ge (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : NNReal) :
    1 - 2 / Real.pi * (2 * b / A) ≤ angular_Z χ A b := by
  have hmeas : MeasurableSet {y : ℝ | A / 2 < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail := trA_cauchy_tail b (half_pos hA)
  rw [show (b : ℝ) / (A / 2) = 2 * b / A by field_simp] at htail
  have hle : ∀ y, 1 - Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => (1 : ℝ)) y ≤ χ (y / A) := by
    intro y
    by_cases hy : A / 2 < |y|
    · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | A / 2 < |y|} from hy), sub_self]
      exact (trA_chi_mem hχ _).1
    · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | A / 2 < |y|} from hy), sub_zero,
        trA_chi_one hχ hA (not_lt.1 hy)]
  have hint : Integrable (Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => (1 : ℝ)))
      (cauchyMeasure 0 b) := (integrable_const _).indicator hmeas
  calc 1 - 2 / Real.pi * (2 * b / A)
      ≤ 1 - ∫ y, Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => (1 : ℝ)) y
          ∂(cauchyMeasure 0 b) := by linarith
    _ = ∫ y, (1 - Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => (1 : ℝ)) y)
          ∂(cauchyMeasure 0 b) := by
        rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
    _ ≤ angular_Z χ A b :=
        integral_mono ((integrable_const _).sub hint) (trA_chi_integrable hχ A b) hle

/-- `|1 - z| ≤ 2b/|y|` for `z = (y + ib)/(y - ib)`. -/
private lemma trA_one_sub_phase {b : ℝ} (hb : 0 < b) {y : ℝ} (hy : y ≠ 0) :
    ‖1 - closePhase b y‖ ≤ 2 * b / |y| := by
  have hne : (y : ℂ) - b * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have heq : 1 - closePhase b y = -(2 * b * Complex.I) / ((y : ℂ) - b * Complex.I) := by
    rw [closePhase, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
  have hre : |y| ≤ ‖(y : ℂ) - b * Complex.I‖ := by
    have := Complex.abs_re_le_norm ((y : ℂ) - b * Complex.I)
    simpa using this
  have hypos : 0 < |y| := abs_pos.2 hy
  rw [heq, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hb, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_left (by positivity) hypos hre

/-- On the deleted arc `|y| > A/2`, with `s = 1 + 2ibG`, `|s| ≤ 1` and `A|G| ≥ 8`:
`|1 - sz| ≥ (3/2) b|G|`, so `|γ| ≤ 2/(3b|G|)`. -/
private lemma trA_gamma_arc {b A : ℝ} {G : ℂ} (hb : 0 < b) (hA : 0 < A)
    (hs1 : ‖1 + 2 * Complex.I * b * G‖ ≤ 1) (hAG : 8 ≤ A * ‖G‖) {y : ℝ} (hy : A / 2 < |y|) :
    ‖closeGamma (1 + 2 * Complex.I * b * G) (closePhase b y)‖ ≤ 2 / (3 * b * ‖G‖) := by
  set s : ℂ := 1 + 2 * Complex.I * b * G with hs_def; set z : ℂ := closePhase b y with hz_def
  have hGpos : 0 < ‖G‖ := by
    by_contra h; have h0 : ‖G‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, mul_zero] at hAG; norm_num at hAG
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at hy; linarith
  have hypos : 0 < |y| := abs_pos.2 hy0; have hz1 : ‖z‖ = 1 := norm_closePhase hb y
  have h1s : ‖1 - s‖ = 2 * b * ‖G‖ := by
    rw [hs_def, show (1 : ℂ) - (1 + 2 * Complex.I * b * G) = -(2 * b * Complex.I * G) by ring,
      norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb, Complex.norm_ofNat]
    ring
  have h1z : ‖1 - z‖ ≤ b * ‖G‖ / 2 := by
    refine (trA_one_sub_phase hb hy0).trans ?_
    rw [div_le_div_iff₀ hypos (by norm_num)]
    nlinarith [mul_pos hb hGpos]
  have hsz : ‖s * (1 - z)‖ ≤ b * ‖G‖ / 2 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans h1z
  have hden : 3 / 2 * (b * ‖G‖) ≤ ‖1 - s * z‖ := by
    have := norm_sub_le (1 - s * z) (s * (1 - z))
    rw [show 1 - s * z - s * (1 - z) = 1 - s by ring, h1s] at this
    linarith
  have hdpos : 0 < ‖1 - s * z‖ := lt_of_lt_of_le (by positivity) hden
  rw [closeGamma, norm_div, hz1, div_le_div_iff₀ hdpos (by positivity)]
  linarith

/-- The law (37.3) is a probability measure when `β/Λ ≤ 1/4`. -/
private lemma trA_prob (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hβΛ : β / Λ ≤ 1 / 4) : IsProbabilityMeasure (shiftLaw χ Λ β.toNNReal) := by
  refine trA_isProb hχ (lt_of_lt_of_le ?_ (trA_Z_ge hχ hΛ _)); rw [Real.coe_toNNReal _ hβ.le]
  have hπ := Real.pi_gt_three
  have h1 : 2 * β / Λ ≤ 1 / 2 := by rw [mul_div_assoc]; linarith
  have h2 : 2 / Real.pi * (2 * β / Λ) ≤ 2 / 3 * (1 / 2) := by
    have h3 : 2 / Real.pi ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h4 : 0 ≤ 2 * β / Λ := by positivity
    calc 2 / Real.pi * (2 * β / Λ) ≤ 2 / 3 * (2 * β / Λ) := by gcongr
      _ ≤ 2 / 3 * (1 / 2) := by gcongr
  linarith

/-- `|1 + 2iβg|² = 1 − 4β(Im g − β|g|²)`. -/
private lemma trA_norm_sq (β : ℝ) (g : ℂ) :
    ‖1 + 2 * Complex.I * β * g‖ ^ 2 = 1 - 4 * β * (g.im - β * ‖g‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The aperture `ϖ = 4β(Im g − β|g|²)`. -/
private lemma trA_aperture (β : ℝ) (g : ℂ) :
    closeAperture (1 + 2 * Complex.I * β * g) = 4 * β * (g.im - β * ‖g‖ ^ 2) := by
  rw [closeAperture, trA_norm_sq]; ring

/-- `|1 + 2iβg| < 1` when `2β|g|² ≤ Im g` and `g ≠ 0`. -/
private lemma trA_norm_lt {β : ℝ} (hβ : 0 < β) {g : ℂ} (hg : 2 * β * ‖g‖ ^ 2 ≤ g.im)
    (hg0 : g ≠ 0) : ‖1 + 2 * Complex.I * β * g‖ < 1 := by
  have h1 : ‖1 + 2 * Complex.I * β * g‖ ^ 2 < 1 := by
    rw [trA_norm_sq]; have : 0 < ‖g‖ := norm_pos_iff.2 hg0
    nlinarith [mul_pos hβ (mul_pos hβ (pow_pos this 2))]
  nlinarith [norm_nonneg (1 + 2 * Complex.I * β * g)]

/-- `|γ| ≤ 1/(1 − |s|)` for `|s| < 1`. -/
private lemma trA_gamma_le {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : ‖s‖ < 1) (y : ℝ) :
    ‖closeGamma s (closePhase β y)‖ ≤ 1 / (1 - ‖s‖) := by
  have hz1 : ‖closePhase β y‖ = 1 := norm_closePhase hβ y
  have hden : 1 - ‖s‖ ≤ ‖1 - s * closePhase β y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (s * closePhase β y)
    rw [norm_one, norm_mul, hz1, mul_one] at this; exact this
  rw [closeGamma, norm_div, hz1]
  exact one_div_le_one_div_of_le (by linarith) hden

/-- `γ` is measurable in the shift. -/
private lemma trA_gamma_meas (β : ℝ) (s : ℂ) :
    Measurable fun y : ℝ => closeGamma s (closePhase β y) := by
  unfold closeGamma closePhase
  fun_prop

/-- `γ` is integrable for `|s| < 1` under a finite law. -/
private lemma trA_gamma_int {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : ‖s‖ < 1) (ν : Measure ℝ)
    [IsFiniteMeasure ν] : Integrable (fun y => closeGamma s (closePhase β y)) ν :=
  Integrable.of_bound (trA_gamma_meas β s).aestronglyMeasurable _
    (ae_of_all _ (trA_gamma_le hβ hs))

/-- `|γ|²` is integrable for `|s| < 1` under a finite law. -/
private lemma trA_gamma_sq_int {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : ‖s‖ < 1) (ν : Measure ℝ)
    [IsFiniteMeasure ν] : Integrable (fun y => ‖closeGamma s (closePhase β y)‖ ^ 2) ν := by
  refine Integrable.of_bound ((trA_gamma_meas β s).norm.pow_const 2).aestronglyMeasurable
    ((1 / (1 - ‖s‖)) ^ 2) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (trA_gamma_le hβ hs y) 2

/-- `γ(s') − γ(s) = (s' − s) γ(s) γ(s')` on the unit circle for `|s|, |s'| < 1`. -/
private lemma trA_gamma_sub {β : ℝ} (hβ : 0 < β) {s s' : ℂ} (hs : ‖s‖ < 1) (hs' : ‖s'‖ < 1)
    (y : ℝ) : closeGamma s' (closePhase β y) - closeGamma s (closePhase β y) =
      (s' - s) * closeGamma s (closePhase β y) * closeGamma s' (closePhase β y) := by
  have hz1 : ‖closePhase β y‖ = 1 := norm_closePhase hβ y
  have hd : ∀ t : ℂ, ‖t‖ < 1 → 1 - t * closePhase β y ≠ 0 := by
    intro t ht h
    have h1 : t * closePhase β y = 1 := by linear_combination -h
    have := congrArg norm h1; rw [norm_mul, hz1, mul_one, norm_one] at this; linarith
  have h1 := hd s hs; have h2 := hd s' hs'
  have h1' : 1 - closePhase β y * s ≠ 0 := by rwa [mul_comm]
  have h2' : 1 - closePhase β y * s' ≠ 0 := by rwa [mul_comm]
  unfold closeGamma; field_simp; ring

/-- The aperture identity `ϖ 𝖤|γ|² = 1 + 2 Re(s μ)` for `|s| < 1`. -/
private lemma trA_aperture_id {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : ‖s‖ < 1) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    closeAperture s * ∫ y, ‖closeGamma s (closePhase β y)‖ ^ 2 ∂ν =
      1 + 2 * (s * closeMean ν β s).re := by
  have hpt : ∀ y, closeAperture s * ‖closeGamma s (closePhase β y)‖ ^ 2 =
      1 + 2 * (s * closeGamma s (closePhase β y)).re := by
    intro y; have hz1 : ‖closePhase β y‖ = 1 := norm_closePhase hβ y
    set z := closePhase β y with hz; set w := s * z with hwdef
    have hw : ‖w‖ = ‖s‖ := by rw [hwdef, norm_mul, hz1, mul_one]
    have hd : 1 - w ≠ 0 := by
      intro h
      have h1 : w = 1 := by linear_combination -h
      rw [h1, norm_one] at hw; linarith
    have hn : 0 < ‖1 - w‖ := norm_pos_iff.2 hd
    have hre : (1 : ℝ) + 2 * (s * (z / (1 - w))).re = ((1 + w) / (1 - w)).re := by
      have hd' : 1 - s * z ≠ 0 := hd
      rw [show (1 + w) / (1 - w) = 1 + 2 * (s * (z / (1 - w))) by
        rw [hwdef]; field_simp; ring]
      simp
    have hn2 : ‖1 - w‖ ^ 2 = (1 - w).re ^ 2 + (1 - w).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [closeGamma, norm_div, hz1, closeAperture, div_pow, one_pow, ← hwdef, hre,
      Complex.div_re, Complex.normSq_apply, ← hw, hw2]
    have hpos : 0 < (1 - w).re ^ 2 + (1 - w).im ^ 2 := by rw [← hn2]; positivity
    rw [hn2]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] at hpos ⊢
    field_simp; ring
  have hμ : closeMean ν β s = ∫ y, closeGamma s (closePhase β y) ∂ν := by
    rw [closeMean, ite_eq_right_iff.2 (fun h => absurd h (ne_of_lt hs))]
  have hint : Integrable (fun y => 2 * (s * closeGamma s (closePhase β y)).re) ν := by
    refine Integrable.of_bound ((Complex.measurable_re.comp
      ((trA_gamma_meas β s).const_mul s)).const_mul 2).aestronglyMeasurable
      (2 * (‖s‖ * (1 / (1 - ‖s‖)))) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    have h1 := Complex.abs_re_le_norm (s * closeGamma s (closePhase β y))
    have h2 : ‖s * closeGamma s (closePhase β y)‖ ≤ ‖s‖ * (1 / (1 - ‖s‖)) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (trA_gamma_le hβ hs y) (norm_nonneg _)
    linarith
  have h2 : ∫ y, (s * closeGamma s (closePhase β y)).re ∂ν = (s * closeMean ν β s).re := by
    rw [hμ, ← integral_const_mul]; exact integral_re ((trA_gamma_int hβ hs ν).const_mul s)
  rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hpt),
    integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_const_mul, h2]


/-- The facts on two roots with `32 b |G|² ≤ Im G`, `G ≠ 0` and `|G' − G| ≤ Im G/4`. -/
private lemma trA_roots {b : ℝ} (hb : 0 < b) {G G' : ℂ} {v : ℝ}
    (hG : 32 * b * ‖G‖ ^ 2 ≤ G.im) (hG' : 32 * b * ‖G'‖ ^ 2 ≤ G'.im) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1 / 4) (hGG : ‖G' - G‖ ≤ v * G.im) (hG0 : G ≠ 0) :
    0 < G.im ∧ 3 / 4 * G.im ≤ G'.im ∧ G' ≠ 0 ∧ ‖1 + 2 * Complex.I * b * G‖ < 1 ∧
      ‖1 + 2 * Complex.I * b * G'‖ < 1 ∧ 3 / 4 * ‖G‖ ≤ ‖G'‖ := by
  have hGpos : 0 < ‖G‖ := norm_pos_iff.2 hG0
  have hIm : 0 < G.im := lt_of_lt_of_le (by positivity) hG
  have hImle : G.im ≤ ‖G‖ := Complex.im_le_norm G
  have hdIm : |G'.im - G.im| ≤ v * G.im := by
    have := Complex.abs_im_le_norm (G' - G); rw [Complex.sub_im] at this; exact this.trans hGG
  have hIm' : 3 / 4 * G.im ≤ G'.im := by
    have := (abs_le.1 hdIm).1; nlinarith
  have hG'0 : G' ≠ 0 := by
    intro h; rw [h] at hIm'; simp at hIm'; linarith
  refine ⟨hIm, hIm', hG'0, trA_norm_lt hb (by nlinarith [sq_nonneg ‖G‖]) hG0,
    trA_norm_lt hb (by nlinarith [sq_nonneg ‖G'‖]) hG'0, ?_⟩
  have := norm_sub_norm_le G G'; rw [norm_sub_rev] at this; nlinarith

/-- The generic bound `|μ(G') − μ(G)| ≤ 2v` from `γ' − γ = (s' − s) γ γ'` and
`𝖤|γ|² ≤ 2/ϖ`. -/
private lemma trA_mu_gen {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {G G' : ℂ} {v : ℝ} (hG : 32 * b * ‖G‖ ^ 2 ≤ G.im) (hG' : 32 * b * ‖G'‖ ^ 2 ≤ G'.im)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 4) (hGG : ‖G' - G‖ ≤ v * G.im) (hG0 : G ≠ 0)
    (hΓ : ∫ y, ‖closeGamma (1 + 2 * Complex.I * b * G) (closePhase b y)‖ ^ 2 ∂ν ≤
      2 / closeAperture (1 + 2 * Complex.I * b * G))
    (hΓ' : ∫ y, ‖closeGamma (1 + 2 * Complex.I * b * G') (closePhase b y)‖ ^ 2 ∂ν ≤
      2 / closeAperture (1 + 2 * Complex.I * b * G')) :
    ‖∫ y, (closeGamma (1 + 2 * Complex.I * b * G') (closePhase b y) -
      closeGamma (1 + 2 * Complex.I * b * G) (closePhase b y)) ∂ν‖ ≤ 2 * v := by
  obtain ⟨hIm, hIm', -, hs, hs', -⟩ := trA_roots hb hG hG' hv0 hv1 hGG hG0
  set s := 1 + 2 * Complex.I * b * G with hs_def; set s' := 1 + 2 * Complex.I * b * G' with hs'_def
  have hϖ : 4 * b * (31 / 32 * G.im) ≤ closeAperture s := by
    rw [hs_def, trA_aperture]; nlinarith
  have hϖ' : 4 * b * (31 / 32 * (3 / 4 * G.im)) ≤ closeAperture s' := by
    rw [hs'_def, trA_aperture]; nlinarith
  have hss : ‖s' - s‖ ≤ 2 * b * (v * G.im) := by
    rw [hs_def, hs'_def, show 1 + 2 * Complex.I * b * G' - (1 + 2 * Complex.I * b * G) =
      2 * b * Complex.I * (G' - G) by ring, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, Complex.norm_ofNat, mul_one]
    exact mul_le_mul_of_nonneg_left hGG (by positivity)
  have hpt : ∀ y, ‖closeGamma s' (closePhase b y) - closeGamma s (closePhase b y)‖ ≤
      ‖s' - s‖ * ((‖closeGamma s (closePhase b y)‖ ^ 2 +
        ‖closeGamma s' (closePhase b y)‖ ^ 2) / 2) := by
    intro y; rw [trA_gamma_sub hb hs hs' y, norm_mul, norm_mul]
    have := sq_nonneg (‖closeGamma s (closePhase b y)‖ - ‖closeGamma s' (closePhase b y)‖)
    have := norm_nonneg (s' - s); nlinarith
  have hint : Integrable (fun y => ‖s' - s‖ * ((‖closeGamma s (closePhase b y)‖ ^ 2 +
      ‖closeGamma s' (closePhase b y)‖ ^ 2) / 2)) ν :=
    (((trA_gamma_sq_int hb hs ν).add (trA_gamma_sq_int hb hs' ν)).div_const 2).const_mul _
  refine (norm_integral_le_of_norm_le hint (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul, integral_div, integral_add (trA_gamma_sq_int hb hs ν)
    (trA_gamma_sq_int hb hs' ν)]
  set I₁ := ∫ y, ‖closeGamma s (closePhase b y)‖ ^ 2 ∂ν
  set I₂ := ∫ y, ‖closeGamma s' (closePhase b y)‖ ^ 2 ∂ν
  have hp : 0 < 4 * b * (31 / 32 * G.im) := by positivity
  have h1 : I₁ ≤ 2 / (4 * b * (31 / 32 * G.im)) :=
    hΓ.trans (div_le_div_of_nonneg_left (by norm_num) hp hϖ)
  have h2 : I₂ ≤ 2 / (4 * b * (31 / 32 * (3 / 4 * G.im))) :=
    hΓ'.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hϖ')
  have hE0 : 0 ≤ (I₁ + I₂) / 2 := by
    have := integral_nonneg (μ := ν) fun y => sq_nonneg ‖closeGamma s (closePhase b y)‖
    have := integral_nonneg (μ := ν) fun y => sq_nonneg ‖closeGamma s' (closePhase b y)‖
    linarith
  have e : 2 * b * (v * G.im) * ((2 / (4 * b * (31 / 32 * G.im)) +
      2 / (4 * b * (31 / 32 * (3 / 4 * G.im)))) / 2) = 112 / 93 * v := by
    field_simp; ring
  calc ‖s' - s‖ * ((I₁ + I₂) / 2)
      ≤ 2 * b * (v * G.im) * ((2 / (4 * b * (31 / 32 * G.im)) +
        2 / (4 * b * (31 / 32 * (3 / 4 * G.im)))) / 2) :=
        mul_le_mul hss (by linarith) hE0 (by positivity)
    _ = 112 / 93 * v := e
    _ ≤ 2 * v := by nlinarith

/-- The Haar-subtracted bound `|μ(G') − μ(G)| ≤ 32 v/(A|G|)` when `A|G| ≥ 16`. -/
private lemma trA_mu_haar (hχ : IsShiftCutoff χ) {b A : ℝ} (hb : 0 < b) (hA : 0 < A)
    (hbA : b / A ≤ 1 / 4) {G G' : ℂ} {v : ℝ} (hG : 32 * b * ‖G‖ ^ 2 ≤ G.im)
    (hG' : 32 * b * ‖G'‖ ^ 2 ≤ G'.im) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 4)
    (hGG : ‖G' - G‖ ≤ v * G.im) (hAG : 16 ≤ A * ‖G‖) :
    ‖∫ y, (closeGamma (1 + 2 * Complex.I * b * G') (closePhase b y) -
      closeGamma (1 + 2 * Complex.I * b * G) (closePhase b y)) ∂(shiftLaw χ A b.toNNReal)‖ ≤
      32 * v * (1 / (A * ‖G‖)) := by
  have hG0 : G ≠ 0 := by rintro rfl; simp at hAG; linarith
  obtain ⟨hIm, -, -, hs, hs', hG'ge⟩ := trA_roots hb hG hG' hv0 hv1 hGG hG0
  have hGpos : 0 < ‖G‖ := norm_pos_iff.2 hG0
  have hG'pos : 0 < ‖G'‖ := by linarith
  have hImle : G.im ≤ ‖G‖ := Complex.im_le_norm G; set s := 1 + 2 * Complex.I * b * G with hs_def
  set s' := 1 + 2 * Complex.I * b * G' with hs'_def
  have hss : ‖s' - s‖ ≤ 2 * b * (v * G.im) := by
    rw [hs_def, hs'_def, show 1 + 2 * Complex.I * b * G' - (1 + 2 * Complex.I * b * G) =
      2 * b * Complex.I * (G' - G) by ring, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, Complex.norm_ofNat, mul_one]
    exact mul_le_mul_of_nonneg_left hGG (by positivity)
  have hbn : ((b.toNNReal : NNReal) : ℝ) = b := Real.coe_toNNReal _ hb.le; have hπ := Real.two_le_pi
  have hZ : 1 / 2 ≤ angular_Z χ A b.toNNReal := by
    have h := trA_Z_ge hχ hA b.toNNReal; rw [hbn] at h
    have h2 : 2 / Real.pi * (2 * b / A) ≤ 2 * b / A := by
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one (by linarith)]; exact hπ
      exact mul_le_of_le_one_left (by positivity) this
    have h3 : 2 * b / A ≤ 1 / 2 := by rw [mul_div_assoc]; linarith
    linarith
  have hZpos : 0 < angular_Z χ A b.toNNReal := by linarith
  have hcau : ∀ t : ℂ, ‖t‖ < 1 →
      ∫ y, closeGamma t (closePhase b y) ∂(cauchyMeasure 0 b.toNNReal) = 0 := by
    intro t ht; have h := closeMean_cauchy hb ht
    rwa [closeMean, ite_eq_right_iff.2 (fun h => absurd h (ne_of_lt ht))] at h
  set ν₀ := cauchyMeasure 0 b.toNNReal
  set δ : ℝ → ℂ := fun y => closeGamma s' (closePhase b y) - closeGamma s (closePhase b y)
  have hδint : Integrable δ ν₀ := (trA_gamma_int hb hs' ν₀).sub (trA_gamma_int hb hs ν₀)
  have hδ0 : ∫ y, δ y ∂ν₀ = 0 := by
    simp only [δ]
    rw [integral_sub (trA_gamma_int hb hs' ν₀) (trA_gamma_int hb hs ν₀), hcau s' hs',
      hcau s hs, sub_zero]
  have hχδint : Integrable (fun y => χ (y / A) • δ y) ν₀ := by
    refine Integrable.of_bound ((trA_chiA_measurable hχ A).smul
      ((trA_gamma_meas b s').sub (trA_gamma_meas b s))).aestronglyMeasurable
      (1 / (1 - ‖s'‖) + 1 / (1 - ‖s‖)) (ae_of_all _ fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trA_chi_mem hχ _).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (trA_chi_mem hχ _).2).trans ?_
    exact (norm_sub_le _ _).trans (add_le_add (trA_gamma_le hb hs' y) (trA_gamma_le hb hs y))
  have hdiff : ∫ y, χ (y / A) • δ y ∂ν₀ = ∫ y, (χ (y / A) - 1) • δ y ∂ν₀ := by
    have : (fun y => (χ (y / A) - 1) • δ y) = fun y => χ (y / A) • δ y - δ y := by
      ext y; rw [sub_smul, one_smul]
    rw [this, integral_sub hχδint hδint, hδ0, sub_zero]
  have hmeas : MeasurableSet {y : ℝ | A / 2 < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hAG8 : 8 ≤ A * ‖G‖ := by linarith
  have hAG' : 8 ≤ A * ‖G'‖ := by nlinarith
  set c := 2 * b * (v * G.im) * (2 / (3 * b * ‖G‖)) * (2 / (3 * b * ‖G'‖))
  have hpt : ∀ y, ‖(χ (y / A) - 1) • δ y‖ ≤ Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => c) y := by
    intro y
    by_cases hy : A / 2 < |y|
    · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | A / 2 < |y|} from hy), norm_smul,
        Real.norm_eq_abs]
      have hc : |χ (y / A) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(trA_chi_mem hχ (y / A)).1, (trA_chi_mem hχ (y / A)).2]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_; simp only [δ]
      rw [trA_gamma_sub hb hs hs' y, norm_mul, norm_mul]
      have h1 := trA_gamma_arc hb hA hs.le hAG8 hy; have h2 := trA_gamma_arc hb hA hs'.le hAG' hy
      exact mul_le_mul (mul_le_mul hss h1 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _)
        (by positivity)
    · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | A / 2 < |y|} from hy),
        trA_chi_one hχ hA (not_lt.1 hy), sub_self, zero_smul, norm_zero]
  have htail : ν₀.real {y : ℝ | A / 2 < |y|} ≤ 2 / Real.pi * (b / (A / 2)) := by
    have h := trA_cauchy_tail b.toNNReal (half_pos hA)
    rwa [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, hbn] at h
  have hbound : ‖∫ y, (χ (y / A) - 1) • δ y ∂ν₀‖ ≤ c * (2 / Real.pi * (b / (A / 2))) := by
    refine (norm_integral_le_of_norm_le ((integrable_const _).indicator hmeas)
      (ae_of_all _ hpt)).trans ?_
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left htail (by positivity)
  have hZinv : (angular_Z χ A b.toNNReal)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hZpos (by norm_num)]; linarith
  have hce : c = 8 * v * G.im / (9 * b * ‖G‖ * ‖G'‖) := by
    simp only [c]; field_simp; ring
  have hc : c ≤ 32 * v / (27 * b * ‖G‖) := by
    rw [hce, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hImle hv0
    have h2 := mul_le_mul_of_nonneg_left hG'ge (show 0 ≤ 32 * v * (9 * b * ‖G‖) by positivity)
    nlinarith [mul_pos hb hGpos]
  have hfin : 2 * (32 * v / (27 * b * ‖G‖) * (2 / Real.pi * (b / (A / 2)))) =
      256 / (27 * Real.pi) * (v / (A * ‖G‖)) := by
    field_simp; ring
  have hlast : 256 / (27 * Real.pi) ≤ 32 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [trA_shiftLaw_integral hχ, hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hZpos]
  calc (angular_Z χ A b.toNNReal)⁻¹ * ‖∫ y, (χ (y / A) - 1) • δ y ∂ν₀‖
      ≤ 2 * (32 * v / (27 * b * ‖G‖) * (2 / Real.pi * (b / (A / 2)))) :=
        mul_le_mul hZinv (hbound.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
          (norm_nonneg _) (by norm_num)
    _ = 256 / (27 * Real.pi) * (v / (A * ‖G‖)) := hfin
    _ ≤ 32 * (v / (A * ‖G‖)) := by gcongr
    _ = 32 * v * (1 / (A * ‖G‖)) := by ring

/-- The mean of a root moved by `|G' − G| ≤ v Im G` with `v ≤ 1/4` changes by at most
`K v min(1, 1/(A|G|))`: the derivative estimate of (41.14), with the zero Haar mean subtracted
when `A|G|` is large. -/
private lemma trA_mu_lip (hχ : IsShiftCutoff χ) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧ ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ c₀ →
      ∀ (G G' : ℂ) (v : ℝ), 32 * b * ‖G‖ ^ 2 ≤ G.im → 32 * b * ‖G'‖ ^ 2 ≤ G'.im → 0 ≤ v →
        v ≤ 1 / 4 → ‖G' - G‖ ≤ v * G.im →
        ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G') -
          closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
          K * v * min 1 (1 / (A * ‖G‖)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hmom⟩ := angular_moments hχ
  refine ⟨min c₁ (1 / 4), 32, lt_min hc₁ (by norm_num), by norm_num, ?_⟩
  intro b A hb hA hbA G G' v hG hG' hv0 hv1 hGG
  have hbA1 : b / A ≤ c₁ := hbA.trans (min_le_left _ _)
  have hbA4 : b / A ≤ 1 / 4 := hbA.trans (min_le_right _ _)
  haveI : IsProbabilityMeasure (shiftLaw χ A b.toNNReal) := trA_prob hχ hb hA hbA4
  have hmin0 : 0 ≤ min 1 (1 / (A * ‖G‖)) := le_min zero_le_one (by positivity)
  by_cases hG0 : G = 0
  · have : G' = G := by
      rw [hG0] at hGG ⊢
      simpa using hGG
    rw [this, sub_self, norm_zero]; positivity
  obtain ⟨-, -, -, hs, hs', -⟩ := trA_roots hb hG hG' hv0 hv1 hGG hG0
  rw [closeMean, ite_eq_right_iff.2 (fun h => absurd h (ne_of_lt hs')), closeMean,
    ite_eq_right_iff.2 (fun h => absurd h (ne_of_lt hs)),
    ← integral_sub (trA_gamma_int hb hs' _) (trA_gamma_int hb hs _)]
  have hGpos : 0 < ‖G‖ := norm_pos_iff.2 hG0
  by_cases hAG : A * ‖G‖ < 16
  · have hmin : 1 / 16 ≤ min 1 (1 / (A * ‖G‖)) :=
      le_min (by norm_num) (one_div_le_one_div_of_le (by positivity) hAG.le)
    calc _ ≤ 2 * v := trA_mu_gen hb hG hG' hv0 hv1 hGG hG0 (hmom b A hb hA hbA1 _ hs).2.2.1
          (hmom b A hb hA hbA1 _ hs').2.2.1
      _ = 32 * v * (1 / 16) := by ring
      _ ≤ 32 * v * min 1 (1 / (A * ‖G‖)) := by gcongr
  replace hAG := not_lt.1 hAG
  have hmin : min 1 (1 / (A * ‖G‖)) = 1 / (A * ‖G‖) :=
    min_eq_right (by rw [div_le_one (by positivity)]; linarith)
  rw [hmin]; exact trA_mu_haar hχ hb hA hbA4 hG hG' hv0 hv1 hGG hAG

end Angular

/-! ### The summed estimate for scalar data -/

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The data of one state in (41.12)–(41.15): `C = √a G √a`, the matrices `K^{(j)}` of
the extra absorption at `j`, `F`, the strengths, `ℓ`, the means `μ_i^{(j)}` and `μ_i`, the second
moments, the closure probabilities, the copy counts, the regular roots and two constants. -/
structure transfer_Core (ι : Type*) where
  /-- `C = √a G √a`. -/
  C : Matrix ι ι ℂ
  /-- The matrices `K^{(j)} = √a G^{(j)} √a`. -/
  K : ι → Matrix ι ι ℂ
  /-- `F_j`. -/
  F : ι → ℂ
  /-- The strengths `a`. -/
  a : ι → ℝ
  /-- The extra absorption `ℓ`. -/
  ℓ : ℝ
  /-- The means `μ_i^{(j)}`. -/
  μ : ι → ι → ℂ
  /-- The means `μ_i`. -/
  μ0 : ι → ℂ
  /-- The second moments `Γ_i^{(j)}`. -/
  Γ : ι → ι → ℝ
  /-- The closure probabilities `p_i`. -/
  p : ι → ℝ
  /-- The copy counts `n_i`. -/
  n : ι → ℝ
  /-- The regular roots. -/
  reg : ι → Prop
  /-- The bound `C_μ` on the means. -/
  Cμ : ℝ
  /-- The constant `C₃` of the mean differences. -/
  C₃ : ℝ

/-- `A_i = Σ_k |C_ik|²`. -/
def transfer_Core.A (D : transfer_Core ι) (i : ι) : ℝ := ∑ k, ‖D.C i k‖ ^ 2

/-- `v_ij = |C_ij|²/(A_i A_j)` of (41.10) [eq:SB5]. -/
def transfer_Core.v (D : transfer_Core ι) (i j : ι) : ℝ := ‖D.C i j‖ ^ 2 / (D.A i * D.A j)

/-- `φ_j = ℓ|F_j| A_j / a_j`, which is `ℓ (Im G_jj)|F_j|` of (41.10) [eq:SB5]. -/
def transfer_Core.φ (D : transfer_Core ι) (j : ι) : ℝ := D.ℓ * ‖D.F j‖ * D.A j / D.a j

/-- The squared distance `(x_j − x_k)²`. -/
def transfer_R (x : ι → ℝ) (j k : ι) : ℝ := (x j - x k) ^ 2

/-- `d_i = Σ_k 4|C_ik|² (x_i − x_k)²`. -/
def transfer_Core.d (D : transfer_Core ι) (x : ι → ℝ) (i : ι) : ℝ := ∑ k, 4 * ‖D.C i k‖ ^ 2 *
    transfer_R x i k

/-- `𝓗 = Σ_{j,k} 4 (x_j − x_k)² |K^{(j)}_jk|²`. -/
def transfer_Core.hh (D : transfer_Core ι) (x : ι → ℝ) : ℝ := ∑ j, ∑ k, 4 * transfer_R x j k *
    ‖D.K j j k‖ ^ 2

/-- `𝓡 = Σ_{v_ij φ_j ≤ 1/8} n_i p_i |F_j|² 4|C_ij|² d_i/(4A_i)` of (41.10) [eq:SB5]. -/
def transfer_Core.rr (D : transfer_Core ι) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if D.v i j * D.φ j ≤ 1 / 8 then
    D.n i * D.p i * ‖D.F j‖ ^ 2 * (4 * ‖D.C i j‖ ^ 2) * (D.d x i / (4 * D.A i)) else 0

/-- The factor `(1 − p_i[j = i])(1 − p_i[k = i])` of a closure at `i`. -/
def transfer_Core.e (D : transfer_Core ι) (i j k : ι) : ℝ :=
  (1 - if j = i then D.p i else 0) * (1 - if k = i then D.p i else 0)

/-- The linear term of `𝖤|K^{(j)}_jk|²` after a closure at `i`. -/
def transfer_Core.lin (D : transfer_Core ι) (i j k : ι) : ℝ :=
  2 * (starRingEnd ℂ (D.K j j k) * (2 * Complex.I * D.p i * D.μ j i * D.K j j i * D.K j i k)).re

/-- The quadratic term of `𝖤|K^{(j)}_jk|²` after a closure at `i`. -/
def transfer_Core.quad (D : transfer_Core ι) (i j k : ι) : ℝ :=
  4 * D.p i ^ 2 * D.Γ j i * ‖D.K j j i‖ ^ 2 * ‖D.K j i k‖ ^ 2

/-- `𝓛𝓗`: the sum over the closures `i` of the expected change of `𝓗`. -/
def transfer_Core.gen (D : transfer_Core ι) (x : ι → ℝ) : ℝ :=
  ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k *
    (D.e i j k * (‖D.K j j k‖ ^ 2 + D.lin i j k + D.quad i j k) - ‖D.K j j k‖ ^ 2)

/-- The relations among the data of one state used in §41.2.2. -/
structure transfer_Core.Hyp (D : transfer_Core ι) : Prop where
  /-- The strengths are nonnegative. -/
  a_nonneg : ∀ i, 0 ≤ D.a i
  /-- `C` is symmetric. -/
  C_symm : ∀ i k, D.C i k = D.C k i
  /-- `C` is a contraction. -/
  C_ctr : ∀ u : ι → ℂ, ∑ k, ‖∑ i, u i * D.C i k‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2
  /-- Each `K^{(j)}` is a contraction. -/
  K_ctr : ∀ j (u : ι → ℂ), ∑ k, ‖∑ i, u i * D.K j i k‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2
  /-- Row `j` of `K^{(j)}` is `i F_j C_j·`, (41.12) [eq:SB7]. -/
  K_row : ∀ j k, D.K j j k = Complex.I * D.F j * D.C j k
  /-- The rank-one form of `K^{(j)}`, (41.12) [eq:SB7]. -/
  K_off : ∀ j i k, 0 < D.a j →
    D.K j i k = D.C i k - D.ℓ * D.F j * D.C j i / D.a j * D.C j k
  /-- `C` vanishes on the rows with `a_i = 0`. -/
  C_zero : ∀ i k, D.a i = 0 → D.C i k = 0
  /-- `|F_j| ≤ 1`. -/
  F_le : ∀ j, ‖D.F j‖ ≤ 1
  /-- `φ_j ≤ 1`. -/
  phi_le : ∀ j, D.φ j ≤ 1
  /-- `ℓ ≥ 0`. -/
  ℓ_nonneg : 0 ≤ D.ℓ
  /-- `p_i ≥ 0`. -/
  p_nonneg : ∀ i, 0 ≤ D.p i
  /-- `p_i ≤ 1/32`. -/
  p_le : ∀ i, D.p i ≤ 1 / 32
  /-- `n_i ≥ 0`. -/
  n_nonneg : ∀ i, 0 ≤ D.n i
  /-- `n_i p_i ≤ 1`. -/
  ω_le : ∀ i, D.n i * D.p i ≤ 1
  /-- `C_μ ≥ 0`. -/
  Cμ_nonneg : 0 ≤ D.Cμ
  /-- `C₃ ≥ 0`. -/
  C₃_nonneg : 0 ≤ D.C₃
  /-- `|μ_i^{(j)}| ≤ C_μ`. -/
  μ_le : ∀ j i, ‖D.μ j i‖ ≤ D.Cμ
  /-- `|μ_i| ≤ C_μ |F_i|`. -/
  μ0_le : ∀ i, ‖D.μ0 i‖ ≤ D.Cμ * ‖D.F i‖
  /-- The mean difference estimate of (41.14) [eq:SB9]. -/
  μ_diff : ∀ j i, ‖D.F j‖ * ‖D.μ j i - D.μ0 i‖ * Real.sqrt (D.A i * D.A j) ≤
    D.C₃ * ‖D.F i‖ * ‖D.C i j‖
  /-- `Γ_i^{(j)} ≥ 0`. -/
  Γ_nonneg : ∀ j i, 0 ≤ D.Γ j i
  /-- `|F_i|² ≥ 1/4` at the irregular roots. -/
  irreg : ∀ i, ¬ D.reg i → 1 / 4 ≤ ‖D.F i‖ ^ 2
  /-- The lower bound (41.15) [eq:SB10] on the second moments at the regular roots. -/
  Γ_good : ∀ j i, 0 < D.a i → 0 < D.n i → 0 < D.a j → D.reg i → D.v i j * D.φ j ≤ 1 / 8 →
    1 ≤ 9 * D.p i * D.A i * D.Γ j i

private lemma trR_nonneg (x : ι → ℝ) (j k : ι) : 0 ≤ transfer_R x j k := sq_nonneg _

private lemma trR_symm (x : ι → ℝ) (j k : ι) : transfer_R x j k =
    transfer_R x k j := by unfold transfer_R; ring

private lemma trR_tri (x : ι → ℝ) (i j k : ι) : transfer_R x i k ≤ 2 * transfer_R x j k + 2 *
    transfer_R x i j := by
  unfold transfer_R; nlinarith [sq_nonneg ((x i - x j) - (x j - x k))]

private lemma trc_A_nonneg (D : transfer_Core ι) (i : ι) : 0 ≤ D.A i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma trc_C_le_A (D : transfer_Core ι) (i k : ι) : ‖D.C i k‖ ^ 2 ≤ D.A i :=
  Finset.single_le_sum (f := fun k => ‖D.C i k‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)

private lemma trc_d_nonneg (D : transfer_Core ι) (x : ι → ℝ) (i : ι) : 0 ≤ D.d x i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (trR_nonneg _ _ _)

private lemma trc_K_sq {D : transfer_Core ι} (h : D.Hyp) (j k : ι) :
    ‖D.K j j k‖ ^ 2 = ‖D.F j‖ ^ 2 * ‖D.C j k‖ ^ 2 := by
  rw [h.K_row, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow]

private lemma trc_K_le {D : transfer_Core ι} (h : D.Hyp) (j i k : ι) : ‖D.K j i k‖ ≤ 1 := by
  have h1 := h.K_ctr j (Pi.single i 1)
  have hs : ∀ k, ∑ i', (Pi.single i (1 : ℂ) : ι → ℂ) i' * D.K j i' k = D.K j i k := by
    intro k; rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [hs] at h1
  have h2 : ∑ i', ‖(Pi.single i (1 : ℂ) : ι → ℂ) i'‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h2] at h1
  have h3 : ‖D.K j i k‖ ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun k => ‖D.K j i k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)) h1
  nlinarith [norm_nonneg (D.K j i k)]

private lemma trc_hh_eq {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    D.hh x = ∑ j, ‖D.F j‖ ^ 2 * D.d x j := by
  unfold transfer_Core.hh transfer_Core.d
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trc_K_sq h]; ring

private lemma trc_C_zero' {D : transfer_Core ι} (h : D.Hyp) (i k : ι) (hk : D.a k = 0) : D.C i k =
    0 := by
  rw [h.C_symm]; exact h.C_zero k i hk

private lemma trc_e_bounds {D : transfer_Core ι} (h : D.Hyp) (i j k : ι) :
    -(D.p i * ((if j = i then 1 else 0) + (if k = i then 1 else 0))) ≤ D.e i j k - 1 ∧
      D.e i j k - 1 ≤ 0 ∧ (31 / 32) ^ 2 ≤ D.e i j k := by
  have hp0 := h.p_nonneg i; have hp1 := h.p_le i; unfold transfer_Core.e
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp only [hj, hk, ite_true, ite_false] <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith


/-- Swapping a triple sum `Σ_i Σ_j Σ_k` into `Σ_j Σ_k Σ_i`. -/
private lemma trc_sum3 (f : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The loss term `∑ n_i (e_{ijk} − 1)|K_{jjk}|²` of the update: it is `≥ −2𝓗`. -/
private lemma trc_loss {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    -2 * D.hh x ≤ ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * ((D.e i j k - 1) *
        ‖D.K j j k‖ ^ 2) := by
  have hterm : ∀ i j k, -(D.n i * D.p i * ((if j = i then 1 else 0) + (if k = i then 1 else 0))
      * (4 * transfer_R x j k * ‖D.K j j k‖ ^ 2)) ≤
      D.n i * (4 * transfer_R x j k * ((D.e i j k - 1) * ‖D.K j j k‖ ^ 2)) := by
    intro i j k; have h1 := (trc_e_bounds h i j k).1
    have h2 : 0 ≤ 4 * transfer_R x j k * ‖D.K j j k‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (trR_nonneg _ _ _)) (sq_nonneg _)
    have h3 := h.n_nonneg i
    have : D.n i * (4 * transfer_R x j k * ((D.e i j k - 1) * ‖D.K j j k‖ ^ 2)) =
        D.n i * (D.e i j k - 1) * (4 * transfer_R x j k * ‖D.K j j k‖ ^ 2) := by ring
    rw [this]
    have h4 : D.n i * -(D.p i * ((if j = i then 1 else 0) + (if k = i then 1 else 0))) ≤
        D.n i * (D.e i j k - 1) := mul_le_mul_of_nonneg_left h1 h3
    nlinarith
  have hsum : ∑ i, ∑ j, ∑ k, -(D.n i * D.p i * ((if j = i then 1 else 0) +
      (if k = i then 1 else 0)) * (4 * transfer_R x j k * ‖D.K j j k‖ ^ 2)) =
      -∑ j, ∑ k, (D.n j * D.p j + D.n k * D.p k) * (4 * transfer_R x j k * ‖D.K j j k‖ ^ 2) := by
    rw [trc_sum3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_neg_distrib]; congr 1
    simp only [mul_add, add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hle : ∑ j, ∑ k, (D.n j * D.p j + D.n k * D.p k) * (4 * transfer_R x j k * ‖D.K j j k‖ ^ 2) ≤
      2 * D.hh x := by
    unfold transfer_Core.hh; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h2 : 0 ≤ 4 * transfer_R x j k * ‖D.K j j k‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (trR_nonneg _ _ _)) (sq_nonneg _)
    have := h.ω_le j; have := h.ω_le k; nlinarith
  calc -2 * D.hh x ≤ -∑ j, ∑ k, (D.n j * D.p j + D.n k * D.p k) *
        (4 * transfer_R x j k * ‖D.K j j k‖ ^ 2) := by linarith
    _ = ∑ i, ∑ j, ∑ k, -(D.n i * D.p i * ((if j = i then 1 else 0) +
        (if k = i then 1 else 0)) * (4 * transfer_R x j k * ‖D.K j j k‖ ^ 2)) := hsum.symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hterm i j k

/-- `Σ_k 4 r_jk² |K^{(j)}_ik|² ≥ d_i/4 − |H_ji|² d_j − 2 A_i r_ij²` with
`H_ji = ℓ F_j C_ji/a_j`. -/
private lemma trc_row_lower {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) {i j : ι} (hj : 0 <
    D.a j) :
    D.d x i / 4 - ‖D.ℓ * D.F j * D.C j i / D.a j‖ ^ 2 * D.d x j - 2 * D.A i * transfer_R x i j ≤
      ∑ k, 4 * transfer_R x j k * ‖D.K j i k‖ ^ 2 := by
  set H := D.ℓ * D.F j * D.C j i / D.a j
  have hk : ∀ k, 4 * ‖D.C i k‖ ^ 2 * transfer_R x i k ≤
      4 * (4 * transfer_R x j k * ‖D.K j i k‖ ^ 2) + 4 * ‖H‖ ^ 2 * (4 * ‖D.C j k‖ ^ 2 *
          transfer_R x j k) +
        8 * transfer_R x i j * ‖D.C i k‖ ^ 2 := by
    intro k; have hK := h.K_off j i k hj
    have hC : ‖D.C i k‖ ^ 2 ≤ 2 * ‖D.K j i k‖ ^ 2 + 2 * ‖H‖ ^ 2 * ‖D.C j k‖ ^ 2 := by
      have : D.C i k = D.K j i k + H * D.C j k := by rw [hK]; ring
      rw [this]; have := norm_add_le (D.K j i k) (H * D.C j k); rw [norm_mul] at this
      nlinarith [norm_nonneg (D.K j i k), norm_nonneg H, norm_nonneg (D.C j k),
        norm_nonneg (D.K j i k + H * D.C j k), sq_nonneg (‖D.K j i k‖ - ‖H‖ * ‖D.C j k‖)]
    have hr := trR_tri x i j k; have h0 := trR_nonneg x j k; have h0' := trR_nonneg x i j
    have hcn : 0 ≤ ‖D.C i k‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hr hcn, mul_le_mul_of_nonneg_left hC h0,
      sq_nonneg ‖H‖, sq_nonneg ‖D.C j k‖, sq_nonneg ‖D.K j i k‖]
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hs
  have hA : ∑ k, ‖D.C i k‖ ^ 2 = D.A i := rfl; rw [hA] at hs
  have hdi : D.d x i = ∑ k, 4 * ‖D.C i k‖ ^ 2 * transfer_R x i k := rfl
  have hdj : D.d x j = ∑ k, 4 * ‖D.C j k‖ ^ 2 * transfer_R x j k := rfl; rw [← hdi, ← hdj] at hs
  linarith

/-- The `(i, j)` term of `𝓡`. -/
def transfer_Core.rrij (D : transfer_Core ι) (x : ι → ℝ) (i j : ι) : ℝ :=
  if D.v i j * D.φ j ≤ 1 / 8 then
    D.n i * D.p i * ‖D.F j‖ ^ 2 * (4 * ‖D.C i j‖ ^ 2) * (D.d x i / (4 * D.A i)) else 0

/-- The error of the retained square at `(i, j)`. -/
def transfer_Core.errij (D : transfer_Core ι) (x : ι → ℝ) (i j : ι) : ℝ :=
  (if D.v i j * D.φ j ≤ 1 / 8 then
    ‖D.F j‖ ^ 2 * ‖D.C i j‖ ^ 2 * ‖D.ℓ * D.F j * D.C j i / D.a j‖ ^ 2 * D.d x j / D.A i
    else 0) + 2 * ‖D.F j‖ ^ 2 * ‖D.C i j‖ ^ 2 * transfer_R x i j

private lemma trc_F_sq_le {D : transfer_Core ι} (h : D.Hyp) (j : ι) : ‖D.F j‖ ^ 2 ≤ 1 := by
  have := h.F_le j; have := norm_nonneg (D.F j); nlinarith

private lemma trc_rrij_le {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) (i j : ι) :
    D.rrij x i j ≤ ‖D.C i j‖ ^ 2 * (D.d x i / D.A i) := by
  unfold transfer_Core.rrij
  have hq : 0 ≤ D.d x i / D.A i := div_nonneg (trc_d_nonneg D x i) (trc_A_nonneg D i)
  have hc : 0 ≤ ‖D.C i j‖ ^ 2 := sq_nonneg _; split_ifs
  · have h1 := h.ω_le i
    have h2 := trc_F_sq_le h j
    have h3 : 0 ≤ D.n i * D.p i := mul_nonneg (h.n_nonneg i) (h.p_nonneg i)
    have : D.n i * D.p i * ‖D.F j‖ ^ 2 * (4 * ‖D.C i j‖ ^ 2) * (D.d x i / (4 * D.A i)) =
        (D.n i * D.p i) * ‖D.F j‖ ^ 2 * (‖D.C i j‖ ^ 2 * (D.d x i / D.A i)) := by
      rw [mul_div_assoc', mul_div_assoc', mul_div_assoc']; field_simp
    rw [this]; have h4 : 0 ≤ ‖D.C i j‖ ^ 2 * (D.d x i / D.A i) := mul_nonneg hc hq
    have h5 : 0 ≤ ‖D.F j‖ ^ 2 := sq_nonneg _
    calc (D.n i * D.p i) * ‖D.F j‖ ^ 2 * (‖D.C i j‖ ^ 2 * (D.d x i / D.A i))
        ≤ 1 * 1 * (‖D.C i j‖ ^ 2 * (D.d x i / D.A i)) := by gcongr
      _ = _ := by ring
  · exact mul_nonneg hc hq

private lemma trc_errij_nonneg {D : transfer_Core ι} (x : ι → ℝ) (i j : ι) : 0 ≤ D.errij x i j := by
  unfold transfer_Core.errij; have := trc_d_nonneg D x j; have := trc_A_nonneg D i
  have := trR_nonneg x i j
  split_ifs <;> positivity

/-- `Σ_j |C_ij|²/A_i ≤ 1`. -/
private lemma trc_sum_C_div (D : transfer_Core ι) (i : ι) : ∑ j, ‖D.C i j‖ ^ 2 / D.A i ≤ 1 := by
  rw [← Finset.sum_div]; exact div_le_one_of_le₀ le_rfl (trc_A_nonneg D i)

/-- The irregular rows of `𝓡`: `Σ_j 𝓡_ij ≤ 4 m_i d_i`. -/
private lemma trc_irreg {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) {i : ι} (hi : ¬ D.reg i) :
    ∑ j, D.rrij x i j ≤ 4 * (‖D.F i‖ ^ 2 * D.d x i) := by
  have h1 : ∑ j, D.rrij x i j ≤ ∑ j, ‖D.C i j‖ ^ 2 / D.A i * D.d x i :=
    Finset.sum_le_sum fun j _ => by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact trc_rrij_le h x i j
  rw [← Finset.sum_mul] at h1; have h2 := trc_sum_C_div D i; have h3 := trc_d_nonneg D x i
  have h4 := h.irreg i hi; nlinarith

/-- The error sum of one column: `Σ_i err_ij ≤ (5/8) m_j d_j`. -/
private lemma trc_err_sum {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) (j : ι) :
    ∑ i, D.errij x i j ≤ 5 / 8 * (‖D.F j‖ ^ 2 * D.d x j) := by
  unfold transfer_Core.errij; rw [Finset.sum_add_distrib]; have hdj := trc_d_nonneg D x j
  have hm : 0 ≤ ‖D.F j‖ ^ 2 := sq_nonneg _
  have hφ0 : 0 ≤ D.φ j := by
    unfold transfer_Core.φ
    have := h.ℓ_nonneg; have := trc_A_nonneg D j; have := h.a_nonneg j; positivity
  have hφ1 := h.phi_le j; have hA : ∀ i, (if D.v i j * D.φ j ≤ 1 / 8 then
      ‖D.F j‖ ^ 2 * ‖D.C i j‖ ^ 2 * ‖D.ℓ * D.F j * D.C j i / D.a j‖ ^ 2 * D.d x j / D.A i
      else 0) ≤ 1 / 8 * (‖D.C j i‖ ^ 2 / D.A j) * (‖D.F j‖ ^ 2 * D.d x j) := by
    intro i
    have hr : 0 ≤ 1 / 8 * (‖D.C j i‖ ^ 2 / D.A j) * (‖D.F j‖ ^ 2 * D.d x j) := by
      have := trc_A_nonneg D j; positivity
    split_ifs with hvφ
    · rcases (trc_A_nonneg D i).eq_or_lt with hAi | hAi
      · rw [← hAi, div_zero]; exact hr
      rcases (trc_A_nonneg D j).eq_or_lt with hAj | hAj
      · have : D.C j i = 0 := by
          have := trc_C_le_A D j i; rw [← hAj] at this
          exact norm_eq_zero.1 (by nlinarith [norm_nonneg (D.C j i)])
        simp [this]
      rcases (h.a_nonneg j).eq_or_lt with haj | haj
      · rw [← haj]; simpa using hr
      have hCs : ‖D.C i j‖ = ‖D.C j i‖ := by rw [h.C_symm]
      have hkey : ‖D.F j‖ ^ 2 * ‖D.C i j‖ ^ 2 * ‖D.ℓ * D.F j * D.C j i / D.a j‖ ^ 2 * D.d x j /
          D.A i = D.v i j * D.φ j * D.φ j * (‖D.C j i‖ ^ 2 / D.A j) *
            (‖D.F j‖ ^ 2 * D.d x j) := by
        unfold transfer_Core.v transfer_Core.φ
        rw [hCs, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos haj, abs_of_nonneg h.ℓ_nonneg]
        field_simp
      rw [hkey]
      have h1 : 0 ≤ ‖D.C j i‖ ^ 2 / D.A j * (‖D.F j‖ ^ 2 * D.d x j) := by positivity
      have h2 : D.v i j * D.φ j * D.φ j ≤ 1 / 8 := by
        have hv : 0 ≤ D.v i j * D.φ j := by
          unfold transfer_Core.v; have := sq_nonneg ‖D.C i j‖; positivity
        nlinarith
      nlinarith
    · exact hr
  have hB : ∀ i, 2 * ‖D.F j‖ ^ 2 * ‖D.C i j‖ ^ 2 * transfer_R x i j =
      1 / 2 * ‖D.F j‖ ^ 2 * (4 * ‖D.C j i‖ ^ 2 * transfer_R x j i) := by
    intro i; rw [h.C_symm, trR_symm]; ring
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hA i
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div] at h1
  have h2 : ∑ i, ‖D.C j i‖ ^ 2 / D.A j ≤ 1 := trc_sum_C_div D j; rw [Finset.sum_div] at h1
  simp only [hB]; rw [← Finset.mul_sum]
  have hd : ∑ i, 4 * ‖D.C j i‖ ^ 2 * transfer_R x j i = D.d x j := rfl; rw [hd]
  have h3 : 0 ≤ ‖D.F j‖ ^ 2 * D.d x j := mul_nonneg hm hdj; nlinarith

/-- The retained square: `Σ (quadratic terms) ≥ (c₂/4) 𝓡 − (13/8) c₂ 𝓗` with
`c₂ = (4/9)(31/32)²`. -/
private lemma trc_quad {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    (4 / 9 * (31 / 32) ^ 2 / 4) * D.rr x - 13 / 8 * (4 / 9 * (31 / 32) ^ 2) * D.hh x ≤
      ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * (D.e i j k * D.quad i j k) := by
  classical
  set c₂ : ℝ := 4 / 9 * (31 / 32) ^ 2 with hc₂
  have hterm : ∀ i j k, 0 ≤ 4 * transfer_R x j k * (D.e i j k * D.quad i j k) := by
    intro i j k; have he := (trc_e_bounds h i j k).2.2; have := trR_nonneg x j k
    have := h.Γ_nonneg j i; unfold transfer_Core.quad
    have : 0 ≤ D.e i j k := le_trans (by norm_num) he
    positivity
  have hpair : ∀ i j, c₂ / 4 * D.rrij x i j ≤
      D.n i * (∑ k, 4 * transfer_R x j k * (D.e i j k * D.quad i j k)) + c₂ * D.errij x i j +
        (if D.reg i then 0 else c₂ / 4 * D.rrij x i j) := by
    intro i j
    have hQ : 0 ≤ D.n i * ∑ k, 4 * transfer_R x j k * (D.e i j k * D.quad i j k) :=
      mul_nonneg (h.n_nonneg i) (Finset.sum_nonneg fun k _ => hterm i j k)
    have hE : 0 ≤ c₂ * D.errij x i j := mul_nonneg (by positivity) (trc_errij_nonneg x i j)
    by_cases hreg : D.reg i
    swap
    · simp only [hreg, ite_false]; exact le_add_of_nonneg_left (add_nonneg hQ hE)
    simp only [hreg, ite_true, add_zero]
    by_cases hvφ : D.v i j * D.φ j ≤ 1 / 8
    swap
    · unfold transfer_Core.rrij; simp only [hvφ, ite_false, mul_zero]; linarith
    rcases (h.a_nonneg i).eq_or_lt with hai | hai
    · unfold transfer_Core.rrij; simp [h.C_zero i j hai.symm]; linarith
    rcases (h.n_nonneg i).eq_or_lt with hni | hni
    · unfold transfer_Core.rrij; simp [← hni]; linarith
    rcases (h.a_nonneg j).eq_or_lt with haj | haj
    · unfold transfer_Core.rrij; simp [trc_C_zero' h i j haj.symm]; linarith
    have hΓ := h.Γ_good j i hai hni haj hreg hvφ
    have hAi : 0 < D.A i := by
      by_contra hc; have : D.A i = 0 := le_antisymm (not_lt.1 hc) (trc_A_nonneg D i)
      rw [this] at hΓ; simp at hΓ; linarith
    set S := ∑ k, 4 * transfer_R x j k * ‖D.K j i k‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (by norm_num) (trR_nonneg _ _ _)) (sq_nonneg _)
    have hlow := trc_row_lower h x (i := i) (j := j) haj; rw [← hS] at hlow
    -- the quadratic sum dominates `(31/32)² 4 p² Γ |K_ji|² S`
    have hq1 : (31 / 32) ^ 2 * (4 * D.p i ^ 2 * D.Γ j i * ‖D.K j j i‖ ^ 2) * S ≤
        ∑ k, 4 * transfer_R x j k * (D.e i j k * D.quad i j k) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have he := (trc_e_bounds h i j k).2.2
      have h0 : 0 ≤ 4 * D.p i ^ 2 * D.Γ j i * ‖D.K j j i‖ ^ 2 * (4 * transfer_R x j k) *
          ‖D.K j i k‖ ^ 2 := by
        have := h.Γ_nonneg j i; have := trR_nonneg x j k; positivity
      unfold transfer_Core.quad; nlinarith
    have hK := trc_K_sq h j i
    have hω0 : 0 ≤ D.n i * D.p i := mul_nonneg (h.n_nonneg i) (h.p_nonneg i); have hω1 := h.ω_le i
    -- `n_i p_i² Γ ≥ ω_i/(9 A_i)`
    have hpΓ : D.n i * D.p i / (9 * D.A i) ≤ D.n i * D.p i ^ 2 * D.Γ j i := by
      rw [div_le_iff₀ (by positivity)]
      have : D.n i * D.p i * 1 ≤ D.n i * D.p i * (9 * D.p i * D.A i * D.Γ j i) :=
        mul_le_mul_of_nonneg_left hΓ hω0
      nlinarith
    have hm := sq_nonneg ‖D.F j‖; have hc := sq_nonneg ‖D.C j i‖
    set H := D.ℓ * D.F j * D.C j i / D.a j
    have hCs : ‖D.C i j‖ = ‖D.C j i‖ := by rw [h.C_symm]
    have hrr : D.rrij x i j = D.n i * D.p i * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * D.d x i / D.A i := by
      unfold transfer_Core.rrij; simp only [hvφ, ite_true]; rw [hCs]; field_simp
    have herr : D.errij x i j = ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * ‖H‖ ^ 2 * D.d x j / D.A i +
        2 * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * transfer_R x i j := by
      unfold transfer_Core.errij; simp only [hvφ, ite_true]; rw [hCs]
    rw [hrr, herr]
    -- main chain
    have hmain : c₂ / 4 * (D.n i * D.p i * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * D.d x i / D.A i) -
        c₂ * (D.n i * D.p i) * (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * ‖H‖ ^ 2 * D.d x j / D.A i +
          2 * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * transfer_R x i j) ≤
        (31 / 32) ^ 2 * 4 * (D.n i * D.p i / (9 * D.A i)) * (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2) *
          S := by
      have hX : 0 ≤ (31 / 32) ^ 2 * 4 * (D.n i * D.p i / (9 * D.A i)) *
          (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hlow hX
      have hlhs : (31 / 32) ^ 2 * 4 * (D.n i * D.p i / (9 * D.A i)) *
          (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2) * (D.d x i / 4 - ‖H‖ ^ 2 * D.d x j -
            2 * D.A i * transfer_R x i j) =
          c₂ / 4 * (D.n i * D.p i * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * D.d x i / D.A i) -
          c₂ * (D.n i * D.p i) * (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * ‖H‖ ^ 2 * D.d x j / D.A i +
            2 * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * transfer_R x i j) := by
        rw [hc₂]; field_simp; ring
      linarith
    have hstep : (31 / 32) ^ 2 * 4 * (D.n i * D.p i / (9 * D.A i)) *
        (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2) * S ≤
        D.n i * ((31 / 32) ^ 2 * (4 * D.p i ^ 2 * D.Γ j i * ‖D.K j j i‖ ^ 2) * S) := by
      rw [hK]; have := mul_le_mul_of_nonneg_right hpΓ
        (show 0 ≤ (31 / 32) ^ 2 * 4 * (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2) * S by positivity)
      nlinarith
    have hstep2 := mul_le_mul_of_nonneg_left hq1 (h.n_nonneg i)
    have herr0 : 0 ≤ ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * ‖H‖ ^ 2 * D.d x j / D.A i +
        2 * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * transfer_R x i j := by
      have := trc_d_nonneg D x j; have := trR_nonneg x i j; positivity
    have hc₂0 : 0 ≤ c₂ := by positivity
    have : c₂ * (D.n i * D.p i) * (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * ‖H‖ ^ 2 * D.d x j / D.A i +
        2 * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * transfer_R x i j) ≤ c₂ * (‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 *
          ‖H‖ ^ 2 * D.d x j / D.A i + 2 * ‖D.F j‖ ^ 2 * ‖D.C j i‖ ^ 2 * transfer_R x i j) := by
      have := mul_le_mul_of_nonneg_right hω1 herr0; nlinarith
    linarith
  -- sum the pairs
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpair i j
  simp only [Finset.sum_add_distrib] at hsum; have hrr : D.rr x = ∑ i, ∑ j, D.rrij x i j := rfl
  have hQ : ∑ i, ∑ j, D.n i * ∑ k, 4 * transfer_R x j k * (D.e i j k * D.quad i j k) =
      ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * (D.e i j k * D.quad i j k) := by
    simp only [Finset.mul_sum]
  have hE : ∑ i, ∑ j, c₂ * D.errij x i j ≤ c₂ * (5 / 8 * D.hh x) := by
    calc ∑ i, ∑ j, c₂ * D.errij x i j = c₂ * ∑ j, ∑ i, D.errij x i j := by
          rw [Finset.sum_comm, Finset.mul_sum]; simp only [Finset.mul_sum]
      _ ≤ c₂ * ∑ j, 5 / 8 * (‖D.F j‖ ^ 2 * D.d x j) := by
          gcongr with j _; exact trc_err_sum h x j
      _ = c₂ * (5 / 8 * D.hh x) := by rw [trc_hh_eq h, Finset.mul_sum (a := 5 / 8)]
  have hI : ∑ i, ∑ j, (if D.reg i then 0 else c₂ / 4 * D.rrij x i j) ≤ c₂ * D.hh x := by
    rw [trc_hh_eq h, Finset.mul_sum]; gcongr with i _
    by_cases hi : D.reg i
    · simp only [hi, ite_true, Finset.sum_const_zero]
      have := trc_d_nonneg D x i; positivity
    · simp only [hi, ite_false]
      rw [← Finset.mul_sum]; have := trc_irreg h x hi; nlinarith
  have h1 : ∑ i, ∑ j, c₂ / 4 * D.rrij x i j = c₂ / 4 * D.rr x := by
    rw [hrr, Finset.mul_sum]; simp only [Finset.mul_sum]
  have : 13 / 8 * c₂ * D.hh x = c₂ * (5 / 8 * D.hh x) + c₂ * D.hh x := by ring
  linarith

/-- `‖a + b − c − d‖² ≤ 4(‖a‖² + ‖b‖² + ‖c‖² + ‖d‖²)`. -/
private lemma trc_norm4 (a b c d : ℂ) :
    ‖a + b - c - d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc ‖a + b - c - d‖ ≤ ‖a + b - c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
  have h0 := norm_nonneg (a + b - c - d); have h2 := mul_self_le_mul_self h0 h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- The Schur test with weights `√A_i`: `Σ_j (Σ_i c_ji y_i/√(A_iA_j))² ≤ Σ_i y_i²` when the
rows and columns of `c` sum to at most `A`. -/
private lemma trc_schur (c : ι → ι → ℝ) (A y : ι → ℝ) (hc : ∀ j i, 0 ≤ c j i) (hA : ∀ i, 0 ≤ A i)
    (hrow : ∀ j, ∑ i, c j i ≤ A j) (hcol : ∀ i, ∑ j, c j i ≤ A i) :
    ∑ j, (∑ i, c j i / Real.sqrt (A i * A j) * y i) ^ 2 ≤ ∑ i, y i ^ 2 := by
  have hj : ∀ j, (∑ i, c j i / Real.sqrt (A i * A j) * y i) ^ 2 ≤
      ∑ i, c j i / A i * y i ^ 2 := by
    intro j
    have hf : ∀ i, c j i / Real.sqrt (A i * A j) * y i =
        Real.sqrt (c j i / A j) * (Real.sqrt (c j i / A i) * y i) := by
      intro i; rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg (hc j i) (hA j))]
      have : c j i / A j * (c j i / A i) = (c j i * c j i) / (A i * A j) := by ring
      rw [this, Real.sqrt_div' _ (mul_nonneg (hA i) (hA j)), Real.sqrt_mul_self (hc j i)]
    simp only [hf]; refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h1 : ∑ i, Real.sqrt (c j i / A j) ^ 2 ≤ 1 := by
      simp only [Real.sq_sqrt (div_nonneg (hc j _) (hA j))]; rw [← Finset.sum_div]
      exact div_le_one_of_le₀ (hrow j) (hA j)
    have h2 : ∑ i, (Real.sqrt (c j i / A i) * y i) ^ 2 = ∑ i, c j i / A i * y i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg (hc j i) (hA i))]
    rw [h2]
    have h3 : 0 ≤ ∑ i, c j i / A i * y i ^ 2 := Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (hc j i) (hA i)) (sq_nonneg _)
    nlinarith
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ∑ j, c j i / A i * y i ^ 2 = (∑ j, c j i) / A i * y i ^ 2 := by
    rw [Finset.sum_div, Finset.sum_mul]
  rw [this]; have h4 : (∑ j, c j i) / A i ≤ 1 := div_le_one_of_le₀ (hcol i) (hA i)
  have h5 : 0 ≤ (∑ j, c j i) / A i := div_nonneg (Finset.sum_nonneg fun j _ => hc j i) (hA i)
  nlinarith [sq_nonneg (y i)]

/-- `|x_i − x_k|² = r_ik²` for the complex cast. -/
private lemma trc_norm_x (x : ι → ℝ) (i k : ι) : ‖((x i - x k : ℝ) : ℂ)‖ ^ 2 =
    transfer_R x i k := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl

/-- The vector `V_jk = Σ_i ω_i μ_i^{(j)} K_ji K_ik (x_i − x_k)` of the second linear term. -/
def transfer_Core.V (D : transfer_Core ι) (x : ι → ℝ) (j k : ι) : ℂ :=
  ∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.K j j i * D.K j i k * ((x i - x k : ℝ) : ℂ)

/-- `|ω_i| ≤ 1`. -/
private lemma trc_ω_norm {D : transfer_Core ι} (h : D.Hyp) (i : ι) : ‖((D.n i * D.p i : ℝ) : ℂ)‖ ≤
    1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.n_nonneg i)
    (h.p_nonneg i))]
  exact h.ω_le i

/-- Part (i) of the second linear term: the mean `μ_i` against the contraction `C`. -/
private lemma trc_V1 {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    ∑ j, ∑ k, ‖D.F j‖ ^ 2 * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) * D.μ0 i * D.C i k *
      ((x i - x k : ℝ) : ℂ))‖ ^ 2 ≤ D.Cμ ^ 2 / 4 * D.hh x := by
  set Y : ι → ι → ℂ := fun i k => ((D.n i * D.p i : ℝ) : ℂ) * D.μ0 i * D.C i k *
    ((x i - x k : ℝ) : ℂ)
  have hY : ∀ i k, ‖Y i k‖ ^ 2 ≤ D.Cμ ^ 2 * (‖D.F i‖ ^ 2 * (‖D.C i k‖ ^ 2 * transfer_R x i k)) := by
    intro i k; simp only [Y, norm_mul]; rw [← trc_norm_x]; have h1 := trc_ω_norm h i
    have h2 := h.μ0_le i; have h3 : 0 ≤ ‖D.μ0 i‖ := norm_nonneg _
    have h4 : ‖((D.n i * D.p i : ℝ) : ℂ)‖ * ‖D.μ0 i‖ ≤ D.Cμ * ‖D.F i‖ := by
      calc _ ≤ 1 * ‖D.μ0 i‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact h2
    have h5 : 0 ≤ ‖((D.n i * D.p i : ℝ) : ℂ)‖ * ‖D.μ0 i‖ := by positivity
    have := mul_self_le_mul_self h5 h4
    have h6 : 0 ≤ ‖D.C i k‖ ^ 2 * ‖((x i - x k : ℝ) : ℂ)‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this h6]
  calc ∑ j, ∑ k, ‖D.F j‖ ^ 2 * ‖∑ i, D.C j i * Y i k‖ ^ 2
      ≤ ∑ j, ∑ k, ‖∑ i, Y i k * D.C i j‖ ^ 2 := by
        gcongr with j _ k _
        have : ∑ i, D.C j i * Y i k = ∑ i, Y i k * D.C i j := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [h.C_symm j i, mul_comm]
        rw [this]; have := trc_F_sq_le h j; have := sq_nonneg ‖∑ i, Y i k * D.C i j‖; nlinarith
    _ = ∑ k, ∑ j, ‖∑ i, Y i k * D.C i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k, ∑ i, ‖Y i k‖ ^ 2 := Finset.sum_le_sum fun k _ => h.C_ctr (fun i => Y i k)
    _ ≤ ∑ k, ∑ i, D.Cμ ^ 2 * (‖D.F i‖ ^ 2 * (‖D.C i k‖ ^ 2 * transfer_R x i k)) := by
        gcongr with k _ i _; exact hY i k
    _ = D.Cμ ^ 2 / 4 * D.hh x := by
        rw [Finset.sum_comm, trc_hh_eq h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold transfer_Core.d; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-- Part (ii) of the second linear term: the differences `μ_i^{(j)} − μ_i` by the Schur
test. -/
private lemma trc_V2 {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    ∑ j, ∑ k, ‖D.F j‖ ^ 2 * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) * (D.μ j i - D.μ0 i) *
      D.C i k * ((x i - x k : ℝ) : ℂ))‖ ^ 2 ≤ D.C₃ ^ 2 / 4 * D.hh x := by
  set y : ι → ι → ℝ := fun i k => ‖D.F i‖ * ‖D.C i k‖ * ‖((x i - x k : ℝ) : ℂ)‖
  have hterm : ∀ j i k, ‖D.F j‖ * ‖D.C j i * (((D.n i * D.p i : ℝ) : ℂ) * (D.μ j i - D.μ0 i) *
      D.C i k * ((x i - x k : ℝ) : ℂ))‖ ≤
      D.C₃ * (‖D.C j i‖ ^ 2 / Real.sqrt (D.A i * D.A j) * y i k) := by
    intro j i k; simp only [norm_mul, y]; have hω := trc_ω_norm h i; have hd := h.μ_diff j i
    rcases (Real.sqrt_nonneg (D.A i * D.A j)).eq_or_lt with hs | hs
    · -- a zero weight forces `C_ji = 0`
      have hz : D.A i * D.A j = 0 := by
        have := Real.sqrt_eq_zero'.1 hs.symm
        exact le_antisymm this (mul_nonneg (trc_A_nonneg D i) (trc_A_nonneg D j))
      have hC : D.C j i = 0 := by
        rcases mul_eq_zero.1 hz with hz | hz
        · have := trc_C_le_A D i j
          rw [hz, ← h.C_symm] at this
          exact norm_eq_zero.1 (by nlinarith [norm_nonneg (D.C j i)])
        · have := trc_C_le_A D j i
          rw [hz] at this
          exact norm_eq_zero.1 (by nlinarith [norm_nonneg (D.C j i)])
      simp [hC]
    · have hCs : ‖D.C i j‖ = ‖D.C j i‖ := by rw [h.C_symm]
      rw [hCs] at hd; have hd' : ‖D.F j‖ * ‖D.μ j i - D.μ0 i‖ ≤ D.C₃ * ‖D.F i‖ * ‖D.C j i‖ /
          Real.sqrt (D.A i * D.A j) := by
        rw [le_div_iff₀ hs]; exact hd
      have h0 : 0 ≤ ‖D.C j i‖ * ‖D.C i k‖ * ‖((x i - x k : ℝ) : ℂ)‖ := by positivity
      have h1 : ‖D.F j‖ * (‖D.C j i‖ * (‖((D.n i * D.p i : ℝ) : ℂ)‖ * ‖D.μ j i - D.μ0 i‖ *
          ‖D.C i k‖ * ‖((x i - x k : ℝ) : ℂ)‖)) ≤
          ‖D.F j‖ * ‖D.μ j i - D.μ0 i‖ * (‖D.C j i‖ * ‖D.C i k‖ *
            ‖((x i - x k : ℝ) : ℂ)‖) := by
        have := mul_le_mul_of_nonneg_left hω (show 0 ≤ ‖D.F j‖ * ‖D.μ j i - D.μ0 i‖ *
          (‖D.C j i‖ * ‖D.C i k‖ * ‖((x i - x k : ℝ) : ℂ)‖) by positivity)
        nlinarith
      refine h1.trans ((mul_le_mul_of_nonneg_right hd' h0).trans (le_of_eq ?_)); field_simp
  have hk : ∀ k, ∑ j, ‖D.F j‖ ^ 2 * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) *
      (D.μ j i - D.μ0 i) * D.C i k * ((x i - x k : ℝ) : ℂ))‖ ^ 2 ≤
      D.C₃ ^ 2 * ∑ i, y i k ^ 2 := by
    intro k
    have hj : ∀ j, ‖D.F j‖ ^ 2 * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) *
        (D.μ j i - D.μ0 i) * D.C i k * ((x i - x k : ℝ) : ℂ))‖ ^ 2 ≤
        D.C₃ ^ 2 * (∑ i, ‖D.C j i‖ ^ 2 / Real.sqrt (D.A i * D.A j) * y i k) ^ 2 := by
      intro j
      have h1 : ‖D.F j‖ * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) *
          (D.μ j i - D.μ0 i) * D.C i k * ((x i - x k : ℝ) : ℂ))‖ ≤
          D.C₃ * ∑ i, ‖D.C j i‖ ^ 2 / Real.sqrt (D.A i * D.A j) * y i k := by
        rw [Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hterm j i k
      have h0 : 0 ≤ ‖D.F j‖ * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) *
          (D.μ j i - D.μ0 i) * D.C i k * ((x i - x k : ℝ) : ℂ))‖ := by positivity
      have := mul_self_le_mul_self h0 h1; nlinarith
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine trc_schur (fun j i => ‖D.C j i‖ ^ 2) D.A (fun i => y i k) (fun _ _ => sq_nonneg _)
      (trc_A_nonneg D) (fun j => le_rfl) (fun i => ?_)
    have : ∑ j, ‖D.C j i‖ ^ 2 = D.A i := by
      unfold transfer_Core.A; refine Finset.sum_congr rfl fun j _ => ?_; rw [h.C_symm]
    rw [this]
  calc _ = ∑ k, ∑ j, ‖D.F j‖ ^ 2 * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) *
        (D.μ j i - D.μ0 i) * D.C i k * ((x i - x k : ℝ) : ℂ))‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k, D.C₃ ^ 2 * ∑ i, y i k ^ 2 := Finset.sum_le_sum fun k _ => hk k
    _ = D.C₃ ^ 2 / 4 * D.hh x := by
        rw [← Finset.mul_sum, Finset.sum_comm, trc_hh_eq h, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold transfer_Core.d; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [y, mul_pow, trc_norm_x]; ring

/-- `|P_j| ≤ C_μ φ_j` for `P_j = Σ_i ω_i μ_i^{(j)} C_ji H_ji`. -/
private lemma trc_P_le {D : transfer_Core ι} (h : D.Hyp) (j : ι) :
    ‖∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.C j i * (D.ℓ * D.F j * D.C j i / D.a j)‖ ≤
      D.Cμ * D.φ j := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i, ‖((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.C j i *
      (D.ℓ * D.F j * D.C j i / D.a j)‖ ≤ D.Cμ * (D.ℓ * ‖D.F j‖ / D.a j) * ‖D.C j i‖ ^ 2 := by
    intro i
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h.ℓ_nonneg, abs_of_nonneg (h.a_nonneg j)]
    have hω : |D.n i| * |D.p i| ≤ 1 := by
      rw [← abs_mul, abs_of_nonneg (mul_nonneg (h.n_nonneg i) (h.p_nonneg i))]; exact h.ω_le i
    have hμ := h.μ_le j i
    have h0 : 0 ≤ D.ℓ * ‖D.F j‖ / D.a j * ‖D.C j i‖ ^ 2 := by
      have := h.ℓ_nonneg; have := h.a_nonneg j; positivity
    have h1 : |D.n i| * |D.p i| * ‖D.μ j i‖ ≤ D.Cμ := by
      calc _ ≤ 1 * ‖D.μ j i‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hμ
    have := mul_le_mul_of_nonneg_right h1 h0
    have e : |D.n i| * |D.p i| * ‖D.μ j i‖ * ‖D.C j i‖ * (D.ℓ * ‖D.F j‖ * ‖D.C j i‖ / D.a j) =
        |D.n i| * |D.p i| * ‖D.μ j i‖ * (D.ℓ * ‖D.F j‖ / D.a j * ‖D.C j i‖ ^ 2) := by ring
    rw [e]; nlinarith
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; unfold transfer_Core.φ transfer_Core.A; ring

/-- Part (iii) of the second linear term. -/
private lemma trc_V3 {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    ∑ j, ∑ k, ‖D.F j‖ ^ 2 * ‖D.C j k * ((x j - x k : ℝ) : ℂ) * ∑ i, ((D.n i * D.p i : ℝ) : ℂ) *
      D.μ j i * D.C j i * (D.ℓ * D.F j * D.C j i / D.a j)‖ ^ 2 ≤ D.Cμ ^ 2 / 4 * D.hh x := by
  rw [trc_hh_eq h, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hP := trc_P_le h j
  have hφ0 : 0 ≤ D.φ j := by
    unfold transfer_Core.φ
    have := h.ℓ_nonneg; have := trc_A_nonneg D j; have := h.a_nonneg j; positivity
  have hφ1 := h.phi_le j
  have hP' : ‖∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.C j i *
      (D.ℓ * D.F j * D.C j i / D.a j)‖ ^ 2 ≤ D.Cμ ^ 2 := by
    have h1 : D.Cμ * D.φ j ≤ D.Cμ := by nlinarith [h.Cμ_nonneg]
    have h0 := norm_nonneg (∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.C j i *
      (D.ℓ * D.F j * D.C j i / D.a j))
    nlinarith [mul_self_le_mul_self h0 (hP.trans h1)]
  unfold transfer_Core.d; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow, trc_norm_x]
  have h0 : 0 ≤ ‖D.F j‖ ^ 2 * (‖D.C j k‖ ^ 2 * transfer_R x j k) := by
    have := trR_nonneg x j k; positivity
  nlinarith [mul_le_mul_of_nonneg_left hP' h0]

/-- Part (iv) of the second linear term. -/
private lemma trc_V4 {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    ∑ j, ∑ k, ‖D.F j‖ ^ 2 * ‖D.C j k * ∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.C j i *
      (D.ℓ * D.F j * D.C j i / D.a j) * ((x i - x j : ℝ) : ℂ)‖ ^ 2 ≤
      D.Cμ ^ 2 / 4 * D.hh x := by
  rw [trc_hh_eq h, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  set P := ∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.C j i *
      (D.ℓ * D.F j * D.C j i / D.a j) * ((x i - x j : ℝ) : ℂ)
  set q := D.ℓ * ‖D.F j‖ / D.a j
  have hq : 0 ≤ q := by have := h.ℓ_nonneg; have := h.a_nonneg j; positivity
  have hP : ‖P‖ ≤ D.Cμ * q * ∑ i, ‖D.C j i‖ * (‖D.C j i‖ * ‖((x i - x j : ℝ) : ℂ)‖) := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h.ℓ_nonneg, abs_of_nonneg (h.a_nonneg j)]
    have hω : |D.n i| * |D.p i| ≤ 1 := by
      rw [← abs_mul, abs_of_nonneg (mul_nonneg (h.n_nonneg i) (h.p_nonneg i))]; exact h.ω_le i
    have hμ := h.μ_le j i
    have h1 : |D.n i| * |D.p i| * ‖D.μ j i‖ ≤ D.Cμ := by
      calc _ ≤ 1 * ‖D.μ j i‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hμ
    have h0 : 0 ≤ q * (‖D.C j i‖ * (‖D.C j i‖ * |x i - x j|)) := by positivity
    have := mul_le_mul_of_nonneg_right h1 h0
    have e : |D.n i| * |D.p i| * ‖D.μ j i‖ * ‖D.C j i‖ * (D.ℓ * ‖D.F j‖ * ‖D.C j i‖ / D.a j) *
        |x i - x j| = |D.n i| * |D.p i| * ‖D.μ j i‖ * (q * (‖D.C j i‖ * (‖D.C j i‖ *
          |x i - x j|))) := by simp only [q]; ring
    rw [e]; nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖D.C j i‖)
    (fun i => ‖D.C j i‖ * ‖((x i - x j : ℝ) : ℂ)‖)
  have hd : ∑ i, (‖D.C j i‖ * ‖((x i - x j : ℝ) : ℂ)‖) ^ 2 = D.d x j / 4 := by
    unfold transfer_Core.d; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, trc_norm_x, trR_symm]; ring
  have hA : ∑ i, ‖D.C j i‖ ^ 2 = D.A j := rfl; rw [hd, hA] at hcs
  have hS0 : 0 ≤ ∑ i, ‖D.C j i‖ * (‖D.C j i‖ * ‖((x i - x j : ℝ) : ℂ)‖) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hP2 : ‖P‖ ^ 2 ≤ D.Cμ ^ 2 * q ^ 2 * (D.A j * (D.d x j / 4)) := by
    have h0 := norm_nonneg P; have := mul_self_le_mul_self h0 hP; have hc := h.Cμ_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ D.Cμ ^ 2 * q ^ 2 by positivity)]
  have hrow : ∑ k, ‖D.F j‖ ^ 2 * ‖D.C j k * P‖ ^ 2 = ‖D.F j‖ ^ 2 * D.A j * ‖P‖ ^ 2 := by
    unfold transfer_Core.A; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, mul_pow]; ring
  rw [hrow]
  have hφ : q * D.A j ≤ 1 := by
    have := h.phi_le j; unfold transfer_Core.φ at this; simp only [q]
    rwa [div_mul_eq_mul_div]
  have hφ0 : 0 ≤ q * D.A j := mul_nonneg hq (trc_A_nonneg D j); have hm := sq_nonneg ‖D.F j‖
  have hdj := trc_d_nonneg D x j; have hAj := trc_A_nonneg D j
  calc ‖D.F j‖ ^ 2 * D.A j * ‖P‖ ^ 2 ≤ ‖D.F j‖ ^ 2 * D.A j *
        (D.Cμ ^ 2 * q ^ 2 * (D.A j * (D.d x j / 4))) := by gcongr
    _ = D.Cμ ^ 2 / 4 * (‖D.F j‖ ^ 2 * D.d x j) * (q * D.A j) ^ 2 := by ring
    _ ≤ D.Cμ ^ 2 / 4 * (‖D.F j‖ ^ 2 * D.d x j) * 1 := by
        gcongr; nlinarith
    _ = _ := by ring

/-- `Σ_jk |V_jk|² ≤ (3C_μ² + C₃²) 𝓗`, from (41.12) and (41.14). -/
private lemma trc_V {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    ∑ j, ∑ k, ‖D.V x j k‖ ^ 2 ≤ (3 * D.Cμ ^ 2 + D.C₃ ^ 2) * D.hh x := by
  set T1 : ι → ι → ℝ := fun j k => ‖D.F j‖ ^ 2 * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) *
    D.μ0 i * D.C i k * ((x i - x k : ℝ) : ℂ))‖ ^ 2
  set T2 : ι → ι → ℝ := fun j k => ‖D.F j‖ ^ 2 * ‖∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) *
    (D.μ j i - D.μ0 i) * D.C i k * ((x i - x k : ℝ) : ℂ))‖ ^ 2
  set T3 : ι → ι → ℝ := fun j k => ‖D.F j‖ ^ 2 * ‖D.C j k * ((x j - x k : ℝ) : ℂ) *
    ∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.C j i * (D.ℓ * D.F j * D.C j i / D.a j)‖ ^ 2
  set T4 : ι → ι → ℝ := fun j k => ‖D.F j‖ ^ 2 * ‖D.C j k * ∑ i, ((D.n i * D.p i : ℝ) : ℂ) *
    D.μ j i * D.C j i * (D.ℓ * D.F j * D.C j i / D.a j) * ((x i - x j : ℝ) : ℂ)‖ ^ 2
  have hpt : ∀ j k, ‖D.V x j k‖ ^ 2 ≤ 4 * (T1 j k + T2 j k + T3 j k + T4 j k) := by
    intro j k; rcases (h.a_nonneg j).eq_or_lt with haj | haj
    · have : D.V x j k = 0 := by
        unfold transfer_Core.V
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [h.K_row, h.C_zero j i haj.symm]; ring
      rw [this, norm_zero]
      have : 0 ≤ T1 j k + T2 j k + T3 j k + T4 j k := by
        simp only [T1, T2, T3, T4]; positivity
      norm_num; linarith
    set a := ∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) * D.μ0 i * D.C i k * ((x i - x k : ℝ) : ℂ))
    set b := ∑ i, D.C j i * (((D.n i * D.p i : ℝ) : ℂ) * (D.μ j i - D.μ0 i) * D.C i k *
      ((x i - x k : ℝ) : ℂ))
    set c := D.C j k * ((x j - x k : ℝ) : ℂ) * ∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i *
      D.C j i * (D.ℓ * D.F j * D.C j i / D.a j)
    set d := D.C j k * ∑ i, ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.C j i *
      (D.ℓ * D.F j * D.C j i / D.a j) * ((x i - x j : ℝ) : ℂ)
    have hV : D.V x j k = Complex.I * D.F j * (a + b - c - d) := by
      simp only [a, b, c, d, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      unfold transfer_Core.V
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.K_row, h.K_off j i k haj]; push_cast; ring
    rw [hV, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow]; have := trc_norm4 a b c d
    have hm := sq_nonneg ‖D.F j‖
    have e : 4 * (T1 j k + T2 j k + T3 j k + T4 j k) =
        ‖D.F j‖ ^ 2 * (4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2)) := by
      simp only [T1, T2, T3, T4, a, b, c, d]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left this hm
  have h1 := trc_V1 h x; have h2 := trc_V2 h x; have h3 := trc_V3 h x; have h4 := trc_V4 h x
  calc ∑ j, ∑ k, ‖D.V x j k‖ ^ 2 ≤ ∑ j, ∑ k, 4 * (T1 j k + T2 j k + T3 j k + T4 j k) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt j k
    _ = 4 * ((∑ j, ∑ k, T1 j k) + (∑ j, ∑ k, T2 j k) + (∑ j, ∑ k, T3 j k) + ∑ j, ∑ k, T4 j k) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        simp only [T1, T2, T3, T4]; nlinarith

/-- The linear terms of (41.15) cost at most `(8C_μ + 4 + 26C_μ² + 8C₃²) 𝓗`. -/
private lemma trc_lin {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    -((8 * D.Cμ + 4 + 26 * D.Cμ ^ 2 + 8 * D.C₃ ^ 2) * D.hh x) ≤
      ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * (D.e i j k * D.lin i j k) := by
  have hCμ := h.Cμ_nonneg
  -- the correction from `E_j² E_k² − 1`
  have hcorr : ∀ i j k, |D.n i * (4 * transfer_R x j k * ((D.e i j k - 1) * D.lin i j k))| ≤
      ((if j = i then 1 else 0) + (if k = i then 1 else 0)) *
        (16 * D.Cμ * (transfer_R x j k * ‖D.K j j k‖ ^ 2)) := by
    intro i j k; have hR := trR_nonneg x j k; have hp0 := h.p_nonneg i; have hp1 := h.p_le i
    have hn := h.n_nonneg i; have hω := h.ω_le i
    by_cases hji : j = i ∨ k = i
    · have hKK : ‖D.K j j k‖ * ‖D.K j j i‖ * ‖D.K j i k‖ ≤ ‖D.K j j k‖ ^ 2 := by
        rcases hji with hji | hki
        · subst hji
          have := trc_K_le h j j j; have := norm_nonneg (D.K j j k); nlinarith
        · subst hki
          have := trc_K_le h j k k; have := norm_nonneg (D.K j j k); nlinarith
      have hlin : |D.lin i j k| ≤ 4 * D.p i * D.Cμ * ‖D.K j j k‖ ^ 2 := by
        unfold transfer_Core.lin; rw [abs_mul, abs_two]
        refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)).trans ?_
        simp only [norm_mul, Complex.norm_conj, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hp0, Complex.norm_ofNat]
        have hμ := h.μ_le j i
        have h0 : 0 ≤ ‖D.K j j k‖ * ‖D.K j j i‖ * ‖D.K j i k‖ := by positivity
        have := mul_le_mul_of_nonneg_left hμ h0
        nlinarith [mul_le_mul_of_nonneg_left hKK (show 0 ≤ D.p i * D.Cμ by positivity),
          norm_nonneg (D.μ j i)]
      have he := trc_e_bounds h i j k
      have he' : |D.e i j k - 1| ≤
          D.p i * ((if j = i then 1 else 0) + (if k = i then 1 else 0)) := by
        rw [abs_le]; constructor <;> linarith [he.1, he.2.1]
      rw [abs_mul, abs_of_nonneg hn, abs_mul, abs_mul, abs_mul, abs_of_nonneg hR,
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have hI : 0 ≤ ((if j = i then (1:ℝ) else 0) + (if k = i then 1 else 0)) := by
        split_ifs <;> norm_num
      have hX : |D.e i j k - 1| * |D.lin i j k| ≤
          D.p i * ((if j = i then 1 else 0) + (if k = i then 1 else 0)) *
            (4 * D.p i * D.Cμ * ‖D.K j j k‖ ^ 2) :=
        mul_le_mul he' hlin (abs_nonneg _) (by positivity)
      have hK0 := sq_nonneg ‖D.K j j k‖
      have hpp : D.n i * D.p i * D.p i ≤ 1 := by nlinarith
      calc D.n i * (4 * transfer_R x j k * (|D.e i j k - 1| * |D.lin i j k|))
          ≤ D.n i * (4 * transfer_R x j k * (D.p i * ((if j = i then 1 else 0) +
            (if k = i then 1 else 0)) * (4 * D.p i * D.Cμ * ‖D.K j j k‖ ^ 2))) := by gcongr
        _ = (D.n i * D.p i * D.p i) * (((if j = i then 1 else 0) + (if k = i then 1 else 0)) *
            (16 * D.Cμ * (transfer_R x j k * ‖D.K j j k‖ ^ 2))) := by ring
        _ ≤ 1 * (((if j = i then 1 else 0) + (if k = i then 1 else 0)) *
            (16 * D.Cμ * (transfer_R x j k * ‖D.K j j k‖ ^ 2))) := by gcongr
        _ = _ := one_mul _
    · push Not at hji
      have he : D.e i j k = 1 := by unfold transfer_Core.e; simp [hji.1, hji.2]
      rw [he]; simp [hji.1, hji.2]
  have hcorr_sum : |∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * ((D.e i j k - 1) * D.lin i j k)| ≤
      8 * D.Cμ * D.hh x := by
    have : ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * ((D.e i j k - 1) * D.lin i j k) =
        ∑ i, ∑ j, ∑ k, D.n i * (4 * transfer_R x j k * ((D.e i j k - 1) * D.lin i j k)) := by
      simp only [Finset.mul_sum]
    rw [this]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => hcorr i j k).trans (le_of_eq ?_)
    rw [trc_sum3]; unfold transfer_Core.hh; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  -- the main linear term
  set w : ι → ι → ι → ℂ := fun i j k => ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i *
    ((transfer_R x j k : ℝ) : ℂ) * starRingEnd ℂ (D.K j j k) * D.K j j i * D.K j i k
  have hw : ∀ i j k, D.n i * (4 * transfer_R x j k * D.lin i j k) = 16 * (Complex.I *
      w i j k).re := by
    intro i j k; unfold transfer_Core.lin
    have e1 : ((D.n i * (4 * transfer_R x j k * 2) : ℝ) : ℂ) * (starRingEnd ℂ (D.K j j k) *
        (2 * Complex.I * D.p i * D.μ j i * D.K j j i * D.K j i k)) =
        ((16 : ℝ) : ℂ) * (Complex.I * w i j k) := by
      simp only [w]; push_cast; ring
    have e2 := congrArg Complex.re e1; rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at e2
    rw [← e2]; ring
  set L : ι → ι → ℂ := fun j k => D.K j j k * ((x j - x k : ℝ) : ℂ)
  set Dm : ι → ι → ℂ := fun j i => ((D.n i * D.p i : ℝ) : ℂ) * D.μ j i * D.K j j i *
    ((x j - x i : ℝ) : ℂ)
  have hQ : ∀ j k, ∑ i, w i j k = starRingEnd ℂ (L j k) *
      ((∑ i, Dm j i * D.K j i k) + D.V x j k) := by
    intro j k; unfold transfer_Core.V; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, L, Dm, map_mul, Complex.conj_ofReal, transfer_R]; push_cast; ring
  have hQj : ∀ j, ‖∑ k, ∑ i, w i j k‖ ≤ (1 + D.Cμ ^ 2 / 2) * (∑ k, transfer_R x j k *
      ‖D.K j j k‖ ^ 2) +
      1 / 2 * ∑ k, ‖D.V x j k‖ ^ 2 := by
    intro j
    have hL : ∀ k, ‖L j k‖ ^ 2 = transfer_R x j k * ‖D.K j j k‖ ^ 2 := by
      intro k; simp only [L, norm_mul, mul_pow, trc_norm_x]; ring
    have hP : ∑ k, ‖∑ i, Dm j i * D.K j i k‖ ^ 2 ≤ D.Cμ ^ 2 * ∑ k, transfer_R x j k *
        ‖D.K j j k‖ ^ 2 := by
      refine (h.K_ctr j (Dm j)).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Dm, norm_mul]; rw [mul_pow, mul_pow, mul_pow, trc_norm_x]
      have hω := trc_ω_norm h i; have hμ := h.μ_le j i
      have h1 : ‖((D.n i * D.p i : ℝ) : ℂ)‖ ^ 2 * ‖D.μ j i‖ ^ 2 ≤ D.Cμ ^ 2 := by
        have h0 : ‖((D.n i * D.p i : ℝ) : ℂ)‖ * ‖D.μ j i‖ ≤ D.Cμ := by
          calc _ ≤ 1 * ‖D.μ j i‖ := by gcongr
            _ ≤ _ := by rw [one_mul]; exact hμ
        have := mul_self_le_mul_self (by positivity) h0
        nlinarith
      have h2 : 0 ≤ ‖D.K j j i‖ ^ 2 *
          transfer_R x j i := mul_nonneg (sq_nonneg _) (trR_nonneg _ _ _)
      nlinarith [mul_le_mul_of_nonneg_right h1 h2]
    calc ‖∑ k, ∑ i, w i j k‖ ≤ ∑ k, ‖∑ i, w i j k‖ := norm_sum_le _ _
      _ ≤ ∑ k, (‖L j k‖ ^ 2 + 1 / 2 * ‖∑ i, Dm j i * D.K j i k‖ ^ 2 +
          1 / 2 * ‖D.V x j k‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hQ, norm_mul, Complex.norm_conj]
        have := norm_add_le (∑ i, Dm j i * D.K j i k) (D.V x j k); have h0 := norm_nonneg (L j k)
        nlinarith [sq_nonneg (‖L j k‖ - ‖∑ i, Dm j i * D.K j i k‖),
          sq_nonneg (‖L j k‖ - ‖D.V x j k‖), mul_le_mul_of_nonneg_left this h0]
      _ = (∑ k, transfer_R x j k * ‖D.K j j k‖ ^ 2) + 1 / 2 * (∑ k, ‖∑ i, Dm j i * D.K j i k‖ ^ 2) +
          1 / 2 * ∑ k, ‖D.V x j k‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hL]
      _ ≤ _ := by nlinarith [hP]
  have hmain : -((4 + 26 * D.Cμ ^ 2 + 8 * D.C₃ ^ 2) * D.hh x) ≤
      ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * D.lin i j k := by
    have e : ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * D.lin i j k =
        ∑ j, 16 * (Complex.I * ∑ k, ∑ i, w i j k).re := by
      have : ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * D.lin i j k =
          ∑ i, ∑ j, ∑ k, D.n i * (4 * transfer_R x j k * D.lin i j k) := by
        simp only [Finset.mul_sum]
      rw [this, trc_sum3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hw i j k
    rw [e]
    have hre : ∀ j, -(16 * ‖∑ k, ∑ i, w i j k‖) ≤ 16 * (Complex.I * ∑ k, ∑ i, w i j k).re := by
      intro j; have := Complex.abs_re_le_norm (Complex.I * ∑ k, ∑ i, w i j k)
      rw [norm_mul, Complex.norm_I, one_mul] at this; have := (abs_le.1 this).1; linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hre j
    have hQs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hQj j
    have hV := trc_V h x
    have hhh : D.hh x = 4 * ∑ j, ∑ k, transfer_R x j k * ‖D.K j j k‖ ^ 2 := by
      unfold transfer_Core.hh; simp only [Finset.mul_sum]; ring_nf
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hQs
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum; nlinarith
  have hsplit : ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * (D.e i j k * D.lin i j k) =
      (∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * D.lin i j k) +
        ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * ((D.e i j k - 1) * D.lin i j k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit]; have := (abs_le.1 hcorr_sum).1; linarith

/-- (41.11) for scalar data at one state: `𝓛𝓗 ≥ c𝓡 − C𝓗`. -/
private lemma trc_main {D : transfer_Core ι} (h : D.Hyp) (x : ι → ℝ) :
    (4 / 9 * (31 / 32) ^ 2 / 4) * D.rr x -
      (2 + (8 * D.Cμ + 4 + 26 * D.Cμ ^ 2 + 8 * D.C₃ ^ 2) + 13 / 8 * (4 / 9 * (31 / 32) ^ 2)) *
        D.hh x ≤ D.gen x := by
  have h1 := trc_loss h x; have h2 := trc_lin h x; have h3 := trc_quad h x
  have e : D.gen x = (∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * ((D.e i j k - 1) *
      ‖D.K j j k‖ ^ 2)) +
      (∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * (D.e i j k * D.lin i j k)) +
      ∑ i, D.n i * ∑ j, ∑ k, 4 * transfer_R x j k * (D.e i j k * D.quad i j k) := by
    unfold transfer_Core.gen; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e]; linarith

end Core


/-! ### Unitary contractions, expectations and coordinates -/

section Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix preserves the norm of row vectors: `Σ_k |Σ_i u_i S_ik|² = Σ_i |u_i|²`. -/
private lemma tr_unit_vecMul {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (u : ι → ℂ) :
    ∑ k, ‖∑ i, u i * S i k‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  have h1 : S * star S = 1 := Matrix.mem_unitaryGroup_iff.1 hS
  have hw : ∀ k, ∑ i, u i * S i k = (u ᵥ* S) k := fun k => rfl
  have key : (u ᵥ* S) ⬝ᵥ star (u ᵥ* S) = u ⬝ᵥ star u := by
    rw [Matrix.star_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [show S * Sᴴ = 1 from h1, Matrix.one_mulVec]
  have hn : ∀ w : ι → ℂ, ((∑ k, ‖w k‖ ^ 2 : ℝ) : ℂ) = w ⬝ᵥ star w := by
    intro w; push_cast; unfold dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj']
  simp only [hw]; exact_mod_cast (hn (u ᵥ* S)).trans (key.trans (hn u).symm)

/-- `K = d (S − 1) d/(2i)` is a row contraction for a unitary `S` and `0 ≤ d ≤ 1`. -/
private lemma tr_ctr {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (d : ι → ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (K : Matrix ι ι ℂ)
    (hK : ∀ i k, 2 * Complex.I * K i k = d i * (S - 1) i k * d k) (u : ι → ℂ) :
    ∑ k, ‖∑ i, u i * K i k‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := by
  set u' : ι → ℂ := fun i => u i * d i
  have hrow : ∀ k, 2 * ‖∑ i, u i * K i k‖ = d k * ‖(∑ i, u' i * S i k) - u' k‖ := by
    intro k
    have : 2 * Complex.I * ∑ i, u i * K i k = d k * ((∑ i, u' i * S i k) - u' k) := by
      rw [Finset.mul_sum]
      have e : ∀ i, 2 * Complex.I * (u i * K i k) = d k * (u' i * (S - 1) i k) := by
        intro i; rw [mul_left_comm, hK]; simp only [u']; ring
      simp only [e, ← Finset.mul_sum]; congr 1
      simp only [Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 := congrArg norm this
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hd0 k), Complex.norm_ofNat, mul_one] at h2
    exact h2
  have hk : ∀ k, ‖∑ i, u i * K i k‖ ^ 2 ≤
      (‖∑ i, u' i * S i k‖ ^ 2 + ‖u' k‖ ^ 2) / 2 := by
    intro k; have h1 := hrow k; have h2 := norm_sub_le (∑ i, u' i * S i k) (u' k); have h3 := hd0 k
    have h4 := hd1 k
    have h5 : 2 * ‖∑ i, u i * K i k‖ ≤ ‖∑ i, u' i * S i k‖ + ‖u' k‖ := by
      rw [h1]
      calc d k * ‖(∑ i, u' i * S i k) - u' k‖ ≤ 1 * ‖(∑ i, u' i * S i k) - u' k‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact h2
    have h6 := norm_nonneg (∑ i, u i * K i k); nlinarith [sq_nonneg (‖∑ i, u' i * S i k‖ - ‖u' k‖)]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, tr_unit_vecMul hS u']
  have : ∑ i, ‖u' i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [u', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd0 i)]
    have h1 := hd1 i; have h2 := hd0 i
    have h3 : d i ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖u i‖); nlinarith
  linarith

/-- The expectation of `|X + c γ Y|²` over one fresh shift: `|X|² + 2 Re(X̄ c μ Y) + |c|² 𝖤|γ|²
|Y|²`, when `cY = 0` or `|s| < 1`. -/
private lemma tr_expect {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) (t : ℂ)
    (X Y c : ℂ) (h : c * Y = 0 ∨ ‖t‖ < 1) :
    Integrable (fun z => ‖X + c * closeGamma t (closePhase β z) * Y‖ ^ 2) ν ∧
    ∫ z, ‖X + c * closeGamma t (closePhase β z) * Y‖ ^ 2 ∂ν =
      ‖X‖ ^ 2 + 2 * (starRingEnd ℂ X * (c * closeMean ν β t * Y)).re +
        ‖c‖ ^ 2 * (∫ z, ‖closeGamma t (closePhase β z)‖ ^ 2 ∂ν) * ‖Y‖ ^ 2 := by
  rcases h with h | h
  · have e : ∀ z, X + c * closeGamma t (closePhase β z) * Y = X := by
      intro z; rw [mul_right_comm, h, zero_mul, add_zero]
    simp only [e, integral_const, probReal_univ, one_smul]; refine ⟨integrable_const _, ?_⟩
    have h1 : c * closeMean ν β t * Y = 0 := by rw [mul_right_comm, h, zero_mul]
    have h2 : ‖c‖ ^ 2 * ‖Y‖ ^ 2 = 0 := by rw [← mul_pow, ← norm_mul, h, norm_zero]; ring
    rw [h1, mul_zero, Complex.zero_re, mul_zero, add_zero, mul_right_comm, h2, zero_mul,
      add_zero]
  · have hpt : ∀ z, ‖X + c * closeGamma t (closePhase β z) * Y‖ ^ 2 =
        ‖X‖ ^ 2 + 2 * (starRingEnd ℂ X * (c * Y) * closeGamma t (closePhase β z)).re +
          ‖c‖ ^ 2 * ‖Y‖ ^ 2 * ‖closeGamma t (closePhase β z)‖ ^ 2 := by
      intro z
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_mul, norm_mul]
      have : (X * starRingEnd ℂ (c * closeGamma t (closePhase β z) * Y)).re =
          (starRingEnd ℂ X * (c * Y) * closeGamma t (closePhase β z)).re := by
        rw [← Complex.conj_re, map_mul, Complex.conj_conj]; ring_nf
      rw [this]; ring
    have hγ := trA_gamma_int hβ h ν; have hγ2 := trA_gamma_sq_int hβ h ν
    have hre : Integrable (fun z => 2 * (starRingEnd ℂ X * (c * Y) *
        closeGamma t (closePhase β z)).re) ν :=
      ((hγ.const_mul (starRingEnd ℂ X * (c * Y))).re).const_mul 2
    have hint : Integrable (fun z => ‖X‖ ^ 2 + 2 * (starRingEnd ℂ X * (c * Y) *
        closeGamma t (closePhase β z)).re + ‖c‖ ^ 2 * ‖Y‖ ^ 2 *
          ‖closeGamma t (closePhase β z)‖ ^ 2) ν :=
      ((integrable_const _).add hre).add (hγ2.const_mul _)
    simp only [hpt]; refine ⟨hint, ?_⟩
    have hA : Integrable (fun z => ‖X‖ ^ 2 + 2 * (starRingEnd ℂ X * (c * Y) *
        closeGamma t (closePhase β z)).re) ν := (integrable_const _).add hre
    have hB : Integrable (fun z => ‖c‖ ^ 2 * ‖Y‖ ^ 2 * ‖closeGamma t (closePhase β z)‖ ^ 2) ν :=
      hγ2.const_mul _
    have hr : ∫ z, (starRingEnd ℂ X * (c * Y) * closeGamma t (closePhase β z)).re ∂ν =
        (∫ z, starRingEnd ℂ X * (c * Y) * closeGamma t (closePhase β z) ∂ν).re :=
      integral_re (hγ.const_mul _)
    rw [integral_add hA hB, integral_add (integrable_const _) hre, integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, hr, integral_const_mul]
    have hμ : closeMean ν β t = ∫ z, closeGamma t (closePhase β z) ∂ν := by
      rw [closeMean, ite_eq_right_iff.2 (fun h' => absurd h' (ne_of_lt h))]
    rw [← hμ]
    have e : starRingEnd ℂ X * (c * Y) * closeMean ν β t =
        starRingEnd ℂ X * (c * closeMean ν β t * Y) := by ring
    rw [e]; ring

end Tools

/-- The sum over the open copies `c ∉ A` of a function of the site `c.1` is
`Σ_i n_i f(i)`. -/
private lemma tr_open_sum {N : ℕ} [NeZero N] {ncp : ℕ} (A : Finset (Site N × Fin ncp))
    (f : Site N → ℝ) :
    ∑ c ∈ Finset.univ \ A, f c.1 = ∑ i, (openCount A i : ℝ) * f i := by
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ A)]
  have h1 : ∑ c : Site N × Fin ncp, f c.1 = ∑ i, (ncp : ℝ) * f i := by
    rw [Fintype.sum_prod_type (f := fun c : Site N × Fin ncp => f c.1)]
    simp
  have h2 : ∑ c ∈ A, f c.1 = ∑ i : Site N, ∑ k : Fin ncp, if (i, k) ∈ A then f i else 0 := by
    rw [← Fintype.sum_prod_type (f := fun c : Site N × Fin ncp => if c ∈ A then f c.1 else 0),
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold openCount
  have h3 : ((Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).card : ℝ) =
      ncp - ((Finset.univ.filter fun k : Fin ncp => (i, k) ∈ A).card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ncp)))
      (fun k => (i, k) ∈ A)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have : ((Finset.univ.filter fun k : Fin ncp => (i, k) ∈ A).card : ℝ) +
        ((Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).card : ℝ) = ncp := by
      exact_mod_cast this
    linarith
  rw [h3, sub_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]

/-- The coordinates of vector data: a quadratic form in the squared distances that is
nonnegative for scalar data is nonnegative for data in a real inner product space. -/
private lemma tr_coord {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (X : ι → F) (P : ι → ι → ℝ)
    (hP : ∀ x : ι → ℝ, 0 ≤ ∑ j, ∑ k, (x j - x k) ^ 2 * P j k) :
    0 ≤ ∑ j, ∑ k, ‖X j - X k‖ ^ 2 * P j k := by
  set W : Submodule ℝ F := Submodule.span ℝ (Set.range X)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range X)
  set b := stdOrthonormalBasis ℝ W
  have hX : ∀ j, X j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  set x : Fin (Module.finrank ℝ W) → ι → ℝ := fun ν j => inner ℝ ((b ν : W) : F) (X j)
  have hd : ∀ j k, ‖X j - X k‖ ^ 2 = ∑ ν, (x ν j - x ν k) ^ 2 := by
    intro j k; have hw : X j - X k ∈ W := W.sub_mem (hX j) (hX k)
    have := b.sum_sq_norm_inner_right (⟨X j - X k, hw⟩ : W)
    have hn : ‖(⟨X j - X k, hw⟩ : W)‖ = ‖X j - X k‖ := rfl; rw [hn] at this; rw [← this]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Submodule.coe_inner, Real.norm_eq_abs, sq_abs]; simp only [x, inner_sub_right]
  calc (0 : ℝ) ≤ ∑ ν, ∑ j, ∑ k, (x ν j - x ν k) ^ 2 * P j k :=
        Finset.sum_nonneg fun ν _ => hP (x ν)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hd, Finset.sum_mul]


/-! ### The summed estimate for vector data -/

section Vector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `d_i` with the squared distances `δ`. -/
def transfer_Core.dδ (D : transfer_Core ι) (δ : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ k, 4 * ‖D.C i k‖ ^ 2 * δ i k

/-- `𝓗` with the squared distances `δ`. -/
def transfer_Core.hhδ (D : transfer_Core ι) (δ : ι → ι → ℝ) : ℝ :=
  ∑ j, ∑ k, 4 * δ j k * ‖D.K j j k‖ ^ 2

/-- `𝓡` with the squared distances `δ`. -/
def transfer_Core.rrδ (D : transfer_Core ι) (δ : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if D.v i j * D.φ j ≤ 1 / 8 then
    D.n i * D.p i * ‖D.F j‖ ^ 2 * (4 * ‖D.C i j‖ ^ 2) * (D.dδ δ i / (4 * D.A i)) else 0

/-- `𝓛𝓗` with the squared distances `δ`. -/
def transfer_Core.genδ (D : transfer_Core ι) (δ : ι → ι → ℝ) : ℝ :=
  ∑ i, D.n i * ∑ j, ∑ k, 4 * δ j k *
    (D.e i j k * (‖D.K j j k‖ ^ 2 + D.lin i j k + D.quad i j k) - ‖D.K j j k‖ ^ 2)

private lemma trv_hh (D : transfer_Core ι) (δ : ι → ι → ℝ) :
    D.hhδ δ = ∑ j, ∑ k, δ j k * (4 * ‖D.K j j k‖ ^ 2) := by
  unfold transfer_Core.hhδ
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma trv_gen (D : transfer_Core ι) (δ : ι → ι → ℝ) :
    D.genδ δ = ∑ j, ∑ k, δ j k * ∑ i, D.n i * (4 *
      (D.e i j k * (‖D.K j j k‖ ^ 2 + D.lin i j k + D.quad i j k) - ‖D.K j j k‖ ^ 2)) := by
  unfold transfer_Core.genδ; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma trv_rr (D : transfer_Core ι) (δ : ι → ι → ℝ) :
    D.rrδ δ = ∑ i, ∑ k, δ i k * ∑ j, if D.v i j * D.φ j ≤ 1 / 8 then
      D.n i * D.p i * ‖D.F j‖ ^ 2 * (4 * ‖D.C i j‖ ^ 2) * (4 * ‖D.C i k‖ ^ 2 / (4 * D.A i))
      else 0 := by
  unfold transfer_Core.rrδ transfer_Core.dδ
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · simp

/-- The estimate of `trc_main` for data in a real inner product space. -/
private lemma trv_main {D : transfer_Core ι} (h : D.Hyp) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (X : ι → F) :
    (4 / 9 * (31 / 32) ^ 2 / 4) * D.rrδ (fun j k => ‖X j - X k‖ ^ 2) -
      (2 + (8 * D.Cμ + 4 + 26 * D.Cμ ^ 2 + 8 * D.C₃ ^ 2) + 13 / 8 * (4 / 9 * (31 / 32) ^ 2)) *
        D.hhδ (fun j k => ‖X j - X k‖ ^ 2) ≤ D.genδ (fun j k => ‖X j - X k‖ ^ 2) := by
  have hm := fun x => trc_main h x
  set c : ℝ := 4 / 9 * (31 / 32) ^ 2 / 4
  set C := 2 + (8 * D.Cμ + 4 + 26 * D.Cμ ^ 2 + 8 * D.C₃ ^ 2) + 13 / 8 * (4 / 9 * (31 / 32) ^ 2)
  set g : ι → ι → ℝ := fun j k => ∑ i, D.n i * (4 *
      (D.e i j k * (‖D.K j j k‖ ^ 2 + D.lin i j k + D.quad i j k) - ‖D.K j j k‖ ^ 2))
  set r : ι → ι → ℝ := fun i k => ∑ j, if D.v i j * D.φ j ≤ 1 / 8 then
      D.n i * D.p i * ‖D.F j‖ ^ 2 * (4 * ‖D.C i j‖ ^ 2) * (4 * ‖D.C i k‖ ^ 2 / (4 * D.A i))
      else 0
  set hc : ι → ι → ℝ := fun j k => 4 * ‖D.K j j k‖ ^ 2
  have key : ∀ δ : ι → ι → ℝ, D.genδ δ - (c * D.rrδ δ - C * D.hhδ δ) =
      ∑ j, ∑ k, δ j k * (g j k - c * r j k + C * hc j k) := by
    intro δ; rw [trv_gen, trv_rr, trv_hh]
    calc (∑ j, ∑ k, δ j k * g j k) - (c * (∑ j, ∑ k, δ j k * r j k) -
          C * ∑ j, ∑ k, δ j k * hc j k)
        = ∑ j, ∑ k, (δ j k * g j k - c * (δ j k * r j k) + C * (δ j k * hc j k)) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hP : ∀ x : ι → ℝ, 0 ≤ ∑ j, ∑ k, (x j - x k) ^ 2 * (g j k - c * r j k + C * hc j k) := by
    intro x; have := hm x; have e := key (transfer_R x)
    have e1 : D.genδ (transfer_R x) = D.gen x := rfl; have e2 : D.rrδ (transfer_R x) = D.rr x := rfl
    have e3 : D.hhδ (transfer_R x) = D.hh x := rfl; rw [e1, e2, e3] at e
    have : 0 ≤ ∑ j, ∑ k, transfer_R x j k * (g j k - c * r j k + C *
        hc j k) := by rw [← e]; linarith
    exact this
  have := tr_coord X (fun j k => g j k - c * r j k + C * hc j k) hP
  have e := key (fun j k => ‖X j - X k‖ ^ 2)
  linarith

end Vector

/-! ### The data of a physical state -/

section Concrete

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The current inverse `G = (H − E − i diag a)⁻¹` of a physical state. -/
def transfer_G (v σ' : Site N → ℝ) (τ E : ℝ) (A : Finset (Site N × Fin ncp))
    (y : Site N × Fin ncp → ℝ) : Matrix (Site N) (Site N) ℂ :=
  scatResolvent (physHam (torusHam N v) σ' A y) (physAbsorb σ' τ A) E 0

/-- The inverse `G^{(j)}` with the extra absorption `ℓ` at `j` (41.12). -/
def transfer_Gh (v σ' : Site N → ℝ) (τ E ℓ : ℝ) (A : Finset (Site N × Fin ncp))
    (y : Site N × Fin ncp → ℝ) (j : Site N) : Matrix (Site N) (Site N) ℂ :=
  scatResolvent (physHam (torusHam N v) σ' A y) (transfer_bump (physAbsorb σ' τ A) j ℓ) E 0

/-- The data (41.12)–(41.15) of a physical state, with `ℓ = ξ A_*`, the law `ν` of one shift in
units of `σ`, the regular roots `A_*|G_ii| ≥ B₀` and the constants `C_μ`, `C₃`. -/
def transfer_D (χ : ℝ → ℝ) (B₀ Cμ C₃ σ Astar ξ : ℝ) (v σ' : Site N → ℝ) (τ E : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) : transfer_Core (Site N) where
  C i k := (Real.sqrt (physAbsorb σ' τ A i) : ℂ) * transfer_G v σ' τ E A y i k *
    (Real.sqrt (physAbsorb σ' τ A k) : ℂ)
  K j i k := (Real.sqrt (physAbsorb σ' τ A i) : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i k *
    (Real.sqrt (physAbsorb σ' τ A k) : ℂ)
  F j := transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j
  a := physAbsorb σ' τ A
  ℓ := ξ * Astar
  μ j i := closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) (copyBeta τ ncp)
    (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ *
        Astar) A y j i i))
  μ0 i := closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) (copyBeta τ ncp)
    (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ' i : ℂ) * transfer_G v σ' τ E A y i i))
  Γ j i := ∫ z, ‖closeGamma (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
    ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i)) (closePhase (copyBeta τ ncp) z)‖ ^ 2
      ∂(shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
  p i := copyP τ A i
  n i := (openCount A i : ℝ)
  reg i := B₀ ≤ Astar * ‖transfer_G v σ' τ E A y i i‖
  Cμ := Cμ
  C₃ := C₃

variable {c₀ : ℝ} {v σ' : Site N → ℝ} {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)}

/-- `β = (1 − τ)/n_cp > 0`. -/
private lemma tr_beta_pos (hP : PhysAdm c₀ v σ' σ τ E Astar A) : 0 < copyBeta τ ncp := by
  unfold copyBeta; have := hP.tau_lt
  have : (0 : ℝ) < ncp := by exact_mod_cast hP.ncp_pos
  exact div_pos (by linarith) this

/-- `t_i ≥ 32 β > 0`, from `p_i ≤ 1/32`. -/
private lemma tr_copyT (hP : PhysAdm c₀ v σ' σ τ E Astar A) (A' : Finset (Site N × Fin ncp))
    (hA' : ∀ i, copyP τ A' i ≤ 1 / 32) (i : Site N) :
    0 < copyT τ A' i ∧ 32 * copyBeta τ ncp ≤ copyT τ A' i := by
  have hβ := tr_beta_pos hP
  have ht : 0 < copyT τ A' i := by
    unfold copyT; have := hP.tau_pos; positivity
  refine ⟨ht, ?_⟩; have := hA' i; unfold copyP at this; rw [div_le_iff₀ ht] at this; linarith

/-- The strengths are nonnegative. -/
private lemma tr_a_nonneg (hP : PhysAdm c₀ v σ' σ τ E Astar A) (A' : Finset (Site N × Fin ncp))
    (x : Site N) : 0 ≤ physAbsorb σ' τ A' x := by
  unfold physAbsorb copyT; have hβ := tr_beta_pos hP; have := hP.tau_pos
  have hσ : 0 ≤ σ' x := by rcases hP.marks x with h | h <;> rw [h]; exact hP.sigma_pos.le
  positivity

/-- `p_i a_i = σ'_i β`. -/
private lemma tr_pa (hP : PhysAdm c₀ v σ' σ τ E Astar A) (i : Site N) :
    copyP τ A i * physAbsorb σ' τ A i = σ' i * copyBeta τ ncp := by
  have ht := (tr_copyT hP A hP.small_p i).1; unfold copyP physAbsorb; field_simp

/-- `a_i ≥ 32 σ β` at a mark. -/
private lemma tr_a_ge (hP : PhysAdm c₀ v σ' σ τ E Astar A) {i : Site N} (hi : σ' i = σ) :
    32 * (σ * copyBeta τ ncp) ≤ physAbsorb σ' τ A i := by
  have h := (tr_copyT hP A hP.small_p i).2; unfold physAbsorb; rw [hi]; have := hP.sigma_pos
  nlinarith

/-- `ω_i = n_i p_i ≤ 1`. -/
private lemma tr_ω_le (hP : PhysAdm c₀ v σ' σ τ E Astar A) (i : Site N) :
    (openCount A i : ℝ) * copyP τ A i ≤ 1 := by
  have ht := (tr_copyT hP A hP.small_p i).1; unfold copyP; rw [mul_div_assoc', div_le_one ht]
  unfold copyT; have := hP.tau_pos; nlinarith

/-- The extra absorption only increases the strengths. -/
private lemma tr_bump_ge (a : Site N → ℝ) (j : Site N) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (x : Site N) :
    a x ≤ transfer_bump a j ℓ x := by
  unfold transfer_bump; split_ifs <;> linarith

/-- `b_i |G_ii|² ≤ Im G_ii` for the inverse with strengths `b ≥ 0`. -/
private lemma tr_root {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {b : Site N → ℝ}
    (hb : ∀ x, 0 ≤ b x) (E : ℝ) (hK : IsUnit (scatArg H b E 0).det) (i k : Site N) :
    b k * ‖scatResolvent H b E 0 i k‖ ^ 2 ≤ (scatResolvent H b E 0 i i).im := by
  rw [tr_res_im hH b E hK]
  exact Finset.single_le_sum (f := fun k => b k * ‖scatResolvent H b E 0 i k‖ ^ 2)
    (fun k _ => mul_nonneg (hb k) (sq_nonneg _)) (Finset.mem_univ k)

/-- `|F_j| ≤ 1` when `Im G_jj ≥ 0` and `ℓ ≥ 0`. -/
private lemma tr_F_le {g : ℂ} {ℓ : ℝ} (hg : 0 ≤ g.im) (hℓ : 0 ≤ ℓ) :
    ‖(Complex.I + (ℓ : ℂ) * g)⁻¹‖ ≤ 1 ∧ (1 + ℓ * g.im ≤ ‖Complex.I + (ℓ : ℂ) * g‖ ∧
      Complex.I + (ℓ : ℂ) * g ≠ 0) := by
  have h1 : 1 + ℓ * g.im ≤ ‖Complex.I + (ℓ : ℂ) * g‖ := by
    have := Complex.abs_im_le_norm (Complex.I + (ℓ : ℂ) * g); simp at this
    have h0 : 0 ≤ ℓ * g.im := mul_nonneg hℓ hg
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  refine ⟨?_, h1, fun h => ?_⟩
  · rw [norm_inv]
    have h0 : 0 ≤ ℓ * g.im := mul_nonneg hℓ hg
    exact inv_le_one_of_one_le₀ (by linarith)
  · rw [h, norm_zero] at h1
    nlinarith [mul_nonneg hℓ hg]

/-- `|F_j| ≥ 1/(1 + ℓ|G_jj|)`. -/
private lemma tr_F_ge {g : ℂ} {ℓ : ℝ} (hg : 0 ≤ g.im) (hℓ : 0 ≤ ℓ) :
    1 / (1 + ℓ * ‖g‖) ≤ ‖(Complex.I + (ℓ : ℂ) * g)⁻¹‖ := by
  rw [norm_inv, one_div]
  have hpos : 0 < ‖Complex.I + (ℓ : ℂ) * g‖ :=
    lt_of_lt_of_le (by have := mul_nonneg hℓ hg; linarith) (tr_F_le hg hℓ).2.1
  refine inv_anti₀ hpos ?_
  calc ‖Complex.I + (ℓ : ℂ) * g‖ ≤ ‖Complex.I‖ + ‖(ℓ : ℂ) * g‖ := norm_add_le _ _
    _ = 1 + ℓ * ‖g‖ := by
      rw [Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hℓ]

/-- `|F_i| ≥ min(1, 1/(A_*|G_ii|))/2` for `ℓ ≤ A_*`. -/
private lemma tr_F_ge_min {g : ℂ} {ℓ Astar : ℝ} (hg : 0 ≤ g.im) (hℓ : 0 ≤ ℓ) (hℓA : ℓ ≤ Astar) :
    min 1 (1 / (Astar * ‖g‖)) / 2 ≤ ‖(Complex.I + (ℓ : ℂ) * g)⁻¹‖ := by
  refine le_trans ?_ (tr_F_ge hg hℓ); have hg0 := norm_nonneg g
  have h1 : ℓ * ‖g‖ ≤ Astar * ‖g‖ := mul_le_mul_of_nonneg_right hℓA hg0
  have h2 : 0 ≤ ℓ * ‖g‖ := mul_nonneg hℓ hg0
  by_cases hA : Astar * ‖g‖ ≤ 1
  · calc min 1 (1 / (Astar * ‖g‖)) / 2 ≤ 1 / 2 := by
          have := min_le_left 1 (1 / (Astar * ‖g‖)); linarith
      _ ≤ 1 / (1 + ℓ * ‖g‖) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · push Not at hA
    have hpos : 0 < Astar * ‖g‖ := by linarith
    calc min 1 (1 / (Astar * ‖g‖)) / 2 ≤ 1 / (Astar * ‖g‖) / 2 := by
          have := min_le_right 1 (1 / (Astar * ‖g‖)); linarith
      _ = 1 / (2 * (Astar * ‖g‖)) := by ring
      _ ≤ 1 / (1 + ℓ * ‖g‖) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith

/-- `√a/√b · √b = √a` for `0 ≤ a ≤ b`. -/
private lemma tr_sqrt_ratio {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt a / Real.sqrt b * Real.sqrt b = Real.sqrt a := by
  rcases (le_trans ha hab).eq_or_lt with hb | hb
  · have : a = 0 := le_antisymm (hb ▸ hab) ha
    rw [this, ← hb]; simp
  · exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hb).ne'

/-- `|√a z √b|² = a |z|² b`. -/
private lemma tr_norm_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ) :
    ‖(Real.sqrt a : ℂ) * z * (Real.sqrt b : ℂ)‖ ^ 2 = a * ‖z‖ ^ 2 * b := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]

variable {χ : ℝ → ℝ} {B₀ Cμ C₃ ξ : ℝ} {y : Site N × Fin ncp → ℝ}

/-- `A_i = a_i Im G_ii`. -/
private lemma tr_A_eq (hP : PhysAdm c₀ v σ' σ τ E Astar A) (i : Site N) :
    (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).A i =
      physAbsorb σ' τ A i * (transfer_G v σ' τ E A y i i).im := by
  unfold transfer_Core.A; simp only [transfer_D]
  rw [transfer_G, tr_res_im (physHam_symm v σ' A y) _ E (hP.inv A y)]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tr_norm_sqrt (tr_a_nonneg hP A i) (tr_a_nonneg hP A k)]; ring

/-- The structural relations of the data of a physical state. -/
private lemma tr_hyp_struct (hP : PhysAdm c₀ v σ' σ τ E Astar A) (hξ : 0 ≤ ξ) :
    let D := transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y
    (∀ i k, D.C i k = D.C k i) ∧
    (∀ u : Site N → ℂ, ∑ k, ‖∑ i, u i * D.C i k‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) ∧
    (∀ j (u : Site N → ℂ), ∑ k, ‖∑ i, u i * D.K j i k‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) ∧
    (∀ j k, D.K j j k = Complex.I * D.F j * D.C j k) ∧
    (∀ j i k, 0 < D.a j → D.K j i k = D.C i k - D.ℓ * D.F j * D.C j i / D.a j * D.C j k) ∧
    (∀ i k, D.a i = 0 → D.C i k = 0) ∧ (∀ j, ‖D.F j‖ ≤ 1) ∧ (∀ j, D.φ j ≤ 1) := by
  intro D; have hH := physHam_symm v σ' A y; have ha := tr_a_nonneg hP A; have hK := hP.inv A y
  have hℓ : 0 ≤ ξ * Astar := mul_nonneg hξ hP.astar_pos.le
  have hsym : ∀ i k, transfer_G v σ' τ E A y i k = transfer_G v σ' τ E A y k i := fun i k =>
    tr_res_symm hH _ E i k
  have him : ∀ j, 0 ≤ (transfer_G v σ' τ E A y j j).im := fun j => tr_res_im_nonneg hH ha E hK j
  have hbump : ∀ j x z, transfer_Gh v σ' τ E (ξ * Astar) A y j x z = transfer_G v σ' τ E A y x z -
      (ξ * Astar : ℝ) * transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j *
          transfer_G v σ' τ E A y x j *
        transfer_G v σ' τ E A y j z := fun j x z => (tr_bump hH ha E hK j hℓ).2 x z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    simp only [D, transfer_D]; rw [hsym]; ring
  · intro u
    refine tr_ctr (scatMatrix_mem_unitaryGroup hH ha E hK) (fun _ => 1) (fun _ => zero_le_one)
      (fun _ => le_rfl) _ (fun i k => ?_) u
    simp only [D, transfer_D, transfer_G]; rw [tr_S_sub_one]; push_cast; ring
  · intro j u
    set b := transfer_bump (physAbsorb σ' τ A) j (ξ * Astar); have hb := tr_bump_nonneg ha j hℓ
    have hab := tr_bump_ge (physAbsorb σ' τ A) j hℓ
    refine tr_ctr (scatMatrix_mem_unitaryGroup hH hb E (tr_bump hH ha E hK j hℓ).1)
      (fun x => Real.sqrt (physAbsorb σ' τ A x) / Real.sqrt (b x))
      (fun x => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun x => div_le_one_of_le₀ (Real.sqrt_le_sqrt (hab x)) (Real.sqrt_nonneg _)) _
      (fun i k => ?_) u
    simp only [D, transfer_D, transfer_Gh]; rw [tr_S_sub_one]
    have e1 := tr_sqrt_ratio (ha i) (hab i); have e2 := tr_sqrt_ratio (ha k) (hab k)
    have e1' : ((Real.sqrt (physAbsorb σ' τ A i) / Real.sqrt (b i) : ℝ) : ℂ) *
        (Real.sqrt (b i) : ℂ) = (Real.sqrt (physAbsorb σ' τ A i) : ℂ) := by exact_mod_cast e1
    have e2' : (Real.sqrt (b k) : ℂ) *
        ((Real.sqrt (physAbsorb σ' τ A k) / Real.sqrt (b k) : ℝ) : ℂ) =
          (Real.sqrt (physAbsorb σ' τ A k) : ℂ) := by rw [mul_comm]; exact_mod_cast e2
    calc 2 * Complex.I * ((Real.sqrt (physAbsorb σ' τ A i) : ℂ) *
          scatResolvent (physHam (torusHam N v) σ' A y) b E 0 i k *
          (Real.sqrt (physAbsorb σ' τ A k) : ℂ))
        = 2 * Complex.I * ((((Real.sqrt (physAbsorb σ' τ A i) / Real.sqrt (b i) : ℝ) : ℂ) *
          (Real.sqrt (b i) : ℂ)) * scatResolvent (physHam (torusHam N v) σ' A y) b E 0 i k *
          ((Real.sqrt (b k) : ℂ) *
            ((Real.sqrt (physAbsorb σ' τ A k) / Real.sqrt (b k) : ℝ) : ℂ))) := by
          rw [e1', e2']
      _ = _ := by ring
  · intro j k
    simp only [D, transfer_D]; rw [hbump, tr_bump_row (tr_F_den_ne (him j) hℓ)]; ring
  · intro j i k haj
    simp only [D, transfer_D] at haj ⊢; rw [hbump, hsym j i]
    have hs : (Real.sqrt (physAbsorb σ' τ A j) : ℂ) * (Real.sqrt (physAbsorb σ' τ A j) : ℂ) =
        (physAbsorb σ' τ A j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha j)]
    have ha0 : (physAbsorb σ' τ A j : ℂ) ≠ 0 := by exact_mod_cast haj.ne'
    field_simp
    have hs2 : ((Real.sqrt (physAbsorb σ' τ A j) : ℝ) : ℂ) ^ 2 = (physAbsorb σ' τ A j : ℂ) := by
      rw [sq]; exact hs
    rw [hs2]; push_cast; ring
  · intro i k hai
    simp only [D, transfer_D] at hai ⊢; rw [hai, Real.sqrt_zero]; simp
  · intro j
    exact (tr_F_le (him j) hℓ).1
  · intro j
    unfold transfer_Core.φ; rw [tr_A_eq hP j]; simp only [D, transfer_D]
    rcases (ha j).eq_or_lt with haj | haj
    · rw [← haj]; simp
    have hF := tr_F_le (him j) hℓ
    have hpos : 0 < ‖Complex.I + ((ξ * Astar : ℝ) : ℂ) * transfer_G v σ' τ E A y j j‖ :=
      lt_of_lt_of_le (by have := mul_nonneg hℓ (him j); linarith) hF.2.1
    rw [transfer_F, norm_inv]
    rw [show ξ * Astar * ‖Complex.I + ((ξ * Astar : ℝ) : ℂ) * transfer_G v σ' τ E A y j j‖⁻¹ *
      (physAbsorb σ' τ A j * (transfer_G v σ' τ E A y j j).im) / physAbsorb σ' τ A j =
      ξ * Astar * (transfer_G v σ' τ E A y j j).im /
        ‖Complex.I + ((ξ * Astar : ℝ) : ℂ) * transfer_G v σ' τ E A y j j‖ by field_simp]
    rw [div_le_one hpos]; linarith [hF.2]

/-- At a mark: `32 β |σ g|² ≤ Im(σ g)` for `g = G_ii` of any strengths `b ≥ a`. -/
private lemma tr_root_marked (hP : PhysAdm c₀ v σ' σ τ E Astar A) {i : Site N} (hi : σ' i = σ)
    {b : Site N → ℝ} (hb : ∀ x, 0 ≤ b x) (hab : ∀ x, physAbsorb σ' τ A x ≤ b x)
    (hK : IsUnit (scatArg (physHam (torusHam N v) σ' A y) b E 0).det) :
    32 * copyBeta τ ncp * ‖(σ : ℂ) * scatResolvent (physHam (torusHam N v) σ' A y) b E 0 i i‖ ^ 2 ≤
      ((σ : ℂ) * scatResolvent (physHam (torusHam N v) σ' A y) b E 0 i i).im := by
  have h1 := tr_root (physHam_symm v σ' A y) hb E hK i i; have h2 := tr_a_ge hP hi
  have hσ := hP.sigma_pos; set g := scatResolvent (physHam (torusHam N v) σ' A y) b E 0 i i
  have him : ((σ : ℂ) * g).im = σ * g.im := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ, him]; have h3 := hab i
  have h4 := sq_nonneg ‖g‖; nlinarith [mul_le_mul_of_nonneg_right (h2.trans h3) h4]

/-- The bound `|μ| ≤ C_da min(1, 1/(A_*|g|))` of (38.25) at a root of a physical state. -/
private lemma tr_mu_bound (hP : PhysAdm c₀ v σ' σ τ E Astar A) {cda Cda : ℝ}
    (hdel : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cda → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cda * min 1 (1 / (A * ‖G‖)))
    (hcda : copyBeta τ ncp / (Astar / σ) ≤ cda) (hCda : 0 ≤ Cda) (i : Site N)
    {b : Site N → ℝ} (hb : ∀ x, 0 ≤ b x) (hab : ∀ x, physAbsorb σ' τ A x ≤ b x)
    (hK : IsUnit (scatArg (physHam (torusHam N v) σ' A y) b E 0).det) :
    ‖closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) (copyBeta τ ncp)
      (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
        ((σ' i : ℂ) * scatResolvent (physHam (torusHam N v) σ' A y) b E 0 i i))‖ ≤
      Cda * min 1 (1 / (Astar * ‖scatResolvent (physHam (torusHam N v) σ' A y) b E 0 i i‖)) := by
  have hσ := hP.sigma_pos; rcases hP.marks i with hi | hi
  · rw [hi]
    have hA := hP.astar_pos; simp only [Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    simp only [closeMean, norm_one, ite_true, norm_zero]
    exact mul_nonneg hCda (le_min zero_le_one (by positivity))
  · rw [hi]
    have hβ := tr_beta_pos hP; have hA : 0 < Astar / σ := div_pos hP.astar_pos hσ
    have hr := tr_root_marked hP hi hb hab hK
    set g := scatResolvent (physHam (torusHam N v) σ' A y) b E 0 i i
    have h := hdel (copyBeta τ ncp) (Astar / σ) hβ hA hcda ((σ : ℂ) * g)
      (by nlinarith [sq_nonneg ‖(σ : ℂ) * g‖])
    have e : Astar / σ * ‖(σ : ℂ) * g‖ = Astar * ‖g‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]; field_simp
    rw [e] at h; exact h

/-- `|G^{(j)}_ii − G_ii| ≤ v_ij φ_j Im G_ii` (41.12) and `Im G^{(j)}_ii ≥ |F_j||G^{(j)}_ii − G_ii|`
(41.13), for `a_i, a_j > 0`. -/
private lemma tr_dz (hP : PhysAdm c₀ v σ' σ τ E Astar A) (hξ : 0 ≤ ξ) {i j : Site N}
    (hai : 0 < physAbsorb σ' τ A i) (haj : 0 < physAbsorb σ' τ A j) :
    ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i i - transfer_G v σ' τ E A y i i‖ ≤
        (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).v i j *
          (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).φ j * (transfer_G v σ' τ E A y i i).im ∧
      ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).F j‖ *
        ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i i - transfer_G v σ' τ E A y i i‖ ≤
        (transfer_Gh v σ' τ E (ξ * Astar) A y j i i).im := by
  have hH := physHam_symm v σ' A y; have ha := tr_a_nonneg hP A; have hK := hP.inv A y
  have hℓ : 0 ≤ ξ * Astar := mul_nonneg hξ hP.astar_pos.le
  have him : ∀ x, 0 ≤ (transfer_G v σ' τ E A y x x).im := fun x => tr_res_im_nonneg hH ha E hK x
  have hbump : ∀ x z, transfer_Gh v σ' τ E (ξ * Astar) A y j x z = transfer_G v σ' τ E A y x z -
      (ξ * Astar : ℝ) * transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j *
          transfer_G v σ' τ E A y x j *
        transfer_G v σ' τ E A y j z := fun x z => (tr_bump hH ha E hK j hℓ).2 x z
  have hsym : transfer_G v σ' τ E A y i j = transfer_G v σ' τ E A y j i := tr_res_symm hH _ E i j
  have hnd : ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i i - transfer_G v σ' τ E A y i i‖ =
      ξ * Astar * ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j‖ *
          ‖transfer_G v σ' τ E A y i j‖ ^ 2 := by
    rw [hbump, show ∀ u w : ℂ, u - w - u = -w from fun u w => by ring, norm_neg, norm_mul,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hℓ, ← hsym]
    ring
  have hFD : (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).F j =
      transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j :=
    rfl
  constructor
  · have hv0 : 0 ≤ (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).v i j *
        (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).φ j * (transfer_G v σ' τ E A y i i).im := by
      unfold transfer_Core.v transfer_Core.φ
      have := trc_A_nonneg (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y) i
      have := trc_A_nonneg (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y) j; have := him i
      have : 0 ≤ (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).ℓ := hℓ
      have : 0 ≤ (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).a j := ha j; positivity
    by_cases hG : transfer_G v σ' τ E A y i j = 0
    · rw [hnd, hG, norm_zero]; simpa using hv0
    have hGn : 0 < ‖transfer_G v σ' τ E A y i j‖ := norm_pos_iff.2 hG
    have hri := tr_root hH ha E hK i j; have hrj := tr_root hH ha E hK j i
    rw [← transfer_G] at hri hrj; rw [← hsym] at hrj
    have hi0 : 0 < (transfer_G v σ' τ E A y i i).im := lt_of_lt_of_le (by positivity) hri
    have hj0 : 0 < (transfer_G v σ' τ E A y j j).im := lt_of_lt_of_le (by positivity) hrj
    have e : (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).v i j *
        (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).φ j * (transfer_G v σ' τ E A y i i).im =
        ξ * Astar * ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j‖ *
            ‖transfer_G v σ' τ E A y i j‖ ^ 2 := by
      unfold transfer_Core.v transfer_Core.φ; rw [tr_A_eq hP i, tr_A_eq hP j, hFD]
      have hC : ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).C i j‖ ^ 2 =
          physAbsorb σ' τ A i * ‖transfer_G v σ' τ E A y i j‖ ^ 2 * physAbsorb σ' τ A j :=
        tr_norm_sqrt (ha i) (ha j) _
      rw [hC]
      change physAbsorb σ' τ A i * ‖transfer_G v σ' τ E A y i j‖ ^ 2 * physAbsorb σ' τ A j /
          (physAbsorb σ' τ A i * (transfer_G v σ' τ E A y i i).im *
            (physAbsorb σ' τ A j * (transfer_G v σ' τ E A y j j).im)) *
          (ξ * Astar * ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j‖ *
            (physAbsorb σ' τ A j * (transfer_G v σ' τ E A y j j).im) / physAbsorb σ' τ A j) *
          (transfer_G v σ' τ E A y i i).im = _
      field_simp
    rw [hnd, e]
  · have hb := tr_bump_nonneg ha j hℓ
    have hKb := (tr_bump hH ha E hK j hℓ).1; have hr := tr_root hH hb E hKb i j
    have hGij : transfer_Gh v σ' τ E (ξ * Astar) A y j i j =
        Complex.I * transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j *
            transfer_G v σ' τ E A y i j := by
      rw [show transfer_Gh v σ' τ E (ξ * Astar) A y j i j = transfer_Gh v σ' τ E (ξ *
          Astar) A y j j i from
        tr_res_symm hH _ E i j, hbump, tr_bump_row (tr_F_den_ne (him j) hℓ), hsym]
    have hbj : ξ * Astar ≤ transfer_bump (physAbsorb σ' τ A) j (ξ * Astar) j := by
      unfold transfer_bump; simp; linarith [ha j]
    rw [hnd, hFD]
    have hsq : ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i j‖ ^ 2 =
        ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j‖ ^ 2 *
            ‖transfer_G v σ' τ E A y i j‖ ^ 2 := by
      rw [hGij, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow]
    have h1 : ξ * Astar * ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i j‖ ^ 2 ≤
        (transfer_Gh v σ' τ E (ξ * Astar) A y j i i).im :=
      le_trans (mul_le_mul_of_nonneg_right hbj (sq_nonneg _)) hr
    rw [hsq] at h1
    calc ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j‖ * (ξ * Astar *
          ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j‖ * ‖transfer_G v σ' τ E A y i j‖ ^ 2)
        = ξ * Astar * (‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) j‖ ^ 2 *
          ‖transfer_G v σ' τ E A y i j‖ ^ 2) := by ring
      _ ≤ _ := h1

/-- `f min(1, 1/(A|z'|)) ≤ 2 min(1, 1/(A|z|))` when `0 ≤ f ≤ 1` and `f|z| ≤ 2|z'|`. -/
private lemma tr_min_aux {f Astar : ℝ} {z z' : ℂ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hA : 0 < Astar)
    (hz0 : z ≠ 0) (hz : f * ‖z‖ ≤ 2 * ‖z'‖) :
    f * min 1 (1 / (Astar * ‖z'‖)) ≤ 2 * min 1 (1 / (Astar * ‖z‖)) := by
  by_cases h1 : Astar * ‖z‖ ≤ 1
  · have : 1 ≤ min 1 (1 / (Astar * ‖z‖)) := by
      refine le_min le_rfl ?_; have h : 0 < Astar * ‖z‖ := mul_pos hA (norm_pos_iff.2 hz0)
      rw [le_div_iff₀ h]; linarith
    have := min_le_left 1 (1 / (Astar * ‖z'‖)); nlinarith
  push Not at h1
  have hz0 : 0 < ‖z‖ := by
    by_contra h; push Not at h; have : ‖z‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this] at h1; simp at h1; linarith
  have hmin : min 1 (1 / (Astar * ‖z‖)) = 1 / (Astar * ‖z‖) :=
    min_eq_right (by rw [div_le_one (by positivity)]; linarith)
  rw [hmin]; rcases (norm_nonneg z').eq_or_lt with hz' | hz'
  · rw [← hz'] at hz ⊢
    have : f = 0 := by nlinarith
    rw [this, zero_mul]; positivity
  calc f * min 1 (1 / (Astar * ‖z'‖)) ≤ f * (1 / (Astar * ‖z'‖)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hf0
    _ ≤ 2 * (1 / (Astar * ‖z‖)) := by
        rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith


/-- `w s ≤ √w s/2` for `0 ≤ w ≤ 1/4`, `s ≥ 0`. -/
private lemma tr_sqrt_small {w s : ℝ} (hw0 : 0 ≤ w) (hw4 : w ≤ 1 / 4) (hs : 0 ≤ s) :
    w * s ≤ Real.sqrt w * s / 2 := by
  have hr : Real.sqrt w ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hr0 := Real.sqrt_nonneg w
  have e : w = Real.sqrt w * Real.sqrt w := (Real.mul_self_sqrt hw0).symm
  calc w * s = Real.sqrt w * Real.sqrt w * s := by rw [← e]
    _ ≤ Real.sqrt w * (1 / 2) * s := by gcongr
    _ = Real.sqrt w * s / 2 := by ring

/-- `s ≤ 2 √w s` for `w > 1/4`, `s ≥ 0`. -/
private lemma tr_sqrt_large {w s : ℝ} (hw4 : 1 / 4 < w) (hs : 0 ≤ s) :
    s ≤ 2 * (Real.sqrt w * s) := by
  have hr : 1 / 2 ≤ Real.sqrt w := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  nlinarith

/-- The crude bound `|F_j||μ' − μ| ≤ 6 C_da |F_i|` from the size bounds (38.25) of `μ'` and `μ`,
given `|F_j||z' − z| ≤ Im z'`. -/
private lemma tr_crude {f Astar Cda fi : ℝ} {z z' m m0 : ℂ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hA : 0 < Astar) (hz0 : z ≠ 0) (hIm : f * ‖z' - z‖ ≤ z'.im)
    (hm : ‖m‖ ≤ Cda * min 1 (1 / (Astar * ‖z'‖))) (hm0 : ‖m0‖ ≤ Cda * min 1 (1 / (Astar * ‖z‖)))
    (hfi : min 1 (1 / (Astar * ‖z‖)) / 2 ≤ fi) (hCda : 0 ≤ Cda) :
    f * ‖m - m0‖ ≤ 6 * Cda * fi := by
  have h1 : ‖z‖ ≤ ‖z'‖ + ‖z' - z‖ := by
    calc ‖z‖ = ‖z' - (z' - z)‖ := by ring_nf
      _ ≤ ‖z'‖ + ‖z' - z‖ := norm_sub_le _ _
  have h2 : z'.im ≤ ‖z'‖ := Complex.im_le_norm z'
  have hFz : f * ‖z‖ ≤ 2 * ‖z'‖ := by
    have := mul_le_mul_of_nonneg_left h1 hf0
    have : f * ‖z'‖ ≤ ‖z'‖ := by nlinarith [norm_nonneg z']
    linarith
  have hm1 := tr_min_aux hf0 hf1 hA hz0 hFz
  have hm' : f * ‖m‖ ≤ 4 * Cda * fi := by
    calc f * ‖m‖ ≤ f * (Cda * min 1 (1 / (Astar * ‖z'‖))) := mul_le_mul_of_nonneg_left hm hf0
      _ = Cda * (f * min 1 (1 / (Astar * ‖z'‖))) := by ring
      _ ≤ Cda * (2 * min 1 (1 / (Astar * ‖z‖))) := mul_le_mul_of_nonneg_left hm1 hCda
      _ ≤ 4 * Cda * fi := by nlinarith
  have hm0' : ‖m0‖ ≤ 2 * Cda * fi := by nlinarith
  calc f * ‖m - m0‖ ≤ f * (‖m‖ + ‖m0‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hf0
    _ ≤ f * ‖m‖ + 1 * ‖m0‖ := by
        rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hf1 (norm_nonneg _))
    _ ≤ 6 * Cda * fi := by linarith

/-- The first estimate of (41.14): `|F_j||μ_i^{(j)} − μ_i| √(A_iA_j) ≤ C₃ |F_i| |C_ij|`. -/
private lemma tr_mu_diff (hχ : IsShiftCutoff χ) (hP : PhysAdm c₀ v σ' σ τ E Astar A)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {cda Cda cml Kl : ℝ}
    (hdel : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cda → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cda * min 1 (1 / (A * ‖G‖)))
    (hlip : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cml →
      ∀ (G G' : ℂ) (v : ℝ), 32 * b * ‖G‖ ^ 2 ≤ G.im → 32 * b * ‖G'‖ ^ 2 ≤ G'.im → 0 ≤ v →
        v ≤ 1 / 4 → ‖G' - G‖ ≤ v * G.im →
        ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G') -
          closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
          Kl * v * min 1 (1 / (A * ‖G‖)))
    (hcda : copyBeta τ ncp / (Astar / σ) ≤ cda) (hcml : copyBeta τ ncp / (Astar / σ) ≤ cml)
    (hCda : 0 ≤ Cda) (hKl : 0 ≤ Kl) (hC₃ : 12 * Cda + Kl ≤ C₃) (j i : Site N) :
    ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).F j‖ *
      ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).μ j i -
        (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).μ0 i‖ *
      Real.sqrt ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).A i *
        (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).A j) ≤
      (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).C₃ *
          ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).F i‖ *
        ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).C i j‖ := by
  set D := transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y with hD; have hH := physHam_symm v σ' A y
  have ha := tr_a_nonneg hP A; have hK := hP.inv A y
  have hℓ : 0 ≤ ξ * Astar := mul_nonneg hξ0 hP.astar_pos.le; have hAst := hP.astar_pos
  have hσ := hP.sigma_pos; have hβ := tr_beta_pos hP
  have hC30 : 0 ≤ C₃ := by linarith
  have hR : 0 ≤ D.C₃ * ‖D.F i‖ * ‖D.C i j‖ := by
    have : D.C₃ = C₃ := rfl; rw [this]; positivity
  have him : ∀ x, 0 ≤ (transfer_G v σ' τ E A y x x).im := fun x => tr_res_im_nonneg hH ha E hK x
  have hFi : min 1 (1 / (Astar * ‖transfer_G v σ' τ E A y i i‖)) / 2 ≤ ‖D.F i‖ :=
    tr_F_ge_min (him i) hℓ (by nlinarith)
  have hFj : ‖D.F j‖ ≤ 1 := (tr_F_le (him j) hℓ).1; rcases hP.marks i with hi | hi
  · have h0 : D.μ j i = D.μ0 i := by
      simp only [hD, transfer_D, hi, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    rw [h0, sub_self, norm_zero, mul_zero, zero_mul]; exact hR
  rcases (ha j).eq_or_lt with haj | haj
  · have : D.A j = 0 := by rw [tr_A_eq hP j, ← haj, zero_mul]
    rw [this, mul_zero, Real.sqrt_zero, mul_zero]; exact hR
  have hai : 0 < physAbsorb σ' τ A i := lt_of_lt_of_le (by positivity) (tr_a_ge hP hi)
  have hAi0 := trc_A_nonneg D i; have hAj0 := trc_A_nonneg D j
  rcases (mul_nonneg hAi0 hAj0).eq_or_lt with hAA | hAA
  · rw [← hAA, Real.sqrt_zero, mul_zero]; exact hR
  set w := D.v i j with hw
  have hw0 : 0 ≤ w := by rw [hw]; unfold transfer_Core.v; positivity
  have hCw : ‖D.C i j‖ = Real.sqrt w * Real.sqrt (D.A i * D.A j) := by
    rw [← Real.sqrt_mul hw0, hw]; unfold transfer_Core.v
    rw [div_mul_cancel₀ _ hAA.ne', Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨hdz, hImz⟩ := tr_dz (χ := χ) (B₀ := B₀) (Cμ := Cμ) (C₃ := C₃) (y := y) hP hξ0 hai haj
  have hφ := (tr_hyp_struct (χ := χ) (B₀ := B₀) (Cμ := Cμ) (C₃ := C₃) (y := y)
    hP hξ0).2.2.2.2.2.2.2 j
  have hφ0 : 0 ≤ D.φ j := by
    unfold transfer_Core.φ; have : 0 ≤ D.ℓ := hℓ; have : 0 ≤ D.a j := ha j; positivity
  set z := transfer_G v σ' τ E A y i i; set z' := transfer_Gh v σ' τ E (ξ * Astar) A y j i i
  have hdz' : ‖z' - z‖ ≤ w * z.im := by
    calc ‖z' - z‖ ≤ w * D.φ j * z.im := hdz
      _ ≤ w * 1 * z.im := by gcongr; exact him i
      _ = w * z.im := by ring
  have hb := tr_bump_nonneg ha j hℓ; have hab := tr_bump_ge (physAbsorb σ' τ A) j hℓ
  have hKb := (tr_bump hH ha E hK j hℓ).1
  have hμ' : ‖D.μ j i‖ ≤ Cda * min 1 (1 / (Astar * ‖z'‖)) :=
    tr_mu_bound hP hdel hcda hCda i hb hab hKb
  have hμ0 : ‖D.μ0 i‖ ≤ Cda * min 1 (1 / (Astar * ‖z‖)) :=
    tr_mu_bound hP hdel hcda hCda i ha (fun _ => le_rfl) hK
  have hμD : D.μ j i = closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
      (copyBeta τ ncp) (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ' i : ℂ) * z')) := rfl
  have hμ0D : D.μ0 i = closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
      (copyBeta τ ncp) (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ' i : ℂ) * z)) := rfl
  have hC3 : D.C₃ = C₃ := rfl; rw [hC3]
  by_cases hw4 : w ≤ 1 / 4
  · -- the derivative estimate
    have hr := tr_root_marked hP hi ha (fun _ => le_rfl) hK
    have hr' := tr_root_marked hP hi hb hab hKb; have hA' : 0 < Astar / σ := div_pos hAst hσ
    have hGG : ‖(σ : ℂ) * z' - (σ : ℂ) * z‖ ≤ w * ((σ : ℂ) * z).im := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ,
        show ((σ : ℂ) * z).im = σ * z.im by simp]
      nlinarith
    have h := hlip (copyBeta τ ncp) (Astar / σ) hβ hA' hcml ((σ : ℂ) * z) ((σ : ℂ) * z') w
      hr hr' hw0 hw4 hGG
    have e : Astar / σ * ‖(σ : ℂ) * z‖ = Astar * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]; field_simp
    rw [e] at h; rw [hi] at hμD hμ0D; rw [hμD, hμ0D]
    have hsw : Real.sqrt w ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hw4
    have hww : w * Real.sqrt (D.A i * D.A j) ≤ ‖D.C i j‖ / 2 := by
      rw [hCw]; exact tr_sqrt_small hw0 hw4 (Real.sqrt_nonneg _)
    have hm : min 1 (1 / (Astar * ‖z‖)) ≤ 2 * ‖D.F i‖ := by linarith
    calc ‖D.F j‖ * ‖_ - _‖ * Real.sqrt (D.A i * D.A j)
        ≤ 1 * (Kl * w * (2 * ‖D.F i‖)) * Real.sqrt (D.A i * D.A j) := by
          gcongr
          exact h.trans (by gcongr)
      _ = 2 * Kl * ‖D.F i‖ * (w * Real.sqrt (D.A i * D.A j)) := by ring
      _ ≤ 2 * Kl * ‖D.F i‖ * (‖D.C i j‖ / 2) := by gcongr
      _ ≤ C₃ * ‖D.F i‖ * ‖D.C i j‖ := by
          have := norm_nonneg (D.F i); have := norm_nonneg (D.C i j)
          nlinarith [mul_nonneg this (norm_nonneg (D.F i))]
  · -- the crude estimate for `v_ij > 1/4`
    push Not at hw4
    have hsAA : Real.sqrt (D.A i * D.A j) ≤ 2 * ‖D.C i j‖ := by
      rw [hCw]; exact tr_sqrt_large hw4 (Real.sqrt_nonneg _)
    have hz0 : z ≠ 0 := by
      intro h0
      have : D.A i = 0 := by rw [tr_A_eq hP i]; change _ * (z).im = 0; rw [h0]; simp
      rw [this, zero_mul] at hAA; exact lt_irrefl _ hAA
    have hsum := tr_crude (norm_nonneg (D.F j)) hFj hAst hz0 hImz hμ' hμ0 hFi hCda
    calc ‖D.F j‖ * ‖D.μ j i - D.μ0 i‖ * Real.sqrt (D.A i * D.A j)
        ≤ 6 * Cda * ‖D.F i‖ * (2 * ‖D.C i j‖) :=
          mul_le_mul hsum hsAA (Real.sqrt_nonneg _) (by have := norm_nonneg (D.F i); positivity)
      _ = 12 * Cda * ‖D.F i‖ * ‖D.C i j‖ := by ring
      _ ≤ C₃ * ‖D.F i‖ * ‖D.C i j‖ := by
          have := norm_nonneg (D.F i); have := norm_nonneg (D.C i j)
          have : 12 * Cda ≤ C₃ := by linarith
          gcongr
/-- A site with `a_i > 0` is marked: `σ'_i = σ`. -/
private lemma tr_marked (hP : PhysAdm c₀ v σ' σ τ E Astar A) {i : Site N}
    (hai : 0 < physAbsorb σ' τ A i) : σ' i = σ := by
  rcases hP.marks i with h | h
  · exfalso; unfold physAbsorb at hai; rw [h, zero_mul] at hai; exact lt_irrefl _ hai
  · exact h

/-- The lower bound (41.15) on `𝖤|γ|²` at a regular root:
`1 ≤ 9 p_i A_i Γ_i^{(j)}` when `v_ij φ_j ≤ 1/8`. -/
private lemma tr_Γ_good (hχ : IsShiftCutoff χ) (hP : PhysAdm c₀ v σ' σ τ E Astar A)
    (hξ0 : 0 ≤ ξ) {cda Cda : ℝ}
    (hdel : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cda → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cda * min 1 (1 / (A * ‖G‖)))
    (hcda : copyBeta τ ncp / (Astar / σ) ≤ cda) (h14 : copyBeta τ ncp / (Astar / σ) ≤ 1 / 4)
    (hCda : 0 ≤ Cda) (hB : 8 * Cda ≤ B₀) (hB0 : 0 < B₀) {i j : Site N}
    (hai : 0 < physAbsorb σ' τ A i) (haj : 0 < physAbsorb σ' τ A j)
    (hreg : B₀ ≤ Astar * ‖transfer_G v σ' τ E A y i i‖)
    (hvφ : (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).v i j *
      (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).φ j ≤ 1 / 8) :
    1 ≤ 9 * copyP τ A i * (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).A i *
      (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).Γ j i := by
  have hi := tr_marked hP hai; have hH := physHam_symm v σ' A y; have ha := tr_a_nonneg hP A
  have hK := hP.inv A y; have hℓ : 0 ≤ ξ * Astar := mul_nonneg hξ0 hP.astar_pos.le
  have hAst := hP.astar_pos; have hσ := hP.sigma_pos; have hβ := tr_beta_pos hP
  have hb := tr_bump_nonneg ha j hℓ; have hab := tr_bump_ge (physAbsorb σ' τ A) j hℓ
  have hKb := (tr_bump hH ha E hK j hℓ).1
  have hdz := (tr_dz (χ := χ) (B₀ := B₀) (Cμ := Cμ) (C₃ := C₃) (y := y) hP hξ0 hai haj).1
  have him : 0 ≤ (transfer_G v σ' τ E A y i i).im := tr_res_im_nonneg hH ha E hK i
  have hμ' := tr_mu_bound hP hdel hcda hCda i hb hab hKb
  have hr' := tr_root_marked hP hi hb hab hKb
  have hAi := tr_A_eq (χ := χ) (B₀ := B₀) (Cμ := Cμ) (C₃ := C₃) (ξ := ξ) (y := y) hP i
  have hpa := tr_pa hP i
  have hΓ0 : 0 ≤ (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).Γ j i :=
    integral_nonneg fun _ => sq_nonneg _
  have hΓD : (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).Γ j i = ∫ z, ‖closeGamma
      (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
        ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i))
      (closePhase (copyBeta τ ncp) z)‖ ^ 2
        ∂(shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) := rfl
  rw [hAi] at ⊢; rw [hΓD] at hΓ0 ⊢
  revert hΓ0
  rw [hi] at hpa ⊢; intro hΓ0
  change ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i i - transfer_G v σ' τ E A y i i‖ ≤ _ at hdz
  change ‖closeMean _ _ (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
    ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i))‖ ≤
      Cda * min 1 (1 / (Astar * ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i i‖)) at hμ'
  change 32 * copyBeta τ ncp * ‖(σ : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i‖ ^ 2 ≤
    ((σ : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i).im at hr'
  rw [hi] at hμ'; set z := transfer_G v σ' τ E A y i i
  set z' := transfer_Gh v σ' τ E (ξ * Astar) A y j i i
  set μ' := closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) (copyBeta τ ncp)
    (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ : ℂ) * z'))
  set Γ := ∫ x, ‖closeGamma (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ : ℂ) * z'))
      (closePhase (copyBeta τ ncp) x)‖ ^ 2 ∂(shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
  -- `|z' − z| ≤ Im z/8`
  have hvφ0 : (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).v i j *
      (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).φ j * z.im ≤ 1 / 8 * z.im :=
    mul_le_mul_of_nonneg_right hvφ him
  have hd8 : ‖z' - z‖ ≤ z.im / 8 := by linarith
  have hzim : z.im ≤ ‖z‖ := Complex.im_le_norm z
  have hz'n : 7 / 8 * ‖z‖ ≤ ‖z'‖ := by
    have : ‖z‖ ≤ ‖z'‖ + ‖z' - z‖ := by
      calc ‖z‖ = ‖z' - (z' - z)‖ := by ring_nf
        _ ≤ ‖z'‖ + ‖z' - z‖ := norm_sub_le _ _
    linarith
  have hz'im : z'.im ≤ 9 / 8 * z.im := by
    have : (z' - z).im ≤ ‖z' - z‖ := Complex.im_le_norm _; rw [Complex.sub_im] at this; linarith
  -- `|μ'| ≤ 1/7`
  have hAz' : 7 / 8 * B₀ ≤ Astar * ‖z'‖ := by nlinarith
  have hAz'0 : 0 < Astar * ‖z'‖ := by linarith
  have hμ1 : ‖μ'‖ ≤ 1 / 7 := by
    have h1 : ‖μ'‖ ≤ Cda * (1 / (Astar * ‖z'‖)) :=
      hμ'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCda)
    rw [mul_one_div, le_div_iff₀ hAz'0] at h1; nlinarith [norm_nonneg μ']
  -- `|s| < 1` and the aperture identity
  have hg0 : (σ : ℂ) * z' ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hσ.ne') ?_
    intro h; rw [h, norm_zero, mul_zero] at hAz'0; exact lt_irrefl _ hAz'0
  have hs : ‖1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ : ℂ) * z')‖ < 1 :=
    trA_norm_lt hβ (by nlinarith [sq_nonneg ‖(σ : ℂ) * z'‖]) hg0
  haveI := trA_prob hχ hβ (div_pos hAst hσ) h14
  have hid := trA_aperture_id hβ hs (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
  rw [trA_aperture] at hid
  have hre : -(1 / 7) ≤ ((1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ : ℂ) * z')) * μ').re := by
    have h1 := Complex.abs_re_le_norm
      ((1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ : ℂ) * z')) * μ')
    rw [norm_mul] at h1
    have h2 : ‖1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ : ℂ) * z')‖ * ‖μ'‖ ≤ 1 / 7 := by
      calc _ ≤ 1 * (1 / 7) := mul_le_mul hs.le hμ1 (norm_nonneg _) zero_le_one
        _ = 1 / 7 := one_mul _
    have := neg_abs_le ((1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ : ℂ) * z')) * μ').re
    linarith
  have hgim : ((σ : ℂ) * z').im = σ * z'.im := by simp
  rw [hgim] at hid
  -- `ϖ ≤ (9/2) σ β Im z` and `p_i A_i = σ β Im z`
  have hϖ : 4 * copyBeta τ ncp * (σ * z'.im - copyBeta τ ncp * ‖(σ : ℂ) * z'‖ ^ 2) ≤
      9 / 2 * (σ * copyBeta τ ncp * z.im) := by
    have h1 := mul_nonneg hβ.le (mul_nonneg hβ.le (sq_nonneg ‖(σ : ℂ) * z'‖))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz'im hσ.le) hβ.le; nlinarith
  have hpA : copyP τ A i * (physAbsorb σ' τ A i * z.im) = σ * copyBeta τ ncp * z.im := by
    rw [← mul_assoc, hpa]
  calc (1 : ℝ) ≤ 2 * (4 * copyBeta τ ncp * (σ * z'.im - copyBeta τ ncp * ‖(σ : ℂ) * z'‖ ^ 2) *
        Γ) := by linarith
    _ ≤ 2 * (9 / 2 * (σ * copyBeta τ ncp * z.im) * Γ) := by
        have := mul_le_mul_of_nonneg_right hϖ hΓ0; linarith
    _ = 9 * copyP τ A i * (physAbsorb σ' τ A i * z.im) * Γ := by
        rw [mul_assoc 9, hpA]; ring

/-- The data of a physical state satisfy the hypotheses of the summed estimate. -/
private lemma tr_hyp (hχ : IsShiftCutoff χ) (hP : PhysAdm c₀ v σ' σ τ E Astar A)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {cda Cda cml Kl : ℝ}
    (hdel : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cda → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cda * min 1 (1 / (A * ‖G‖)))
    (hlip : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cml →
      ∀ (G G' : ℂ) (v : ℝ), 32 * b * ‖G‖ ^ 2 ≤ G.im → 32 * b * ‖G'‖ ^ 2 ≤ G'.im → 0 ≤ v →
        v ≤ 1 / 4 → ‖G' - G‖ ≤ v * G.im →
        ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G') -
          closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
          Kl * v * min 1 (1 / (A * ‖G‖)))
    (hcda : copyBeta τ ncp / (Astar / σ) ≤ cda) (hcml : copyBeta τ ncp / (Astar / σ) ≤ cml)
    (h14 : copyBeta τ ncp / (Astar / σ) ≤ 1 / 4)
    (hCda : 0 ≤ Cda) (hKl : 0 ≤ Kl) (hCμ : 2 * Cda ≤ Cμ) (hC₃ : 12 * Cda + Kl ≤ C₃)
    (hB : 8 * Cda ≤ B₀) (hB0 : 0 < B₀) (hξB : ξ * B₀ ≤ 1) :
    (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).Hyp := by
  have hH := physHam_symm v σ' A y; have ha := tr_a_nonneg hP A; have hK := hP.inv A y
  have hℓ : 0 ≤ ξ * Astar := mul_nonneg hξ0 hP.astar_pos.le; have hAst := hP.astar_pos
  have hβ := tr_beta_pos hP
  have him : ∀ x, 0 ≤ (transfer_G v σ' τ E A y x x).im := fun x => tr_res_im_nonneg hH ha E hK x
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    tr_hyp_struct (χ := χ) (B₀ := B₀) (Cμ := Cμ) (C₃ := C₃) (y := y) hP hξ0
  have hmin : ∀ x : ℝ, min 1 x ≤ 1 := fun x => min_le_left _ _
  refine ⟨ha, h1, h2, h3, h4, h5, h6, h7, h8, hℓ, fun i => ?_, hP.small_p, fun i => ?_,
    tr_ω_le hP, (by change 0 ≤ Cμ; linarith), (by change 0 ≤ C₃; linarith), fun j i => ?_,
    fun i => ?_,
    tr_mu_diff hχ hP hξ0 hξ1 hdel hlip hcda hcml hCda hKl hC₃,
    fun j i => integral_nonneg fun _ => sq_nonneg _, fun i hi => ?_,
    fun j i hai _ haj hreg hvφ => tr_Γ_good hχ hP hξ0 hdel hcda h14 hCda hB hB0 hai haj hreg hvφ⟩
  · exact div_nonneg hβ.le (tr_copyT hP A hP.small_p i).1.le
  · exact Nat.cast_nonneg _
  · have hb := tr_bump_nonneg ha j hℓ
    have hab := tr_bump_ge (physAbsorb σ' τ A) j hℓ; have hKb := (tr_bump hH ha E hK j hℓ).1
    have h := tr_mu_bound hP hdel hcda hCda i hb hab hKb
    have hm := hmin (1 / (Astar *
      ‖scatResolvent (physHam (torusHam N v) σ' A y) (transfer_bump (physAbsorb σ' τ A) j (ξ *
          Astar))
        E 0 i i‖))
    have h' := mul_le_mul_of_nonneg_left hm hCda
    exact h.trans (by change _ ≤ Cμ; linarith)
  · have := tr_mu_bound hP hdel hcda hCda i ha (fun _ => le_rfl) hK
    have hF : min 1 (1 / (Astar * ‖transfer_G v σ' τ E A y i i‖)) / 2 ≤
        ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) i‖ :=
      tr_F_ge_min (him i) hℓ (by nlinarith)
    change _ ≤ Cμ * ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) i‖
    have hF0 := norm_nonneg (transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) i)
    have hc := mul_le_mul_of_nonneg_right hCμ hF0
    calc _ ≤ Cda * min 1 (1 / (Astar * ‖transfer_G v σ' τ E A y i i‖)) := this
      _ ≤ Cda * (2 * ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) i‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hCda
      _ ≤ Cμ * ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) i‖ := by linarith
  · -- irregular roots: `ℓ|G_ii| ≤ ξ B₀ ≤ 1`, so `|F_i| ≥ 1/2`
    change ¬ (B₀ ≤ Astar * ‖transfer_G v σ' τ E A y i i‖) at hi
    push Not at hi
    have hF := tr_F_ge (him i) hℓ
    have hl : ξ * Astar * ‖transfer_G v σ' τ E A y i i‖ ≤ 1 := by
      calc ξ * Astar * ‖transfer_G v σ' τ E A y i i‖ = ξ * (Astar *
          ‖transfer_G v σ' τ E A y i i‖) := by ring
        _ ≤ ξ * B₀ := mul_le_mul_of_nonneg_left hi.le hξ0
        _ ≤ 1 := hξB
    have h0 : 0 ≤ ξ * Astar * ‖transfer_G v σ' τ E A y i i‖ := by positivity
    have h12 : 1 / 2 ≤ ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) i‖ := by
      refine le_trans ?_ hF
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    change 1 / 4 ≤ ‖transfer_F (transfer_G v σ' τ E A y) (ξ * Astar) i‖ ^ 2; nlinarith

/-- `𝓗` of a physical state is `𝓗` of its data with `δ_jk = |X_j − X_k|²`. -/
private lemma tr_HH_eq {F : Type*} [NormedAddCommGroup F] (hP : PhysAdm c₀ v σ' σ τ E Astar A)
    (hξ0 : 0 ≤ ξ) (X : Site N → F) :
    markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar) X =
      (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).hhδ (fun j k => ‖X j - X k‖ ^ 2) := by
  have ha := tr_a_nonneg hP A; rw [physCopyState, tr_HH (physHam_symm v σ' A y) ha E (hP.inv A y)
    (mul_nonneg hξ0 hP.astar_pos.le) X]
  unfold transfer_Core.hhδ
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [transfer_D]; rw [tr_norm_sqrt (ha j) (ha k)]; unfold transfer_Gh; ring

/-- `4 (4c/(4a · 4b)) = c/(ab)`. -/
private lemma tr_div16 (c a b : ℝ) : 4 * (4 * c / (4 * a * (4 * b))) = c / (a * b) := by
  rw [mul_div_assoc', show 4 * a * (4 * b) = 16 * (a * b) by ring, show 4 * (4 * c) = 16 * c by
    ring, mul_div_mul_left _ _ (by norm_num : (16 : ℝ) ≠ 0)]

/-- `𝓡` of a physical state is `𝓡` of its data with `δ_jk = |X_j − X_k|²`. -/
private lemma tr_RR_eq {F : Type*} [NormedAddCommGroup F] (hP : PhysAdm c₀ v σ' σ τ E Astar A)
    (X : Site N → F) :
    markRR (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar)
        (copyOmega τ A) X =
      (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).rrδ (fun j k => ‖X j - X k‖ ^ 2) := by
  have ha := tr_a_nonneg hP A; set D := transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y with hD
  have hW : ∀ i k, scatW (physCopyState (torusHam N v) σ' τ A y E) i k = 4 * ‖D.C i k‖ ^ 2 := by
    intro i k; rw [physCopyState, tr_W _ ha]; simp only [hD, transfer_D]
    rw [tr_norm_sqrt (ha i) (ha k)]; unfold transfer_G; ring
  have hα : ∀ i, scatAlpha (physCopyState (torusHam N v) σ' τ A y E) i = 4 * D.A i := by
    intro i; unfold scatAlpha transfer_Core.A; simp_rw [hW]; rw [Finset.mul_sum]
  have hrow : ∀ i, rowEn (scatW (physCopyState (torusHam N v) σ' τ A y E)) X i =
      D.dδ (fun j k => ‖X j - X k‖ ^ 2) i := by
    intro i; unfold rowEn transfer_Core.dδ; simp_rw [hW]
  have hV : ∀ i j, markV (physCopyState (torusHam N v) σ' τ A y E) i j = D.v i j := by
    intro i j; unfold markV wQ transfer_Core.v
    have e : ∀ x, wAlpha (scatW (physCopyState (torusHam N v) σ' τ A y E)) x = 4 * D.A x :=
      fun x => hα x
    rw [e, e, hW, tr_div16]
  unfold markRR transfer_Core.rrδ
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hV, hrow, hα, hW]; rcases (ha j).eq_or_lt with haj | haj
  · have hC : D.C i j = 0 := by
      simp only [hD, transfer_D]; rw [← haj, Real.sqrt_zero]; simp
    rw [hC]; simp
  · have hG : markG (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) j =
        transfer_G v σ' τ E A y j j := tr_markG _ E haj
    have hFm : markF (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar) j =
        D.F j := by
      rw [markF, hG]; rfl
    have hφ : markPhi (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar) j
        = D.φ j := by
      unfold markPhi transfer_Core.φ; rw [hFm, hG, tr_A_eq hP j]
      change _ = ξ * Astar * ‖D.F j‖ * (physAbsorb σ' τ A j * (transfer_G v σ' τ E A y j j).im) /
        physAbsorb σ' τ A j
      field_simp
    rw [hφ]; unfold markM; rw [hFm]; rfl

/-- The closure of `(i, k₀)` with shift `z` as a rank-one update of `G^{(j)}` (41.12):
`G'^{(j)} = G^{(j)} + 2iσ_iβ γ G^{(j)} e_i e_iᵀ G^{(j)}`, `γ` the factor of (38.4) at
`s = 1 + 2iβσ_i G^{(j)}_ii`. -/
private lemma tr_closed (hP : PhysAdm c₀ v σ' σ τ E Astar A) (hξ0 : 0 ≤ ξ) {i : Site N}
    {k₀ : Fin ncp} (hc : (i, k₀) ∉ A) (z : ℝ) (j x u : Site N) :
    transfer_Gh v σ' τ E (ξ * Astar) (insert (i, k₀) A) (Function.update y (i, k₀) z) j x u =
      transfer_Gh v σ' τ E (ξ * Astar) A y j x u + 2 * Complex.I * ((σ' i *
          copyBeta τ ncp : ℝ) : ℂ) *
        closeGamma (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
          ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ *
              Astar) A y j i i)) (closePhase (copyBeta τ ncp) z) *
        transfer_Gh v σ' τ E (ξ * Astar) A y j x i * transfer_Gh v σ' τ E (ξ *
            Astar) A y j i u := by
  have hℓ : 0 ≤ ξ * Astar := mul_nonneg hξ0 hP.astar_pos.le; have hβ := tr_beta_pos hP
  have hM := (tr_bump (physHam_symm v σ' A y) (tr_a_nonneg hP A) E (hP.inv A y) j hℓ).1
  have hM' := (tr_bump (physHam_symm v σ' (insert (i, k₀) A) (Function.update y (i, k₀) z))
    (tr_a_nonneg hP _) E (hP.inv _ _) j hℓ).1
  rw [tr_arg_close _ σ' τ hc y z E j] at hM'; have hd := tr_rank_one_ne hM i _ hM'
  have e : transfer_Gh v σ' τ E (ξ * Astar) (insert (i, k₀) A) (Function.update y (i, k₀) z) j =
      (scatArg (physHam (torusHam N v) σ' (insert (i, k₀) A) (Function.update y (i, k₀) z))
        (transfer_bump (physAbsorb σ' τ (insert (i, k₀) A)) j (ξ * Astar)) E 0)⁻¹ := rfl
  have e0 : transfer_Gh v σ' τ E (ξ * Astar) A y j =
      (scatArg (physHam (torusHam N v) σ' A y) (transfer_bump (physAbsorb σ' τ A) j (ξ *
          Astar)) E 0)⁻¹ :=
    rfl
  rw [e, tr_arg_close _ σ' τ hc y z E j, tr_rank_one_inv hM i _ hd, Matrix.of_apply, e0,
    tr_gamma hβ z]
  ring

/-- The factor `γ` of (38.4) for the closure at `i` seen from `G^{(j)}`. -/
def transfer_γ (v σ' : Site N → ℝ) (τ E ℓ : ℝ) (A : Finset (Site N × Fin ncp))
    (y : Site N × Fin ncp → ℝ) (j i : Site N) (z : ℝ) : ℂ :=
  closeGamma (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
    ((σ' i : ℂ) * transfer_Gh v σ' τ E ℓ A y j i i)) (closePhase (copyBeta τ ncp) z)

/-- The strengths after the closure at `i`: `a'_x = (1 − p_i [x = i]) a_x`. -/
private lemma tr_absorb_closed (hP : PhysAdm c₀ v σ' σ τ E Astar A) {i : Site N} {k₀ : Fin ncp}
    (hc : (i, k₀) ∉ A) (x : Site N) :
    physAbsorb σ' τ (insert (i, k₀) A) x =
      (1 - if x = i then copyP τ A i else 0) * physAbsorb σ' τ A x := by
  rw [tr_absorb_close σ' τ hc x]
  by_cases hx : x = i
  · subst hx; simp only [ite_true]; rw [← tr_pa hP x]; ring
  · simp [hx]

/-- `𝓗` after the closure at `i` with shift `z`, in the data of the current state. -/
private lemma tr_HH_closed {F : Type*} [NormedAddCommGroup F]
    (hP : PhysAdm c₀ v σ' σ τ E Astar A) (hξ0 : 0 ≤ ξ) {i : Site N} {k₀ : Fin ncp}
    (hc : (i, k₀) ∉ A) (z : ℝ) (X : Site N → F) :
    markHH (physCopyState (torusHam N v) σ' τ (insert (i, k₀) A) (Function.update y (i, k₀) z) E)
        (physAbsorb σ' τ (insert (i, k₀) A)) (ξ * Astar) X =
      ∑ j, ∑ k, 4 * ‖X j - X k‖ ^ 2 * ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).e i j k *
        ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j k + 2 * Complex.I *
          ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).p i : ℂ) *
          transfer_γ v σ' τ E (ξ * Astar) A y j i z *
          ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j i *
            (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j i k)‖ ^ 2) := by
  have ha := tr_a_nonneg hP A; have ha' := tr_a_nonneg hP (insert (i, k₀) A)
  rw [physCopyState, tr_HH (physHam_symm v σ' _ _) ha' E (hP.inv _ _)
    (mul_nonneg hξ0 hP.astar_pos.le) X]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hK : (Real.sqrt (physAbsorb σ' τ A j) : ℂ) *
      transfer_Gh v σ' τ E (ξ * Astar) (insert (i, k₀) A) (Function.update y (i, k₀) z) j j k *
      (Real.sqrt (physAbsorb σ' τ A k) : ℂ) =
      (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j k + 2 * Complex.I *
          ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).p i : ℂ) *
          transfer_γ v σ' τ E (ξ * Astar) A y j i z *
          ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j i *
            (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j i k) := by
    rw [tr_closed hP hξ0 hc z j j k]; simp only [transfer_D, transfer_γ]
    have hs : (Real.sqrt (physAbsorb σ' τ A i) : ℂ) * (Real.sqrt (physAbsorb σ' τ A i) : ℂ) =
        (physAbsorb σ' τ A i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i)]
    have hpa : ((σ' i * copyBeta τ ncp : ℝ) : ℂ) =
        (copyP τ A i : ℂ) * (physAbsorb σ' τ A i : ℂ) := by
      rw [← tr_pa hP i]; push_cast; ring
    rw [hpa]
    linear_combination (-(2 * Complex.I * (copyP τ A i : ℂ) *
      closeGamma (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
        ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i)) (closePhase (copyBeta τ ncp) z) *
      (Real.sqrt (physAbsorb σ' τ A j) : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j j i *
      transfer_Gh v σ' τ E (ξ * Astar) A y j i k * (Real.sqrt (physAbsorb σ' τ A k) : ℂ))) * hs
  rw [← hK, tr_norm_sqrt (ha j) (ha k), tr_absorb_closed hP hc j, tr_absorb_closed hP hc k]
  unfold transfer_Core.e; simp only [transfer_D]; unfold transfer_Gh; ring

/-- Either the update term vanishes or `|s| < 1`, so that the expectation formula applies. -/
private lemma tr_case (hP : PhysAdm c₀ v σ' σ τ E Astar A) (hξ0 : 0 ≤ ξ) (j i k : Site N) :
    2 * Complex.I * ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).p i : ℂ) *
        ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j i *
          (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j i k) = 0 ∨
      ‖1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
        ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i)‖ < 1 := by
  have ha := tr_a_nonneg hP A; have hℓ : 0 ≤ ξ * Astar := mul_nonneg hξ0 hP.astar_pos.le
  have hH := physHam_symm v σ' A y; have hb := tr_bump_nonneg ha j hℓ
  have hab := tr_bump_ge (physAbsorb σ' τ A) j hℓ; have hKb := (tr_bump hH ha E (hP.inv A y) j hℓ).1
  rcases hP.marks i with hi | hi
  · left
    have hai : physAbsorb σ' τ A i = 0 := by unfold physAbsorb; rw [hi, zero_mul]
    simp only [transfer_D]; rw [hai, Real.sqrt_zero]; simp
  · by_cases hg : transfer_Gh v σ' τ E (ξ * Astar) A y j i i = 0
    · left
      have hr := tr_root hH hb E hKb i k
      change _ * ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i k‖ ^ 2 ≤
        (transfer_Gh v σ' τ E (ξ * Astar) A y j i i).im at hr
      rw [hg, Complex.zero_im] at hr
      have h0 : physAbsorb σ' τ A k * ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i k‖ ^ 2 = 0 := by
        have := mul_le_mul_of_nonneg_right (hab k) (sq_nonneg ‖transfer_Gh v σ' τ E (ξ *
            Astar) A y j i k‖)
        exact le_antisymm (by linarith) (mul_nonneg (ha k) (sq_nonneg _))
      have hK : (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j i k = 0 := by
        have hn := tr_norm_sqrt (ha i) (ha k) (transfer_Gh v σ' τ E (ξ * Astar) A y j i k)
        have h1 : physAbsorb σ' τ A i * ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i k‖ ^ 2 *
            physAbsorb σ' τ A k = 0 := by
          calc _ = physAbsorb σ' τ A i *
                (physAbsorb σ' τ A k * ‖transfer_Gh v σ' τ E (ξ * Astar) A y j i k‖ ^ 2) := by ring
            _ = 0 := by rw [h0, mul_zero]
        rw [h1] at hn
        exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hn)
      rw [hK, mul_zero, mul_zero]
    · right
      rw [hi]; have hr := tr_root_marked hP hi hb hab hKb
      refine trA_norm_lt (tr_beta_pos hP) ?_ (mul_ne_zero (by exact_mod_cast hP.sigma_pos.ne') hg)
      have := sq_nonneg ‖(σ : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i‖
      have hβ := tr_beta_pos hP
      change 32 * copyBeta τ ncp * ‖(σ : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i‖ ^ 2 ≤
        ((σ : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i).im at hr
      nlinarith [mul_nonneg hβ.le this]

/-- The expectation over the shift of one squared entry after the closure at `i` (41.12):
`𝖤|K_jk + 2ip_i γ K_ji K_ik|² = |K_jk|² + lin + quad`. -/
private lemma tr_term (hχ : IsShiftCutoff χ) (hP : PhysAdm c₀ v σ' σ τ E Astar A) (hξ0 : 0 ≤ ξ)
    (h14 : copyBeta τ ncp / (Astar / σ) ≤ 1 / 4) (i j k : Site N) :
    Integrable (fun z => ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j k + 2 * Complex.I *
          ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).p i : ℂ) *
          transfer_γ v σ' τ E (ξ * Astar) A y j i z *
          ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j i *
            (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j i k)‖ ^ 2)
        (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) ∧
    ∫ z, ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j k + 2 * Complex.I *
          ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).p i : ℂ) *
          transfer_γ v σ' τ E (ξ * Astar) A y j i z *
          ((transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j i *
            (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j i k)‖ ^ 2
        ∂(shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) =
      ‖(transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).K j j k‖ ^ 2 +
        (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).lin i j k +
        (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).quad i j k := by
  have hβ := tr_beta_pos hP; have := trA_prob hχ hβ (div_pos hP.astar_pos hP.sigma_pos) h14
  set D := transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y with hD
  have h := tr_expect (ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) hβ
    (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ *
        Astar) A y j i i))
    (D.K j j k) (D.K j j i * D.K j i k) (2 * Complex.I * (D.p i : ℂ))
    (tr_case (χ := χ) (B₀ := B₀) (Cμ := Cμ) (C₃ := C₃) (y := y) hP hξ0 j i k)
  refine ⟨h.1, ?_⟩; unfold transfer_γ; rw [h.2]
  have hp : 0 ≤ D.p i := div_nonneg hβ.le (tr_copyT hP A hP.small_p i).1.le
  have hc : ‖2 * Complex.I * (D.p i : ℂ)‖ ^ 2 = 4 * D.p i ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    norm_num; ring
  rw [hc]; unfold transfer_Core.lin transfer_Core.quad
  have hμ : D.μ j i = closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
      (copyBeta τ ncp) (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
        ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ * Astar) A y j i i)) := rfl
  have hΓ : D.Γ j i = ∫ z, ‖closeGamma (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) *
      ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ *
          Astar) A y j i i)) (closePhase (copyBeta τ ncp) z)‖ ^ 2
        ∂(shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) := rfl
  rw [hμ, hΓ, norm_mul]
  set μ := closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) (copyBeta τ ncp)
    (1 + 2 * Complex.I * (copyBeta τ ncp : ℂ) * ((σ' i : ℂ) * transfer_Gh v σ' τ E (ξ *
        Astar) A y j i i))
  have e : 2 * Complex.I * (D.p i : ℂ) * μ * (D.K j j i * D.K j i k) =
      2 * Complex.I * (D.p i : ℂ) * μ * D.K j j i * D.K j i k := by ring
  rw [e]; ring

/-- The generator of `𝓗` at a physical state is `𝓛𝓗` of its data with `δ_jk = |X_j − X_k|²`
(41.12). -/
private lemma tr_gen_eq (hχ : IsShiftCutoff χ) {F : Type*} [NormedAddCommGroup F]
    (hP : PhysAdm c₀ v σ' σ τ E Astar A) (hξ0 : 0 ≤ ξ)
    (h14 : copyBeta τ ncp / (Astar / σ) ≤ 1 / 4) (X : Site N → F) :
    physGen (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
        (fun A y => markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A)
          (ξ * Astar) X) A y =
      (transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y).genδ (fun j k => ‖X j - X k‖ ^ 2) := by
  have hβ := tr_beta_pos hP; have hprob := trA_prob hχ hβ (div_pos hP.astar_pos hP.sigma_pos) h14
  set D := transfer_D χ B₀ Cμ C₃ σ Astar ξ v σ' τ E A y with hD
  set ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal
  set Φ : Site N → ℝ := fun i => ∑ j, ∑ k, 4 * ‖X j - X k‖ ^ 2 *
    (D.e i j k * (‖D.K j j k‖ ^ 2 + D.lin i j k + D.quad i j k) - ‖D.K j j k‖ ^ 2)
  have hc : ∀ c ∈ Finset.univ \ A, ∫ z, (markHH (physCopyState (torusHam N v) σ' τ (insert c A)
      (Function.update y c z) E) (physAbsorb σ' τ (insert c A)) (ξ * Astar) X -
      markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar) X) ∂ν =
      Φ c.1 := by
    rintro ⟨i, k₀⟩ hcA; have hcA' : (i, k₀) ∉ A := (Finset.mem_sdiff.1 hcA).2
    have e1 : ∀ z, markHH (physCopyState (torusHam N v) σ' τ (insert (i, k₀) A)
        (Function.update y (i, k₀) z) E) (physAbsorb σ' τ (insert (i, k₀) A)) (ξ * Astar) X =
        ∑ j, ∑ k, 4 * ‖X j - X k‖ ^ 2 * (D.e i j k * ‖D.K j j k + 2 * Complex.I *
          (D.p i : ℂ) * transfer_γ v σ' τ E (ξ * Astar) A y j i z * (D.K j j i * D.K j i k)‖ ^ 2) :=
      fun z => tr_HH_closed hP hξ0 hcA' z X
    have e0 : markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar) X =
        ∑ j, ∑ k, 4 * ‖X j - X k‖ ^ 2 * ‖D.K j j k‖ ^ 2 := by
      rw [tr_HH_eq hP hξ0 X]; rfl
    simp_rw [e1, e0]
    have hint : ∀ j k, Integrable (fun z => 4 * ‖X j - X k‖ ^ 2 * (D.e i j k * ‖D.K j j k +
        2 * Complex.I * (D.p i : ℂ) * transfer_γ v σ' τ E (ξ * Astar) A y j i z *
          (D.K j j i * D.K j i k)‖ ^ 2)) ν := fun j k =>
      ((tr_term hχ hP hξ0 h14 i j k).1.const_mul (D.e i j k)).const_mul _
    rw [integral_sub (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      hint j k) (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    simp_rw [integral_finsetSum _ fun k _ => hint _ k]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_const_mul, (tr_term hχ hP hξ0 h14 i j k).2]; ring
  unfold physGen; rw [Finset.sum_congr rfl hc, tr_open_sum A Φ]; rfl

/-- The pointwise estimate (41.11) with explicit constants: `𝓛𝓗 ≥ c𝓡 − C𝓗` at every admissible
physical state, for `0 ≤ ξ ≤ 1` with `ξ B₀ ≤ 1`, given the bounds (38.25) and the derivative
estimate of the mean with their constants. -/
private lemma tr_pointwise (hχ : IsShiftCutoff χ) {cda Cda cml Kl : ℝ} (hCda : 0 ≤ Cda)
    (hKl : 0 ≤ Kl)
    (hdel : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cda → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cda * min 1 (1 / (A * ‖G‖)))
    (hlip : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cml →
      ∀ (G G' : ℂ) (v : ℝ), 32 * b * ‖G‖ ^ 2 ≤ G.im → 32 * b * ‖G'‖ ^ 2 ≤ G'.im → 0 ≤ v →
        v ≤ 1 / 4 → ‖G' - G‖ ≤ v * G.im →
        ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G') -
          closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
          Kl * v * min 1 (1 / (A * ‖G‖)))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (hξB : ξ * max 1 (8 * Cda) ≤ 1) (X : Site N → F)
    (hP : PhysAdm c₀ v σ' σ τ E Astar A) (h1 : c₀ ≤ cda) (h2 : c₀ ≤ cml) (h3 : c₀ ≤ 1 / 4) :
    (4 / 9 * (31 / 32) ^ 2 / 4) * markRR (physCopyState (torusHam N v) σ' τ A y E)
        (physAbsorb σ' τ A) (ξ * Astar) (copyOmega τ A) X -
      (2 + (8 * (2 * Cda) + 4 + 26 * (2 * Cda) ^ 2 + 8 * (12 * Cda + Kl) ^ 2) +
        13 / 8 * (4 / 9 * (31 / 32) ^ 2)) *
        markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar) X ≤
    physGen (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
        (fun A y => markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A)
          (ξ * Astar) X) A y := by
  have hr := hP.ratio
  have hH := tr_hyp (B₀ := max 1 (8 * Cda)) (Cμ := 2 * Cda) (C₃ := 12 * Cda + Kl) (y := y) hχ hP
    hξ0 hξ1 hdel hlip (hr.trans h1) (hr.trans h2) (hr.trans h3) hCda hKl le_rfl le_rfl
    (le_max_right _ _) (lt_max_of_lt_left one_pos) hξB
  have hm := trv_main hH X
  rw [tr_gen_eq (B₀ := max 1 (8 * Cda)) (Cμ := 2 * Cda) (C₃ := 12 * Cda + Kl) hχ hP hξ0
      (hr.trans h3) X,
    tr_RR_eq (χ := χ) (B₀ := max 1 (8 * Cda)) (Cμ := 2 * Cda) (C₃ := 12 * Cda + Kl) hP X,
    tr_HH_eq (χ := χ) (B₀ := max 1 (8 * Cda)) (Cμ := 2 * Cda) (C₃ := 12 * Cda + Kl) hP hξ0 X]
  exact hm
end Concrete


/-! ### The experiment: laws, measurability and invertibility -/

section ExpScat

variable {N : ℕ} [NeZero N]

/-- The entries of `S − 1 = 2i √a G √a`. -/
private theorem trx_scat_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) :
    (scatMatrix H a E 0 - 1) x y = 2 * Complex.I * ((Real.sqrt (a x) : ℝ) : ℂ) *
      scatResolvent H a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- A singular argument gives `G = 0` and `S = 1`. -/
private theorem trx_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]; exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- The chord distances are nonnegative. -/
private theorem trx_chordSq_nonneg (x y : Site N) : 0 ≤ chordSq N x y :=
  le_trans (by positivity) (chordSq_ge_torusDist x y)

/-- The site energies are nonnegative. -/
private theorem trx_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (trx_chordSq_nonneg i j)

/-- The site energy as a sum over the row. -/
private theorem trx_site_eq (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    siteEnergy S i = ∑ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j := rfl

/-- The site energies of the identity vanish. -/
private theorem trx_site_one (i : Site N) : siteEnergy (1 : Matrix (Site N) (Site N) ℂ) i = 0 := by
  rw [trx_site_eq]; simp

omit [NeZero N] in
/-- The argument as a real symmetric part plus an imaginary diagonal. -/
private theorem trx_scatArg_split (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) :
    scatArg H a E 0 = (H - E • (1 : Matrix (Site N) (Site N) ℝ)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [scatArg]; ring
  · simp [scatArg, h]

/-- The quadratic form of a real symmetric matrix is real. -/
private theorem trx_realForm_im {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : Rᵀ = R)
    (v : ι → ℂ) : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j; simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have h3 : ∑ i, ∑ j, R i j * (star (v i) * v j).im =
      -∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hR i) j; rw [Matrix.transpose_apply] at this; rw [h2, ← this]; ring
  rw [h1]; linarith

/-- The imaginary part of the quadratic form of a diagonal matrix. -/
private theorem trx_diag_form_im {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (v : ι → ℂ) : (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

/-- A kernel vector of a singular argument vanishes where the strength is positive. -/
private theorem trx_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ scatArg H a E 0 *ᵥ v = 0 ∧ ∀ x, 0 < a x → v x = 0 := by
  rw [isUnit_iff_ne_zero, not_not] at h; obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, hMv, fun x hx => ?_⟩
  have hR : (H - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = H - E • 1 := by
    rw [Matrix.transpose_sub, hH, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [trx_scatArg_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    trx_realForm_im _ hR, trx_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

/-- Each row of a unitary matrix has unit norm. -/
private theorem trx_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h; exact_mod_cast h
/-- `d_i ≤ (16N²/π²)(1 − Re S_ii)` for unitary `S`. -/
private theorem trx_site_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) :
    siteEnergy S i ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
  have hrow := trx_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j; rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  have hsum : ∑ j, ‖(S - 1) i j‖ ^ 2 = 2 * (1 - (S i i).re) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
    ring
  have hdiam : ∀ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j ≤
      ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun j => mul_le_mul_of_nonneg_left (chordSq_le_diam i j) (sq_nonneg _)
  calc siteEnergy S i ≤ ∑ j, ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) := by
        rw [trx_site_eq]; exact Finset.sum_le_sum fun j _ => hdiam j
    _ = 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
        rw [← Finset.sum_mul, hsum]; ring
/-- The diagonal entries of a unitary matrix have norm at most one. -/
private theorem trx_diag_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) : ‖S i i‖ ≤ 1 := by
  have hrow := trx_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

/-- `|μ| ≤ 1/(1 − |b|)` for a probability law of the shift and `|b| < 1`. -/
private theorem trx_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
    (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) : ‖closeMean ν β b‖ ≤ 1 / (1 - ‖b‖) := by
  have hb' : ¬ ‖b‖ = 1 := hb.ne; simp only [closeMean, hb', ↓reduceIte]
  have hpt : ∀ y, ‖closeGamma b (closePhase β y)‖ ≤ 1 / (1 - ‖b‖) := by
    intro y; have hz := norm_closePhase hβ y
    have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
      rw [norm_one, norm_mul, hz, mul_one] at this; linarith
    have hpos : 0 < 1 - ‖b‖ := by linarith
    rw [closeGamma, norm_div, hz]; exact one_div_le_one_div_of_le hpos hden
  have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
  rwa [probReal_univ, mul_one] at this
/-- `|μ_i| d_i ≤ 16N²/(π² p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary
`S`, `0 < p < 1`. -/
private theorem trx_mean_site_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * siteEnergy S i ≤
      16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
  have hd := trx_site_le hS i; have hd0 := trx_site_nonneg S i; have hs := trx_diag_le hS i
  set s := S i i with hsdef
  have hK : 0 < 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hR : 0 < 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs; rcases eq_or_lt_of_le hre with heq | hlt
  · have : siteEnergy S i = 0 := le_antisymm (by rw [heq, sub_self, mul_zero] at hd; exact hd) hd0
    rw [this, mul_zero]; exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
    have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by
    have : 0 < 1 - s.re := by linarith
    positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b; nlinarith
  have hμ := trx_closeMean_le (ν := ν) hβ hb1
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by
      have : 0 < 1 - s.re := by linarith
      positivity) hbsq
  calc ‖closeMean ν β b‖ * siteEnergy S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) *
          (16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - s.re)) :=
        mul_le_mul (hμ.trans (h2.trans h3)) hd hd0 (by
          have : 0 < 1 - s.re := by linarith
          positivity)
    _ = 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
        have : 1 - s.re ≠ 0 := by linarith
        field_simp

end ExpScat

section ExpFrac

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem trx_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `t ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem trx_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (trx_beta_nonneg hτ1) (Nat.cast_nonneg _))

/-- At most `n_cp` copies are open. -/
private theorem trx_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) :
    openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)
/-- With an open copy, `0 < p < 1` and `p(1 − p) ≥ βτ`. -/
private theorem trx_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 ∧
      copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast trx_openCount_le A i
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have ht1 : copyT τ A i ≤ 1 := by
    unfold copyT; nlinarith
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT; nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  have hp : copyP τ A i = copyBeta τ ncp / copyT τ A i := rfl
  have h1p : 1 - copyP τ A i = (copyT τ A i - copyBeta τ ncp) / copyT τ A i := by
    rw [hp]; field_simp
  refine ⟨div_pos hβ ht0, ?_, ?_⟩
  · rw [hp, div_lt_one ht0]; linarith
  · have h1 : copyBeta τ ncp ≤ copyP τ A i := by
      rw [hp, le_div_iff₀ ht0]; nlinarith
    have h2 : τ ≤ 1 - copyP τ A i := by
      rw [h1p, le_div_iff₀ ht0]; nlinarith
    exact mul_le_mul h1 h2 hτ0.le (div_pos hβ ht0).le

end ExpFrac

section ExpLaw


/-- The law `ν_b` of (37.3) [ph:shift] has finite total mass for every cutoff. -/
private theorem trx_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) := by
  unfold shiftLaw; simp only
  set μ := (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    infer_instance
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      infer_instance
    · refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))
        (lt_top_iff_ne_top.2 ht)

/-- The bump law has finite mass for every width. -/
private theorem trx_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec; rcases lt_or_ge 0 w with hw | hw
  · have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
    have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
    refine ⟨?_⟩; rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi'.2.lt_top.trans_le' (lintegral_mono fun y => by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  · have h0 : (fun y => ENNReal.ofReal (bumpF (y / w) / w)) = 0 := by
      funext y
      simp only [Pi.zero_apply]
      exact ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonneg_of_nonpos (h2 _) hw)
    rw [bumpLaw, h0, withDensity_zero]
    infer_instance

/-- The product law of the marked variables has finite mass. -/
private theorem trx_markedPrior_finite (L : ℕ) (D₁ D₂ Db ε : ℝ) :
    IsFiniteMeasure (markedPrior L D₁ D₂ Db ε) := by
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := trx_bumpLaw_finite
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => by unfold unifLaw; infer_instance
  unfold markedPrior boundaryLaw
  infer_instance

/-- The marked law in cell coordinates has finite mass. -/
private theorem trx_cellMarked_finite (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L) :
    IsFiniteMeasure (cellMarked L D₁ D₂ Db cc) := by
  have := trx_markedPrior_finite L D₁ D₂ Db (shellResp L cc.v₀ cc.E); unfold cellMarked markedLaw
  infer_instance

/-- The cell law of Lemma 24 has finite mass. -/
private theorem trx_stdCell_finite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have := trx_cellMarked_finite (cellSide M) D₁ D₂ Db cc
  have hgi : Integrable (gaussDens (ι := CellSlot (cellSide M)) M) :=
    show Integrable _ (volume : Measure (CellSlot (cellSide M) → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
  have hg : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (gaussDens M y)) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hle : volume.withDensity (fun y : CellCoord (cellSide M) => ENNReal.ofReal
      (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ≤
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) :=
    withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
        mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      linarith))
  have h2 := isFiniteMeasure_of_le _ hle
  have h1 : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ENNReal.ofReal (markProb M) *
      cellMarked (cellSide M) D₁ D₂ Db cc Set.univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_)
    calc ∫⁻ y, ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)
        ≤ ∫⁻ y, ENNReal.ofReal (markProb M) *
            (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y := by
          refine lintegral_mono fun y => ?_
          rw [ENNReal.ofReal_mul (show 0 ≤ markProb M from (Real.exp_pos _).le)]; gcongr
          exact ENNReal.ofReal_toReal_le
      _ = ENNReal.ofReal (markProb M) *
            ∫⁻ y, (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)
      _ ≤ _ := by gcongr; exact Measure.lintegral_rnDeriv_le
  unfold stdCellLaw cellLaw
  infer_instance

/-- The exposed law of the experiment has finite mass. -/
private theorem trx_law_finite (e : Experiment) : IsFiniteMeasure e.law := by
  have := trx_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  unfold Experiment.law stdExposed exposedLaw cellStateLaw
  infer_instance


/-- Under the status law `δ_{(1,0)}` the relative strength is `0` or `1` almost surely. -/
private theorem trx_cellState_ae' {L : ℕ} (μ : Measure (Bool × CellCoord L)) :
    ∀ᵐ t ∂cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))), t.2.1 = 0 ∨ t.2.1 = 1 := by
  rw [ae_iff]
  have hm : MeasurableSet {q : ℝ × ℝ | ¬ (q.1 = 0 ∨ q.1 = 1)} :=
    ((measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun measurable_fst measurable_const)).compl
  have hset : {t : (Bool × CellCoord L) × (ℝ × ℝ) | ¬ (t.2.1 = 0 ∨ t.2.1 = 1)} =
      Set.univ ×ˢ {q : ℝ × ℝ | ¬ (q.1 = 0 ∨ q.1 = 1)} := by
    ext t; simp
  rw [hset, cellStateLaw, FunLike.coe_add, Pi.add_apply, Measure.prod_prod, Measure.prod_prod,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

/-- The strengths of the experiment are `0` or `σ` almost surely. -/
private theorem trx_law_str (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := trx_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  have hmeas : MeasurableSet {w : e.Sample | ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const).union
        (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const)
  unfold Experiment.law stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hmeas]
  have hpi : ∀ᵐ f ∂(Measure.pi fun c : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, (f c).2.1 = 0 ∨ (f c).2.1 = 1 := by
    have : IsFiniteMeasure (cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
        (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by unfold cellStateLaw; infer_instance
    refine ae_all_iff.2 fun c => ?_
    have h := trx_cellState_ae' (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))))
      (i := c)).eventually h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpi] with q hq x; simp only [exposedMap]
  split_ifs with h1 h2
  · rcases hq ⟨x, h1⟩ with h | h <;> simp [h]
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The shift law of an experiment has finite total mass. -/
private theorem trx_shift_finite (e : Experiment) : IsFiniteMeasure e.shift :=
  trx_shiftLaw_finite _ _ _


/-- Under the status law `δ_{(1,0)}` the relative strengths are nonnegative almost surely. -/
private theorem trx_cellState_ae {L : ℕ} (μ : Measure (Bool × CellCoord L)) :
    ∀ᵐ t ∂cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))), 0 ≤ t.2.1 := by
  rw [ae_iff]
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 < 0} := measurableSet_lt measurable_fst measurable_const
  have hset : {t : (Bool × CellCoord L) × (ℝ × ℝ) | ¬ 0 ≤ t.2.1} =
      Set.univ ×ˢ {q : ℝ × ℝ | q.1 < 0} := by
    ext t; simp
  rw [hset, cellStateLaw, FunLike.coe_add, Pi.add_apply, Measure.prod_prod, Measure.prod_prod,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

/-- The strengths of the experiment are nonnegative almost surely. -/
private theorem trx_law_good (e : Experiment) : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
  have := trx_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  have hmeas : MeasurableSet {w : e.Sample | ∀ x, 0 ≤ w.2 x} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)
  unfold Experiment.law stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hmeas]
  have hpi : ∀ᵐ f ∂(Measure.pi fun c : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, 0 ≤ (f c).2.1 := by
    have : IsFiniteMeasure (cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
        (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by unfold cellStateLaw; infer_instance
    refine ae_all_iff.2 fun c => ?_
    have h := trx_cellState_ae (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))))
      (i := c)).eventually h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpi] with q hq x
  have hσ : 0 ≤ markProb e.M := (Real.exp_pos _).le; simp only [exposedMap]
  split_ifs <;> first | exact le_rfl | exact mul_nonneg hσ (hq _)


/-! ### The experiment at a sample: unitarity, boundedness, measurability -/

end ExpLaw

section ExpState

variable (e : Experiment)

/-- The state is the scattering matrix of the Hamiltonian after the closures. -/
private theorem trx_state_eq (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y = scatMatrix (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0 := rfl

/-- The current inverse is the resolvent of the state. -/
private theorem trx_resolvent_eq (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.resolvent w A y = scatResolvent (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0 := rfl

/-- The remaining strengths are nonnegative for nonnegative sample strengths. -/
private theorem trx_absorb_nonneg (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (x : Site e.N) : 0 ≤ e.absorb w A x :=
  mul_nonneg (hw x) (trx_copyT_nonneg hτ0 hτ1 _ x)

/-- The state is unitary when its argument is invertible. -/
private theorem trx_state_unitary (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (h : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det) : e.state w A y ∈ unitaryGroup (Site e.N) ℂ :=
  scatMatrix_mem_unitaryGroup (physHam_symm _ _ _ _)
    (trx_absorb_nonneg e hτ0 hτ1 hw A) _ h

/-- The transmission energy of a state is bounded. -/
private theorem trx_trans_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) ∧
      transEnergy (e.state w A y) ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  refine ⟨Finset.sum_nonneg fun i _ => trx_site_nonneg _ i, ?_⟩
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det
  · exact transEnergy_le (trx_state_unitary e hτ0 hτ1 hw A y hinv)
  · have h1 : e.state w A y = 1 := by
      rw [trx_state_eq]; exact trx_scat_singular _ _ _ hinv
    rw [h1, transEnergy_eq_sum_siteEnergy]; simp only [trx_site_one, Finset.sum_const_zero]
    positivity

/-- The integrand of (41.9) as a state function. -/
private theorem trx_F_le (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    [IsProbabilityMeasure e.shift] {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (κc q : ℝ) :
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
        (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hN : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hB1 : 0 ≤ 16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    have := mul_pos hβ hτ0; positivity
  have hB2 : 0 ≤ (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det
  swap
  · have h1 : e.state w A y = 1 := by
      rw [trx_state_eq]; exact trx_scat_singular _ _ _ hinv
    simp only [h1, trx_site_one, mul_zero, Finset.sum_const_zero]; positivity
  have hS := trx_state_unitary e hτ0.le hτ1.le hw A y hinv
  have hmu : ∀ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
      16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    intro i; unfold Experiment.copyMean; split_ifs with hn
    · obtain ⟨hp0, hp1, hpp⟩ := trx_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      refine (trx_mean_site_le hS i hp0 hp1 e.shift hβ).trans ?_; have := mul_pos hβ hτ0; gcongr
    · simp only [norm_zero, zero_mul]; exact hB1
  have hsplit : ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      ∑ i, (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) +
        siteEnergy (e.state w A y) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := trx_site_nonneg (e.state w A y) i
    have h1 : (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) *
        siteEnergy (e.state w A y) i ≤ siteEnergy (e.state w A y) i := by
      split_ifs <;> simp [h0]
    rw [add_mul]; exact add_le_add (hmu i) h1
  refine hsplit.trans ?_
  rw [Finset.sum_add_distrib, ← transEnergy_eq_sum_siteEnergy, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast; have := transEnergy_le hS
  nlinarith

end ExpState

section ExpMeasGen

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix family with measurable entries is measurable. -/
private theorem trx_meas_det {M : α → Matrix ι ι ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) : Measurable fun x => (M x).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a matrix family with measurable entries are measurable. -/
private theorem trx_meas_inv {M : α → Matrix ι ι ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) : Measurable fun x => (M x)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (trx_meas_det hM).inv.mul (trx_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

end ExpMeasGen

section ExpMeas

variable (e : Experiment)

/-- The entries of the argument are measurable in the sample and the shifts. -/
private theorem trx_arg_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      scatArg (physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab))
        (e.absorb p.1 A) e.cc.E 0 x x' := by
  simp only [scatArg, physHam, torusHam, Experiment.absorb, physAbsorb, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxx : x = x'
  · subst hxx
    simp only [ite_true]
    have hs : Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
        ∑ k, if (x, k) ∈ e.closed A then p.1.2 x * (p.2 ∘ e.lab) (x, k) else 0 :=
      Finset.measurable_sum _ fun k _ => by
        by_cases h : (x, k) ∈ e.closed A
        · simp only [h, ite_true, Function.comp_apply]; fun_prop
        · simp only [h, ite_false]; exact measurable_const
    refine Measurable.sub (Measurable.sub (Measurable.sub ?_ measurable_const) ?_)
      measurable_const
    · exact Complex.measurable_ofReal.comp ((measurable_const.add
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst))).add hs)
    · exact measurable_const.mul (Complex.measurable_ofReal.comp
        (((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul
          measurable_const))
  · simp only [hxx, ite_false]
    fun_prop

/-- The entries of the current inverse are measurable. -/
private theorem trx_resolvent_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.resolvent p.1 A p.2 x x' :=
  trx_meas_inv (fun i j => trx_arg_meas e A i j) x x'

/-- The entries of the state are measurable. -/
private theorem trx_state_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 x x' := by
  have h : ∀ p : e.Sample × (Fin e.m → ℝ), e.state p.1 A p.2 x x' =
      (1 : Matrix (Site e.N) (Site e.N) ℂ) x x' + 2 * Complex.I *
        ((Real.sqrt (e.absorb p.1 A x) : ℝ) : ℂ) * e.resolvent p.1 A p.2 x x' *
          ((Real.sqrt (e.absorb p.1 A x') : ℝ) : ℂ) := fun p => by
    rw [trx_resolvent_eq, trx_state_eq, ← trx_scat_sub_one, Matrix.sub_apply]; ring
  simp only [h]
  have ha : ∀ z, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ((Real.sqrt (e.absorb p.1 A z) : ℝ) : ℂ) := fun z => by
    simp only [Experiment.absorb, physAbsorb]
    exact Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (((measurable_pi_apply z).comp (measurable_snd.comp measurable_fst)).mul measurable_const))
  exact measurable_const.add (((measurable_const.mul (ha x)).mul
    (trx_resolvent_meas e A x x')).mul (ha x'))

/-- The site energies of the state are measurable. -/
private theorem trx_site_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  simp only [trx_site_eq, Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((trx_state_meas e A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The transmission energy of the state is measurable. -/
private theorem trx_trans_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp only [transEnergy_eq_sum_siteEnergy]
  exact Finset.measurable_sum _ fun i _ => trx_site_meas e A i

/-- The mean update coefficients are measurable. -/
private theorem trx_copyMean_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
  have := trx_shift_finite e; unfold Experiment.copyMean; split_ifs
  · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
    exact measurable_const.add (measurable_const.mul
      ((trx_state_meas e A i i).sub measurable_const))
  · exact measurable_const

/-- The integrand of (41.9) is measurable. -/
private theorem trx_F_meas (A : Finset (Fin e.m)) (κc q : ℝ) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := by
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (trx_site_meas e A i)
  refine (trx_copyMean_meas e A i).norm.add (Measurable.ite ?_ measurable_const
    measurable_const)
  exact measurableSet_le (measurable_const.mul (trx_resolvent_meas e A i i).norm)
    measurable_const

end ExpMeas

section ExpFubini

variable (e : Experiment)

/-- A bounded state function is integrable in the sample. -/
private theorem trx_int_w {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B) (y : Fin e.m → ℝ) :
    Integrable (fun w => G w y) e.law := by
  have := trx_law_finite e
  refine Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    B ?_
  filter_upwards [trx_law_good e] with w hw; rw [Real.norm_eq_abs]; exact hb w hw y

/-- A bounded state function is integrable on the product with a finite law of the shifts. -/
private theorem trx_int_prod {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B)
    (μ : Measure (Fin e.m → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) (e.law.prod μ) := by
  have := trx_law_finite e; refine Integrable.of_bound hm.aestronglyMeasurable B ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (trx_law_good e)] with p hp
  rw [Real.norm_eq_abs]; exact hb p.1 hp p.2

/-- The sample average of a bounded state function is measurable in the shifts. -/
private theorem trx_meas_y {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) :
    Measurable fun y => ∫ w, G w y ∂e.law := by
  have := trx_law_finite e
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := e.law)).measurable

/-- The sample average of a bounded state function is bounded. -/
private theorem trx_abs_int {G : e.Sample → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B) (y : Fin e.m → ℝ) :
    |∫ w, G w y ∂e.law| ≤ B * e.law.real Set.univ := by
  have := trx_law_finite e
  have h := norm_integral_le_of_norm_le_const (μ := e.law) (C := B) (f := fun w => G w y)
    (by filter_upwards [trx_law_good e] with w hw; rw [Real.norm_eq_abs]; exact hb w hw y)
  rwa [Real.norm_eq_abs] at h

/-- The real-time mean of a bounded state function is the mixture of its sample average. -/
private theorem trx_mean_eq [IsProbabilityMeasure e.shift]
    (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ)
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G w A y| ≤ B) (s : ℝ) :
    e.mean G s = clockMix (fun _ => e.shift) (fun A y => ∫ w, G w A y ∂e.law) s := by
  have := trx_law_finite e
  have hν : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => inferInstance
  unfold Experiment.mean clockMix; rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_const_mul]; congr 1
    exact integral_integral_swap (f := fun w y => G w A y)
      (trx_int_prod e (hm A) (fun w hw y => hb w hw A y) _)
  · intro A _
    refine Integrable.const_mul ?_ _
    exact (trx_int_prod e (hm A) (fun w hw y => hb w hw A y)
      (stateLaw (fun _ => e.shift) A)).integral_prod_left

/-- The mixture is monotone in bounded measurable state functions at times `s ≥ 0`. -/
private theorem trx_clockMix_mono [IsProbabilityMeasure e.shift]
    {D R : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hDm : ∀ A, Measurable (D A))
    (hRm : ∀ A, Measurable (R A)) {B : ℝ} (hDb : ∀ A y, |D A y| ≤ B)
    (hRb : ∀ A y, |R A y| ≤ B) (hle : ∀ A y, R A y ≤ D A y) {s : ℝ} (hs : 0 ≤ s) :
    clockMix (fun _ => e.shift) R s ≤ clockMix (fun _ => e.shift) D s := by
  have hν : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => inferInstance
  unfold clockMix
  refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ ?_
  · refine integral_mono ?_ ?_ (hle A)
    · exact Integrable.of_bound (hRm A).aestronglyMeasurable B
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hRb A y)
    · exact Integrable.of_bound (hDm A).aestronglyMeasurable B
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hDb A y)
  · unfold clockWeight
    have : 0 ≤ 1 - Real.exp (-s) := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
    positivity

end ExpFubini


/-! ### Bounds on `𝓗` and `𝓡` at the states of the experiment -/

section ExpBounds

variable {N : ℕ} [NeZero N]

/-- `|X_i − X_k|² = r_ik²` for the physical chord data. -/
private lemma tr_siteVec_sq (i k : Site N) : ‖siteVec N i - siteVec N k‖ ^ 2 = chordSq N i k := by
  simp only [siteVec, siteEmb, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  unfold chordSq; simp only [Real.norm_eq_abs, sq_abs]; ring

/-- `d_j = Σ_k W_jk |X_j − X_k|²` with the physical chord data is the site energy. -/
private lemma tr_rowEn_site (S : Matrix (Site N) (Site N) ℂ) (j : Site N) :
    rowEn (scatW S) (siteVec N) j = siteEnergy S j := by
  unfold rowEn siteEnergy; simp only [tr_siteVec_sq]

/-- `Im markG ≥ 0` for a symmetric `H` and strengths `a ≥ 0`. -/
private lemma tr_markG_im {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (j : Site N) : 0 ≤ (markG (scatMatrix H a E 0) a j).im := by
  rcases (ha j).eq_or_lt with haj | haj
  · rw [markG, ← haj]; simp
  · rw [tr_markG H E haj]
    by_cases hK : IsUnit (scatArg H a E 0).det
    · exact tr_res_im_nonneg hH ha E hK j
    · have hG : scatResolvent H a E 0 = 0 := by
        rw [scatResolvent_eq]; exact Matrix.nonsing_inv_apply_not_isUnit _ hK
      rw [hG]; simp

/-- `m_j ≤ 1` for `ℓ ≥ 0`. -/
private lemma tr_markM_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (j : Site N) :
    markM (scatMatrix H a E 0) a ℓ j ≤ 1 := by
  unfold markM markF; have h := (tr_F_le (tr_markG_im hH ha E j) hℓ).1
  have := norm_nonneg (Complex.I + (ℓ : ℂ) * markG (scatMatrix H a E 0) a j)⁻¹; nlinarith

/-- `0 ≤ 𝓗 ≤ d` for the physical chord data. -/
private lemma tr_HH_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    0 ≤ markHH (scatMatrix H a E 0) a ℓ (siteVec N) ∧
      markHH (scatMatrix H a E 0) a ℓ (siteVec N) ≤ transEnergy (scatMatrix H a E 0) := by
  unfold markHH; simp only [tr_rowEn_site]; rw [transEnergy_eq_sum_siteEnergy]; constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (trx_site_nonneg _ j)
  · refine Finset.sum_le_sum fun j _ => ?_
    have := tr_markM_le hH ha E hℓ j; have := trx_site_nonneg (scatMatrix H a E 0) j; nlinarith

/-- `0 ≤ 𝓡 ≤ d` for the physical chord data and weights `0 ≤ ω ≤ 1`. -/
private lemma tr_RR_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {ω : Site N → ℝ} (hω0 : ∀ i, 0 ≤ ω i)
    (hω1 : ∀ i, ω i ≤ 1) :
    0 ≤ markRR (scatMatrix H a E 0) a ℓ ω (siteVec N) ∧
      markRR (scatMatrix H a E 0) a ℓ ω (siteVec N) ≤ transEnergy (scatMatrix H a E 0) := by
  set S := scatMatrix H a E 0
  have hW : ∀ i j, 0 ≤ scatW S i j := fun i j => sq_nonneg _
  have hα : ∀ i, 0 ≤ scatAlpha S i := fun i => Finset.sum_nonneg fun j _ => hW i j
  have hr : ∀ i, 0 ≤ rowEn (scatW S) (siteVec N) i := fun i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)
  have hM : ∀ j, 0 ≤ markM S a ℓ j := fun j => sq_nonneg _
  have hterm : ∀ i j, 0 ≤ (if markV S i j * markPhi S a ℓ j ≤ 1 / 8 then
      ω i * markM S a ℓ j * scatW S i j * (rowEn (scatW S) (siteVec N) i / scatAlpha S i)
      else 0) := by
    intro i j; split_ifs
    · have := hω0 i; have := hM j; have := hW i j; have := hr i; have := hα i
      positivity
    · exact le_rfl
  unfold markRR; constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  rw [transEnergy_eq_sum_siteEnergy]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← tr_rowEn_site]
  calc ∑ j, (if markV S i j * markPhi S a ℓ j ≤ 1 / 8 then
        ω i * markM S a ℓ j * scatW S i j * (rowEn (scatW S) (siteVec N) i / scatAlpha S i)
        else 0)
      ≤ ∑ j, scatW S i j * (rowEn (scatW S) (siteVec N) i / scatAlpha S i) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hq : 0 ≤ rowEn (scatW S) (siteVec N) i / scatAlpha S i := div_nonneg (hr i) (hα i)
        split_ifs
        · have h1 := hω1 i; have h2 := tr_markM_le hH ha E hℓ j
          have h3 : ω i * markM S a ℓ j ≤ 1 := by
            nlinarith [hω0 i, hM j]
          have := mul_nonneg (hW i j) hq
          calc ω i * markM S a ℓ j * scatW S i j * (rowEn (scatW S) (siteVec N) i /
                scatAlpha S i) = (ω i * markM S a ℓ j) * (scatW S i j *
                (rowEn (scatW S) (siteVec N) i / scatAlpha S i)) := by ring
            _ ≤ 1 * (scatW S i j * (rowEn (scatW S) (siteVec N) i / scatAlpha S i)) :=
                mul_le_mul_of_nonneg_right h3 this
            _ = _ := one_mul _
        · exact mul_nonneg (hW i j) hq
    _ = scatAlpha S i * (rowEn (scatW S) (siteVec N) i / scatAlpha S i) := by
        rw [← Finset.sum_mul]; rfl
    _ ≤ rowEn (scatW S) (siteVec N) i := by
        rcases (hα i).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]; exact hr i
        · rw [mul_div_cancel₀ _ h0.ne']

/-- At a singular state `𝓗 = 0`. -/
private lemma tr_HH_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ℓ : ℝ)
    (h : ¬ IsUnit (scatArg H a E 0).det) {F : Type*} [NormedAddCommGroup F] (X : Site N → F) :
    markHH (scatMatrix H a E 0) a ℓ X = 0 := by
  rw [trx_scat_singular H a E h]; unfold markHH rowEn scatW; simp

/-- At a singular state `𝓡 = 0`. -/
private lemma tr_RR_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ℓ : ℝ)
    (ω : Site N → ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) {F : Type*} [NormedAddCommGroup F]
    (X : Site N → F) : markRR (scatMatrix H a E 0) a ℓ ω X = 0 := by
  rw [trx_scat_singular H a E h]; unfold markRR scatW; simp

/-- Singularity of the argument does not depend on the closures and the shifts when the
strengths are nonnegative: a kernel vector vanishes at every mark. -/
private lemma tr_dich {ncp : ℕ} {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ' : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ' x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (E : ℝ)
    {A' : Finset (Site N × Fin ncp)} {y' : Site N × Fin ncp → ℝ}
    (h : ¬ IsUnit (scatArg (physHam H σ' A' y') (physAbsorb σ' τ A') E 0).det)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    ¬ IsUnit (scatArg (physHam H σ' A y) (physAbsorb σ' τ A) E 0).det := by
  have hpt : (physHam H σ' A' y')ᵀ = physHam H σ' A' y' := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have ha : ∀ x, 0 ≤ physAbsorb σ' τ A' x := fun x =>
    mul_nonneg (hσ x) (trx_copyT_nonneg hτ0.le hτ1 A' x)
  obtain ⟨v, hv, hMv, hva⟩ := trx_kernel hpt ha E h
  have hv0 : ∀ x, σ' x ≠ 0 → v x = 0 := by
    intro x hx
    have ht : 0 < copyT τ A' x := by
      have := mul_nonneg (trx_beta_nonneg (ncp := ncp) hτ1)
        (Nat.cast_nonneg (α := ℝ) (openCount A' x))
      unfold copyT; linarith
    exact hva x (mul_pos (lt_of_le_of_ne (hσ x) (Ne.symm hx)) ht)
  have hent : ∀ x x', scatArg (physHam H σ' A y) (physAbsorb σ' τ A) E 0 x x' * v x' =
      scatArg (physHam H σ' A' y') (physAbsorb σ' τ A') E 0 x x' * v x' := by
    intro x x'
    by_cases hxx : x = x'
    · subst hxx
      by_cases hx : σ' x = 0
      · simp [scatArg, physHam, physAbsorb, hx]
      · rw [hv0 x hx, mul_zero, mul_zero]
    · simp [scatArg, physHam, hxx]
  rw [isUnit_iff_ne_zero, not_not]; refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  funext x
  have := congrFun hMv x; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
  rw [← this]
  exact Finset.sum_congr rfl fun x' _ => hent x x'

end ExpBounds


/-! ### `𝓗` and `𝓡` on the experiment -/

section ExpHR

variable (e : Experiment)

/-- `𝓗` at the state `(w, A, y)` of the experiment with the physical chord data. -/
def transfer_HH (ℓ : ℝ) (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) : ℝ :=
  markHH (e.state w A y) (e.absorb w A) ℓ (siteVec e.N)

/-- `𝓡` at the state `(w, A, y)` of the experiment with the physical chord data. -/
def transfer_RR (ℓ : ℝ) (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) : ℝ :=
  markRR (e.state w A y) (e.absorb w A) ℓ (copyOmega e.τ (e.closed A)) (siteVec e.N)

private lemma tr_absorb_meas (A : Finset (Fin e.m)) (x : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.absorb p.1 A x := by
  simp only [Experiment.absorb, physAbsorb]
  exact ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul measurable_const

private lemma tr_W_meas (A : Finset (Fin e.m)) (i k : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => scatW (e.state p.1 A p.2) i k := by
  unfold scatW; simp only [Matrix.sub_apply]
  exact ((trx_state_meas e A i k).sub measurable_const).norm.pow_const 2

private lemma tr_markG_meas (A : Finset (Fin e.m)) (j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      markG (e.state p.1 A p.2) (e.absorb p.1 A) j := by
  unfold markG; simp only [Matrix.sub_apply]
  exact ((trx_state_meas e A j j).sub measurable_const).div
    (measurable_const.mul (Complex.measurable_ofReal.comp (tr_absorb_meas e A j)))

private lemma tr_markF_meas (A : Finset (Fin e.m)) (ℓ : ℝ) (j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      markF (e.state p.1 A p.2) (e.absorb p.1 A) ℓ j := by
  unfold markF; exact (measurable_const.add (measurable_const.mul (tr_markG_meas e A j))).inv

private lemma tr_rowEn_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      rowEn (scatW (e.state p.1 A p.2)) (siteVec e.N) i := by
  unfold rowEn
  exact Finset.measurable_sum _ fun k _ => (tr_W_meas e A i k).mul measurable_const

private lemma tr_HH_meas (ℓ : ℝ) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transfer_HH e ℓ p.1 A p.2 := by
  unfold transfer_HH markHH markM
  exact Finset.measurable_sum _ fun j _ =>
    ((tr_markF_meas e A ℓ j).norm.pow_const 2).mul (tr_rowEn_meas e A j)

private lemma tr_alpha_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => scatAlpha (e.state p.1 A p.2) i :=
  Finset.measurable_sum _ fun k _ => tr_W_meas e A i k

private lemma tr_RR_meas (ℓ : ℝ) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transfer_RR e ℓ p.1 A p.2 := by
  unfold transfer_RR markRR
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have hV : Measurable fun p : e.Sample × (Fin e.m → ℝ) => markV (e.state p.1 A p.2) i j := by
    unfold markV wQ wAlpha; exact measurable_const.mul ((tr_W_meas e A i j).div
      ((tr_alpha_meas e A i).mul (tr_alpha_meas e A j)))
  have hPhi : Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      markPhi (e.state p.1 A p.2) (e.absorb p.1 A) ℓ j := by
    unfold markPhi
    exact (measurable_const.mul (Complex.measurable_im.comp (tr_markG_meas e A j))).mul
      (tr_markF_meas e A ℓ j).norm
  refine Measurable.ite (measurableSet_le (hV.mul hPhi) measurable_const) ?_ measurable_const
  unfold markM; exact ((measurable_const.mul ((tr_markF_meas e A ℓ j).norm.pow_const 2)).mul
    (tr_W_meas e A i j)).mul ((tr_rowEn_meas e A i).div (tr_alpha_meas e A i))

end ExpHR


/-! ### The generator of `𝓗` at a sample of the experiment -/

section ExpGen

variable (e : Experiment)

/-- The generator over the clock labels is `physGen` over the copy labels. -/
private lemma tr_relabel (ν : Measure ℝ)
    (G : Finset e.Lab → (e.Lab → ℝ) → ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    ∑ a ∈ Aᶜ, ∫ z, (G (e.closed (insert a A)) ((Function.update y a z) ∘ e.lab) -
        G (e.closed A) (y ∘ e.lab)) ∂ν =
      physGen ν G (e.closed A) (y ∘ e.lab) := by
  unfold physGen
  refine Finset.sum_equiv e.lab.symm (fun a => ?_) (fun a _ => ?_)
  · simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and, Experiment.closed,
      Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  · simp only [Experiment.closed, Finset.map_insert, Equiv.coe_toEmbedding,
      Function.update_comp_equiv]

/-- The experiment at one sample with marks in `{0, σ}`: the generator of `𝓗` is at least
`c𝓡 − C𝓗` at every clock state (41.11). -/
private lemma tr_gen_w {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (heχ : e.χ = χ) {cda Cda cml Kl c₀ : ℝ}
    (hCda : 0 ≤ Cda) (hKl : 0 ≤ Kl)
    (hdel : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cda → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cda * min 1 (1 / (A * ‖G‖)))
    (hlip : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cml →
      ∀ (G G' : ℂ) (v : ℝ), 32 * b * ‖G‖ ^ 2 ≤ G.im → 32 * b * ‖G'‖ ^ 2 ≤ G'.im → 0 ≤ v →
        v ≤ 1 / 4 → ‖G' - G‖ ≤ v * G.im →
        ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G') -
          closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
          Kl * v * min 1 (1 / (A * ‖G‖)))
    (h1 : c₀ ≤ cda) (h2 : c₀ ≤ cml) (h3 : c₀ ≤ 1 / 4)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hξB : ξ * max 1 (8 * Cda) ≤ 1)
    (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hA : 0 < shiftCut e.M)
    (hrat : copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀)
    (hsmall : ∀ i, ∀ A : Finset (Fin e.m), copyP e.τ (e.closed A) i ≤ 1 / 32)
    {w : e.Sample} (hw : ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    (4 / 9 * (31 / 32) ^ 2 / 4) * transfer_RR e (ξ * shiftCut e.M) w A y -
      (2 + (8 * (2 * Cda) + 4 + 26 * (2 * Cda) ^ 2 + 8 * (12 * Cda + Kl) ^ 2) +
        13 / 8 * (4 / 9 * (31 / 32) ^ 2)) * transfer_HH e (ξ * shiftCut e.M) w A y ≤
    ∑ a ∈ Aᶜ, ∫ z, (transfer_HH e (ξ * shiftCut e.M) w (insert a A) (Function.update y a z) -
        transfer_HH e (ξ * shiftCut e.M) w A y) ∂e.shift := by
  have hσ : 0 < markProb e.M := Real.exp_pos _
  have hw0 : ∀ x, 0 ≤ w.2 x := fun x => by rcases hw x with h | h <;> rw [h]; exact hσ.le
  by_cases hinv : ∀ (A' : Finset e.Lab) (y' : e.Lab → ℝ),
      IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 A' y') (physAbsorb w.2 e.τ A') e.cc.E 0).det
  · have hP : PhysAdm c₀ w.1 w.2 (markProb e.M) e.τ e.cc.E (shiftCut e.M) (e.closed A) :=
      ⟨hncp, hτ0, hτ1, hσ, hA, hw, hrat, fun i => hsmall i A, hinv⟩
    have h := tr_pointwise (y := y ∘ e.lab) hχ hCda hKl hdel hlip hξ0 hξ1 hξB (siteVec e.N) hP
      h1 h2 h3
    rw [← tr_relabel e] at h; have hs : e.shift = shiftLaw χ (shiftCut e.M / markProb e.M)
        (copyBeta e.τ e.ncp).toNNReal := by rw [Experiment.shift, heχ]
    rw [hs]; exact h
  · push Not at hinv
    obtain ⟨A', y', h'⟩ := hinv
    have hT : (torusHam e.N w.1)ᵀ = torusHam e.N w.1 := by
      have := physHam_symm (ncp := e.ncp) w.1 w.2 ∅ (fun _ => 0)
      simpa [physHam] using this
    have hsing : ∀ A y, ¬ IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A)
        (y ∘ e.lab)) (e.absorb w A) e.cc.E 0).det := fun A y =>
      tr_dich hT hw0 hτ0 hτ1.le e.cc.E h' (e.closed A) (y ∘ e.lab)
    have hH0 : ∀ A y, transfer_HH e (ξ * shiftCut e.M) w A y = 0 := fun A y =>
      tr_HH_singular _ _ _ _ (hsing A y) _
    have hR0 : ∀ A y, transfer_RR e (ξ * shiftCut e.M) w A y = 0 := fun A y =>
      tr_RR_singular _ _ _ _ _ (hsing A y) _
    simp only [hH0, hR0, sub_self, integral_zero, Finset.sum_const_zero, mul_zero, le_refl]

end ExpGen



/-! ### Integration in time -/

section Time

variable {m : ℕ}

/-- The mixture is continuous in time. -/
private lemma tr_clockMix_cont (ν : Fin m → Measure ℝ) (G : Finset (Fin m) → (Fin m → ℝ) → ℝ) :
    Continuous (clockMix ν G) := by
  unfold clockMix clockWeight
  fun_prop

/-- The weights are nonnegative at times `s ≥ 0`. -/
private lemma tr_weight_nonneg {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
  positivity

/-- The integrated generator inequality: from `c R − C D ≤ 𝓛D` state by state,
`c ∫_I R ≤ D(s₁) − D(s₀) + C ∫_I D` for the mixtures on `I = [s₀, s₁] ⊂ [0, ∞)`. -/
private lemma tr_ftc (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {D R : Finset (Fin m) → (Fin m → ℝ) → ℝ} {B c C : ℝ} (hDm : ∀ A, Measurable (D A))
    (hDb : ∀ A y, |D A y| ≤ B) (hRm : ∀ A, Measurable (R A)) (hRb : ∀ A y, |R A y| ≤ B)
    (hgen : ∀ A y, c * R A y - C * D A y ≤ Anderson2D.Clock.clockGen ν (fun A y _ => D A y) A y 0)
    {s₀ s₁ : ℝ} (h0 : 0 ≤ s₀) (h01 : s₀ ≤ s₁) :
    c * ∫ s in s₀..s₁, clockMix ν R s ≤
      clockMix ν D s₁ - clockMix ν D s₀ + C * ∫ s in s₀..s₁, clockMix ν D s := by
  classical
  set L : Finset (Fin m) → (Fin m → ℝ) → ℝ :=
    fun A y => Anderson2D.Clock.clockGen ν (fun A y _ => D A y) A y 0 with hL
  have hLi : ∀ A, Integrable (L A) (stateLaw ν A) := by
    intro A; have hint : ∀ a ∈ Aᶜ, Integrable
        (fun y : Fin m → ℝ => ∫ z, (D (insert a A) (Function.update y a z) - D A y) ∂ν a)
        (stateLaw ν A) := by
      intro a _
      have hm : Measurable fun p : (Fin m → ℝ) × ℝ =>
          D (insert a A) (Function.update p.1 a p.2) - D A p.1 :=
        ((hDm _).comp measurable_update').sub ((hDm A).comp measurable_fst)
      refine Integrable.of_bound
        (hm.stronglyMeasurable.integral_prod_right' (ν := ν a)).measurable.aestronglyMeasurable
        (2 * B) (ae_of_all _ fun y => ?_)
      have hb : ∀ z, ‖D (insert a A) (Function.update y a z) - D A y‖ ≤ 2 * B := by
        intro z; rw [Real.norm_eq_abs]; have k1 := hDb (insert a A) (Function.update y a z)
        have k2 := hDb A y
        calc |D (insert a A) (Function.update y a z) - D A y|
            ≤ |D (insert a A) (Function.update y a z)| + |D A y| := abs_sub _ _
          _ ≤ 2 * B := by linarith
      have := norm_integral_le_of_norm_le_const (μ := ν a)
        (f := fun z => D (insert a A) (Function.update y a z) - D A y) (C := 2 * B)
        (ae_of_all _ hb)
      rwa [probReal_univ, mul_one] at this
    simpa only [hL, Anderson2D.Clock.clockGen] using integrable_finsetSum _ hint
  have hRi : ∀ A, Integrable (R A) (stateLaw ν A) := fun A =>
    Integrable.of_bound (hRm A).aestronglyMeasurable B (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hRb A y)
  have hDi : ∀ A, Integrable (D A) (stateLaw ν A) := fun A =>
    Integrable.of_bound (hDm A).aestronglyMeasurable B (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hDb A y)
  have hftc : ∫ s in s₀..s₁, clockMix ν L s = clockMix ν D s₁ - clockMix ν D s₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_clockMix ν hDm hDb s)
      ((tr_clockMix_cont ν L).intervalIntegrable _ _)
  have hlin : ∀ s, c * clockMix ν R s - C * clockMix ν D s =
      ∑ A, clockWeight m s A * ∫ y, (c * R A y - C * D A y) ∂(stateLaw ν A) := by
    intro s; unfold clockMix; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_sub ((hRi A).const_mul c) ((hDi A).const_mul C), integral_const_mul,
      integral_const_mul]
    ring
  have hmono : ∀ s ∈ Set.Icc s₀ s₁, c * clockMix ν R s - C * clockMix ν D s ≤
      clockMix ν L s := by
    intro s hs; rw [hlin]; unfold clockMix
    refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_
      (tr_weight_nonneg (h0.trans hs.1) A)
    exact integral_mono (((hRi A).const_mul c).sub ((hDi A).const_mul C)) (hLi A)
      fun y => hgen A y
  have iR : IntervalIntegrable (fun s => c * clockMix ν R s) volume s₀ s₁ :=
    ((tr_clockMix_cont ν R).const_mul c).intervalIntegrable _ _
  have iD : IntervalIntegrable (fun s => C * clockMix ν D s) volume s₀ s₁ :=
    ((tr_clockMix_cont ν D).const_mul C).intervalIntegrable _ _
  have iL : IntervalIntegrable (clockMix ν L) volume s₀ s₁ :=
    (tr_clockMix_cont ν L).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on h01 (iR.sub iD) iL hmono
  rw [hftc, intervalIntegral.integral_sub iR iD, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  linarith

end Time

/-! ### Integration over the samples and in time -/

section ExpInt

variable (e : Experiment)

/-- `0 ≤ ω_i ≤ 1` for `0 < τ < 1`. -/
private lemma tr_omega_bounds {ι : Type*} [DecidableEq ι] {ncp : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := trx_beta_nonneg hτ1.le
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn; unfold copyT; linarith
  unfold copyOmega copyP; refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  rw [mul_div_assoc', div_le_one ht]; unfold copyT; linarith

/-- `|𝓗| ≤ B` at a sample with nonnegative strengths. -/
private lemma tr_HH_bd (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (w : e.Sample)
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |transfer_HH e ℓ w A y| ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  obtain ⟨h0, h1⟩ := tr_HH_le (physHam_symm w.1 w.2 (e.closed A) (y ∘ e.lab))
    (trx_absorb_nonneg e hτ0.le hτ1.le hw A) e.cc.E hℓ
  have h2 := (trx_trans_le e hτ0.le hτ1.le hw A y).2; have h0' : 0 ≤ transfer_HH e ℓ w A y := h0
  have h1' : transfer_HH e ℓ w A y ≤ transEnergy (e.state w A y) := h1
  have hB : 0 ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  exact abs_le.2 ⟨by linarith, h1'.trans h2⟩

/-- `|𝓡| ≤ B` at a sample with nonnegative strengths. -/
private lemma tr_RR_bd (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (w : e.Sample)
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |transfer_RR e ℓ w A y| ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  obtain ⟨h0, h1⟩ := tr_RR_le (physHam_symm w.1 w.2 (e.closed A) (y ∘ e.lab))
    (trx_absorb_nonneg e hτ0.le hτ1.le hw A) e.cc.E hℓ
    (fun i => (tr_omega_bounds hτ0 hτ1 (e.closed A) i).1)
    (fun i => (tr_omega_bounds hτ0 hτ1 (e.closed A) i).2)
  have h2 := (trx_trans_le e hτ0.le hτ1.le hw A y).2; have h0' : 0 ≤ transfer_RR e ℓ w A y := h0
  have h1' : transfer_RR e ℓ w A y ≤ transEnergy (e.state w A y) := h1
  have hB : 0 ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  exact abs_le.2 ⟨by linarith, h1'.trans h2⟩

/-- The generator of the sample average of `𝓗` is at least `c𝓡 − C𝓗` averaged (41.11). -/
private lemma tr_gen_int {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (heχ : e.χ = χ)
    {cda Cda cml Kl c₀ : ℝ} (hCda : 0 ≤ Cda) (hKl : 0 ≤ Kl)
    (hdel : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cda → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cda * min 1 (1 / (A * ‖G‖)))
    (hlip : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cml →
      ∀ (G G' : ℂ) (v : ℝ), 32 * b * ‖G‖ ^ 2 ≤ G.im → 32 * b * ‖G'‖ ^ 2 ≤ G'.im → 0 ≤ v →
        v ≤ 1 / 4 → ‖G' - G‖ ≤ v * G.im →
        ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G') -
          closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
          Kl * v * min 1 (1 / (A * ‖G‖)))
    (h1 : c₀ ≤ cda) (h2 : c₀ ≤ cml) (h3 : c₀ ≤ 1 / 4)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hξB : ξ * max 1 (8 * Cda) ≤ 1)
    (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hA : 0 < shiftCut e.M)
    (hrat : copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀)
    (hsmall : ∀ i, ∀ A : Finset (Fin e.m), copyP e.τ (e.closed A) i ≤ 1 / 32)
    [IsProbabilityMeasure e.shift] (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    (4 / 9 * (31 / 32) ^ 2 / 4) * ∫ w, transfer_RR e (ξ * shiftCut e.M) w A y ∂e.law -
      (2 + (8 * (2 * Cda) + 4 + 26 * (2 * Cda) ^ 2 + 8 * (12 * Cda + Kl) ^ 2) +
        13 / 8 * (4 / 9 * (31 / 32) ^ 2)) * ∫ w, transfer_HH e (ξ * shiftCut e.M) w A y ∂e.law ≤
    Anderson2D.Clock.clockGen (fun _ => e.shift)
      (fun A y _ => ∫ w, transfer_HH e (ξ * shiftCut e.M) w A y ∂e.law) A y 0 := by
  have := trx_law_finite e; set ℓ := ξ * shiftCut e.M with hℓdef
  have hℓ : 0 ≤ ℓ := mul_nonneg hξ0 hA.le
  set B := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)
  set c := (4 / 9 * (31 / 32) ^ 2 / 4 : ℝ)
  set C := (2 + (8 * (2 * Cda) + 4 + 26 * (2 * Cda) ^ 2 + 8 * (12 * Cda + Kl) ^ 2) +
        13 / 8 * (4 / 9 * (31 / 32) ^ 2) : ℝ)
  have hHm := fun A => tr_HH_meas e ℓ A
  have hRm := fun A => tr_RR_meas e ℓ A
  have hHb := tr_HH_bd e hτ0 hτ1 hℓ; have hRb := tr_RR_bd e hτ0 hτ1 hℓ
  unfold Anderson2D.Clock.clockGen
  set g : Fin e.m → ℝ × e.Sample → ℝ := fun a p =>
    transfer_HH e ℓ p.2 (insert a A) (Function.update y a p.1) - transfer_HH e ℓ p.2 A y with hg
  have hgm : ∀ a, Measurable (g a) := by
    intro a
    have k1 : Measurable fun p : ℝ × e.Sample =>
        transfer_HH e ℓ p.2 (insert a A) (Function.update y a p.1) :=
      (hHm (insert a A)).comp (f := fun p : ℝ × e.Sample => (p.2, Function.update y a p.1))
        (measurable_snd.prodMk ((measurable_update y).comp measurable_fst))
    have k2 : Measurable fun p : ℝ × e.Sample => transfer_HH e ℓ p.2 A y :=
      (hHm A).comp (f := fun p : ℝ × e.Sample => (p.2, y))
        (measurable_snd.prodMk measurable_const)
    exact k1.sub k2
  have hgi : ∀ a, Integrable (g a) (e.shift.prod e.law) := by
    intro a; refine Integrable.of_bound (hgm a).aestronglyMeasurable (2 * B) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (trx_law_good e)] with p hp
    rw [Real.norm_eq_abs]; have k1 := hHb p.2 hp (insert a A) (Function.update y a p.1)
    have k2 := hHb p.2 hp A y
    calc |g a p| ≤ |transfer_HH e ℓ p.2 (insert a A) (Function.update y a p.1)| +
          |transfer_HH e ℓ p.2 A y| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have hswap : ∀ a ∈ Aᶜ, ∫ z, ((∫ w, transfer_HH e ℓ w (insert a A) (Function.update y a z) ∂e.law) -
      ∫ w, transfer_HH e ℓ w A y ∂e.law) ∂e.shift = ∫ w, ∫ z, g a (z, w) ∂e.shift ∂e.law := by
    intro a _
    rw [← integral_integral_swap (f := fun z w => g a (z, w)) (hgi a)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact (integral_sub (trx_int_w e (hHm (insert a A))
      (fun w hw y => hHb w hw (insert a A) y) (Function.update y a z))
      (trx_int_w e (hHm A) (fun w hw y => hHb w hw A y) y)).symm
  rw [Finset.sum_congr rfl hswap, ← integral_finsetSum _ fun a _ =>
    (hgi a).integral_prod_right]
  have hRi := trx_int_w e (hRm A) (fun w hw y => hRb w hw A y) y
  have hHi := trx_int_w e (hHm A) (fun w hw y => hHb w hw A y) y
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hRi.const_mul c)
    (hHi.const_mul C)]
  refine integral_mono_ae ((hRi.const_mul c).sub (hHi.const_mul C))
    (integrable_finsetSum _ fun a _ => (hgi a).integral_prod_right) ?_
  filter_upwards [trx_law_str e] with w hw
  exact tr_gen_w e hχ heχ hCda hKl hdel hlip h1 h2 h3 hξ0 hξ1 hξB hncp hτ0 hτ1 hA hrat hsmall hw A y


/-- `|i + ℓg| ≥ ℓ|g|` for `Im g ≥ 0`, `ℓ ≥ 0`. -/
private lemma tr_den_ge {g : ℂ} {ℓ : ℝ} (hg : 0 ≤ g.im) (hℓ : 0 ≤ ℓ) :
    ℓ * ‖g‖ ≤ ‖Complex.I + (ℓ : ℂ) * g‖ := by
  have h1 : (ℓ * ‖g‖) ^ 2 ≤ ‖Complex.I + (ℓ : ℂ) * g‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
    have := mul_nonneg hℓ hg; nlinarith
  have := norm_nonneg (Complex.I + (ℓ : ℂ) * g); nlinarith [mul_nonneg hℓ (norm_nonneg g)]

/-- Off the indicator of (41.9), `m_j ≤ ε/ξ`: `κ_c|G_jj| > q > 0` and `κ_c/(qA_*) ≤ ε` give
`ℓ|G_jj| > ξ/ε` with `ℓ = ξA_*`. -/
private lemma tr_m_off {g : ℂ} (hg : 0 ≤ g.im) {ξ Astar κc q ε : ℝ} (hξ : 0 < ξ)
    (hA : 0 < Astar) (hq : 0 < q) (hκ : κc / (q * Astar) ≤ ε) (hoff : q < κc * ‖g‖) :
    ‖(Complex.I + ((ξ * Astar : ℝ) : ℂ) * g)⁻¹‖ ^ 2 ≤ max ε 0 / ξ := by
  have hℓ : 0 ≤ ξ * Astar := (mul_pos hξ hA).le; have hg0 : 0 ≤ ‖g‖ := norm_nonneg g
  have hκ0 : 0 < κc := by
    by_contra h; push Not at h; have := mul_nonpos_of_nonpos_of_nonneg h hg0; linarith
  have hqA : 0 < q * Astar := mul_pos hq hA; have hε : 0 < ε := lt_of_lt_of_le (div_pos hκ0 hqA) hκ
  rw [max_eq_left hε.le]; have hF1 := (tr_F_le hg hℓ).1; have hden := tr_den_ge hg hℓ
  -- `ℓ|g| ε > ξ`
  have hκε : κc ≤ ε * (q * Astar) := by rwa [div_le_iff₀ hqA] at hκ
  have hkey : ξ < ξ * Astar * ‖g‖ * ε := by
    have : q * (ξ * Astar * ε) < κc * ‖g‖ * (ξ * Astar * ε) :=
      mul_lt_mul_of_pos_right hoff (by positivity)
    have h2 : κc * ‖g‖ * (ξ * Astar * ε) ≤ ε * (q * Astar) * ‖g‖ * (ξ * Astar * ε) := by
      have := mul_nonneg (mul_nonneg hg0 (mul_nonneg hℓ hε.le)) le_rfl
      nlinarith [mul_le_mul_of_nonneg_right hκε (mul_nonneg hg0 (mul_nonneg hℓ hε.le))]
    have h3 : 0 < q * Astar * ε := by positivity
    nlinarith
  set x := ε / ξ with hx; have hx0 : 0 < x := div_pos hε hξ
  have hlx : 1 < ξ * Astar * ‖g‖ * x := by
    rw [hx, mul_div_assoc', lt_div_iff₀ hξ]; linarith
  have hlg : 0 < ξ * Astar * ‖g‖ := by
    by_contra h; push Not at h; nlinarith
  have hpos : 0 < ‖Complex.I + ((ξ * Astar : ℝ) : ℂ) * g‖ := by linarith
  set n := ‖(Complex.I + ((ξ * Astar : ℝ) : ℂ) * g)⁻¹‖ with hn; have hn0 : 0 ≤ n := norm_nonneg _
  have hnx : n < x := by
    rw [hn, norm_inv]; rw [inv_lt_comm₀ hpos hx0]
    calc x⁻¹ < ξ * Astar * ‖g‖ := by
          rw [inv_lt_comm₀ hx0 hlg, inv_eq_one_div, div_lt_iff₀ hlg]; linarith
      _ ≤ _ := hden
  by_cases hx1 : 1 ≤ x
  · nlinarith
  · push Not at hx1
    nlinarith


/-- Under (41.9) at a sample with nonnegative strengths:
`𝓗 ≤ Σ_i (|μ_i| + 1{κ_c|G_ii| ≤ q}) d_i + (max(ε, 0)/ξ) d`. -/
private lemma tr_HH_le_F (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {ξ κc q ε : ℝ} (hξ : 0 < ξ)
    (hA : 0 < shiftCut e.M) (hq : 0 < q) (hκ : κc / (q * shiftCut e.M) ≤ ε) (w : e.Sample)
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    transfer_HH e (ξ * shiftCut e.M) w A y ≤
      (∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i) + max ε 0 / ξ * transEnergy (e.state w A y) := by
  have hH := physHam_symm w.1 w.2 (e.closed A) (y ∘ e.lab)
  have ha := trx_absorb_nonneg e hτ0.le hτ1.le hw A
  have hℓ : 0 ≤ ξ * shiftCut e.M := (mul_pos hξ hA).le
  have hk : 0 ≤ max ε 0 / ξ := div_nonneg (le_max_right _ _) hξ.le; unfold transfer_HH markHH
  simp only [tr_rowEn_site]
  rw [transEnergy_eq_sum_siteEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd := trx_site_nonneg (e.state w A y) j; have hμ := norm_nonneg (e.copyMean w A y j)
  rcases (ha j).eq_or_lt with haj | haj
  · have h0 : siteEnergy (e.state w A y) j = 0 := by
      unfold siteEnergy scatW
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [trx_state_eq, tr_S_sub_one, ← haj, Real.sqrt_zero]; simp
    rw [h0]; simp
  · have hG : markG (e.state w A y) (e.absorb w A) j = e.resolvent w A y j j :=
      tr_markG _ e.cc.E haj
    have hm : markM (e.state w A y) (e.absorb w A) (ξ * shiftCut e.M) j ≤
        (if κc * ‖e.resolvent w A y j j‖ ≤ q then 1 else 0) + max ε 0 / ξ := by
      split_ifs with hind
      · have := tr_markM_le hH ha e.cc.E hℓ j
        change markM (e.state w A y) (e.absorb w A) (ξ * shiftCut e.M) j ≤ 1 at this; linarith
      · push Not at hind
        have him := tr_markG_im hH ha e.cc.E j
        change 0 ≤ (markG (e.state w A y) (e.absorb w A) j).im at him; rw [hG] at him
        unfold markM markF; rw [hG, zero_add]; exact tr_m_off him hξ hA hq hκ hind
    calc markM (e.state w A y) (e.absorb w A) (ξ * shiftCut e.M) j * siteEnergy (e.state w A y) j
        ≤ ((if κc * ‖e.resolvent w A y j j‖ ≤ q then 1 else 0) + max ε 0 / ξ) *
            siteEnergy (e.state w A y) j := mul_le_mul_of_nonneg_right hm hd
      _ ≤ _ := by nlinarith

/-- The real-time mean of a state function that is nonnegative everywhere is nonnegative. -/
private lemma tr_mean_nonneg {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hG : ∀ w A y, 0 ≤ G w A y) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ e.mean G s := by
  unfold Experiment.mean clockMix
  exact integral_nonneg fun w => Finset.sum_nonneg fun A _ =>
    mul_nonneg (tr_weight_nonneg hs A) (integral_nonneg fun y => hG w A y)

/-- Monotonicity and linearity of the real-time mean for bounded measurable state functions. -/
private lemma tr_mean_le [IsProbabilityMeasure e.shift]
    {G₁ G₂ G₃ : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm₁ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₁ p.1 A p.2)
    (hm₂ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₂ p.1 A p.2)
    (hm₃ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₃ p.1 A p.2) {B k : ℝ}
    (hb₁ : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G₁ w A y| ≤ B)
    (hb₂ : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G₂ w A y| ≤ B)
    (hb₃ : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G₃ w A y| ≤ B)
    (hle : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, G₁ w A y ≤ G₂ w A y + k * G₃ w A y)
    {s : ℝ} (hs : 0 ≤ s) : e.mean G₁ s ≤ e.mean G₂ s + k * e.mean G₃ s := by
  have := trx_law_finite e
  rw [trx_mean_eq e G₁ hm₁ hb₁, trx_mean_eq e G₂ hm₂ hb₂, trx_mean_eq e G₃ hm₃ hb₃]
  set L := e.law.real Set.univ
  set D₁ := fun A y => ∫ w, G₁ w A y ∂e.law
  set D₂ := fun A y => ∫ w, G₂ w A y ∂e.law
  set D₃ := fun A y => ∫ w, G₃ w A y ∂e.law
  have hD₁m : ∀ A, Measurable (D₁ A) := fun A => trx_meas_y e (hm₁ A)
  have hD₂m : ∀ A, Measurable (D₂ A) := fun A => trx_meas_y e (hm₂ A)
  have hD₃m : ∀ A, Measurable (D₃ A) := fun A => trx_meas_y e (hm₃ A)
  have hD₁b : ∀ A y, |D₁ A y| ≤ B * L := fun A y => trx_abs_int e (fun w hw y => hb₁ w hw A y) y
  have hD₂b : ∀ A y, |D₂ A y| ≤ B * L := fun A y => trx_abs_int e (fun w hw y => hb₂ w hw A y) y
  have hD₃b : ∀ A y, |D₃ A y| ≤ B * L := fun A y => trx_abs_int e (fun w hw y => hb₃ w hw A y) y
  have hBL : 0 ≤ B * L := le_trans (abs_nonneg _) (hD₁b ∅ 0)
  have hle' : ∀ A y, D₁ A y ≤ D₂ A y + k * D₃ A y := by
    intro A y
    have i₂ := trx_int_w e (hm₂ A) (fun w hw y => hb₂ w hw A y) y
    have i₃ := trx_int_w e (hm₃ A) (fun w hw y => hb₃ w hw A y) y
    have i₁ := trx_int_w e (hm₁ A) (fun w hw y => hb₁ w hw A y) y
    simp only [D₁, D₂, D₃]; rw [← integral_const_mul, ← integral_add i₂ (i₃.const_mul k)]
    refine integral_mono_ae i₁ (i₂.add (i₃.const_mul k)) ?_
    filter_upwards [trx_law_good e] with w hw; exact hle w hw A y
  have hsum_m : ∀ A, Measurable fun y => D₂ A y + k * D₃ A y := fun A =>
    (hD₂m A).add (measurable_const.mul (hD₃m A))
  have hsum_b : ∀ A y, |D₂ A y + k * D₃ A y| ≤ B * L + |k| * (B * L) := by
    intro A y
    calc |D₂ A y + k * D₃ A y| ≤ |D₂ A y| + |k * D₃ A y| := abs_add_le _ _
      _ = |D₂ A y| + |k| * |D₃ A y| := by rw [abs_mul]
      _ ≤ B * L + |k| * (B * L) := by
          gcongr
          · exact hD₂b A y
          · exact hD₃b A y
  have hD₁b' : ∀ A y, |D₁ A y| ≤ B * L + |k| * (B * L) := fun A y =>
    (hD₁b A y).trans (by have := mul_nonneg (abs_nonneg k) hBL; linarith)
  have hmono := trx_clockMix_mono e hsum_m hD₁m hsum_b hD₁b' hle' hs
  refine hmono.trans (le_of_eq ?_)
  have hν : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => inferInstance
  unfold clockMix; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have j₂ : Integrable (D₂ A) (stateLaw (fun _ => e.shift) A) :=
    Integrable.of_bound (hD₂m A).aestronglyMeasurable (B * L) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hD₂b A y)
  have j₃ : Integrable (D₃ A) (stateLaw (fun _ => e.shift) A) :=
    Integrable.of_bound (hD₃m A).aestronglyMeasurable (B * L) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hD₃b A y)
  rw [integral_add j₂ (j₃.const_mul k), integral_const_mul]; ring


/-- `𝓗 ≥ 0` at every state of the experiment. -/
private lemma tr_HH_nonneg (ℓ : ℝ) (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transfer_HH e ℓ w A y :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The integrated form of (41.11) on the experiment under (41.9) at accuracy `ε`:
`c ∫_I 𝓡 ≤ (1 + 1/ξ) max(1, C) ε (f(s₁) + ∫_I d)`, with `ε (f(s₁) + ∫_I d) ≥ 0`. -/
private lemma tr_integrated {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (heχ : e.χ = χ)
    {cda Cda cml Kl c₀ : ℝ} (hCda : 0 ≤ Cda) (hKl : 0 ≤ Kl)
    (hdel : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cda → ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
      ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
        Cda * min 1 (1 / (A * ‖G‖)))
    (hlip : ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ cml →
      ∀ (G G' : ℂ) (v : ℝ), 32 * b * ‖G‖ ^ 2 ≤ G.im → 32 * b * ‖G'‖ ^ 2 ≤ G'.im → 0 ≤ v →
        v ≤ 1 / 4 → ‖G' - G‖ ≤ v * G.im →
        ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G') -
          closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
          Kl * v * min 1 (1 / (A * ‖G‖)))
    (h1 : c₀ ≤ cda) (h2 : c₀ ≤ cml) (h3 : c₀ ≤ 1 / 4)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hξB : ξ * max 1 (8 * Cda) ≤ 1)
    (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hA : 0 < shiftCut e.M)
    (hrat : copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀)
    (hsmall : ∀ i, ∀ A : Finset (Fin e.m), copyP e.τ (e.closed A) i ≤ 1 / 32)
    {κc q ε T : ℝ} (hq : 0 < q) (hinc : IncidentHyp e κc q ε T)
    {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (h01 : s₀ ≤ s₁) (h1T : s₁ ≤ T) :
    (4 / 9 * (31 / 32) ^ 2 / 4) * ∫ s in s₀..s₁, e.mean (transfer_RR e (ξ * shiftCut e.M)) s ≤
      (1 + 1 / ξ) * max 1 (2 + (8 * (2 * Cda) + 4 + 26 * (2 * Cda) ^ 2 +
        8 * (12 * Cda + Kl) ^ 2) + 13 / 8 * (4 / 9 * (31 / 32) ^ 2)) *
        (ε * (e.mean (fun w A y => transEnergy (e.state w A y)) s₁ +
          ∫ s in s₀..s₁, e.mean (fun w A y => transEnergy (e.state w A y)) s)) ∧
    0 ≤ ε * (e.mean (fun w A y => transEnergy (e.state w A y)) s₁ +
          ∫ s in s₀..s₁, e.mean (fun w A y => transEnergy (e.state w A y)) s) := by
  have hlaw := trx_law_finite e; have hσ : 0 < markProb e.M := Real.exp_pos _
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hprob : IsProbabilityMeasure e.shift := by
    rw [Experiment.shift, heχ]; exact trA_prob hχ hβ (div_pos hA hσ) (hrat.trans h3)
  set ℓ := ξ * shiftCut e.M with hℓdef; have hℓ : 0 ≤ ℓ := (mul_pos hξ0 hA).le
  set c : ℝ := 4 / 9 * (31 / 32) ^ 2 / 4 with hc
  set C₀ : ℝ := 2 + (8 * (2 * Cda) + 4 + 26 * (2 * Cda) ^ 2 + 8 * (12 * Cda + Kl) ^ 2) +
    13 / 8 * (4 / 9 * (31 / 32) ^ 2) with hC₀
  have hC₀ : 0 ≤ C₀ := by positivity
  set ν : Fin e.m → Measure ℝ := fun _ => e.shift
  set Dw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    transEnergy (e.state w A y) with hDw
  set Fw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
      siteEnergy (e.state w A y) i with hFw
  set B₁ := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)
  set B₂ := (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
    (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by have := mul_pos hβ hτ0; positivity
  -- measurability and bounds
  have hHm := fun A => tr_HH_meas e ℓ A
  have hRm := fun A => tr_RR_meas e ℓ A
  have hDm := fun A => trx_trans_meas e A
  have hFm := fun A => trx_F_meas e A κc q
  have hHb := tr_HH_bd e hτ0 hτ1 hℓ; have hRb := tr_RR_bd e hτ0 hτ1 hℓ
  have hDb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Dw w A y| ≤ B₁ := by
    intro w hw A y; obtain ⟨k0, k1⟩ := trx_trans_le e hτ0.le hτ1.le hw A y
    exact abs_le.2 ⟨by linarith, k1⟩
  have hF0 : ∀ w A y, 0 ≤ Fw w A y := fun w A y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (add_nonneg (norm_nonneg _) (by split_ifs <;> norm_num)) (trx_site_nonneg _ i)
  have hFb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Fw w A y| ≤ B₂ := by
    intro w hw A y; rw [abs_of_nonneg (hF0 w A y)]; exact trx_F_le e hncp hτ0 hτ1 hw A y κc q
  -- sample averages
  set DH : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun A y => ∫ w, transfer_HH e ℓ w A y ∂e.law
  set DR : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun A y => ∫ w, transfer_RR e ℓ w A y ∂e.law
  set DD : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun A y => ∫ w, Dw w A y ∂e.law
  have hmH : ∀ s, e.mean (transfer_HH e ℓ) s = clockMix ν DH s := fun s =>
    trx_mean_eq e (transfer_HH e ℓ) hHm hHb s
  have hmR : ∀ s, e.mean (transfer_RR e ℓ) s = clockMix ν DR s := fun s =>
    trx_mean_eq e (transfer_RR e ℓ) hRm hRb s
  have hmD : ∀ s, e.mean Dw s = clockMix ν DD s := fun s => trx_mean_eq e Dw hDm hDb s
  -- the time integral of the generator inequality
  have hftc := tr_ftc ν (D := DH) (R := DR) (B := B₁ * e.law.real Set.univ)
    (fun A => trx_meas_y e (hHm A)) (fun A y => trx_abs_int e (fun w hw y => hHb w hw A y) y)
    (fun A => trx_meas_y e (hRm A)) (fun A y => trx_abs_int e (fun w hw y => hRb w hw A y) y)
    (c := c) (C := C₀)
    (fun A y => tr_gen_int e hχ heχ hCda hKl hdel hlip h1 h2 h3 hξ0.le hξ1 hξB hncp hτ0 hτ1 hA
      hrat hsmall A y) hs₀ h01
  -- (41.9) bounds `𝖤𝓗 ≤ (1 + 1/ξ) ε f`
  have hstep : ∀ s ∈ Set.Icc 0 T, e.mean (transfer_HH e ℓ) s ≤ (1 + 1 / ξ) * (ε * e.mean Dw s) ∧
      0 ≤ ε * e.mean Dw s := by
    intro s hs; have hF := hinc.2 s hs; have hFn : 0 ≤ e.mean Fw s := tr_mean_nonneg e hF0 hs.1
    have hfn : 0 ≤ e.mean Dw s := tr_mean_nonneg e (fun w A y =>
      Finset.sum_nonneg fun i _ => trx_site_nonneg _ i) hs.1
    have hle := tr_mean_le e (G₁ := transfer_HH e ℓ) (G₂ := Fw) (G₃ := Dw) hHm hFm hDm
      (B := B₁ + B₂) (k := max ε 0 / ξ)
      (fun w hw A y => (hHb w hw A y).trans (by linarith))
      (fun w hw A y => (hFb w hw A y).trans (by linarith))
      (fun w hw A y => (hDb w hw A y).trans (by linarith))
      (fun w hw A y => tr_HH_le_F e hτ0 hτ1 hξ0 hA hq hinc.1 w hw A y) hs.1
    have hεf : 0 ≤ ε * e.mean Dw s := hFn.trans hF; refine ⟨?_, hεf⟩
    rcases le_or_gt 0 ε with hε | hε
    · rw [max_eq_left hε] at hle
      calc e.mean (transfer_HH e ℓ) s ≤ ε * e.mean Dw s + ε / ξ * e.mean Dw s := by linarith
        _ = (1 + 1 / ξ) * (ε * e.mean Dw s) := by field_simp
    · rw [max_eq_right hε.le, zero_div, zero_mul, add_zero] at hle
      have h0 : ε * e.mean Dw s = 0 :=
        le_antisymm (by nlinarith) hεf
      rw [h0, mul_zero]; linarith
  -- combine
  have hcont : ∀ G, Continuous (clockMix ν G) := fun G => tr_clockMix_cont ν G
  have hH0 : 0 ≤ clockMix ν DH s₀ := by
    rw [← hmH]; exact tr_mean_nonneg e (tr_HH_nonneg e ℓ) hs₀
  have hH1 : clockMix ν DH s₁ ≤ (1 + 1 / ξ) * (ε * clockMix ν DD s₁) := by
    rw [← hmH, ← hmD]; exact (hstep s₁ ⟨hs₀.trans h01, h1T⟩).1
  have hint : ∫ s in s₀..s₁, clockMix ν DH s ≤
      ∫ s in s₀..s₁, (1 + 1 / ξ) * (ε * clockMix ν DD s) := by
    refine intervalIntegral.integral_mono_on h01 ((hcont DH).intervalIntegrable _ _)
      ((((hcont DD).const_mul ε).const_mul _).intervalIntegrable _ _) fun s hs => ?_
    rw [← hmH, ← hmD]; exact (hstep s ⟨hs₀.trans hs.1, hs.2.trans h1T⟩).1
  have hpos_int : 0 ≤ ∫ s in s₀..s₁, ε * clockMix ν DD s :=
    intervalIntegral.integral_nonneg h01 fun s hs => by
      rw [← hmD]; exact (hstep s ⟨hs₀.trans hs.1, hs.2.trans h1T⟩).2
  have hpos1 : 0 ≤ ε * clockMix ν DD s₁ := by
    rw [← hmD]; exact (hstep s₁ ⟨hs₀.trans h01, h1T⟩).2
  rw [intervalIntegral.integral_const_mul] at hint
  have hεint : ε * ∫ s in s₀..s₁, clockMix ν DD s = ∫ s in s₀..s₁, ε * clockMix ν DD s :=
    (intervalIntegral.integral_const_mul _ _).symm
  have hK : 0 ≤ 1 + 1 / ξ := by positivity
  have hRR : (fun s => e.mean (transfer_RR e ℓ) s) = clockMix ν DR := funext hmR
  have hDD : (fun s => e.mean Dw s) = clockMix ν DD := funext hmD
  change c * ∫ s in s₀..s₁, e.mean (transfer_RR e ℓ) s ≤ (1 + 1 / ξ) * max 1 C₀ *
      (ε * (e.mean Dw s₁ + ∫ s in s₀..s₁, e.mean Dw s)) ∧
    0 ≤ ε * (e.mean Dw s₁ + ∫ s in s₀..s₁, e.mean Dw s)
  rw [hRR, hDD, hmD s₁, mul_add, hεint]
  refine ⟨?_, by linarith⟩
  have hm1 : 1 ≤ max 1 C₀ := le_max_left _ _; have hm2 : C₀ ≤ max 1 C₀ := le_max_right _ _
  have k1 : (1 + 1 / ξ) * (ε * clockMix ν DD s₁) ≤
      (1 + 1 / ξ) * max 1 C₀ * (ε * clockMix ν DD s₁) := by
    have := mul_le_mul_of_nonneg_left hm1 (mul_nonneg hK hpos1); nlinarith
  have k2 : C₀ * ((1 + 1 / ξ) * ∫ s in s₀..s₁, ε * clockMix ν DD s) ≤
      (1 + 1 / ξ) * max 1 C₀ * ∫ s in s₀..s₁, ε * clockMix ν DD s := by
    have := mul_le_mul_of_nonneg_right hm2 (mul_nonneg hK hpos_int); nlinarith
  have k3 : C₀ * ∫ s in s₀..s₁, clockMix ν DH s ≤
      C₀ * ((1 + 1 / ξ) * ∫ s in s₀..s₁, ε * clockMix ν DD s) :=
    mul_le_mul_of_nonneg_left hint hC₀
  have e1 : intervalIntegral (clockMix ν DR) s₀ s₁ volume =
      ∫ s in s₀..s₁, clockMix ν DR s := rfl
  rw [e1]
  calc c * ∫ s in s₀..s₁, clockMix ν DR s
      ≤ clockMix ν DH s₁ - clockMix ν DH s₀ + C₀ * ∫ s in s₀..s₁, clockMix ν DH s := hftc
    _ ≤ (1 + 1 / ξ) * (ε * clockMix ν DD s₁) +
        C₀ * ((1 + 1 / ξ) * ∫ s in s₀..s₁, ε * clockMix ν DD s) := by linarith
    _ ≤ (1 + 1 / ξ) * max 1 C₀ * (ε * clockMix ν DD s₁) +
        (1 + 1 / ξ) * max 1 C₀ * ∫ s in s₀..s₁, ε * clockMix ν DD s := add_le_add k1 k2
    _ = _ := by ring

end ExpInt

/-- (41.11): for every `ξ ≤ ξ₀` (`ℓ = ξA_*`), `𝓛𝓗 ≥ c𝓡 − C𝓗` at every admissible
physical state for arbitrary data, and `∫_I 𝓡 ≤ Cε(f(s₁) + ∫_I d)` on the experiment under (41.9)
at accuracy `ε` with threshold `q > 0`, when `A_* > 0` and the shift ratio `β/(A_*/σ) ≤ c₀`
of `PhysAdm` holds (the paper's physical data). -/
theorem weighted_transfer {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] :
    ∃ c₀ ξ₀ : ℝ, 0 < c₀ ∧ 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ (N : ℕ) [NeZero N] (ncp : ℕ) (v σ' : Site N → ℝ) (σ τ E Astar : ℝ)
      (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (X : Site N → F),
      PhysAdm c₀ v σ' σ τ E Astar A →
      physGen (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal)
          (fun A y => markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A)
            (ξ * Astar) X) A y ≥
        c * markRR (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar)
            (copyOmega τ A) X -
          C * markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A)
            (ξ * Astar) X) ∧
    ∀ (e : Experiment), e.χ = χ → 0 < e.ncp → 0 < e.τ → e.τ < 1 →
      0 < shiftCut e.M → copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀ →
      (∀ i, ∀ A : Finset (Fin e.m), copyP e.τ (e.closed A) i ≤ 1 / 32) →
      ∀ κc q ε T : ℝ, 0 < q → IncidentHyp e κc q ε T →
      ∀ s₀ s₁ : ℝ, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T →
      ∫ s in s₀..s₁, e.mean (fun w A y => markRR (e.state w A y) (e.absorb w A)
          (ξ * shiftCut e.M) (copyOmega e.τ (e.closed A)) (siteVec e.N)) s ≤
        C * ε * (e.mean (fun w A y => transEnergy (e.state w A y)) s₁ +
          ∫ s in s₀..s₁, e.mean (fun w A y => transEnergy (e.state w A y)) s) := by
  obtain ⟨cda, Cda, hcda, hCda, hdel⟩ := deleted_arc hχ
  obtain ⟨cml, Kl, hcml, hKl, hlip⟩ := trA_mu_lip hχ
  have h1 : min (min cda cml) (1 / 4) ≤ cda := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min cda cml) (1 / 4) ≤ cml := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min cda cml) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hB : 0 < max 1 (8 * Cda) := lt_max_of_lt_left one_pos
  refine ⟨min (min cda cml) (1 / 4), min 1 (1 / max 1 (8 * Cda)),
    lt_min (lt_min hcda hcml) (by norm_num), lt_min one_pos (by positivity), ?_⟩
  intro ξ hξ hξξ; have hξ1 : ξ ≤ 1 := hξξ.trans (min_le_left _ _)
  have hξB : ξ * max 1 (8 * Cda) ≤ 1 := by
    have := hξξ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hB] at this
  set c : ℝ := 4 / 9 * (31 / 32) ^ 2 / 4 with hc
  set C₀ : ℝ := 2 + (8 * (2 * Cda) + 4 + 26 * (2 * Cda) ^ 2 + 8 * (12 * Cda + Kl) ^ 2) +
    13 / 8 * (4 / 9 * (31 / 32) ^ 2) with hC₀
  have hc0 : 0 < c := by positivity
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨c, max C₀ ((1 + 1 / ξ) * max 1 C₀ / c), hc0, lt_max_of_lt_left hC₀0, ?_, ?_⟩
  · intro N _ ncp v σ' σ τ E Astar A y X hP
    have h := tr_pointwise (y := y) hχ hCda.le hKl.le hdel hlip hξ.le hξ1 hξB X hP h1 h2 h3
    rw [← hC₀, ← hc] at h
    have hH0 : 0 ≤ markHH (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A)
        (ξ * Astar) X :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hm := mul_le_mul_of_nonneg_right (le_max_left C₀ ((1 + 1 / ξ) * max 1 C₀ / c)) hH0
    change _ ≤ _; linarith
  · intro e heχ hncp hτ0 hτ1 hA hrat hsmall κc q ε T hq hinc s₀ s₁ hs₀ h01 h1T
    obtain ⟨hI, hpos⟩ := tr_integrated e hχ heχ hCda.le hKl.le hdel hlip h1 h2 h3 hξ hξ1 hξB hncp
      hτ0 hτ1 hA hrat hsmall hq hinc hs₀ h01 h1T
    set X := ε * (e.mean (fun w A y => transEnergy (e.state w A y)) s₁ +
          ∫ s in s₀..s₁, e.mean (fun w A y => transEnergy (e.state w A y)) s)
    have hR : ∫ s in s₀..s₁, e.mean (fun w A y => markRR (e.state w A y) (e.absorb w A)
        (ξ * shiftCut e.M) (copyOmega e.τ (e.closed A)) (siteVec e.N)) s ≤
        (1 + 1 / ξ) * max 1 C₀ / c * X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0, mul_comm]; exact hI
    have hm := mul_le_mul_of_nonneg_right (le_max_right C₀ ((1 + 1 / ξ) * max 1 C₀ / c)) hpos
    calc _ ≤ (1 + 1 / ξ) * max 1 C₀ / c * X := hR
      _ ≤ max C₀ ((1 + 1 / ξ) * max 1 C₀ / c) * X := hm
      _ = _ := by rw [mul_assoc]


end Anderson2D.Variation
