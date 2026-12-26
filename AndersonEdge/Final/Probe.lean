module

public import AndersonEdge.Period.Test
public import AndersonEdge.Mesh.Cells
public import AndersonEdge.Removal.TileInputs
public import AndersonEdge.Removal.Masked

/-!
# Two weak probes and the entry between them

§65.4 [ss:last-scale:4]: with probes of one strength `γ` at two sites the scattering matrix has the
entry `2iγ g₁₂/δ`, where `g` is the inverse of `H - E` on the two sites and
`δ = 1 - iγ tr g - γ² det g`. The inverse of the matrix `K` of a mesh is `-a² (H - E)⁻¹`.
-/

@[expose] public section

open Anderson2D.Transmission Anderson2D.Sampling

noncomputable section

namespace AndersonEdge

/-- `H - E` at the mesh `a` and the shifted energy `u` has the inverse `(H - E)⁻¹` with
`E = 4 + a² (c_a - u)`, §65.4 [ss:last-scale:4]. -/
def meshGreen {L : ℕ} [NeZero L] (a u : ℝ) (V : Site L → ℝ) : Matrix (Site L) (Site L) ℂ :=
  scatResolvent (torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹) 0 (meshEnergy a u) 0

/-- The matrix of the torus with a real potential is symmetric. -/
theorem torusHam_transpose {L : ℕ} [NeZero L] (v : Site L → ℝ) :
    (torusHam L v).transpose = torusHam L v := by
  simpa [physHam] using
    Anderson2D.Variation.physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)

/-- The blocks of `D⁻¹` are measurable functions of the field. -/
theorem measurable_meshBlock {L : ℕ} [NeZero L] (a u : ℝ) (X Y : Finset (Site L)) :
    Measurable fun V : Site L → ℝ => hsOn (meshK a u V)⁻¹ X Y := by
  have h1 : ∀ x y, Measurable fun V : Site L → ℝ => meshK a u V x y := by
    intro x y
    unfold meshK
    by_cases h : x = y
    · subst h
      simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.diagonal_apply_eq]
      fun_prop
    · simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ h]
      fun_prop
  have h2 := matrix_inv_measurable h1
  exact (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (h2 x y).norm.pow_const 2).sqrt

private theorem prb_energy {a : ℝ} (u : ℝ) :
    shiftedEdge a - a ^ 2 * u = meshEnergy a u := by
  unfold shiftedEdge edgeShift invDisorder meshEnergy
  rw [Real.log_inv, Real.log_pow, one_div a, Real.log_inv]
  have := Real.pi_ne_zero
  field_simp
  push_cast
  ring

private theorem prb_field {a : ℝ} (ha : 0 < a) (v : ℝ) :
    v / Real.sqrt (a ^ 2)⁻¹ = a * v := by
  rw [Real.sqrt_inv, Real.sqrt_sq ha.le, div_inv_eq_mul, mul_comm]

private theorem prb_hop {L : ℕ} [NeZero L] (x y : Site L) :
    ((((Anderson2D.hopping L).map Complex.re) x y : ℝ) : ℂ) = hopping L x y := by
  simp only [Matrix.map_apply, Anderson2D.hopping, hopping, Matrix.of_apply]
  split_ifs <;> simp

private theorem prb_meshK_eq_scatArg {L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (u : ℝ)
    (V : Site L → ℝ) :
    meshK a u V = (-((a ^ 2)⁻¹ : ℝ) : ℂ) •
      scatArg (torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹) 0 (meshEnergy a u) 0 := by
  ext x y
  simp only [meshK, prb_energy, torusK, torusH, scatArg, torusHam, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, prb_field ha, smul_eq_mul]
  have h := prb_hop x y
  simp only [Matrix.map_apply] at h
  rw [← h]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Pi.zero_apply]
    push_cast
    ring
  · simp only [Matrix.one_apply_ne hxy, Matrix.diagonal_apply_ne _ hxy]
    push_cast
    ring

/-- `D⁻¹ = -a² (H - E)⁻¹` for `D = a⁻² (E - H)`, §65.4 [ss:last-scale:4]. -/
theorem meshK_inv {L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (u : ℝ) (V : Site L → ℝ) :
    (meshK a u V)⁻¹ = (-(a ^ 2 : ℝ) : ℂ) • meshGreen a u V := by
  rw [prb_meshK_eq_scatArg ha, meshGreen, scatResolvent_eq]
  set A := scatArg (torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹) 0 (meshEnergy a u) 0
  have hc : (-(a ^ 2 : ℝ) : ℂ) * (-((a ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [neg_mul_neg]; norm_cast; exact mul_inv_cancel₀ (pow_pos ha 2).ne'
  by_cases hu : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul, Matrix.nonsing_inv_mul _ hu]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, smul_zero, Matrix.nonsing_inv_apply_not_isUnit]
    rw [Matrix.det_smul]
    exact fun h => hu (isUnit_of_mul_isUnit_right h)

/-- `H - E` is invertible exactly when `D` is, §65.4 [ss:last-scale:4]. -/
theorem meshK_isUnit_iff {L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (u : ℝ) (V : Site L → ℝ) :
    IsUnit (meshK a u V).det ↔
      IsUnit (scatArg (torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹) 0 (meshEnergy a u)
        0).det := by
  rw [prb_meshK_eq_scatArg ha, Matrix.det_smul]
  have h0 : (-((a ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero]; exact_mod_cast (inv_pos.2 (pow_pos ha 2)).ne'
  exact ⟨isUnit_of_mul_isUnit_right, fun h => (isUnit_iff_ne_zero.2 (pow_ne_zero _ h0)).mul h⟩

private theorem prb_split {L : ℕ} [NeZero L] (H : Matrix (Site L) (Site L) ℝ) (E : ℝ)
    (b : Site L → ℝ) :
    scatArg H 0 E 0 = scatArg H b E 0 +
      Complex.I • Matrix.diagonal (fun x => ((b x : ℝ) : ℂ)) := by
  have h : Matrix.diagonal (fun x => (((0 : Site L → ℝ) x : ℝ) : ℂ)) = 0 := by
    ext x y; by_cases h : x = y
    · subst h; simp
    · simp [h]
  simp only [scatArg, h, smul_zero, sub_zero]
  abel

private theorem prb_ker {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ}
    (hH : H.transpose = H) {b : Site L → ℝ} (hb : ∀ z, 0 ≤ b z) (E : ℝ) {w : Site L → ℂ}
    (hw : (scatArg H b E 0).mulVec w = 0) {z : Site L} (hz : 0 < b z) : w z = 0 := by
  have hherm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Matrix.transpose_apply H x y, hH]
  have h1 := hherm.im_star_dotProduct_mulVec_self w
  have hs : star w ⬝ᵥ w = ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  have ht : star w ⬝ᵥ (Matrix.diagonal (fun x => ((b x : ℝ) : ℂ))).mulVec w =
      ((∑ x, b x * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  have h0 : star w ⬝ᵥ (scatArg H b E 0).mulVec w = 0 := by rw [hw, dotProduct_zero]
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at h0
  rw [hs, ht] at h0
  have h2 := congrArg Complex.im h0
  replace h1 : (star w ⬝ᵥ (H.map (fun t => (t : ℂ))).mulVec w).im = 0 := h1
  simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, h1] at h2
  have h3 : ∑ x, b x * ‖w x‖ ^ 2 = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    fun x _ => mul_nonneg (hb x) (sq_nonneg ‖w x‖)).1 h3 z (Finset.mem_univ z)
  simpa [hz.ne'] using h4

private theorem prb_nonneg {L : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (F : Finset (Site L)) (z : Site L) :
    0 ≤ probeStr γ F z := by
  unfold probeStr; split_ifs; exacts [hγ, le_rfl]

/-- Probes of nonnegative strength at two sites keep the matrix invertible,
§65.4 [ss:last-scale:4]. -/
theorem probe_isUnit {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ} (hH : H.transpose = H)
    (E : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x y : Site L) (hu : IsUnit (scatArg H 0 E 0).det) :
    IsUnit (scatArg H (probeStr γ {x, y}) E 0).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hk : (Matrix.diagonal (fun z => ((probeStr γ {x, y} z : ℝ) : ℂ))).mulVec w = 0 := by
    funext z
    rw [Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases (prb_nonneg hγ {x, y} z).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [prb_ker hH (prb_nonneg hγ _) E hw h, mul_zero]
  have h1 : (scatArg H 0 E 0).mulVec w = 0 := by
    rw [prb_split H E (probeStr γ {x, y}), Matrix.add_mulVec, hw, Matrix.smul_mulVec, hk, smul_zero,
      add_zero]
  exact hw0 (Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.1 hu) h1)

/-- `g₁₂ = S₁₂ δ/(2iγ)` with `|δ| ≤ (1 + 2γB)²` when the four entries of `g` are at most `B`,
§65.4 [ss:last-scale:4]. -/
theorem entry_of_probe {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ} (hH : H.transpose = H)
    (E : ℝ) {γ B : ℝ} (hγ : 0 < γ) {x y : Site L} (hxy : x ≠ y)
    (hu : IsUnit (scatArg H 0 E 0).det)
    (hB : ∀ i ∈ ({x, y} : Finset (Site L)), ∀ j ∈ ({x, y} : Finset (Site L)),
      ‖scatResolvent H 0 E 0 i j‖ ≤ B) :
    ‖scatResolvent H 0 E 0 x y‖ ≤
      (1 + 2 * γ * B) ^ 2 / (2 * γ) * ‖scatMatrix H (probeStr γ {x, y}) E 0 x y‖ := by
  have hu' := probe_isUnit hH E hγ.le x y hu
  set b := probeStr γ {x, y} with hb
  have hbx : b x = γ := by simp [hb, probeStr]
  have hby : b y = γ := by simp [hb, probeStr]
  set D : Matrix (Site L) (Site L) ℂ := Matrix.diagonal fun z => ((b z : ℝ) : ℂ) with hD
  set G := scatResolvent H 0 E 0 with hG
  set G' := scatResolvent H b E 0 with hG'
  have hA := prb_split H E b
  have h1 : G * scatArg H 0 E 0 = 1 := by
    rw [hG, scatResolvent_eq]; exact Matrix.nonsing_inv_mul _ hu
  have h2 : scatArg H b E 0 * G' = 1 := by
    rw [hG', scatResolvent_eq]; exact Matrix.mul_nonsing_inv _ hu'
  have h3 : G' = G + Complex.I • (G * D * G') :=
    calc G' = (G * scatArg H 0 E 0) * G' := by rw [h1, Matrix.one_mul]
      _ = G * (scatArg H b E 0 * G') + Complex.I • (G * D * G') := by
        rw [hA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc G
          (scatArg H b E 0)]
      _ = _ := by rw [h2, Matrix.mul_one]
  have h4 : ∀ s, G' s y = G s y + Complex.I * (γ * (G s x * G' x y + G s y * G' y y)) := by
    intro s
    have h5 : (G * D * G') s y = γ * (G s x * G' x y + G s y * G' y y) := by
      rw [Matrix.mul_apply]
      simp only [hD, Matrix.mul_diagonal]
      rw [← Finset.sum_subset (Finset.subset_univ {x, y}), Finset.sum_pair hxy, hbx, hby]
      · ring
      · intro z _ hz
        have : b z = 0 := by simp only [hb, probeStr, hz, ite_false]
        rw [this]; simp
    conv_lhs => rw [h3]
    rw [Matrix.add_apply, Matrix.smul_apply, h5, smul_eq_mul]
  set δ : ℂ := (1 - Complex.I * γ * G x x) * (1 - Complex.I * γ * G y y) + γ ^ 2 * G x y * G y x
    with hδ
  have h6 : G x y = δ * G' x y := by
    have e1 := h4 x
    have e2 := h4 y
    have hI := Complex.I_sq
    rw [hδ]
    linear_combination (-(1 - Complex.I * γ * G y y)) * e1 - Complex.I * γ * G x y * e2 -
      (G x y * G' x y * γ ^ 2 * G y x) * hI
  have hS : scatMatrix H b E 0 x y = 2 * Complex.I * (γ * G' x y) := by
    have hg : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = γ := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ.le]
    simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply_ne hxy, Matrix.smul_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, zero_add, hbx, hby]
    rw [← hg]; ring
  have hSn : ‖scatMatrix H b E 0 x y‖ = 2 * γ * ‖G' x y‖ := by
    rw [hS]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ.le]
    ring
  have hxx := hB x (by simp) x (by simp)
  have hyy := hB y (by simp) y (by simp)
  have hxy' := hB x (by simp) y (by simp)
  have hyx := hB y (by simp) x (by simp)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hxx
  have hone : ∀ z : ℂ, ‖z‖ ≤ B → ‖1 - Complex.I * γ * z‖ ≤ 1 + γ * B := by
    intro z hz
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hγ.le]
    gcongr
  have hδn : ‖δ‖ ≤ (1 + 2 * γ * B) ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hγ.le]
    have e1 := mul_le_mul (hone _ hxx) (hone _ hyy) (norm_nonneg _) (by positivity)
    have e2 : γ ^ 2 * ‖G x y‖ * ‖G y x‖ ≤ γ ^ 2 * B * B := by gcongr
    have e3 : 0 ≤ γ * B := by positivity
    nlinarith
  rw [h6, norm_mul, hSn]
  calc ‖δ‖ * ‖G' x y‖ ≤ (1 + 2 * γ * B) ^ 2 * ‖G' x y‖ := by gcongr
    _ = _ := by field_simp

/-- The square of the entry through the square root of the measured entry: three halves of the power
come from the point bound `B`, §65.4 [ss:last-scale:4]. -/
theorem entry_sq_of_probe {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ}
    (hH : H.transpose = H) (E : ℝ) {γ B : ℝ} (hγ : 0 < γ) {x y : Site L} (hxy : x ≠ y)
    (hu : IsUnit (scatArg H 0 E 0).det)
    (hB : ∀ i ∈ ({x, y} : Finset (Site L)), ∀ j ∈ ({x, y} : Finset (Site L)),
      ‖scatResolvent H 0 E 0 i j‖ ≤ B) :
    ‖scatResolvent H 0 E 0 x y‖ ^ 2 ≤ B ^ (3 / 2 : ℝ) *
      ((1 + 2 * γ * B) ^ 2 / (2 * γ)) ^ (1 / 2 : ℝ) *
        ‖scatMatrix H (probeStr γ {x, y}) E 0 x y‖ ^ (1 / 2 : ℝ) := by
  have h1 := entry_of_probe hH E hγ hxy hu hB
  have h2 := hB x (by simp) y (by simp)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h2
  set g := ‖scatResolvent H 0 E 0 x y‖ with hg
  have hg0 : 0 ≤ g := norm_nonneg _
  calc g ^ 2 = g ^ (3 / 2 : ℝ) * g ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hg0 (by norm_num) (by norm_num), ← Real.rpow_natCast]
        norm_num
    _ ≤ B ^ (3 / 2 : ℝ) * ((1 + 2 * γ * B) ^ 2 / (2 * γ) *
          ‖scatMatrix H (probeStr γ {x, y}) E 0 x y‖) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← mul_assoc]

end AndersonEdge
