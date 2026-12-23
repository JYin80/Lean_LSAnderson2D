module

public import Anderson2D.Comparison.PassGrowth
public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Sampling.SpecAvg
public import Anderson2D.Comparison.HaarClose

/-!
# Energy across the inner boundary, §46.1.1

The mask comparison (46.3): the expected data energy of the probed scattering matrix with the
cells off a deterministic mask closed is controlled by the fully closed one, up to `γ √M` and
`N^{-10⁴}`; and the inner cut (46.2) under the terminal smallness (41.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

section ProbeInsertion

section Algebra

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem ic_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian is symmetric. -/
private theorem ic_torusHam_transpose (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, ic_hop_transpose, Matrix.diagonal_transpose]

/-- The imaginary part of the quadratic form of `Ĥ − E − iD − iξ` with `Ĥ` real symmetric:
`Im ⟨u, A u⟩ = −Σ_k (a_k + ξ) |u_k|²`. -/
private theorem ic_im_quad {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E ξ : ℝ) (u : Site N → ℂ) :
    (star u ⬝ᵥ (scatArg H a E ξ *ᵥ u)).im = -∑ k, (a k + ξ) * ‖u k‖ ^ 2 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have := congrFun (congrFun hH j) i
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star u ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ u).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm u u)
  have hs : star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star u ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ u) =
      ((∑ x, a x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hs, ht]
  simp only [Complex.sub_im, him', smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `Im G_{ii} = Σ_k (a_k + ξ) |G_{ki}|²` (§37.2.1, `Im G = G*(D + ξ)G`). -/
private theorem ic_im_diag {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E ξ : ℝ) (hU : IsUnit (scatArg H a E ξ).det) (i : Site N) :
    (scatResolvent H a E ξ i i).im = ∑ k, (a k + ξ) * ‖scatResolvent H a E ξ k i‖ ^ 2 := by
  set G := scatResolvent H a E ξ
  have hAG : scatArg H a E ξ * G = 1 := Matrix.mul_nonsing_inv _ hU
  have hcol : scatArg H a E ξ *ᵥ (fun k => G k i) = Pi.single i 1 := by
    funext j
    have := congrFun (congrFun hAG j) i
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.mulVec, dotProduct, this, Pi.single_apply]
  have h := ic_im_quad hH a E ξ (fun k => G k i)
  rw [hcol, dotProduct_single, mul_one, Pi.star_apply, Complex.star_def, Complex.conj_im] at h
  linarith

omit [NeZero N] in
/-- The argument `Ĥ − E − iD − iξ` is symmetric for a real symmetric `Ĥ`. -/
private theorem ic_scatArg_transpose {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    (a : Site N → ℝ) (E ξ : ℝ) : (scatArg H a E ξ)ᵀ = scatArg H a E ξ := by
  simp only [scatArg, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.diagonal_transpose, ← Matrix.transpose_map, hH]

/-- The resolvent `G_ξ` is symmetric. -/
private theorem ic_resolvent_symm {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    (a : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    scatResolvent H a E ξ i j = scatResolvent H a E ξ j i := by
  have : (scatResolvent H a E ξ)ᵀ = scatResolvent H a E ξ := by
    rw [scatResolvent_eq, Matrix.transpose_nonsing_inv, ic_scatArg_transpose hH]
  exact (congrFun (congrFun this j) i)

/-- The entries of `S_ξ = I + 2i U G_ξ U`. -/
private theorem ic_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ξ : ℝ)
    (u v : Site N) :
    scatMatrix H a E ξ u v = (1 : Matrix (Site N) (Site N) ℂ) u v +
      2 * Complex.I * (((Real.sqrt (a u) : ℝ) : ℂ) * scatResolvent H a E ξ u v *
        ((Real.sqrt (a v) : ℝ) : ℂ)) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]

/-- `‖2i (√a z √b)‖² = 4 a b ‖z‖²`. -/
private theorem ic_norm_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ) :
    ‖2 * Complex.I * (((Real.sqrt a : ℝ) : ℂ) * z * ((Real.sqrt b : ℝ) : ℂ))‖ ^ 2 =
      4 * a * b * ‖z‖ ^ 2 := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_I, mul_one, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  norm_num
  ring

/-- The resolvent identity for the absorption change `γ 1_T`:
`G' − G = iγ G' P G`, `P = diag 1_T`, entrywise. -/
private theorem ic_resolvent_diff {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a a' : Site N → ℝ} (T : Finset (Site N)) {γ δ : ℝ} (E : ℝ) (hδ : 0 < δ)
    (ha : ∀ x, 0 ≤ a x) (ha' : ∀ x, 0 ≤ a' x)
    (hdiff : ∀ x, a' x = a x + if x ∈ T then γ else 0) (u v : Site N) :
    scatResolvent H a' E δ u v - scatResolvent H a E δ u v =
      Complex.I * γ * ∑ x ∈ T, scatResolvent H a' E δ u x * scatResolvent H a E δ x v := by
  set P : Matrix (Site N) (Site N) ℂ := Matrix.diagonal fun x => if x ∈ T then (1 : ℂ) else 0
    with hP
  have hA : scatArg H a' E δ = scatArg H a E δ - (Complex.I * γ) • P := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [scatArg, hdiff, hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    · simp [scatArg, hP, hij, Matrix.diagonal_apply_ne]
  have h1 : scatResolvent H a' E δ * scatArg H a' E δ = 1 :=
    Matrix.nonsing_inv_mul _ (scatArg_isUnit hH ha' E hδ)
  have h2 : scatArg H a E δ * scatResolvent H a E δ = 1 :=
    Matrix.mul_nonsing_inv _ (scatArg_isUnit hH ha E hδ)
  have hres : scatResolvent H a' E δ - scatResolvent H a E δ =
      (Complex.I * γ) • (scatResolvent H a' E δ * P * scatResolvent H a E δ) := by
    calc scatResolvent H a' E δ - scatResolvent H a E δ
        = scatResolvent H a' E δ * (scatArg H a E δ * scatResolvent H a E δ) -
          (scatResolvent H a' E δ * scatArg H a' E δ) * scatResolvent H a E δ := by
          rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by
          rw [hA]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
          abel
  have := congrFun (congrFun hres u) v
  rw [Matrix.sub_apply] at this
  rw [this, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mul_apply]
  simp only [hP, Matrix.mul_diagonal, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Unitarity defect: every column of `S_δ` has `Σ_u |S_{ux}|² ≤ 1`
(`S* S = I − 4δ (GU)*(GU)`, §37.2.1). -/
private theorem ic_col_le_one {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : Site N) :
    ∑ u, ‖scatMatrix H a E δ u x‖ ^ 2 ≤ 1 := by
  have h := scatMatrix_star_mul hH ha E δ (scatArg_isUnit hH ha E hδ)
  have hx := congrArg Complex.re (congrFun (congrFun h x) x)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, Complex.star_def, Complex.conj_mul', Complex.sub_re,
    Complex.one_re, Complex.re_sum] at hx
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hx
  have : 0 ≤ 4 * δ * ∑ j, ‖∑ j_1, scatResolvent H a E δ j j_1 * scatChan a j_1 x‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Cauchy–Schwarz over the probe sites: `‖Σ_{x∈T} z_x w_x‖² ≤ (Σ ‖z_x‖²)(Σ ‖w_x‖²)`. -/
private theorem ic_cs {ι : Type*} (T : Finset ι) (z w : ι → ℂ) :
    ‖∑ x ∈ T, z x * w x‖ ^ 2 ≤ (∑ x ∈ T, ‖z x‖ ^ 2) * ∑ x ∈ T, ‖w x‖ ^ 2 := by
  have h1 : ‖∑ x ∈ T, z x * w x‖ ≤ ∑ x ∈ T, ‖z x‖ * ‖w x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _))
  calc ‖∑ x ∈ T, z x * w x‖ ^ 2 ≤ (∑ x ∈ T, ‖z x‖ * ‖w x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq T (fun x => ‖z x‖) (fun x => ‖w x‖)

/-- The pointwise probe estimate (§46.1.1 [step:KC2]): for at most two probe sites `T`,
strengths `a` vanishing on `T` and `a' = a + γ 1_T`, at every regularization `δ > 0`,
`‖S'_δ − S_δ‖²_HS ≤ 2 γ Σ_{x∈T} Im G_xx + 8 γ Σ_{x∈T} Im G'_xx`. -/
private theorem ic_pointwise {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a a' : Site N → ℝ} (T : Finset (Site N)) {γ δ : ℝ} (E : ℝ) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hcard : T.card ≤ 2) (ha : ∀ x, 0 ≤ a x) (hT : ∀ x ∈ T, a x = 0)
    (hdiff : ∀ x, a' x = a x + if x ∈ T then γ else 0) :
    ∑ u, ∑ v, ‖(scatMatrix H a' E δ - scatMatrix H a E δ) u v‖ ^ 2 ≤
      2 * γ * (∑ x ∈ T, (scatResolvent H a E δ x x).im) +
        8 * γ * ∑ x ∈ T, (scatResolvent H a' E δ x x).im := by
  have ha' : ∀ x, 0 ≤ a' x := fun x => by
    rw [hdiff]; split_ifs <;> linarith [ha x]
  have hU := scatArg_isUnit hH ha E hδ
  have hU' := scatArg_isUnit hH ha' E hδ
  have haT' : ∀ x ∈ T, a' x = γ := fun x hx => by rw [hdiff, hT x hx]; simp [hx]
  have haN : ∀ x, x ∉ T → a' x = a x := fun x hx => by rw [hdiff]; simp [hx]
  have hale : ∀ x, a x ≤ a' x := fun x => by
    rw [hdiff]; split_ifs <;> linarith
  set f : Site N → Site N → ℝ := fun u v =>
    ‖(scatMatrix H a' E δ - scatMatrix H a E δ) u v‖ ^ 2 with hf
  have hf0 : ∀ u v, 0 ≤ f u v := fun u v => sq_nonneg _
  have hfsymm : ∀ u v, f u v = f v u := by
    intro u v
    have h1 := congrFun (congrFun (scatMatrix_transpose hH a' E δ) u) v
    have h2 := congrFun (congrFun (scatMatrix_transpose hH a E δ) u) v
    simp only [Matrix.transpose_apply] at h1 h2
    simp only [hf, Matrix.sub_apply, h1, h2]
  have hW : ∀ x, (scatResolvent H a E δ x x).im =
      ∑ k, (a k + δ) * ‖scatResolvent H a E δ k x‖ ^ 2 := fun x => ic_im_diag hH a E δ hU x
  have hW' : ∀ x, (scatResolvent H a' E δ x x).im =
      ∑ k, (a' k + δ) * ‖scatResolvent H a' E δ k x‖ ^ 2 := fun x => ic_im_diag hH a' E δ hU' x
  -- the probe columns
  have hcol : ∀ x ∈ T, ∀ u, (scatMatrix H a' E δ - scatMatrix H a E δ) u x =
      2 * Complex.I * (((Real.sqrt (a' u) : ℝ) : ℂ) * scatResolvent H a' E δ u x *
        ((Real.sqrt γ : ℝ) : ℂ)) := by
    intro x hx u
    rw [Matrix.sub_apply, ic_scat_apply, ic_scat_apply, hT x hx, haT' x hx, Real.sqrt_zero]
    simp
  have hII : ∀ x ∈ T, ∑ u, f u x ≤ 4 * γ * (scatResolvent H a' E δ x x).im := by
    intro x hx
    have h1 : ∀ u, f u x = 4 * γ * (a' u * ‖scatResolvent H a' E δ u x‖ ^ 2) := by
      intro u
      simp only [hf]
      rw [hcol x hx u, ic_norm_sq (ha' u) hγ]
      ring
    simp only [h1]
    rw [← Finset.mul_sum, hW' x]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    nlinarith [sq_nonneg ‖scatResolvent H a' E δ k x‖]
  -- the unitarity bound on the probe columns
  have hcolS : ∀ x ∈ T, 4 * γ * ∑ u, a u * ‖scatResolvent H a' E δ u x‖ ^ 2 ≤ 1 := by
    intro x hx
    refine le_trans ?_ (ic_col_le_one hH ha' E hδ x)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hux : u = x
    · subst hux
      rw [hT u hx]
      simp
    · rw [ic_scat_apply, haT' x hx, Matrix.one_apply_ne hux, zero_add, ic_norm_sq (ha' u) hγ]
      have : 0 ≤ ‖scatResolvent H a' E δ u x‖ ^ 2 := sq_nonneg _
      nlinarith [hale u, mul_nonneg hγ this,
        mul_nonneg (sub_nonneg.2 (hale u)) (mul_nonneg hγ this)]
  -- the rows and columns away from the probes
  have hI : ∀ u v, u ∉ T → v ∉ T → f u v ≤ 4 * γ ^ 2 *
      ((∑ x ∈ T, a u * ‖scatResolvent H a' E δ u x‖ ^ 2) *
        ∑ x ∈ T, a v * ‖scatResolvent H a E δ x v‖ ^ 2) := by
    intro u v hu hv
    have e : (scatMatrix H a' E δ - scatMatrix H a E δ) u v = 2 * Complex.I *
        (((Real.sqrt (a u) : ℝ) : ℂ) * (Complex.I * γ * ∑ x ∈ T, scatResolvent H a' E δ u x *
          scatResolvent H a E δ x v) * ((Real.sqrt (a v) : ℝ) : ℂ)) := by
      rw [Matrix.sub_apply, ic_scat_apply, ic_scat_apply, haN u hu, haN v hv,
        ← ic_resolvent_diff hH T E hδ ha ha' hdiff u v]
      ring
    have hn : ‖Complex.I * (γ : ℂ) * ∑ x ∈ T, scatResolvent H a' E δ u x *
        scatResolvent H a E δ x v‖ ^ 2 = γ ^ 2 * ‖∑ x ∈ T, scatResolvent H a' E δ u x *
          scatResolvent H a E δ x v‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    have hcs := ic_cs T (fun x => scatResolvent H a' E δ u x) (fun x => scatResolvent H a E δ x v)
    simp only [hf]
    rw [e, ic_norm_sq (ha u) (ha v), hn]
    calc 4 * a u * a v * (γ ^ 2 * ‖∑ x ∈ T, scatResolvent H a' E δ u x *
          scatResolvent H a E δ x v‖ ^ 2)
        ≤ 4 * a u * a v * (γ ^ 2 * ((∑ x ∈ T, ‖scatResolvent H a' E δ u x‖ ^ 2) *
          ∑ x ∈ T, ‖scatResolvent H a E δ x v‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg γ)) ?_
          have := ha u
          have := ha v
          positivity
      _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  -- the assembly
  set X : Site N → ℝ := fun u => ∑ x ∈ T, a u * ‖scatResolvent H a' E δ u x‖ ^ 2 with hX
  set Y : Site N → ℝ := fun v => ∑ x ∈ T, a v * ‖scatResolvent H a E δ x v‖ ^ 2 with hY
  have hX0 : ∀ u, 0 ≤ X u := fun u =>
    Finset.sum_nonneg fun x _ => mul_nonneg (ha u) (sq_nonneg _)
  have hY0 : ∀ v, 0 ≤ Y v := fun v =>
    Finset.sum_nonneg fun x _ => mul_nonneg (ha v) (sq_nonneg _)
  have hpt : ∀ u v, f u v ≤ 4 * γ ^ 2 * (X u * Y v) + (if v ∈ T then f u v else 0) +
      (if u ∈ T then f v u else 0) := by
    intro u v
    have h1 : 0 ≤ 4 * γ ^ 2 * (X u * Y v) := by
      have := hX0 u
      have := hY0 v
      positivity
    have h2 : 0 ≤ (if v ∈ T then f u v else 0) := by
      split_ifs
      · exact hf0 u v
      · exact le_rfl
    have h3 : 0 ≤ (if u ∈ T then f v u else 0) := by
      split_ifs
      · exact hf0 v u
      · exact le_rfl
    by_cases hu : u ∈ T
    · simp only [hu, ↓reduceIte] at h3 ⊢
      linarith [hfsymm u v]
    · by_cases hv : v ∈ T
      · simp only [hv, ↓reduceIte] at h2 ⊢
        linarith
      · simp only [hv, hu, ↓reduceIte]
        linarith [hI u v hu hv]
  have hsumI : ∑ u, ∑ v, 4 * γ ^ 2 * (X u * Y v) = 4 * γ ^ 2 * ((∑ u, X u) * ∑ v, Y v) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  have hsumII : ∑ u, ∑ v, (if v ∈ T then f u v else 0) ≤
      4 * γ * ∑ x ∈ T, (scatResolvent H a' E δ x x).im := by
    rw [Finset.mul_sum]
    calc ∑ u, ∑ v, (if v ∈ T then f u v else 0) = ∑ u, ∑ v ∈ T, f u v := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ v ∈ T, ∑ u, f u v := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x hx => hII x hx
  have hsumIII : ∑ u, ∑ v, (if u ∈ T then f v u else 0) ≤
      4 * γ * ∑ x ∈ T, (scatResolvent H a' E δ x x).im := by
    rw [Finset.mul_sum]
    calc ∑ u, ∑ v, (if u ∈ T then f v u else 0) = ∑ v, ∑ u, (if u ∈ T then f v u else 0) :=
          Finset.sum_comm
      _ = ∑ v, ∑ u ∈ T, f v u := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ u ∈ T, ∑ v, f v u := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x hx => hII x hx
  have hX4 : 4 * γ * ∑ u, X u ≤ T.card := by
    calc 4 * γ * ∑ u, X u
        = ∑ x ∈ T, 4 * γ * ∑ u, a u * ‖scatResolvent H a' E δ u x‖ ^ 2 := by
          simp only [hX]
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ x ∈ T, (1 : ℝ) := Finset.sum_le_sum hcolS
      _ = T.card := by simp
  have hY1 : ∑ v, Y v ≤ ∑ x ∈ T, (scatResolvent H a E δ x x).im := by
    simp only [hY]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hW x]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [ic_resolvent_symm hH a E δ x k]
    nlinarith [sq_nonneg ‖scatResolvent H a E δ k x‖]
  have hY0' : 0 ≤ ∑ v, Y v := Finset.sum_nonneg fun v _ => hY0 v
  have hA0 : 0 ≤ ∑ x ∈ T, (scatResolvent H a E δ x x).im :=
    Finset.sum_nonneg fun x _ => by
      rw [hW x]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [ha k]) (sq_nonneg _)
  have hcard' : (T.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have hmain : 4 * γ ^ 2 * ((∑ u, X u) * ∑ v, Y v) ≤
      2 * γ * ∑ x ∈ T, (scatResolvent H a E δ x x).im := by
    have e : 4 * γ ^ 2 * ((∑ u, X u) * ∑ v, Y v) = γ * ((4 * γ * ∑ u, X u) * ∑ v, Y v) := by
      ring
    rw [e]
    calc γ * ((4 * γ * ∑ u, X u) * ∑ v, Y v) ≤ γ * ((T.card : ℝ) * ∑ v, Y v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX4 hY0') hγ
      _ ≤ γ * ((T.card : ℝ) * ∑ x ∈ T, (scatResolvent H a E δ x x).im) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY1 (Nat.cast_nonneg _)) hγ
      _ ≤ γ * (2 * ∑ x ∈ T, (scatResolvent H a E δ x x).im) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard' hA0) hγ
      _ = _ := by ring
  calc ∑ u, ∑ v, f u v
      ≤ ∑ u, ∑ v, (4 * γ ^ 2 * (X u * Y v) + (if v ∈ T then f u v else 0) +
          (if u ∈ T then f v u else 0)) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
    _ = (∑ u, ∑ v, 4 * γ ^ 2 * (X u * Y v)) + (∑ u, ∑ v, (if v ∈ T then f u v else 0)) +
          ∑ u, ∑ v, (if u ∈ T then f v u else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ _ := by
        rw [hsumI]
        linarith

/-- `Im G_{xx} ≥ 0` for nonnegative strengths and `δ > 0`. -/
private theorem ic_im_nonneg {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : Site N) :
    0 ≤ (scatResolvent H a E δ x x).im := by
  rw [ic_im_diag hH a E δ (scatArg_isUnit hH ha E hδ) x]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [ha k]) (sq_nonneg _)

/-- `‖−z₁ + z₂ + z₃‖² ≤ 4‖z₁‖² + 2‖z₂‖² + 4‖z₃‖²`. -/
private theorem ic_three (z₁ z₂ z₃ : ℂ) :
    ‖z₂ - z₁ + z₃‖ ^ 2 ≤ 4 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 + 4 * ‖z₃‖ ^ 2 := by
  have h1 : ‖z₂ - z₁ + z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ :=
    (norm_add_le _ _).trans (by linarith [norm_sub_le z₂ z₁])
  have h0 : 0 ≤ ‖z₂ - z₁ + z₃‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖z₂‖ - ‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₃‖), norm_nonneg z₁,
    norm_nonneg z₂, norm_nonneg z₃]

/-- The Hilbert–Schmidt triangle inequality that passes from `δ > 0` to `δ = 0`:
`‖B − D‖² ≤ 4‖A − B‖² + 2‖A − C‖² + 4‖C − D‖²` for the squared norms of the entries. -/
private theorem ic_hs_three (A B C D : Matrix (Site N) (Site N) ℂ) :
    ∑ u, ∑ v, ‖(B - D) u v‖ ^ 2 ≤ 4 * (∑ u, ∑ v, ‖(A - B) u v‖ ^ 2) +
      2 * (∑ u, ∑ v, ‖(A - C) u v‖ ^ 2) + 4 * ∑ u, ∑ v, ‖(C - D) u v‖ ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have := ic_three ((A - B) u v) ((A - C) u v) ((C - D) u v)
  have e : (B - D) u v = (A - C) u v - (A - B) u v + (C - D) u v := by
    simp only [Matrix.sub_apply]
    ring
  rw [e]
  exact this

/-- An upper bound valid for every `δ > 0` of the form `b + c δ` passes to `b`. -/
private theorem ic_limit {X : ℝ≥0∞} {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ δ : ℝ, 0 < δ → X ≤ ENNReal.ofReal (b + c * δ)) (hb : 0 ≤ b) :
    X ≤ ENNReal.ofReal b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hc1 : 0 < c + 1 := by linarith
  have h1 := h ((ε : ℝ) / (c + 1)) (div_pos hε' hc1)
  refine h1.trans ?_
  rw [ENNReal.ofReal_add hb (mul_nonneg hc (div_pos hε' hc1).le)]
  gcongr
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
  rw [← mul_div_assoc, div_le_iff₀ hc1]
  nlinarith

end Algebra

section Law

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem ic_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem ic_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (ic_meas_det hA).inv.mul (ic_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

variable {N : ℕ} [NeZero N]

/-- The entries of `Ĥ − E − iD − iξ` are measurable in (potential, strength). -/
private theorem ic_scatArg_meas (γ : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      scatArg (torusHam N w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of `G_ξ` are measurable in (potential, strength). -/
private theorem ic_scatResolvent_meas (γ : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      scatResolvent (torusHam N w.1) (w.2 + γ) E ξ i j :=
  ic_meas_inv (ic_scatArg_meas γ E ξ) i j

/-- The entries of `S_ξ` are measurable in (potential, strength). -/
private theorem ic_scatMatrix_meas (γ : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      scatMatrix (torusHam N w.1) (w.2 + γ) E ξ i j := by
  simp only [ic_scat_apply]
  have hs : ∀ k : Site N, Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ) := fun k =>
    Complex.measurable_ofReal.comp
      (((measurable_pi_apply k).comp measurable_snd).add_const _).sqrt
  exact measurable_const.add (measurable_const.mul
    (((hs i).mul (ic_scatResolvent_meas γ E ξ i j)).mul (hs j)))

/-- The squared Hilbert–Schmidt distance of two scattering matrices is measurable. -/
private theorem ic_hs_meas (γ γ' : Site N → ℝ) (E ξ ξ' : ℝ) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      ∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + γ) E ξ -
        scatMatrix (torusHam N w.1) (w.2 + γ') E ξ') u v‖ ^ 2 := by
  refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => ?_
  simp only [Matrix.sub_apply]
  exact ((ic_scatMatrix_meas γ E ξ u v).sub (ic_scatMatrix_meas γ' E ξ' u v)).norm.pow_const 2

/-- Under the exposed law with nonnegative relative strengths and `σ ≥ 0`, almost surely the
strengths are nonnegative and vanish off the candidate sites. -/
private theorem ic_exposed_ae (L Lc P : ℕ) [NeZero L] (c₀ : Site L) (M σ : ℝ) (hσ : 0 ≤ σ)
    (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ] (st : Site L → Measure (ℝ × ℝ))
    (hst : ∀ z, IsProbabilityMeasure (st z)) (hst0 : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ st,
      (∀ z, 0 ≤ w.2 z) ∧ ∀ z, z ∉ candSet L P c₀ → w.2 z = 0 := by
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) |
      (∀ z, 0 ≤ w.2 z) ∧ ∀ z, z ∉ candSet L P c₀ → w.2 z = 0} := by
    have hm : ∀ z : Site L, Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => w.2 z :=
      fun z => (measurable_pi_apply z).comp measurable_snd
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun z => measurableSet_le measurable_const (hm z)
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun z => ?_
      by_cases hz : z ∈ candSet L P c₀
      · simp [hz]
      · simp only [hz, not_false_eq_true, Set.iInter_true]
        exact measurableSet_eq_fun (hm z) measurable_const
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  have : ∀ c, IsProbabilityMeasure (st c) := hst
  have hsf : ∀ c : candSet L P c₀, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw
    infer_instance
  have hcell : ∀ c : candSet L P c₀, ∀ᵐ q ∂cellStateLaw μ (st c), 0 ≤ q.2.1 := by
    intro c
    unfold cellStateLaw
    rw [ae_add_measure_iff]
    refine ⟨(Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
      (ν := st c)).tendsto_ae.eventually (hst0 c), ?_⟩
    exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
      (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).tendsto_ae.eventually
        ((ae_dirac_iff (measurableSet_le (measurable_const (a := (0 : ℝ))) measurable_fst)).2
          le_rfl)
  have hpi : ∀ᵐ ξ ∂Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c),
      ∀ c, 0 ≤ (ξ c).2.1 :=
    ae_all_iff.2 fun c => (Measure.tendsto_eval_ae_ae (μ := fun c : candSet L P c₀ =>
      cellStateLaw μ (st c)) (i := c)).eventually (hcell c)
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun c : candSet L P c₀ =>
    cellStateLaw μ (st c)) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).tendsto_ae.eventually hpi
  filter_upwards [hfst] with w hw
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ candSet L P c₀
    · simp only [exposedMap, hz, dite_true]
      split_ifs
      · exact mul_nonneg hσ (hw ⟨z, hz⟩)
      · exact le_rfl
    · simp [exposedMap, hz]
  · simp [exposedMap, hz]

end Law

/-- Probe insertion (§46.1.1): the expected squared Hilbert–Schmidt change of the scattering
matrix is at most `120 γ √M` at every status pattern, probes off the candidate squares; the
constant `120` does not depend on `D₂`. -/
private theorem ic_probe_insert {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc → ∀ (N : ℕ) [NeZero N], candPeriod M ∣ N →
      ∀ (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ)), (∀ z, IsProbabilityMeasure (st z)) →
      (∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) → ∀ i j : Site N, probeFree (cellSide M) (candPeriod M) c₀ i j →
      ∀ γ E : ℝ, 0 ≤ γ →
        ∫⁻ w, ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0 -
            scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
          ENNReal.ofReal (120 * γ * Real.sqrt M) := by
  obtain ⟨M₀, h⟩ := exposed_average hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨M₀, fun M hM cc hadm N _ hN c₀ st hst hst0 i j hfree γ E hγ => ?_⟩
  have hav := h M hM cc hadm N hN c₀ st hst hst0
  have hσ : 0 ≤ markProb M := (Real.exp_pos _).le
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  have hae : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, (∀ z, 0 ≤ w.2 z) ∧
      ∀ z, z ∉ candSet N (candPeriod M) c₀ → w.2 z = 0 :=
    ic_exposed_ae N (cellSide M) (candPeriod M) c₀ M (markProb M) hσ _ st hst hst0
  -- the probe sites
  set T : Finset (Site N) := {i, j} with hTdef
  have hTc : T.card ≤ 2 := Finset.card_le_two
  have hTfree : ∀ x ∈ T, x ∉ candSet N (candPeriod M) c₀ := by
    intro x hx hxc
    have hf := hfree x hxc
    have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · have := hf.1
      omega
    · rw [Finset.mem_singleton] at hx'
      subst hx'
      have := hf.2
      omega
  have hprobe : ∀ x, probeVec i j γ x = if x ∈ T then γ else 0 := fun x => by
    simp [probeVec, hTdef]
  have hγ0 : ∀ x, 0 ≤ probeVec i j γ x := fun x => by
    rw [hprobe x]
    split_ifs
    · exact hγ
    · exact le_rfl
  have key : ∀ δ : ℝ, 0 < δ →
      ∫⁻ w, ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0 -
          scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
        ENNReal.ofReal (120 * γ * Real.sqrt M + (96 * Real.sqrt M * (N : ℝ) ^ 2) * δ) := by
    intro δ hδ
    set μ := stdExposed χ M D₁ D₂ Db cc N c₀ st with hμ
    have hA0 := hav 0 (fun _ => le_rfl) E δ δ hδ.le hδ
    have hA1 := hav (probeVec i j γ) hγ0 E δ δ hδ.le hδ
    simp only [add_zero] at hA0
    obtain ⟨hA0a, hA0b⟩ := hA0
    obtain ⟨hA1a, hA1b⟩ := hA1
    -- the pointwise bound
    have hpt : ∀ w : (Site N → ℝ) × (Site N → ℝ), ((∀ z, 0 ≤ w.2 z) ∧
        ∀ z, z ∉ candSet N (candPeriod M) c₀ → w.2 z = 0) →
        ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0 -
          scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) ≤
        ENNReal.ofReal 4 * ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1)
            (w.2 + probeVec i j γ) E δ - scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0)
              u v‖ ^ 2) +
        ENNReal.ofReal 4 * ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) w.2 E δ -
            scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) +
        ENNReal.ofReal (4 * γ) * (∑ x ∈ T, ENNReal.ofReal
            (scatResolvent (torusHam N w.1) w.2 E δ x x).im) +
        ENNReal.ofReal (16 * γ) * ∑ x ∈ T, ENNReal.ofReal
            (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im := by
      rintro w ⟨hw0, hwc⟩
      have hT0 : ∀ x ∈ T, w.2 x = 0 := fun x hx => hwc x (hTfree x hx)
      have hdiff : ∀ x, (w.2 + probeVec i j γ) x = w.2 x + if x ∈ T then γ else 0 := fun x => by
        simp [hprobe x]
      have hw0' : ∀ x, 0 ≤ (w.2 + probeVec i j γ) x := fun x => add_nonneg (hw0 x) (hγ0 x)
      have hq := ic_pointwise (ic_torusHam_transpose w.1) T E hγ hδ hTc hw0 hT0 hdiff
      have h3 := ic_hs_three (scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E δ)
        (scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0)
        (scatMatrix (torusHam N w.1) w.2 E δ) (scatMatrix (torusHam N w.1) w.2 E 0)
      have hnn : ∀ (X Y : Matrix (Site N) (Site N) ℂ), 0 ≤ ∑ u, ∑ v, ‖(X - Y) u v‖ ^ 2 :=
        fun X Y => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
      have hAnn : ∀ x ∈ T, 0 ≤ (scatResolvent (torusHam N w.1) w.2 E δ x x).im := fun x _ =>
        ic_im_nonneg (ic_torusHam_transpose w.1) hw0 E hδ x
      have hBnn : ∀ x ∈ T, 0 ≤ (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im :=
        fun x _ => ic_im_nonneg (ic_torusHam_transpose w.1) hw0' E hδ x
      have hA := Finset.sum_nonneg hAnn
      have hB := Finset.sum_nonneg hBnn
      have h4 := hnn (scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E δ)
        (scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0)
      have h5 := hnn (scatMatrix (torusHam N w.1) w.2 E δ) (scatMatrix (torusHam N w.1) w.2 E 0)
      calc _ ≤ ENNReal.ofReal (4 * (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1)
            (w.2 + probeVec i j γ) E δ - scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0)
              u v‖ ^ 2) + 4 * (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) w.2 E δ -
            scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) +
            4 * γ * (∑ x ∈ T, (scatResolvent (torusHam N w.1) w.2 E δ x x).im) +
            16 * γ * ∑ x ∈ T, (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im) :=
            ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_mul (p := 4) (by norm_num),
              ENNReal.ofReal_mul (p := 4 * γ) (by positivity),
              ENNReal.ofReal_mul (p := 16 * γ) (by positivity),
              ENNReal.ofReal_sum_of_nonneg hAnn, ENNReal.ofReal_sum_of_nonneg hBnn]
    -- measurability
    have hmA : ∀ x, Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ENNReal.ofReal
        (scatResolvent (torusHam N w.1) w.2 E δ x x).im := by
      intro x
      have := ic_scatResolvent_meas (0 : Site N → ℝ) E δ x x
      simp only [add_zero] at this
      exact ENNReal.measurable_ofReal.comp (Complex.measurable_im.comp this)
    have hmB : ∀ x, Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ENNReal.ofReal
        (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im := fun x =>
      ENNReal.measurable_ofReal.comp
        (Complex.measurable_im.comp (ic_scatResolvent_meas (probeVec i j γ) E δ x x))
    have hmp : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ENNReal.ofReal
        (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E δ -
          scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0) u v‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp (ic_hs_meas (probeVec i j γ) (probeVec i j γ) E δ 0)
    have hmr : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ENNReal.ofReal
        (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) w.2 E δ -
          scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) := by
      have := ic_hs_meas (0 : Site N → ℝ) 0 E δ 0
      simp only [add_zero] at this
      exact ENNReal.measurable_ofReal.comp this
    have hmSA : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ∑ x ∈ T, ENNReal.ofReal
        (scatResolvent (torusHam N w.1) w.2 E δ x x).im := Finset.measurable_sum _ fun x _ => hmA x
    have hmSB : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ∑ x ∈ T, ENNReal.ofReal
        (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im :=
      Finset.measurable_sum _ fun x _ => hmB x
    -- the integral of the bound
    have hsA : ∑ x ∈ T, ∫⁻ w, ENNReal.ofReal
        (scatResolvent (torusHam N w.1) w.2 E δ x x).im ∂μ ≤ ENNReal.ofReal (6 * Real.sqrt M) := by
      calc _ ≤ ∑ x ∈ T, ENNReal.ofReal (3 * Real.sqrt M) := Finset.sum_le_sum fun x _ => hA0a x
        _ = T.card • ENNReal.ofReal (3 * Real.sqrt M) := by simp
        _ ≤ 2 • ENNReal.ofReal (3 * Real.sqrt M) := nsmul_le_nsmul_left zero_le hTc
        _ = ENNReal.ofReal (6 * Real.sqrt M) := by
            rw [two_nsmul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    have hsB : ∑ x ∈ T, ∫⁻ w, ENNReal.ofReal
        (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im ∂μ ≤
          ENNReal.ofReal (6 * Real.sqrt M) := by
      calc _ ≤ ∑ x ∈ T, ENNReal.ofReal (3 * Real.sqrt M) := Finset.sum_le_sum fun x _ => hA1a x
        _ = T.card • ENNReal.ofReal (3 * Real.sqrt M) := by simp
        _ ≤ 2 • ENNReal.ofReal (3 * Real.sqrt M) := nsmul_le_nsmul_left zero_le hTc
        _ = ENNReal.ofReal (6 * Real.sqrt M) := by
            rw [two_nsmul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    have hm1 := hmp.const_mul (ENNReal.ofReal 4)
    have hm2 := hmr.const_mul (ENNReal.ofReal 4)
    have hm3 := hmSA.const_mul (ENNReal.ofReal (4 * γ))
    have e1 := lintegral_add_left (μ := μ) ((hm1.add hm2).add hm3)
      (fun w => ENNReal.ofReal (16 * γ) * ∑ x ∈ T, ENNReal.ofReal
        (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im)
    have e2 := lintegral_add_left (μ := μ) (hm1.add hm2)
      (fun w => ENNReal.ofReal (4 * γ) * ∑ x ∈ T, ENNReal.ofReal
        (scatResolvent (torusHam N w.1) w.2 E δ x x).im)
    have e3 := lintegral_add_left (μ := μ) hm1
      (fun w => ENNReal.ofReal 4 * ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) w.2 E δ -
            scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2))
    simp only [Pi.add_apply] at e1 e2 e3
    calc ∫⁻ w, ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0 -
            scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) ∂μ
        ≤ ∫⁻ w, (ENNReal.ofReal 4 * ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1)
            (w.2 + probeVec i j γ) E δ - scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0)
              u v‖ ^ 2) +
          ENNReal.ofReal 4 * ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) w.2 E δ -
            scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) +
          ENNReal.ofReal (4 * γ) * (∑ x ∈ T, ENNReal.ofReal
            (scatResolvent (torusHam N w.1) w.2 E δ x x).im) +
          ENNReal.ofReal (16 * γ) * ∑ x ∈ T, ENNReal.ofReal
            (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im) ∂μ :=
          lintegral_mono_ae (hae.mono fun w hw => hpt w hw)
      _ = ENNReal.ofReal 4 * ∫⁻ w, ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1)
            (w.2 + probeVec i j γ) E δ - scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0)
              u v‖ ^ 2) ∂μ +
          ENNReal.ofReal 4 * ∫⁻ w, ENNReal.ofReal (∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) w.2 E δ -
            scatMatrix (torusHam N w.1) w.2 E 0) u v‖ ^ 2) ∂μ +
          ENNReal.ofReal (4 * γ) * (∑ x ∈ T, ∫⁻ w, ENNReal.ofReal
            (scatResolvent (torusHam N w.1) w.2 E δ x x).im ∂μ) +
          ENNReal.ofReal (16 * γ) * ∑ x ∈ T, ∫⁻ w, ENNReal.ofReal
            (scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E δ x x).im ∂μ := by
          rw [e1, e2, e3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ fun x _ => hmA x, lintegral_finsetSum _ fun x _ => hmB x]
      _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (12 * Real.sqrt M * (N : ℝ) ^ 2 * δ) +
          ENNReal.ofReal 4 * ENNReal.ofReal (12 * Real.sqrt M * (N : ℝ) ^ 2 * δ) +
          ENNReal.ofReal (4 * γ) * ENNReal.ofReal (6 * Real.sqrt M) +
          ENNReal.ofReal (16 * γ) * ENNReal.ofReal (6 * Real.sqrt M) := by
          gcongr
      _ = ENNReal.ofReal (120 * γ * Real.sqrt M + (96 * Real.sqrt M * (N : ℝ) ^ 2) * δ) := by
          have e : ∀ a b : ℝ, 0 ≤ a →
              ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) :=
            fun a b ha => (ENNReal.ofReal_mul ha).symm
          have hs := Real.sqrt_nonneg M
          rw [e 4 _ (by norm_num), e (4 * γ) _ (by positivity), e (16 * γ) _ (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  exact ic_limit (by positivity) key (by positivity)

end ProbeInsertion

section ShiftLaws

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem ic_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) :
    0 ≤ χ y ∧ χ y ≤ 1 := by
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

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem ic_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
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

/-- The law `ν_b` of (37.3) [ph:shift] with cutoff `A > 0` is a probability measure. -/
private theorem ic_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact ic_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ic_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

end ShiftLaws

section Placement

/-- The plane points of the cell slots have both coordinates in `[-(10 L + 1), 10 L + 1]`. -/
private theorem ic_slotPlane_bound {Lc : ℕ} (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).1 ∧ (slotPlane Lc s).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).2 ∧ (slotPlane Lc s).2 ≤ 10 * Lc + 1) := by
  have hcell : ∀ x : Plane, x ∈ cellSet Lc →
      (-(10 * (Lc : ℤ) + 1) ≤ x.1 ∧ x.1 ≤ 10 * Lc + 1) ∧
        (-(10 * (Lc : ℤ) + 1) ≤ x.2 ∧ x.2 ≤ 10 * Lc + 1) := by
    intro x hx
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  rcases s with _ | s | q
  · simp only [slotPlane, Prod.fst_zero, Prod.snd_zero]
    constructor <;> constructor <;> omega
  · exact hcell _ (Finset.mem_of_mem_erase s.property)
  · have hq : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    obtain ⟨-, x, hx, hadj⟩ := hq
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [planeAdj] at hadj
    change (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).1 ∧ (layerSite Lc q).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).2 ∧ (layerSite Lc q).2 ≤ 10 * Lc + 1)
    omega

/-- The plane points of distinct cell slots are distinct. -/
private theorem ic_slotPlane_injective {Lc : ℕ} (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have h0 : (0 : Plane) ∈ cellSet Lc := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero]
    omega
  have hlay : ∀ q, slotPlane Lc (some (Sum.inr q)) ∉ cellSet Lc := fun q => by
    have hq : slotPlane Lc (some (Sum.inr q)) ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    exact hq.1
  intro s s' h
  rcases s with _ | s | q <;> rcases s' with _ | s' | q'
  · rfl
  · exact absurd h.symm (Finset.ne_of_mem_erase s'.property)
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (Finset.ne_of_mem_erase s.property)
  · have : s = s' := Subtype.ext h
    rw [this]
  · exact absurd (h ▸ Finset.mem_of_mem_erase s.property) (hlay q')
  · exact absurd (h.symm ▸ h0) (hlay q)
  · exact absurd (h.symm ▸ Finset.mem_of_mem_erase s'.property) (hlay q)
  · have : q = q' := (layerSite_spec Lc hLc).1 h
    rw [this]

/-- The reduction of a torus site modulo a divisor `P` of the side. -/
private theorem ic_castHom_val {L P : ℕ} [NeZero L] (hPL : P ∣ L) (a : ZMod L) :
    ZMod.castHom hPL (ZMod P) a = (a.val : ZMod P) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- A candidate has the same residue modulo `P` as the base candidate in each coordinate. -/
private theorem ic_candSet_residue {L P : ℕ} [NeZero L] (hPL : P ∣ L) {c₀ z : Site L}
    (hz : z ∈ candSet L P c₀) :
    ZMod.castHom hPL (ZMod P) z.1 = ZMod.castHom hPL (ZMod P) c₀.1 ∧
      ZMod.castHom hPL (ZMod P) z.2 = ZMod.castHom hPL (ZMod P) c₀.2 := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, ic_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h1
  · rw [← sub_eq_zero, ← map_sub, ic_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h2

/-- The placement of the cells of the candidates `c₀ + (P ℤ)²` on the torus of side `L` is
injective when `P = 100 L_c` divides `L`. -/
private theorem ic_placement_injective {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) (hPL : P ∣ L) (c₀ : Site L) :
    Function.Injective fun p : candSet L P c₀ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) := by
  rintro ⟨⟨c, hc⟩, s⟩ ⟨⟨c', hc'⟩, s'⟩ h
  simp only [cellEmb] at h
  obtain ⟨hc1, hc2⟩ := ic_candSet_residue hPL hc
  obtain ⟨hc1', hc2'⟩ := ic_candSet_residue hPL hc'
  have hb := ic_slotPlane_bound hLc s
  have hb' := ic_slotPlane_bound hLc s'
  have key : ∀ (a b : ℤ) (u u' : ZMod L), ZMod.castHom hPL (ZMod P) u =
      ZMod.castHom hPL (ZMod P) u' → u + (a : ZMod L) = u' + (b : ZMod L) →
      -(10 * (Lc : ℤ) + 1) ≤ a → a ≤ 10 * Lc + 1 → -(10 * (Lc : ℤ) + 1) ≤ b →
      b ≤ 10 * Lc + 1 → a = b := by
    intro a b u u' hu hab ha1 ha2 hb1 hb2
    have h1 := congrArg (ZMod.castHom hPL (ZMod P)) hab
    simp only [map_add, map_intCast, hu, add_right_inj] at h1
    have h2 : ((P : ℕ) : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).1 h1
    have h3 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by
      rw [abs_lt, hP]; push_cast; constructor <;> omega)
    omega
  have hx1 : (slotPlane Lc s).1 = (slotPlane Lc s').1 := by
    refine key _ _ c.1 c'.1 (hc1.trans hc1'.symm) ?_ hb.1.1 hb.1.2 hb'.1.1 hb'.1.2
    exact congrArg Prod.fst h
  have hx2 : (slotPlane Lc s).2 = (slotPlane Lc s').2 := by
    refine key _ _ c.2 c'.2 (hc2.trans hc2'.symm) ?_ hb.2.1 hb.2.2 hb'.2.1 hb'.2.2
    exact congrArg Prod.snd h
  have hs : slotPlane Lc s = slotPlane Lc s' := Prod.ext hx1 hx2
  rw [hs] at h
  have hcc : c = c' := add_right_cancel h
  subst hcc
  rw [ic_slotPlane_injective hLc hs]

end Placement

section Translate

variable {L : ℕ} [NeZero L]

private theorem ic_cellEmb_add {l : ℕ} [NeZero l] (c v : Site l) (x : Plane) :
    cellEmb l (c + v) x = cellEmb l c x + v := by
  unfold cellEmb
  abel

private theorem ic_cellEmb_sub {l : ℕ} [NeZero l] (c v : Site l) (x : Plane) :
    cellEmb l (c - v) x = cellEmb l c x - v := by
  unfold cellEmb
  abel

/-- The placement of the cells commutes with the translation of the candidates, once the
placement at the target candidates is injective. -/
private theorem ic_exposedMap_shift {Lc P : ℕ} (c₀ c₁ : Site L) (σ : ℝ)
    (hinj : Function.Injective fun p : candSet L P c₁ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2))
    (w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) :
    exposedMap L Lc P c₁ σ (mask_stateEquiv Lc P c₀ c₁ w) =
      mask_sampleEquiv (c₁ - c₀) (exposedMap L Lc P c₀ σ w) := by
  classical
  set v := c₁ - c₀ with hv
  have hΨ1 : ∀ c, (mask_stateEquiv Lc P c₀ c₁ w).1 c = w.1 ((mask_candEquiv P c₀ c₁).symm c) :=
    fun c => rfl
  have hΨ2 : ∀ z, (mask_stateEquiv Lc P c₀ c₁ w).2 z = w.2 (z - v) := fun z => rfl
  have hR1 : ∀ (x : (Site L → ℝ) × (Site L → ℝ)) z, (mask_sampleEquiv v x).1 z = x.1 (z - v) :=
    fun _ _ => rfl
  have hR2 : ∀ (x : (Site L → ℝ) × (Site L → ℝ)) z, (mask_sampleEquiv v x).2 z = x.2 (z - v) :=
    fun _ _ => rfl
  have hCe : ∀ c : candSet L P c₀, ((mask_candEquiv P c₀ c₁ c : candSet L P c₁) : Site L) = c + v :=
    fun c => rfl
  have hCs : ∀ c : candSet L P c₁, (((mask_candEquiv P c₀ c₁).symm c : candSet L P c₀) : Site L) =
      c - v := fun c => rfl
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · unfold exposedMap
    dsimp only
    simp only [hΨ1, hΨ2, hR1]
    by_cases h : ∃ p : candSet L P c₀ × CellSlot Lc,
        cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z - v
    · have h' : ∃ p : candSet L P c₁ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z := by
        refine ⟨(mask_candEquiv P c₀ c₁ h.choose.1, h.choose.2), ?_⟩
        simp only [hCe, ic_cellEmb_add, h.choose_spec]
        abel
      have hc : h'.choose = (mask_candEquiv P c₀ c₁ h.choose.1, h.choose.2) := by
        refine hinj ?_
        simp only [hCe, ic_cellEmb_add, h'.choose_spec, h.choose_spec]
        abel
      rw [dite_eq_left h, dite_eq_left h']
      simp only [hc, Equiv.symm_apply_apply]
    · have h' : ¬ ∃ p : candSet L P c₁ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z := by
        rintro ⟨p, hp⟩
        refine h ⟨((mask_candEquiv P c₀ c₁).symm p.1, p.2), ?_⟩
        simp only [hCs, ic_cellEmb_sub, hp]
      rw [dite_eq_right h, dite_eq_right h']
  · unfold exposedMap
    dsimp only
    simp only [hΨ1, hR2]
    have hz : z ∈ candSet L P c₁ ↔ z - v ∈ candSet L P c₀ := by
      rw [mask_candSet_shift P c₀ c₁ (z - v)]
      simp [mask_shift, hv]
    by_cases hz1 : z ∈ candSet L P c₁
    · have hz0 : z - v ∈ candSet L P c₀ := hz.1 hz1
      rw [dite_eq_left hz1, dite_eq_left hz0]
      have : (mask_candEquiv P c₀ c₁).symm ⟨z, hz1⟩ = ⟨z - v, hz0⟩ := rfl
      simp only [this]
    · have hz0 : z - v ∉ candSet L P c₀ := fun h => hz1 (hz.2 h)
      rw [dite_eq_right hz1, dite_eq_right hz0]

/-- The exposed law at the candidates `c₁ + (P ℤ)²` is the translate by `c₁ - c₀` of the exposed
law at `c₀ + (P ℤ)²` when the statuses at the candidates agree, once the placement at the
target candidates is injective. -/
private theorem ic_exposedLaw_shift {Lc P : ℕ} (c₀ c₁ : Site L) (M σ : ℝ)
    (hinj : Function.Injective fun p : candSet L P c₁ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2))
    (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ] (ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure ν] (st₀ st₁ : Site L → Measure (ℝ × ℝ))
    (h₀ : ∀ c ∈ candSet L P c₀, st₀ c = ν) (h₁ : ∀ c ∈ candSet L P c₁, st₁ c = ν) :
    exposedLaw L Lc P c₁ M σ μ st₁ =
      (exposedLaw L Lc P c₀ M σ μ st₀).map (mask_sampleEquiv (c₁ - c₀)) := by
  have hκ : SigmaFinite (cellStateLaw μ ν) := by
    unfold cellStateLaw
    infer_instance
  have e0 : (Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st₀ c)) =
      Measure.pi fun _ : candSet L P c₀ => cellStateLaw μ ν := by
    congr 1
    funext c
    rw [h₀ c c.property]
  have e1 : (Measure.pi fun c : candSet L P c₁ => cellStateLaw μ (st₁ c)) =
      Measure.pi fun _ : candSet L P c₁ => cellStateLaw μ ν := by
    congr 1
    funext c
    rw [h₁ c c.property]
  have hΨ : MeasurePreserving (mask_stateEquiv Lc P c₀ c₁)
      ((Measure.pi fun _ : candSet L P c₀ => cellStateLaw μ ν).prod
        (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹)))
      ((Measure.pi fun _ : candSet L P c₁ => cellStateLaw μ ν).prod
        (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))) := by
    refine MeasurePreserving.prod ?_ ?_
    · exact measurePreserving_arrowCongr' (fun _ => cellStateLaw μ ν)
        (fun _ => cellStateLaw μ ν) (mask_candEquiv P c₀ c₁) (MeasurableEquiv.refl _)
        (fun _ => MeasurePreserving.id _)
    · exact measurePreserving_arrowCongr' (fun _ => gaussianReal 0 (Real.toNNReal M⁻¹))
        (fun _ => gaussianReal 0 (Real.toNNReal M⁻¹)) (mask_shift (c₁ - c₀))
        (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  unfold exposedLaw
  rw [e0, e1, ← hΨ.map_eq, Measure.map_map (exposedMap_measurable L Lc P c₁ σ)
    (mask_stateEquiv Lc P c₀ c₁).measurable, Measure.map_map (mask_sampleEquiv (c₁ - c₀)).measurable
    (exposedMap_measurable L Lc P c₀ σ)]
  congr 1
  funext w
  exact ic_exposedMap_shift c₀ c₁ σ hinj w

end Translate

section MatrixShift

variable {N : ℕ} [NeZero N]

/-- The torus hopping is invariant under translation of both indices. -/
private theorem ic_hopping_shift (v x y : Site N) :
    hopping N (x - v) (y - v) = hopping N x y := by
  have k1 : ∀ a : Site N, (y - v = x - v + a ↔ y = x + a) := fun a => by
    rw [sub_add_eq_add_sub, sub_left_inj]
  have k2 : ∀ a : Site N, (y - v = x - v - a ↔ y = x - a) := fun a => by
    rw [sub_right_comm, sub_left_inj]
  simp only [hopping, Matrix.of_apply, k1, k2]

/-- The torus Hamiltonian of a translated potential is the translated Hamiltonian. -/
private theorem ic_torusHam_shift (V : Site N → ℝ) (v : Site N) :
    torusHam N (fun z => V (z - v)) =
      (torusHam N V).submatrix (Equiv.subRight v) (Equiv.subRight v) := by
  ext x y
  simp only [torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, Equiv.subRight_apply, ic_hopping_shift, sub_left_inj]

/-- The scattering matrix of a translated potential and strength vector is the translated
scattering matrix. -/
private theorem ic_scat_shift (V a : Site N → ℝ) (E : ℝ) (v : Site N) :
    scatMatrix (torusHam N (fun z => V (z - v))) (fun z => a (z - v)) E 0 =
      (scatMatrix (torusHam N V) a E 0).submatrix (Equiv.subRight v) (Equiv.subRight v) := by
  have hH := ic_torusHam_shift V v
  set e := Equiv.subRight v with he
  have hadd : ∀ A B : Matrix (Site N) (Site N) ℂ,
      (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := fun A B => rfl
  have hsub : ∀ A B : Matrix (Site N) (Site N) ℂ,
      (A - B).submatrix e e = A.submatrix e e - B.submatrix e e := fun A B => rfl
  have hsmul : ∀ (c : ℂ) (A : Matrix (Site N) (Site N) ℂ),
      (c • A).submatrix e e = c • A.submatrix e e := fun c A => rfl
  have hone : (1 : Matrix (Site N) (Site N) ℂ).submatrix e e = 1 := Matrix.submatrix_one_equiv e
  have hdiag : ∀ d : Site N → ℂ, (Matrix.diagonal d).submatrix e e =
      Matrix.diagonal (fun x => d (e x)) := fun d => Matrix.submatrix_diagonal_equiv d e
  have hmap : ∀ A : Matrix (Site N) (Site N) ℝ, (A.map fun t => (t : ℂ)).submatrix e e =
      (A.submatrix e e).map fun t => (t : ℂ) := fun A => rfl
  have harg : scatArg (torusHam N (fun z => V (z - v))) (fun z => a (z - v)) E 0 =
      (scatArg (torusHam N V) a E 0).submatrix e e := by
    unfold scatArg
    rw [hH]
    simp only [hsub, hsmul, hone, hmap, hdiag]
    rfl
  have hD : Matrix.diagonal (fun x => ((Real.sqrt ((fun z => a (z - v)) x) : ℝ) : ℂ)) =
      (Matrix.diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ))).submatrix e e := by
    rw [hdiag]
    rfl
  unfold scatMatrix
  rw [scatResolvent_eq, scatResolvent_eq, harg, Matrix.inv_submatrix_equiv, hD, hadd, hsmul, hone,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- `cos` and `sin` of the angle of a sum of residues are those of the sum of the angles. -/
private theorem ic_angle_add (u w : ZMod N) :
    Real.cos (2 * Real.pi * ((u + w).val : ℝ) / N) =
        Real.cos (2 * Real.pi * (u.val : ℝ) / N + 2 * Real.pi * (w.val : ℝ) / N) ∧
      Real.sin (2 * Real.pi * ((u + w).val : ℝ) / N) =
        Real.sin (2 * Real.pi * (u.val : ℝ) / N + 2 * Real.pi * (w.val : ℝ) / N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h := Nat.mod_add_div (u.val + w.val) N
  have hv : ((u + w).val : ℝ) =
      (u.val : ℝ) + (w.val : ℝ) - N * (((u.val + w.val) / N : ℕ) : ℝ) := by
    rw [ZMod.val_add]
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast at this ⊢
    linarith
  have : 2 * Real.pi * ((u + w).val : ℝ) / N =
      (2 * Real.pi * (u.val : ℝ) / N + 2 * Real.pi * (w.val : ℝ) / N) -
        (((u.val + w.val) / N : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hv]
    field_simp
  rw [this]
  exact ⟨Real.cos_sub_nat_mul_two_pi _ _, Real.sin_sub_nat_mul_two_pi _ _⟩

/-- Rotating both angles by `c` preserves the squared chord between the two unit vectors. -/
private theorem ic_chord_rotate (a b c : ℝ) :
    (Real.cos (a + c) - Real.cos (b + c)) ^ 2 + (Real.sin (a + c) - Real.sin (b + c)) ^ 2 =
      (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 := by
  simp only [Real.cos_add, Real.sin_add]
  linear_combination ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) *
    Real.sin_sq_add_cos_sq c

/-- The squared doubled chord distance is invariant under translation of the torus. -/
private theorem ic_chordSq_sub (x y v : Site N) : chordSq N (x - v) (y - v) = chordSq N x y := by
  have key : chordSq N ((x - v) + v) ((y - v) + v) = chordSq N (x - v) (y - v) := by
    unfold chordSq
    simp only [Prod.fst_add, Prod.snd_add]
    rw [(ic_angle_add (x - v).1 v.1).1, (ic_angle_add (x - v).1 v.1).2,
      (ic_angle_add (y - v).1 v.1).1, (ic_angle_add (y - v).1 v.1).2,
      (ic_angle_add (x - v).2 v.2).1, (ic_angle_add (x - v).2 v.2).2,
      (ic_angle_add (y - v).2 v.2).1, (ic_angle_add (y - v).2 v.2).2]
    have h1 := ic_chord_rotate (2 * Real.pi * ((x - v).1.val : ℝ) / N)
      (2 * Real.pi * ((y - v).1.val : ℝ) / N) (2 * Real.pi * (v.1.val : ℝ) / N)
    have h2 := ic_chord_rotate (2 * Real.pi * ((x - v).2.val : ℝ) / N)
      (2 * Real.pi * ((y - v).2.val : ℝ) / N) (2 * Real.pi * (v.2.val : ℝ) / N)
    congr 1
    linarith
  rw [sub_add_cancel, sub_add_cancel] at key
  exact key.symm

end MatrixShift

section Closure

variable {N : ℕ} [NeZero N]

/-- A product of measurable families of finite measures is measurable. -/
private theorem ic_measurable_pi {β : Type*} [MeasurableSpace β] {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (κ : ∀ i, β → Measure (α i))
    [∀ i b, IsFiniteMeasure (κ i b)] (hκ : ∀ i, Measurable (κ i)) :
    Measurable fun b => Measure.pi fun i => κ i b := by
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (Set.mem_univ _))).comp (hκ i)
  · have : (Set.univ : Set (∀ i, α i)) = Set.pi Set.univ fun _ => Set.univ := by simp
    simp_rw [this, Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hκ i)

/-- A measurable family of probability measures, pushed forward by a jointly measurable map,
is measurable. -/
private theorem ic_measurable_map_kernel {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (η : α → Measure β) (hη : Measurable η)
    [hp : ∀ a, IsProbabilityMeasure (η a)] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => (η a).map fun b => g (a, b) := by
  let κ : Kernel α β := ⟨η, hη⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, ((η a).map fun b => g (a, b)) S = κ a (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hg hS)

/-- A family `a ↦ ρ.map (g (a, ·))` of image measures is measurable. -/
private theorem ic_measurable_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ρ : Measure β) [SFinite ρ] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => ρ.map fun b => g (a, b) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, (ρ.map fun b => g (a, b)) S = ρ (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact measurable_measure_prodMk_left (hg hS)

/-- The closure kernel is measurable in the status. -/
private theorem ic_closeKernel_meas (piece : ℝ → Measure ℝ) [∀ b, SigmaFinite (piece b)]
    (σ τ : ℝ) (n : ℕ) : Measurable (closeKernel piece σ τ n) := by
  let F : ℝ × ℕ → Measure (ℝ × ℝ) := fun q =>
    ((Measure.pi fun _ : Fin q.2 => piece (copyStrengths σ τ n 0)).prod
      (piece (copyStrengths σ τ n n))).map fun y => ((0 : ℝ), q.1 + (∑ k, y.1 k) + y.2)
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact ic_measurable_map ((Measure.pi fun _ : Fin k => piece (copyStrengths σ τ n 0)).prod
      (piece (copyStrengths σ τ n n))) (g := fun q : ℝ × ((Fin k → ℝ) × ℝ) =>
      ((0 : ℝ), q.1 + (∑ i, q.2.1 i) + q.2.2)) (by fun_prop)
  have hO : Measurable fun t : ℝ => passOpen τ n t := by
    unfold passOpen
    exact Measurable.nat_floor (by fun_prop)
  have : closeKernel piece σ τ n = F ∘ fun p => (p.2, passOpen τ n p.1) := by
    funext p
    rfl
  rw [this]
  exact hF.comp (measurable_snd.prodMk (hO.comp measurable_fst))

/-- The closure kernel with probability piece laws is a probability kernel. -/
private theorem ic_closeKernel_prob (piece : ℝ → Measure ℝ)
    [∀ b, IsProbabilityMeasure (piece b)] (σ τ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    IsProbabilityMeasure (closeKernel piece σ τ n p) := by
  unfold closeKernel
  infer_instance

/-- The terminal closure of `B` is measurable in the sample. -/
private theorem ic_closeSample_meas (piece : ℝ → Measure ℝ)
    [∀ b, IsProbabilityMeasure (piece b)] (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) :
    Measurable (closeSample piece M τ n B) := by
  have hk : ∀ c (w : Sample N), IsProbabilityMeasure (if c ∈ B ∧ 0 < w.2 c then
      closeKernel piece (markProb M) τ n (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, (0 : ℝ))) := fun c w => by
    split_ifs
    · exact ic_closeKernel_prob piece _ _ _ _
    · infer_instance
  have hkm : ∀ c, Measurable fun w : Sample N => if c ∈ B ∧ 0 < w.2 c then
      closeKernel piece (markProb M) τ n (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, (0 : ℝ)) := fun c => by
    have hw : Measurable fun w : Sample N => (w.2 c / markProb M, (0 : ℝ)) := by fun_prop
    refine Measurable.ite ?_ ((ic_closeKernel_meas piece _ _ _).comp hw)
      (Measure.measurable_dirac.comp hw)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
      ((measurable_pi_apply c).comp measurable_snd))
  have : ∀ c (w : Sample N), IsFiniteMeasure (if c ∈ B ∧ 0 < w.2 c then
      closeKernel piece (markProb M) τ n (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, (0 : ℝ))) := fun c w => by
    have := hk c w
    infer_instance
  have hη := ic_measurable_pi _ hkm
  unfold closeSample
  exact ic_measurable_map_kernel _ hη
    (g := fun q : Sample N × (Site N → ℝ × ℝ) =>
      (fun c => q.1.1 c + (q.2 c).2, fun c => markProb M * (q.2 c).1)) (by fun_prop)

end Closure

section Pointwise

variable {N : ℕ} [NeZero N]

/-- The terminal closure of `B` with probability piece laws is a probability measure. -/
private theorem ic_closeSample_prob (piece : ℝ → Measure ℝ)
    [∀ b, IsProbabilityMeasure (piece b)] (M τ : ℝ) (n : ℕ) (B : Finset (Site N))
    (w : Sample N) : IsProbabilityMeasure (closeSample piece M τ n B w) := by
  have hk : ∀ c, IsProbabilityMeasure (if c ∈ B ∧ 0 < w.2 c then
      closeKernel piece (markProb M) τ n (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, (0 : ℝ))) := fun c => by
    split_ifs
    · exact ic_closeKernel_prob piece _ _ _ _
    · infer_instance
  unfold closeSample
  infer_instance

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem ic_cyclicDist_eq (x y : ZMod N) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private theorem ic_valMinAbs_add_le (a : ZMod N) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two N (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
private theorem ic_cyclicDist_comm (a b : ZMod N) : cyclicDist a b = cyclicDist b a := by
  rw [ic_cyclicDist_eq, ic_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
private theorem ic_cyclicDist_triangle (a b c : ZMod N) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [ic_cyclicDist_eq, ic_cyclicDist_eq, ic_cyclicDist_eq]
  have h := ic_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The torus distance is symmetric. -/
private theorem ic_torusDist_comm (x y : Site N) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, ic_cyclicDist_comm x.1, ic_cyclicDist_comm x.2]

/-- The triangle inequality for the torus distance. -/
private theorem ic_torusDist_triangle (x y z : Site N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := ic_cyclicDist_triangle x.1 y.1 z.1
  have h2 := ic_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The doubled chord distance is nonnegative. -/
private theorem ic_chordSq_nonneg (u v : Site N) : 0 ≤ chordSq N u v :=
  le_trans (by positivity) (chordSq_ge_torusDist u v)

/-- The doubled chord distance is symmetric. -/
private theorem ic_chordSq_comm (u v : Site N) : chordSq N u v = chordSq N v u := by
  simp only [chordSq]
  ring

/-- The radial test of §46.1.1 is `1/h`-Lipschitz for the max distance, so its squared drop is
at most `r_{uv}²/h²`. -/
private theorem ic_radial_drop (i : Site N) {h : ℝ} (hh : 0 < h) (u v : Site N) :
    (radialTest i h u - radialTest i h v) ^ 2 ≤ chordSq N u v / h ^ 2 := by
  have h1 : |radialTest i h u - radialTest i h v| ≤
      |(2 - (torusDist i u : ℝ) / h) - (2 - (torusDist i v : ℝ) / h)| := by
    unfold radialTest
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ?_
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |(2 - (torusDist i u : ℝ) / h) - (2 - (torusDist i v : ℝ) / h)| ≤
      (torusDist u v : ℝ) / h := by
    rw [show (2 - (torusDist i u : ℝ) / h) - (2 - (torusDist i v : ℝ) / h) =
      ((torusDist i v : ℝ) - torusDist i u) / h by ring, abs_div, abs_of_pos hh]
    refine div_le_div_of_nonneg_right ?_ hh.le
    have t1 : (torusDist i v : ℝ) ≤ torusDist i u + torusDist u v := by
      exact_mod_cast ic_torusDist_triangle i u v
    have t2 : (torusDist i u : ℝ) ≤ torusDist i v + torusDist u v := by
      have := ic_torusDist_triangle i v u
      rw [ic_torusDist_comm v u] at this
      exact_mod_cast this
    rw [abs_le]
    constructor <;> linarith
  have h3 := h1.trans h2
  have h4 : (radialTest i h u - radialTest i h v) ^ 2 ≤ ((torusDist u v : ℝ) / h) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have h5 : (torusDist u v : ℝ) ^ 2 ≤ chordSq N u v := by
    have hc := chordSq_ge_torusDist u v
    have h16 : 1 ≤ 16 / Real.pi ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    nlinarith [sq_nonneg (torusDist u v : ℝ)]
  calc (radialTest i h u - radialTest i h v) ^ 2 ≤ ((torusDist u v : ℝ) / h) ^ 2 := h4
    _ = (torusDist u v : ℝ) ^ 2 / h ^ 2 := div_pow _ _ _
    _ ≤ chordSq N u v / h ^ 2 := by gcongr

/-- The scattering matrix of a real symmetric Hamiltonian is symmetric. -/
private theorem ic_scat_symm {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E : ℝ) (u v : Site N) : scatMatrix H a E 0 u v = scatMatrix H a E 0 v u := by
  rw [ic_scat_apply, ic_scat_apply, ic_resolvent_symm hH a E 0 u v]
  by_cases huv : u = v
  · subst huv
    rfl
  · rw [Matrix.one_apply_ne huv, Matrix.one_apply_ne (Ne.symm huv)]
    ring

/-- An off-diagonal entry of the scattering matrix vanishes when the strength at one of its two
sites vanishes. -/
private theorem ic_scat_off (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    {u v : Site N} (huv : u ≠ v) (h0 : a u = 0 ∨ a v = 0) : scatMatrix H a E 0 u v = 0 := by
  rw [ic_scat_apply, Matrix.one_apply_ne huv]
  rcases h0 with h | h <;> simp [h]

/-- The pointwise bound behind (46.2) [ph:cut]: with strengths vanishing off the candidates
`O`, the energy of the radial test is at most `2/h²` times the row energies
`Σ_v |(S - 1)_{ov}|² r_{ov}²` of the candidates `o` with `d(i, o) < 2h`. -/
private theorem ic_cut_pointwise (P : ℕ) (c₀ i : Site N) {h : ℝ} (hh : 0 < h)
    (V a : Site N → ℝ) (ha0 : ∀ z, z ∉ candSet N P c₀ → a z = 0) (E : ℝ) :
    dataEnergy (scatMatrix (torusHam N V) a E 0) (radialTest i h) ≤
      2 / h ^ 2 * ∑ o ∈ (candSet N P c₀).filter (fun o => (torusDist i o : ℝ) < 2 * h),
        ∑ v, ‖(scatMatrix (torusHam N V) a E 0 - 1) o v‖ ^ 2 * chordSq N o v := by
  classical
  set S := scatMatrix (torusHam N V) a E 0 with hS
  set Ob := (candSet N P c₀).filter (fun o => (torusDist i o : ℝ) < 2 * h) with hOb
  set f := radialTest i h with hf
  set q : Site N → Site N → ℝ := fun u v => ‖(S - 1) u v‖ ^ 2 * chordSq N u v / h ^ 2 with hq
  have hq0 : ∀ u v, 0 ≤ q u v := fun u v =>
    div_nonneg (mul_nonneg (sq_nonneg _) (ic_chordSq_nonneg u v)) (by positivity)
  have hterm : ∀ u v, ‖S u v‖ ^ 2 * (f u - f v) ^ 2 ≤
      (if u ∈ Ob then q u v else 0) + (if v ∈ Ob then q u v else 0) := by
    intro u v
    have hR0 : 0 ≤ (if u ∈ Ob then q u v else 0) + (if v ∈ Ob then q u v else 0) := by
      have := hq0 u v
      split_ifs <;> linarith
    by_cases huv : u = v
    · subst huv
      simpa using hR0
    have hSq : ‖S u v‖ ^ 2 * (f u - f v) ^ 2 ≤ q u v := by
      have e : (S - 1) u v = S u v := by simp [Matrix.sub_apply, Matrix.one_apply_ne huv]
      simp only [hq, e]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ic_radial_drop i hh u v) (sq_nonneg _)
    by_cases huO : u ∈ candSet N P c₀
    · by_cases hvO : v ∈ candSet N P c₀
      · by_cases hu : (torusDist i u : ℝ) < 2 * h
        · have hmem : u ∈ Ob := Finset.mem_filter.2 ⟨huO, hu⟩
          simp only [hmem, ↓reduceIte]
          have := hq0 u v
          split_ifs <;> linarith
        · by_cases hv : (torusDist i v : ℝ) < 2 * h
          · have hmem : v ∈ Ob := Finset.mem_filter.2 ⟨hvO, hv⟩
            simp only [hmem, ↓reduceIte]
            have := hq0 u v
            split_ifs <;> linarith
          · have hfu : f u = 0 := (radialTest_spec i hh u).2 (not_lt.1 hu)
            have hfv : f v = 0 := (radialTest_spec i hh v).2 (not_lt.1 hv)
            rw [hfu, hfv]
            simpa using hR0
      · have h0 : S u v = 0 := by
          rw [hS]
          exact ic_scat_off _ a E huv (Or.inr (ha0 v hvO))
        rw [h0]
        simpa using hR0
    · have h0 : S u v = 0 := by
        rw [hS]
        exact ic_scat_off _ a E huv (Or.inl (ha0 u huO))
      rw [h0]
      simpa using hR0
  have hsym : ∀ u v, q u v = q v u := by
    intro u v
    simp only [hq]
    rw [Matrix.sub_apply, Matrix.sub_apply, hS, ic_scat_symm (ic_torusHam_transpose V) a E u v,
      ic_chordSq_comm u v]
    by_cases huv : u = v
    · subst huv
      rfl
    · rw [Matrix.one_apply_ne huv, Matrix.one_apply_ne (Ne.symm huv)]
  have e1 : ∀ g : Site N → Site N → ℝ,
      ∑ u, ∑ v, (if u ∈ Ob then g u v else 0) = ∑ o ∈ Ob, ∑ v, g o v := by
    intro g
    calc ∑ u, ∑ v, (if u ∈ Ob then g u v else 0) = ∑ u, (if u ∈ Ob then ∑ v, g u v else 0) :=
          Finset.sum_congr rfl fun u _ => by by_cases hu : u ∈ Ob <;> simp [hu]
      _ = ∑ o ∈ Ob, ∑ v, g o v := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∑ u, ∑ v, (if v ∈ Ob then q u v else 0) = ∑ o ∈ Ob, ∑ v, q o v := by
    rw [Finset.sum_comm, e1 fun v u => q u v]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun v _ => hsym v o
  have e3 : ∑ o ∈ Ob, ∑ v, q o v =
      (∑ o ∈ Ob, ∑ v, ‖(S - 1) o v‖ ^ 2 * chordSq N o v) / h ^ 2 := by
    simp only [hq, Finset.sum_div]
  calc dataEnergy S f = ∑ u, ∑ v, ‖S u v‖ ^ 2 * (f u - f v) ^ 2 := rfl
    _ ≤ ∑ u, ∑ v, ((if u ∈ Ob then q u v else 0) + (if v ∈ Ob then q u v else 0)) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
    _ = (∑ o ∈ Ob, ∑ v, q o v) + ∑ o ∈ Ob, ∑ v, q o v := by
        simp only [Finset.sum_add_distrib]
        rw [e1 q, e2]
    _ = 2 / h ^ 2 * ∑ o ∈ Ob, ∑ v, ‖(S - 1) o v‖ ^ 2 * chordSq N o v := by
        rw [e3]
        ring

/-- The candidates `c₀ + (P ℤ)²` at max distance less than `2h` from `i` number at most
`(4h/P + 1)²`. -/
private theorem ic_card_near {P : ℕ} (hP : 0 < P) (hPN : P ∣ N) (c₀ i : Site N) {h : ℝ}
    (hh : 0 < h) :
    (((candSet N P c₀).filter fun o => (torusDist i o : ℝ) < 2 * h).card : ℝ) ≤
      (4 * h / P + 1) ^ 2 := by
  classical
  set Ob := (candSet N P c₀).filter fun o => (torusDist i o : ℝ) < 2 * h with hOb
  set K : ℤ := ⌊4 * h / P⌋ with hK
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  set g : ℤ → ℤ := fun t => ⌊((t : ℝ) + 2 * h) / P⌋ with hg
  have hcoord : ∀ x y : ZMod N, (cyclicDist x y : ℝ) < 2 * h →
      g (x - y).valMinAbs ∈ Finset.Icc 0 K := by
    intro x y hxy
    rw [ic_cyclicDist_eq, Nat.cast_natAbs, Int.cast_abs] at hxy
    obtain ⟨h1, h2⟩ := abs_lt.1 hxy
    rw [Finset.mem_Icc]
    constructor
    · exact Int.floor_nonneg.2 (div_nonneg (by linarith) hPr.le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hPr.le)
  have hcong : ∀ (x y : ZMod N), ZMod.castHom hPN (ZMod P) x = ZMod.castHom hPN (ZMod P) y →
      ∀ z : ZMod N, (P : ℤ) ∣ (z - x).valMinAbs - (z - y).valMinAbs := by
    intro x y hxy z
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e : (((z - x).valMinAbs - (z - y).valMinAbs : ℤ) : ZMod N) = y - x := by
      push_cast [ZMod.coe_valMinAbs]
      ring
    have := congrArg (ZMod.castHom hPN (ZMod P)) e
    rw [map_intCast, map_sub, hxy, sub_self] at this
    exact this
  have hkey : ∀ t t' : ℤ, (P : ℤ) ∣ t - t' → g t = g t' → t = t' := by
    intro t t' hd hgt
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hgt
    rw [← sub_div, show (t : ℝ) + 2 * h - ((t' : ℝ) + 2 * h) = ((t - t' : ℤ) : ℝ) by
      push_cast; ring, abs_div, abs_of_pos hPr, div_lt_one hPr] at h1
    have h2 : |t - t'| < (P : ℤ) := by
      rw [← Int.cast_abs] at h1
      exact_mod_cast h1
    have h3 : t - t' = 0 := Int.eq_zero_of_abs_lt_dvd hd h2
    linarith
  set φ : Site N → ℤ × ℤ := fun o => (g (i.1 - o.1).valMinAbs, g (i.2 - o.2).valMinAbs)
    with hφ
  have hmaps : Set.MapsTo φ Ob ((Finset.Icc 0 K ×ˢ Finset.Icc 0 K : Finset (ℤ × ℤ)) :
      Set (ℤ × ℤ)) := by
    intro o ho
    have ho' := (Finset.mem_filter.1 ho).2
    have hd1 : (cyclicDist i.1 o.1 : ℝ) < 2 * h :=
      lt_of_le_of_lt (by exact_mod_cast le_max_left _ _) ho'
    have hd2 : (cyclicDist i.2 o.2 : ℝ) < 2 * h :=
      lt_of_le_of_lt (by exact_mod_cast le_max_right _ _) ho'
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hcoord _ _ hd1, hcoord _ _ hd2⟩)
  have hinj : Set.InjOn φ Ob := by
    intro o ho o' ho' hoo
    have hc := ic_candSet_residue hPN (Finset.mem_filter.1 ho).1
    have hc' := ic_candSet_residue hPN (Finset.mem_filter.1 ho').1
    simp only [hφ, Prod.mk.injEq] at hoo
    have t1 := hkey _ _ (hcong o.1 o'.1 (hc.1.trans hc'.1.symm) i.1) hoo.1
    have t2 := hkey _ _ (hcong o.2 o'.2 (hc.2.trans hc'.2.symm) i.2) hoo.2
    rw [ZMod.valMinAbs_inj, sub_right_inj] at t1 t2
    exact Prod.ext t1 t2
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product] at hcard
  have hK0 : 0 ≤ K := Int.floor_nonneg.2 (by positivity)
  have hKr : (K : ℝ) ≤ 4 * h / P := Int.floor_le _
  have hc1 : ((Finset.Icc 0 K).card : ℝ) ≤ 4 * h / P + 1 := by
    rw [Int.card_Icc, sub_zero]
    have e : (((K + 1).toNat : ℤ) : ℝ) = (K : ℝ) + 1 := by
      rw [Int.toNat_of_nonneg (by linarith)]
      push_cast
      ring
    rw [← Int.cast_natCast, e]
    linarith
  calc (Ob.card : ℝ) ≤ (((Finset.Icc 0 K).card * (Finset.Icc 0 K).card : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ((Finset.Icc 0 K).card : ℝ) * ((Finset.Icc 0 K).card : ℝ) := by push_cast; ring
    _ ≤ (4 * h / P + 1) * (4 * h / P + 1) :=
        mul_le_mul hc1 hc1 (Nat.cast_nonneg _) (by positivity)
    _ = (4 * h / P + 1) ^ 2 := by ring

/-- When `P ∣ N` there are at least `(N/P)²` candidates `c₀ + (P ℤ)²`. -/
private theorem ic_card_candSet {P : ℕ} (hP : 0 < P) (hPN : P ∣ N) (c₀ : Site N) :
    (N / P) * (N / P) ≤ (candSet N P c₀).card := by
  classical
  have hlt : ∀ a : Fin (N / P), (a : ℕ) * P < N := fun a => by
    calc (a : ℕ) * P < (N / P) * P := Nat.mul_lt_mul_of_pos_right a.isLt hP
      _ = N := Nat.div_mul_cancel hPN
  set φ : Fin (N / P) × Fin (N / P) → Site N := fun ab =>
    (c₀.1 + (((ab.1 : ℕ) * P : ℕ) : ZMod N), c₀.2 + (((ab.2 : ℕ) * P : ℕ) : ZMod N)) with hφ
  have hmaps : Set.MapsTo φ (Finset.univ : Finset (Fin (N / P) × Fin (N / P)))
      (candSet N P c₀) := by
    intro ab _
    simp only [hφ, candSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      add_sub_cancel_left, ZMod.val_cast_of_lt (hlt _)]
    exact ⟨Dvd.intro_left _ rfl, Dvd.intro_left _ rfl⟩
  have hinj : Set.InjOn φ (Finset.univ : Finset (Fin (N / P) × Fin (N / P))) := by
    intro ab _ ab' _ h
    simp only [hφ, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2⟩ := h
    have k1 := congrArg ZMod.val h1
    have k2 := congrArg ZMod.val h2
    rw [ZMod.val_cast_of_lt (hlt _), ZMod.val_cast_of_lt (hlt _)] at k1 k2
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hP k1))
      (Fin.ext (Nat.eq_of_mul_eq_mul_right hP k2))
  have := Finset.card_le_card_of_injOn φ hmaps hinj
  simpa using this

/-- Membership in the candidates `c₀ + (P ℤ)²` through the residues modulo `P`. -/
private theorem ic_mem_candSet_iff {L P : ℕ} [NeZero L] (hPL : P ∣ L) (c₀ z : Site L) :
    z ∈ candSet L P c₀ ↔ ZMod.castHom hPL (ZMod P) z.1 = ZMod.castHom hPL (ZMod P) c₀.1 ∧
      ZMod.castHom hPL (ZMod P) z.2 = ZMod.castHom hPL (ZMod P) c₀.2 := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← sub_eq_zero (a := ZMod.castHom hPL (ZMod P) z.1), ← map_sub, ic_castHom_val,
    ZMod.natCast_eq_zero_iff, ← sub_eq_zero (a := ZMod.castHom hPL (ZMod P) z.2), ← map_sub,
    ic_castHom_val, ZMod.natCast_eq_zero_iff]

/-- The exposed law depends on the base candidate only through the set of candidates. -/
private theorem ic_exposedLaw_congr {L Lc P : ℕ} [NeZero L] {c₀ c₁ : Site L}
    (hc : candSet L P c₁ = candSet L P c₀) (M σ : ℝ) (μ : Measure (Bool × CellCoord Lc))
    (st : Site L → Measure (ℝ × ℝ)) :
    exposedLaw L Lc P c₁ M σ μ st = exposedLaw L Lc P c₀ M σ μ st := by
  unfold exposedLaw exposedMap
  rw [hc]

/-- The number of sites of the torus of side `N` is `N²`. -/
private theorem ic_card_site : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- The rows of a unitary matrix have unit length. -/
private theorem ic_unitary_row {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (u : Site N) : ∑ v, ‖S u v‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hS) u) u
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have e : ∀ v, S u v * star S v u = ((‖S u v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  exact_mod_cast h

/-- For nonnegative strengths the energy of real data of diameter at most one is at most
`V = N²`: the scattering matrix is unitary when the argument is invertible, and the identity
otherwise. -/
private theorem ic_dataEnergy_le (V a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ)
    (f : Site N → ℝ) (hf : ∀ u v, |f u - f v| ≤ 1) :
    dataEnergy (scatMatrix (torusHam N V) a E 0) f ≤ (N : ℝ) ^ 2 := by
  by_cases hinv : IsUnit (scatArg (torusHam N V) a E 0).det
  · have hU := scatMatrix_mem_unitaryGroup (ic_torusHam_transpose V) ha E hinv
    unfold dataEnergy
    calc ∑ u, ∑ v, ‖scatMatrix (torusHam N V) a E 0 u v‖ ^ 2 * (f u - f v) ^ 2
        ≤ ∑ u, ∑ v, ‖scatMatrix (torusHam N V) a E 0 u v‖ ^ 2 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hf u v))
      _ = ∑ _u : Site N, (1 : ℝ) := Finset.sum_congr rfl fun u _ => ic_unitary_row hU u
      _ = (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ic_card_site]
  · have h0 : scatResolvent (torusHam N V) a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hinv
    have h1 : scatMatrix (torusHam N V) a E 0 = 1 := by
      unfold scatMatrix
      rw [h0]
      simp
    rw [h1]
    have h2 : dataEnergy (1 : Matrix (Site N) (Site N) ℂ) f = 0 := by
      unfold dataEnergy
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases huv : u = v
      · subst huv
        simp
      · simp [Matrix.one_apply_ne huv]
    rw [h2]
    positivity

/-- The squared triangle inequality for the energy of data of diameter at most one:
`d(S) ≤ 2 d(T) + 2 ‖S - T‖²_HS`. -/
private theorem ic_dataEnergy_tri (S T : Matrix (Site N) (Site N) ℂ) (f : Site N → ℝ)
    (hf : ∀ u v, |f u - f v| ≤ 1) :
    dataEnergy S f ≤ 2 * dataEnergy T f + 2 * ∑ u, ∑ v, ‖(S - T) u v‖ ^ 2 := by
  unfold dataEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 : (f u - f v) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hf u v)
  have h3 : 0 ≤ (f u - f v) ^ 2 := sq_nonneg _
  have h2 : ‖S u v‖ ^ 2 ≤ 2 * ‖T u v‖ ^ 2 + 2 * ‖(S - T) u v‖ ^ 2 := by
    have e : S u v = T u v + (S - T) u v := by simp
    have hn := norm_add_le (T u v) ((S - T) u v)
    rw [← e] at hn
    nlinarith [mul_self_le_mul_self (norm_nonneg (S u v)) hn,
      sq_nonneg (‖T u v‖ - ‖(S - T) u v‖)]
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 : ‖(S - T) u v‖ ^ 2 * (f u - f v) ^ 2 ≤ ‖(S - T) u v‖ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) h1
  nlinarith

end Pointwise

section Periodic

/-- Translation by a period of the candidates preserves the law of `S(O)` with every candidate
at time `T`, so the expected row energy `E Σ_v |(S - 1)_{ov}|² r_{ov}²` is the same at every
candidate `o ∈ O` (§46.1.1). -/
private theorem ic_row_periodic {χ : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) {N : ℕ} [NeZero N] (hP : candPeriod M ∣ N) (c₀ : Site N)
    (τ T : ℝ) (n : ℕ) [IsFiniteMeasure (clockStatus χ (shiftCut M) (markProb M) τ n T)]
    {o o' : Site N} (ho : o ∈ candSet N (candPeriod M) c₀)
    (ho' : o' ∈ candSet N (candPeriod M) c₀) :
    ∫⁻ w, ENNReal.ofReal
        (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o' v‖ ^ 2 * chordSq N o' v)
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N (candPeriod M) c₀) =
      ∫⁻ w, ENNReal.ofReal
        (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o v‖ ^ 2 * chordSq N o v)
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N (candPeriod M) c₀) := by
  set P := candPeriod M with hPdef
  set v : Site N := o' - o with hv
  set c₁ : Site N := c₀ + v with hc₁
  have hLc : 1 ≤ cellSide M := Nat.one_le_iff_ne_zero.2
    (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)).ne'
  have hinj : Function.Injective fun p : candSet N P c₁ × CellSlot (cellSide M) =>
      cellEmb N (p.1 : Site N) (slotPlane (cellSide M) p.2) :=
    ic_placement_injective hLc rfl hP c₁
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  have hcand : candSet N P c₁ = candSet N P c₀ := by
    ext z
    rw [ic_mem_candSet_iff hP, ic_mem_candSet_iff hP]
    obtain ⟨a1, a2⟩ := ic_candSet_residue hP ho
    obtain ⟨b1, b2⟩ := ic_candSet_residue hP ho'
    have e1 : ZMod.castHom hP (ZMod P) c₁.1 = ZMod.castHom hP (ZMod P) c₀.1 := by
      simp only [hc₁, hv, Prod.fst_add, Prod.fst_sub, map_add, map_sub, a1, b1, sub_self,
        add_zero]
    have e2 : ZMod.castHom hP (ZMod P) c₁.2 = ZMod.castHom hP (ZMod P) c₀.2 := by
      simp only [hc₁, hv, Prod.snd_add, Prod.snd_sub, map_add, map_sub, a2, b2, sub_self,
        add_zero]
    rw [e1, e2]
  have hlaw : maskLaw χ M D₁ D₂ Db cc N c₁ τ T n (candSet N P c₁) =
      (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N P c₀)).map
        (mask_sampleEquiv (c₁ - c₀)) := by
    unfold maskLaw stdExposed
    refine ic_exposedLaw_shift c₀ c₁ M (markProb M) hinj _
      (clockStatus χ (shiftCut M) (markProb M) τ n T) _ _ ?_ ?_
    · intro c hc
      simp [maskStatus, stageStatus, hc]
    · intro c hc
      simp [maskStatus, stageStatus, hc]
  have hsame : maskLaw χ M D₁ D₂ Db cc N c₁ τ T n (candSet N P c₁) =
      maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N P c₀) := by
    unfold maskLaw stdExposed
    rw [ic_exposedLaw_congr hcand, hcand]
  have hcv : c₁ - c₀ = v := by
    rw [hc₁]
    abel
  rw [hsame, hcv] at hlaw
  conv_lhs => rw [hlaw]
  rw [lintegral_map_equiv]
  refine lintegral_congr fun w => ?_
  change ENNReal.ofReal (∑ y, ‖(scatMatrix (torusHam N fun z => w.1 (z - v))
      (fun z => w.2 (z - v)) cc.E 0 - 1) o' y‖ ^ 2 * chordSq N o' y) = _
  rw [ic_scat_shift]
  congr 1
  have ho'v : o' - v = o := by
    rw [hv]
    abel
  set S := scatMatrix (torusHam N w.1) w.2 cc.E 0 with hS
  have e1 : ∀ y, ‖(S.submatrix (Equiv.subRight v) (Equiv.subRight v) - 1) o' y‖ ^ 2 *
      chordSq N o' y = ‖(S - 1) o (y - v)‖ ^ 2 * chordSq N o (y - v) := by
    intro y
    rw [← ic_chordSq_sub o' y v, ho'v]
    congr 2
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Equiv.subRight_apply, ho'v]
    congr 1
    by_cases hy : o' = y
    · subst hy
      rw [ho'v]
      simp
    · have hy' : o ≠ y - v := by
        intro h
        apply hy
        rw [← ho'v] at h
        exact sub_left_injective h
      rw [Matrix.one_apply_ne hy, Matrix.one_apply_ne hy']
  rw [Finset.sum_congr rfl fun y _ => e1 y]
  exact Equiv.sum_comp (Equiv.subRight v)
    (fun y => ‖(S - 1) o y‖ ^ 2 * chordSq N o y)

end Periodic

section Scales

/-- `6 x⁴ e^{-s} ≤ x^{-10⁴}` once `x ≥ 1` and `s ≥ 10⁵ log(10 x²)`: the terminal error of
(46.3) [eq:KC5] at `s = s_*` of (37.2) [ph:clock]. -/
private theorem ic_err_le {x s : ℝ} (hx : 1 ≤ x) (hs : 100000 * Real.log (10 * x ^ 2) ≤ s) :
    6 * x ^ 4 * Real.exp (-s) ≤ x ^ (-(10000 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hl6 : Real.log 6 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog : Real.log (10 * x ^ 2) = Real.log 10 + 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hlog] at hs
  rw [Real.rpow_def_of_pos hx0]
  have e4 : x ^ 4 = Real.exp (4 * Real.log x) := by
    rw [show (4 : ℝ) * Real.log x = ((4 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_natCast_mul,
      Real.exp_log hx0]
  have e6 : (6 : ℝ) = Real.exp (Real.log 6) := (Real.exp_log (by norm_num)).symm
  rw [e4, e6, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- The candidate period is at most `N^{1/3}` when `M ≥ 200` and `M⁴ ≤ N`: `P_* ≤ 200 M^{1/5}
≤ M^{4/3}`. -/
private theorem ic_period_le {M x : ℝ} (hM : 200 ≤ M) (hx : M ^ 4 ≤ x) :
    (candPeriod M : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have h5 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg hM0.le _
  have h51 : 1 ≤ M ^ (1 / 5 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hc : (cellSide M : ℝ) ≤ 2 * M ^ (1 / 5 : ℝ) := by
    have := Nat.ceil_lt_add_one h5
    unfold cellSide
    linarith
  have hP : (candPeriod M : ℝ) ≤ 200 * M ^ (1 / 5 : ℝ) := by
    unfold candPeriod
    push_cast
    linarith
  have h43 : M ^ (4 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    have e : M ^ (4 / 3 : ℝ) = (M ^ (4 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have hsplit : M ^ (4 / 3 : ℝ) = M ^ (1 / 5 : ℝ) * M ^ (17 / 15 : ℝ) := by
    rw [← Real.rpow_add hM0]
    norm_num
  have h17 : M ≤ M ^ (17 / 15 : ℝ) := by
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ (17 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  calc (candPeriod M : ℝ) ≤ 200 * M ^ (1 / 5 : ℝ) := hP
    _ ≤ M ^ (1 / 5 : ℝ) * M := by nlinarith
    _ ≤ M ^ (1 / 5 : ℝ) * M ^ (17 / 15 : ℝ) := mul_le_mul_of_nonneg_left h17 h5
    _ = M ^ (4 / 3 : ℝ) := hsplit.symm
    _ ≤ x ^ (1 / 3 : ℝ) := h43

/-- The parameters of the setting of §46 at `M ≥ 1` with `K = 𝔪/Y ≥ 9 log M`: `K ≥ 0`,
`0 < τ < 1`, `T ≥ 0`, `P_* ∣ N` and `s_* ≥ 10⁵ log(10 N²)`. -/
private theorem ic_setting_facts {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
    {n N : ℕ} [NeZero N] (hM : 1 ≤ M) (hCT : 1 ≤ CT)
    (hK9 : 9 * Real.log M ≤ trialMass M / Y)
    (hset : CompSetting κ C₀ C c M Y CT CN τ T cc n N) :
    0 < τ ∧ τ < 1 ∧ 0 ≤ T ∧ candPeriod M ∣ N ∧
      100000 * Real.log (10 * (N : ℝ) ^ 2) ≤ passTime M CT CN (trialMass M / Y) := by
  obtain ⟨-, -, -, hN, hT, hτ⟩ := hset
  have hK0 : 0 ≤ trialMass M / Y :=
    le_trans (mul_nonneg (by norm_num) (Real.log_nonneg hM)) hK9
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hs : 100000 * Real.log (10 * (N : ℝ) ^ 2) ≤ passTime M CT CN (trialMass M / Y) := by
    unfold passTime
    rw [← hN]
    have : 0 ≤ CT * (trialMass M / Y) := mul_nonneg (by linarith) hK0
    nlinarith
  have hL : 0 < Real.log (10 * (N : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  refine ⟨by rw [hτ]; exact Real.exp_pos _, ?_, ?_, ?_, hs⟩
  · rw [hτ, Real.exp_lt_one_iff]
    linarith
  · rw [hT]
    exact mul_nonneg (by linarith) hK0
  · rw [hN]
    exact Dvd.intro _ rfl

end Scales

section Chain

/-- Under the law of `S(O)` with every candidate at time `T`, the expected energy of the radial
test of radius `h ≥ P_*` is at most `50 ε₀` when `f̄(T) ≤ ε₀`: a nonzero drop has an endpoint
among the candidates with `d(i, o) < 2h`, the squared drop is at most `r²/h²`, and periodicity
gives the expected row energy `P_*² f̄(T)` per candidate (proof of (46.2) [ph:cut]). -/
private theorem ic_terminal_energy {χ : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) {N : ℕ} [NeZero N] (hP : candPeriod M ∣ N) (c₀ i : Site N)
    (τ T : ℝ) (n : ℕ) [IsProbabilityMeasure (clockStatus χ (shiftCut M) (markProb M) τ n T)]
    (hst : ∀ c, IsProbabilityMeasure
      (maskStatus χ M τ T n (candSet N (candPeriod M) c₀) c))
    (hst0 : ∀ c, ∀ᵐ p ∂maskStatus χ M τ T n (candSet N (candPeriod M) c₀) c, 0 ≤ p.1)
    {ε₀ : ℝ} (hε : TerminalSmall χ M D₁ D₂ Db cc N c₀ τ T n ε₀) (hε0 : 0 ≤ ε₀) {h : ℝ}
    (hh : (candPeriod M : ℝ) ≤ h) :
    ∫⁻ w, ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) (radialTest i h))
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N (candPeriod M) c₀) ≤
      ENNReal.ofReal (50 * ε₀) := by
  classical
  set P := candPeriod M with hPdef
  set O := candSet N P c₀ with hOdef
  set μ := maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O with hμ
  have hLc : 1 ≤ cellSide M := Nat.one_le_iff_ne_zero.2
    (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)).ne'
  have hP0 : 0 < P := by
    rw [hPdef]
    unfold candPeriod
    omega
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have hh0 : 0 < h := lt_of_lt_of_le hPr hh
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  have hae : ∀ᵐ w ∂μ, (∀ z, 0 ≤ w.2 z) ∧ ∀ z, z ∉ O → w.2 z = 0 :=
    ic_exposed_ae N (cellSide M) P c₀ M (markProb M) (Real.exp_pos _).le _ _ hst hst0
  have hrn : ∀ (w : Sample N) (o : Site N),
      0 ≤ ∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o v‖ ^ 2 * chordSq N o v :=
    fun w o => Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (ic_chordSq_nonneg o v)
  have hrm : ∀ o, Measurable fun w : Sample N => ENNReal.ofReal
      (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o v‖ ^ 2 * chordSq N o v) := by
    intro o
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun v _ => ?_)
    have hm := ic_scatMatrix_meas (0 : Site N → ℝ) cc.E 0 o v
    simp only [add_zero] at hm
    simp only [Matrix.sub_apply]
    exact ((hm.sub measurable_const).norm.pow_const 2).mul_const _
  -- the expected row energy of a candidate
  have hrow : ∀ o ∈ O, ∫⁻ w, ENNReal.ofReal
      (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o v‖ ^ 2 * chordSq N o v) ∂μ ≤
      ENNReal.ofReal ((P : ℝ) ^ 2 * ε₀) := by
    intro o ho
    set Y := ∫⁻ w, ENNReal.ofReal
      (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o v‖ ^ 2 * chordSq N o v) ∂μ with hY
    have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
      positivity
    have hsum : (O.card : ℝ≥0∞) * Y ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * ε₀) := by
      have e1 : ∑ o' ∈ O, ∫⁻ w, ENNReal.ofReal
          (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o' v‖ ^ 2 * chordSq N o' v) ∂μ =
          (O.card : ℝ≥0∞) * Y := by
        rw [Finset.sum_congr rfl fun o' ho' => ic_row_periodic hM D₁ D₂ Db cc hP c₀ τ T n ho ho',
          Finset.sum_const, nsmul_eq_mul]
      rw [← e1, ← lintegral_finsetSum _ fun o' _ => hrm o']
      calc ∫⁻ w, ∑ o' ∈ O, ENNReal.ofReal (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1)
            o' v‖ ^ 2 * chordSq N o' v) ∂μ
          ≤ ∫⁻ w, ENNReal.ofReal (transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0)) ∂μ := by
            refine lintegral_mono fun w => ?_
            rw [← ENNReal.ofReal_sum_of_nonneg fun o' _ => hrn w o']
            refine ENNReal.ofReal_le_ofReal ?_
            unfold transEnergy
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun o' _ _ => hrn w o'
        _ = ENNReal.ofReal ((N : ℝ) ^ 2) * terminalMean χ M D₁ D₂ Db cc N c₀ τ T n := by
            unfold terminalMean
            rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hN0).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ ENNReal.ofReal ((N : ℝ) ^ 2) * ENNReal.ofReal ε₀ := by
            gcongr
            exact hε
        _ = ENNReal.ofReal ((N : ℝ) ^ 2 * ε₀) := (ENNReal.ofReal_mul hN0.le).symm
    set m := N / P with hm
    have hmP : (m : ℝ) * P = N := by
      rw [hm]
      exact_mod_cast Nat.div_mul_cancel hP
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hP) hP0
    have hcard : m * m ≤ O.card := ic_card_candSet hP0 hP c₀
    have hmm0 : ((m * m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hm1 hm1).ne'
    have h2 : ((m * m : ℕ) : ℝ≥0∞) * Y ≤
        ((m * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((P : ℝ) ^ 2 * ε₀) := by
      calc ((m * m : ℕ) : ℝ≥0∞) * Y ≤ (O.card : ℝ≥0∞) * Y := by
            gcongr
        _ ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * ε₀) := hsum
        _ = ((m * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((P : ℝ) ^ 2 * ε₀) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [← hmP]
            push_cast
            ring
    exact (ENNReal.mul_le_mul_iff_right hmm0 (ENNReal.natCast_ne_top _)).1 h2
  -- the pointwise bound and the count
  set Ob := O.filter fun o => (torusDist i o : ℝ) < 2 * h with hOb
  have hpt : ∀ᵐ w ∂μ, ENNReal.ofReal
      (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) (radialTest i h)) ≤
      ENNReal.ofReal (2 / h ^ 2) * ∑ o ∈ Ob, ENNReal.ofReal
        (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o v‖ ^ 2 * chordSq N o v) := by
    filter_upwards [hae] with w hw
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => hrn w o,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (ic_cut_pointwise P c₀ i hh0 w.1 w.2 hw.2 cc.E)
  have hc := ic_card_near hP0 hP c₀ i hh0
  have hq : 4 * h / P + 1 ≤ 5 * h / P := by
    rw [div_add_one hPr.ne', div_le_div_iff_of_pos_right hPr]
    linarith
  have hc' : (Ob.card : ℝ) ≤ (5 * h / P) ^ 2 :=
    hc.trans (pow_le_pow_left₀ (by positivity) hq 2)
  calc ∫⁻ w, ENNReal.ofReal
        (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) (radialTest i h)) ∂μ
      ≤ ∫⁻ w, ENNReal.ofReal (2 / h ^ 2) * ∑ o ∈ Ob, ENNReal.ofReal
        (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o v‖ ^ 2 * chordSq N o v) ∂μ :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (2 / h ^ 2) * ∑ o ∈ Ob, ∫⁻ w, ENNReal.ofReal
        (∑ v, ‖(scatMatrix (torusHam N w.1) w.2 cc.E 0 - 1) o v‖ ^ 2 * chordSq N o v) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun o _ => hrm o]
    _ ≤ ENNReal.ofReal (2 / h ^ 2) * ∑ _o ∈ Ob, ENNReal.ofReal ((P : ℝ) ^ 2 * ε₀) := by
        gcongr with o ho
        exact hrow o (Finset.mem_filter.1 ho).1
    _ = ENNReal.ofReal (2 / h ^ 2 * Ob.card * ((P : ℝ) ^ 2 * ε₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (50 * ε₀) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 2 / h ^ 2 * Ob.card * ((P : ℝ) ^ 2 * ε₀)
            ≤ 2 / h ^ 2 * (5 * h / P) ^ 2 * ((P : ℝ) ^ 2 * ε₀) := by gcongr
          _ = 50 * ε₀ := by
              field_simp
              ring

/-- The chain behind (46.3) [eq:KC5] with explicit constants: the probe insertion costs
`240 γ √M` in the energy, the pass of length `s_*` on `O \ R` grows the clipped energy by at
most `2`, and the terminal closure costs at most `N^{-10⁴}`. -/
private theorem ic_mask_main {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT →
      100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j → ∀ R ⊆ candSet N (candPeriod M) c₀,
      ∀ f : Site N → ℝ, (∀ u v, |f u - f v| ≤ 1) →
        ∫⁻ w, ENNReal.ofReal (dataEnergy (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) f)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n R ≤
          4 * ∫⁻ w, ENNReal.ofReal
              (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N (candPeriod M) c₀) +
          ENNReal.ofReal (480 * ((N : ℝ) ^ (-(2 : ℝ)) * Real.sqrt M) +
            (N : ℝ) ^ (-(10000 : ℝ))) := by
  have hK' := hK
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := hK'
  obtain ⟨D₂₀', c₁, -, hPG⟩ := pass_growth_eventually hK
  refine ⟨max D₂₀' (2 * C₀ + 5), fun D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  have hD₂a : D₂₀' ≤ D₂ := (le_max_left _ _).trans hD₂
  have hD₂b : 2 * C₀ + 5 ≤ D₂ := (le_max_right _ _).trans hD₂
  obtain ⟨M₁, hM₁⟩ := hPG D₂ hD₂a CT CN cκ Cκ 1 hCT hCN hcκ hCκ one_pos
  obtain ⟨M₂, hM₂⟩ := ic_probe_insert hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂b hDb
  obtain ⟨M₃, hM₃⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂b hDb
  obtain ⟨M₄, hM₄⟩ := scales_eventually 1 one_pos (1 / 10) (by norm_num) le_rfl
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  refine ⟨max (max M₁ M₂) (max (max M₃ M₄) (max M₅ 1)),
    fun M hM Y hY₁ hY₂ cc τ T n N _ hset c₀ i j hfree R hR f hf => ?_⟩
  have hM1 : M₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM2 : M₂ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM3 : M₃ ≤ M :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hM
  have hM4 : M₄ ≤ M :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hM
  have hM5 : M₅ ≤ M :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM
  have hM6 : 1 ≤ M :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM
  have hM0 : 0 < M := by linarith
  obtain ⟨hpg2, -, hpgD⟩ := hM₁ M hM1 Y hY₁ hY₂ cc τ T n N hset
  obtain ⟨-, -, -, -, -, -, -, hK9, -⟩ := hM₅ M hM5 Y hY₁ hY₂
  have hσA : markProb M ≤ shiftCut M := (hM₄ M hM4).1
  have hcell : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc) := hM₃ M hM3 cc hset.1
  obtain ⟨hτ0, hτ1, hT0, hPN, hs_ge⟩ := ic_setting_facts hM6 hCT hK9 hset
  obtain ⟨hadm, hn, -, -, -, hτ⟩ := hset
  set s := passTime M CT CN (trialMass M / Y) with hsdef
  set γ : ℝ := (N : ℝ) ^ (-(2 : ℝ)) with hγdef
  set O := candSet N (candPeriod M) c₀ with hOdef
  set B := O \ R with hBdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hL : 0 < Real.log (10 * (N : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  have hs0 : 0 < s := by linarith
  have hdisj : Disjoint R B := Finset.disjoint_sdiff
  have hRB : R ∪ B = O := Finset.union_sdiff_of_subset hR
  have hoff : ∀ x, (x = i ∨ x = j) → x ∉ O := by
    rintro x hx hxO
    have hfx := hfree x hxO
    have h0 : ∀ y : Site N, torusDist y y = 0 := fun y => by simp [torusDist, cyclicDist]
    rcases hx with rfl | rfl
    · have := hfx.1
      rw [h0] at this
      omega
    · have := hfx.2
      rw [h0] at this
      omega
  have hiB : i ∉ B := fun h => hoff i (Or.inl rfl) (Finset.sdiff_subset h)
  have hjB : j ∉ B := fun h => hoff j (Or.inr rfl) (Finset.sdiff_subset h)
  have hγ0 : 0 ≤ γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hstP : ∀ (A B' : Finset (Site N)) (u : ℝ), 0 ≤ u → ∀ c,
      IsProbabilityMeasure (stageStatus χ M τ T n A B' u c) ∧
        ∀ᵐ p ∂stageStatus χ M τ T n A B' u c, 0 ≤ p.1 :=
    fun A B' u hu c => stageStatus_prob hχ hM0 hτ0.le hτ1 hn hT0 A B' hu c
  have hμR : IsProbabilityMeasure (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n R) :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun c => (hstP R ∅ 0 le_rfl c).1
  have hμO : IsProbabilityMeasure (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O) :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun c => (hstP O ∅ 0 le_rfl c).1
  have hν : IsProbabilityMeasure (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n R B s) :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun c => (hstP R B s hs0.le c).1
  -- the clipped energy
  set F : Sample N → ℝ := fun w =>
    min ((N : ℝ) ^ 2) (dataEnergy (probedScat N cc.E γ i j w) f) with hFdef
  have hFm : Measurable F := haar_probedEnergy_measurable cc.E γ i j f
  have hDE0 : ∀ S : Matrix (Site N) (Site N) ℂ, 0 ≤ dataEnergy S f := fun S =>
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hF0 : ∀ w, 0 ≤ F w := fun w => le_min (by positivity) (hDE0 _)
  have hFV : ∀ w, F w ≤ (N : ℝ) ^ 2 := fun w => min_le_left _ _
  have hFi : ∀ (ρ : Measure (Sample N)) [IsFiniteMeasure ρ], Integrable F ρ := fun ρ _ =>
    Integrable.of_bound hFm.aestronglyMeasurable ((N : ℝ) ^ 2)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hF0 w)]; exact hFV w)
  -- the clip is inactive under the law of `S(R)`
  have hstep1 : ∫⁻ w, ENNReal.ofReal (dataEnergy (probedScat N cc.E γ i j w) f)
      ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n R =
      ENNReal.ofReal (∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n R) := by
    have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := inferInstance
    have hae : ∀ᵐ w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n R,
        (∀ z, 0 ≤ w.2 z) ∧ ∀ z, z ∉ O → w.2 z = 0 :=
      ic_exposed_ae N (cellSide M) (candPeriod M) c₀ M (markProb M) (Real.exp_pos _).le
        (stdCellLaw χ M D₁ D₂ Db cc) (maskStatus χ M τ T n R)
        (fun c => (hstP R ∅ 0 le_rfl c).1) (fun c => (hstP R ∅ 0 le_rfl c).2)
    rw [ofReal_integral_eq_lintegral_ofReal (hFi _) (ae_of_all _ hF0)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with w hw
    have ha : ∀ x, 0 ≤ (w.2 + probeVec i j γ) x := fun x =>
      add_nonneg (hw.1 x) (by unfold probeVec; split_ifs <;> linarith)
    have hle : dataEnergy (probedScat N cc.E γ i j w) f ≤ (N : ℝ) ^ 2 :=
      ic_dataEnergy_le w.1 _ ha cc.E f hf
    change ENNReal.ofReal (dataEnergy (probedScat N cc.E γ i j w) f) =
      ENNReal.ofReal (min ((N : ℝ) ^ 2) (dataEnergy (probedScat N cc.E γ i j w) f))
    rw [min_eq_right hle]
  -- the terminal closure as a composition of laws
  obtain ⟨-, hbind⟩ := passes_law hχ hM0 hPN D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 R B hdisj hs0.le
  have hpt : ∀ b, IsProbabilityMeasure (pieceTrunc χ (shiftCut M) b) := fun b =>
    ic_shiftLaw_prob hχ (Real.rpow_pos_of_pos hM0 _) _
  have hκm := ic_closeSample_meas (pieceTrunc χ (shiftCut M)) M τ n B
  have hκP : ∀ w, IsProbabilityMeasure (closeSample (pieceTrunc χ (shiftCut M)) M τ n B w) :=
    fun w => ic_closeSample_prob _ M τ n B w
  set I : Sample N → ℝ := fun w => ∫ v, F v ∂closeSample (pieceTrunc χ (shiftCut M)) M τ n B w
    with hIdef
  have hI : ∀ w, I w = (∫⁻ v, ENNReal.ofReal (F v)
      ∂closeSample (pieceTrunc χ (shiftCut M)) M τ n B w).toReal := fun w =>
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable
  have hIm : Measurable I := by
    have e : I = fun w => (∫⁻ v, ENNReal.ofReal (F v)
        ∂closeSample (pieceTrunc χ (shiftCut M)) M τ n B w).toReal := funext hI
    rw [e]
    exact ((Measure.measurable_lintegral hFm.ennreal_ofReal).comp hκm).ennreal_toReal
  have hI0 : ∀ w, 0 ≤ I w := fun w => integral_nonneg hF0
  have hIV : ∀ w, I w ≤ (N : ℝ) ^ 2 := fun w => by
    have := hκP w
    calc I w ≤ ∫ _v, (N : ℝ) ^ 2 ∂closeSample (pieceTrunc χ (shiftCut M)) M τ n B w :=
          integral_mono (hFi _) (integrable_const _) hFV
      _ = (N : ℝ) ^ 2 := by simp
  have hIi : Integrable I (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n R B s) :=
    Integrable.of_bound hIm.aestronglyMeasurable ((N : ℝ) ^ 2)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hI0 w)]; exact hIV w)
  have hstep2 : ENNReal.ofReal (∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n R) =
      ENNReal.ofReal (∫ w, I w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n R B s) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hFi _) (ae_of_all _ hF0),
      ofReal_integral_eq_lintegral_ofReal hIi (ae_of_all _ hI0), ← hbind,
      Measure.lintegral_bind hκm.aemeasurable hFm.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun w => ?_
    have := hκP w
    exact (ofReal_integral_eq_lintegral_ofReal (hFi _) (ae_of_all _ hF0)).symm
  -- the terminal cost
  have hH := terminal_haar_energy hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 R B hdisj hs0.le cc.E γ
    hγ0 i j hiB hjB f hf
  have htc := terminal_cost hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT0 R B hdisj hs0.le hFm
    (K := (N : ℝ) ^ 2) (fun w => by rw [abs_of_nonneg (hF0 w)]; exact hFV w) hH
    (g := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have htc' : ∫ w, I w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n R B s ≤
      ∫ w, F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n R B s +
        3 * (N : ℝ) ^ 2 * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M := by
    simpa only [one_mul] using htc
  have herr : 3 * (N : ℝ) ^ 2 * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M ≤
      (N : ℝ) ^ (-(10000 : ℝ)) := by
    have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM0 _
    have hσ : 0 ≤ markProb M := (Real.exp_pos _).le
    have hBc : (B.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [← ic_card_site]
      exact_mod_cast Finset.card_le_univ B
    have hσ1 : markProb M / shiftCut M ≤ 1 := (div_le_one hA).2 hσA
    have he : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have h1 : (B.card : ℝ) * (markProb M / shiftCut M) ≤ (N : ℝ) ^ 2 * 1 :=
      mul_le_mul hBc hσ1 (div_nonneg hσ hA.le) (by positivity)
    rw [hτ]
    calc 3 * (N : ℝ) ^ 2 * B.card * markProb M * (Real.exp (-s) + Real.exp (-s)) / shiftCut M
        = 6 * (N : ℝ) ^ 2 * Real.exp (-s) * ((B.card : ℝ) * (markProb M / shiftCut M)) := by
          field_simp
          ring
      _ ≤ 6 * (N : ℝ) ^ 2 * Real.exp (-s) * ((N : ℝ) ^ 2 * 1) := by gcongr
      _ = 6 * (N : ℝ) ^ 4 * Real.exp (-s) := by ring
      _ ≤ (N : ℝ) ^ (-(10000 : ℝ)) := ic_err_le hN1 hs_ge
  -- the pass on `O \ R`
  have hpg := (hpgD c₀ i j hfree R B hdisj s hs0.le le_rfl 0 (by simp)).1 f hf
  simp only [redheffer_zero] at hpg
  rw [hRB] at hpg
  have hpg' : ∫ w, F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n R B s ≤
      2 * ∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O := by
    have hO0 : 0 ≤ ∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O := integral_nonneg hF0
    calc ∫ w, F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n R B s
        ≤ Real.exp (4 * Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) * s) *
          ∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O := hpg
      _ ≤ 2 * ∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O :=
          mul_le_mul_of_nonneg_right hpg2 hO0
  -- the probe insertion
  have hPI := hM₂ M hM2 cc hadm N hPN c₀ (maskStatus χ M τ T n O)
    (fun c => (hstP O ∅ 0 le_rfl c).1) (fun c => (hstP O ∅ 0 le_rfl c).2) i j hfree γ cc.E hγ0
  have hHSm : Measurable fun w : Sample N => ENNReal.ofReal (∑ u, ∑ v,
      ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) cc.E 0 -
        scatMatrix (torusHam N w.1) w.2 cc.E 0) u v‖ ^ 2) := by
    have hm := ic_hs_meas (N := N) (probeVec i j γ) 0 cc.E 0 0
    simp only [add_zero] at hm
    exact ENNReal.measurable_ofReal.comp hm
  have hstep5 : ENNReal.ofReal (∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O) ≤
      2 * ∫⁻ w, ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f)
          ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O +
        2 * ENNReal.ofReal (120 * γ * Real.sqrt M) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hFi _) (ae_of_all _ hF0)]
    calc ∫⁻ w, ENNReal.ofReal (F w) ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O
        ≤ ∫⁻ w, (2 * ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f) +
          2 * ENNReal.ofReal (∑ u, ∑ v,
            ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) cc.E 0 -
              scatMatrix (torusHam N w.1) w.2 cc.E 0) u v‖ ^ 2))
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O := by
          refine lintegral_mono fun w => ?_
          have h1 := ic_dataEnergy_tri
            (scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) cc.E 0)
            (scatMatrix (torusHam N w.1) w.2 cc.E 0) f hf
          have hHS0 : 0 ≤ ∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) cc.E 0 -
              scatMatrix (torusHam N w.1) w.2 cc.E 0) u v‖ ^ 2 :=
            Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
          have h2 : F w ≤ 2 * dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f +
              2 * ∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) cc.E 0 -
                scatMatrix (torusHam N w.1) w.2 cc.E 0) u v‖ ^ 2 :=
            (min_le_right _ _).trans h1
          calc ENNReal.ofReal (F w) ≤ ENNReal.ofReal
                (2 * dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f +
                2 * ∑ u, ∑ v, ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) cc.E 0 -
                  scatMatrix (torusHam N w.1) w.2 cc.E 0) u v‖ ^ 2) :=
                ENNReal.ofReal_le_ofReal h2
            _ = _ := by
                have hD0 := hDE0 (scatMatrix (torusHam N w.1) w.2 cc.E 0)
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by norm_num),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ = 2 * ∫⁻ w, ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O +
          2 * ∫⁻ w, ENNReal.ofReal (∑ u, ∑ v,
            ‖(scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) cc.E 0 -
              scatMatrix (torusHam N w.1) w.2 cc.E 0) u v‖ ^ 2)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O := by
          rw [lintegral_add_right _ (hHSm.const_mul 2), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := by
          gcongr
          exact hPI
  -- the chain
  have hO0 : 0 ≤ ∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O := integral_nonneg hF0
  have hNe : 0 ≤ (N : ℝ) ^ (-(10000 : ℝ)) := by positivity
  have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (120 * γ * Real.sqrt M) =
      ENNReal.ofReal (240 * (γ * Real.sqrt M)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have e4 : (2 : ℝ≥0∞) * ENNReal.ofReal (240 * (γ * Real.sqrt M)) =
      ENNReal.ofReal (480 * (γ * Real.sqrt M)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  calc ∫⁻ w, ENNReal.ofReal (dataEnergy (probedScat N cc.E γ i j w) f)
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n R
      = ENNReal.ofReal (∫ w, I w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n R B s) :=
        hstep1.trans hstep2
    _ ≤ ENNReal.ofReal (2 * ∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O +
          (N : ℝ) ^ (-(10000 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        linarith
    _ = 2 * ENNReal.ofReal (∫ w, F w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O) +
          ENNReal.ofReal ((N : ℝ) ^ (-(10000 : ℝ))) := by
        rw [ENNReal.ofReal_add (by positivity) hNe, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
    _ ≤ 2 * (2 * ∫⁻ w, ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O +
          2 * ENNReal.ofReal (120 * γ * Real.sqrt M)) +
          ENNReal.ofReal ((N : ℝ) ^ (-(10000 : ℝ))) := by
        gcongr
    _ = 4 * ∫⁻ w, ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O +
          ENNReal.ofReal (480 * (γ * Real.sqrt M) + (N : ℝ) ^ (-(10000 : ℝ))) := by
        rw [e2, mul_add, e4, ENNReal.ofReal_add (by positivity) hNe, ← mul_assoc]
        norm_num
        ring

end Chain

/-- (46.3): for a deterministic mask `R ⊂ O` and data `f` of diameter at most one,
`E Q_{S(R)}(f) ≤ C E Q_{S(T)}(f|_O) + C γ √M + C N^{-100B}`, `Q_S = dataEnergy S / 2`. -/
theorem mask_energy {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT →
      100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j → ∀ R ⊆ candSet N (candPeriod M) c₀,
      ∀ f : Site N → ℝ, (∀ u v, |f u - f v| ≤ 1) →
        ∫⁻ w, ENNReal.ofReal (dataEnergy (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w) f)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n R ≤
          ENNReal.ofReal C₁ * ∫⁻ w, ENNReal.ofReal
              (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) f)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N (candPeriod M) c₀) +
          ENNReal.ofReal (C₁ * ((N : ℝ) ^ (-(2 : ℝ)) * Real.sqrt M +
            (N : ℝ) ^ (-(10000 : ℝ)))) := by
  obtain ⟨D₂₀, hD⟩ := ic_mask_main hK
  refine ⟨500, by norm_num, D₂₀, fun D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hD D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ
  refine ⟨M₀, fun M hM Y hY₁ hY₂ cc τ T n N _ hset c₀ i j hfree R hR f hf => ?_⟩
  refine (hM₀ M hM Y hY₁ hY₂ cc τ T n N hset c₀ i j hfree R hR f hf).trans ?_
  have hγ : 0 ≤ (N : ℝ) ^ (-(2 : ℝ)) * Real.sqrt M := by positivity
  have hNe : 0 ≤ (N : ℝ) ^ (-(10000 : ℝ)) := by positivity
  have h4 : (4 : ℝ≥0∞) ≤ ENNReal.ofReal 500 := by
    rw [← ENNReal.ofReal_ofNat 4]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine add_le_add (mul_le_mul_left h4 _) (ENNReal.ofReal_le_ofReal ?_)
  nlinarith

/-- (46.2): under (41.1),
`E 𝒰² ≤ C ε₀ + C γ √M + C N^{-100B}`, `𝒰 = ‖S⁺_{X, Z ∪ {j}}‖_HS`, `X = {i} ∪ P'`,
`S⁺ = S(P' ∪ Z)`, with `C` absolute. -/
theorem inner_cut {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ ε₀ : ℝ, 0 < ε₀ →
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      TerminalSmall χ M D₁ D₂ Db cc N c₀ τ T n ε₀ →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
        ∫⁻ w, ENNReal.ofReal (∑ x ∈ insert i P', ∑ y ∈ insert j (annulus (candPeriod M) c₀ i h),
            ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x y‖ ^ 2)
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h) ≤
          ENNReal.ofReal (C₂ * (ε₀ + (N : ℝ) ^ (-(2 : ℝ)) * Real.sqrt M +
            (N : ℝ) ^ (-(10000 : ℝ)))) := by
  obtain ⟨D₂₀, hD⟩ := ic_mask_main hK
  have hχ : IsShiftCutoff χ := hK.1
  refine ⟨500, by norm_num, D₂₀, fun D₂ hD₂ ε₀ hε₀ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hD D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  refine ⟨max M₀ (max M₅ 200), fun M hM Y hY₁ hY₂ cc τ T n N _ hset c₀ i j hfree hsmall h
    hh1 hh2 hh3 P' hP' => ?_⟩
  have hMa : M₀ ≤ M := (le_max_left _ _).trans hM
  have hMb : M₅ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMc : 200 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : 0 < M := by linarith
  have hmain := hM₀ M hMa Y hY₁ hY₂ cc τ T n N hset c₀ i j hfree
  obtain ⟨-, -, -, -, hM4, -, -, hK9, -⟩ := hM₅ M hMb Y hY₁ hY₂
  obtain ⟨hτ0, hτ1, hT0, hPN, -⟩ := ic_setting_facts (by linarith) hCT hK9 hset
  obtain ⟨-, hn, -, hN, -, -⟩ := hset
  rw [← hN] at hM4
  set O := candSet N (candPeriod M) c₀ with hOdef
  set Z := annulus (candPeriod M) c₀ i h with hZdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hh1
  have hPh : (candPeriod M : ℝ) ≤ h := (ic_period_le hMc hM4).trans hh1
  have hR : P' ∪ Z ⊆ O := Finset.union_subset (fun x hx => (Finset.mem_inter.1 (hP' hx)).1)
    (Finset.filter_subset _ _)
  have hr01 : ∀ v, 0 ≤ radialTest i h v ∧ radialTest i h v ≤ 1 := fun v =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hf : ∀ u v, |radialTest i h u - radialTest i h v| ≤ 1 := fun u v => by
    rw [abs_le]
    constructor <;> linarith [hr01 u, hr01 v]
  have hm := hmain (P' ∪ Z) hR (radialTest i h) hf
  -- `𝒰²` is part of the energy of the radial test
  have hX : ∀ x ∈ insert i P', radialTest i h x = 1 := by
    intro x hx
    refine (radialTest_spec i hh0 x).1 ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      rw [h0]
      simpa using hh0.le
    · exact (Finset.mem_filter.1 (Finset.mem_inter.1 (hP' hx)).2).2
  have hY : ∀ y ∈ insert j Z, radialTest i h y = 0 := by
    intro y hy
    refine (radialTest_spec i hh0 y).2 ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · linarith
    · exact (Finset.mem_filter.1 hy).2.1
  have hU : ∀ w, ENNReal.ofReal (∑ x ∈ insert i P', ∑ y ∈ insert j Z,
      ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x y‖ ^ 2) ≤
      ENNReal.ofReal (dataEnergy (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w)
        (radialTest i h)) := by
    intro w
    refine ENNReal.ofReal_le_ofReal ?_
    set S := probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w
    calc ∑ x ∈ insert i P', ∑ y ∈ insert j Z, ‖S x y‖ ^ 2
        = ∑ x ∈ insert i P', ∑ y ∈ insert j Z,
            ‖S x y‖ ^ 2 * (radialTest i h x - radialTest i h y) ^ 2 :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
            rw [hX x hx, hY y hy]
            ring
      _ ≤ ∑ x ∈ insert i P', ∑ y, ‖S x y‖ ^ 2 * (radialTest i h x - radialTest i h y) ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun y _ _ => by positivity
      _ ≤ ∑ x, ∑ y, ‖S x y‖ ^ 2 * (radialTest i h x - radialTest i h y) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
            Finset.sum_nonneg fun y _ => by positivity
      _ = dataEnergy S (radialTest i h) := rfl
  -- the fully closed energy under (41.1)
  have hstP : ∀ c, IsProbabilityMeasure (maskStatus χ M τ T n O c) ∧
      ∀ᵐ p ∂maskStatus χ M τ T n O c, 0 ≤ p.1 := fun c =>
    stageStatus_prob hχ hM0 hτ0.le hτ1 hn hT0 O ∅ le_rfl c
  have hc₀ : c₀ ∈ O := by simp [hOdef, candSet]
  have : IsProbabilityMeasure (clockStatus χ (shiftCut M) (markProb M) τ n T) := by
    have := (hstP c₀).1
    simpa [maskStatus, stageStatus, hc₀] using this
  have hT := ic_terminal_energy hM0 D₁ D₂ Db cc hPN c₀ i τ T n (fun c => (hstP c).1)
    (fun c => (hstP c).2) hsmall hε₀.le hPh
  have hγ : 0 ≤ (N : ℝ) ^ (-(2 : ℝ)) * Real.sqrt M := by positivity
  have hNe : 0 ≤ (N : ℝ) ^ (-(10000 : ℝ)) := by positivity
  calc ∫⁻ w, ENNReal.ofReal (∑ x ∈ insert i P', ∑ y ∈ insert j Z,
        ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x y‖ ^ 2)
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Z)
      ≤ ∫⁻ w, ENNReal.ofReal (dataEnergy (probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w)
          (radialTest i h)) ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Z) :=
        lintegral_mono hU
    _ ≤ 4 * ∫⁻ w, ENNReal.ofReal
          (dataEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) (radialTest i h))
          ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n O +
        ENNReal.ofReal (480 * ((N : ℝ) ^ (-(2 : ℝ)) * Real.sqrt M) +
          (N : ℝ) ^ (-(10000 : ℝ))) := hm
    _ ≤ 4 * ENNReal.ofReal (50 * ε₀) + ENNReal.ofReal (480 * ((N : ℝ) ^ (-(2 : ℝ)) *
          Real.sqrt M) + (N : ℝ) ^ (-(10000 : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (200 * ε₀ + (480 * ((N : ℝ) ^ (-(2 : ℝ)) * Real.sqrt M) +
          (N : ℝ) ^ (-(10000 : ℝ)))) := by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith

end Anderson2D.Comparison
