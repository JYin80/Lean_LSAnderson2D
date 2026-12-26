module

public import AndersonEdge.Witness.Extension

/-!
# The replaced vector in one chart

§41.2 [inw:35.2]: in a varied chart the vector `w` solves the native equation `Aw = Bg + f` with
the exterior values `g` and the source `f`; the replaced vector `w̄ = A'⁻¹Bg` is the real
homogeneous extension of the same exterior values for the pencil of the anchor with the point
shift. Its interior bound, the flux and the center value against those of `w`.
-/

@[expose] public section

open Matrix
open AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β]

/-- The real matrix as a complex one. -/
abbrev cmat {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ := A.map Complex.ofReal

/-- The complex copy of a product of real matrices is the product of the complex copies. -/
private lemma cmat_prod {ι κ μ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ) :
    cmat (M * N) = cmat M * cmat N :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- A row of a real matrix applied to a complex vector bounded by `G` has modulus at most `G`
times the first norm of the row. -/
private lemma norm_cmat_mulVec_le {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) {g : κ → ℂ}
    {G : ℝ} (hg : ∀ e, ‖g e‖ ≤ G) (x : ι) : ‖(cmat M *ᵥ g) x‖ ≤ (∑ e, |M x e|) * G := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg e) (abs_nonneg _)

/-- If the rows of `|M|` sum to at most `c`, the transpose of `M` has norm at most `c` from the
first norm to the first norm. -/
private lemma sum_norm_cmat_transpose_le {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    (f : ι → ℂ) {c : ℝ} (hM : ∀ x, ∑ e, |M x e| ≤ c) :
    ∑ e, ‖(cmat Mᵀ *ᵥ f) e‖ ≤ c * ∑ x, ‖f x‖ := by
  have h : ∀ e, ‖(cmat Mᵀ *ᵥ f) e‖ ≤ ∑ x, |M x e| * ‖f x‖ := by
    intro e
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (Finset.sum_le_sum fun e _ => h e).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- The solution of `Aw = Bg + f` is `A⁻¹Bg + A⁻¹f`. -/
private lemma cmat_solve {A : Matrix σ σ ℝ} {B : Matrix σ β ℝ} {w f : σ → ℂ} {g : β → ℂ}
    (hA : IsUnit A.det) (hw : cmat A *ᵥ w = cmat B *ᵥ g + f) :
    w = cmat (A⁻¹ * B) *ᵥ g + cmat A⁻¹ *ᵥ f := by
  have h1 : cmat A⁻¹ * cmat A = 1 := by
    rw [← cmat_prod, Matrix.nonsing_inv_mul A hA]
    exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  calc w = (cmat A⁻¹ * cmat A) *ᵥ w := by rw [h1, Matrix.one_mulVec]
    _ = cmat A⁻¹ *ᵥ (cmat B *ᵥ g + f) := by rw [← Matrix.mulVec_mulVec, hw]
    _ = cmat (A⁻¹ * B) *ᵥ g + cmat A⁻¹ *ᵥ f := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, cmat_prod]

omit [Fintype β] in
/-- For symmetric `A` the transpose of the extension `A⁻¹B` is `BᵀA⁻¹`. -/
private lemma transpose_inv_mul {A : Matrix σ σ ℝ} (B : Matrix σ β ℝ) (hsymm : Aᵀ = A) :
    (A⁻¹ * B)ᵀ = Bᵀ * A⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hsymm]

/-- **The interior of the replaced vector**, §41.2 [inw:35.2]: if the rows of `|A'⁻¹B|` sum to at
most `2`, then `|A'⁻¹Bg| ≤ 2 max|g|`. -/
theorem replace_interior {A' : Matrix σ σ ℝ} {B : Matrix σ β ℝ} {G : ℝ} (g : β → ℂ)
    (hE : ∀ x, ∑ e, |(A'⁻¹ * B) x e| ≤ 2) (hG : 0 ≤ G) (hg : ∀ e, ‖g e‖ ≤ G) (x : σ) :
    ‖(cmat (A'⁻¹ * B) *ᵥ g) x‖ ≤ 2 * G :=
  (norm_cmat_mulVec_le _ hg x).trans (mul_le_mul_of_nonneg_right (hE x) hG)

/-- **The flux of the replaced vector**, §41.2 [inw:35.2]: for `Aw = Bg + f` with `A` invertible and
the rows of `|A⁻¹B|` at most `2`, the boundary fluxes `Bᵀw` and `BᵀA'⁻¹Bg` differ in first norm
by at most `(Σ|S_A − S_{A'}|)max|g| + 2‖f‖₁`, with the boundary matrices `S = BᵀA⁻¹B`. -/
theorem replace_flux {A A' : Matrix σ σ ℝ} {B : Matrix σ β ℝ} {G : ℝ} (w f : σ → ℂ) (g : β → ℂ)
    (hA : IsUnit A.det) (hsymm : Aᵀ = A) (hE : ∀ x, ∑ e, |(A⁻¹ * B) x e| ≤ 2) (hG : 0 ≤ G)
    (hg : ∀ e, ‖g e‖ ≤ G) (hw : cmat A *ᵥ w = cmat B *ᵥ g + f) :
    ∑ e, ‖(cmat Bᵀ *ᵥ w) e - (cmat (schurS B A') *ᵥ g) e‖ ≤
      (∑ e, ∑ e', |schurS B A e e' - schurS B A' e e'|) * G + 2 * ∑ x, ‖f x‖ := by
  have hflux : cmat Bᵀ *ᵥ w = cmat (schurS B A) *ᵥ g + cmat (A⁻¹ * B)ᵀ *ᵥ f := by
    conv_lhs => rw [cmat_solve hA hw]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← cmat_prod, ← cmat_prod,
      transpose_inv_mul B hsymm, schurS, Matrix.mul_assoc]
  have hsub : cmat (schurS B A - schurS B A') = cmat (schurS B A) - cmat (schurS B A') :=
    Matrix.map_sub _ Complex.ofReal_sub _ _
  have hsplit : ∀ e, (cmat Bᵀ *ᵥ w) e - (cmat (schurS B A') *ᵥ g) e =
      (cmat (schurS B A - schurS B A') *ᵥ g) e + (cmat (A⁻¹ * B)ᵀ *ᵥ f) e := by
    intro e
    rw [hflux, hsub, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply]
    ring
  calc ∑ e, ‖(cmat Bᵀ *ᵥ w) e - (cmat (schurS B A') *ᵥ g) e‖
      ≤ ∑ e, (‖(cmat (schurS B A - schurS B A') *ᵥ g) e‖ + ‖(cmat (A⁻¹ * B)ᵀ *ᵥ f) e‖) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [hsplit e]
        exact norm_add_le _ _
    _ = (∑ e, ‖(cmat (schurS B A - schurS B A') *ᵥ g) e‖) +
        ∑ e, ‖(cmat (A⁻¹ * B)ᵀ *ᵥ f) e‖ := Finset.sum_add_distrib
    _ ≤ (∑ e, ∑ e', |schurS B A e e' - schurS B A' e e'|) * G + 2 * ∑ x, ‖f x‖ := by
        refine add_le_add ?_ (sum_norm_cmat_transpose_le _ f hE)
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun e _ => norm_cmat_mulVec_le _ hg e

/-- **The center value**, §41.2 [inw:35.2]: with `w` as above, the value at the center `o` of `w` is
`m` times that of the replaced vector up to `(Σ_e|v_A(e) − m v_{A'}(e)|)max|g| + |(A⁻¹f)(o)|`, with
the center rows `v = BᵀA⁻¹e_o` of (39.2) [eq:D9] and any real multiplier `m`. -/
theorem replace_center {A A' : Matrix σ σ ℝ} {B : Matrix σ β ℝ} {G : ℝ} (m : ℝ) (w f : σ → ℂ)
    (g : β → ℂ) (o : σ) (hA : IsUnit A.det) (hsymm : Aᵀ = A) (hsymm' : A'ᵀ = A') (hG : 0 ≤ G)
    (hg : ∀ e, ‖g e‖ ≤ G) (hw : cmat A *ᵥ w = cmat B *ᵥ g + f) :
    ‖w o - (m : ℂ) * (cmat (A'⁻¹ * B) *ᵥ g) o‖ ≤
      (∑ e, |schurV B A o e - m * schurV B A' o e|) * G + ‖(cmat A⁻¹ *ᵥ f) o‖ := by
  have hrow : ∀ {C : Matrix σ σ ℝ}, Cᵀ = C → ∀ e, schurV B C o e = (C⁻¹ * B) o e := by
    intro C hC e
    rw [schurV, ← transpose_inv_mul B hC, Matrix.transpose_apply]
  have hsplit : w o - (m : ℂ) * (cmat (A'⁻¹ * B) *ᵥ g) o =
      (cmat (A⁻¹ * B - m • (A'⁻¹ * B)) *ᵥ g) o + (cmat A⁻¹ *ᵥ f) o := by
    have hsub : cmat (A⁻¹ * B - m • (A'⁻¹ * B)) =
        cmat (A⁻¹ * B) - (m : ℂ) • cmat (A'⁻¹ * B) := by
      ext x e
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_mul]
    conv_lhs => rw [cmat_solve hA hw]
    rw [hsub, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_cmat_mulVec_le _ hg o).trans_eq ?_
  simp only [hrow hsymm, hrow hsymm', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

end AndersonEdge
