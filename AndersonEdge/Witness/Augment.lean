module

public import AndersonEdge.Lower.FirstNormBasis
public import Anderson2D.Return.PathDet
public import Anderson2D.Flow.Root

/-!
# The augmented matrices at the anchor

§41.3 [inw:35.3] with §40 [sec:det]: the columns `P₊` of the varied sites and of the appended
coordinates, the compression of `C₊ = P₊ᵀGP₊` to the varied sites, the Ward identity
`B₊*B₊ = Im C₊` for `B₊ = R_βGP₊`, the least singular value from a lower bound of the form, and the
frames of the lists on the varied sites.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.TwoGauss AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The columns `P₊` of §41.3 [inw:35.3]: the unit columns at the varied sites `s`, then the
appended columns `Q`. -/
def augCols {V : Type*} [DecidableEq V] {n r₀ : ℕ} (s : Fin n → V) (Q : Matrix V (Fin r₀) ℝ) :
    Matrix V (Fin (n + r₀)) ℝ :=
  Matrix.of fun x => Fin.append (fun j => if x = s j then 1 else 0) (Q x)

/-- The compression of `C₊ = P₊ᵀGP₊` to the varied sites is `G` at the varied sites,
§41.3 [inw:35.3]. -/
theorem augment_core {V : Type*} [Fintype V] [DecidableEq V] {n r₀ : ℕ} (G : Matrix V V ℂ)
    (s : Fin n → V) (Q : Matrix V (Fin r₀) ℝ) :
    coreC (((augCols s Q).map Complex.ofReal)ᵀ * G * (augCols s Q).map Complex.ofReal) =
      Matrix.of fun i j => G (s i) (s j) := by
  have h : ∀ (x : V) (k : Fin n), (augCols s Q).map Complex.ofReal x (Fin.castAdd r₀ k) =
      if x = s k then 1 else 0 := fun x k => by
    simp [augCols, Fin.append_left, apply_ite Complex.ofReal]
  ext i j
  simp only [coreC, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, h]
  simp

/-- **The Ward identity for the augmented maps**, §41.3 [inw:35.3]: for the resolvent of a
Hermitian pencil with a positive field and any real columns `P`, `B₊ = R_βGP` has
`B₊*B₊ = (2i)⁻¹(C₊ − C₊*)` with `C₊ = PᵀGP`, the hypothesis of `augmented_norms`. -/
theorem augment_ward {l r : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (P : Matrix (Site l) (Fin r) ℝ) :
    (Rmat d * d.G * P.map Complex.ofReal)ᴴ * (Rmat d * d.G * P.map Complex.ofReal) =
      (2 * Complex.I)⁻¹ • (((P.map Complex.ofReal)ᵀ * d.G * P.map Complex.ofReal) -
        ((P.map Complex.ofReal)ᵀ * d.G * P.map Complex.ofReal)ᴴ) := by
  have hPh : (P.map Complex.ofReal)ᴴ = (P.map Complex.ofReal)ᵀ := by
    ext i j
    simp
  have hA : (H - diagonal fun z => (E : ℂ) + (d.β : ℂ) * d.ν z) * d.G = 1 := by
    rw [← root_pencil_eq, hG]
    exact Matrix.mul_nonsing_inv _ hdet
  have hR : (Rmat d)ᴴ * Rmat d =
      diagonal fun z => (((E : ℂ) + (d.β : ℂ) * d.ν z).im : ℂ) := by
    rw [Rmat, diagonal_conjTranspose, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun z => ?_)
    have h0 : 0 ≤ d.β * d.y z := mul_nonneg hβ.le (hy z).le
    have e : ((E : ℂ) + (d.β : ℂ) * d.ν z).im = d.β * d.y z := by simp [RespData.y]
    rw [e, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h0]
  have hI : (imaginaryPart d.G : Matrix (Site l) (Site l) ℂ) =
      (2 * Complex.I)⁻¹ • (d.G - d.Gᴴ) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose]
    ext a b
    simp
    ring
  have hW := Anderson2D.Ward.imaginaryPart_sub_diagonal hH hA
  rw [← hR, hI] at hW
  have e1 : (Rmat d * d.G * P.map Complex.ofReal)ᴴ * (Rmat d * d.G * P.map Complex.ofReal) =
      (P.map Complex.ofReal)ᵀ * (d.Gᴴ * ((Rmat d)ᴴ * Rmat d) * d.G) * P.map Complex.ofReal := by
    simp only [conjTranspose_mul, hPh, Matrix.mul_assoc]
  have e2 : ((P.map Complex.ofReal)ᵀ * d.G * P.map Complex.ofReal)ᴴ =
      (P.map Complex.ofReal)ᵀ * d.Gᴴ * P.map Complex.ofReal := by
    rw [← hPh]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e1, e2, ← hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- The least singular value is at least `s` if `‖Mf‖ ≥ s‖f‖` for every `f`, §41.3 [inw:35.3]: the
Gram bound of (40.1) [eq:D12] from the form bound of (43.1) [eq:L43]. -/
theorem sv_of_lower {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) {s : ℝ} (hs : 0 ≤ s) (hk : 0 < k)
    (h : ∀ f : EuclideanSpace ℂ (Fin k), s * ‖f‖ ≤ ‖toEuclideanLin M f‖) : s ≤ sv M (k - 1) := by
  obtain ⟨W, hW, hle⟩ := singularValues_exists_le (toEuclideanLin M) (k - 1)
  have hne : W ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot, finrank_euclideanSpace_fin] at hW
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact le_of_mul_le_mul_right ((h v).trans (hle v hv)) (norm_pos_iff.2 hv0)

/-- The frame of a list on the varied sites, §41.3 [inw:35.3]: a real orthonormal frame `V` of a
list placed by an embedding `e` is an orthonormal frame supported on the image of `e`. -/
theorem frame_embed {n q k : ℕ} (e : Fin q ↪ Fin n) (V : Matrix (Fin q) (Fin k) ℝ)
    (hV : Vᵀ * V = 1) :
    IsFrame (Matrix.of fun i a => ∑ j, if e j = i then (V j a : ℂ) else 0)
      (Finset.univ.map e) := by
  have hval : ∀ (j : Fin q) (a : Fin k),
      (∑ j', if e j' = e j then (V j' a : ℂ) else 0) = (V j a : ℂ) := fun j a => by
    simp [e.injective.eq_iff]
  have hzero : ∀ i ∉ Finset.univ.map e, ∀ a : Fin k,
      (∑ j, if e j = i then (V j a : ℂ) else 0) = 0 := fun i hi a =>
    Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun h => hi (Finset.mem_map.2 ⟨j, Finset.mem_univ j, h⟩)
  refine ⟨?_, hzero⟩
  ext a b
  have hab : ∑ j, V j a * V j b = if a = b then (1 : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hV a) b
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
    (fun i _ hi => by simp [hzero i hi]), Finset.sum_map]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hval, Complex.star_def,
    Complex.conj_ofReal]
  rw [Matrix.one_apply]
  simpa [apply_ite Complex.ofReal] using congrArg Complex.ofReal hab

end AndersonEdge
