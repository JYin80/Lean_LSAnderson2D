module

public import Anderson2D.ListTests.Geometry
public import Anderson2D.Stage.ConjPassiveCol
public import AndersonEdge.Assembly.Late
public import AndersonEdge.Assembly.Path
public import AndersonEdge.Assembly.PathRows
public import AndersonEdge.Common.HostCharts
public import AndersonEdge.Jump.Kernel
public import AndersonEdge.Restoration.PathForms
public import AndersonEdge.Returns.FrozenDecay
public import AndersonEdge.Witness.Algebra
public import AndersonEdge.Witness.Anchor
public import AndersonEdge.Witness.Border
public import AndersonEdge.Witness.Column
public import AndersonEdge.Witness.Lists
public import AndersonEdge.Witness.Native
public import AndersonEdge.Witness.Replace
public import AndersonEdge.Witness.Rows

/-!
# The transfer of a late failure at one level of the path

§41 [sec:witness] on the path. §41.1 [inw:35.1]: the normalized column of a failed late test, and a
list of `k_*` separated labels on which it is not small. §41.2 [inw:35.2]: the replacement of the
column on the squares of the varied labels, and its equation (41.3) [eq:D18] at the anchor of a
section. §41.3 [inw:35.3]: the event (40.2) [eq:D13] for the matrices of the anchor, and the
hypotheses of §40 [sec:det]. The last section fixes the constants and gives the transfer at
one late level of the path.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.TwoGauss AndersonEdge.Lower

namespace AndersonEdge

/-! ### The event from the equation at the anchor -/

/-- The Euclidean length of a vector on the sites is the root of `l2sq`. -/
private lemma site_l2 {l : ℕ} [NeZero l] (v : Site l → ℂ) :
    ‖WithLp.toLp 2 v‖ = √(l2sq v) := by
  rw [EuclideanSpace.norm_eq]; rfl

/-- The triangle inequality for the root of `l2sq`. -/
private lemma site_l2_sub {l : ℕ} [NeZero l] (v w : Site l → ℂ) :
    √(l2sq (v - w)) ≤ √(l2sq v) + √(l2sq w) := by
  rw [← site_l2, ← site_l2, ← site_l2]
  exact norm_sub_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

/-- The Euclidean length is at most the first norm. -/
private lemma site_norm_le_sum {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

/-- The augmented matrix `B₊ = R_βGP₊` with its rows numbered. -/
def site_rows {l N : ℕ} [NeZero l] (d : RespData l) (P : Matrix (Site l) (Fin N) ℝ) :
    Matrix (Fin (Fintype.card (Site l))) (Fin N) ℂ :=
  (Rmat d).submatrix (Fintype.equivFin (Site l)).symm id * d.G * P.map Complex.ofReal

/-- Numbering the rows does not change the length. -/
private lemma site_rows_norm {l : ℕ} [NeZero l] (v : Site l → ℂ) :
    ‖(WithLp.toLp 2 fun i => v ((Fintype.equivFin (Site l)).symm i) :
      EuclideanSpace ℂ (Fin (Fintype.card (Site l))))‖ = √(l2sq v) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin (Site l)).symm fun x => ‖v x‖ ^ 2

/-- The numbered rows of `R_βG`. -/
private lemma site_rows_mul {l N : ℕ} [NeZero l] (d : RespData l)
    (M : Matrix (Site l) (Fin N) ℂ) :
    (Rmat d).submatrix (Fintype.equivFin (Site l)).symm id * d.G * M =
      (Rmat d * d.G * M).submatrix (Fintype.equivFin (Site l)).symm id := by
  ext i j
  simp [Matrix.mul_apply]

/-- The Ward identity of §41.3 [inw:35.3] for the numbered rows. -/
private theorem site_rows_ward {l N : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian)
    {E : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (P : Matrix (Site l) (Fin N) ℝ) :
    (site_rows d P)ᴴ * site_rows d P =
      (2 * Complex.I)⁻¹ • (((P.map Complex.ofReal)ᵀ * d.G * P.map Complex.ofReal) -
        ((P.map Complex.ofReal)ᵀ * d.G * P.map Complex.ofReal)ᴴ) := by
  rw [← augment_ward hH hβ hy hdet hG P, site_rows, site_rows_mul]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
  exact Equiv.sum_comp (Fintype.equivFin (Site l)).symm fun x =>
    star ((Rmat d * d.G * P.map Complex.ofReal) x i) * (Rmat d * d.G * P.map Complex.ofReal) x j

/-- `‖R_βGf‖² = Im f*Gf` for the resolvent of a Hermitian pencil with a positive field. -/
private lemma site_energy {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (f : Site l → ℂ) : l2sq ((Rmat d * d.G) *ᵥ f) = (star f ⬝ᵥ (d.G *ᵥ f)).im := by
  classical
  have h := augment_ward hH hβ hy hdet hG
    ((1 : Matrix (Site l) (Site l) ℝ).submatrix id (Fintype.equivFin (Site l)).symm)
  have e1 : ((1 : Matrix (Site l) (Site l) ℝ).submatrix id (Fintype.equivFin (Site l)).symm).map
      Complex.ofReal = (1 : Matrix (Site l) (Site l) ℂ).submatrix id
        (Fintype.equivFin (Site l)).symm := by
    ext x i
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
    split_ifs <;> simp
  rw [e1] at h
  have h2 : (Rmat d * d.G)ᴴ * (Rmat d * d.G) = (2 * Complex.I)⁻¹ • (d.G - d.Gᴴ) := by
    ext x z
    have h3 := congrFun (congrFun h (Fintype.equivFin (Site l) x)) (Fintype.equivFin (Site l) z)
    simpa [Matrix.mul_apply, Matrix.one_apply, Finset.sum_ite_eq] using h3
  have h4 : ((l2sq ((Rmat d * d.G) *ᵥ f) : ℝ) : ℂ) =
      star f ⬝ᵥ (((Rmat d * d.G)ᴴ * (Rmat d * d.G)) *ᵥ f) := by
    generalize Rmat d * d.G = M
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct]
    unfold l2sq
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have h5 : star f ⬝ᵥ (d.Gᴴ *ᵥ f) = star (star f ⬝ᵥ (d.G *ᵥ f)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← Matrix.star_dotProduct_star, star_star]
  rw [h2, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, h5] at h4
  have h6 := congrArg Complex.re h4
  rw [Complex.ofReal_re] at h6
  rw [h6]
  set c := star f ⬝ᵥ (d.G *ᵥ f)
  rw [smul_eq_mul, Complex.star_def, Complex.sub_conj]
  field_simp
  simp

/-- Entries of `G` at most `a` bound `‖R_βGf‖²` by `a` times the square of the first norm. -/
private lemma site_energy_le {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian) {E a : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hcap : ∀ x z, ‖d.G x z‖ ≤ a) (f : Site l → ℂ) :
    l2sq ((Rmat d * d.G) *ᵥ f) ≤ a * (∑ x, ‖f x‖) ^ 2 := by
  rw [site_energy hH hβ hy hdet hG]
  refine (Complex.im_le_norm _).trans ?_
  rw [dotProduct]
  calc ‖∑ x, star f x * (d.G *ᵥ f) x‖ ≤ ∑ x, ‖f x‖ * (a * ∑ z, ‖f z‖) := by
        refine norm_sum_le_of_le _ fun x _ => ?_
        rw [norm_mul, Pi.star_apply, norm_star]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine norm_sum_le_of_le _ fun z _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hcap x z) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **The shifts lie in the forbidden event**, §41.3 [inw:35.3] with (41.3) [eq:D18] and (40.2)
[eq:D13]: the vector `w̄` with `G⁻¹w̄ = Qc − Πw̄ + e₀ + e₁`, where `Π` is the real diagonal `q` at
the varied sites `s`, `Q` are the appended columns, `e₀` is small in the first norm and `R_β⁻¹e₁` in
the second. -/
private theorem site_event {l n r₀ : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian)
    (hT : Hᵀ = H) {E a R W A c₀ δ δ₁ ε₀ : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hcap : ∀ x z, ‖d.G x z‖ ≤ a) (s : Fin n → Site l)
    (Q : Matrix (Site l) (Fin r₀) ℝ) (hQ : ∀ i, ∑ x, |Q x i| ≤ 1) {𝒟 : Finset (Finset (Fin n))}
    {dd : Fin n → ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)} (c : Fin r₀ → ℂ) (wb e₀ e₁ : Site l → ℂ)
    (heq : ∀ z, (d.G⁻¹ *ᵥ wb) z = (∑ i, (Q z i : ℂ) * c i) -
      (∑ j, if s j = z then ((dd j + p.1 j + p.2 j : ℝ) : ℂ) * wb z else 0) + (e₀ z + e₁ z))
    (hR : 1 ≤ R) (hwb : ∀ j, ‖wb (s j)‖ ≤ A) (hc : ∀ i, ‖c i‖ ≤ c₀)
    (hW : ∀ i, |dd i + p.1 i + p.2 i| ≤ W) (hδ : √(l2sq (Rmat d *ᵥ wb)) ≤ δ)
    (he₀ : ∑ x, ‖e₀ x‖ ≤ ε₀) (he₁ : √(l2sq fun z => e₁ z / √(d.β * d.y z)) ≤ δ₁)
    (hsize : n * (W * A) + 2 * (r₀ * c₀) ≤ Real.exp (R / 100))
    (hB : δ + (√a * ε₀ + δ₁) ≤ Real.exp (-(90 * R)) / 2)
    (hC : (n + r₀ : ℕ) * (a * ε₀ + √a * δ₁) ≤ Real.exp (-(900 * R)))
    (hW' : W * Real.exp (-(900 * R)) ≤ Real.exp (-(90 * R)) / 2)
    (hD : ∃ D ∈ 𝒟, ∀ i ∈ D, Real.exp (-(R / 5)) ≤ ‖wb (s i)‖) :
    p ∈ centeredWitness R (((augCols s Q).map Complex.ofReal)ᵀ * d.G *
      (augCols s Q).map Complex.ofReal) (site_rows d (augCols s Q)) 𝒟 dd := by
  classical
  have ha : 0 ≤ a := (norm_nonneg _).trans (hcap 0 0)
  set P : Matrix (Site l) (Fin (n + r₀)) ℂ := (augCols s Q).map Complex.ofReal with hP
  have hPl : ∀ x j, P x (Fin.castAdd r₀ j) = if x = s j then 1 else 0 := fun x j => by
    simp only [hP, Matrix.map_apply, augCols, Matrix.of_apply, Fin.append_left]
    split_ifs <;> simp
  have hPr : ∀ x j, P x (Fin.natAdd n j) = Q x j := fun x j => by
    simp only [hP, Matrix.map_apply, augCols, Matrix.of_apply, Fin.append_right]
  have hP1 : ∀ i, ∑ x, ‖P x i‖ ≤ 1 := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [hPl]
      refine le_of_eq ?_
      rw [Finset.sum_eq_single (s j)] <;> simp +contextual
    · simp only [hPr, Complex.norm_real, Real.norm_eq_abs]
      exact hQ j
  -- the symmetry of `G`
  have hGt : d.Gᵀ = d.G := by
    have : (fieldPencil H E d.β d.ν)ᵀ = fieldPencil H E d.β d.ν := by
      unfold fieldPencil
      rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.diagonal_transpose, hT]
    rw [hG, Matrix.transpose_nonsing_inv, this]
  have hGu : IsUnit d.G.det := by rw [hG]; exact (Matrix.isUnit_nonsing_inv_det_iff).2 hdet
  set e : Site l → ℂ := e₀ + e₁ with he
  set v : EuclideanSpace ℂ (Fin (n + r₀)) := WithLp.toLp 2 (Pᵀ *ᵥ wb) with hv
  set f : EuclideanSpace ℂ (Fin (n + r₀)) := WithLp.toLp 2 (Fin.append (fun _ => 0) c) with hf
  have hfl : ∀ j, f (Fin.castAdd r₀ j) = 0 := fun j => by
    change Fin.append (fun _ => (0 : ℂ)) c _ = 0
    exact Fin.append_left _ _ _
  have hfr : ∀ j, f (Fin.natAdd n j) = c j := fun j => by
    change Fin.append (fun _ => (0 : ℂ)) c _ = c j
    exact Fin.append_right _ _ _
  have hvl : ∀ j, v (Fin.castAdd r₀ j) = wb (s j) := fun j => by
    change (Pᵀ *ᵥ wb) _ = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (s j)]
    · rw [Matrix.transpose_apply, hPl]; simp
    · intro b _ hb; rw [Matrix.transpose_apply, hPl, ite_eq_right hb, zero_mul]
    · simp
  set η : EuclideanSpace ℂ (Fin (n + r₀)) :=
    f - toEuclideanLin (rdiag (padVec r₀ (dd + p.1 + p.2))) v with hη
  have hηc : ∀ i, η i = f i - (padVec r₀ (dd + p.1 + p.2) i : ℂ) * v i := fun i => by
    rw [hη, PiLp.sub_apply]
    congr 1
    change (rdiag (padVec r₀ (dd + p.1 + p.2)) *ᵥ (v : Fin (n + r₀) → ℂ)) i = _
    rw [rdiag, Matrix.mulVec_diagonal]
  have hηl : ∀ j, η (Fin.castAdd r₀ j) = -((dd j + p.1 j + p.2 j : ℝ) : ℂ) * wb (s j) :=
    fun j => by
      rw [hηc, hvl, hfl, zero_sub, neg_mul]
      congr 3
      exact Fin.append_left _ _ _
  have hηr : ∀ j, η (Fin.natAdd n j) = c j := fun j => by
    rw [hηc]
    have h2 : padVec r₀ (dd + p.1 + p.2) (Fin.natAdd n j) = 0 := Fin.append_right _ _ _
    rw [hfr, h2]; simp
  -- the equation
  have hw : wb = d.G *ᵥ (P *ᵥ (η : Fin (n + r₀) → ℂ) + e) := by
    have h1 : d.G⁻¹ *ᵥ wb = P *ᵥ (η : Fin (n + r₀) → ℂ) + e := by
      funext z
      rw [heq, Pi.add_apply]
      congr 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
      simp only [hPl, hPr]
      rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        change _ = _ * η (Fin.natAdd n j)
        rw [hηr]
      · refine Finset.sum_congr rfl fun j _ => ?_
        change _ = _ * η (Fin.castAdd r₀ j)
        rw [hηl]
        by_cases h : s j = z
        · rw [ite_eq_left h, ite_eq_left h.symm, h]; ring
        · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; ring
    rw [← h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
  obtain ⟨hB1, hC1⟩ := witness_split d.G P
    ((Rmat d).submatrix (Fintype.equivFin (Site l)).symm id) wb e η hw
  -- the size of the vector
  have hW0 : ∀ j : Fin n, ‖η (Fin.castAdd r₀ j)‖ ≤ W * A := fun j => by
    rw [hηl, neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hW j) (hwb j) (norm_nonneg _) ((abs_nonneg _).trans (hW j))
  have hf1 : ‖f‖ ≤ r₀ * c₀ := by
    refine (site_norm_le_sum f).trans ?_
    rw [Fin.sum_univ_add]
    simp only [hfl, hfr, norm_zero, Finset.sum_const_zero, zero_add]
    refine (Finset.sum_le_sum fun i _ => hc i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hη1 : ‖η‖ ≤ n * (W * A) + r₀ * c₀ := by
    refine (site_norm_le_sum η).trans ?_
    rw [Fin.sum_univ_add]
    simp only [hηr]
    refine add_le_add ((Finset.sum_le_sum fun i _ => hW0 i).trans ?_)
      ((Finset.sum_le_sum fun i _ => hc i).trans ?_) <;>
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the errors
  have he0 : √(l2sq ((Rmat d * d.G) *ᵥ e₀)) ≤ √a * ε₀ := by
    have h0 : 0 ≤ ∑ x, ‖e₀ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc _ ≤ √(a * (∑ x, ‖e₀ x‖) ^ 2) :=
          Real.sqrt_le_sqrt (site_energy_le hH hβ hy hdet hG hcap e₀)
      _ = √a * ∑ x, ‖e₀ x‖ := by rw [Real.sqrt_mul ha, Real.sqrt_sq h0]
      _ ≤ _ := mul_le_mul_of_nonneg_left he₀ (Real.sqrt_nonneg _)
  set e₂ : Site l → ℂ := fun z => e₁ z / √(d.β * d.y z) with he2
  have hRe : Rmat d *ᵥ e₂ = e₁ := by
    funext z
    have : (√(d.β * d.y z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy z))).ne'
    rw [Rmat, Matrix.mulVec_diagonal, he2]
    field_simp
  have he1 : √(l2sq ((Rmat d * d.G) *ᵥ e₁)) ≤ δ₁ := by
    refine le_trans (Real.sqrt_le_sqrt ?_) he₁
    rw [← hRe, Matrix.mulVec_mulVec]
    exact ward_contract hH hβ hy hdet hG e₂
  refine witness_of_eq f η v hR hfl hη ?_ ?_ ?_ hW hW' ?_
  · linarith
  · -- `B₊η`
    have h1 : toEuclideanLin (site_rows d (augCols s Q)) η =
        (WithLp.toLp 2 fun i => (Rmat d *ᵥ wb - (Rmat d * d.G) *ᵥ e)
          ((Fintype.equivFin (Site l)).symm i)) := by
      apply PiLp.ext
      intro i
      have h2 := congrFun hB1 i
      refine Eq.trans h2 ?_
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, site_rows_norm]
    refine le_trans (site_l2_sub _ _) (le_trans (add_le_add hδ ?_) hB)
    have h3 : (Rmat d * d.G) *ᵥ e = (Rmat d * d.G) *ᵥ e₀ - (Rmat d * d.G) *ᵥ (-e₁) := by
      rw [he, Matrix.mulVec_add, Matrix.mulVec_neg, sub_neg_eq_add]
    rw [h3]
    refine (site_l2_sub _ _).trans (add_le_add he0 (le_trans (le_of_eq ?_) he1))
    rw [Matrix.mulVec_neg]
    unfold l2sq
    simp only [Pi.neg_apply, norm_neg]
  · -- `v − C₊η`
    have h1 : v - toEuclideanLin (Pᵀ * d.G * P) η = WithLp.toLp 2 ((Pᵀ * d.G) *ᵥ e) := by
      apply PiLp.ext
      intro i
      exact congrFun hC1 i
    rw [h1]
    have h2 : ∀ x, ‖(d.G *ᵥ e) x‖ ≤ a * ε₀ + √a * δ₁ := by
      intro x
      rw [he, Matrix.mulVec_add, Pi.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Matrix.mulVec, dotProduct]
        calc ‖∑ z, d.G x z * e₀ z‖ ≤ ∑ z, a * ‖e₀ z‖ := norm_sum_le_of_le _ fun z _ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hcap x z) (norm_nonneg _)
          _ = a * ∑ z, ‖e₀ z‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left he₀ ha
      · -- Cauchy–Schwarz with the row of `R_βG`
        have h3 : (d.G *ᵥ e₁) x = ∑ z, ((Rmat d * d.G) *ᵥ Pi.single x 1) z * e₂ z := by
          rw [← hRe, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Matrix.mulVec_single_one, Matrix.col_apply, Rmat, Matrix.mulVec_diagonal,
            Matrix.diagonal_mul]
          have : d.G x z = d.G z x := congrFun (congrFun hGt.symm x) z
          rw [this]; ring
        rw [h3]
        have h4 : ‖∑ z, ((Rmat d * d.G) *ᵥ Pi.single x 1) z * e₂ z‖ ≤
            √(l2sq ((Rmat d * d.G) *ᵥ Pi.single x 1)) * √(l2sq e₂) := by
          refine (norm_sum_le _ _).trans ?_
          simp only [norm_mul]
          exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        refine h4.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) he₁ (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))
        refine (site_energy_le hH hβ hy hdet hG hcap _).trans (le_of_eq ?_)
        have : ∑ z, ‖(Pi.single x 1 : Site l → ℂ) z‖ = 1 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hb; rw [Pi.single_eq_of_ne hb, norm_zero]
          · simp
        rw [this]; ring
    have h0 : 0 ≤ a * ε₀ + √a * δ₁ := (norm_nonneg _).trans (h2 0)
    refine ((site_norm_le_sum _).trans ((Finset.sum_le_sum fun i _ => (?_ :
      _ ≤ a * ε₀ + √a * δ₁)).trans ?_)).trans hC
    · change ‖((Pᵀ * d.G) *ᵥ e) i‖ ≤ _
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      calc ‖∑ x, Pᵀ i x * (d.G *ᵥ e) x‖ ≤ ∑ x, ‖P x i‖ * (a * ε₀ + √a * δ₁) :=
            norm_sum_le_of_le _ fun x _ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h2 x) (norm_nonneg _)
        _ = (∑ x, ‖P x i‖) * (a * ε₀ + √a * δ₁) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_of_le_one_left h0 (hP1 i)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · obtain ⟨D, h1, h2⟩ := hD
    exact ⟨D, h1, fun i hi => by rw [hvl]; exact h2 i hi⟩

end AndersonEdge

end

noncomputable section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

namespace AndersonEdge

section Decay

variable {l : ℕ} [NeZero l]

/-- The constant `C₀` and the inequalities between powers of `u` and `e^t` that it gives. -/
private lemma site_numbers {c C clo p : ℝ} (hc : 0 < c) (hC : 0 < C) (hclo : 0 < clo) (hp : 0 < p) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ u t : ℝ, 1 ≤ u → C₀ * (1 + Real.log u) ≤ t / 1000 →
      1000 ≤ t ∧ 1 ≤ u ^ p ∧ u ^ p ≤ Real.exp t ∧ 4 * (u ^ p) ^ 2 * u ≤ c * Real.exp (t / 16) ∧
      8 * C * u ^ p * u ≤ Real.exp (7 * t / 16) ∧
      4 + p * Real.log u + 1 / clo ≤ Real.exp (t / 2) := by
  have a1 := abs_nonneg (Real.log (4 / c))
  have a2 := abs_nonneg (Real.log (8 * C))
  have a3 : 0 < 1 / clo := by positivity
  refine ⟨1 + 2 * p + |Real.log (4 / c)| + |Real.log (8 * C)| + 1 / clo, by linarith, ?_⟩
  intro u t hu h
  have hu0 : 0 < u := by linarith
  have hL : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : 1 + 2 * p + |Real.log (4 / c)| + |Real.log (8 * C)| + 1 / clo +
      (Real.log u + 2 * (p * Real.log u)) ≤ t / 1000 := by
    refine le_trans ?_ h
    nlinarith [mul_nonneg a1 hL, mul_nonneg a2 hL, mul_nonneg a3.le hL]
  have hpL : 0 ≤ p * Real.log u := by positivity
  have ht : 1000 ≤ t := by linarith
  have eK : u ^ p = Real.exp (p * Real.log u) := by rw [Real.rpow_def_of_pos hu0, mul_comm]
  have eu : u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
  refine ⟨ht, Real.one_le_rpow hu hp.le, ?_, ?_, ?_, ?_⟩
  · rw [eK]
    exact Real.exp_le_exp.2 (by linarith)
  · have e : 4 * (u ^ p) ^ 2 * u =
        c * Real.exp (Real.log (4 / c) + (2 * (p * Real.log u) + Real.log u)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hu0, eK,
        ← Real.exp_natCast_mul]
      push_cast
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
    linarith [le_abs_self (Real.log (4 / c))]
  · have e : 8 * C * u ^ p * u =
        Real.exp (Real.log (8 * C) + (p * Real.log u + Real.log u)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hu0, eK]
      ring
    rw [e]
    refine Real.exp_le_exp.2 ?_
    linarith [le_abs_self (Real.log (8 * C))]
  · linarith [Real.add_one_le_exp (t / 2)]

/-- The norm of a sum of two signed parts. -/
private lemma site_norm_sum {B₁ B₂ : Matrix (Site l) (Site l) ℂ} {s : ℝ} (h₁ : OpNormLe B₁ s)
    (h₂ : OpNormLe B₂ s) : OpNormLe (B₁ + B₂) (4 * s) := by
  intro v
  have h1 := h₁ v
  have h2 := h₂ v
  have h0 : 0 ≤ s ^ 2 * ∑ a, ‖v a‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  calc _ ≤ ∑ a, (2 * ‖(B₁ *ᵥ v) a‖ ^ 2 + 2 * ‖(B₂ *ᵥ v) a‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [add_mulVec, Pi.add_apply]
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((B₁ *ᵥ v) a) ((B₂ *ᵥ v) a)) 2
        nlinarith [sq_nonneg (‖(B₁ *ᵥ v) a‖ - ‖(B₂ *ᵥ v) a‖)]
    _ = 2 * (∑ a, ‖(B₁ *ᵥ v) a‖ ^ 2) + 2 * (∑ a, ‖(B₂ *ᵥ v) a‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 16 * (s ^ 2 * ∑ a, ‖v a‖ ^ 2) := by linarith
    _ = _ := by ring

/-- The pencil with a change restored, in the form of `formConj_kernel_sharp`. -/
private lemma site_pencil_form {M B₁ B₂ : Matrix (Site l) (Site l) ℂ} {Z₁ Z₂ : Site l → ℝ} {E β : ℝ}
    {ν : Site l → ℂ} (h : M - Anderson2D.hopping l = diagonal (fun x => ((Z₁ x : ℝ) : ℂ)) + B₁) :
    fieldPencil (M + (diagonal (fun x => ((Z₂ x : ℝ) : ℂ)) + B₂)) E β ν =
      fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + (B₁ + B₂)) E 1 (fun x => (β : ℂ) * ν x) := by
  have e2 : M = Anderson2D.hopping l + (diagonal (fun x => ((Z₁ x : ℝ) : ℂ)) + B₁) := by
    rw [← h]; abel
  have e3 : diagonal (fun x => ((Z₁ x + Z₂ x : ℝ) : ℂ)) =
      (diagonal (fun x => ((Z₁ x : ℝ) : ℂ)) + diagonal (fun x => ((Z₂ x : ℝ) : ℂ)) :
        Matrix (Site l) (Site l) ℂ) := by
    rw [diagonal_add]
    congr 1
    ext x
    push_cast
    ring
  have e4 : (β : ℂ) • diagonal ν = ((1 : ℝ) : ℂ) • diagonal (fun x => (β : ℂ) * ν x) := by
    rw [Complex.ofReal_one, one_smul, ← diagonal_smul]
    rfl
  rw [fieldPencil, fieldPencil, respHam, e3, e4, e2]
  abel

set_option maxHeartbeats 400000 in
-- about 25 side conditions of the kernel bound are proved in one context
/-- The kernel bound at `κ = 4Ke^{−X}`, `a = βe^{−7τt}`, `ϱ = Ke^{X/2}` with the slope
`e^{−9t/8}e^{−X/2}`. -/
private lemma site_decay_core {c C K u t X θ p E β : ℝ} (hC : 0 < C)
    (H : ∀ (κ a q ϱ E : ℝ), 0 < a → a ≤ κ → 0 ≤ q → q ≤ 1 → 1 ≤ ϱ →
      q * Real.sqrt κ ≤ c * a → q * ϱ * κ ≤ c * a → 4 - κ ≤ E → E ≤ 4 →
      ∀ (Z₁ Z₂ : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ), PotForm κ Z₁ → PotForm κ Z₂ →
      RealSym B → OpNormLe B κ → (∀ x z, ϱ < (torusDist x z : ℝ) → B x z = 0) →
      ∀ ζ : Site l → ℂ, (∀ x, |(ζ x).re| ≤ κ) → (∀ x, a ≤ (ζ x).im) → ∀ x y : Site l,
        ‖(fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ)⁻¹ x y‖ ≤
          C * (κ / a) * (1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ)) *
            Real.exp (-(q * torusDist x y)))
    (hu : 1 ≤ u) (hKu : K = u ^ p) (hK : 1 ≤ K) (ht : 1000 ≤ t) (hX : 0 ≤ X)
    (hXt : X ≤ Real.exp (t / 2)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 16)
    (n1 : 4 * K ^ 2 * u ≤ c * Real.exp (t / 16)) (n2 : 8 * C * K * u ≤ Real.exp (7 * t / 16))
    (n3 : 4 + p * Real.log u + 1 / 1 ≤ Real.exp (t / 2)) (hβ : β = Real.exp (-(t + X)) / u)
    (hE : 4 - Real.exp (-X) ≤ E) (hE4 : E ≤ 4)
    (hl : Real.exp X ≤ (l : ℝ) ^ 2)
    {M Δ : Matrix (Site l) (Site l) ℂ} (hM : FormChange (M - Anderson2D.hopping l) K X)
    (hΔ : FormChange Δ K X) (ν : Site l → ℂ) (hν : ∀ x, Real.exp (-(θ * t)) ≤ (ν x).im)
    (hν2 : ∀ x, ‖ν x‖ ≤ Real.exp (θ * t)) (x z : Site l) :
    ‖(fieldPencil (M + Δ) E β ν)⁻¹ x z‖ ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) * torusDist x z)) := by
  obtain ⟨Z₁, B₁, e1, hZ₁, hB₁⟩ := hM
  obtain ⟨Z₂, B₂, rfl, hZ₂, hB₂⟩ := hΔ
  have hu0 : 0 < u := by linarith
  have hK0 : 0 < K := by linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hL : 0 ≤ Real.log u := Real.log_nonneg hu
  have hX1 : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hX0 := Real.exp_pos (-X)
  have hKX : Real.exp (-X) ≤ K * Real.exp (-X) := by nlinarith
  rw [site_pencil_form e1]
  set κ := 4 * K * Real.exp (-X) with hκ
  set a := β * Real.exp (-(θ * t)) with ha
  set q := Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) with hq
  have hκ0 : 0 < κ := by positivity
  have ha0 : 0 < a := by positivity
  have ht0 : 0 ≤ θ * t := mul_nonneg hθ0 (by linarith)
  have hθt : θ * t ≤ t / 16 := by nlinarith
  have hβle : β * Real.exp (θ * t) ≤ Real.exp (-X) := by
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ hu0, ← Real.exp_add]
    calc _ ≤ Real.exp (-X) * 1 := by
          rw [mul_one]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hX0.le
  have hκX : Real.exp (-X) ≤ κ := by rw [hκ]; nlinarith
  have haκ : a ≤ κ := by
    refine le_trans ?_ (hβle.trans hκX)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hβ0.le
  have hq1 : q ≤ 1 := by
    rw [hq, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hXX : Real.exp (-(X / 2)) * Real.exp (-(X / 2)) = Real.exp (-X) := by
    rw [← Real.exp_add]; congr 1; ring
  have hϱ : Real.exp (-(X / 2)) * Real.exp (X / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  -- the slope condition
  have slope : 4 * K ^ 2 * (Real.exp (-(9 * t / 8)) * Real.exp (-X)) ≤ c * a := by
    have h1 : 4 * K ^ 2 ≤ c * Real.exp (t / 16) / u := by rwa [le_div_iff₀ hu0]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    have hc : 0 < c := by
      by_contra h0
      have h2 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) (Real.exp_pos (t / 16)).le
      have : 0 < 4 * K ^ 2 * u := by positivity
      linarith
    have h3 : Real.exp (t / 16) * (Real.exp (-(9 * t / 8)) * Real.exp (-X)) ≤
        Real.exp (-(t + X)) * Real.exp (-(θ * t)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [ha, hβ]
    calc _ = c / u * (Real.exp (t / 16) * (Real.exp (-(9 * t / 8)) * Real.exp (-X))) := by ring
      _ ≤ c / u * (Real.exp (-(t + X)) * Real.exp (-(θ * t))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hs : Real.sqrt κ ≤ 2 * K * Real.exp (-(X / 2)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc κ = 4 * K * Real.exp (-X) := hκ
      _ ≤ 4 * K ^ 2 * Real.exp (-X) := by
        refine mul_le_mul_of_nonneg_right ?_ hX0.le
        nlinarith
      _ = _ := by rw [← hXX]; ring
  have s1 : q * Real.sqrt κ ≤ c * a := by
    refine le_trans ?_ slope
    calc q * Real.sqrt κ ≤ q * (2 * K * Real.exp (-(X / 2))) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * K * (Real.exp (-(9 * t / 8)) * Real.exp (-X)) := by rw [← hXX, hq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have s2 : q * (K * Real.exp (X / 2)) * κ ≤ c * a := by
    refine le_trans (le_of_eq ?_) slope
    calc _ = 4 * K ^ 2 * (Real.exp (-(9 * t / 8)) * Real.exp (-X)) *
          (Real.exp (-(X / 2)) * Real.exp (X / 2)) := by rw [hq, hκ]; ring
      _ = _ := by rw [hϱ, mul_one]
  have pot : ∀ Z : Site l → ℝ, PotForm (K * Real.exp (-X)) Z → PotForm κ Z := fun Z hZ f => by
    refine (hZ f).trans ?_
    have : K * Real.exp (-X) ≤ κ := by rw [hκ]; nlinarith
    have := mul_le_mul_of_nonneg_right this
      (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg ‖f x‖)
    linarith
  have hBB : OpNormLe (B₁ + B₂) κ := by
    rw [hκ, mul_assoc]
    exact site_norm_sum hB₁.norm_le hB₂.norm_le
  have key := H κ a q (K * Real.exp (X / 2)) E ha0 haκ (by positivity) hq1
    (one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by linarith))) s1 s2 (by linarith) hE4
    Z₁ Z₂ (B₁ + B₂) (pot _ hZ₁) (pot _ hZ₂) (transferSquares_rs_add hB₁.real hB₂.real) hBB
    (fun x z h => by rw [Matrix.add_apply, hB₁.range_le x z h, hB₂.range_le x z h, add_zero])
    (fun x => (β : ℂ) * ν x)
    (fun x => by
      rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hβ0]
      exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hν2 x)) hβ0.le).trans
        (hβle.trans hκX))
    (fun x => by
      rw [Complex.im_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (hν x) hβ0.le) x z
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  -- the prefactor
  have p1 : κ / a ≤ 4 * K * u * Real.exp (17 * t / 16) := by
    rw [div_le_iff₀ ha0, ha, hβ]
    have h1 : Real.exp (-X) ≤ Real.exp (17 * t / 16) * (Real.exp (-(t + X)) *
        Real.exp (-(θ * t))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc κ ≤ 4 * K * (Real.exp (17 * t / 16) * (Real.exp (-(t + X)) * Real.exp (-(θ * t)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have p2 : |Real.log κ| ≤ 3 + p * Real.log u + X := by
    have e : Real.log κ = Real.log 4 + p * Real.log u - X := by
      rw [hκ, Real.log_mul (by positivity) hX0.ne', Real.log_exp,
        Real.log_mul (by norm_num) hK0.ne', hKu, Real.log_rpow hu0]
      ring
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h5 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have h6 : 0 ≤ p * Real.log u := by
      rw [← Real.log_rpow hu0, ← hKu]
      exact Real.log_nonneg hK
    rw [e]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have p3 : 1 / ((l : ℝ) ^ 2 * κ) ≤ 1 / 1 := by
    refine one_div_le_one_div_of_le one_pos ?_
    calc (1 : ℝ) = Real.exp X * Real.exp (-X) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ (l : ℝ) ^ 2 * κ := mul_le_mul hl hκX hX0.le (sq_nonneg _)
  have p4 : 1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ) ≤ 2 * Real.exp (t / 2) := by linarith
  calc C * (κ / a) * (1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ))
      ≤ C * (4 * K * u * Real.exp (17 * t / 16)) * (2 * Real.exp (t / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left p1 hC.le) p4 (by positivity) (by positivity)
    _ = 8 * C * K * u * (Real.exp (17 * t / 16) * Real.exp (t / 2)) := by ring
    _ ≤ Real.exp (7 * t / 16) * (Real.exp (17 * t / 16) * Real.exp (t / 2)) :=
        mul_le_mul_of_nonneg_right n2 (by positivity)
    _ = Real.exp (2 * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- A larger coefficient of the mass keeps the form bound of (22.3) [eq:G29]. -/
private lemma site_potForm_mono {a b : ℝ} {Z : Site l → ℝ} (h : a ≤ b)
    (hZ : PotForm a Z) : PotForm b Z := fun f => (hZ f).trans (by gcongr)

/-- The operator norm of a sum of matrices, each of norm at most `c`, is at most their number times
`c`. -/
private lemma site_opNorm_sum {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Site l) (Site l) ℂ) {c t : ℝ} (hc : 0 ≤ c) (hM : ∀ i, OpNormLe (M i) c)
    (ht : (Fintype.card ι : ℝ) * c ≤ t) : OpNormLe (∑ i, M i) t := by
  intro v
  have h1 : ∀ a, ‖((∑ i, M i) *ᵥ v) a‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, ‖(M i *ᵥ v) a‖ ^ 2 := by
    intro a
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  have h2 : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ a, ‖((∑ i, M i) *ᵥ v) a‖ ^ 2
      ≤ ∑ a, (Fintype.card ι : ℝ) * ∑ i, ‖(M i *ᵥ v) a‖ ^ 2 := Finset.sum_le_sum fun a _ => h1 a
    _ = (Fintype.card ι : ℝ) * ∑ i, ∑ a, ‖(M i *ᵥ v) a‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card ι : ℝ) * ∑ _i : ι, c ^ 2 * ∑ a, ‖v a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hM i v) (Nat.cast_nonneg _)
    _ = ((Fintype.card ι : ℝ) * c) ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ t ^ 2 * ∑ a, ‖v a‖ ^ 2 := by gcongr

/-- A sum of signed layers is a signed part of (42.2) [eq:L36] at `X = −2 log h`. -/
private lemma site_layers {h K K' X : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {Bl : Fin nl → Matrix (Site l) (Site l) ℂ} (hB : SignedLayers h K cg Bl) (hh : 0 < h)
    (hX : Real.exp (-X) = h ^ 2) (hX2 : Real.exp (X / 2) = h⁻¹) (hK : K ^ 2 ≤ K') :
    SignedPart (∑ j, Bl j) K' X := by
  have h1 : 1 ≤ K := hB.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans h1
  have hKK : K ≤ K' := (le_self_pow₀ h1 two_ne_zero).trans hK
  refine ⟨?_, ?_, fun x z hxz => ?_⟩
  · exact Finset.sum_induction Bl RealSym (fun _ _ => transferSquares_rs_add)
      ⟨Matrix.isHermitian_zero, fun _ _ => by rw [Matrix.zero_apply, Complex.zero_im]⟩
      fun j _ => hB.real j
  · rw [hX]
    refine site_opNorm_sum Bl (mul_nonneg hK0 (sq_nonneg h)) hB.norm ?_
    rw [Fintype.card_fin, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hK) (sq_nonneg h)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hB.layers hK0
  · rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra hne
    have h2 := hB.range j x z (by_contra fun hc => hne (hB.block j x z hc))
    have hd : AndersonEdge.torusDist x z = Anderson2D.torusDist x z := by
      simp only [AndersonEdge.torusDist, Anderson2D.torusDist, AndersonEdge.cyclicDist,
        Anderson2D.cyclicDist]
    rw [hd, mul_comm] at h2
    rw [hX2, ← div_eq_mul_inv, div_lt_iff₀ hh] at hxz
    exact (h2.trans hKK).not_gt hxz

/-- The negative of a signed part of (42.2) [eq:L36] is one. -/
private lemma site_signed_neg {B : Matrix (Site l) (Site l) ℂ} {K X : ℝ}
    (h : SignedPart B K X) : SignedPart (-B) K X := by
  refine ⟨⟨h.real.1.neg, fun x z => ?_⟩, fun v => ?_, fun x z hxz => ?_⟩
  · rw [Matrix.neg_apply, Complex.neg_im, h.real.2, neg_zero]
  · simp only [Matrix.neg_mulVec, Pi.neg_apply, norm_neg]
    exact h.norm_le v
  · rw [Matrix.neg_apply, h.range_le x z hxz, neg_zero]

end Decay

section Path

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {κ A₀ a ε N0 AF D : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs}
  {K : StageConst} {H : HostPar}

omit [NeZero l] in
/-- The sum of two real symmetric matrices is real symmetric. -/
private theorem site_sym_add {M N : Matrix (Site l) (Site l) ℂ} (hM : RealSym M)
    (hN : RealSym N) : RealSym (M + N) :=
  ⟨hM.1.add hN.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hM.2, hN.2, add_zero]⟩

/-- The operator `A − ∑ R_a` after the change at `i` is real symmetric, §25.4
[sub:common-path-4]. -/
private theorem site_sym (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (A : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : RealSym (tileOp (Q.R 1 ω) A) := by
  have hR : ∀ x, RealSym (Q.R 1 ω x) := fun x => by
    refine site_sym_add (hQ.resid.real ω x).1 ⟨Matrix.IsHermitian.ext fun y z => ?_,
      fun y z => ?_⟩
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Complex.zero_im]
  have hS : RealSym (∑ x ∈ A, Q.R 1 ω x) :=
    Finset.sum_induction _ (RealSym (l := l)) (fun _ _ => site_sym_add)
      ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩ fun x _ => hR x
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  unfold tileOp
  exact ⟨h0.1.sub hS.1, fun y z => by rw [Matrix.sub_apply, Complex.sub_im, h0.2, hS.2, sub_zero]⟩

/-- The width, the mass and the resolvent of a state of the path, §25.4 [sub:common-path-4]. -/
private theorem site_st (j : ℕ) (A : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) :
    (Q.stAt H 1 j A ω).β = 1 / H.u * Real.exp (-gridTime Q.g j) ∧
      (Q.stAt H 1 j A ω).m = 1 / (1 / H.u) ∧
      (Q.stAt H 1 j A ω).G = (fieldPencil (respHam' (tileOp (Q.R 1 ω) A)
        (nativeX Q.g (1 / H.u) Q.n₀ j ω)) (4 - H.d) (Q.stAt H 1 j A ω).β
          (Q.stAt H 1 j A ω).ν)⁻¹ :=
  ⟨rfl, rfl, rfl⟩

/-- The mass scale of a state of the path is `u`. -/
private theorem site_m (j : ℕ) (A : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : (Q.stAt H 1 j A ω).m = H.u := by
  rw [(site_st j A ω).2.1, one_div_one_div]

/-- At a state of the domain the root is positive and `G` is its resolvent, so the state is a
positive solution, §25.5 [sub:common-path-5], and the Ward identity `‖RGSv‖² = vᵗSᵗ(Im G)Sv` holds
for every list `S` of columns, §4. -/
private theorem site_src (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {j : ℕ}
    {A : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs}
    (h : nodePt Q.g H.u Q.n₀ j ω ∈ rootDomain' (tileOp (Q.R 1 ω) A) (4 - H.d) (1 / H.u)) :
    SrcRoot (Q.stAt H 1 j A ω) ∧
      ∀ {kk : ℕ} (S : Matrix (Site l) (Fin kk) ℝ) (v : Fin kk → ℝ),
        Rq (Q.stAt H 1 j A ω) (colVec S v) = v ⬝ᵥ (srcGram (Q.stAt H 1 j A ω) S *ᵥ v) := by
  have hH := site_sym hQ A ω
  have hZ : RealSym (respHam' (tileOp (Q.R 1 ω) A) (nativeX Q.g (1 / H.u) Q.n₀ j ω)) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases hxz : x = z
    · subst hxz
      simp
    · simp [diagonal_apply_ne _ hxz]
  obtain ⟨q, hq⟩ := h.choose_spec
  have hν : (Q.stAt H 1 j A ω).ν = h.choose := by
    unfold AsmPath.stAt nodeSt stateData' rootField'
    exact dite_eq_left_of_eq_true (eq_true h)
  have hroot : IsPositiveRoot (respHam' (tileOp (Q.R 1 ω) A) (nativeX Q.g (1 / H.u) Q.n₀ j ω))
      (4 - H.d) (Q.stAt H 1 j A ω).β (Q.stAt H 1 j A ω).ν := by
    rw [hν]
    exact hq.1
  have hβ : 0 < (Q.stAt H 1 j A ω).β := by
    rw [(site_st j A ω).1]
    positivity
  have hm : 0 < (Q.stAt H 1 j A ω).m := by
    rw [site_m]
    exact hu
  have hres := (site_st (Q := Q) (H := H) j A ω).2.2
  obtain ⟨hL, hC⟩ := Anderson2D.Stage.conjPassiveCol_lap (Q.stAt H 1 j A ω)
    ⟨hβ, hm, _, _, hZ, hroot, hres⟩
  refine ⟨⟨hm, hβ, fun x => hroot.2.2 x, fun x => ?_, hL, ?_⟩, fun S v =>
    Anderson2D.RLists.rq_colVec_src hZ.1 _ hβ hroot hres S v⟩
  · rw [hres]
    exact hroot.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- The operator of the leg that ends at the level `r`, §43.4 [sub:joint-4]. -/
private theorem site_leg {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ lastLevel)
    (ω : GridSpace (Site l) n Ωs) :
    Q.op K H r ω = tileOp (Q.R 1 ω) (Q.out K H ω (r - 1)) := by
  rw [AsmPath.op, AsmPath.left, min_eq_right hr1]
  simp only [hr, ↓reduceIte]

/-- What the left limit at the level `r` gives at the node of the level: the root, and the
cap, §43.4 [sub:joint-4]. -/
private theorem site_left {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ lastLevel)
    {ω : GridSpace (Site l) n Ωs}
    (h : Q.LeftState K H r ω) :
    nodePt Q.g H.u Q.n₀ (Q.nd (r + 1)) ω ∈
        rootDomain' (tileOp (Q.R 1 ω) (Q.out K H ω (r - 1))) (4 - H.d) (1 / H.u) ∧
      (∀ x z, Real.log (2 + (‖(Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).G x z‖ +
        1 / (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).y x)) ≤
          K.bl H.u Q.τ r (Q.t H (r + 1))) := by
  unfold AsmPath.LeftState at h
  rw [site_leg hr1 hr] at h
  exact ⟨h.root, h.cap⟩

/-- The nodes of the stages increase, §43.4 [sub:joint-4]. -/
private theorem site_mono (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) : Monotone Q.nd := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases le_or_gt m lastLevel with h | h
  · exact (hQ.nodes.2.1 m h).le
  · rw [hQ.nodes.2.2.2 m h, hQ.nodes.2.2.2 (m + 1) (by omega)]

/-- The state at the node of the level `r` before the change, with the parts that are outstanding
there, §41 [sec:witness]. -/
def site_data (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) : RespData l :=
  Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω

/-- The Hamiltonian of `site_data`: the hopping, the outstanding residuals and the native
potential. -/
def site_ham (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ :=
  respHam' (tileOp (Q.R 1 ω) (Q.out K H ω (r - 1))) (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω)

/-- **The state of a late level**, §41 [sec:witness]: the pencil is that of a real symmetric matrix
and is invertible, the state is a positive solution, `1/y` and the entries are at most `e^{b_l}`,
and the Ward identity holds for real columns. -/
private theorem site_state (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ lastLevel) {ω : GridSpace (Site l) n Ωs} (h : Q.LeftState K H r ω) :
    let d := site_data Q K H r ω
    RealSym (site_ham Q K H r ω) ∧ IsUnit (fieldPencil (site_ham Q K H r ω) (4 - H.d) d.β d.ν).det ∧
      d.G = (fieldPencil (site_ham Q K H r ω) (4 - H.d) d.β d.ν)⁻¹ ∧ SrcRoot d ∧
      (∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (K.bl H.u Q.τ r (Q.t H (r + 1)))) ∧
      ∀ {kk : ℕ} (S : Matrix (Site l) (Fin kk) ℝ) (v : Fin kk → ℝ),
        Rq d (colVec S v) = v ⬝ᵥ (srcGram d S *ᵥ v) := by
  intro d
  obtain ⟨h1, h2⟩ := site_left hr1 hr h
  obtain ⟨h3, h4⟩ := site_src hQ hu h1
  have hH := site_sym hQ (Q.out K H ω (r - 1)) ω
  have hZ : RealSym (site_ham Q K H r ω) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩
    rw [site_ham, respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases hxz : x = z
    · subst hxz
      simp
    · simp [diagonal_apply_ne _ hxz]
  have hν : d.ν = h1.choose := by
    unfold d site_data AsmPath.stAt nodeSt stateData' rootField'
    exact dite_eq_left_of_eq_true (eq_true h1)
  obtain ⟨q, hq⟩ := h1.choose_spec
  refine ⟨hZ, ?_, (site_st _ _ ω).2.2, h3, fun x z => ?_, h4⟩
  · rw [hν]
    exact hq.1.1
  · have h5 := h2 x z
    have h6 : 0 ≤ ‖d.G x z‖ + 1 / d.y x :=
      add_nonneg (norm_nonneg _) (one_div_pos.2 (h3.2.2.1 x)).le
    have h7 := (Real.log_le_iff_le_exp (by linarith :
      0 < 2 + (‖d.G x z‖ + 1 / d.y x))).1 h5
    linarith

/-- The residual of a set of tiles after the change at `i`: its diagonal and its blocks. -/
private theorem site_split (ω : GridSpace (Site l) n Ωs) (S : Finset (TileIndex kt kt)) :
    tilePt (Q.R 1 ω) S =
      diagonal (fun x => ((∑ a ∈ S, Q.Pe ω a x : ℝ) : ℂ)) + ∑ a ∈ S, Q.Rs ω a := by
  ext x z
  rw [tilePt, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [AsmPath.R, one_ne_zero, ite_false, Matrix.add_apply, Finset.sum_add_distrib,
    Matrix.diagonal_apply]
  rw [add_comm]
  split_ifs
  · rw [Complex.ofReal_sum]
  · rw [Finset.sum_const_zero]

/-- The inverse of `G` with the residual of `S` restored is the pencil of the native potential
without the residuals of the other outstanding tiles, §41.1 [inw:35.1]. -/
private theorem site_restored (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ}
    (hr1 : 1 ≤ r)
    (hr : r ≤ lastLevel) {ω : GridSpace (Site l) n Ωs} (h : Q.LeftState K H r ω)
    {S : Finset (TileIndex kt kt)} (hS : S ⊆ Q.out K H ω (r - 1)) :
    let d := site_data Q K H r ω
    d.G⁻¹ + tilePt (Q.R 1 ω) S =
      fieldPencil (respHam' (Anderson2D.hopping l) (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) +
        -tilePt (Q.R 1 ω) (Q.out K H ω (r - 1) \ S)) (4 - H.d) d.β d.ν := by
  classical
  intro d
  obtain ⟨-, h2, h3, -⟩ := site_state hQ hu hr1 hr h
  rw [h3, Matrix.nonsing_inv_nonsing_inv _ h2]
  have h4 : tilePt (Q.R 1 ω) (Q.out K H ω (r - 1)) =
      tilePt (Q.R 1 ω) (Q.out K H ω (r - 1) \ S) + tilePt (Q.R 1 ω) S := by
    unfold tilePt
    exact (Finset.sum_sdiff hS).symm
  have h5 : tileOp (Q.R 1 ω) (Q.out K H ω (r - 1)) =
      Anderson2D.hopping l - tilePt (Q.R 1 ω) (Q.out K H ω (r - 1)) := rfl
  unfold site_ham fieldPencil respHam'
  rw [h5, h4]
  abel

/-- The width of a state of the path in elapsed time. -/
private theorem site_width (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ lastLevel)
    (ω : GridSpace (Site l) n Ωs) : (site_data Q K H r ω).β =
      Real.exp (-(Q.τ r + -(2 * Real.log H.h))) / H.u := by
  have ht : Q.t H (r + 1) = Q.τ r := hQ.times.2.2.2 r hr1 hr
  rw [show (site_data Q K H r ω).β = 1 / H.u * Real.exp (-gridTime Q.g (Q.nd (r + 1))) from
    (site_st _ _ ω).1, ← ht]
  unfold AsmPath.t physTime
  rw [show -(gridTime Q.g (Q.nd (r + 1)) + 2 * Real.log H.h + -(2 * Real.log H.h)) =
      -gridTime Q.g (Q.nd (r + 1)) by ring, one_div_mul_eq_div]

/-- **The decay at a failed test**, (42.4) [eq:L38] at the late node with the residual of `S`
restored: on the form bound of the native potential at the node and for `y` and `ν` within
`e^{±t/16}`, the restored resolvent decays at the slope `e^{−9t/8}` in scaled distance. -/
private theorem site_decay (κ κ' : ℝ) (hκ : 0 < κ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (H : HostPar)
    (K : StageConst)
    (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) (A₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam), u₀ ≤ H.u →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → RestartScale l H.u H.h (4 - H.d) → ∀ r, 1 ≤ r → r ≤ lastLevel →
    H.u ^ (13 / 100000 : ℝ) ≤ Q.τ r → -(2 * Real.log H.h) ≤ Real.exp (Q.τ r / 2) →
    ∀ (ω : GridSpace (Site l) n Ωs) (S : Finset (TileIndex kt kt)), Q.LeftState K H r ω →
      S ⊆ Q.out K H ω (r - 1) →
      PotForm (H.u ^ κ' * H.h ^ 2) (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) →
      (∀ x, Real.exp (-(Q.τ r / 16)) ≤ (site_data Q K H r ω).y x) →
      (∀ x, ‖(site_data Q K H r ω).ν x‖ ≤ Real.exp (Q.τ r / 16)) → ∀ x z,
        ‖gB (site_data Q K H r ω) (tilePt (Q.R 1 ω) S) x z‖ ≤ Real.exp (2 * Q.τ r) *
          Real.exp (-(Real.exp (-(9 * Q.τ r / 8)) * (H.h * AndersonEdge.torusDist x z))) := by
  obtain ⟨c, C, hc, hC, Hk⟩ := formConj_kernel_sharp
  obtain ⟨κ₁, u₁, hκ₁, H1⟩ := rule_potForm κ hκ.le
  obtain ⟨p, hp⟩ : ∃ p, p = max (max κ₁ κ') (2 * κ) := ⟨_, rfl⟩
  have p1 : κ₁ ≤ p := hp ▸ (le_max_left _ _).trans (le_max_left _ _)
  have p2 : κ' ≤ p := hp ▸ (le_max_right _ _).trans (le_max_left _ _)
  have p3 : 2 * κ ≤ p := hp ▸ le_max_right _ _
  have p0 : 0 < p := hκ₁.trans_le p1
  obtain ⟨C₀, hC₀, HN⟩ := site_numbers hc hC one_pos p0
  have h := (isLittleO_log_rpow_atTop (r := (13 / 100000 : ℝ)) (by norm_num)).bound
    (c := 1 / (2000 * C₀)) (by positivity)
  have h' := (tendsto_rpow_atTop (show (0 : ℝ) < 13 / 100000 by norm_num)).eventually_ge_atTop
    (2000 * C₀)
  obtain ⟨u₂, h₂⟩ := Filter.eventually_atTop.1 (h.and h')
  refine ⟨max (max 2 u₁) u₂, le_max_of_le_left (le_max_left _ _), ?_⟩
  intro H K l kt n _ _ Ωs _ Q A₀ a ε N0 AF D 𝒞 hu hQ hS r hr1 hr ht hXt ω S hL hSo hZ hy hν x z
  have hu2 : 2 ≤ H.u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu1 : 1 ≤ H.u := one_le_two.trans hu2
  have hu0 : 0 < H.u := one_pos.trans_le hu1
  have hh := hS.mesh
  set t := Q.τ r with htd
  obtain ⟨X, hX⟩ : ∃ X, X = -(2 * Real.log H.h) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; linarith [Real.log_nonpos hh.1.le hh.2]
  have hX1 : Real.exp (-X) = H.h ^ 2 := by
    rw [hX, neg_neg, two_mul, Real.exp_add, Real.exp_log hh.1, sq]
  have hX2 : Real.exp (X / 2) = H.h⁻¹ := by
    rw [hX, show -(2 * Real.log H.h) / 2 = -Real.log H.h by ring, Real.exp_neg, Real.exp_log hh.1]
  have hX3 : Real.exp (-(X / 2)) = H.h := by rw [Real.exp_neg, hX2, inv_inv]
  have htC : C₀ * (1 + Real.log H.u) ≤ t / 1000 := by
    obtain ⟨g1, g2⟩ := h₂ H.u ((le_max_right _ _).trans hu)
    rw [Real.norm_of_nonneg (Real.log_nonneg hu1),
      Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at g1
    have g3 : C₀ * Real.log H.u ≤ H.u ^ (13 / 100000 : ℝ) / 2000 := by
      calc C₀ * Real.log H.u ≤ C₀ * (1 / (2000 * C₀) * H.u ^ (13 / 100000 : ℝ)) :=
            mul_le_mul_of_nonneg_left g1 (by linarith)
        _ = _ := by field_simp
    linarith
  obtain ⟨n0, n1, -, n2, n3, n4⟩ := HN H.u t hu1 htC
  have hup : ∀ {q}, q ≤ p → H.u ^ q ≤ H.u ^ p := fun hq => Real.rpow_le_rpow_of_exponent_le hu1 hq
  have hdg := site_restored hQ hu0 hr1 hr hL hSo
  unfold gB
  rw [hdg, site_split]
  set A := Q.out K H ω (r - 1) \ S
  have hneg : -(diagonal (fun x => ((∑ a ∈ A, Q.Pe ω a x : ℝ) : ℂ)) + ∑ a ∈ A, Q.Rs ω a) =
      diagonal (fun x => ((-∑ a ∈ A, Q.Pe ω a x : ℝ) : ℂ)) + -∑ a ∈ A, Q.Rs ω a := by
    rw [neg_add, Matrix.diagonal_neg]
    congr 2
    funext x
    push_cast
    rfl
  rw [hneg]
  have hB : SignedPart (-∑ a ∈ A, Q.Rs ω a) (H.u ^ p) X := by
    obtain ⟨nl, cg, Bl, hL', hsum⟩ := hQ.resid.layers ω A
    rw [hsum]
    refine site_signed_neg (site_layers hL' hh.1 hX1 hX2 ?_)
    rw [← Real.rpow_natCast (H.u ^ κ), ← Real.rpow_mul hu0.le]
    exact hup (by push_cast; linarith)
  have hP := H1 H.u ((le_max_right _ _).trans ((le_max_left _ _).trans hu)) l H.h (4 - H.d) _ _ hS
    (hQ.resid.localSq ω A) (hQ.resid.jump ω A)
  have key := site_decay_core (θ := 1 / 16) (p := p) hC (fun κ a q ϱ E => Hk l κ a q ϱ E) hu1 rfl n1
    n0 hX0 (hX ▸ hXt) (by norm_num) le_rfl n2 n3 n4 (hX ▸ site_width hQ hr1 hr ω)
    (by rw [hX1]; exact hS.energy.1) hS.energy.2 ?_
    (M := respHam' (Anderson2D.hopping l) (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω))
    (Δ := diagonal (fun x => ((-∑ a ∈ A, Q.Pe ω a x : ℝ) : ℂ)) + -∑ a ∈ A, Q.Rs ω a)
    ⟨nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω, 0, ?_, ?_, ?_⟩ ⟨_, _, rfl, ?_, hB⟩
      (site_data Q K H r ω).ν ?_ ?_ x z
  · refine key.trans (le_of_eq ?_)
    rw [hX3, mul_assoc]
  · have h1 : 2 ≤ H.h * l := hS.side
    have h2 : 1 ≤ (H.h * l) ^ 2 := by nlinarith
    calc Real.exp X = Real.exp X * 1 := (mul_one _).symm
      _ ≤ Real.exp X * (Real.exp (-X) * (l : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [hX1, ← mul_pow]; exact h2
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · unfold respHam'
    rw [add_sub_cancel_left, add_zero]
  · rw [hX1]
    exact site_potForm_mono (mul_le_mul_of_nonneg_right (hup p2) (sq_nonneg _)) hZ
  · refine ⟨⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩, fun v => ?_, fun _ _ _ => rfl⟩
    refine le_trans (le_of_eq ?_)
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simp
  · rw [hX1]
    exact site_potForm_mono (mul_le_mul_of_nonneg_right (hup p1) (sq_nonneg _)) hP
  · intro x
    have := hy x
    rwa [show -(1 / 16 * t) = -(t / 16) by ring]
  · intro x
    have := hν x
    rwa [show 1 / 16 * t = t / 16 by ring]

end Path

end AndersonEdge

end

noncomputable section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower AndersonEdge.Chart

namespace AndersonEdge

/-! ### The replaced vector in one square -/

/-- The kinetic form at a real vector is the real quadratic form of `L₀`. -/
private lemma site_kinForm (n : ℕ) (g : Sq n → ℝ) :
    kinForm (cvec g) = g ⬝ᵥ (Chart.dirKin ℝ n *ᵥ g) := by
  have e : ∀ x z : Sq n, Chart.dirKin ℂ n x z = (Chart.dirKin ℝ n x z : ℂ) := by
    intro x z
    simp only [Chart.dirKin, of_apply]
    split_ifs <;> norm_num
  have h : star (cvec g) ⬝ᵥ (Chart.dirKin ℂ n *ᵥ cvec g) =
      ((g ⬝ᵥ (Chart.dirKin ℝ n *ᵥ g) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, cvec, e, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [kinForm, h, Complex.ofReal_re]

/-- The pencil of a square is symmetric. -/
private lemma site_chart_symm (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    (chartPencil M d n X)ᵀ = chartPencil M d n X := by
  have h : (Chart.dirKin ℝ n)ᵀ = Chart.dirKin ℝ n := by
    ext x z
    simp only [transpose_apply, Chart.dirKin, of_apply, eq_comm (a := z),
      abs_sub_comm (z.1.val : ℤ),
      abs_sub_comm (z.2.val : ℤ)]
  rw [chartPencil, transpose_sub, h, diagonal_transpose]

/-- The entries of the inverse of the pencil of a square are at most `C(1 + log n)` under the form
bound of the operator test, §41.2 [inw:35.2]. -/
private lemma site_inv_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (M d : ℝ) (X : Sq n → ℝ), 0 < n → 0 < M →
    FormLe M d n (cvec X) (1 / 4) → ∀ x z, |(chartPencil M d n X)⁻¹ x z| ≤
      C * (1 + Real.log n) := by
  obtain ⟨C, hC, H⟩ := chart_ext
  obtain ⟨C₁, hC₁, H₁⟩ := dirKin_inverse
  refine ⟨C, hC, fun n M d X hn hM hf x z => ?_⟩
  have hpos := H n M d 0 X x hn hM hf (by simp)
  simp only [zero_smul, add_zero] at hpos
  obtain ⟨hu, h0, hd⟩ := hpos
  set A := chartPencil M d n X with hA
  have hsym : Aᵀ = A := site_chart_symm M d n X
  have hkin : ∀ g : Sq n → ℝ, 0 ≤ kinForm (cvec g) := fun g => by
    have h1 := (H₁ n hn).2.1 (cvec g)
    have h2 : (0 : ℝ) < n := by exact_mod_cast hn
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h1) (by positivity)
  have hform : ∀ g : Sq n → ℝ, 0 ≤ g ⬝ᵥ (A *ᵥ g) := by
    intro g
    have h1 := hf (cvec g) (cvec g)
    have e : ∑ x, star (cvec g x) * ((d : ℂ) + cvec X x / (√M : ℂ)) * cvec g x =
        ((∑ x, (d + X x / √M) * g x ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [cvec, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, Real.mul_self_sqrt (hkin g)] at h1
    have h2 : g ⬝ᵥ (A *ᵥ g) = kinForm (cvec g) - ∑ x, (d + X x / √M) * g x ^ 2 := by
      rw [hA, chartPencil, sub_mulVec, dotProduct_sub, site_kinForm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mulVec_diagonal]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring
    rw [h2]
    have h3 := le_abs_self (∑ x, (d + X x / √M) * g x ^ 2)
    linarith [hkin g]
  have hinv : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hsym]
  have h1 := hform (A⁻¹ *ᵥ (Pi.single x 1 - Pi.single z 1))
  rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub] at h1
  simp only [mulVec_single_one, dotProduct_single, mul_one, col_apply] at h1
  have h2 : A⁻¹ z x = A⁻¹ x z := congrFun (congrFun hinv x) z
  rw [abs_of_nonneg (h0 x z)]
  linarith [(hd x).1, (hd z).1]

/-- An entry of a vector is at most its length. -/
private lemma site_entry_le {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) : |v i| ≤ vlen v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa using this

/-- An entry of a matrix is at most its operator bound. -/
private lemma site_op_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {t : ℝ} (h : OpLe A t) (i : ι) (j : κ) : |A i j| ≤ t := by
  classical
  have h1 := h (Pi.single j 1)
  have h2 : vlen (Pi.single j (1 : ℝ)) = 1 := by
    unfold vlen
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [Pi.single_eq_of_ne hb]; simp
    · simp
  rw [h2, mul_one, mulVec_single_one] at h1
  exact (site_entry_le _ i).trans h1

/-- **The replaced vector in one square**, §41.2 [inw:35.2]: for two points of a section the
homogeneous extension `w̄ = A'⁻¹B_∂g` of the exterior values `g` of `w` is at most `2 max|g|`,
solves the pencil of the anchor with the point change at the center, has almost the boundary flux of
`w`, and almost its center value. -/
private theorem site_square : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (o : Sq n) (M d x δ η G F : ℝ)
    (X X₀ : Sq n → ℝ), 0 < M → IsUnit (chartPencil M d n X).det →
    IsUnit (chartPencil M d n X₀ - x • pointProj ℝ o).det →
    OpLe (schurS (bdry ℝ n) (chartPencil M d n X) -
      schurS (bdry ℝ n) (chartPencil M d n X₀ - x • pointProj ℝ o)) δ →
    (∃ m : ℝ, |m - 1| ≤ η ∧ vlen (schurV (bdry ℝ n) (chartPencil M d n X) o -
      m • schurV (bdry ℝ n) (chartPencil M d n X₀ - x • pointProj ℝ o) o) ≤ δ) →
    FormLe M d n (cvec X) (1 / 4) →
    (∀ v, ∑ e, |((chartPencil M d n X)⁻¹ * bdry ℝ n) v e| ≤ 2) →
    (∀ v, ∑ e, |((chartPencil M d n X₀ - x • pointProj ℝ o)⁻¹ * bdry ℝ n) v e| ≤ 2) →
    ∀ (w f : Sq n → ℂ) (g : Bd n → ℂ), 0 ≤ G → (∀ e, ‖g e‖ ≤ G) →
    cmat (chartPencil M d n X) *ᵥ w = cmat (bdry ℝ n) *ᵥ g + f →
    ∑ v, ‖f v‖ ≤ F → ∃ wb : Sq n → ℂ, (∀ v, ‖wb v‖ ≤ 2 * G) ∧
      (∀ v, (cmat (chartPencil M d n X₀) *ᵥ wb) v =
        (cmat (bdry ℝ n) *ᵥ g) v + if v = o then (x : ℂ) * wb v else 0) ∧
      ∑ e, ‖(cmat (bdry ℝ n)ᵀ *ᵥ (wb - w)) e‖ ≤ (4 * n) ^ 2 * δ * G + 2 * F ∧
      ‖w o‖ ≤ (1 + η) * ‖wb o‖ + 4 * n * δ * G + C * (1 + Real.log n) * F := by
  classical
  obtain ⟨C, hC, HC⟩ := site_inv_le
  refine ⟨C, hC, ?_⟩
  intro n o M d x δ η G F X X₀ hM hu hu' hflux hcen hform hrow hrow' w f g hG hg hw hF
  have hn0 : 0 < n := o.1.pos
  set A := chartPencil M d n X with hA
  set A' := chartPencil M d n X₀ - x • pointProj ℝ o with hA'
  have hsym : Aᵀ = A := site_chart_symm M d n X
  have hsym' : A'ᵀ = A' := by
    rw [hA', transpose_sub, site_chart_symm, transpose_smul]
    congr 2
    unfold pointProj
    rw [transpose_single]
  have hbd : (Fintype.card (Bd n) : ℝ) = 4 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  set wb : Sq n → ℂ := cmat (A'⁻¹ * bdry ℝ n) *ᵥ g with hwb
  have hint : ∀ v, ‖wb v‖ ≤ 2 * G := fun v => replace_interior g hrow' hG hg v
  have hmul : ∀ {ι κ μ : Type} [Fintype κ] (P : Matrix ι κ ℝ) (R : Matrix κ μ ℝ),
      cmat (P * R) = cmat P * cmat R := fun P R => Matrix.map_mul (f := Complex.ofRealHom)
  refine ⟨wb, hint, fun v => ?_, ?_, ?_⟩
  · -- the equation
    have h1 : cmat A' *ᵥ wb = cmat (bdry ℝ n) *ᵥ g := by
      rw [hwb, mulVec_mulVec, ← hmul, ← Matrix.mul_assoc, mul_nonsing_inv _ hu', Matrix.one_mul]
    have h2 : chartPencil M d n X₀ = A' + x • pointProj ℝ o := by
      rw [hA', sub_add_cancel]
    have h3 : cmat (chartPencil M d n X₀) = cmat A' + cmat (x • pointProj ℝ o) := by
      rw [h2]
      ext i j
      simp
    rw [h3, add_mulVec, Pi.add_apply, h1]
    congr 1
    rw [mulVec, dotProduct, Finset.sum_eq_single o]
    · simp only [pointProj, Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases h : v = o
      · rw [ite_eq_left h, ite_eq_left ⟨h.symm, trivial⟩, mul_one, h]
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1.symm]; simp
    · intro b _ hb
      have : ¬ (o = v ∧ o = b) := fun h => hb h.2.symm
      simp [pointProj, this]
    · simp
  · have h1 := replace_flux (A' := A') w f g hu hsym hrow hG hg hw
    have h2 : ∀ e, ‖(cmat (bdry ℝ n)ᵀ *ᵥ (wb - w)) e‖ =
        ‖(cmat (bdry ℝ n)ᵀ *ᵥ w) e - (cmat (schurS (bdry ℝ n) A') *ᵥ g) e‖ := by
      intro e
      rw [mulVec_sub, Pi.sub_apply, norm_sub_rev]
      congr 2
      rw [hwb, mulVec_mulVec, ← hmul, ← Matrix.mul_assoc]
      rfl
    simp only [h2]
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hG) (by linarith))
    have h3 : ∀ e e', |schurS (bdry ℝ n) A e e' - schurS (bdry ℝ n) A' e e'| ≤ δ := fun e e' =>
      site_op_entry hflux e e'
    calc _ ≤ ∑ _e : Bd n, ∑ _e' : Bd n, δ :=
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => h3 e e'
      _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, hbd]
          ring
  · obtain ⟨m, hm, hv⟩ := hcen
    have h1 := replace_center (A' := A') m w f g o hu hsym hsym' hG hg hw
    have h2 : ∑ e, |schurV (bdry ℝ n) A o e - m * schurV (bdry ℝ n) A' o e| ≤
        4 * n * δ := by
      calc _ ≤ ∑ _e : Bd n, δ := Finset.sum_le_sum fun e _ => (site_entry_le _ e).trans hv
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hbd]
    have h3 : ‖(cmat A⁻¹ *ᵥ f) o‖ ≤ C * (1 + Real.log n) * F := by
      have h4 : 0 ≤ C * (1 + Real.log n) := (abs_nonneg _).trans
        (HC n M d X hn0 hM hform o o)
      rw [mulVec, dotProduct]
      calc ‖∑ v, cmat A⁻¹ o v * f v‖ ≤ ∑ v, C * (1 + Real.log n) * ‖f v‖ :=
            norm_sum_le_of_le _ fun v _ => by
              rw [norm_mul, show cmat A⁻¹ o v = ((A⁻¹ o v : ℝ) : ℂ) from rfl, Complex.norm_real,
                Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (HC n M d X hn0 hM hform _ _) (norm_nonneg _)
        _ = C * (1 + Real.log n) * ∑ v, ‖f v‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hF h4
    have h5 : ‖(m : ℂ) * wb o‖ ≤ (1 + η) * ‖wb o‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (abs_sub_abs_le_abs_sub m 1).trans hm
      rw [abs_one] at this
      linarith
    have h6 := norm_sub_norm_le (w o) ((m : ℂ) * wb o)
    have h7 := mul_le_mul_of_nonneg_right h2 hG
    linarith

section

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The native pencil depends on the realization only through the potential on the diagonal. -/
private lemma site_pen_diff (Q : AsmPath l kt n Ωs) (H : HostPar) (r : ℕ)
    (ω ω₀ : GridSpace (Site l) n Ωs) (z y : Site l) :
    natPen Q H r ω₀ z y = natPen Q H r ω z y + if z = y then
      nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω z -
        nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ z else 0 := by
  unfold natPen respHam'
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases h : z = y
  · subst h
    simp only [ite_true, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring
  · simp only [ite_eq_right h, add_zero]

/-- The native pencil is symmetric. -/
private lemma site_pen_symm (Q : AsmPath l kt n Ωs) (H : HostPar) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) (z y : Site l) :
    natPen Q H r ω z y = natPen Q H r ω y z := by
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  have hs : Anderson2D.hopping l z y = Anderson2D.hopping l y z := by
    rw [← h0.1.apply z y]
    exact Complex.conj_eq_iff_im.2 (h0.2 y z)
  unfold natPen respHam'
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hs]
  by_cases h : z = y
  · subst h; rfl
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h),
      Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

/-- The entry of the native pencil between a square and a site off the square is minus the boundary
coupling at the outer neighbours that equal the site, §41.2 [inw:35.2]. -/
private lemma site_pen_out (Q : AsmPath l kt n Ωs) (H : HostPar) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) {m : ℕ} (hm : m + 1 ≤ l) (c z : Site l)
    (hz : ∀ v, sqPt c m v ≠ z) (v : Sq m) :
    (natPen Q H r ω z (sqPt c m v) : ℂ) =
      -∑ e, (bdry ℝ m v e : ℂ) * if sqOut c m e = z then 1 else 0 := by
  have h := square_apply Q H r ω hm c one_pos (Pi.single z 1) v
  have h1 : (Pi.single z (1 : ℂ) : Site l → ℂ) ∘ sqPt c m = 0 := by
    funext y
    simp only [Function.comp_apply, Pi.zero_apply]
    exact Pi.single_eq_of_ne (hz y) _
  rw [h1, mulVec_zero, Pi.zero_apply, zero_sub, mulVec_single_one] at h
  rw [site_pen_symm]
  refine Eq.trans h (congrArg Neg.neg ?_)
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply, Matrix.map_apply, Pi.single_apply]

/-- **The replaced vector on the path**, §41.2 [inw:35.2], (41.3) [eq:D18]: for a point `ω` and the
anchor `ω₀` of a section, both of which pass the operator test, a vector `w` with small native
residual on the squares of the varied labels has a replacement `w̄`. It is `w` off the union `K` of
the squares and at most `2 max|w|` on it; the native pencil of the anchor with the point changes
`x_j` applied to `w̄` is zero on `K` and that of `w` at `ω` plus a flux `φ` of small first norm off
`K`; and the values at the labels are almost those of `w`. In the literal case `w̄ = w`. -/
private theorem site_replace : ∃ C : ℝ, 0 < C ∧ ∀ {l kt n : ℕ} [NeZero l] [NeZero kt]
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (B : ℝ)
    (H : HostPar) (r : ℕ) (S : Finset (TileIndex kt kt)) (ω₀ ω : GridSpace (Site l) n Ωs) {n' : ℕ}
    (f : Fin n' ↪ Fin (Q.Y.num S)) (x : Fin n' → ℝ), SecPair Q B H r S ω₀ ω f x →
    ω₀ ∈ extTests Q B H r → ω ∈ extTests Q B H r → 0 < lateM H.u H.h (Q.τ r) →
    32 * sqNum B H.u H.h (Q.τ r) + 1 + 1 ≤ l →
    gridTime Q.g (Q.nd (r + 1)) - gridTime Q.g Q.n₀ = Q.τ r →
    (∀ i j v v', sqPt (Q.Y.site S ω₀ (f i)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v =
      sqPt (Q.Y.site S ω₀ (f j)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v' → i = j ∧ v = v') →
    (H.h < Real.exp (-sizeCut H.u) → ∀ i j v e,
      sqPt (Q.Y.site S ω₀ (f i)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v ≠
        sqOut (Q.Y.site S ω₀ (f j)) (32 * sqNum B H.u H.h (Q.τ r) + 1) e) →
    ∀ (w : Site l → ℂ) (G F : ℝ), 0 ≤ G → 0 ≤ F → (∀ z, ‖w z‖ ≤ G) →
    (∀ j, ∑ v, ‖(cmat (natPen Q H r ω) *ᵥ w)
      (sqPt (Q.Y.site S ω₀ (f j)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v)‖ ≤ F) →
    ∃ (K : Finset (Site l)) (wb φ : Site l → ℂ),
      (∀ z ∈ K, ∃ j v, sqPt (Q.Y.site S ω₀ (f j)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v = z) ∧
      ((K.card : ℝ) ≤ n' * (32 * sqNum B H.u H.h (Q.τ r) + 1 : ℕ) ^ 2) ∧
      (∀ z ∉ K, wb z = w z) ∧ (∀ z, ‖wb z‖ ≤ 2 * G) ∧
      (∀ z, (cmat (natPen Q H r ω₀) *ᵥ wb) z =
        (if z ∈ K then 0 else (cmat (natPen Q H r ω) *ᵥ w) z + φ z) +
          ∑ j, if Q.Y.site S ω₀ (f j) = z then (x j : ℂ) * wb z else 0) ∧
      ∑ z, ‖φ z‖ ≤ n' * ((4 * (32 * sqNum B H.u H.h (Q.τ r) + 1 : ℕ)) ^ 2 *
        Real.exp (-precU H.u) * G + 2 * F) ∧
      ∀ j, ‖w (Q.Y.site S ω₀ (f j))‖ ≤ (1 + 3 * varDev H.u * Real.exp (2 * sizeCut H.u)) *
          ‖wb (Q.Y.site S ω₀ (f j))‖ +
        4 * (32 * sqNum B H.u H.h (Q.τ r) + 1 : ℕ) * Real.exp (-precU H.u) * G +
        C * (1 + Real.log (32 * sqNum B H.u H.h (Q.τ r) + 1 : ℕ)) * F := by
  classical
  obtain ⟨C, hC, HC⟩ := site_square
  refine ⟨C, hC, ?_⟩
  intro l kt nn _ _ Ωs _ Q B H r S ω₀ ω n' f x hp h₀ h₁ hM hl hτ hdis hsep w G F hG hF hw hres
  have hσ : 0 ≤ varDev H.u := (Real.exp_pos _).le
  set N := sqNum B H.u H.h (Q.τ r) with hN
  set m := 32 * N + 1 with hm
  set c : Fin n' → Site l := fun j => Q.Y.site S ω₀ (f j) with hc
  have hlog : 0 ≤ Real.log (m : ℕ) := Real.log_natCast_nonneg _
  have hinjc : Function.Injective c := fun i j h => f.injective <| by
    refine f.injective.eq_iff.2 (hdis i j (sqCtr N) (sqCtr N) ?_).1
    change sqPt (c i) _ _ = sqPt (c j) _ _
    rw [h]
  rcases lt_or_ge H.h (Real.exp (-sizeCut H.u)) with hf | hf
  swap
  · -- the literal case
    have hN0 : N = 0 := by rw [hN]; unfold sqNum; exact ite_eq_right (not_lt.2 hf)
    refine ⟨∅, w, 0, by simp, by simpa using by positivity, fun _ _ => rfl, fun z =>
      (hw z).trans (by linarith), fun z => ?_, by simpa using by positivity, fun j => ?_⟩
    · rw [ite_eq_right (Finset.notMem_empty z), Pi.zero_apply, add_zero]
      have h1 : ∀ y, (natPen Q H r ω₀ z y : ℂ) = natPen Q H r ω z y + if z = y then
          ∑ j, (if c j = z then (x j : ℂ) else 0) else 0 := by
        intro y
        rw [site_pen_diff Q H r ω ω₀ z y]
        push_cast
        congr 1
        by_cases hzy : z = y
        · rw [ite_eq_left hzy, ite_eq_left hzy]
          by_cases hz : ∃ j, c j = z
          · obtain ⟨j, rfl⟩ := hz
            rw [Finset.sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (hinjc h))
              (by simp), ite_eq_left rfl]
            have := hp.literal hf j
            change nativeX _ _ _ _ _ (c j) = nativeX _ _ _ _ _ (c j) + x j at this
            rw [this]
            push_cast
            ring
          · have h2 := hp.off z (fun j v h => hz ⟨j, by
              rw [← h]
              have h3 : v = sqCtr N := by
                have h4 := v.1.isLt
                have h5 := v.2.isLt
                refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [sqCtr] <;> omega
              rw [h3]
              exact (sqPt_ctr _ _).1.symm⟩)
            rw [h2, sub_self, Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hz ⟨j, h⟩]
            simp
        · rw [ite_eq_right hzy, ite_eq_right hzy]; simp
      simp only [mulVec, dotProduct, Matrix.map_apply, h1, add_mul, Finset.sum_add_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
      rfl
    · have h1 : 0 ≤ 3 * varDev H.u * Real.exp (2 * sizeCut H.u) := by positivity
      have h2 := mul_nonneg h1 (norm_nonneg (w (c j)))
      have h3 : 0 ≤ 4 * (m : ℝ) * Real.exp (-precU H.u) * G := by positivity
      have h4 : 0 ≤ C * (1 + Real.log (m : ℕ)) * F := by positivity
      change ‖w (c j)‖ ≤ (1 + _) * ‖w (c j)‖ + _ + _
      linarith
  · -- the fine case
    have hinj : ∀ j, Function.Injective (sqPt (c j) m) := fun j => (sqPt_inj (by omega) (c j)).1
    have hfield : ∀ (ω : GridSpace (Site l) nn Ωs) (j : Fin n'),
        (fun y => √(lateM H.u H.h (Q.τ r)) *
          nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω (sqPt (c j) m y)) =
            sqField Q B H r ω (c j) := by
      intro ω j
      funext y
      simp only [sqField, Function.comp_apply, stdNative, hτ]
      rfl
    have happ := fun (ω : GridSpace (Site l) nn Ωs) (j : Fin n') (w : Site l → ℂ) (v : Sq m) =>
      (square_apply Q H r ω hl (c j) hM w v).trans (by rw [hfield ω j])
    have hex : ∀ j, ∃ wb : Sq m → ℂ, (∀ v, ‖wb v‖ ≤ 2 * G) ∧
        (∀ v, (cmat (chartPencil (lateM H.u H.h (Q.τ r)) H.d m
          (sqField Q B H r ω₀ (c j))) *ᵥ wb) v = (cmat (bdry ℝ m) *ᵥ (w ∘ sqOut (c j) m)) v +
            if v = sqCtr N then (x j : ℂ) * wb v else 0) ∧
        ∑ e, ‖(cmat (bdry ℝ m)ᵀ *ᵥ (wb - w ∘ sqPt (c j) m)) e‖ ≤
          (4 * m) ^ 2 * Real.exp (-precU H.u) * G + 2 * F ∧
        ‖(w ∘ sqPt (c j) m) (sqCtr N)‖ ≤ (1 + 3 * varDev H.u * Real.exp (2 * sizeCut H.u)) *
          ‖wb (sqCtr N)‖ + 4 * m * Real.exp (-precU H.u) * G + C * (1 + Real.log m) * F := by
      intro j
      obtain ⟨r1, r2⟩ := pair_rows hp h₀ h₁ hf j
      have hs := hp.fine hf j
      refine HC m (sqCtr N) _ _ (x j) _ _ G F _ _ hM hs.unit hs.unit' hs.flux hs.row
        (h₁ hf (c j)).1 r1 r2 (w ∘ sqPt (c j) m)
        (fun v => (cmat (natPen Q H r ω) *ᵥ w) (sqPt (c j) m v)) (w ∘ sqOut (c j) m) hG
        (fun e => hw _) ?_ (hres j)
      funext v
      have := happ ω j w v
      rw [Pi.add_apply]
      linear_combination -this
    choose wj hj1 hj2 hj3 hj4 using hex
    set sq : Fin n' × Sq m → Site l := fun p => sqPt (c p.1) m p.2 with hsq
    have hsqinj : Function.Injective sq := fun p q h => by
      obtain ⟨h1, h2⟩ := hdis p.1 q.1 p.2 q.2 h
      exact Prod.ext h1 h2
    set wb : Site l → ℂ := Function.extend sq (fun p => wj p.1 p.2) w with hwb
    have hwin : ∀ j v, wb (sqPt (c j) m v) = wj j v := fun j v =>
      hsqinj.extend_apply (fun p => wj p.1 p.2) w (j, v)
    set K : Finset (Site l) := Finset.univ.image sq with hK
    have hmem : ∀ z, z ∈ K ↔ ∃ p, sq p = z := fun z => by simp [hK]
    have hwout : ∀ z ∉ K, wb z = w z := fun z hz =>
      Function.extend_apply' _ _ _ fun h => hz ((hmem z).2 h)
    have hctr : ∀ j, sqPt (c j) m (sqCtr N) = c j := fun j => (sqPt_ctr _ _).1
    set φ : Site l → ℂ := fun z => if z ∈ K then 0 else
      ∑ j, ∑ v, (natPen Q H r ω z (sqPt (c j) m v) : ℂ) * (wj j v - w (sqPt (c j) m v)) with hφ
    refine ⟨K, wb, φ, fun z hz => ?_, ?_, hwout, fun z => ?_, fun z => ?_, ?_, fun j => ?_⟩
    · obtain ⟨p, hp⟩ := (hmem z).1 hz
      exact ⟨p.1, p.2, hp⟩
    · have h1 : K.card ≤ n' * (m * m) := Finset.card_image_le.trans (by
        simp [Finset.card_univ, Fintype.card_prod])
      calc (K.card : ℝ) ≤ ((n' * (m * m) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = _ := by push_cast; ring
    · by_cases hz : z ∈ K
      · obtain ⟨p, rfl⟩ := (hmem z).1 hz
        rw [hwin p.1 p.2]
        exact hj1 _ _
      · rw [hwout z hz]
        exact (hw z).trans (by linarith)
    · by_cases hz : z ∈ K
      · obtain ⟨⟨j, v⟩, rfl⟩ := (hmem z).1 hz
        rw [ite_eq_left hz, zero_add]
        have h1 : wb ∘ sqPt (c j) m = wj j := funext fun v => hwin j v
        have h2 : wb ∘ sqOut (c j) m = w ∘ sqOut (c j) m := funext fun e => hwout _ fun h => by
          obtain ⟨p, hp⟩ := (hmem _).1 h
          exact hsep hf p.1 j p.2 e hp
        have h3 := happ ω₀ j wb v
        rw [h1, h2] at h3
        refine h3.trans ?_
        have h4 := hj2 j v
        rw [show cmat _ = _ from rfl] at h4
        rw [h4, add_sub_cancel_left, Finset.sum_eq_single j]
        · have e1 : (c j = sq (j, v)) ↔ v = sqCtr N := by
            rw [← hctr j]
            exact ⟨fun h => (hinj j h).symm, fun h => by rw [h]⟩
          rw [show wb (sq (j, v)) = wj j v from hwin j v]
          exact if_congr e1.symm rfl rfl
        · intro i _ hi
          refine ite_eq_right fun h => hi ?_
          rw [show Q.Y.site S ω₀ (f i) = sqPt (c i) m (sqCtr N) from (hctr i).symm] at h
          exact (hdis i j _ _ h).1
        · simp
      · have hz' : ∀ j v, sqPt (c j) m v ≠ z := fun j v h => hz ((hmem z).2 ⟨(j, v), h⟩)
        rw [ite_eq_right hz, Finset.sum_eq_zero fun j _ => ite_eq_right fun h =>
          hz' j (sqCtr N) ((hctr j).trans h), add_zero]
        have h1 : ∀ y, natPen Q H r ω₀ z y = natPen Q H r ω z y := fun y => by
          rw [site_pen_diff Q H r ω ω₀ z y, hp.off z hz', sub_self, ite_self, add_zero]
        have h2 : ∑ y, (natPen Q H r ω z y : ℂ) * (wb y - w y) = φ z := by
          simp only [hφ]
          rw [ite_eq_right hz, ← Finset.sum_subset (Finset.subset_univ K), hK,
            Finset.sum_image fun p _ q _ h => hsqinj h, Fintype.sum_prod_type]
          · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by
              rw [show wb (sq (j, v)) = wj j v from hwin j v]
          · intro y _ hy
            rw [hwout y hy, sub_self, mul_zero]
        rw [← h2]
        simp only [mulVec, dotProduct, Matrix.map_apply, h1]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    · -- the flux
      have h1 : ∀ z, ‖φ z‖ ≤ ∑ j, ∑ e, if sqOut (c j) m e = z then
          ‖(cmat (bdry ℝ m)ᵀ *ᵥ (wj j - w ∘ sqPt (c j) m)) e‖ else 0 := by
        intro z
        by_cases hz : z ∈ K
        · simp only [hφ, ite_eq_left hz, norm_zero]
          exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun e _ => by
            split_ifs
            · exact norm_nonneg _
            · exact le_rfl
        · simp only [hφ, ite_eq_right hz]
          refine norm_sum_le_of_le _ fun j _ => ?_
          have h2 : ∑ v, (natPen Q H r ω z (sqPt (c j) m v) : ℂ) * (wj j v - w (sqPt (c j) m v)) =
              ∑ e, -((if sqOut (c j) m e = z then 1 else 0) *
                (cmat (bdry ℝ m)ᵀ *ᵥ (wj j - w ∘ sqPt (c j) m)) e) := by
            simp only [site_pen_out Q H r ω hl (c j) z fun v h => hz ((hmem z).2 ⟨(j, v), h⟩)]
            simp only [mulVec, dotProduct, Finset.mul_sum, neg_mul, Finset.sum_mul,
              Finset.sum_neg_distrib, Matrix.map_apply, Matrix.transpose_apply]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun v _ => ?_
            simp only [Pi.sub_apply, Function.comp_apply]
            ring
          rw [h2]
          refine norm_sum_le_of_le _ fun e _ => ?_
          rw [norm_neg, norm_mul]
          split_ifs <;> simp
      calc ∑ z, ‖φ z‖ ≤ ∑ z, ∑ j, ∑ e, (if sqOut (c j) m e = z then
            ‖(cmat (bdry ℝ m)ᵀ *ᵥ (wj j - w ∘ sqPt (c j) m)) e‖ else 0) :=
            Finset.sum_le_sum fun z _ => h1 z
        _ = ∑ j, ∑ e, ‖(cmat (bdry ℝ m)ᵀ *ᵥ (wj j - w ∘ sqPt (c j) m)) e‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
        _ ≤ ∑ _j : Fin n', ((4 * m) ^ 2 * Real.exp (-precU H.u) * G + 2 * F) :=
            Finset.sum_le_sum fun j _ => hj3 j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · have h1 := hj4 j
      rw [Function.comp_apply, hctr, ← hwin j, hctr] at h1
      exact h1

end

/-! ### The appended columns -/

/-- The rank of a real matrix is at most the rank of its complex copy. -/
private lemma site_rank_real {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    Module.finrank ℝ (LinearMap.range M.mulVecLin) ≤ (cmat M).rank := by
  set E := LinearMap.range M.mulVecLin with hE
  set R := (LinearMap.range (cmat M).mulVecLin).restrictScalars ℝ with hR
  have hmem : ∀ a ∈ E, ∀ z : ℂ, (fun x => z * (a x : ℂ)) ∈ R := by
    rintro a ⟨v, rfl⟩ z
    refine ⟨fun x => z * (v x : ℂ), ?_⟩
    funext x
    simp only [mulVecLin_apply, mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  let F : (E × E) →ₗ[ℝ] R :=
    { toFun := fun p => ⟨fun x => 1 * ((p.1 : V → ℝ) x : ℂ) + Complex.I * ((p.2 : V → ℝ) x : ℂ),
        R.add_mem (hmem _ p.1.property 1) (hmem _ p.2.property Complex.I)⟩
      map_add' := fun p q => Subtype.ext <| funext fun x => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun c p => Subtype.ext <| funext fun x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        ring }
  have hF : Function.Injective F := by
    intro p q h
    have h1 : ∀ x, 1 * ((p.1 : V → ℝ) x : ℂ) + Complex.I * ((p.2 : V → ℝ) x : ℂ) =
        1 * ((q.1 : V → ℝ) x : ℂ) + Complex.I * ((q.2 : V → ℝ) x : ℂ) := fun x =>
      congrFun (congrArg Subtype.val h) x
    refine Prod.ext (Subtype.ext (funext fun x => ?_)) (Subtype.ext (funext fun x => ?_))
    · simpa using congrArg Complex.re (h1 x)
    · simpa using congrArg Complex.im (h1 x)
  have h1 := LinearMap.finrank_le_finrank_of_injective hF
  have h2 : Module.finrank ℝ R = 2 * (cmat M).rank := by
    rw [← finrank_range_mulVecLin]
    exact finrank_real_of_complex (LinearMap.range (cmat M).mulVecLin)
  rw [Module.finrank_prod, h2] at h1
  omega

/-- **The appended columns**, §41.3 [inw:35.3]: for a real matrix `D` and two sites `y, z₀` there
are at most `rank D + 2` real columns of first norm at most one that span `Dv + αe_y + βe_{z₀}` for
all complex `v, α, β`, with coefficients at most twice the first norm. -/
private theorem site_added {V : Type*} [Fintype V] [DecidableEq V] (D : Matrix V V ℝ) (y z₀ : V) :
    ∃ (r₀ : ℕ) (Q : Matrix V (Fin r₀) ℝ), r₀ ≤ (cmat D).rank + 2 ∧ (∀ i, ∑ x, |Q x i| ≤ 1) ∧
      ∀ (v : V → ℂ) (α β : ℂ), ∃ c : Fin r₀ → ℂ,
        (∀ i, ‖c i‖ ≤ 2 * ∑ x, ‖(cmat D *ᵥ v) x + (Pi.single y α : V → ℂ) x +
          (Pi.single z₀ β : V → ℂ) x‖) ∧
        ∀ x, (cmat D *ᵥ v) x + (Pi.single y α : V → ℂ) x + (Pi.single z₀ β : V → ℂ) x =
          ∑ i, (Q x i : ℂ) * c i := by
  set E : Submodule ℝ (V → ℝ) := LinearMap.range D.mulVecLin ⊔
    Submodule.span ℝ {Pi.single y 1} ⊔ Submodule.span ℝ {Pi.single z₀ 1} with hE
  obtain ⟨b, hb1, hb2⟩ := firstNorm_basis E
  have hD : ∀ v : V → ℝ, D *ᵥ v ∈ E := fun v =>
    (le_sup_left.trans le_sup_left : LinearMap.range D.mulVecLin ≤ E) ⟨v, rfl⟩
  have hs : ∀ (i : V) (q : ℝ), Pi.single i q = q • (Pi.single i 1 : V → ℝ) := fun i q => by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hy : ∀ q : ℝ, (Pi.single y q : V → ℝ) ∈ E := fun q => by
    rw [hs]
    exact E.smul_mem _ ((le_sup_right.trans le_sup_left : _ ≤ E)
      (Submodule.mem_span_singleton_self _))
  have hz : ∀ q : ℝ, (Pi.single z₀ q : V → ℝ) ∈ E := fun q => by
    rw [hs]
    exact E.smul_mem _ ((le_sup_right : _ ≤ E) (Submodule.mem_span_singleton_self _))
  refine ⟨_, Matrix.of fun x i => (b i : V → ℝ) x, ?_, hb1, fun v α β => ?_⟩
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range D.mulVecLin ⊔
      Submodule.span ℝ {(Pi.single y 1 : V → ℝ)}) (Submodule.span ℝ {(Pi.single z₀ 1 : V → ℝ)})
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range D.mulVecLin)
      (Submodule.span ℝ {(Pi.single y 1 : V → ℝ)})
    have hone : ∀ i : V, Module.finrank ℝ (Submodule.span ℝ {(Pi.single i 1 : V → ℝ)}) = 1 :=
      fun i => finrank_span_singleton (by simp)
    have h3 := hone y
    have h4 := hone z₀
    have h5 := site_rank_real D
    rw [← hE] at h1
    omega
  · have hre : ∀ x, ((cmat D *ᵥ v) x).re = (D *ᵥ fun z => (v z).re) x := fun x => by
      simp [mulVec, dotProduct]
    have him : ∀ x, ((cmat D *ᵥ v) x).im = (D *ᵥ fun z => (v z).im) x := fun x => by
      simp [mulVec, dotProduct]
    have hsre : ∀ (i x : V) (q : ℂ), ((Pi.single i q : V → ℂ) x).re =
        (Pi.single i q.re : V → ℝ) x := fun i x q => by
      simp only [Pi.single_apply]; split_ifs <;> simp
    have hsim : ∀ (i x : V) (q : ℂ), ((Pi.single i q : V → ℂ) x).im =
        (Pi.single i q.im : V → ℝ) x := fun i x q => by
      simp only [Pi.single_apply]; split_ifs <;> simp
    obtain ⟨c, hc1, hc2⟩ := firstNorm_complex E b hb2 (fun x => (cmat D *ᵥ v) x +
      (Pi.single y α : V → ℂ) x + (Pi.single z₀ β : V → ℂ) x)
      (by
        have := E.add_mem (E.add_mem (hD fun z => (v z).re) (hy α.re)) (hz β.re)
        convert this using 1
        funext x
        simp only [Complex.add_re, hre, hsre, Pi.add_apply])
      (by
        have := E.add_mem (E.add_mem (hD fun z => (v z).im) (hy α.im)) (hz β.im)
        convert this using 1
        funext x
        simp only [Complex.add_im, him, hsim, Pi.add_apply])
    exact ⟨c, hc1, fun x => (hc2 x).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)⟩

/-! ### The equation at the anchor -/

/-- **(41.3) [eq:D18]**, §41.2 [inw:35.2]: from the restored equation of `w` at the point, that of
`w̄` at the anchor and the native pencil on `w̄`, the matrix `G⁻¹` of the anchor applied to `w̄` is
the source `F₀ = μe_y − D_Sw̄ − Pd(z₀)w̄(z₀)e_{z₀}` minus the shifts `Pd + x` at the varied sites,
plus `e₀`, small in the first norm, plus `e₁ = β(ν − ν^a)w` off the squares. -/
private theorem site_eq {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {s : Fin n → V}
    {K : Finset V}
    (hs : Function.Injective s) {y z₀ : V} (hy : y ∉ K) (hz₀ : ∀ j, s j ≠ z₀) {β : ℝ} (hβ : 0 ≤ β)
    {μ : ℂ} {x : Fin n → ℝ} {Pd : V → ℝ} (hPd : ∀ z, Pd z ≠ 0 → (∃ j, s j = z) ∨ z = z₀)
    {ν ν₀ w wb φ Pw Pb Tw Tb Dw L : V → ℂ}
    (h1 : ∀ z, (if z = y then μ else 0) = -Pw z - β * ν z * w z - Tw z)
    (h2 : ∀ z, L z = -Pb z - β * ν₀ z * wb z - Tb z - (Dw z + Pd z * wb z))
    (h3 : ∀ z, Pb z = (if z ∈ K then 0 else Pw z + φ z) +
      ∑ j, if s j = z then (x j : ℂ) * wb z else 0) (hoff : ∀ z ∉ K, wb z = w z) :
    ∃ e₀ e₁ : V → ℂ, (∀ z, L z = (-Dw z + (Pi.single y μ : V → ℂ) z +
        (Pi.single z₀ (-(Pd z₀ * wb z₀)) : V → ℂ) z) -
        (∑ j, if s j = z then ((Pd (s j) + x j : ℝ) : ℂ) * wb z else 0) + (e₀ z + e₁ z)) ∧
      ∑ z, ‖e₀ z‖ ≤ (∑ z, ‖φ z‖) + (∑ z, ‖Tw z‖) + (∑ z, ‖Tb z‖) + ∑ z ∈ K, β * ‖ν₀ z‖ * ‖wb z‖ ∧
      ∀ z, ‖e₁ z‖ ≤ ‖(β : ℂ) * (ν₀ z - ν z) * w z‖ := by
  refine ⟨fun z => if z ∈ K then -(β * ν₀ z * wb z) - Tb z else -φ z + Tw z - Tb z,
    fun z => if z ∈ K then 0 else β * (ν z - ν₀ z) * w z, fun z => ?_, ?_, fun z => ?_⟩
  · have hP : (Pd z : ℂ) * wb z = (Pi.single z₀ (Pd z₀ * wb z₀) : V → ℂ) z +
        ∑ j, if s j = z then ((Pd (s j) : ℝ) : ℂ) * wb z else 0 := by
      by_cases hj : ∃ j, s j = z
      · obtain ⟨j, rfl⟩ := hj
        rw [Pi.single_eq_of_ne (hz₀ j), Finset.sum_eq_single j
          (fun i _ hi => ite_eq_right fun h => hi (hs h)) (by simp), ite_eq_left rfl, zero_add]
      · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hj ⟨j, h⟩, add_zero]
        by_cases hz : z = z₀
        · rw [hz, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hz]
          have : Pd z = 0 := by
            by_contra h
            exact (hPd z h).elim hj hz
          rw [this]; simp
    have hsum : (∑ j, if s j = z then ((Pd (s j) + x j : ℝ) : ℂ) * wb z else 0) =
        (∑ j, if s j = z then ((Pd (s j) : ℝ) : ℂ) * wb z else 0) +
          ∑ j, if s j = z then (x j : ℂ) * wb z else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · push_cast; ring
      · simp
    have hneg : (Pi.single z₀ (-(Pd z₀ * wb z₀)) : V → ℂ) z =
        -(Pi.single z₀ (Pd z₀ * wb z₀) : V → ℂ) z := by rw [Pi.single_neg]; rfl
    have hy1 : (Pi.single y μ : V → ℂ) z = if z = y then μ else 0 := Pi.single_apply _ _ _
    have h2z := h2 z
    have h3z := h3 z
    rw [hsum, hneg]
    by_cases hz : z ∈ K
    · have hzy : z ≠ y := fun h => hy (h ▸ hz)
      rw [ite_eq_right hzy] at hy1
      rw [ite_eq_left hz] at h3z
      simp only [ite_eq_left hz]
      linear_combination h2z - h3z - hP - hy1
    · rw [h1 z] at hy1
      rw [ite_eq_right hz] at h3z
      simp only [ite_eq_right hz, h2z]
      rw [hoff z hz] at h3z hP ⊢
      linear_combination -h3z - hP - hy1
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K) fun z =>
      ‖if z ∈ K then -(β * ν₀ z * wb z) - Tb z else -φ z + Tw z - Tb z‖]
    have e1 : ∑ z with z ∈ K, ‖if z ∈ K then -(β * ν₀ z * wb z) - Tb z else
        -φ z + Tw z - Tb z‖ ≤ ∑ z with z ∈ K, (β * ‖ν₀ z‖ * ‖wb z‖ + ‖Tb z‖) :=
      Finset.sum_le_sum fun z hz => by
        rw [ite_eq_left (Finset.mem_filter.1 hz).2]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
    have e2 : ∑ z with z ∉ K, ‖if z ∈ K then -(β * ν₀ z * wb z) - Tb z else
        -φ z + Tw z - Tb z‖ ≤ ∑ z with z ∉ K, (‖φ z‖ + ‖Tw z‖ + ‖Tb z‖) :=
      Finset.sum_le_sum fun z hz => by
        rw [ite_eq_right (Finset.mem_filter.1 hz).2]
        refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
        rw [norm_neg]
    have e3 : ∑ z with z ∉ K, (‖φ z‖ + ‖Tw z‖) ≤ ∑ z, (‖φ z‖ + ‖Tw z‖) :=
      Finset.sum_le_univ_sum_of_nonneg fun z => by positivity
    have e4 := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K) fun z => ‖Tb z‖
    have e5 : ∑ z with z ∈ K, β * ‖ν₀ z‖ * ‖wb z‖ = ∑ z ∈ K, β * ‖ν₀ z‖ * ‖wb z‖ :=
      Finset.sum_congr (by ext; simp) fun _ _ => rfl
    simp only [Finset.sum_add_distrib] at e1 e2 e3
    linarith
  · by_cases hz : z ∈ K
    · simp only [ite_eq_left hz, norm_zero]
      exact norm_nonneg _
    · simp only [ite_eq_right hz, norm_mul, norm_sub_rev (ν z)]
      exact le_rfl

/-! ### The other outstanding tiles -/

/-- An element of `A` adjacent to a part belongs to the part. -/
private lemma site_part_closed {α : Type*} [Finite α] {G : SimpleGraph α} {A P : Finset α}
    (hP : P ∈ partsIn G A) {a a' : α} (ha : a ∈ A) (ha' : a' ∈ P) (h : G.Adj a' a) : a ∈ P := by
  classical
  unfold partsIn at hP
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
  unfold partOf at ha' ⊢
  rw [Finset.mem_filter] at ha' ⊢
  obtain ⟨-, h1, h2, h3⟩ := ha'
  refine ⟨ha, h1, ha, h3.trans (SimpleGraph.Adj.reachable ?_)⟩
  simpa using h

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {κ A₀ a ε N0 AF D : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs}
  {K : StageConst} {H : HostPar}

/-- The other outstanding tiles are at the distance `> e^{10T_r}` from a tested part, §31.2. -/
private theorem site_apart {r : ℕ} {S : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs}
    (h : Q.Tested K H r S ω) {b b' : TileIndex kt kt} (hb : b ∈ Q.out K H ω (r - 1) \ S)
    (hb' : b' ∈ S) : Real.exp (10 * Q.τ r) < Q.ds b' b := by
  by_contra hd
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
  refine h2 (site_part_closed h.1 h1 hb' ?_)
  unfold actGraph
  refine Or.inl ?_
  unfold distGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun e => h2 (e ▸ hb'), Or.inl (not_lt.1 hd)⟩

/-- The entries of a sum of signed blocks: each tile has the first norm at most `u^κ`, (42.1)
[eq:L35]. -/
private theorem site_blocks_sum (hR : Q.Resid H κ) (ω : GridSpace (Site l) n Ωs)
    (A : Finset (TileIndex kt kt)) :
    ∑ x, ∑ z, ‖(∑ b ∈ A, Q.Rs ω b) x z‖ ≤ A.card * H.u ^ κ := by
  have hone : ∀ b, ∑ x, ∑ z, ‖Q.Rs ω b x z‖ ≤ H.u ^ κ := by
    intro b
    obtain ⟨N, W, s, q, -, hW⟩ := hR.factor b
    obtain ⟨h, -, -⟩ := hW ω
    have h1 : ∀ x z, ‖Q.Rs ω b x z‖ ≤ ∑ i, |W ω x i| * |W ω z i| := by
      intro x z
      have e : Q.Rs ω b x z = ((∑ i, W ω x i * s ω i * W ω z i : ℝ) : ℂ) := by
        rw [h.eq, AndersonEdge.toC, Matrix.map_apply, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left (h.coeff i) (abs_nonneg (W ω x i))
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    calc ∑ x, ∑ z, ‖Q.Rs ω b x z‖ ≤ ∑ x, ∑ z, ∑ i, |W ω x i| * |W ω z i| :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => h1 x z
      _ = ∑ i, (∑ x, |W ω x i|) ^ 2 := by
          simp only [sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_comm
      _ ≤ _ := h.cols
  calc ∑ x, ∑ z, ‖(∑ b ∈ A, Q.Rs ω b) x z‖ ≤ ∑ x, ∑ z, ∑ b ∈ A, ‖Q.Rs ω b x z‖ :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => by
          rw [Matrix.sum_apply]; exact norm_sum_le _ _
    _ = ∑ b ∈ A, ∑ x, ∑ z, ‖Q.Rs ω b x z‖ := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    _ ≤ ∑ _b ∈ A, H.u ^ κ := Finset.sum_le_sum fun b _ => hone b
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The residual of a part of charge at most `M` has the first norm at most `|S|u^κ + u^{0.025}M`,
(33.2) [eq:L12] with (42.1) [eq:L35]. -/
private theorem site_part_sum (hR : Q.Resid H κ) (ω : GridSpace (Site l) n Ωs)
    (S : Finset (TileIndex kt kt)) :
    ∑ x, |∑ b ∈ S, Q.Pe ω b x| ≤ H.u ^ (0.025 : ℝ) * ∑ b ∈ S, Q.B ω b ∧
      ∑ x, ∑ z, ‖tilePt (Q.R 1 ω) S x z‖ ≤
        S.card * H.u ^ κ + H.u ^ (0.025 : ℝ) * ∑ b ∈ S, Q.B ω b := by
  have h1 := (AsmPath.jump_mass (hR.jump ω S)).trans (hR.mass ω S).1
  refine ⟨h1, ?_⟩
  rw [site_split]
  have h2 : ∀ x, ∑ z, ‖diagonal (fun x => ((∑ b ∈ S, Q.Pe ω b x : ℝ) : ℂ)) x z‖ =
      |∑ b ∈ S, Q.Pe ω b x| := by
    intro x
    rw [Finset.sum_eq_single x (fun z _ hz => by rw [diagonal_apply_ne _ (Ne.symm hz), norm_zero])
      (by simp), diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ ∑ x, ∑ z, (‖diagonal (fun x => ((∑ b ∈ S, Q.Pe ω b x : ℝ) : ℂ)) x z‖ +
        ‖(∑ b ∈ S, Q.Rs ω b) x z‖) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => norm_add_le _ _
    _ = (∑ x, |∑ b ∈ S, Q.Pe ω b x|) + ∑ x, ∑ z, ‖(∑ b ∈ S, Q.Rs ω b) x z‖ := by
        simp only [Finset.sum_add_distrib, h2]
    _ ≤ _ := by linarith [site_blocks_sum hR ω S]

/-- The moved diagonal of any set of tiles is polynomially bounded, by its form bound (22.3)
[eq:G29] at a unit vector. -/
private theorem site_diag (κ : ℝ) (hκ : 0 < κ) : ∃ p u₀ : ℝ, 0 < p ∧ 1 ≤ u₀ ∧
    ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (A₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam),
      u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → RestartScale l H.u H.h (4 - H.d) →
      ∀ (ω : GridSpace (Site l) n Ωs) (A : Finset (TileIndex kt kt)) x,
        |∑ b ∈ A, Q.Pe ω b x| ≤ 2 * H.u ^ p := by
  obtain ⟨p, u₁, hp, H1⟩ := rule_potForm κ hκ.le
  refine ⟨p, max u₁ 1, hp, le_max_right _ _, ?_⟩
  intro H K l kt n _ _ Ωs _ Q A₀ a ε N0 AF D 𝒞 hu hQ hS ω A x
  have hu1 : 1 ≤ H.u := (le_max_right _ _).trans hu
  have h := H1 H.u ((le_max_left _ _).trans hu) l H.h (4 - H.d) _ _ hS
    (hQ.resid.localSq ω A) (hQ.resid.jump ω A) (Pi.single x 1)
  have e1 : ∀ Z : Site l → ℝ, ∑ y, Z y * ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2 = Z x := by
    intro Z
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy]; simp) (by simp)]
    simp
  have e2 : ∑ y, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2 = 1 := by
    simpa using e1 fun _ => 1
  have e3 : (star (Pi.single x (1 : ℂ) : Site l → ℂ) ⬝ᵥ (((4 : ℂ) •
      (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ Pi.single x 1)).re ≤ 4 := by
    have : star (Pi.single x (1 : ℂ) : Site l → ℂ) = Pi.single x 1 := by
      funext y
      by_cases h : y = x
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [this, single_dotProduct, one_mul, mulVec_single_one, Matrix.col_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Complex.sub_re]
    have h0 : 0 ≤ (Anderson2D.hopping l x x).re := by
      simp only [Anderson2D.hopping, Matrix.of_apply, Complex.add_re]
      have : ∀ (q : Prop) [Decidable q], 0 ≤ (if q then (1 : ℂ) else 0).re := fun q _ => by
        split_ifs <;> simp
      have a1 := this (x = x + (1, 0))
      have a2 := this (x = x - (1, 0))
      have a3 := this (x = x + (0, 1))
      have a4 := this (x = x - (0, 1))
      linarith
    simp only [smul_eq_mul, mul_one]
    norm_num
    linarith
  rw [e1, e2, mul_one] at h
  have h2 : H.u ^ p * H.h ^ 2 ≤ H.u ^ p := mul_le_of_le_one_right
    (Real.rpow_nonneg (by linarith) _) (pow_le_one₀ hS.mesh.1.le hS.mesh.2)
  have h3 : 1 ≤ H.u ^ p := Real.one_le_rpow hu1 hp.le
  rw [abs_neg] at h
  linarith

/-- **The remote rows**, §41.2 [inw:35.2]: the residuals of the outstanding tiles outside a tested
part `S` meet a vector only at sites at the scaled distance `> e^{10t}` from the region of `S`. If
it is at most `ρ` there, their contribution has the first norm at most
`(l²·2u^p + |A|u^κ)ρ`. -/
private theorem site_remote (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {r : ℕ}
    {S : Finset (TileIndex kt kt)}
    {ω : GridSpace (Site l) n Ωs} (h : Q.Tested K H r S ω) {p ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ x, |∑ b ∈ Q.out K H ω (r - 1) \ S, Q.Pe ω b x| ≤ 2 * H.u ^ p) (v : Site l → ℂ)
    (hv : ∀ z, (∀ s ∈ tileReg Q.Fa S, Real.exp (10 * Q.τ r) < H.h * torusDist s z) →
      ‖v z‖ ≤ ρ) :
    ∑ z, ‖(tilePt (Q.R 1 ω) (Q.out K H ω (r - 1) \ S) *ᵥ v) z‖ ≤
      ((l : ℝ) ^ 2 * (2 * H.u ^ p) + (Q.out K H ω (r - 1) \ S).card * H.u ^ κ) * ρ := by
  set A := Q.out K H ω (r - 1) \ S with hA
  have hfar : ∀ b ∈ A, ∀ z ∈ Q.Fa b, ‖v z‖ ≤ ρ := by
    intro b hb z hz
    refine hv z fun s hs => ?_
    unfold tileReg at hs
    obtain ⟨b', hb', hs'⟩ := Finset.mem_biUnion.1 hs
    exact (site_apart h hb hb').trans_le (hQ.tiles.2.2.2.2 b' b s hs' z hz).1
  have hent : ∀ x z, ‖tilePt (Q.R 1 ω) A x z * v z‖ ≤
      (‖diagonal (fun x => ((∑ b ∈ A, Q.Pe ω b x : ℝ) : ℂ)) x z‖ +
        ‖(∑ b ∈ A, Q.Rs ω b) x z‖) * ρ := by
    intro x z
    by_cases h0 : tilePt (Q.R 1 ω) A x z = 0
    · rw [h0, zero_mul, norm_zero]; positivity
    · obtain ⟨b, hb, hne⟩ : ∃ b ∈ A, Q.R 1 ω b x z ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h0 (by rw [tilePt, Matrix.sum_apply]; exact Finset.sum_eq_zero hc)
      have hz : z ∈ Q.Fa b := by
        by_contra hz
        refine hne ?_
        have h1 : Q.Rs ω b x z = 0 := by
          by_contra h1; exact hz ((hQ.resid.supp ω b).1 x z h1).2
        rw [AsmPath.R, Matrix.add_apply, h1, zero_add]
        by_cases hxz : x = z
        · subst hxz
          have h2 : Q.Pe ω b x = 0 := by
            by_contra h2; exact hz ((hQ.resid.supp ω b).2.1 x (Or.inr h2))
          simp [h2]
        · exact diagonal_apply_ne _ hxz
      rw [norm_mul, site_split]
      exact mul_le_mul (norm_add_le _ _) (hfar b hb z hz) (norm_nonneg _) (by positivity)
  have h2 : ∀ x, ∑ z, ‖diagonal (fun x => ((∑ b ∈ A, Q.Pe ω b x : ℝ) : ℂ)) x z‖ =
      |∑ b ∈ A, Q.Pe ω b x| := by
    intro x
    rw [Finset.sum_eq_single x (fun z _ hz => by rw [diagonal_apply_ne _ (Ne.symm hz), norm_zero])
      (by simp), diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs]
  have hcard : (Finset.univ : Finset (Site l)).card = l ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  calc ∑ x, ‖(tilePt (Q.R 1 ω) A *ᵥ v) x‖
      ≤ ∑ x, ∑ z, (‖diagonal (fun x => ((∑ b ∈ A, Q.Pe ω b x : ℝ) : ℂ)) x z‖ +
        ‖(∑ b ∈ A, Q.Rs ω b) x z‖) * ρ :=
        Finset.sum_le_sum fun x _ => norm_sum_le_of_le _ fun z _ => hent x z
    _ = ((∑ x, |∑ b ∈ A, Q.Pe ω b x|) + ∑ x, ∑ z, ‖(∑ b ∈ A, Q.Rs ω b) x z‖) * ρ := by
        simp only [← Finset.sum_mul, Finset.sum_add_distrib, h2]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ (site_blocks_sum hQ.resid ω A)) hρ
        refine (Finset.sum_le_sum fun x _ => hd x).trans (le_of_eq ?_)
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

/-! ### The point of the section lies in the event -/

/-- A constant is absorbed by a gap of the exponents. -/
private lemma site_absorb {c x y : ℝ} (h : c ≤ 1 + (y - x)) : c * Real.exp x ≤ Real.exp y := by
  have h1 := Real.add_one_le_exp (y - x)
  calc c * Real.exp x ≤ Real.exp (y - x) * Real.exp x :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le
    _ = Real.exp y := by rw [← Real.exp_add]; congr 1; ring

/-- The first norm of `Mv` is at most the first norm of `M` times the maximum of `v`. -/
private lemma site_mul_sum {V : Type*} [Fintype V] (M : Matrix V V ℂ) (v : V → ℂ) {q : ℝ}
    (hv : ∀ z, ‖v z‖ ≤ q) : ∑ x, ‖(M *ᵥ v) x‖ ≤ (∑ x, ∑ z, ‖M x z‖) * q := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun z _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hv z) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
-- the sizes of eight terms are compared in one context
/-- **The point of a section lies in the forbidden event**, §41.3 [inw:35.3], (41.3) [eq:D18] and
(40.2) [eq:D13]: `d₀` is the state of the anchor, `d` that of the point, `w` the normalized column
at the point, `w̄` its replacement, `D` and `Pd` the unmarked part and the diagonal of the residual.
All costs are at most powers of `e^b` with `2000b ≤ R`, and `1000R + 100b ≤ t/2`. -/
private theorem site_core {l n r₀ : ℕ} [NeZero l] {Hm : Matrix (Site l) (Site l) ℂ}
    (hH : Hm.IsHermitian)
    (hT : Hmᵀ = Hm) {E R b t : ℝ} {d₀ d : RespData l} (hd₀ : SrcRoot d₀) (hd : SrcRoot d)
    (hβ : d₀.β = d.β) (hdet : IsUnit (fieldPencil Hm E d₀.β d₀.ν).det)
    (hG : d₀.G = (fieldPencil Hm E d₀.β d₀.ν)⁻¹)
    (hcap₀ : ∀ x z, ‖d₀.G x z‖ + 1 / d₀.y x ≤ Real.exp b)
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp b) {s : Fin n → Site l}
    (hs : Function.Injective s) {K : Finset (Site l)} (hK : (K.card : ℝ) * d.β ≤ Real.exp (b - t))
    {y z₀ : Site l} (hy : y ∉ K) (hz₀ : ∀ j, s j ≠ z₀) {Pd : Site l → ℝ}
    (hPd : ∀ z, Pd z ≠ 0 → (∃ j, s j = z) ∨ z = z₀) (hPd1 : ∀ z, |Pd z| ≤ Real.exp b)
    {D : Matrix (Site l) (Site l) ℝ} (hD : ∑ x, ∑ z, ‖cmat D x z‖ ≤ Real.exp b)
    {Q : Matrix (Site l) (Fin r₀) ℝ} (hQ : ∀ i, ∑ x, |Q x i| ≤ 1)
    (hQ' : ∀ (v : Site l → ℂ) (α β : ℂ), ∃ c : Fin r₀ → ℂ,
      (∀ i, ‖c i‖ ≤ 2 * ∑ x, ‖(cmat D *ᵥ v) x + (Pi.single y α : Site l → ℂ) x +
        (Pi.single z₀ β : Site l → ℂ) x‖) ∧
      ∀ x, (cmat D *ᵥ v) x + (Pi.single y α : Site l → ℂ) x + (Pi.single z₀ β : Site l → ℂ) x =
        ∑ i, (Q x i : ℂ) * c i)
    {ξ : Fin n → ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)} (hx : ∀ j, |ξ j + p.1 j + p.2 j| ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ Real.exp (5 * b)) {w wb φ Pw Pb Tw Tb : Site l → ℂ}
    (h1 : ∀ z, (if z = y then (μ : ℂ) else 0) = -Pw z - d₀.β * d.ν z * w z - Tw z)
    (h2 : ∀ z, (d₀.G⁻¹ *ᵥ wb) z = -Pb z - d₀.β * d₀.ν z * wb z - Tb z -
      ((cmat D *ᵥ wb) z + Pd z * wb z))
    (h3 : ∀ z, Pb z = (if z ∈ K then 0 else Pw z + φ z) +
      ∑ j, if s j = z then ((ξ j + p.1 j + p.2 j : ℝ) : ℂ) * wb z else 0)
    (hoff : ∀ z ∉ K, wb z = w z) (hwb : ∀ z, ‖wb z‖ ≤ 2 * Real.exp (5 * b))
    (hφ : ∑ z, ‖φ z‖ ≤ Real.exp (8 * b - t)) (hTw : ∑ z, ‖Tw z‖ ≤ Real.exp (-t))
    (hTb : ∑ z, ‖Tb z‖ ≤ Real.exp (-t))
    (hsmall : √(l2sq (Rmat d *ᵥ w)) ≤ Real.exp (5 * b - 1000 * R))
    (hn : (n : ℝ) ≤ Real.exp b) (hr₀ : (r₀ : ℝ) ≤ Real.exp b) (hb : 10 ≤ b) (hbR : 2000 * b ≤ R)
    (ht : 1000 * R + 100 * b ≤ t / 2) {𝒟 : Finset (Finset (Fin n))}
    (hlist : ∃ D ∈ 𝒟, ∀ i ∈ D, Real.exp (-(R / 5)) ≤ ‖wb (s i)‖) :
    p ∈ centeredWitness R (((augCols s Q).map Complex.ofReal)ᵀ * d₀.G *
      (augCols s Q).map Complex.ofReal) (site_rows d₀ (augCols s Q)) 𝒟
        fun j => Pd (s j) + ξ j := by
  have hβ0 : 0 < d.β := hd.2.1
  have hy₀ : ∀ z, 0 < d₀.y z := hd₀.2.2.1
  have hyd : ∀ z, 0 < d.y z := hd.2.2.1
  have hE1 : ∀ q : ℝ, 0 < Real.exp q := Real.exp_pos
  have hν₀ : ∀ z, ‖d₀.ν z‖ ≤ Real.exp b := fun z => by
    rw [hd₀.2.2.2.1 z]
    linarith [hcap₀ z z, one_div_pos.2 (hy₀ z)]
  have hν : ∀ z, ‖d.ν z‖ ≤ Real.exp b := fun z => by
    rw [hd.2.2.2.1 z]
    linarith [hcap z z, one_div_pos.2 (hyd z)]
  have hylow : ∀ {d : RespData l}, (∀ z, 0 < d.y z) →
      (∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp b) → ∀ z, Real.exp (-b) ≤ d.y z := by
    intro d h h' z
    rw [Real.exp_neg]
    refine inv_le_of_inv_le₀ (h z) ?_
    rw [← one_div]
    linarith [h' z z, norm_nonneg (d.G z z)]
  have hyup : ∀ z, d₀.y z ≤ Real.exp b := fun z =>
    ((le_abs_self _).trans (Complex.abs_im_le_norm (d₀.ν z))).trans (hν₀ z)
  -- the equation at the anchor
  obtain ⟨e₀, e₁, heq, he0, he1⟩ := site_eq (L := d₀.G⁻¹ *ᵥ wb) (Dw := cmat D *ᵥ wb)
    (x := fun j => ξ j + p.1 j + p.2 j) hs hy hz₀ (hβ ▸ hβ0.le) hPd h1 h2 h3 hoff
  obtain ⟨c, hc1, hc2⟩ := hQ' (-wb) (μ : ℂ) (-(Pd z₀ * wb z₀))
  have hneg : ∀ z, (cmat D *ᵥ (-wb)) z = -(cmat D *ᵥ wb) z := fun z => by
    rw [mulVec_neg, Pi.neg_apply]
  simp only [hneg] at hc1 hc2
  -- the source
  have hsingle : ∀ (i : Site l) (q : ℂ), ∑ x, ‖(Pi.single i q : Site l → ℂ) x‖ = ‖q‖ := by
    intro i q
    rw [Finset.sum_eq_single i (fun x _ hx => by rw [Pi.single_eq_of_ne hx, norm_zero]) (by simp),
      Pi.single_eq_same]
  have hF : ∑ x, ‖-(cmat D *ᵥ wb) x + (Pi.single y (μ : ℂ) : Site l → ℂ) x +
      (Pi.single z₀ (-(Pd z₀ * wb z₀)) : Site l → ℂ) x‖ ≤ 5 * Real.exp (6 * b) := by
    have g1 := site_mul_sum (cmat D) wb hwb
    have g2 := mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ 2 * Real.exp (5 * b))
    have g3 : |Pd z₀| * ‖wb z₀‖ ≤ Real.exp b * (2 * Real.exp (5 * b)) :=
      mul_le_mul (hPd1 z₀) (hwb z₀) (norm_nonneg _) (hE1 _).le
    have g4 : Real.exp b * (2 * Real.exp (5 * b)) = 2 * Real.exp (6 * b) := by
      rw [show 6 * b = b + 5 * b by ring, Real.exp_add]; ring
    have g5 : Real.exp (5 * b) ≤ Real.exp (6 * b) := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ ∑ x, (‖(cmat D *ᵥ wb) x‖ + ‖(Pi.single y (μ : ℂ) : Site l → ℂ) x‖ +
          ‖(Pi.single z₀ (-(Pd z₀ * wb z₀)) : Site l → ℂ) x‖) :=
          Finset.sum_le_sum fun x _ => (norm_add_le _ _).trans (add_le_add_left
            ((norm_add_le _ _).trans (by rw [norm_neg])) _)
      _ = (∑ x, ‖(cmat D *ᵥ wb) x‖) + μ + |Pd z₀| * ‖wb z₀‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsingle, hsingle, norm_neg, norm_mul,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hμ, Real.norm_eq_abs]
      _ ≤ _ := by linarith
  -- the error in the first norm
  have hKe : ∑ z ∈ K, d₀.β * ‖d₀.ν z‖ * ‖wb z‖ ≤ 2 * Real.exp (7 * b - t) := by
    calc _ ≤ ∑ _z ∈ K, d.β * (2 * Real.exp (6 * b)) := Finset.sum_le_sum fun z _ => by
          rw [hβ, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hβ0.le
          refine (mul_le_mul (hν₀ z) (hwb z) (norm_nonneg _) (hE1 _).le).trans (le_of_eq ?_)
          rw [show 6 * b = b + 5 * b by ring, Real.exp_add]; ring
      _ = K.card * d.β * (2 * Real.exp (6 * b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Real.exp (b - t) * (2 * Real.exp (6 * b)) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by rw [show 7 * b - t = (b - t) + 6 * b by ring, Real.exp_add]; ring
  have he0' : ∑ x, ‖e₀ x‖ ≤ Real.exp (10 * b - t) := by
    have g1 : Real.exp (-t) ≤ Real.exp (8 * b - t) := Real.exp_le_exp.2 (by linarith)
    have g2 : Real.exp (7 * b - t) ≤ Real.exp (8 * b - t) := Real.exp_le_exp.2 (by linarith)
    have g3 : 5 * Real.exp (8 * b - t) ≤ Real.exp (10 * b - t) := site_absorb (by linarith)
    linarith
  -- the error in the weighted norm
  have he1' : √(l2sq fun z => e₁ z / √(d₀.β * d₀.y z)) ≤ Real.exp (8 * b - 1000 * R) := by
    have g0 : ∀ z, ‖d₀.ν z - d.ν z‖ ≤ 2 * Real.exp (2 * b) * √(d₀.y z * d.y z) := by
      intro z
      have g1 : Real.exp (-b) ≤ √(d₀.y z * d.y z) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact mul_le_mul (hylow hy₀ hcap₀ z) (hylow hyd hcap z) (hE1 _).le (hy₀ z).le
      calc _ ≤ 2 * Real.exp b := (norm_sub_le _ _).trans (by linarith [hν₀ z, hν z])
        _ = 2 * Real.exp (2 * b) * Real.exp (-b) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left g1 (by positivity)
    have g1 := anchor_e1 d d₀ hyd hy₀ hβ g0 w
    have g2 : l2sq (fun z => e₁ z / √(d₀.β * d₀.y z)) ≤
        l2sq (fun z => (d₀.β : ℂ) * (d₀.ν z - d.ν z) * w z / √(d₀.β * d₀.y z)) := by
      refine Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_div, norm_div]
      exact div_le_div_of_nonneg_right (he1 z) (norm_nonneg _)
    refine (Real.sqrt_le_sqrt (g2.trans g1)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc _ ≤ 2 * Real.exp (2 * b) * Real.exp (5 * b - 1000 * R) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 2 * Real.exp (7 * b - 1000 * R) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := site_absorb (by linarith)
  -- the weighted norm of the replaced vector
  have hδ : √(l2sq (Rmat d₀ *ᵥ wb)) ≤ Real.exp (8 * b - 1000 * R) := by
    have g0 : ∀ z, d₀.y z ≤ Real.exp (2 * b) * d.y z := fun z => by
      refine (hyup z).trans ?_
      calc Real.exp b = Real.exp (2 * b) * Real.exp (-b) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hylow hyd hcap z) (hE1 _).le
    have g1 := anchor_weighted d d₀ hyd (fun z => (hy₀ z).le) hβ (hβ ▸ hβ0.le) g0 w wb hoff
    have g2 : l2sq (Rmat d *ᵥ w) ≤ Real.exp (10 * b - 2000 * R) := by
      have := (Real.sqrt_le_left (hE1 _).le).1 hsmall
      refine this.trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have g3 : d₀.β * ∑ z ∈ K, d₀.y z * ‖wb z‖ ^ 2 ≤ 4 * Real.exp (12 * b - t) := by
      have g4 : ∀ z ∈ K, d₀.y z * ‖wb z‖ ^ 2 ≤ 4 * Real.exp (11 * b) := fun z _ => by
        refine (mul_le_mul (hyup z) (pow_le_pow_left₀ (norm_nonneg _) (hwb z) 2) (by positivity)
          (hE1 _).le).trans (le_of_eq ?_)
        rw [mul_pow, ← Real.exp_natCast_mul, show 11 * b = b + ((2 : ℕ) : ℝ) * (5 * b) by
          push_cast; ring, Real.exp_add]
        ring
      calc _ ≤ d.β * (K.card • (4 * Real.exp (11 * b))) := by
            rw [hβ]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ g4) hβ0.le
        _ = K.card * d.β * (4 * Real.exp (11 * b)) := by rw [nsmul_eq_mul]; ring
        _ ≤ Real.exp (b - t) * (4 * Real.exp (11 * b)) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
        _ = _ := by rw [show 12 * b - t = (b - t) + 11 * b by ring, Real.exp_add]; ring
    rw [Real.sqrt_le_left (hE1 _).le, ← Real.exp_natCast_mul]
    refine g1.trans ?_
    have g5 : Real.exp (2 * b) * l2sq (Rmat d *ᵥ w) ≤ Real.exp (12 * b - 2000 * R) := by
      refine (mul_le_mul_of_nonneg_left g2 (hE1 _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]; congr 1; ring
    have g6 : Real.exp (12 * b - t) ≤ Real.exp (12 * b - 2000 * R) :=
      Real.exp_le_exp.2 (by linarith)
    have g7 : 5 * Real.exp (12 * b - 2000 * R) ≤
        Real.exp (((2 : ℕ) : ℝ) * (8 * b - 1000 * R)) :=
      site_absorb (by push_cast; linarith)
    linarith
  have ha : √(Real.exp b) ≤ Real.exp b :=
    Real.sqrt_le_left (hE1 _).le |>.2 (le_self_pow₀ (Real.one_le_exp (by linarith)) two_ne_zero)
  have hb1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  refine site_event hH hT (hβ ▸ hβ0) hy₀ hdet hG (a := Real.exp b)
    (W := 3 * Real.exp b) (A := 2 * Real.exp (5 * b)) (c₀ := 10 * Real.exp (6 * b))
    (fun x z => by linarith [hcap₀ x z, one_div_pos.2 (hy₀ x)]) s Q hQ c wb e₀ e₁ (fun z => ?_)
    (by linarith) (fun j => hwb _) (fun i => (hc1 i).trans (by linarith))
    (fun j => ?_) hδ he0' he1' ?_ ?_ ?_ ?_ hlist
  · rw [heq z, hc2 z]
    simp only [add_assoc]
  · have g1 := abs_add_le (Pd (s j)) (ξ j + p.1 j + p.2 j)
    rw [show Pd (s j) + ξ j + p.1 j + p.2 j = Pd (s j) + (ξ j + p.1 j + p.2 j) by ring]
    linarith [hPd1 (s j), hx j]
  · have g1 : (n : ℝ) * (3 * Real.exp b * (2 * Real.exp (5 * b))) ≤ 6 * Real.exp (7 * b) := by
      refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans (le_of_eq ?_)
      rw [show 7 * b = b + (b + 5 * b) by ring, Real.exp_add, Real.exp_add]; ring
    have g2 : 2 * (r₀ * (10 * Real.exp (6 * b))) ≤ 20 * Real.exp (7 * b) := by
      have := mul_le_mul_of_nonneg_right hr₀ (by positivity : 0 ≤ 10 * Real.exp (6 * b))
      have e : Real.exp b * (10 * Real.exp (6 * b)) = 10 * Real.exp (7 * b) := by
        rw [show 7 * b = b + 6 * b by ring, Real.exp_add]; ring
      linarith
    have g3 : 26 * Real.exp (7 * b) ≤ Real.exp (R / 100) := site_absorb (by linarith)
    linarith
  · have g1 : √(Real.exp b) * Real.exp (10 * b - t) ≤ Real.exp (8 * b - 1000 * R) := by
      refine (mul_le_mul_of_nonneg_right ha (hE1 _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have g2 : 6 * Real.exp (8 * b - 1000 * R) ≤ Real.exp (-(90 * R)) := site_absorb (by linarith)
    linarith
  · have g1 : Real.exp b * Real.exp (10 * b - t) ≤ Real.exp (9 * b - 1000 * R) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have g2 : √(Real.exp b) * Real.exp (8 * b - 1000 * R) ≤ Real.exp (9 * b - 1000 * R) := by
      refine (mul_le_mul_of_nonneg_right ha (hE1 _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]; congr 1; ring
    have g3 : ((n + r₀ : ℕ) : ℝ) ≤ 2 * Real.exp b := by push_cast; linarith
    calc _ ≤ 2 * Real.exp b * (2 * Real.exp (9 * b - 1000 * R)) :=
          mul_le_mul g3 (by linarith) (by positivity) (by positivity)
      _ = 4 * Real.exp (10 * b - 1000 * R) := by
          rw [show 10 * b - 1000 * R = b + (9 * b - 1000 * R) by ring, Real.exp_add]; ring
      _ ≤ _ := site_absorb (by linarith)
  · have g1 : 3 * Real.exp b * Real.exp (-(900 * R)) = 3 * Real.exp (b - 900 * R) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2
    have g2 : 6 * Real.exp (b - 900 * R) ≤ Real.exp (-(90 * R)) := site_absorb (by linarith)
    rw [g1]
    linarith

section

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {κ A₀ a ε N0 AF D : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs}
  {K : StageConst} {H : HostPar}

omit [NeZero l] in
/-- The distance on the torus is symmetric. -/
private lemma site_symm (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- The triangle inequality at the mesh `h`. -/
private lemma site_tri {h : ℝ} (hh : 0 ≤ h) (x y z : Site l) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
    exact_mod_cast torusDist_tri x y z
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh

/-- **The restored equation by rows**, §41.1 [inw:35.1]: `G⁻¹ + Δ_S` is minus the native pencil,
minus the complex diagonal `β[ν]`, minus the residuals of the other outstanding tiles. -/
private theorem site_rows_eq (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ lastLevel) {ω : GridSpace (Site l) n Ωs} (h : Q.LeftState K H r ω)
    {S : Finset (TileIndex kt kt)} (hS : S ⊆ Q.out K H ω (r - 1)) (v : Site l → ℂ) (z : Site l) :
    (((site_data Q K H r ω).G⁻¹ + tilePt (Q.R 1 ω) S) *ᵥ v) z =
      -(cmat (natPen Q H r ω) *ᵥ v) z - (site_data Q K H r ω).β * (site_data Q K H r ω).ν z * v z -
        (tilePt (Q.R 1 ω) (Q.out K H ω (r - 1) \ S) *ᵥ v) z := by
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  have hP : cmat (natPen Q H r ω) = -(respHam' (Anderson2D.hopping l)
      (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) -
        ((4 - H.d : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) := by
    ext x z
    change ((natPen Q H r ω x z : ℝ) : ℂ) = _
    rw [natPen, Matrix.of_apply, Complex.ofReal_neg, Matrix.neg_apply]
    congr 1
    refine Complex.ext (Complex.ofReal_re _) ?_
    rw [Complex.ofReal_im, Matrix.sub_apply, respHam', Matrix.add_apply, Complex.sub_im,
      Complex.add_im, h0.2 x z]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp [diagonal_apply_ne _ hxz, Matrix.one_apply_ne hxz]
  rw [site_restored hQ hu hr1 hr h hS, hP, fieldPencil]
  simp only [sub_mulVec, add_mulVec, neg_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  ring

/-- The sizes at a late level that the transfer to the anchor uses, §41.2 [inw:35.2] and §41.3
[inw:35.3]: the cost `b` of the entries and of all powers of `u`, the rate `R`, the time `t`, the
scaled reach and the number of sites of the squares, and the size of the remote part. -/
structure Site_Num (κ p C B : ℝ) (H : HostPar) (l : ℕ) (t R b : ℝ) : Prop where
  /-- The size `u` is at least one. -/
  size : 1 ≤ H.u
  /-- The cost is large. -/
  cost : 10 ≤ b
  /-- The cost is small against the rate. -/
  rate : 2000 * b ≤ R
  /-- The rate is small against the time. -/
  time : 1000 * R + 100 * b ≤ t / 2
  /-- The shifts are at most one. -/
  dev : 3 * varDev H.u ≤ 1
  /-- The multiplier of the center values is at most two. -/
  mult : 3 * varDev H.u * Real.exp (2 * sizeCut H.u) ≤ 1
  /-- The remote tiles are far from the labels and from the forcing. -/
  far : H.u ^ 2 + 2 * H.u ^ κ + 2 + 10 * Real.exp (3 * t) ≤ Real.exp (10 * t) / 2
  /-- The squares with their collars have scaled reach at most one. -/
  reach : H.h * sqRad B H.u H.h t ≤ 1
  /-- The mass `n_c²β` of a square. -/
  mass : ((32 * sqNum B H.u H.h t + 1 : ℕ) : ℝ) ^ 2 * (H.h ^ 2 / H.u * Real.exp (-t)) ≤
    Real.exp (-t)
  /-- The tolerance of the boundary data. -/
  flux : (4 * ((32 * sqNum B H.u H.h t + 1 : ℕ) : ℝ)) ^ 2 * Real.exp (-precU H.u) ≤ Real.exp (-t)
  /-- The logarithm of the side of a square. -/
  log : C * (1 + Real.log ((32 * sqNum B H.u H.h t + 1 : ℕ) : ℝ)) ≤ Real.exp b
  /-- The remote part is absorbed. -/
  remote : ((l : ℝ) ^ 2 * (2 * H.u ^ p) + Real.exp (12 * H.T) * H.u ^ κ) *
    (Real.exp (5 * b) * (Real.exp (2 * t) * Real.exp (-(Real.exp (71 * t / 8) / 2)))) ≤
      Real.exp (-t)

/-- The scaled distance from the region of `S` separates the remote tiles from the rest. -/
private lemma site_far_gB {t h : ℝ} (hh : 0 < h)
    (h1 : 10 * Real.exp (3 * t) ≤ Real.exp (10 * t) / 2)
    {z y s : Site l} (hz : Real.exp (10 * t) < h * torusDist s z)
    (hy : h * torusDist y s ≤ 10 * Real.exp (3 * t)) :
    Real.exp (71 * t / 8) / 2 ≤ Real.exp (-(9 * t / 8)) * (h * torusDist z y) := by
  have h2 := site_tri hh.le s y z
  rw [site_symm s y, site_symm y z] at h2
  have h3 : Real.exp (10 * t) / 2 ≤ h * torusDist z y := by linarith
  calc Real.exp (71 * t / 8) / 2 = Real.exp (-(9 * t / 8)) * (Real.exp (10 * t) / 2) := by
        rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
-- the hypotheses of the membership theorem are assembled in one context
/-- **The transfer at one point of a section**, §41.2 [inw:35.2] and §41.3 [inw:35.3]: `ω₀` is the
anchor and `ω` a point of its section, and the normalized column `w` of the failure at `ω` is at
least `e^{−R/10}` on the sites of a list of `𝒟`. Then the shifts of `ω` lie in the event of (40.2)
[eq:D13] for the augmented matrices of the anchor. -/
private theorem site_member : ∃ C : ℝ, 0 < C ∧ ∀ {l kt n : ℕ} [NeZero l] [NeZero kt]
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {κ A₀ a ε N0 AF D B p R b : ℝ}
    {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {r : ℕ}
    {S : Finset (TileIndex kt kt)} {ω₀ ω : GridSpace (Site l) n Ωs} {n' : ℕ}
    {f : Fin n' ↪ Fin (Q.Y.num S)} {ξ : Fin n' → ℝ} {q : (Fin n' → ℝ) × (Fin n' → ℝ)},
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → 1 ≤ r → r ≤ lastLevel → Site_Num κ p C B H l (Q.τ r) R b →
    Q.LeftState K H r ω₀ → Q.LeftState K H r ω → Q.Tested K H r S ω₀ → Q.Tested K H r S ω →
    Real.exp (K.bl H.u Q.τ r (Q.t H (r + 1))) ≤ Real.exp b →
    (∀ ω' ∈ ({ω₀, ω} : Set (GridSpace (Site l) n Ωs)), ∀ x,
      |∑ c ∈ Q.out K H ω' (r - 1) \ S, Q.Pe ω' c x| ≤ 2 * H.u ^ p) →
    (∀ x z, ‖gB (site_data Q K H r ω) (tilePt (Q.R 1 ω) S) x z‖ ≤ Real.exp (2 * Q.τ r) *
      Real.exp (-(Real.exp (-(9 * Q.τ r / 8)) * (H.h * torusDist x z)))) →
    SecPair Q B H r S ω₀ ω f (fun j => ξ j + q.1 j + q.2 j) →
    ω₀ ∈ extTests Q B H r → ω ∈ extTests Q B H r → 0 < lateM H.u H.h (Q.τ r) →
    32 * sqNum B H.u H.h (Q.τ r) + 1 + 1 ≤ l →
    (∀ i j v v', sqPt (Q.Y.site S ω₀ (f i)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v =
      sqPt (Q.Y.site S ω₀ (f j)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v' → i = j ∧ v = v') →
    (H.h < Real.exp (-sizeCut H.u) → ∀ i j v e,
      sqPt (Q.Y.site S ω₀ (f i)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v ≠
        sqOut (Q.Y.site S ω₀ (f j)) (32 * sqNum B H.u H.h (Q.τ r) + 1) e) →
    (∀ j, ∃ s ∈ tileReg Q.Fa S, H.h * torusDist (Q.Y.site S ω₀ j) s ≤ H.u ^ 2 + 2 * H.u ^ κ) →
    ∀ {y z₀ : Site l}, (∀ j, sqRad B H.u H.h (Q.τ r) < torusDist (Q.Y.site S ω₀ (f j)) y) →
    (∀ j, Q.Y.site S ω₀ (f j) ≠ z₀) →
    (∀ z, ∑ c ∈ S, Q.Pe ω₀ c z ≠ 0 → (∃ j, Q.Y.site S ω₀ (f j) = z) ∨ z = z₀) →
    (∀ z, |∑ c ∈ S, Q.Pe ω₀ c z| ≤ Real.exp b) → ∀ {Dm : Matrix (Site l) (Site l) ℝ},
    cmat Dm = ∑ c ∈ S, Q.Rs ω₀ c → ∑ x, ∑ z, ‖cmat Dm x z‖ ≤ Real.exp b →
    ∀ {r₀ : ℕ} {Qc : Matrix (Site l) (Fin r₀) ℝ}, (∀ i, ∑ x, |Qc x i| ≤ 1) →
    (∀ (v : Site l → ℂ) (α β : ℂ), ∃ c : Fin r₀ → ℂ,
      (∀ i, ‖c i‖ ≤ 2 * ∑ x, ‖(cmat Dm *ᵥ v) x + (Pi.single y α : Site l → ℂ) x +
        (Pi.single z₀ β : Site l → ℂ) x‖) ∧
      ∀ x, (cmat Dm *ᵥ v) x + (Pi.single y α : Site l → ℂ) x + (Pi.single z₀ β : Site l → ℂ) x =
        ∑ i, (Qc x i : ℂ) * c i) →
    (n' : ℝ) ≤ Real.exp b → (r₀ : ℝ) ≤ Real.exp b →
    ∀ {μ : ℝ} {w ζ : Site l → ℂ}, 1000 * R ≤ K.θ * levelSlope H.u r * Q.τ r →
    FailCol (site_data Q K H r ω) (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S) (K.θ * levelSlope H.u r)
      (5 * b) H.h (Q.τ r) y μ w ζ →
    ∀ {𝒟 : Finset (Finset (Fin n'))},
    (∃ D ∈ 𝒟, ∀ i ∈ D, Real.exp (-(R / 10)) ≤ ‖w (Q.Y.site S ω₀ (f i))‖) →
    q ∈ centeredWitness R (((augCols (fun j => Q.Y.site S ω₀ (f j)) Qc).map Complex.ofReal)ᵀ *
      (site_data Q K H r ω₀).G * (augCols (fun j => Q.Y.site S ω₀ (f j)) Qc).map Complex.ofReal)
        (site_rows (site_data Q K H r ω₀) (augCols (fun j => Q.Y.site S ω₀ (f j)) Qc)) 𝒟
          fun j => (∑ c ∈ S, Q.Pe ω₀ c (Q.Y.site S ω₀ (f j))) + ξ j := by
  obtain ⟨C, hC, HC⟩ := site_replace
  refine ⟨C, hC, ?_⟩
  intro l kt nn _ _ Ωs _ κ A₀ a ε N0 AF D B p R b 𝒞 Q K H r S ω₀ ω n' f ξ q hQ hr1 hr hN hL₀ hL hT₀
    hT hbl hdiag hdec hpair hx₀ hx hM hl hdis hsep hlab y z₀ hyf hz₀ hPd hPd1 Dm hDm hDm1 r₀ Qc hQc
    hQc' hn' hr₀ μ w ζ hθ hW 𝒟 hlist
  have hu0 : 0 < H.u := one_pos.trans_le hN.size
  have hh : 0 < H.h := Real.exp_pos _
  have hE1 : ∀ q : ℝ, 0 < Real.exp q := Real.exp_pos
  have hb := hN.cost
  have hbR := hN.rate
  have htR := hN.time
  set t := Q.τ r with htdef
  set m := 32 * sqNum B H.u H.h t + 1 with hm
  set c : Fin n' → Site l := fun j => Q.Y.site S ω₀ (f j) with hc
  set d := site_data Q K H r ω with hd
  set d₀ := site_data Q K H r ω₀ with hd₀
  obtain ⟨-, a2, a3, a4, a5, -⟩ := site_state hQ hu0 hr1 hr hL
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := site_state hQ hu0 hr1 hr hL₀
  have hSo : S ⊆ Q.out K H ω (r - 1) := partsIn_subset hT.1
  have hSo₀ : S ⊆ Q.out K H ω₀ (r - 1) := partsIn_subset hT₀.1
  have hwid : ∀ ω', (site_data Q K H r ω').β = H.h ^ 2 / H.u * Real.exp (-t) := fun ω' => by
    rw [site_width hQ hr1 hr ω', show -(Q.τ r + -(2 * Real.log H.h)) =
      2 * Real.log H.h + -t by rw [htdef]; ring, Real.exp_add, two_mul, Real.exp_add,
      Real.exp_log hh]
    ring
  have hβ : d₀.β = d.β := (hwid ω₀).trans (hwid ω).symm
  have hβ0 : 0 < d.β := a4.2.1
  have hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp b := fun x z => (a5 x z).trans hbl
  have hcap₀ : ∀ x z, ‖d₀.G x z‖ + 1 / d₀.y x ≤ Real.exp b := fun x z => (b5 x z).trans hbl
  have hν : ∀ z, ‖d.ν z‖ ≤ Real.exp b := fun z => by
    rw [a4.2.2.2.1 z]
    linarith [hcap z z, one_div_pos.2 (a4.2.2.1 z)]
  -- the two equations
  have hGu : ∀ {ω'}, IsUnit (fieldPencil (site_ham Q K H r ω') (4 - H.d) (site_data Q K H r ω').β
      (site_data Q K H r ω').ν).det → (site_data Q K H r ω').G = (fieldPencil (site_ham Q K H r ω')
      (4 - H.d) (site_data Q K H r ω').β (site_data Q K H r ω').ν)⁻¹ →
      IsUnit (site_data Q K H r ω').G.det := fun h h' => by
    rw [h', Matrix.isUnit_nonsing_inv_det_iff]; exact h
  have hw0 : (d.G⁻¹ + tilePt (Q.R 1 ω) S) *ᵥ w = Pi.single y (μ : ℂ) := by
    have h1 : d.G⁻¹ *ᵥ w = ζ := by
      rw [hW.eq, mulVec_mulVec, nonsing_inv_mul _ (hGu a2 a3), one_mulVec]
    rw [add_mulVec, h1, hW.src, sub_add_cancel]
  set Tw := tilePt (Q.R 1 ω) (Q.out K H ω (r - 1) \ S) *ᵥ w with hTw
  have h1 : ∀ z, (if z = y then (μ : ℂ) else 0) = -(cmat (natPen Q H r ω) *ᵥ w) z -
      d₀.β * d.ν z * w z - Tw z := fun z => by
    have := site_rows_eq hQ hu0 hr1 hr hL hSo w z
    rw [hβ, ← this, hw0, Pi.single_apply]
  -- the remote sites
  have hfar : Real.exp (3 * t) * 10 ≤ Real.exp (10 * t) / 2 := by
    have h2 : 0 ≤ H.u ^ κ := Real.rpow_nonneg hu0.le _
    linarith [hN.far, sq_nonneg H.u]
  obtain ⟨s₀, hs₀, hys₀⟩ := hW.near
  set ρ := Real.exp (5 * b) * (Real.exp (2 * t) * Real.exp (-(Real.exp (71 * t / 8) / 2))) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hwfar : ∀ z, (∀ s ∈ tileReg Q.Fa S, Real.exp (10 * t) < H.h * torusDist s z) →
      ‖w z‖ ≤ ρ := by
    intro z hz
    rw [hW.col, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW.coef.1.le]
    refine mul_le_mul hW.coef.2 ((hdec z y).trans ?_) (norm_nonneg _) (hE1 _).le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (hE1 _).le
    exact site_far_gB hh (by linarith) (hz s₀ hs₀) hys₀
  have hcard : ∀ A : Finset (TileIndex kt kt), (A.card : ℝ) ≤ Real.exp (12 * H.T) := fun A => by
    have h2 : (A.card : ℝ) ≤ kt * kt := by
      have := Finset.card_le_univ A
      rw [Fintype.card_prod, ZMod.card] at this
      exact_mod_cast this
    exact h2.trans hQ.tiles.2.2.2.1
  have hrem : ∀ ω' ∈ ({ω₀, ω} : Set (GridSpace (Site l) nn Ωs)), Q.Tested K H r S ω' →
      ∀ v : Site l → ℂ, (∀ z, (∀ s ∈ tileReg Q.Fa S, Real.exp (10 * t) < H.h * torusDist s z) →
        v z = w z) →
      ∑ z, ‖(tilePt (Q.R 1 ω') (Q.out K H ω' (r - 1) \ S) *ᵥ v) z‖ ≤ Real.exp (-t) := by
    intro ω' hω' hT' v hv
    refine (site_remote hQ hT' hρ0 (hdiag ω' hω') v fun z hz => ?_).trans
      (le_trans (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right
        (hcard _) (Real.rpow_nonneg hu0.le _)) _) hρ0) hN.remote)
    rw [hv z hz]
    exact hwfar z hz
  have hTw1 : ∑ z, ‖Tw z‖ ≤ Real.exp (-t) := hrem ω (by simp) hT w fun _ _ => rfl
  -- the squares
  have hyn : ∀ j v, sqPt (c j) m v ≠ y := by
    intro j v h
    have h2 := (sqPt_inj (show m ≤ l by omega) (c j)).2 v
    have h3 := hyf j
    rw [show Q.Y.site S ω₀ (f j) = c j from rfl, ← h] at h3
    have h4 : m / 2 ≤ sqRad B H.u H.h t := by
      rw [hm]
      unfold sqNum sqRad
      split_ifs <;> omega
    omega
  have hmβ : (m : ℝ) ^ 2 * d.β ≤ Real.exp (-t) := by rw [hd, hwid ω]; exact hN.mass
  have hF : ∀ j, ∑ v, ‖(cmat (natPen Q H r ω) *ᵥ w) (sqPt (c j) m v)‖ ≤
      2 * Real.exp (6 * b - t) := by
    intro j
    have h2 : ∀ v, ‖(cmat (natPen Q H r ω) *ᵥ w) (sqPt (c j) m v)‖ ≤
        d.β * Real.exp (6 * b) + ‖Tw (sqPt (c j) m v)‖ := by
      intro v
      have h3 := h1 (sqPt (c j) m v)
      rw [ite_eq_right (hyn j v)] at h3
      have h4 : (cmat (natPen Q H r ω) *ᵥ w) (sqPt (c j) m v) =
          -(d₀.β * d.ν (sqPt (c j) m v) * w (sqPt (c j) m v)) - Tw (sqPt (c j) m v) := by
        linear_combination h3
      rw [h4]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_neg, norm_mul, norm_mul, hβ, Complex.norm_real, Real.norm_of_nonneg hβ0.le,
        mul_assoc, show 6 * b = b + 5 * b by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hν _) (hW.size.1 _) (norm_nonneg _)
        (hE1 _).le) hβ0.le
    have h3 : ∑ v, ‖Tw (sqPt (c j) m v)‖ ≤ ∑ z, ‖Tw z‖ := by
      rw [← Finset.sum_image (s := Finset.univ) (f := fun z => ‖Tw z‖)
        fun v _ v' _ h => (sqPt_inj (show m ≤ l by omega) (c j)).1 h]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
    calc _ ≤ ∑ v, (d.β * Real.exp (6 * b) + ‖Tw (sqPt (c j) m v)‖) :=
          Finset.sum_le_sum fun v _ => h2 v
      _ = (m : ℝ) ^ 2 * d.β * Real.exp (6 * b) + ∑ v, ‖Tw (sqPt (c j) m v)‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Real.exp (-t) * Real.exp (6 * b) + Real.exp (-t) :=
          add_le_add (mul_le_mul_of_nonneg_right hmβ (hE1 _).le) (h3.trans hTw1)
      _ ≤ _ := by
          rw [← Real.exp_add, show -t + 6 * b = 6 * b - t by ring]
          have : Real.exp (-t) ≤ Real.exp (6 * b - t) := Real.exp_le_exp.2 (by linarith)
          linarith
  obtain ⟨Ks, wb, φ, k1, k2, k3, k4, k5, k6, k7⟩ := HC Q B H r S ω₀ ω f
    (fun j => ξ j + q.1 j + q.2 j) hpair hx₀ hx hM hl (by
      have h2 := hQ.times.2.2.2 r hr1 hr
      obtain ⟨Ng, x, hg⟩ := hQ.grid
      have h3 := hg.start.2
      unfold AsmPath.t at h2
      unfold physTime at h2 h3
      linarith) hdis hsep w (Real.exp (5 * b)) (2 * Real.exp (6 * b - t)) (hE1 _).le
      (by positivity) hW.size.1 hF
  have hyK : y ∉ Ks := fun h => by
    obtain ⟨j, v, hv⟩ := k1 y h
    exact hyn j v hv
  have hnear : ∀ z, (∀ s ∈ tileReg Q.Fa S, Real.exp (10 * t) < H.h * torusDist s z) → z ∉ Ks := by
    intro z hz hzK
    obtain ⟨j, v, rfl⟩ := k1 z hzK
    obtain ⟨s, hs, hs'⟩ := hlab (f j)
    have h2 := hz s hs
    have h3 := site_tri hh.le s (c j) (sqPt (c j) m v)
    rw [site_symm s (c j)] at h3
    have h4 : H.h * torusDist (c j) (sqPt (c j) m v) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hh.le) hN.reach
      have h5 := (sqPt_inj (show m ≤ l by omega) (c j)).2 v
      have h6 : m / 2 ≤ sqRad B H.u H.h t := by
        rw [hm]
        unfold sqNum sqRad
        split_ifs <;> omega
      exact_mod_cast h5.trans h6
    have h7 := hN.far
    have h8 := hE1 (3 * t)
    have h9 := hE1 (10 * t)
    change H.h * torusDist (c j) s ≤ _ at hs'
    linarith
  set Tb := tilePt (Q.R 1 ω₀) (Q.out K H ω₀ (r - 1) \ S) *ᵥ wb with hTb
  have hTb1 : ∑ z, ‖Tb z‖ ≤ Real.exp (-t) :=
    hrem ω₀ (by simp) hT₀ wb fun z hz => k3 z (hnear z hz)
  have h2 : ∀ z, (d₀.G⁻¹ *ᵥ wb) z = -(cmat (natPen Q H r ω₀) *ᵥ wb) z - d₀.β * d₀.ν z * wb z -
      Tb z - ((cmat Dm *ᵥ wb) z + (∑ c ∈ S, Q.Pe ω₀ c z : ℝ) * wb z) := fun z => by
    have h3 := site_rows_eq hQ hu0 hr1 hr hL₀ hSo₀ wb z
    rw [add_mulVec, Pi.add_apply, site_split, add_mulVec, Pi.add_apply, mulVec_diagonal, ← hDm]
      at h3
    linear_combination h3
  have hinj : Function.Injective c := fun i j h => by
    refine (hdis i j (sqCtr (sqNum B H.u H.h t)) (sqCtr (sqNum B H.u H.h t)) ?_).1
    rw [show Q.Y.site S ω₀ (f i) = c i from rfl, h]
  have hKc : (Ks.card : ℝ) * d.β ≤ Real.exp (b - t) := by
    calc _ ≤ n' * (m : ℝ) ^ 2 * d.β := mul_le_mul_of_nonneg_right k2 hβ0.le
      _ = n' * ((m : ℝ) ^ 2 * d.β) := by ring
      _ ≤ Real.exp b * Real.exp (-t) := mul_le_mul hn' hmβ (by positivity) (hE1 _).le
      _ = _ := by rw [← Real.exp_add]; rfl
  have hmU : 4 * (m : ℝ) * Real.exp (-precU H.u) ≤ Real.exp (-t) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hE1 _).le) hN.flux
    have : (1 : ℝ) ≤ 4 * m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (by omega : 0 < m)
      linarith
    exact le_self_pow₀ this two_ne_zero
  refine site_core b1.1 ?_ b4 a4 hβ b2 b3 hcap₀ hcap hinj hKc hyK hz₀ (hPd) hPd1 hDm1 hQc hQc'
    (fun j => (hpair.shift j).trans hN.dev) hW.coef.1.le hW.coef.2 h1 h2 k5 k3 k4 ?_ hTw1 hTb1 ?_
    hn' hr₀ hb hbR htR ?_
  · ext x z
    rw [transpose_apply, ← b1.1.apply x z]
    exact (Complex.conj_eq_iff_im.2 (b1.2 z x)).symm
  · refine k6.trans ?_
    have h3 : (4 * (m : ℝ)) ^ 2 * Real.exp (-precU H.u) * Real.exp (5 * b) +
        2 * (2 * Real.exp (6 * b - t)) ≤ 5 * Real.exp (6 * b - t) := by
      have h4 := mul_le_mul_of_nonneg_right hN.flux (hE1 (5 * b)).le
      have h5 : Real.exp (-t) * Real.exp (5 * b) ≤ Real.exp (6 * b - t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      linarith
    calc _ ≤ Real.exp b * (5 * Real.exp (6 * b - t)) :=
          mul_le_mul hn' h3 (by positivity) (hE1 _).le
      _ = 5 * Real.exp (7 * b - t) := by
          rw [show 7 * b - t = b + (6 * b - t) by ring, Real.exp_add]; ring
      _ ≤ _ := site_absorb (by linarith)
  · refine hW.small.trans (Real.exp_le_exp.2 ?_)
    linarith
  · obtain ⟨D', hD', h3⟩ := hlist
    refine ⟨D', hD', fun i hi => ?_⟩
    have h4 := (h3 i hi).trans (k7 i)
    have h5 : (1 + 3 * varDev H.u * Real.exp (2 * sizeCut H.u)) * ‖wb (c i)‖ ≤
        2 * ‖wb (c i)‖ := mul_le_mul_of_nonneg_right (by linarith [hN.mult]) (norm_nonneg _)
    have h6 := mul_le_mul_of_nonneg_right hmU (hE1 (5 * b)).le
    have h7 := mul_le_mul_of_nonneg_right hN.log
      (by positivity : 0 ≤ 2 * Real.exp (6 * b - t))
    have h8 : Real.exp (-t) * Real.exp (5 * b) + Real.exp b * (2 * Real.exp (6 * b - t)) ≤
        3 * Real.exp (7 * b - t) := by
      rw [← Real.exp_add, show Real.exp b * (2 * Real.exp (6 * b - t)) =
        2 * Real.exp (7 * b - t) by
          rw [show 7 * b - t = b + (6 * b - t) by ring, Real.exp_add]; ring]
      have : Real.exp (-t + 5 * b) ≤ Real.exp (7 * b - t) := Real.exp_le_exp.2 (by linarith)
      linarith
    have h9 : 6 * Real.exp (7 * b - t) ≤ Real.exp (-(R / 10)) := site_absorb (by linarith)
    have h10 : 4 * Real.exp (-(R / 5)) ≤ Real.exp (-(R / 10)) := site_absorb (by linarith)
    change Real.exp (-(R / 10)) ≤ (1 + 3 * varDev H.u * Real.exp (2 * sizeCut H.u)) * ‖wb (c i)‖ +
      4 * (m : ℝ) * Real.exp (-precU H.u) * Real.exp (5 * b) +
        C * (1 + Real.log (m : ℝ)) * (2 * Real.exp (6 * b - t)) at h4
    linarith

end

end AndersonEdge

end

noncomputable section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return AndersonEdge.Lower AndersonEdge.Annular

namespace AndersonEdge

/-! ### The list in a chart -/

/-- The length `k_*` is at most `u`. -/
private lemma site_listCut {u : ℝ} (hu : 1 ≤ u) : (listCut u : ℝ) ≤ u := by
  have hu0 : 0 < u := by linarith
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  refine (Nat.floor_le (mul_nonneg hu0.le (Real.rpow_nonneg (by linarith) _))).trans ?_
  exact mul_le_of_le_one_right hu0.le (Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num))

/-- `√(u/M) ≤ h ≤ √(u/M)/(1 − e^{−T})`. -/
private lemma site_mesh_le {cs J η : ℝ} {H : HostPar} {l : ℕ} (hu : 0 < H.u) (hT : 0 < H.T)
    (hH : HostParams cs J η H.u H.T H.M H.d l) : 0 < annH H.u H.M ∧ annH H.u H.M ≤ H.h ∧
      H.h * (1 - Real.exp (-H.T)) ≤ annH H.u H.M := by
  have hM : 0 < H.M := by linarith [hH.mass_gt]
  have hq : 0 < 1 - Real.exp (-H.T) := by
    have := Real.exp_lt_one_iff.2 (show -H.T < 0 by linarith); linarith
  have hq1 : 1 - Real.exp (-H.T) ≤ 1 := by linarith [Real.exp_pos (-H.T)]
  have hh : 0 < H.h := Real.exp_pos _
  have ha : 0 < annH H.u H.M := Real.sqrt_pos.2 (div_pos hu hM)
  have e1 : annH H.u H.M ^ 2 = H.u / H.M := Real.sq_sqrt (div_pos hu hM).le
  have h2 : 0 < H.u * edgeVar H.M H.T := mul_pos hu (one_div_pos.2 (mul_pos hM hq))
  have e2 : H.h ^ 2 = H.u * edgeVar H.M H.T := by
    unfold HostPar.h
    rw [← Real.exp_natCast_mul, edgeLog, show ((2 : ℕ) : ℝ) *
      -(-Real.log (H.u * edgeVar H.M H.T) / 2) = Real.log (H.u * edgeVar H.M H.T) by
        push_cast; ring, Real.exp_log h2]
  have e3 : annH H.u H.M ^ 2 = H.h ^ 2 * (1 - Real.exp (-H.T)) := by
    rw [e1, e2, edgeVar]; field_simp
  refine ⟨ha, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ hh.le
    rw [e3]; exact mul_le_of_le_one_right (sq_nonneg _) hq1
  · refine le_of_sq_le_sq ?_ ha.le
    rw [e3, mul_pow, pow_two (1 - _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq.le hq1) (sq_nonneg _)

/-- A distance at most `20(k_* + 2) + 5` at the mesh of the charts is at most `20(k_* + 2) + 6` at
the mesh of the path, for `u` large. -/
private lemma site_radius {cs : ℝ} (hcs : 0 < cs) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (J η : ℝ)
    (l : ℕ)
    (D : ℝ), u₀ ≤ H.u → HostParams cs J η H.u H.T H.M H.d l →
      annH H.u H.M * D ≤ 20 * ((listCut H.u : ℝ) + 2) + 5 →
        H.h * D ≤ 20 * ((listCut H.u : ℝ) + 2) + 6 := by
  refine ⟨max 1 (132 / cs ^ 2), le_max_left _ _, fun H J η l D hu hH hD => ?_⟩
  have hu1 : 1 ≤ H.u := (le_max_left _ _).trans hu
  have hu2 : 132 ≤ cs ^ 2 * H.u := by
    have := (le_max_right _ _).trans hu
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hT : H.T = cs * H.u := hH.time
  have hT0 : 0 < H.T := by rw [hT]; positivity
  obtain ⟨-, -, h3⟩ := site_mesh_le (by linarith) hT0 hH
  have hh : 0 < H.h := Real.exp_pos _
  by_cases hD0 : D ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hh.le hD0).trans (by positivity)
  push Not at hD0
  have h4 : 66 * H.u ≤ Real.exp H.T := by
    have h := Real.quadratic_le_exp_of_nonneg hT0.le
    have h5 : H.T ^ 2 = cs ^ 2 * H.u * H.u := by rw [hT]; ring
    nlinarith
  have hk := site_listCut hu1
  have h6 : (20 * ((listCut H.u : ℝ) + 2) + 6) * Real.exp (-H.T) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have h7 : H.h * D * (1 - Real.exp (-H.T)) ≤ 20 * ((listCut H.u : ℝ) + 2) + 5 :=
    calc H.h * D * (1 - Real.exp (-H.T)) = H.h * (1 - Real.exp (-H.T)) * D := by ring
      _ ≤ annH H.u H.M * D := mul_le_mul_of_nonneg_right h3 hD0.le
      _ ≤ _ := hD
  have hq : 0 < 1 - Real.exp (-H.T) := by
    have := Real.exp_lt_one_iff.2 (show -H.T < 0 by linarith); linarith
  refine le_of_mul_le_mul_right (h7.trans ?_) hq
  linarith

/-- The distance of a residue from zero is the size of its centred representative. -/
private lemma site_cyc_zero {N : ℕ} [NeZero N] (b : ZMod N) :
    cyclicDist 0 b = b.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, zero_sub, sub_zero, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · exact min_comm _ _

/-- A site near the center lies in the inner half of the chart. -/
private lemma site_inner {N : ℕ} [NeZero N] {h K : ℝ} (hh : 0 < h) (hN : 4 * K ≤ h * N) {x : Site N}
    (hx : h * torusDist 0 x ≤ K) :
    4 * |(Packet.cen x).1| ≤ N ∧ 4 * |(Packet.cen x).2| ≤ N := by
  have h1 : 4 * torusDist 0 x ≤ N := by
    have : h * (4 * torusDist (0 : Site N) x : ℕ) ≤ h * N := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left this hh
  have h2 : cyclicDist (0 : ZMod N) x.1 ≤ torusDist 0 x := le_max_left _ _
  have h3 : cyclicDist (0 : ZMod N) x.2 ≤ torusDist 0 x := le_max_right _ _
  rw [site_cyc_zero] at h2 h3
  unfold Packet.cen
  constructor
  · change 4 * |x.1.valMinAbs| ≤ (N : ℤ)
    rw [Int.abs_eq_natAbs]
    omega
  · change 4 * |x.2.valMinAbs| ≤ (N : ℤ)
    rw [Int.abs_eq_natAbs]
    omega

/-- **The step from `late_list` to `lateRule`**: a list with the conclusion of `late_list` at the
mesh `√(u/M)` of the charts, in a chart about the site `p` and about a site `a` near its center, is
a list of the rule at the mesh `h` of the path. -/
private lemma site_rule_mem {cs : ℝ} (hcs : 0 < cs) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (κ : ℝ) (𝒞 : SiteFam)
    (H : HostPar) (J η : ℝ) (l N : ℕ) [NeZero l] [NeZero N] (p : Site l) (a : Site N) (ρ : ℝ)
    (y : Fin (listCut H.u) → Site N), u₀ ≤ H.u → HostParams cs J η H.u H.T H.M H.d l → N ≤ l →
    160 * ((listCut H.u : ℝ) + 2) ≤ annH H.u H.M * N → annH H.u H.M * torusDist 0 a ≤ 20 → ρ ≤ 1 →
    (∀ i, chartMap p (y i) ∈ 𝒞 H l ∧
      annH H.u H.M * torusDist a (y i) ≤ 20 * ((listCut H.u : ℝ) + 2) + 5) →
    (∀ i j : Fin (listCut H.u), i ≠ j →
      5 * |((i : ℕ) : ℝ) - (j : ℕ)| + 1 - 2 * ρ ≤ annH H.u H.M * torusDist (y i) (y j)) →
    (⟨listCut H.u, siteCols fun i => chartMap p (y i)⟩ : ListIx l) ∈ (lateRule κ 𝒞).fam H l := by
  obtain ⟨u₀, h1, H₀⟩ := site_radius hcs
  refine ⟨u₀, h1, fun κ 𝒞 H J η l N _ _ p a ρ y hu hH hNl hN ha hρ hy hs => ?_⟩
  have hu1 : 1 ≤ H.u := h1.trans hu
  have hT0 : 0 < H.T := by rw [hH.time]; positivity
  obtain ⟨m1, m2, -⟩ := site_mesh_le (by linarith) hT0 hH
  obtain ⟨hinj, hdist⟩ := chartMap_dist hNl p
  have hk : (0 : ℝ) ≤ listCut H.u := Nat.cast_nonneg _
  have ha' := site_inner (K := 40 * ((listCut H.u : ℝ) + 2)) m1 (by linarith)
    (ha.trans (by linarith))
  have hy' : ∀ i, 4 * |(Packet.cen (y i)).1| ≤ N ∧ 4 * |(Packet.cen (y i)).2| ≤ N := fun i => by
    refine site_inner (K := 40 * ((listCut H.u : ℝ) + 2)) m1 (by linarith) ?_
    have h2 : (torusDist 0 (y i) : ℝ) ≤ torusDist 0 a + torusDist a (y i) := by
      exact_mod_cast torusDist_tri 0 a (y i)
    have h3 := mul_le_mul_of_nonneg_left h2 m1.le
    have h4 := (hy i).2
    rw [mul_add] at h3
    linarith
  have hsep : ∀ i j : Fin (listCut H.u), i ≠ j → (5 * |((i : ℕ) : ℝ) - (j : ℕ)| + 1) / 2 ≤
      H.h * torusDist (chartMap p (y i)) (chartMap p (y j)) := fun i j hij => by
    rw [hdist _ _ (hy' i).1 (hy' i).2 (hy' j).1 (hy' j).2]
    have h2 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      have h3 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h)))
      exact_mod_cast h3
    have h4 := (hs i j hij).trans (mul_le_mul_of_nonneg_right m2 (Nat.cast_nonneg _))
    linarith
  refine ⟨fun i => chartMap p (y i), rfl, fun i j hij => ?_, ⟨chartMap p a, fun i =>
    ⟨(hy i).1, ?_⟩⟩, hsep⟩
  · by_contra hne
    have h2 := hs i j hne
    rw [hinj hij] at h2
    have h3 : torusDist (y j) (y j) = 0 := by simp [torusDist, cyclicDist]
    have h4 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      have h3 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun h => hne (Fin.ext (by exact_mod_cast h)))
      exact_mod_cast h3
    rw [h3, Nat.cast_zero, mul_zero] at h2
    linarith
  · rw [hdist _ _ ha'.1 ha'.2 (hy' i).1 (hy' i).2]
    exact H₀ H J η l _ hu hH (hy i).2

section Chart

variable {N L : ℕ} [NeZero N] [NeZero L]

/-- The cyclic distance is the size of the centred difference. -/
private lemma site_cyc_eq (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The centred coordinates of a site are at most its distance from zero. -/
private lemma site_cen (x : Site N) :
    |(Packet.cen x).1| ≤ (torusDist 0 x : ℤ) ∧ |(Packet.cen x).2| ≤ (torusDist 0 x : ℤ) := by
  have h1 : cyclicDist 0 x.1 ≤ torusDist 0 x := le_max_left _ _
  have h2 : cyclicDist 0 x.2 ≤ torusDist 0 x := le_max_right _ _
  rw [site_cyc_zero] at h1 h2
  simp only [Packet.cen, Int.abs_eq_natAbs]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- A residue of the host near `p` has a centred preimage in the chart. -/
private lemma site_pre_coord (p q : ZMod L) (h : 2 * cyclicDist p q < N) :
    ∃ a : ZMod N, p + (a.valMinAbs : ZMod L) = q ∧ cyclicDist 0 a = cyclicDist p q := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (q - p).valMinAbs := ⟨_, rfl⟩
  have h1 : cyclicDist p q = m.natAbs := by
    rw [site_cyc_eq, ← neg_sub q p, ZMod.natAbs_valMinAbs_neg, hm]
  have h2 : ((m : ℤ) : ZMod N).valMinAbs = m :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  refine ⟨(m : ZMod N), ?_, ?_⟩
  · rw [h2, hm, ZMod.coe_valMinAbs, add_sub_cancel]
  · rw [site_cyc_zero, h2, h1]

/-- A site of the host within half a side of the centre lies in the chart. -/
private lemma site_pre (p q : Site L) (h : 2 * torusDist p q < N) :
    ∃ a : Site N, chartMap p a = q ∧ torusDist 0 a = torusDist p q := by
  have h1 : cyclicDist p.1 q.1 ≤ torusDist p q := le_max_left _ _
  have h2 : cyclicDist p.2 q.2 ≤ torusDist p q := le_max_right _ _
  obtain ⟨a, ha, ha'⟩ := site_pre_coord (N := N) p.1 q.1 (by omega)
  obtain ⟨b, hb, hb'⟩ := site_pre_coord (N := N) p.2 q.2 (by omega)
  exact ⟨(a, b), Prod.ext ha hb, congrArg₂ max ha' hb'⟩

/-- The pencil of the annular theorem for the native operator, §25.5 [sub:common-path-5]:
`𝒫 = −w⁻²(H − E)` at the mesh `w = √(u/M)`, `E = 4 − d`. -/
private lemma site_pencil {u M dd : ℝ} (hu : 0 < u) (hM : 0 < M) (Z : Site L → ℝ)
    (W : Site L → ℂ) (y : Site L) :
    annPen (annH u M) 1 (dd / annH u M ^ 2) (fun y => Z y / annH u M ^ 2) W y =
      -((annH u M : ℂ) ^ 2)⁻¹ * ((respHam Z *ᵥ W) y - ((4 - dd : ℝ) : ℂ) * W y) := by
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt u = annH u M * Real.sqrt M := by
    unfold annH
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hM.ne']
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have h := annPen_pencil (d := dd) (γ := 1) hM hu (rfl : annH u M = Real.sqrt (u / M))
    (fun y => Real.sqrt M * Z y) W y
  have e1 : noiseZ (annH u M) u 1 (fun y => Real.sqrt M * Z y) = fun y => Z y / annH u M ^ 2 := by
    funext y
    rw [noiseZ, hs, Real.sqrt_one]
    field_simp
  have e2 : hamiltonian M (fun y => Real.sqrt 1 * (Real.sqrt M * Z y)) = respHam Z := by
    have e3 : ∀ x, Real.sqrt 1 * (Real.sqrt M * Z x) / Real.sqrt M = Z x := fun x => by
      rw [Real.sqrt_one]
      field_simp
    unfold hamiltonian respHam
    simp only [e3]
    rfl
  rw [e1, e2] at h
  exact h

/-- The equation of a column on a chart, §25.5 [sub:common-path-5], after (25.7) [eq:G101]: a point
source at the preimage of `j`, if there is one, and the force `f`. -/
private lemma site_chart_eq (hNL : N ≤ L) {u M dd μ : ℝ} (hu : 0 < u) (hM : 0 < M)
    {Z : Site L → ℝ} {W q : Site L → ℂ} {j c : Site L} {D : Site N → Prop}
    (hD : ∀ x, D x → 2 * |(Packet.cen x).1| + 2 < N ∧ 2 * |(Packet.cen x).2| + 2 < N)
    (hrow : ∀ x, D x → (respHam Z *ᵥ W) (chartMap c x) - ((4 - dd : ℝ) : ℂ) * W (chartMap c x) =
      (Pi.single j (μ : ℂ) : Site L → ℂ) (chartMap c x) + q (chartMap c x)) :
    ∃ (z : Site N) (b : ℂ), (∀ z₀ : Site N, chartMap c z₀ = j → z = z₀) ∧ ∀ x, D x →
      annPen (annH u M) 1 (dd / annH u M ^ 2) (fun x : Site N => Z (chartMap c x) / annH u M ^ 2)
        (fun x => W (chartMap c x)) x = b * pointMass (annH u M) z x +
          -((annH u M : ℂ) ^ 2)⁻¹ * q (chartMap c x) := by
  have hinj := (chartMap_dist hNL c).1
  have key : ∀ x, D x → annPen (annH u M) 1 (dd / annH u M ^ 2)
      (fun x : Site N => Z (chartMap c x) / annH u M ^ 2) (fun x => W (chartMap c x)) x =
      -((annH u M : ℂ) ^ 2)⁻¹ * (Pi.single j (μ : ℂ) : Site L → ℂ) (chartMap c x) +
        -((annH u M : ℂ) ^ 2)⁻¹ * q (chartMap c x) := fun x hx => by
    rw [annPen_chart (annH u M) (dd / annH u M ^ 2) (fun y => Z y / annH u M ^ 2) W c (hD x hx).1
      (hD x hx).2, site_pencil hu hM, hrow x hx, mul_add]
  by_cases hj : ∃ z : Site N, chartMap c z = j
  · obtain ⟨z, hz⟩ := hj
    refine ⟨z, -(μ : ℂ), fun z₀ h₀ => hinj (hz.trans h₀.symm), fun x hx => ?_⟩
    rw [key x hx]
    refine congrArg (· + _) ?_
    by_cases hxz : x = z
    · rw [hxz, hz, Pi.single_eq_same, pointMass, ite_eq_left rfl]
      ring
    · have h1 : chartMap c x ≠ j := fun h => hxz (hinj (h.trans hz.symm))
      rw [Pi.single_eq_of_ne h1, pointMass, ite_eq_right hxz, mul_zero, mul_zero]
  · refine ⟨0, 0, fun z₀ h₀ => absurd ⟨z₀, h₀⟩ hj, fun x hx => ?_⟩
    have h1 : chartMap c x ≠ j := fun h => hj ⟨x, h⟩
    rw [key x hx, Pi.single_eq_of_ne h1, mul_zero, zero_mul]

end Chart

/-- The second norm on a ball of a bounded function is at most the side times the bound. -/
private lemma site_ball {N : ℕ} [NeZero N] {w r F : ℝ} (hw : 0 < w) (hF : 0 ≤ F) (a : Site N)
    {f : Site N → ℂ} (hf : ∀ x, ‖f x‖ ≤ F) : √(ballSq w a r f) ≤ w * N * F := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  unfold ballSq
  have h1 : ∑ x with w * torusDist a x ≤ r, ‖f x‖ ^ 2 ≤ (N : ℝ) ^ 2 * F ^ 2 := by
    calc _ ≤ ∑ x : Site N, ‖f x‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ ∑ _x : Site N, F ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast
          ring
  calc _ ≤ w ^ 2 * ((N : ℝ) ^ 2 * F ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- the equation on the chart and the list are one construction
/-- **The list of a late failure**, §41.1 [inw:35.1]: the normalized column `w` of a failed test is
at least `e^{−R/10}` on `k_*` separated labels of the part `S`, a list of the rule, at the scaled
distance at least two from the site `y` of the forcing and from the site `z₀`. -/
private theorem site_list {Ca : ℝ} (hCa : 0 < Ca) : ∃ C₁ cl : ℝ, 0 < C₁ ∧ 0 < cl ∧
    ∀ cs : ℝ, 0 < cs →
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {κ A₀ a ε N0 AF D κr J η R b μ θ : ℝ} {𝒞 : SiteFam}
    {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {r N : ℕ} [NeZero N]
    {S : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs} {y z₀ : Site l}
    {w ζ : Site l → ℂ}, u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
    HostParams cs J η H.u H.T H.M H.d l → 1 ≤ H.T → 1 ≤ r → r ≤ lastLevel → Q.LeftState K H r ω →
    Q.Tested K H r S ω → (∀ c ∈ S, ∀ z ∈ Q.Fa c, ∀ x, H.h * torusDist x z ≤ H.u ^ 2 →
      ∃ j, Q.Y.site S ω j ∈ 𝒞 H l ∧ H.h * torusDist x (Q.Y.site S ω j) ≤ 5 * (H.u ^ 10)⁻¹) →
    N ≤ l → 160 * ((listCut H.u : ℝ) + 3) ≤ annH H.u H.M * N →
    annH H.u H.M * N ≤ 320 * ((listCut H.u : ℝ) + 3) →
    ChartsGood N Ca H.u H.M H.d Finset.univ (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) →
    annH H.u H.M ≤ 1 / 200 → Real.exp (K.bl H.u Q.τ r (Q.t H (r + 1))) ≤ Real.exp b → 10 ≤ b →
    2000 * b ≤ R → 1000 * R + 100 * b ≤ Q.τ r / 2 → H.u ≤ Real.exp b →
    50 * (listCut H.u : ℝ) + 115 ≤ H.u →
    C₁ * H.u * (320 * ((listCut H.u : ℝ) + 3)) * Real.exp (60 * ((listCut H.u : ℝ) + 2)) ≤
      Real.exp (R / 10) → 5 * (H.u ^ 10)⁻¹ * R ≤ cl →
    FailCol (site_data Q K H r ω) (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S) θ (5 * b) H.h (Q.τ r) y μ w
      ζ →
    ∃ y' : Fin (listCut H.u) → Site l,
      (⟨listCut H.u, siteCols y'⟩ : ListIx l) ∈ (lateRule κr 𝒞).fam H l ∧
      ∀ i, (∃ j, Q.Y.site S ω j = y' i) ∧ Real.exp (-(R / 10)) ≤ ‖w (y' i)‖ ∧
        2 ≤ H.h * torusDist (y' i) y ∧ 2 ≤ H.h * torusDist (y' i) z₀ ∧
        ∃ s ∈ tileReg Q.Fa S, H.h * torusDist (y' i) s ≤ H.u ^ 2 := by
  classical
  obtain ⟨C₁, cl, hC₁, hcl, hcl', HL⟩ := late_list hCa
  refine ⟨C₁, cl, hC₁, hcl, fun cs hcs => ?_⟩
  obtain ⟨u₀, hu₀, HR⟩ := site_rule_mem hcs
  refine ⟨u₀, hu₀, ?_⟩
  intro l kt nn _ _ Ωs _ κ A₀ a ε N0 AF D κr J η R b μ θ 𝒞 Q K H r N _ S ω y z₀ W ζ hu hQ hH hT1 hr1
    hr hL hT hdense hNl hN1 hN2 hgood hw2 hbl hb hbR htR hub hk50 hsm hdens hW
  have hu1 : 1 ≤ H.u := hu₀.trans hu
  have hu0 : 0 < H.u := by linarith
  have hh : 0 < H.h := Real.exp_pos _
  have hE1 : ∀ q : ℝ, 0 < Real.exp q := Real.exp_pos
  obtain ⟨hw0, hwh, hhw⟩ := site_mesh_le hu0 (by linarith) hH
  have hM0 : 0 < H.M := by linarith [hH.mass_gt]
  set t := Q.τ r with htdef
  set d := site_data Q K H r ω with hd
  set k := listCut H.u with hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  obtain ⟨-, -, a3, a4, a5, -⟩ := site_state hQ hu0 hr1 hr hL
  have hSo : S ⊆ Q.out K H ω (r - 1) := partsIn_subset hT.1
  have hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp b := fun x z => (a5 x z).trans hbl
  have hν : ∀ z, ‖d.ν z‖ ≤ Real.exp (5 * b) := fun z => by
    rw [a4.2.2.2.1 z]
    have : Real.exp b ≤ Real.exp (5 * b) := Real.exp_le_exp.2 (by linarith)
    linarith [hcap z z, one_div_pos.2 (a4.2.2.1 z)]
  have hwid : d.β = H.h ^ 2 * Real.exp (-t) / H.u := by
    rw [hd, site_width hQ hr1 hr ω, show -(Q.τ r + -(2 * Real.log H.h)) =
      2 * Real.log H.h + -t by rw [htdef]; ring, Real.exp_add, two_mul, Real.exp_add,
      Real.exp_log hh, sq]
  set w := annH H.u H.M with hwdef
  -- the two meshes
  have hh2 : H.h ≤ 2 * w := by
    have h1 : Real.exp (-H.T) ≤ 1 / 2 := by
      have := Real.exp_le_exp.2 (show -H.T ≤ -1 by linarith)
      linarith [Real.exp_neg_one_lt_d9]
    nlinarith
  have hle : ∀ x z : Site l, w * torusDist x z ≤ H.h * torusDist x z := fun x z =>
    mul_le_mul_of_nonneg_right hwh (Nat.cast_nonneg _)
  have hge : ∀ x z : Site l, H.h * torusDist x z ≤ 2 * (w * torusDist x z) := fun x z => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh2 (Nat.cast_nonneg _)
  -- the chart at the maximum
  obtain ⟨⟨p, hpF, hp1⟩, -⟩ := hW.max
  have hpF' := hpF
  unfold tileReg at hpF'
  obtain ⟨c₀, hc₀, hpc⟩ := Finset.mem_biUnion.1 hpF'
  have hψ0 : chartMap (N := N) p 0 = p := by
    refine Prod.ext ?_ ?_ <;> simp [chartMap, Packet.cen]
  obtain ⟨hinj, hiso⟩ := chartMap_dist (N := N) hNl p
  have hiso' : ∀ x z : Site N, 4 * torusDist 0 x ≤ N → 4 * torusDist 0 z ≤ N →
      torusDist (chartMap p x) (chartMap p z) = torusDist x z := fun x z hx hz => by
    have h1 := site_cen x
    have h2 := site_cen z
    exact hiso x z (by omega) (by omega) (by omega) (by omega)
  have h00 : torusDist (0 : Site N) 0 = 0 := by simp [torusDist, cyclicDist]
  have hpre : ∀ q : Site l, w * torusDist p q ≤ 40 * ((k : ℝ) + 2) → ∃ x : Site N,
      chartMap p x = q ∧ 4 * torusDist 0 x ≤ N ∧ torusDist 0 x = torusDist p q := fun q hq => by
    have h1 : 4 * torusDist p q ≤ N := by
      have h2 : w * ((4 * torusDist p q : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_left h2 hw0
    have h3 : 0 < N := NeZero.pos N
    obtain ⟨x, hx, hx'⟩ := site_pre (N := N) p q (by omega)
    exact ⟨x, hx, by omega, hx'⟩
  have hin : ∀ x : Site N, w * torusDist 0 x ≤ 40 * ((k : ℝ) + 2) → 4 * torusDist 0 x ≤ N :=
    fun x hx => by
      have h2 : w * ((4 * torusDist 0 x : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_left h2 hw0
  have hN5 : 5 ≤ N := by
    have h1 : w * ((5 : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hw0
  have hcenter : ∀ x : Site N, 4 * torusDist 0 x ≤ N →
      torusDist p (chartMap p x) = torusDist 0 x := fun x hx => by
    have h1 := hiso' 0 x (by omega) hx
    rwa [hψ0] at h1
  -- the equation on the chart
  obtain ⟨z, β', hz, heq⟩ := site_chart_eq (N := N) (dd := H.d) (μ := μ)
    (Z := nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) (W := W)
    (q := fun y => (d.β : ℂ) * d.ν y * W y) (j := y) (c := p)
    (D := fun x => w * torusDist 0 x ≤ 20 * ((k : ℝ) + 2) + 4) hNl hu0 hM0
    (fun x hx => by
      have h1 := site_cen x
      have h2 := hin x (by linarith)
      constructor <;> omega)
    (fun x hx => failCol_rows (R := Q.R 1 ω) (fun c x z hne => by
        by_contra hc
        refine hne ?_
        have h1 : Q.Rs ω c x z = 0 := by
          by_contra h1; exact hc ((hQ.resid.supp ω c).1 x z h1)
        rw [AsmPath.R, Matrix.add_apply, h1, zero_add]
        by_cases hxz : x = z
        · subst hxz
          have h2 : Q.Pe ω c x = 0 := by
            by_contra h2
            have h3 := (hQ.resid.supp ω c).2.1 x (Or.inr h2)
            exact hc ⟨h3, h3⟩
          simp [h2]
        · exact diagonal_apply_ne _ hxz) hSo a4 a3 hW fun hmem => by
      unfold tileReg at hmem
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hmem
      have h1 := (site_apart hT hc hc₀).trans_le (hQ.tiles.2.2.2.2 c₀ c p hpc _ hxc).1
      have h2 := hge p (chartMap p x)
      rw [hcenter x (hin x (by linarith))] at h1 h2
      have h3 : H.u ≤ Real.exp (10 * t) := hub.trans (Real.exp_le_exp.2 (by linarith))
      linarith)
  obtain ⟨f, hf⟩ : ∃ f : Site N → ℂ, f = fun x => -((w : ℂ) ^ 2)⁻¹ *
      ((d.β : ℂ) * d.ν (chartMap p x) * W (chartMap p x)) := ⟨_, rfl⟩
  have hfF : ∀ x, ‖f x‖ ≤ 4 * Real.exp (-t + 10 * b) := fun x => by
    have h1 := failCol_force hW hh hu1 hwid hν (chartMap p x)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [hf]
    simp only
    rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0.le,
      inv_mul_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h2 : H.h ^ 2 ≤ 4 * w ^ 2 := by nlinarith
    calc Real.exp (-t + 2 * (5 * b)) * H.h ^ 2
        ≤ Real.exp (-t + 2 * (5 * b)) * (4 * w ^ 2) := by gcongr
      _ = _ := by rw [show 2 * (5 * b) = 10 * b by ring]; ring
  -- the dense set
  set Λ : Set (Site N) := {x | (∃ j, Q.Y.site S ω j = chartMap p x ∧ chartMap p x ∈ 𝒞 H l) ∨
    20 * ((k : ℝ) + 2) + 5 < w * torusDist 0 x} with hΛ
  have hu10 : 0 < (H.u ^ 10)⁻¹ := by positivity
  have hu10' : 5 * (H.u ^ 10)⁻¹ ≤ 5 := by
    have : (H.u ^ 10)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    linarith
  have hΛd : ∀ x : Site N, ∃ y ∈ Λ, w * torusDist x y ≤ 5 * (H.u ^ 10)⁻¹ := by
    intro x
    by_cases hx : 20 * ((k : ℝ) + 2) + 5 < w * torusDist 0 x
    · refine ⟨x, Or.inr hx, ?_⟩
      have : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      rw [this]
      simp only [Nat.cast_zero, mul_zero]
      positivity
    · push Not at hx
      have hx4 := hin x (by linarith)
      have h1 := hge p (chartMap p x)
      rw [hcenter x hx4] at h1
      have h1' : H.h * torusDist (chartMap p x) p ≤ H.u := by
        rw [site_symm, hcenter x hx4]
        linarith
      obtain ⟨j, hj, hj'⟩ := hdense c₀ hc₀ p hpc (chartMap p x)
        (h1'.trans (le_self_pow₀ hu1 two_ne_zero))
      have h2 := hle (chartMap p x) (Q.Y.site S ω j)
      have h3 := site_tri hw0.le p (chartMap p x) (Q.Y.site S ω j)
      rw [hcenter x hx4] at h3
      obtain ⟨x', hx', hx4', -⟩ := hpre (Q.Y.site S ω j) (by linarith)
      refine ⟨x', Or.inl ⟨j, hx'.symm, hx' ▸ hj⟩, ?_⟩
      rw [← hiso' x x' hx4 hx4', hx']
      linarith
  -- the second excluded site
  obtain ⟨z', hz'⟩ : ∃ z' : Site N, ∀ q : Site N, chartMap p q = z₀ → z' = q := by
    by_cases h : ∃ q : Site N, chartMap p q = z₀
    · obtain ⟨q, hq⟩ := h
      exact ⟨q, fun q' hq' => hinj (hq.trans hq'.symm)⟩
    · exact ⟨0, fun q hq => absurd ⟨q, hq⟩ h⟩
  obtain ⟨Y, hY⟩ := hgood p (Finset.mem_univ p)
  -- the number of steps of the density
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = ⌈2 * (R / 10 + 5 * b)⌉₊ := ⟨_, rfl⟩
  have hn₁R : (n₁ : ℝ) ≤ R := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * (R / 10 + 5 * b) by linarith)).le
    rw [← hn₁] at this
    linarith
  have hn₁1 : 1 ≤ n₁ := by
    rw [hn₁]
    exact Nat.ceil_pos.2 (by linarith)
  have hn₁2 : Real.exp (R / 10 + 5 * b) ≤ 2 ^ n₁ := by
    have h1 := Nat.le_ceil (2 * (R / 10 + 5 * b))
    rw [← hn₁] at h1
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have h3 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      exact le_of_sq_le_sq h3 (by norm_num)
    calc _ ≤ Real.exp (n₁ * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (1 / 2) ^ n₁ := Real.exp_natCast_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (hE1 _).le h2 _
  have hNu : w * N ≤ 9 * H.u := by linarith
  obtain ⟨y', hy', hsep'⟩ := HL N w H.u (H.d / w ^ 2) (Real.exp (5 * b)) (Real.exp (-(R / 10)))
    (5 * (H.u ^ 10)⁻¹) k n₁ Y
    (fun x => nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω (chartMap p x) / w ^ 2) 0 z z' β'
    (fun x => W (chartMap p x)) f Λ hY hw0 hw2 hu1 (by linarith)
    (fun x hx => by rw [hf]; exact heq x hx) (fun x _ => hW.size.1 _)
    (by
      refine (site_ball hw0 (by positivity) 0 hfF).trans ?_
      calc w * N * (4 * Real.exp (-t + 10 * b)) ≤ 9 * Real.exp b * (4 * Real.exp (-t + 10 * b)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 36 * Real.exp (-t + 11 * b) := by
            rw [show -t + 11 * b = b + (-t + 10 * b) by ring, Real.exp_add b (-t + 10 * b)]
            ring
        _ ≤ _ := site_absorb (by linarith))
    (by rw [hψ0, hp1]) (hE1 _)
    (by
      have h1 : C₁ * H.u * (w * N) * Real.exp (60 * ((k : ℝ) + 2)) ≤ Real.exp (R / 10) := by
        refine le_trans ?_ hsm
        gcongr
      calc _ ≤ Real.exp (R / 10) * Real.exp (-(R / 10)) :=
            mul_le_mul_of_nonneg_right h1 (hE1 _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    hn₁1
    (by
      calc Real.exp (5 * b) = Real.exp (R / 10 + 5 * b) * Real.exp (-(R / 10)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn₁2 (hE1 _).le)
    (by positivity)
    ((mul_le_mul_of_nonneg_left hn₁R (by positivity)).trans hdens) hΛd
  have hy5 : ∀ i, w * torusDist 0 (y' i) ≤ 20 * ((k : ℝ) + 2) + 5 := fun i => (hy' i).2.2.2.2
  have hyl : ∀ i, ∃ j, Q.Y.site S ω j = chartMap p (y' i) ∧ chartMap p (y' i) ∈ 𝒞 H l := by
    intro i
    rcases (hy' i).1 with h | h
    · exact h
    · exact absurd h (not_lt.2 (hy5 i))
  have hρ1 : 5 * (H.u ^ 10)⁻¹ ≤ 1 := by
    have h6 : 5 * (H.u ^ 10)⁻¹ ≤ 5 * (H.u ^ 10)⁻¹ * R :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hexcl : ∀ (q : Site l) (z : Site N), (∀ x : Site N, chartMap p x = q → z = x) → ∀ i,
      2 ≤ w * torusDist z (y' i) → 2 ≤ H.h * torusDist (chartMap p (y' i)) q := by
    intro q z hz i h2
    by_contra hc
    push Not at hc
    have hi4 := hin (y' i) (by linarith [hy5 i])
    have h3 := site_tri hw0.le p (chartMap p (y' i)) q
    rw [hcenter _ hi4] at h3
    have h4 := hle (chartMap p (y' i)) q
    obtain ⟨x, hx, hx4, -⟩ := hpre q (by linarith [hy5 i])
    rw [hz x hx, site_symm, ← hiso' _ _ hi4 hx4, hx] at h2
    linarith
  refine ⟨fun i => chartMap p (y' i), HR κr 𝒞 H J η l N p 0 _ y' hu hH hNl (by linarith)
    (by rw [h00]; simp) hρ1 (fun i => ⟨(hyl i).choose_spec.2, hy5 i⟩) hsep', fun i => ⟨?_,
      (hy' i).2.1, hexcl y z hz i (hy' i).2.2.1, hexcl z₀ z' hz' i (hy' i).2.2.2.1, p, hpF, ?_⟩⟩
  · obtain ⟨j, hj, -⟩ := hyl i
    exact ⟨j, hj⟩
  · have h1 := hge p (chartMap p (y' i))
    rw [hcenter _ (hin (y' i) (by linarith [hy5 i]))] at h1
    rw [site_symm, hcenter _ (hin (y' i) (by linarith [hy5 i]))]
    have h2 : H.u ≤ H.u ^ 2 := le_self_pow₀ hu1 two_ne_zero
    linarith [hy5 i]

end AndersonEdge

end

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.TwoGauss AndersonEdge.Lower

namespace AndersonEdge

/-! ### The Gram bound and the norms at the anchor -/

/-- For real vectors `x, y` the optical norm of `x + iy` splits, §41.3 [inw:35.3]. -/
private lemma site_split_norm {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian)
    (hT : Hᵀ = H) {E : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (x y : Site l → ℝ) :
    l2sq ((Rmat d * d.G) *ᵥ fun a => (x a : ℂ) + Complex.I * (y a : ℂ)) =
      l2sq ((Rmat d * d.G) *ᵥ fun a => (x a : ℂ)) +
        l2sq ((Rmat d * d.G) *ᵥ fun a => (y a : ℂ)) := by
  have hGT : d.Gᵀ = d.G := by
    rw [hG, transpose_nonsing_inv]
    congr 1
    rw [fieldPencil, transpose_sub, transpose_sub, hT, transpose_smul, transpose_smul,
      transpose_one, diagonal_transpose]
  obtain ⟨X, hX⟩ : ∃ X : Site l → ℂ, X = fun a => (x a : ℂ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Site l → ℂ, Y = fun a => (y a : ℂ) := ⟨_, rfl⟩
  have hsX : star X = X := by
    rw [hX]; funext a; exact Complex.conj_ofReal _
  have hsY : star Y = Y := by
    rw [hY]; funext a; exact Complex.conj_ofReal _
  have h0 : (fun a => (x a : ℂ) + Complex.I * (y a : ℂ)) = X + Complex.I • Y := by
    rw [hX, hY]; rfl
  have hsw : Y ⬝ᵥ (d.G *ᵥ X) = X ⬝ᵥ (d.G *ᵥ Y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hGT, dotProduct_comm]
  rw [h0, ← hX, ← hY, site_energy hH hβ hy hdet hG, site_energy hH hβ hy hdet hG,
    site_energy hH hβ hy hdet hG, star_add, star_smul, hsX, hsY, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, hsw]
  simp only [Complex.star_def, Complex.conj_I, smul_eq_mul]
  rw [← Complex.add_im]
  congr 1
  linear_combination (-(Y ⬝ᵥ d.G *ᵥ Y)) * Complex.I_sq

/-- **The Gram bound of a list**, (40.1) [eq:D12] from (43.1) [eq:L43]: a lower bound of the optical
norm on the real span of the columns `SV` bounds the least singular value of `B_SV`. -/
private lemma site_gram {l n r₀ k : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian)
    (hT : Hᵀ = H) {E : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    {s : Fin n → Site l} {Q : Matrix (Site l) (Fin r₀) ℝ} {U : Matrix (Fin n) (Fin k) ℂ}
    {P : Matrix (Site l) (Fin k) ℝ}
    (hU : ∀ x a, (P x a : ℂ) = ∑ i, (if x = s i then U i a else 0)) (hk : 0 < k) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ f : Fin k → ℝ, c ^ 2 * ∑ j, f j ^ 2 ≤ Rq d (colVec P f)) :
    c ≤ sv (coreB (site_rows d (augCols s Q)) * U) (k - 1) := by
  have hM : coreB (site_rows d (augCols s Q)) * U =
      (Rmat d * d.G * P.map Complex.ofReal).submatrix (Fintype.equivFin (Site l)).symm id := by
    have h1 : (augCols s Q).map Complex.ofReal * (Matrix.of fun i a =>
        Fin.append (fun j => U j a) (fun _ => (0 : ℂ)) i) = P.map Complex.ofReal := by
      ext x a
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      simp only [Matrix.map_apply, augCols, Matrix.of_apply, Fin.append_left, Fin.append_right,
        mul_zero, Finset.sum_const_zero, add_zero, hU x a]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [← h1, ← site_rows_mul, ← Matrix.mul_assoc]
    ext i a
    change ∑ j, site_rows d (augCols s Q) i (Fin.castAdd r₀ j) * U j a = _
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp only [Matrix.of_apply, Fin.append_left, Fin.append_right, mul_zero,
      Finset.sum_const_zero, add_zero]
    rfl
  refine sv_of_lower _ hc hk fun f => ?_
  have h1 : toEuclideanLin (coreB (site_rows d (augCols s Q)) * U) f =
      WithLp.toLp 2 fun i => ((Rmat d * d.G) *ᵥ fun a =>
        (((P *ᵥ fun j => (f j).re) a : ℝ) : ℂ) + Complex.I * ((P *ᵥ fun j => (f j).im) a : ℝ))
          ((Fintype.equivFin (Site l)).symm i) := by
    have h2 : (fun a => (((P *ᵥ fun j => (f j).re) a : ℝ) : ℂ) +
        Complex.I * ((P *ᵥ fun j => (f j).im) a : ℝ)) = P.map Complex.ofReal *ᵥ f.ofLp := by
      funext a
      simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, ← mul_add, mul_comm Complex.I, Complex.re_add_im]
    rw [hM, h2, mulVec_mulVec]
    rfl
  rw [h1, site_rows_norm, site_split_norm hH hT hβ hy hdet hG]
  have h3 := add_le_add (h fun j => (f j).re) (h fun j => (f j).im)
  have h4 : ‖f‖ ^ 2 = (∑ j, (f j).re ^ 2) + ∑ j, (f j).im ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, h4, mul_add]
  exact h3

/-- The norms of the augmented matrices of the anchor, (40.1) [eq:D12], for entries at most `g₀`. -/
private lemma site_norms {l n r₀ : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian)
    {E g₀ : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hg₀ : 1 ≤ g₀) (hcap : ∀ x z, ‖d.G x z‖ ≤ g₀) (s : Fin n → Site l)
    {Q : Matrix (Site l) (Fin r₀) ℝ} (hQ : ∀ i, ∑ x, |Q x i| ≤ 1) :
    ‖((augCols s Q).map Complex.ofReal)ᵀ * d.G * (augCols s Q).map Complex.ofReal‖ ≤
        ((n : ℝ) + r₀) * g₀ ∧
      ‖site_rows d (augCols s Q)‖ ≤ 1 + ((n : ℝ) + r₀) * g₀ ∧
      ‖coreB (site_rows d (augCols s Q))‖ ≤ 1 + (n : ℝ) * g₀ := by
  have hone : ∀ {q : ℕ} {P : Matrix (Site l) (Fin q) ℝ}, (∀ i, ∑ x, |P x i| ≤ 1) →
      ‖(P.map Complex.ofReal)ᵀ * d.G * P.map Complex.ofReal‖ ≤ q * g₀ ∧
        ‖site_rows d P‖ ≤ 1 + q * g₀ := by
    intro q P hP
    obtain ⟨h1, h2⟩ := augmented_norms d.G P (by linarith) hcap hP (site_rows d P)
      (site_rows_ward hH hβ hy hdet hG P)
    have h0 : 0 ≤ (q : ℝ) * g₀ := by positivity
    exact ⟨h1, by nlinarith [norm_nonneg (site_rows d P)]⟩
  have hunit : ∀ j : Fin n, ∑ x, |(if x = s j then (1 : ℝ) else 0)| ≤ 1 := fun j => by
    simp [apply_ite abs]
  obtain ⟨h1, h2⟩ := hone (P := augCols s Q) fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [augCols, Matrix.of_apply, Fin.append_left] using hunit j
    · simpa only [augCols, Matrix.of_apply, Fin.append_right] using hQ j
  obtain ⟨-, h3⟩ := hone (P := Matrix.of fun x j => if x = s j then (1 : ℝ) else 0) hunit
  push_cast at h1 h2
  refine ⟨h1, h2, le_of_eq_of_le (congrArg norm ?_) h3⟩
  ext i j
  change site_rows d (augCols s Q) i (Fin.castAdd r₀ j) = _
  simp only [site_rows, Matrix.mul_apply, Matrix.map_apply, augCols, Matrix.of_apply,
    Fin.append_left]

/-- The norm of a real diagonal matrix with entries in `[0, q]` is at most `q`. -/
private lemma site_rdiag {n : ℕ} {w : Fin n → ℝ} {q : ℝ} (hq : 0 ≤ q) (hw : ∀ i, |w i| ≤ q) :
    ‖rdiag w‖ ≤ q := by
  rw [rdiag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hq]
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hw i

end AndersonEdge

end

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.TwoGauss AndersonEdge.Lower AndersonEdge.Chart

namespace AndersonEdge

/-! ### The data of §40 at the anchor -/

/-- `log⁺ x ≤ y` for `x ≤ e^y`. -/
private lemma site_posLog {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ Real.exp y) :
    Real.posLog x ≤ y := by
  unfold Real.posLog
  refine max_le hy ?_
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; exact hy
  · exact (Real.log_le_iff_le_exp h0).2 h

/-- The bound `1 + log n + log⁺(‖W‖/σ) + log⁺(|g|Σw)` of the logarithm per power in §40 [sec:det],
for `log n ≤ κ(H₀ + log u)`, `w ≤ u^{1.1}`, `σ = e^{−J₀}` and `|g| ≤ u^c`. -/
def site_q (κ c u : ℝ) : ℝ :=
  1 + κ * (sizeCut u + Real.log u) + (11 / 10 * Real.log u + varCost u) +
    (max c 0 + 11 / 10) * Real.log u

/-- The loss of the Gram bound of a list of `k_*` columns before a late level, (43.1) [eq:L43]. -/
def site_loss (CL u t : ℝ) (r : ℕ) : ℝ :=
  CL * (r + 3 / 2) * (1 + Real.log u + √t + t / √u + t * listCut u / u) / 2

/-- The rows of §40 [sec:det] at a late level: the rate `R` against the cost `b`, the number of the
lists, the volume (30.4) [eq:D5], the columns (30.5) [eq:D6] and the appended coordinates. -/
structure Site_Late (κ c CL ε : ℝ) (H : HostPar) (r k : ℕ) (t R b : ℝ) : Prop where
  /-- The cost is `o(R)`. -/
  eps : 10 * b ≤ ε * R
  /-- The logarithm of the number of the labels. -/
  count : κ * (sizeCut H.u + Real.log H.u) ≤ b
  /-- The number of the lists. -/
  lists : listCut H.u * (κ * (sizeCut H.u + Real.log H.u)) ≤ ε * k * R
  /-- The volume. -/
  volume : (volCost H.u + 1) * site_q κ c H.u ≤ ε * k * R
  /-- The columns. -/
  column : (6 * b + site_loss CL H.u t r) * site_q κ c H.u ≤ ε * R
  /-- The appended coordinates. -/
  added : 300 * (H.u * scaleD H.u ^ (-(120018 / 100000) : ℝ) + 3) ≤ k
  /-- The largest weight. -/
  top : H.u ^ (11 / 10 : ℝ) ≤ Real.exp b
  /-- The least weight. -/
  floor : varCost H.u / 2 ≤ b
  /-- The least weight against the shifts. -/
  dev : 6 ≤ Real.exp (varCost H.u / 2)
  /-- The powers `u^{0.025}u^{1.004}` and `u^{κ+1}` of the residual of a part. -/
  mass : H.u * H.u ^ κ + H.u ^ (0.025 : ℝ) * H.u ^ (1.004 : ℝ) ≤ Real.exp b

/-- The columns `S V` of a list of varied sites are those of the frame placed by the embedding. -/
private lemma site_cols {l n k m : ℕ} (s : Fin n → Site l) (e : Fin k ↪ Fin n)
    (V : Matrix (Fin k) (Fin m) ℝ) (x : Site l) (a : Fin m) :
    (((siteCols (s ∘ e) * V) x a : ℝ) : ℂ) =
      ∑ i, (if x = s i then (Matrix.of fun i a => ∑ j, if e j = i then (V j a : ℂ) else 0 :
        Matrix (Fin n) (Fin m) ℂ) i a else 0) := by
  classical
  have h3 : ∀ i, (if x = s i then ∑ j, (if e j = i then (V j a : ℂ) else 0) else 0) =
      ∑ j, if e j = i then (if x = s i then (V j a : ℂ) else 0) else 0 := by
    intro i
    split_ifs
    · rfl
    · simp
  rw [Matrix.mul_apply]
  simp only [siteCols, Matrix.of_apply, Function.comp_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  split_ifs <;> simp

section Anchor

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {κ A₀ a ε' N0 AF D : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs}
  {K : StageConst} {H : HostPar}

open Classical in
/-- The lists of the varied sites `s` of the anchor `ω₀`: the embeddings of `k_*` indices whose
point columns are a list that is protected at the stage `r`, §41.1 [inw:35.1]. -/
def site_emb (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (r : ℕ)
    (ω₀ : GridSpace (Site l) n Ωs) {n' : ℕ} (s : Fin n' → Site l) :
    Finset (Fin (listCut H.u) ↪ Fin n') :=
  Finset.univ.filter fun e => Q.Prot K H r ω₀ ⟨listCut H.u, siteCols (s ∘ e)⟩

/-- The sets of indices of the lists of `site_emb`. -/
def site_sets (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (r : ℕ)
    (ω₀ : GridSpace (Site l) n Ωs) {n' : ℕ} (s : Fin n' → Site l) : Finset (Finset (Fin n')) :=
  (site_emb Q K H r ω₀ s).image fun e => Finset.univ.map e

open Classical in
/-- The frame of a list on the varied sites: that of §43.2 [sub:joint-2] for the list, placed by the
embedding. -/
def site_frame (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (r : ℕ)
    (ω₀ : GridSpace (Site l) n Ωs) {n' : ℕ} (s : Fin n' → Site l) (D : Finset (Fin n')) :
    Matrix (Fin n') (Fin (Q.dm (listCut H.u))) ℂ :=
  if h : ∃ e ∈ site_emb Q K H r ω₀ s, Finset.univ.map e = D then
    Matrix.of fun i a => ∑ j, if h.choose j = i then
      (Q.V ⟨listCut H.u, siteCols (s ∘ h.choose)⟩ ω₀ j a : ℂ) else 0
  else 0

/-- **The hypotheses of §40 [sec:det] at the anchor**, §41.3 [inw:35.3]: the augmented matrices, the
protected lists on the varied sites and the diagonal `Pd + ξ` satisfy `DetHyp`, given (38.2)
[eq:D11] for these sites and one list. -/
private theorem site_det {ε c g R b : ℝ} (hQ : Q.Ok K H A₀ κ 𝒞 a ε' N0 AF D) (hu : 1 ≤ H.u) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ lastLevel) {ω₀ : GridSpace (Site l) n Ωs} (hL : Q.LeftRec K H r ω₀)
    {S : Finset (TileIndex kt kt)} (hG : Q.Good H κ 𝒞 S ω₀) {n' r₀ : ℕ}
    (f : Fin n' ↪ Fin (Q.Y.num S)) {ξ : Fin n' → ℝ} (hξ : ∀ j, |ξ j| ≤ varDev H.u)
    {Qc : Matrix (Site l) (Fin r₀) ℝ} (hQc : ∀ i, ∑ x, |Qc x i| ≤ 1)
    (hr₀ : (r₀ : ℝ) ≤ H.u * scaleD H.u ^ (-(120018 / 100000) : ℝ) + 2)
    (hdk : 1 ≤ Q.dm (listCut H.u)) (hdk' : Q.dm (listCut H.u) ≤ n')
    (hr₀b : (r₀ : ℝ) ≤ Real.exp b) (hg : |g| ≤ H.u ^ c) (hCL : 0 ≤ K.CL) (hκ : 0 ≤ κ)
    (hb : 10 ≤ b) (hbl : Real.exp (K.bl H.u Q.τ r (Q.t H (r + 1))) ≤ Real.exp b)
    (hN : Site_Late κ c K.CL ε H r (Q.dm (listCut H.u)) (Q.τ r) R b)
    (hbud : CenteredBudget (Q.dm (listCut H.u)) (Matrix.of fun i j => (site_data Q K H r ω₀).G
      (Q.Y.site S ω₀ (f i)) (Q.Y.site S ω₀ (f j))) (fun i => Q.Y.wt S ω₀ (f i)) g (volCost H.u)) :
    DetHyp ε R (((augCols (fun j => Q.Y.site S ω₀ (f j)) Qc).map Complex.ofReal)ᵀ *
      (site_data Q K H r ω₀).G * (augCols (fun j => Q.Y.site S ω₀ (f j)) Qc).map Complex.ofReal)
      (site_rows (site_data Q K H r ω₀) (augCols (fun j => Q.Y.site S ω₀ (f j)) Qc))
      (site_sets Q K H r ω₀ fun j => Q.Y.site S ω₀ (f j))
      (site_frame Q K H r ω₀ fun j => Q.Y.site S ω₀ (f j))
      (fun j => (∑ c ∈ S, Q.Pe ω₀ c (Q.Y.site S ω₀ (f j))) + ξ j) (varDev H.u)
      (varDev H.u * (1 + √(varDev H.u))) (fun i => Q.Y.wt S ω₀ (f i)) g (volCost H.u)
      (site_loss K.CL H.u (Q.τ r) r) := by
  classical
  have hu0 : 0 < H.u := by linarith
  have hlog : 0 ≤ Real.log H.u := Real.log_nonneg hu
  have hE1 : ∀ q : ℝ, 0 < Real.exp q := Real.exp_pos
  have hJ0 : 0 ≤ varCost H.u := Real.rpow_nonneg hu0.le _
  have hσ0 : 0 < varDev H.u := hE1 _
  have hσ1 : varDev H.u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hσs : √(varDev H.u) ≤ 1 := Real.sqrt_le_one.2 hσ1
  have hσs0 := Real.sqrt_nonneg (varDev H.u)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := site_state hQ hu0 hr1 hr hL.state
  set d := site_data Q K H r ω₀ with hd
  set s : Fin n' → Site l := fun j => Q.Y.site S ω₀ (f j) with hs
  set w : Fin n' → ℝ := fun i => Q.Y.wt S ω₀ (f i) with hw
  have hT : (site_ham Q K H r ω₀)ᵀ = site_ham Q K H r ω₀ := by
    ext x z
    rw [transpose_apply, ← b1.1.apply x z]
    exact (Complex.conj_eq_iff_im.2 (b1.2 z x)).symm
  have hcap : ∀ x z, ‖d.G x z‖ ≤ Real.exp b := fun x z => by
    linarith [(b5 x z).trans hbl, one_div_pos.2 (b4.2.2.1 x)]
  have hb1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  obtain ⟨n1, n2, n3⟩ := site_norms (Q := Qc) b1.1 b4.2.1 b4.2.2.1 b2 b3 hb1 hcap s hQc
  -- the number of sites
  have hn'c : (n' : ℝ) ≤ Real.exp (κ * (sizeCut H.u + Real.log H.u)) := by
    have h1 : n' ≤ Q.Y.num S := by simpa using Fintype.card_le_of_embedding f
    exact (Nat.cast_le.2 h1).trans hG.count
  have hn'0 : (1 : ℝ) ≤ n' := by exact_mod_cast hdk.trans hdk'
  have hlogn : Real.log n' ≤ κ * (sizeCut H.u + Real.log H.u) :=
    (Real.log_le_iff_le_exp (by linarith)).2 hn'c
  have hn'b : (n' : ℝ) ≤ Real.exp b := hn'c.trans (Real.exp_le_exp.2 hN.count)
  -- the weights
  have hwf : ∀ i, Real.exp (-(varCost H.u / 2)) ≤ w i := fun i => hG.floor (f i)
  have hw0 : ∀ i, 0 < w i := fun i => (hE1 _).trans_le (hwf i)
  have hwall : ∀ j, 0 ≤ Q.Y.wt S ω₀ j := fun j => (hE1 _).le.trans (hG.floor j)
  have hwsum : ∑ i, w i ≤ H.u ^ (11 / 10 : ℝ) := by
    refine le_trans ?_ hG.sum
    rw [hw, ← Finset.sum_map Finset.univ f fun j => Q.Y.wt S ω₀ j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hwall j
  have hwtop : ∀ i, w i ≤ H.u ^ (11 / 10 : ℝ) := fun i =>
    (Finset.single_le_sum (fun i _ => (hw0 i).le) (Finset.mem_univ i)).trans hwsum
  have hpow : 0 < H.u ^ (11 / 10 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hnw : ‖rdiag w‖ ≤ H.u ^ (11 / 10 : ℝ) := site_rdiag hpow.le fun i => by
    rw [abs_of_pos (hw0 i)]; exact hwtop i
  have hnw' : ‖rdiag w⁻¹‖ ≤ Real.exp b := site_rdiag (hE1 _).le fun i => by
    rw [Pi.inv_apply, abs_of_pos (inv_pos.2 (hw0 i))]
    refine (inv_anti₀ (hE1 _) (hwf i)).trans ?_
    rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 hN.floor
  -- the logarithm per power
  have hcq : centeredQ (varDev H.u) w g ≤ site_q κ c H.u := by
    have h1 : Real.posLog (‖rdiag w‖ / varDev H.u) ≤ 11 / 10 * Real.log H.u + varCost H.u := by
      refine site_posLog (by positivity) (by positivity) ?_
      rw [Real.exp_add, mul_comm (11 / 10 : ℝ), ← Real.rpow_def_of_pos hu0, varDev,
        div_eq_mul_inv, ← Real.exp_neg, neg_neg]
      exact mul_le_mul_of_nonneg_right hnw (hE1 _).le
    have h2 : Real.posLog (|g| * ∑ i, w i) ≤ (max c 0 + 11 / 10) * Real.log H.u := by
      have h3 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw0 i).le
      refine site_posLog (by positivity) (mul_nonneg (by linarith [le_max_right c 0]) hlog) ?_
      rw [mul_comm (max c 0 + 11 / 10), ← Real.rpow_def_of_pos hu0, Real.rpow_add hu0]
      exact mul_le_mul (hg.trans (Real.rpow_le_rpow_of_exponent_le hu (le_max_left _ _))) hwsum h3
        (Real.rpow_nonneg hu0.le _)
    unfold centeredQ site_q
    linarith
  have hcq0 : 0 ≤ centeredQ (varDev H.u) w g := by
    unfold centeredQ
    have := Real.log_nonneg hn'0
    have h1 := Real.posLog_nonneg (x := ‖rdiag w‖ / varDev H.u)
    have h2 := Real.posLog_nonneg (x := |g| * ∑ i, w i)
    linarith
  have hlogR : Real.posLog (‖((augCols s Qc).map Complex.ofReal)ᵀ * d.G *
      (augCols s Qc).map Complex.ofReal‖ + ‖site_rows d (augCols s Qc)‖) ≤ 10 * b := by
    refine site_posLog (by positivity) (by linarith) ?_
    have h1 : ((n' : ℝ) + r₀) * Real.exp b ≤ 2 * Real.exp (2 * b) := by
      refine (mul_le_mul_of_nonneg_right (add_le_add hn'b hr₀b) (hE1 _).le).trans (le_of_eq ?_)
      rw [two_mul b, Real.exp_add]; ring
    have h2 : 1 ≤ Real.exp (2 * b) := Real.one_le_exp (by linarith)
    have h3 : 5 * Real.exp (2 * b) ≤ Real.exp (10 * b) := site_absorb (by linarith)
    linarith
  have hloss : 0 ≤ site_loss K.CL H.u (Q.τ r) r := by
    have h1 := hQ.times.2.2.1 r
    have h2 : 0 ≤ Q.τ r := le_trans (by
      unfold levelScale lateScale
      unfold ordScale
      have h3 : 0 ≤ scaleD H.u := Real.rpow_nonneg hu0.le _
      split_ifs
      · exact Real.rpow_nonneg h3 _
      · exact mul_nonneg (Real.rpow_nonneg h3 _) (Real.rpow_nonneg h3 _)) h1.1
    unfold site_loss
    positivity
  have hemb : ∀ e ∈ site_emb Q K H r ω₀ s, Q.Prot K H r ω₀ ⟨listCut H.u, siteCols (s ∘ e)⟩ :=
    fun e he => (Finset.mem_filter.1 he).2
  have hUD : ∀ D ∈ site_sets Q K H r ω₀ s, ∃ e ∈ site_emb Q K H r ω₀ s, Finset.univ.map e = D ∧
      site_frame Q K H r ω₀ s D = Matrix.of fun i a => ∑ j, if e j = i then
        (Q.V ⟨listCut H.u, siteCols (s ∘ e)⟩ ω₀ j a : ℂ) else 0 := by
    intro D hD
    have h : ∃ e ∈ site_emb Q K H r ω₀ s, Finset.univ.map e = D := by
      obtain ⟨e, he, h1⟩ := Finset.mem_image.1 hD
      exact ⟨e, he, h1⟩
    refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
    unfold site_frame
    rw [dite_eq_left h]
  refine
    { dim_le := hdk'
      added_le := ?_
      dev_pos := hσ0
      dev_le := le_mul_of_one_le_right hσ0.le (by linarith)
      dev_ge := ?_
      sites := hlogn.trans (hN.count.trans (by linarith [hN.eps]))
      entries := hlogR.trans hN.eps
      lists := ?_
      frames := ?_
      shift_le := ?_
      weights := ?_
      volume := ?_
      loss_nonneg := hloss
      gram := ?_
      column := ?_
      budget := ?_ }
  · have h1 := hN.added
    have h2 : (300 * r₀ : ℝ) ≤ Q.dm (listCut H.u) := by linarith
    exact_mod_cast h2
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hσ0.le
  · refine le_trans ?_ hN.lists
    have h1 : (site_sets Q K H r ω₀ s).card ≤ n' ^ listCut H.u := by
      refine Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_)
      have := Fintype.card_le_of_injective (fun e : Fin (listCut H.u) ↪ Fin n' => (e : _ → _))
        DFunLike.coe_injective
      simpa using this
    rcases Nat.eq_zero_or_pos (site_sets Q K H r ω₀ s).card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hκ
        (add_nonneg (Real.rpow_nonneg hu0.le _) hlog))
    · calc Real.log (site_sets Q K H r ω₀ s).card ≤ Real.log ((n' : ℝ) ^ listCut H.u) :=
            Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h1)
        _ = listCut H.u * Real.log n' := Real.log_pow _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _)
  · intro D hD
    obtain ⟨e, he, h1, h2⟩ := hUD D hD
    rw [h2, ← h1]
    exact frame_embed e _ (hQ.frames.2.1 ω₀ _ (hemb e he).1)
  · intro i
    have h1 := hG.dom (f i)
    have h2 := abs_add_le (∑ c ∈ S, Q.Pe ω₀ c (Q.Y.site S ω₀ (f i))) (ξ i)
    have h3 := hξ i
    have h4 : varDev H.u * (1 + √(varDev H.u)) ≤ 2 * varDev H.u := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hσ0.le
    have h5 : 6 * varDev H.u ≤ w i := by
      refine le_trans ?_ (hwf i)
      have h6 : varDev H.u = Real.exp (-(varCost H.u / 2)) * Real.exp (-(varCost H.u / 2)) := by
        rw [varDev, ← Real.exp_add]; congr 1; ring
      have h7 : Real.exp (varCost H.u / 2) * Real.exp (-(varCost H.u / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h8 := mul_le_mul_of_nonneg_right hN.dev (hE1 (-(varCost H.u / 2))).le
      rw [h7] at h8
      rw [h6, ← mul_assoc]
      exact mul_le_of_le_one_left (hE1 _).le h8
    change |(∑ c ∈ S, Q.Pe ω₀ c (Q.Y.site S ω₀ (f i))) + ξ i| +
      varDev H.u * (1 + √(varDev H.u)) ≤ Q.Y.wt S ω₀ (f i)
    change 6 * varDev H.u ≤ Q.Y.wt S ω₀ (f i) at h5
    linarith
  · refine le_trans (site_posLog (by positivity) (by linarith) ?_) hN.eps
    have h1 := hnw.trans hN.top
    have h2 : 2 * Real.exp b ≤ Real.exp (10 * b) := site_absorb (by linarith)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left hcq ?_) hN.volume
    have : 0 ≤ volCost H.u := by
      unfold volCost
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Real.rpow_nonneg hu0.le _) _)
    linarith
  · intro D hD
    obtain ⟨e, he, h1, h2⟩ := hUD D hD
    rw [h2]
    refine site_gram b1.1 hT b4.2.1 b4.2.2.1 b2 b3
      (P := siteCols (s ∘ e) * Q.V ⟨listCut H.u, siteCols (s ∘ e)⟩ ω₀) (fun x a => ?_) hdk
      (hE1 _).le fun v => ?_
    · exact site_cols s e _ x a
    · have h3 := (hL.lists _ (hemb e he) v).1
      have h4 : physTime Q.g H.h (Q.nd (r + 1)) = Q.τ r := hQ.times.2.2.2 r hr1 hr
      have h5 : nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H r ω₀) (Q.nd (r + 1)) ω₀ = d := by
        rw [site_leg hr1 hr]
        rfl
      rw [h4, h5, ← b6] at h3
      refine le_trans (le_of_eq ?_) h3
      rw [← Real.exp_natCast_mul]
      congr 2
      unfold site_loss
      push_cast
      ring
  · refine le_trans (mul_le_mul ?_ hcq hcq0 ?_) hN.column
    · have h1 : Real.posLog (‖coreB (site_rows d (augCols s Qc))‖ *
          √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) ≤ 4 * b := by
        refine site_posLog (by positivity) (by linarith) ?_
        have h2 : √(‖rdiag w‖ * ‖rdiag w⁻¹‖) ≤ Real.exp b := by
          refine (Real.sqrt_le_left (hE1 _).le).2 ?_
          rw [sq]
          exact mul_le_mul (hnw.trans hN.top) hnw' (norm_nonneg _) (hE1 _).le
        have h3 : 1 + (n' : ℝ) * Real.exp b ≤ 2 * Real.exp (2 * b) := by
          have h4 := mul_le_mul_of_nonneg_right hn'b (hE1 b).le
          have h5 : 1 ≤ Real.exp (2 * b) := Real.one_le_exp (by linarith)
          rw [← Real.exp_add, ← two_mul] at h4
          linarith
        calc _ ≤ 2 * Real.exp (2 * b) * Real.exp b :=
              mul_le_mul (n3.trans h3) h2 (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * Real.exp (3 * b) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ _ := site_absorb (by linarith)
      linarith
    · linarith
  · rw [augment_core]
    exact hbud

end Anchor

end AndersonEdge

end

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.TwoGauss Anderson2D.Stage AndersonEdge.Lower AndersonEdge.Chart
open AndersonEdge.Annular

namespace AndersonEdge

/-! ### The collars of the squares -/

section Collar

variable {l : ℕ}

/-- A step by an integer moves at most by its absolute value. -/
private lemma site_step [NeZero l] (w : ZMod l) (e : ℤ) :
    cyclicDist w (w + (e : ZMod l)) ≤ e.natAbs := by
  unfold cyclicDist
  rcases Int.natAbs_eq e with h | h
  · have e1 : w + (e : ZMod l) - w = (e.natAbs : ZMod l) := by
      rw [add_sub_cancel_left]
      conv_lhs => rw [h]
      rw [Int.cast_natCast]
    refine (min_le_right _ _).trans ?_
    rw [e1, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · have e1 : w - (w + (e : ZMod l)) = (e.natAbs : ZMod l) := by
      rw [sub_add_cancel_left]
      conv_lhs => rw [h]
      rw [Int.cast_neg, neg_neg, Int.cast_natCast]
    refine (min_le_left _ _).trans ?_
    rw [e1, ZMod.val_natCast]
    exact Nat.mod_le _ _

/-- The outer neighbours of a square lie within its half side plus one of the center. -/
private lemma site_out_dist [NeZero l] (c : Site l) (m : ℕ) (e : Bd m) :
    torusDist c (sqOut c m e) ≤ m / 2 + 1 := by
  have h2 := e.2.isLt
  unfold torusDist sqOut
  simp only
  split_ifs
  all_goals
    refine max_le ((site_step _ _).trans ?_) ((site_step _ _).trans ?_) <;> omega

/-- Two positions in a square or next to it have the same residue only if they are equal. -/
private lemma site_axis {m : ℕ} (hm : m + 1 ≤ l) (a : ZMod l) {i p : ℤ} (hi : 0 ≤ i ∧ i < m)
    (hp : -1 ≤ p ∧ p ≤ m) (h : a + ((i - (m / 2 : ℕ) : ℤ) : ZMod l) =
      a + ((p - (m / 2 : ℕ) : ℤ) : ZMod l)) : i = p := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ l).1 (add_left_cancel h)
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
  omega

/-- The outer neighbours of a square shorter than the torus do not lie in it. -/
private lemma site_out_ne {m : ℕ} (hm : m + 1 ≤ l) (c : Site l) (v : Sq m) (e : Bd m) :
    sqPt c m v ≠ sqOut c m e := by
  intro h
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  unfold sqPt sqOut at h
  simp only at h
  split_ifs at h <;> rw [Prod.ext_iff] at h <;> simp only at h
  · have := site_axis hm c.1 (by omega) (by omega) h.1; omega
  · have := site_axis hm c.1 (by omega) (by omega) h.1; omega
  · have := site_axis hm c.2 (by omega) (by omega) h.2; omega
  · have := site_axis hm c.2 (by omega) (by omega) h.2; omega

end Collar

/-! ### The row of the transfer -/

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- What the transfer reads at every point of the event, §41 [sec:witness]: the estimates through
the left limit, a tested part `S` with a failure at the column `y`, the choice of §36 [sec:centers],
the small rank (31.11) [eq:R11], the operator test of §41.2 [inw:35.2], the annular event of Lemma
20 [lem:annular], the decay of the restored resolvent and the size of the remote diagonal. -/
structure Site_At (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (r : ℕ) (B p κ : ℝ)
    (𝒞 : SiteFam) (N : ℕ) [NeZero N] (Ca : ℝ) (S : Finset (TileIndex kt kt)) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The estimates through the left limit. -/
  left : Q.LeftRec K H r ω
  /-- The part is tested. -/
  tested : Q.Tested K H r S ω
  /-- The failure at the column `y`. -/
  fail : failAt (site_data Q K H r ω) (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S)
    (K.θ * levelSlope H.u r) (Q.τ r) (-(2 * Real.log H.h)) y
  /-- The labels and the weights. -/
  good : Q.Good H κ 𝒞 S ω
  /-- The number of tiles. -/
  card : (S.card : ℝ) ≤ H.u
  /-- The charge. -/
  charge : ∑ a ∈ S, Q.B ω a ≤ H.u ^ (1.004 : ℝ)
  /-- The unmarked tiles. -/
  few : ((∑ a ∈ S, Q.Rs ω a).rank : ℝ) ≤ H.u * scaleD H.u ^ (-(120018 / 100000) : ℝ)
  /-- The operator test. -/
  ext : ω ∈ extTests Q B H r
  /-- The annular event. -/
  charts : ChartsGood N Ca H.u H.M H.d Finset.univ (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω)
  /-- The decay of the restored resolvent. -/
  decay : ∀ x z, ‖gB (site_data Q K H r ω) (tilePt (Q.R 1 ω) S) x z‖ ≤ Real.exp (2 * Q.τ r) *
    Real.exp (-(Real.exp (-(9 * Q.τ r / 8)) * (H.h * torusDist x z)))
  /-- The moved diagonal of the remote tiles. -/
  diag : ∀ x, |∑ c ∈ Q.out K H ω (r - 1) \ S, Q.Pe ω c x| ≤ 2 * H.u ^ p

/-- The sizes for the lists of a late failure on charts of `N` sites on a side, §41.1 [inw:35.1],
with the constants `C₁`, `cl` of the annular lists. -/
structure Site_List (C₁ cl B : ℝ) (H : HostPar) (l N : ℕ) (t R b : ℝ) : Prop where
  /-- The chart fits into the torus. -/
  side : N ≤ l
  /-- The scaled side from below. -/
  low : 160 * ((listCut H.u : ℝ) + 3) ≤ annH H.u H.M * N
  /-- The scaled side from above. -/
  high : annH H.u H.M * N ≤ 320 * ((listCut H.u : ℝ) + 3)
  /-- The mesh of the chart. -/
  mesh : annH H.u H.M ≤ 1 / 200
  /-- The size against the cost. -/
  power : H.u ≤ Real.exp b
  /-- The length of the lists. -/
  length : 50 * (listCut H.u : ℝ) + 115 ≤ H.u
  /-- The source against the annuli. -/
  source : C₁ * H.u * (320 * ((listCut H.u : ℝ) + 3)) * Real.exp (60 * ((listCut H.u : ℝ) + 2)) ≤
    Real.exp (R / 10)
  /-- The density of the labels. -/
  dense : 5 * (H.u ^ 10)⁻¹ * R ≤ cl
  /-- The squares fit into the torus. -/
  squares : 32 * sqNum B H.u H.h t + 1 + 1 ≤ l
  /-- The parameter of the squares is positive. -/
  mass : 0 < lateM H.u H.h t
  /-- The squares with their collars are short against the separation of the labels. -/
  collar : H.h < Real.exp (-sizeCut H.u) →
    2 * (H.h * sqRad B H.u H.h t) < Real.exp (-listCost H.u) / 16

/-- The distance of a site to itself. -/
private lemma site_self {l : ℕ} (x : Site l) : torusDist x x = 0 := by simp [torusDist, cyclicDist]

/-- The squares of different labels do not meet the collars, in the fine case, §36.1 [inw:30.1]. -/
private lemma site_collar {κ B t : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs} {H : HostPar}
    {S : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs} (hG : Q.Good H κ 𝒞 S ω)
    (hl : 32 * sqNum B H.u H.h t + 1 + 1 ≤ l) (hh : H.h < Real.exp (-sizeCut H.u))
    (hc : 2 * (H.h * sqRad B H.u H.h t) < Real.exp (-listCost H.u) / 16) (i j : Fin (Q.Y.num S))
    (v : Sq (32 * sqNum B H.u H.h t + 1)) (e : Bd (32 * sqNum B H.u H.h t + 1)) :
    sqPt (Q.Y.site S ω i) (32 * sqNum B H.u H.h t + 1) v ≠
      sqOut (Q.Y.site S ω j) (32 * sqNum B H.u H.h t + 1) e := by
  intro h
  by_cases hij : i = j
  · subst hij
    exact site_out_ne hl _ v e h
  · have hh0 : 0 < H.h := Real.exp_pos _
    have h1 := (hG.sep hh i j hij).1
    have h2 := (sqPt_inj (show 32 * sqNum B H.u H.h t + 1 ≤ l by omega) (Q.Y.site S ω i)).2 v
    have h3 := site_out_dist (Q.Y.site S ω j) (32 * sqNum B H.u H.h t + 1) e
    rw [← h] at h3
    have h4 := site_tri hh0.le (Q.Y.site S ω i)
      (sqPt (Q.Y.site S ω i) (32 * sqNum B H.u H.h t + 1) v) (Q.Y.site S ω j)
    rw [site_symm (sqPt _ _ _) (Q.Y.site S ω j)] at h4
    have h5 : (32 * sqNum B H.u H.h t + 1) / 2 + 1 ≤ sqRad B H.u H.h t := by
      unfold sqNum sqRad
      rw [ite_eq_left hh, ite_eq_left hh]
      omega
    have h6 : H.h * torusDist (Q.Y.site S ω i)
        (sqPt (Q.Y.site S ω i) (32 * sqNum B H.u H.h t + 1) v) ≤ H.h * sqRad B H.u H.h t :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h2.trans (by omega)) hh0.le
    have h7 : H.h * torusDist (Q.Y.site S ω j)
        (sqPt (Q.Y.site S ω i) (32 * sqNum B H.u H.h t + 1) v) ≤ H.h * sqRad B H.u H.h t :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h3.trans h5) hh0.le
    linarith

set_option maxHeartbeats 1000000 in
-- the data of the anchor and the two events are assembled in one context
/-- **The transfer on the sections of one event**, §41 [sec:witness]: if every point of `E` has the
estimates `Site_At` for the forcing at `y` and the sections have the border of §39 [sec:determinant]
for `y`, then `E` has the row `SiteRow` at `k = dm(k_*)` and `α = σ(1 + √σ)`. -/
private theorem site_row {Ca : ℝ} (hCa : 0 < Ca) : ∃ C C₁ cl : ℝ, 0 < C ∧ 0 < C₁ ∧ 0 < cl ∧
    ∀ cs : ℝ, 0 < cs → ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ {l kt n : ℕ} [NeZero l] [NeZero kt]
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {κ A₀ a ε N0 AF D B p J η κr c ε' g R b : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs}
    {K : StageConst} {H : HostPar} {r N : ℕ} [NeZero N] {S : Finset (TileIndex kt kt)} {y : Site l}
    {E : Set (GridSpace (Site l) n Ωs)} {Z : Sections (GridSpace (Site l) n Ωs)}, u₀ ≤ H.u →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → HostParams cs J η H.u H.T H.M H.d l → 1 ≤ H.T → 1 ≤ r →
    r ≤ lastLevel → 0 ≤ κ → 0 ≤ K.CL → (lateRule κr 𝒞).fam H l ⊆ K.rule.fam H l →
    Site_Num κ p C B H l (Q.τ r) R b → Site_List C₁ cl B H l N (Q.τ r) R b →
    Site_Late κ c K.CL ε' H r (Q.dm (listCut H.u)) (Q.τ r) R b → 1 ≤ Q.dm (listCut H.u) →
    Q.dm (listCut H.u) ≤ listCut H.u →
    Real.exp (K.bl H.u Q.τ r (Q.t H (r + 1))) ≤ Real.exp b →
    1000 * R ≤ K.θ * levelSlope H.u r * Q.τ r → |g| ≤ H.u ^ c →
    (∀ ω ∈ E, Site_At Q K H r B p κ 𝒞 N Ca S y ω) → SecBorder Q B H r S y E Z →
    SiteRow Q K H g r S E Z (Q.dm (listCut H.u)) ε' (varDev H.u * (1 + √(varDev H.u))) R := by
  classical
  obtain ⟨C, hC, HM⟩ := site_member
  obtain ⟨C₁, cl, hC₁, hcl, HL⟩ := site_list hCa
  refine ⟨C, C₁, cl, hC, hC₁, hcl, fun cs hcs => ?_⟩
  obtain ⟨u₀, hu₀, HL⟩ := HL cs hcs
  refine ⟨u₀, hu₀, ?_⟩
  intro l kt nn _ _ Ωs _ κ A₀ a ε N0 AF D B p J η κr c ε' g R b 𝒞 Q K H r N _ S y E Z hu hQ hH hT1
    hr1 hr hκ hCL hrule hN hLi hLa hdk hdk' hbl hθ hg hE hB ω₀ hω₀
  have hu1 : 1 ≤ H.u := hN.size
  have hu0 : 0 < H.u := by linarith
  have hh : 0 < H.h := Real.exp_pos _
  have hE1 : ∀ q : ℝ, 0 < Real.exp q := Real.exp_pos
  have hb := hN.cost
  have hbR := hN.rate
  have htR := hN.time
  set t := Q.τ r with htdef
  obtain ⟨f, ξ, hf1, hf2, hf3, hf4, hf5⟩ := hB ω₀ hω₀
  have hA := hE ω₀ hω₀
  set s : Fin (Z.num ω₀) → Site l := fun j => Q.Y.site S ω₀ (f j) with hs
  have hinj : Function.Injective s := fun i j h => f.injective (hA.good.inj h)
  -- the omitted label
  obtain ⟨z₀, hz₀, hz₀'⟩ : ∃ z₀ : Site l, (∀ j, s j ≠ z₀) ∧
      ∀ j, j ∉ Set.range f → Q.Y.site S ω₀ j = z₀ := by
    by_cases h : ∃ j, j ∉ Set.range f
    · obtain ⟨j, hj⟩ := h
      refine ⟨Q.Y.site S ω₀ j, fun i hi => hj ⟨i, hA.good.inj hi⟩, fun i hi => ?_⟩
      by_contra hne
      have hij : i ≠ j := fun h => hne (by rw [h])
      have h1 : (Finset.univ.map f).card + ({i, j} : Finset (Fin (Q.Y.num S))).card ≤
          (Finset.univ : Finset (Fin (Q.Y.num S))).card := by
        rw [← Finset.card_union_of_disjoint]
        · exact Finset.card_le_card (Finset.subset_univ _)
        · rw [Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hx
          rcases Finset.mem_insert.1 hx' with h2 | h2
          · exact hi ⟨k, hk.trans h2⟩
          · exact hj ⟨k, hk.trans (Finset.mem_singleton.1 h2)⟩
      rw [Finset.card_map, Finset.card_pair hij] at h1
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    · push Not at h
      refine ⟨y, fun j hj => ?_, fun j hj => absurd (h j) hj⟩
      have h1 := (hf1 (f j)).1 ⟨j, rfl⟩
      rw [show Q.Y.site S ω₀ (f j) = y from hj, site_self] at h1
      omega
  -- the column at a point of the event
  have hlog4 : Real.log 4 ≤ b := by
    have h1 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hSne : ∀ {ω}, Q.Tested K H r S ω → S.Nonempty := fun h =>
    (partsIn_partition _ _).2.2.1 _ h.1
  have hcol : ∀ ω ∈ E, ∃ μ W ζ, FailCol (site_data Q K H r ω) (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S)
      (K.θ * levelSlope H.u r) (5 * b) H.h t y μ W ζ := by
    intro ω hω
    have hA' := hE ω hω
    obtain ⟨-, -, -, a4, a5, -⟩ := site_state hQ hu0 hr1 hr hA'.left.state
    have hsup : ∀ c x z, Q.R 1 ω c x z ≠ 0 → x ∈ Q.Fa c ∧ z ∈ Q.Fa c := fun c x z hne => by
      by_contra hc
      refine hne ?_
      have h1 : Q.Rs ω c x z = 0 := by
        by_contra h1; exact hc ((hQ.resid.supp ω c).1 x z h1)
      rw [AsmPath.R, Matrix.add_apply, h1, zero_add]
      by_cases hxz : x = z
      · subst hxz
        have h2 : Q.Pe ω c x = 0 := by
          by_contra h2
          have h3 := (hQ.resid.supp ω c).2.1 x (Or.inr h2)
          exact hc ⟨h3, h3⟩
        simp [h2]
      · exact diagonal_apply_ne _ hxz
    refine late_column a4 hh ?_ ?_ ?_ hlog4 (by linarith) (by linarith)
      (fun x z => (a5 x z).trans hbl) ?_ hA'.fail
    · rw [site_split]
      refine site_sym_add ⟨?_, fun x z => ?_⟩ (Finset.sum_induction _ (RealSym (l := l))
        (fun _ _ => site_sym_add) ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩
          fun c _ => (hQ.resid.real ω c).1)
      · exact isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
      · by_cases hxz : x = z
        · subst hxz; rw [diagonal_apply_eq]; exact Complex.ofReal_im _
        · rw [diagonal_apply_ne _ hxz]; rfl
    · obtain ⟨c, hc⟩ := hSne hA'.tested
      obtain ⟨x, hx⟩ := hQ.tiles.1 c
      exact ⟨x, Finset.mem_biUnion.2 ⟨c, hc, hx⟩⟩
    · intro x z hne
      rw [tilePt, Matrix.sum_apply] at hne
      obtain ⟨c, hc, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨h2, h3⟩ := hsup c x z h1
      exact ⟨Finset.mem_biUnion.2 ⟨c, hc, h2⟩, Finset.mem_biUnion.2 ⟨c, hc, h3⟩⟩
    · refine (site_part_sum hQ.resid ω S).2.trans (le_trans (add_le_add ?_ ?_) hLa.mass)
      · exact mul_le_mul_of_nonneg_right hA'.card (Real.rpow_nonneg hu0.le _)
      · exact mul_le_mul_of_nonneg_left hA'.charge (Real.rpow_nonneg hu0.le _)
  -- a list of varied sites at every point of the event with the labels of the anchor
  have hlist : ∀ ω ∈ E, Q.Y.site S ω = Q.Y.site S ω₀ → ∀ {μ W ζ},
      FailCol (site_data Q K H r ω) (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S)
        (K.θ * levelSlope H.u r) (5 * b) H.h t y μ W ζ →
      ∃ e : Fin (listCut H.u) ↪ Fin (Z.num ω₀), e ∈ site_emb Q K H r ω₀ s ∧
        ∀ i, Real.exp (-(R / 10)) ≤ ‖W (s (e i))‖ := by
    intro ω hω hsite μ W ζ hW
    have hA' := hE ω hω
    obtain ⟨y', hy1, hy2⟩ := HL (κr := κr) (z₀ := z₀) hu hQ hH hT1 hr1 hr hA'.left.state
      hA'.tested hA'.good.dense hLi.side hLi.low hLi.high hA'.charts hLi.mesh hbl hb hbR htR
      hLi.power hLi.length hLi.source hLi.dense hW
    have hyinj : Function.Injective y' := by
      obtain ⟨y'', h1, h2, -⟩ := hy1
      have h3 := eq_of_heq (Sigma.mk.inj h1).2
      intro i j hij
      refine h2 ?_
      have h4 := congrFun (congrFun h3 (y' i)) i
      have h5 := congrFun (congrFun h3 (y' i)) j
      simp only [siteCols, Matrix.of_apply, ite_true, hij] at h4 h5
      have h6 : y' j = y'' i := by
        by_contra hne
        rw [ite_eq_right hne] at h4
        exact one_ne_zero h4
      have h7 : y' j = y'' j := by
        by_contra hne
        rw [ite_eq_right hne] at h5
        exact one_ne_zero h5
      rw [← h6, ← h7]
    have hvar : ∀ i, ∃ k, s k = y' i := by
      intro i
      obtain ⟨⟨j, hj⟩, -, h2, -⟩ := hy2 i
      rw [hsite] at hj
      have h3 : j ∈ Set.range f := by
        refine (hf1 j).2 ?_
        rw [hj]
        by_contra hlt
        have h4 : H.h * torusDist (y' i) y ≤ H.h * sqRad B H.u H.h t :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast not_lt.1 hlt) hh.le
        linarith [hN.reach]
      obtain ⟨k, hk⟩ := h3
      exact ⟨k, by rw [hs]; simp only [hk, hj]⟩
    choose e he using hvar
    have heinj : Function.Injective e := fun i j h => hyinj (by rw [← he i, ← he j, h])
    have hse : s ∘ (⟨e, heinj⟩ : Fin (listCut H.u) ↪ Fin (Z.num ω₀)) = y' := funext he
    refine ⟨⟨e, heinj⟩, ?_, fun i => ?_⟩
    · unfold site_emb
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hse]
      refine ⟨hrule hy1, ?_⟩
      have hkpos : 0 < listCut H.u := by omega
      obtain ⟨-, -, -, -, x, hx, hx'⟩ := hy2 ⟨0, hkpos⟩
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
      refine ⟨c, ?_, x, hxc, y' ⟨0, hkpos⟩, ⟨0, hkpos⟩, ?_, ?_⟩
      · rw [AsmPath.left, ite_eq_left hr]
        exact partsIn_subset hA.tested.1 hc
      · simp [siteCols]
      · exact_mod_cast hx'
    · change _ ≤ ‖W (s (e i))‖
      rw [he i]
      exact (hy2 i).2.1
  -- the matrix of the unmarked tiles and the appended columns
  obtain ⟨Dm, hDm⟩ : ∃ Dm : Matrix (Site l) (Site l) ℝ, cmat Dm = ∑ c ∈ S, Q.Rs ω₀ c := by
    refine ⟨(∑ c ∈ S, Q.Rs ω₀ c).map Complex.re, ?_⟩
    ext x z
    change (((∑ c ∈ S, Q.Rs ω₀ c) x z).re : ℂ) = _
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im, Matrix.sum_apply, Complex.im_sum]
    exact (Finset.sum_eq_zero fun c _ => (hQ.resid.real ω₀ c).1.2 x z).symm
  obtain ⟨r₀, Qc, hr₀, hQc, hQc'⟩ := site_added Dm y z₀
  have hr₀1 : (r₀ : ℝ) ≤ H.u * scaleD H.u ^ (-(120018 / 100000) : ℝ) + 2 := by
    have h1 := hA.few
    rw [← hDm] at h1
    have h2 : (r₀ : ℝ) ≤ (cmat Dm).rank + 2 := by exact_mod_cast hr₀
    linarith
  have hr₀b : (r₀ : ℝ) ≤ Real.exp b := by
    have h1 := hLa.added
    have h2 : (Q.dm (listCut H.u) : ℝ) ≤ listCut H.u := by exact_mod_cast hdk'
    have h3 := site_listCut hu1
    have h4 := hLi.power
    have h5 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    linarith
  have hn'b : (Z.num ω₀ : ℝ) ≤ Real.exp b := by
    have h1 : Z.num ω₀ ≤ Q.Y.num S := by simpa using Fintype.card_le_of_embedding f
    exact ((Nat.cast_le.2 h1).trans hA.good.count).trans (Real.exp_le_exp.2 hLa.count)
  have hdkn : Q.dm (listCut H.u) ≤ Z.num ω₀ := by
    obtain ⟨μ, W, ζ, hW⟩ := hcol ω₀ hω₀
    obtain ⟨e, -⟩ := hlist ω₀ hω₀ rfl hW
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    omega
  have hmass := site_part_sum hQ.resid ω₀ S
  have hPd1 : ∀ z, |∑ c ∈ S, Q.Pe ω₀ c z| ≤ Real.exp b := fun z => by
    refine (Finset.single_le_sum (f := fun x => |∑ c ∈ S, Q.Pe ω₀ c x|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ z)).trans (hmass.1.trans ?_)
    refine le_trans ?_ hLa.mass
    have h1 : 0 ≤ H.u * H.u ^ κ := by positivity
    have h2 := mul_le_mul_of_nonneg_left hA.charge (Real.rpow_nonneg hu0.le (0.025 : ℝ))
    linarith
  have hDm1 : ∑ x, ∑ z, ‖cmat Dm x z‖ ≤ Real.exp b := by
    rw [hDm]
    refine (site_blocks_sum hQ.resid ω₀ S).trans (le_trans ?_ hLa.mass)
    have h1 := mul_le_mul_of_nonneg_right hA.card (Real.rpow_nonneg hu0.le κ)
    have h2 : 0 ≤ H.u ^ (0.025 : ℝ) * H.u ^ (1.004 : ℝ) := by positivity
    linarith
  refine ⟨r₀, _, ((augCols s Qc).map Complex.ofReal)ᵀ * (site_data Q K H r ω₀).G *
    (augCols s Qc).map Complex.ofReal, site_rows (site_data Q K H r ω₀) (augCols s Qc),
    site_sets Q K H r ω₀ s, site_frame Q K H r ω₀ s,
    fun j => (∑ c ∈ S, Q.Pe ω₀ c (s j)) + ξ j, varDev H.u, site_loss K.CL H.u t r, f,
    augment_core _ s Qc, fun hbud => ?_, fun ω hω => ?_⟩
  · rw [augment_core] at hbud
    exact site_det hQ hu1 hr1 hr hA.left hA.good f hf4 hQc hr₀1 hdk hdkn hr₀b hg hCL hκ hb hbl hLa
      hbud
  · have hpair := hf5 ω hω
    have hA' := hE ω hω.1
    obtain ⟨μ, W, ζ, hW⟩ := hcol ω hω.1
    obtain ⟨e, he, he'⟩ := hlist ω hω.1 hpair.site hW
    refine HM (κ := κ) (p := p) (B := B) (b := b) hQ hr1 hr hN hA.left.state hA'.left.state
      hA.tested hA'.tested hbl ?_ hA'.decay hpair hA.ext hA'.ext hLi.mass hLi.squares hf3
      (fun h i j v e => site_collar hA.good hLi.squares h (hLi.collar h) (f i) (f j) v e) ?_
      (fun j => (hf1 (f j)).1 ⟨j, rfl⟩) hz₀ ?_ hPd1 hDm hDm1 hQc hQc' hn'b hr₀b hθ hW
      ⟨Finset.univ.map e, Finset.mem_image_of_mem _ he, fun i hi => ?_⟩
    · rintro ω' (rfl | rfl)
      · exact hA.diag
      · exact hA'.diag
    · intro j
      obtain ⟨c, hc, x, hx, h1⟩ := hA.good.mem j
      exact ⟨x, Finset.mem_biUnion.2 ⟨c, hc, hx⟩, h1⟩
    · intro z hz
      obtain ⟨j, hj⟩ := hA.good.supp z hz
      by_cases h : j ∈ Set.range f
      · obtain ⟨k, hk⟩ := h
        exact Or.inl ⟨k, by rw [hk, hj]⟩
      · exact Or.inr (hj.symm.trans (hz₀' j h))
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
      exact he' k

end AndersonEdge

end

noncomputable section

open AndersonEdge.Lower Filter

namespace AndersonEdge

/-! ### The powers of `u` -/

/-- The costs of (30.2) [eq:D3] against each other for large `u`: `log u ≤ J₀`, `2H₀ + G ≤ J₀`, and
`Gu ≤ U`. -/
private lemma site_powers (G : ℝ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → Real.log u ≤ varCost u ∧
    2 * sizeCut u + G ≤ varCost u ∧ 1 ≤ sizeCut u ∧ G * u ≤ precU u ∧ G ≤ u ∧
    2 * listCost u + G ≤ sizeCut u := by
  have hy : Tendsto listCost atTop atTop := tendsto_rpow_atTop (by unfold fineExp; norm_num)
  have h1 := (isLittleO_log_rpow_atTop (r := 6 * fineExp) (by unfold fineExp; norm_num)).bound
    one_pos
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / (2 * fineExp)) 10
    (by norm_num)).comp hy
  have hG : (0 : ℝ) < 1 / (|G| + 1) := by positivity
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 ((h1.and (h2.eventually (gt_mem_nhds hG))).and
    ((hy.eventually_ge_atTop (|G| + 3)).and (eventually_ge_atTop (|G| + 2))))
  refine ⟨max u₀ 2, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hu₀ u ((le_max_left _ _).trans hu)
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hG0 := abs_nonneg G
  have hG1 := le_abs_self G
  have hs : sizeCut u = listCost u ^ 2 := by
    unfold sizeCut listCost
    rw [← Real.rpow_mul_natCast hu0.le]; congr 1; push_cast; ring
  have hv : varCost u = listCost u ^ 3 := by
    unfold varCost listCost
    rw [← Real.rpow_mul_natCast hu0.le]; congr 1; push_cast; ring
  set y := listCost u with hyd
  have hy2 : (|G| + 3) * y ≤ y ^ 2 := by nlinarith
  have hy3 : (|G| + 3) * y ^ 2 ≤ y ^ 3 := by nlinarith [sq_nonneg y]
  refine ⟨?_, ?_, ?_, ?_, by linarith, ?_⟩
  · have h7 := h3
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at h7
    exact h7
  · rw [hs, hv]; nlinarith
  · rw [hs]; nlinarith
  · have h8 : y ^ (1 / (2 * fineExp)) = u := by
      rw [hyd]
      unfold listCost
      rw [← Real.rpow_mul hu0.le, mul_one_div_cancel (by unfold fineExp; norm_num), Real.rpow_one]
    simp only [Function.comp_apply] at h4
    rw [← hyd, h8, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _)
      (by positivity), one_mul] at h4
    unfold precU
    rw [← hyd]
    nlinarith
  · rw [hs]; nlinarith

/-- The cost at a late round: its parts are at most the cost, and so are `1`, `log u` and `J₀`. -/
private lemma site_cost {u θ : ℝ} (hu : 1 ≤ u) (hθ : 0 < θ) {s : ℕ} :
    1 ≤ lateCost u θ s ∧ Real.log u ≤ lateCost u θ s ∧ varCost u ≤ lateCost u θ s ∧
      0 ≤ lateDepth u θ (s - 1) ∧ 0 < lateScale u s ∧ varCost u ^ 2 ≤ lateScale u s ∧
        u ^ (13 / 100000 : ℝ) ≤ lateScale u s := by
  have hu0 : 0 < u := by linarith
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  have hD0 : 0 < scaleD u := by linarith
  have hls : ∀ s, 0 < lateScale u s := fun s => by unfold lateScale ordScale; positivity
  have hdep : 0 ≤ lateDepth u θ (s - 1) := by
    unfold lateDepth lateSlope
    split_ifs
    · exact (hls _).le
    · have := hls (s - 1)
      positivity
  have hsq' : varCost u ^ 2 ≤ lateScale u s ∧ u ^ (13 / 100000 : ℝ) ≤ lateScale u s := by
    have h1 : varCost u ^ 2 = u ^ (12 * fineExp) := by
      unfold varCost
      rw [← Real.rpow_mul_natCast hu0.le]; congr 1; push_cast; ring
    have h2 : u ^ (13 / 100000 : ℝ) ≤ ordScale u numOrd := by
      unfold ordScale scaleD
      rw [← Real.rpow_mul hu0.le]
      refine Real.rpow_le_rpow_of_exponent_le hu ?_
      have h3 : (0 : ℝ) ≤ ordRate * ((numOrd : ℝ) - 1) := by
        unfold ordRate numOrd; push_cast; norm_num
      linarith
    have h4 : u ^ (13 / 100000 : ℝ) ≤ lateScale u s := by
      unfold lateScale
      exact h2.trans (le_mul_of_one_le_right (le_trans (Real.rpow_nonneg hu0.le _) h2)
        (Real.one_le_rpow hD (by positivity)))
    rw [h1]
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hu (by unfold fineExp; norm_num)).trans h4, h4⟩
  have hsq := hsq'.1
  have hlog := Real.log_nonneg hu
  have h4 := Real.sqrt_nonneg (lateScale u s)
  have h5 : 0 ≤ lateScale u s / √u := div_nonneg (hls s).le (Real.sqrt_nonneg _)
  have h6 : 0 ≤ lateScale u s * √(listCut u / u) := mul_nonneg (hls s).le (Real.sqrt_nonneg _)
  have h7 : varCost u ≤ √(lateScale u s) := Real.le_sqrt_of_sq_le hsq
  unfold lateCost
  exact ⟨by linarith, by linarith, by linarith, hdep, hls s, hsq'⟩

/-- `1000R_s = θa_st_s ≤ t_s/4` for `θ ≤ 1/4`. -/
private lemma site_rate {u θ : ℝ} (hu : 1 ≤ u) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (s : ℕ) :
    1000 * testRate u θ s = θ * lateSlope u s * lateScale u s ∧
      1000 * testRate u θ s ≤ lateScale u s / 4 := by
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  have h1 : lateSlope u s ≤ 1 := by
    unfold lateSlope
    exact Real.rpow_le_one_of_one_le_of_nonpos hD (by
      have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      linarith)
  have h2 : 0 < lateSlope u s := by unfold lateSlope; positivity
  have h3 := (site_cost hu hθ (s := s)).2.2.2.2.1
  have e : 1000 * testRate u θ s = θ * lateSlope u s * lateScale u s := by unfold testRate; ring
  refine ⟨e, ?_⟩
  rw [e, div_eq_mul_one_div, mul_comm (lateScale u s)]
  refine mul_le_mul_of_nonneg_right ?_ h3.le
  calc θ * lateSlope u s ≤ θ * 1 := mul_le_mul_of_nonneg_left h1 hθ.le
    _ ≤ _ := by linarith

/-- The entries before the change at a late level: `b_l ≤ 10G²·cost` for constants at most `G`,
(30.5) [eq:D6]. -/
private lemma site_entries {K : StageConst} {u G : ℝ} {τ : ℕ → ℝ} {s : ℕ} (hu : 1 ≤ u)
    (hθ : 0 < K.θ)
    (hθ' : K.θ ≤ 1 / 4) (hτ : RoundedTimes u τ) (hs : 1 ≤ s) (hG : 1 ≤ G) (h1 : |K.Cb| ≤ G)
    (h2 : |K.Cl (numOrd + s)| ≤ G) (h3 : |K.CD (numOrd + s)| ≤ G) :
    K.bl u τ (numOrd + s) (τ (numOrd + s)) ≤ 10 * G ^ 2 * lateCost u K.θ s := by
  have hu0 : 0 < u := by linarith
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := site_cost hu hθ (s := s)
  set L := lateCost u K.θ s with hL
  have hlog := Real.log_nonneg hu
  have h4 := Real.sqrt_nonneg (lateScale u s)
  have h5 : 0 ≤ lateScale u s / √u := div_nonneg c5.le (Real.sqrt_nonneg _)
  have h6 : 0 ≤ lateScale u s * √(listCut u / u) := mul_nonneg c5.le (Real.sqrt_nonneg _)
  have hLd : L = 1 + lateDepth u K.θ (s - 1) + Real.log u + √(lateScale u s) + lateScale u s / √u +
    lateScale u s * √(listCut u / u) := by rw [hL]; rfl
  -- the logarithm of the entries after the previous level
  have hb : |K.b u τ (numOrd + s)| ≤ G * (2 + L) := by
    obtain ⟨j, hj⟩ : ∃ j, numOrd + s = j + 2 := ⟨numOrd + s - 2, by unfold numOrd; omega⟩
    have hj1 : j + 1 = numOrd + (s - 1) := by omega
    have hτ' := hτ (j + 1)
    have h7 : K.θ * levelSlope u (j + 1) * τ (j + 1) ≤ lateDepth u K.θ (s - 1) + 1 ∧
        0 ≤ K.θ * levelSlope u (j + 1) * τ (j + 1) := by
      by_cases hs1 : s - 1 = 0
      · have h8 : j + 1 ≤ numOrd := by omega
        have h9 : levelScale u (j + 1) = lateScale u 0 := by
          unfold levelScale
          rw [ite_eq_left h8, show j + 1 = numOrd by omega]
          unfold lateScale
          simp
        have h10 := (site_cost hu hθ (s := 0)).2.2.2.2.1
        rw [h9] at hτ'
        unfold levelSlope lateDepth
        rw [ite_eq_left h8, ite_eq_left hs1, mul_one]
        have h11 : 0 ≤ τ (j + 1) := by linarith
        exact ⟨by nlinarith, by positivity⟩
      · have h8 : ¬ j + 1 ≤ numOrd := by omega
        have h9 : j + 1 - numOrd = s - 1 := by omega
        have h10 := (site_cost hu hθ (s := s - 1)).2.2.2.2.1
        have h12 : levelScale u (j + 1) = lateScale u (s - 1) := by
          unfold levelScale; rw [ite_eq_right h8, h9]
        rw [h12] at hτ'
        unfold levelSlope lateDepth
        rw [ite_eq_right h8, ite_eq_right hs1, h9]
        have h13 : 0 < lateSlope u (s - 1) := by unfold lateSlope; positivity
        have h14 : lateSlope u (s - 1) ≤ 1 := by
          unfold lateSlope
          exact Real.rpow_le_one_of_one_le_of_nonpos hD (by
            have : (0 : ℝ) ≤ (s - 1 : ℕ) := Nat.cast_nonneg _
            linarith)
        have h11 : 0 ≤ τ (j + 1) := by linarith
        have h16 : 0 ≤ K.θ * lateSlope u (s - 1) := by positivity
        have h15 : K.θ * lateSlope u (s - 1) ≤ 1 := by
          have := mul_le_mul hθ' h14 h13.le (by norm_num)
          linarith
        have h17 := mul_le_mul_of_nonneg_left hτ'.2 h16
        exact ⟨by linarith, by positivity⟩
    rw [hj]
    change |K.Cb * (1 + K.θ * levelSlope u (j + 1) * τ (j + 1))| ≤ _
    rw [abs_mul]
    refine mul_le_mul h1 ?_ (abs_nonneg _) (by linarith)
    rw [abs_of_nonneg (by linarith [h7.2])]
    linarith [h7.1]
  have hτs := hτ (numOrd + s)
  have h12 : levelScale u (numOrd + s) = lateScale u s := by
    unfold levelScale; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [h12] at hτs
  have h13 : √(1 + τ (numOrd + s)) ≤ L + 2 := by
    refine (Real.sqrt_le_sqrt (show 1 + τ (numOrd + s) ≤ (√(lateScale u s) + 2) ^ 2 by
      nlinarith [Real.sq_sqrt c5.le])).trans ?_
    rw [Real.sqrt_sq (by linarith)]
    linarith
  have h14 : 0 ≤ (1 + τ (numOrd + s)) / √u ∧ (1 + τ (numOrd + s)) / √u ≤ L + 2 := by
    have h15 : 1 ≤ √u := Real.one_le_sqrt.2 hu
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    calc (1 + τ (numOrd + s)) / √u ≤ (lateScale u s + 2) / √u :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = lateScale u s / √u + 2 / √u := add_div _ _ _
      _ ≤ lateScale u s / √u + 2 := by
          have : 2 / √u ≤ 2 := div_le_self (by norm_num) h15
          linarith
      _ ≤ _ := by linarith
  have hb' := (abs_le.1 hb).2
  have h16 : K.Cl (numOrd + s) * (1 + K.b u τ (numOrd + s)) ≤ G * (1 + G * (2 + L)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul h2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by linarith)
    rw [abs_one]
    linarith
  have h17 : K.CD (numOrd + s) * ((1 + τ (numOrd + s)) / √u) ≤ G * (L + 2) :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) h14.1).trans
      (mul_le_mul_of_nonneg_left h14.2 (by linarith))
  unfold StageConst.bl
  have hGL : 1 ≤ G * L := by nlinarith
  have hG2 : G ≤ G ^ 2 := by nlinarith
  have hG2L : G * L ≤ G ^ 2 * L := by nlinarith
  have hL2 : L ≤ G ^ 2 * L := by nlinarith
  have hG3 : G ^ 2 ≤ G ^ 2 * L := by nlinarith [sq_nonneg G]
  nlinarith

end AndersonEdge

end

noncomputable section

open AndersonEdge.Lower Filter Anderson2D Anderson2D.Flow

namespace AndersonEdge

/-! ### The sizes at a late level -/

/-- The rows of §40 [sec:det] at a late level from the rows of §41 [sec:witness], for the constants
at most `G` and the cost `b = 10G²·cost`. -/
private lemma site_late_ok {G ε ε₁ κ c θ t : ℝ} {K : StageConst} {H : HostPar} {s k : ℕ}
    (hu : 2 ≤ H.u)
    (hθ : 0 < θ) (hs : s ≤ numLate) (hG : 1 ≤ G) (hκ : 0 ≤ κ) (hκG : κ ≤ G) (hc : max c 0 ≤ G)
    (hCL : 0 ≤ K.CL) (hCL' : K.CL * ((lastLevel : ℝ) + 2) ≤ G) (h1 : Real.log H.u ≤ varCost H.u)
    (h2 : 2 * sizeCut H.u + 4 ≤ varCost H.u) (h3 : 1 ≤ sizeCut H.u) (hε' : ε₁ ≤ ε)
    (hW : WitnessRows H.u θ ε₁ (20000 * G ^ 3) k s) (ht : lateScale H.u s ≤ t)
    (ht' : t ≤ lateScale H.u s + 1) :
    Site_Late κ c K.CL ε H (numOrd + s) k t (testRate H.u θ s) (10 * G ^ 2 * lateCost H.u θ s) := by
  have hu1 : 1 ≤ H.u := by linarith
  have hu0 : 0 < H.u := by linarith
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := site_cost hu1 hθ (s := s)
  have hD0 : 0 < scaleD H.u := Real.rpow_pos_of_pos hu0 _
  have hR0 : 0 ≤ testRate H.u θ s := by unfold testRate lateSlope; positivity
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG
  have hG23 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG (by norm_num)
  have hGG : G ≤ G ^ 2 := le_self_pow₀ hG two_ne_zero
  have hlog := Real.log_nonneg hu1
  have hJ : 4 ≤ varCost H.u := by linarith
  set L := lateCost H.u θ s with hL
  set J := varCost H.u with hJd
  set R := testRate H.u θ s with hRd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hGL : G * L ≤ G ^ 2 * L := mul_le_mul_of_nonneg_right hGG (by linarith)
  have hL2 : L ≤ G ^ 2 * L := le_mul_of_one_le_left (by linarith) hG2
  have hG2L : G ^ 2 * L ≤ G ^ 3 * L := mul_le_mul_of_nonneg_right hG23 (by linarith)
  have hG3L : G ^ 3 * L ≤ G ^ 3 * (J * L) := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by linarith) (by linarith)) (by positivity)
  have hR1 : ε₁ * R ≤ ε * R := mul_le_mul_of_nonneg_right hε' hR0
  have hkR : ε₁ * (k * R) ≤ ε * k * R := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hε' (by positivity)
  have hb0 : 0 ≤ 10 * G ^ 2 * L := by positivity
  have hpow : ∀ q : ℝ, q ≤ 10 * G → H.u ^ q ≤ Real.exp (10 * G ^ 2 * L) := fun q hq => by
    rw [Real.rpow_def_of_pos hu0]
    refine Real.exp_le_exp.2 ?_
    have h4 : Real.log H.u * q ≤ Real.log H.u * (10 * G) := mul_le_mul_of_nonneg_left hq hlog
    have h5 : Real.log H.u * (10 * G) ≤ L * (10 * G) := mul_le_mul_of_nonneg_right c2 (by linarith)
    linarith
  -- the logarithm per power
  have hq : site_q κ c H.u ≤ 8 * G * J := by
    unfold site_q
    have h4 : κ * (sizeCut H.u + Real.log H.u) ≤ G * (2 * J) :=
      mul_le_mul hκG (by linarith) (by linarith) (by linarith)
    have h5 : (max c 0 + 11 / 10) * Real.log H.u ≤ (G + 11 / 10) * J :=
      mul_le_mul (by linarith) h1 hlog (by linarith)
    have h6 : J ≤ G * J := le_mul_of_one_le_left (by linarith) hG
    linarith
  have hq0 : 0 ≤ site_q κ c H.u := by
    unfold site_q
    have := le_max_right c 0
    positivity
  have hloss : site_loss K.CL H.u t (numOrd + s) ≤ 2 * G * L := by
    have hLd : L = 1 + lateDepth H.u θ (s - 1) + Real.log H.u + √(lateScale H.u s) +
      lateScale H.u s / √H.u + lateScale H.u s * √(listCut H.u / H.u) := by rw [hL]; rfl
    have ht0 : 0 ≤ t := c5.le.trans ht
    have h4 : √t ≤ √(lateScale H.u s) + 1 := by
      refine (Real.sqrt_le_sqrt (show t ≤ (√(lateScale H.u s) + 1) ^ 2 by
        nlinarith [Real.sq_sqrt c5.le, Real.sqrt_nonneg (lateScale H.u s)])).trans ?_
      rw [Real.sqrt_sq (by positivity)]
    have h5 : t / √H.u ≤ lateScale H.u s / √H.u + 1 := by
      have h6 : 1 ≤ √H.u := Real.one_le_sqrt.2 hu1
      calc t / √H.u ≤ (lateScale H.u s + 1) / √H.u := div_le_div_of_nonneg_right ht' (by linarith)
        _ = lateScale H.u s / √H.u + 1 / √H.u := add_div _ _ _
        _ ≤ _ := by
            have : 1 / √H.u ≤ 1 := div_le_self (by norm_num) h6
            linarith
    have h7 : t * listCut H.u / H.u ≤ lateScale H.u s * √(listCut H.u / H.u) + 1 := by
      have h8 : (listCut H.u : ℝ) / H.u ≤ 1 := (div_le_one hu0).2 (site_listCut hu1)
      have h9 : (0 : ℝ) ≤ (listCut H.u : ℝ) / H.u := by positivity
      have h10 : (listCut H.u : ℝ) / H.u ≤ √(listCut H.u / H.u) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]; exact mul_le_of_le_one_left h9 h8
      calc t * listCut H.u / H.u = t * (listCut H.u / H.u) := by ring
        _ ≤ (lateScale H.u s + 1) * (listCut H.u / H.u) := mul_le_mul_of_nonneg_right ht' h9
        _ = lateScale H.u s * (listCut H.u / H.u) + listCut H.u / H.u := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h10 c5.le) h8
    have h11 : ((numOrd + s : ℕ) : ℝ) + 3 / 2 ≤ (lastLevel : ℝ) + 2 := by
      have h12 : ((numOrd + s : ℕ) : ℝ) ≤ lastLevel := by
        unfold lastLevel; exact_mod_cast Nat.add_le_add_left hs _
      linarith
    have h13 : K.CL * (((numOrd + s : ℕ) : ℝ) + 3 / 2) ≤ G :=
      (mul_le_mul_of_nonneg_left h11 hCL).trans hCL'
    have h14 : 1 + Real.log H.u + √t + t / √H.u + t * listCut H.u / H.u ≤ 4 * L := by linarith
    have h15 : 0 ≤ 1 + Real.log H.u + √t + t / √H.u + t * listCut H.u / H.u := by positivity
    unfold site_loss
    have h16 := mul_le_mul h13 h14 h15 (by linarith)
    linarith
  have hcost := hW.cost
  rw [← hL, ← hRd, ← hJd] at hcost
  refine
    { eps := ?_, count := ?_, lists := ?_, volume := ?_, column := ?_, added := hW.added,
      top := hpow _ (by linarith), floor := by linarith, dev := ?_, mass := ?_ }
  · have h4 : 0 ≤ G ^ 3 * (J * L) := by positivity
    linarith
  · have h4 : κ * (sizeCut H.u + Real.log H.u) ≤ G * (2 * L) :=
      mul_le_mul hκG (by linarith) (by linarith) (by linarith)
    linarith
  · refine le_trans ?_ (hW.lists.trans hkR)
    have h4 : κ ≤ 20000 * G ^ 3 := by linarith
    have h5 : (0 : ℝ) ≤ listCut H.u * (sizeCut H.u + Real.log H.u) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc _ = κ * (listCut H.u * (sizeCut H.u + Real.log H.u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 h5
  · refine le_trans ?_ (hW.volume.trans hkR)
    have h4 : 0 ≤ volCost H.u := by unfold volCost scaleD; positivity
    calc (volCost H.u + 1) * site_q κ c H.u ≤ (volCost H.u + 1) * (8 * G * J) :=
          mul_le_mul_of_nonneg_left hq (by linarith)
      _ = 8 * G * (J * (1 + volCost H.u) * 1) := by ring
      _ ≤ 8 * G * (J * (1 + volCost H.u) * (sizeCut H.u + Real.log H.u)) := by
          have : 0 ≤ J * (1 + volCost H.u) := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) this)
            (by linarith)
      _ ≤ _ := by
          rw [← hJd]
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          have : 0 ≤ sizeCut H.u + Real.log H.u := by linarith
          positivity
  · refine le_trans ?_ (hcost.trans hR1)
    have h4 : 6 * (10 * G ^ 2 * L) + site_loss K.CL H.u t (numOrd + s) ≤ 62 * (G ^ 2 * L) := by
      linarith
    calc _ ≤ 62 * (G ^ 2 * L) * (8 * G * J) := mul_le_mul h4 hq hq0 (by positivity)
      _ = 496 * G ^ 3 * (J * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · have h4 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ J / 2 by linarith)
    have h5 : 2 ≤ J / 2 := by linarith
    have h6 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h7 : Real.exp 2 ≤ Real.exp (J / 2) := Real.exp_le_exp.2 h5
    have h8 : (6 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith [Real.exp_one_gt_d9]
    linarith
  · have h4 : H.u * H.u ^ κ ≤ H.u ^ (κ + 2) := by
      rw [← Real.rpow_one_add' hu0.le (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h5 : H.u ^ (0.025 : ℝ) * H.u ^ (1.004 : ℝ) ≤ H.u ^ (κ + 2) := by
      rw [← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h6 : 2 * H.u ^ (κ + 2) ≤ H.u ^ (κ + 3) := by
      rw [show κ + 3 = (κ + 2) + 1 by ring, Real.rpow_add_one hu0.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hu0.le _)
    linarith [hpow (κ + 3) (by linarith)]

/-- The sizes of the squares and of the remote part at a late level, for a rate and a cost with
`2000b ≤ R`, `1000R ≤ t/4` and `u^q ≤ e^b` for `q ≤ 10G`. -/
private lemma site_num_ok {G κ p C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B) (hκG : κ ≤ G) (hpG : p ≤ G)
    (hG : 1 ≤ G) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ {H : HostPar} {l : ℕ} {t R b : ℝ}, u₀ ≤ H.u →
    RestartScale l H.u H.h (4 - H.d) → Real.log l ≤ 14 * H.u → H.T ≤ H.u → t ≤ H.u → 10 ≤ b →
    2000 * b ≤ R → 1000 * R ≤ t / 4 → (∀ q : ℝ, q ≤ 10 * G → H.u ^ q ≤ Real.exp b) →
    Site_Num κ p C B H l t R b ∧ 32 * sqNum B H.u H.h t + 1 + 1 ≤ l ∧ 0 < lateM H.u H.h t ∧
      (H.h < Real.exp (-sizeCut H.u) →
        2 * (H.h * sqRad B H.u H.h t) < Real.exp (-listCost H.u) / 16) := by
  obtain ⟨u₁, h₁, H₁⟩ := site_powers 5000
  obtain ⟨u₂, -, H₂⟩ := square_size (B := B) (by linarith)
  refine ⟨max (max u₁ u₂) (10 * C), le_max_of_le_left (le_max_of_le_left h₁), ?_⟩
  intro H l t R b hu hS hl hTu htu hb hbR hRt hpow
  have hu₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu₂ := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu₃ := (le_max_right _ _).trans hu
  have hu2 : 2 ≤ H.u := h₁.trans hu₁
  have hu0 : 0 < H.u := by linarith
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := H₁ H.u hu₁
  have ht : 80000000 ≤ t := by linarith
  have hbt : b ≤ t := by linarith
  have hh := hS.mesh
  have hh0 : 0 < H.h := hh.1
  obtain ⟨q1, q2⟩ := H₂ H.u H.h t hu₂ hh.1 hh.2 (by linarith)
  have hE1 : ∀ q : ℝ, 0 < Real.exp q := Real.exp_pos
  have hlogh : Real.log (1 / H.h) ≤ 8 * H.u - 1 := by linarith [hS.log_le]
  have hub : H.u ≤ Real.exp b := by simpa using hpow 1 (by linarith)
  have hut : H.u ≤ Real.exp t := hub.trans (Real.exp_le_exp.2 hbt)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 32 * sqNum B H.u H.h t + 1 := ⟨_, rfl⟩
  have hm1 : (1 : ℝ) ≤ m := by
    rw [hm]
    exact_mod_cast Nat.le_add_left 1 _
  rw [← hm] at q2
  -- the number of sites of a square
  have hm2 : (m : ℝ) ^ 2 ≤ Real.exp (17 * H.u) := by
    have h1 : (m : ℝ) ^ 2 * (H.h ^ 2 / H.u) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ (hE1 (-t))
      rw [one_mul, mul_assoc]; exact q2
    have h2 : (1 / H.h) ≤ Real.exp (8 * H.u - 1) := by
      rw [← Real.exp_log (one_div_pos.2 hh.1)]
      exact Real.exp_le_exp.2 hlogh
    have h3 : (m : ℝ) ^ 2 ≤ H.u * (1 / H.h) ^ 2 := by
      have h4 : 0 < H.h ^ 2 / H.u := div_pos (pow_pos hh.1 2) hu0
      rw [← le_div_iff₀ h4] at h1
      refine h1.trans (le_of_eq ?_)
      field_simp
    refine h3.trans ?_
    have h5 : (1 / H.h) ^ 2 ≤ Real.exp (16 * H.u) := by
      refine (pow_le_pow_left₀ (by positivity) h2 2).trans ?_
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    calc H.u * (1 / H.h) ^ 2 ≤ Real.exp H.u * Real.exp (16 * H.u) :=
          mul_le_mul (by linarith [Real.add_one_le_exp H.u]) h5 (by positivity) (hE1 _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hlogm : Real.log m ≤ 9 * H.u := by
    have h1 : 2 * Real.log m ≤ 17 * H.u := by
      rw [show 2 * Real.log m = Real.log ((m : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
      exact (Real.log_le_iff_le_exp (by positivity)).2 hm2
    linarith
  have hκb : H.u ^ κ ≤ Real.exp b := hpow κ (by linarith)
  have h2b : H.u ^ 2 ≤ Real.exp b := by simpa using hpow 2 (by linarith)
  have hvar : varDev H.u * Real.exp (2 * sizeCut H.u) ≤ 1 / 3 := by
    unfold varDev
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 (show _ ≤ (-2 : ℝ) by linarith)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (hE1 _) (by norm_num)]
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hvar0 : 0 < varDev H.u := hE1 _
  refine ⟨
    { size := by linarith
      cost := hb
      rate := hbR
      time := by linarith
      dev := ?_
      mult := by linarith
      far := ?_
      reach := q1
      mass := by rw [← hm]; exact q2
      flux := ?_
      log := ?_
      remote := ?_ }, ?_, ?_, fun hf => ?_⟩
  · have h1 : varDev H.u * 1 ≤ varDev H.u * Real.exp (2 * sizeCut H.u) :=
      mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) hvar0.le
    linarith
  · have h1 : Real.exp b ≤ Real.exp (3 * t) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith)
    have h3 : 40 * Real.exp (3 * t) ≤ Real.exp (10 * t) := site_absorb (by linarith)
    linarith
  · rw [← hm]
    have h1 : 5000 * H.u ≤ precU H.u := p4
    calc (4 * (m : ℝ)) ^ 2 * Real.exp (-precU H.u)
        ≤ 16 * Real.exp (17 * H.u) * Real.exp (-(5000 * H.u)) := by
          rw [mul_pow]
          exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (hE1 _).le
            (by positivity)
      _ = 16 * Real.exp (-(4983 * H.u)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := site_absorb (by linarith)
  · rw [← hm]
    have h1 : C * (1 + Real.log m) ≤ C * (10 * H.u) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    have h2 : C * (10 * H.u) ≤ H.u ^ 2 := by nlinarith
    linarith
  · have hl0 : (l : ℝ) ^ 2 ≤ Real.exp (28 * H.u) := by
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · rw [h0]; simp [(hE1 _).le]
      · have h1 : (l : ℝ) ≤ Real.exp (14 * H.u) :=
          (Real.log_le_iff_le_exp (by exact_mod_cast h0)).1 hl
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans (le_of_eq ?_)
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h1 : (l : ℝ) ^ 2 * (2 * H.u ^ p) + Real.exp (12 * H.T) * H.u ^ κ ≤
        3 * Real.exp (28 * H.u + b) := by
      have h2 := mul_le_mul hl0 (hpow p (by linarith)) (Real.rpow_nonneg hu0.le _) (hE1 _).le
      have h3 := mul_le_mul (Real.exp_le_exp.2 (show 12 * H.T ≤ 28 * H.u by linarith)) hκb
        (Real.rpow_nonneg hu0.le _) (hE1 _).le
      rw [Real.exp_add]
      linarith
    have h4 : 28 * H.u + 6 * b + 3 * t + 2 ≤ Real.exp (71 * t / 8) / 2 := by
      have h5 : Real.exp (2 * t) ≤ Real.exp (71 * t / 8) := Real.exp_le_exp.2 (by linarith)
      have h6 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; congr 1; ring
      have h7 := Real.add_one_le_exp t
      have h8 : 1000 * Real.exp t ≤ Real.exp t * Real.exp t :=
        mul_le_mul_of_nonneg_right (by linarith) (hE1 _).le
      linarith
    calc _ ≤ 3 * Real.exp (28 * H.u + b) *
          (Real.exp (5 * b) * (Real.exp (2 * t) * Real.exp (-(Real.exp (71 * t / 8) / 2)))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 3 * Real.exp (28 * H.u + 6 * b + 2 * t - Real.exp (71 * t / 8) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := site_absorb (by linarith)
  · have h1 := hS.side
    have h2 : H.h * ((32 * sqNum B H.u H.h t + 1 + 1 : ℕ) : ℝ) ≤ H.h * l := by
      refine le_trans ?_ h1
      by_cases hf : H.h < Real.exp (-sizeCut H.u)
      · have h3 : 32 * sqNum B H.u H.h t + 1 + 1 ≤ 2 * sqRad B H.u H.h t := by
          unfold sqNum sqRad
          rw [ite_eq_left hf, ite_eq_left hf]
          omega
        have h4 : H.h * ((32 * sqNum B H.u H.h t + 1 + 1 : ℕ) : ℝ) ≤
            H.h * ((2 * sqRad B H.u H.h t : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hh.1.le
        push_cast at h4 ⊢
        linarith
      · have h3 : sqNum B H.u H.h t = 0 := by unfold sqNum; rw [ite_eq_right hf]
        rw [h3]
        push_cast
        linarith [hh.2]
    exact_mod_cast le_of_mul_le_mul_left h2 hh.1
  · have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_pos hu0 (mul_pos (pow_pos hh.1 2) (by linarith))
  · have h1 : Real.exp (-t) ≤ 1 / 2 := by
      refine (Real.exp_le_exp.2 (show -t ≤ -1 by linarith)).trans ?_
      linarith [Real.exp_neg_one_lt_d9]
    have hU1 : 1 ≤ precU H.u := by linarith
    have hU0 : 0 < precU H.u := by linarith
    have hy0 : 0 ≤ listCost H.u := Real.rpow_nonneg hu0.le _
    have h2 : H.h * √(lateM H.u H.h t) ≤ 2 * H.u := by
      have h3 : H.h * √(lateM H.u H.h t) = √(H.h ^ 2 * lateM H.u H.h t) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.1.le]
      rw [h3]
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have h4 : H.h ^ 2 * lateM H.u H.h t = H.u / (1 - Real.exp (-t)) := by
        unfold lateM
        have : H.h ≠ 0 := hh.1.ne'
        have : (1 - Real.exp (-t)) ≠ 0 := by linarith
        field_simp
      rw [h4, div_le_iff₀ (by linarith)]
      have : H.u ≤ H.u ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      nlinarith
    have h5 : precU H.u ^ (-(24 * B)) ≤ (precU H.u)⁻¹ * Real.exp (-listCost H.u) := by
      have h6 : Real.exp (-listCost H.u) = precU H.u ^ (-(1 / 10) : ℝ) := by
        unfold precU
        rw [← Real.exp_mul]; congr 1; ring
      rw [h6, ← Real.rpow_neg_one, ← Real.rpow_add hU0]
      exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
    have h7 : H.h * locN B H.u H.h t ≤ 2 / 5000 * Real.exp (-listCost H.u) := by
      calc H.h * locN B H.u H.h t
          ≤ H.h * (√(lateM H.u H.h t) * precU H.u ^ (-(24 * B))) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hh.1.le
        _ = H.h * √(lateM H.u H.h t) * precU H.u ^ (-(24 * B)) := by ring
        _ ≤ 2 * H.u * ((precU H.u)⁻¹ * Real.exp (-listCost H.u)) :=
            mul_le_mul h2 h5 (by positivity) (by linarith)
        _ = 2 * (H.u / precU H.u) * Real.exp (-listCost H.u) := by ring
        _ ≤ 2 * (1 / 5000) * Real.exp (-listCost H.u) := by
            have : H.u / precU H.u ≤ 1 / 5000 := by
              rw [div_le_div_iff₀ hU0 (by norm_num)]; linarith
            gcongr
        _ = _ := by ring
    have h8 : H.h ≤ 1 / 5000 * Real.exp (-listCost H.u) := by
      refine hf.le.trans ?_
      have h9 : 5000 * Real.exp (-sizeCut H.u) ≤ Real.exp (-listCost H.u) :=
        site_absorb (by linarith)
      linarith
    have h10 : (sqRad B H.u H.h t : ℝ) = 16 * locN B H.u H.h t + 2 := by
      unfold sqRad; rw [ite_eq_left hf]; push_cast; ring
    rw [h10]
    have h11 := hE1 (-listCost H.u)
    linarith

/-- The sizes of the charts of the late lists, §41.1 [inw:35.1]: there is a side in the range of the
annular lists, and the source and the density are in range. -/
theorem site_list_ok {C₁ cl cs : ℝ} (hC₁ : 0 < C₁) (hcl : 0 < cl) (hcs : 0 < cs) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ {H : HostPar} {l : ℕ} {J η : ℝ}, u₀ ≤ H.u →
    HostParams cs J η H.u H.T H.M H.d l → η ≤ 1 / 80000 → H.u / 2 ≤ H.M * H.d → 0 < l →
    ∃ N : ℕ, 0 < N ∧ N ≤ l ∧ 160 * ((listCut H.u : ℝ) + 3) ≤ annH H.u H.M * N ∧
      annH H.u H.M * N ≤ 320 * ((listCut H.u : ℝ) + 3) ∧ annH H.u H.M ≤ 1 / 200 ∧
      50 * (listCut H.u : ℝ) + 115 ≤ H.u ∧ (∀ R : ℝ, R ≤ H.u → 5 * (H.u ^ 10)⁻¹ * R ≤ cl) ∧
      ∀ C R : ℝ, 3 ≤ C → C * Real.log H.u + 60 * ((listCut H.u : ℝ) + 3) ≤ R / 10 →
        C₁ * H.u * (320 * ((listCut H.u : ℝ) + 3)) *
          Real.exp (60 * ((listCut H.u : ℝ) + 2)) ≤ Real.exp (R / 10) := by
  have hD : Tendsto (fun u : ℝ => scaleD u ^ (-(5 / 100) : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ (-(5 / 1000000) : ℝ)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with u hu
    unfold scaleD
    rw [← Real.rpow_mul hu]; norm_num
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 100 by norm_num)))
  refine ⟨max (max u₁ 230) (max (max (5 / cl) (1280 * C₁)) (max (2560 / cs ^ 2) (1 / cs))),
    le_max_of_le_left (le_max_of_le_right (by norm_num)), ?_⟩
  intro H l J η hu hH hη hhalf hl
  have k1 := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have k2 := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have k3 := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hu))
  have k4 := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hu))
  have k5 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have k6 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have hu0 : 0 < H.u := by linarith
  have hM0 : 0 < H.M := by linarith [hH.mass_gt]
  have hk : (listCut H.u : ℝ) ≤ H.u / 100 := by
    unfold listCut
    have h0 : 0 ≤ scaleD H.u := Real.rpow_nonneg hu0.le _
    refine (Nat.floor_le (mul_nonneg hu0.le (Real.rpow_nonneg h0 _))).trans ?_
    exact (mul_le_mul_of_nonneg_left (hu₁ H.u k1).le hu0.le).trans (le_of_eq (by ring))
  have hk0 : (0 : ℝ) ≤ listCut H.u := Nat.cast_nonneg _
  have hw0 : 0 < annH H.u H.M := Real.sqrt_pos.2 (div_pos hu0 hM0)
  have hw : annH H.u H.M ≤ 1 / 200 := by
    unfold annH
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hM0]
    have h1 : H.M * H.d ≤ H.M * (1 / 80000) :=
      mul_le_mul_of_nonneg_left (hH.gap_le.trans hη) hM0.le
    linarith
  set w := annH H.u H.M with hwd
  have hT : H.T = cs * H.u := hH.time
  have hT1 : 1 ≤ H.T := by
    rw [hT]; rw [div_le_iff₀ hcs] at k6; linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈160 * ((listCut H.u : ℝ) + 3) / w⌉₊ := ⟨_, rfl⟩
  have hN1 : 160 * ((listCut H.u : ℝ) + 3) ≤ w * N := by
    have := Nat.le_ceil (160 * ((listCut H.u : ℝ) + 3) / w)
    rw [← hN, div_le_iff₀ hw0] at this
    linarith
  have hN2 : w * N ≤ 320 * ((listCut H.u : ℝ) + 3) := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 160 * ((listCut H.u : ℝ) + 3) / w by positivity)).le
    rw [← hN] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hw0.le
    rw [mul_add, mul_div_cancel₀ _ hw0.ne'] at h2
    linarith
  have hside : 320 * ((listCut H.u : ℝ) + 3) ≤ w * l := by
    have h1 := (abs_le.1 hH.side).1
    have h2 : 0 < w * l := mul_pos hw0 (by exact_mod_cast hl)
    have h3 : Real.exp (5 * H.T - 1) ≤ w * l := by
      rw [← Real.exp_log h2]
      refine Real.exp_le_exp.2 ?_
      change -η ≤ Real.log (w * l) - 5 * H.T at h1
      linarith
    have h4 : Real.exp H.T ≤ Real.exp (5 * H.T - 1) := Real.exp_le_exp.2 (by linarith)
    have h5 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ H.T by linarith)
    have h6 : 2560 * H.u ≤ H.T ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at k5
      have h7 : H.T ^ 2 = H.u * cs ^ 2 * H.u := by rw [hT]; ring
      rw [h7]
      exact mul_le_mul_of_nonneg_right k5 hu0.le
    linarith
  refine ⟨N, ?_, ?_, hN1, hN2, hw, by linarith, fun R hR => ?_, fun C R hC hR => ?_⟩
  · rw [hN]; exact Nat.ceil_pos.2 (by positivity)
  · exact_mod_cast le_of_mul_le_mul_left (hN2.trans hside) hw0
  · have h1 : 5 ≤ cl * H.u := by rw [div_le_iff₀ hcl] at k3; linarith
    have h2 : 0 < (H.u ^ 10)⁻¹ := by positivity
    calc 5 * (H.u ^ 10)⁻¹ * R ≤ 5 * (H.u ^ 10)⁻¹ * H.u :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 5 * (H.u ^ 9)⁻¹ := by field_simp
      _ ≤ 5 * (H.u)⁻¹ := by
          have : H.u ≤ H.u ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
          gcongr
      _ ≤ cl := by rw [← div_eq_mul_inv, div_le_iff₀ hu0]; exact h1
  · have h1 : C₁ * H.u * (320 * ((listCut H.u : ℝ) + 3)) ≤ Real.exp (C * Real.log H.u) := by
      have h2 : H.u ^ 3 ≤ Real.exp (C * Real.log H.u) := by
        rw [mul_comm, ← Real.rpow_def_of_pos hu0]
        have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ H.u by linarith) hC
        exact_mod_cast this
      refine le_trans ?_ h2
      have h3 : 320 * ((listCut H.u : ℝ) + 3) ≤ 1280 * H.u := by linarith
      calc _ ≤ C₁ * H.u * (1280 * H.u) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1280 * C₁ * H.u ^ 2 := by ring
        _ ≤ H.u * H.u ^ 2 := mul_le_mul_of_nonneg_right k4 (by positivity)
        _ = _ := by ring
    calc _ ≤ Real.exp (C * Real.log H.u) * Real.exp (60 * ((listCut H.u : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (C * Real.log H.u + 60 * ((listCut H.u : ℝ) + 2)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end AndersonEdge

end

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return AndersonEdge.Lower AndersonEdge.Chart

namespace AndersonEdge

/-! ### The nodes of the late levels -/

section Host

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {κ A₀ a ε N0 AF D : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs}
  {K : StageConst} {H : HostPar}

/-- The nodes and the times of the late levels on a path, (31.3) [eq:R3]. -/
theorem site_nodes (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) :
    gridTime Q.g Q.n₀ = -(2 * Real.log H.h) ∧ physTime Q.g H.h Q.n₀ = 0 ∧ Q.n₀ ≤ n ∧
      ∀ r, 1 ≤ r → r ≤ lastLevel → Q.n₀ ≤ Q.nd (r + 1) ∧ Q.nd 1 ≤ Q.nd (r + 1) ∧
        Q.nd (r + 1) ≤ n ∧ physTime Q.g H.h (Q.nd (r + 1)) = Q.τ r ∧ Q.τ r ≤ H.T := by
  obtain ⟨Ng, x, hg⟩ := hQ.grid
  have h0 := hg.start.2
  have hm := site_mono hQ
  refine ⟨by unfold physTime at h0; linarith, h0, hg.start.1, fun r hr hr' => ?_⟩
  have h1 : Q.nd (r + 1) ≤ n := (hm (by omega : r + 1 ≤ lastLevel + 1)).trans hQ.nodes.2.2.1.le
  have h2 : physTime Q.g H.h (Q.nd (r + 1)) = Q.τ r := hQ.times.2.2.2 r hr hr'
  refine ⟨hQ.nodes.1.le.trans (hm (Nat.zero_le _)), hm (by omega), h1, h2, ?_⟩
  have h3 := hg.last
  rw [← h2, ← h3]
  unfold physTime
  linarith [Anderson2D.RLists.gridTime_mono Q.g h1]

/-- The logarithm of the side of the torus is at most `14u`. -/
theorem site_side (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hT : H.T ≤ H.u) :
    Real.log l ≤ 14 * H.u := by
  obtain ⟨Ng, x, hg⟩ := hQ.grid
  have h1 := hg.scale.base
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have h2 := (Real.log_le_iff_le_exp (mul_pos h1.mesh.1 hl0)).2 hg.scale.side.2
  rw [Real.log_mul h1.mesh.1.ne' hl0.ne'] at h2
  have h3 := h1.log_le
  rw [one_div, Real.log_inv] at h3
  linarith

end Host

/-! ### One late level -/

/-- **The transfer at one late level of a path**, §41 [sec:witness]: for constants of the path at
most `G₀` and `u` large, the rate is at least `R₀`, `kR_s ≥ u^{3/2}` and `k ≥ k₀`, and every event
on which `S` is tested and fails at `y`, with the static bounds of the charts and the
border of §39 [sec:determinant] for `y`, has the row `SiteRow`. -/
theorem site_level {Ca B : ℝ} (hCa : 0 < Ca) (hB : 1 ≤ B) {κ : ℝ} (hκ : 0 < κ)
    (c R₀ G₀ : ℝ) (k₀ : ℕ) {θ ε cs J cV : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (hε : 0 < ε)
    (hcs : 0 < cs) (hcs' : cs ≤ 1) (hJ : 1 ≤ J) (hJcs : J * cs ≤ 1) (hcV : 0 < cV) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ {l kt n N : ℕ} [NeZero l] [NeZero kt] [NeZero N]
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {A₀ a ε' N0 AF D : ℝ} {𝒞 : SiteFam}
    {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}, u₀ ≤ H.u → K.θ = θ → K.cV = cV →
    0 ≤ K.CL → K.CL * ((lastLevel : ℝ) + 2) ≤ G₀ → |K.Cb| ≤ G₀ →
    (∀ m ≤ lastLevel, |K.Cl m| ≤ G₀ ∧ |K.CD m| ≤ G₀) →
    (lateRule (2 * κ + 1) 𝒞).fam H l ⊆ K.rule.fam H l →
    HostParams cs J (1 / 80000) H.u H.T H.M H.d l → Q.Ok K H A₀ κ 𝒞 a ε' N0 AF D → N ≤ l →
    160 * ((listCut H.u : ℝ) + 3) ≤ annH H.u H.M * N →
    annH H.u H.M * N ≤ 320 * ((listCut H.u : ℝ) + 3) → ∀ s, 1 ≤ s → s ≤ numLate →
    R₀ ≤ testRate H.u K.θ s ∧ H.u ^ (3 / 2 : ℝ) ≤ Q.dm (listCut H.u) * testRate H.u K.θ s ∧
    k₀ ≤ Q.dm (listCut H.u) ∧ Q.dm (listCut H.u) ≤ listCut H.u ∧
    ∀ (S : Finset (TileIndex kt kt)) (y : Site l) (E : Set (GridSpace (Site l) n Ωs))
      (Z : Sections (GridSpace (Site l) n Ωs)),
      (∀ ω ∈ E, Q.LeftRec K H (numOrd + s) ω ∧ Q.Tested K H (numOrd + s) S ω ∧
        failAt (site_data Q K H (numOrd + s) ω) (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S)
          (K.θ * levelSlope H.u (numOrd + s)) (Q.τ (numOrd + s)) (-(2 * Real.log H.h)) y ∧
        ((S.card : ℝ) ≤ H.u ∧ ∑ a ∈ S, Q.B ω a ≤ H.u ^ (1.004 : ℝ) ∧ Q.Good H κ 𝒞 S ω ∧
          lostCharge (schedLevels H.u Q.τ) Q.ds (Q.B ω) numOrd S ≤
            H.u * scaleD H.u ^ (-(12 / 10) : ℝ)) ∧ ω ∈ extTests Q B H (numOrd + s) ∧
        ChartsGood N Ca H.u H.M H.d Finset.univ
          (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (numOrd + s + 1)) ω) ∧
        PotForm (H.u ^ (3 : ℝ) * H.h ^ 2)
          (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (numOrd + s + 1)) ω)) →
      SecBorder Q B H (numOrd + s) S y E Z → ∀ g : ℝ, |g| ≤ H.u ^ c →
        SiteRow Q K H g (numOrd + s) S E Z (Q.dm (listCut H.u)) ε
          (varDev H.u * (1 + √(varDev H.u))) (testRate H.u K.θ s) := by
  obtain ⟨C₀, C₁, cl, hC₀, hC₁, hcl, HR⟩ := site_row hCa
  obtain ⟨u₁, -, HR⟩ := HR cs hcs
  obtain ⟨p, u₂, hp, -, HD⟩ := site_diag κ hκ
  obtain ⟨u₃, -, HK⟩ := site_decay κ 3 hκ
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + κ + p + |G₀| + |R₀| + max c 0 := ⟨_, rfl⟩
  have hc0 := le_max_right c 0
  have hG1 : 1 ≤ G := by linarith [abs_nonneg G₀, abs_nonneg R₀]
  have hGκ : κ ≤ G := by linarith [abs_nonneg G₀, abs_nonneg R₀]
  have hGp : p ≤ G := by linarith [abs_nonneg G₀, abs_nonneg R₀]
  have hG₀ : G₀ ≤ G := by linarith [abs_nonneg R₀, le_abs_self G₀]
  have hGR : R₀ ≤ G := by linarith [abs_nonneg G₀, le_abs_self R₀]
  have hGc : max c 0 ≤ G := by linarith [abs_nonneg G₀, abs_nonneg R₀]
  obtain ⟨u₄, -, HP⟩ := site_powers 4
  obtain ⟨u₅, -, HN⟩ := site_num_ok (κ := κ) (p := p) hC₀ hB hGκ hGp hG1
  obtain ⟨u₆, -, HL⟩ := site_list_ok hC₁ hcl hcs
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = min ε 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε₁ := by rw [hε₁]; exact lt_min hε one_pos
  have hεε : ε₁ ≤ ε := by rw [hε₁]; exact min_le_left _ _
  have hε1 : ε₁ ≤ 1 := by rw [hε₁]; exact min_le_right _ _
  obtain ⟨u₇, HW⟩ := witnessRows_eventually (θ := θ) (ε := ε₁) (C := 20000 * G ^ 3) (c := cV)
    hθ hθ' hε0 hcV
  obtain ⟨u₈, HV⟩ := volumeRows_eventually (c := cs) (J := J) (η := 1 / 80000) hcs hJ
    (by linarith [Real.pi_gt_three, mul_comm J cs]) (by norm_num) (by norm_num)
  refine ⟨max (max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) (max u₇ u₈)))
    (max (max 2 ((k₀ : ℝ) ^ 2)) (1 / cs)), (le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_right _ _)), ?_⟩
  intro l kt n N _ _ _ Ωs _ A₀ a ε' N0 AF D 𝒞 Q K H hu hKθ hKcV hCL hCL' hCb hKl hrule hH hQ hNl hN1
    hN2 s hs hs'
  subst hKθ
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨⟨v1, v2⟩, v3, v4⟩, ⟨v5, v6⟩, v7, v8⟩, ⟨v9, v10⟩, v11⟩ := hu
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hT : H.T = cs * H.u := hH.time
  have hT1 : 1 ≤ H.T := by rw [hT]; rw [div_le_iff₀ hcs] at v11; linarith
  have hTu : H.T ≤ H.u := by rw [hT]; exact mul_le_of_le_one_left hu0.le hcs'
  have hr1 : 1 ≤ numOrd + s := by omega
  have hr : numOrd + s ≤ lastLevel := by unfold lastLevel; omega
  obtain ⟨Ng, x, hg⟩ := id hQ.grid
  have hS := hg.scale.base
  obtain ⟨-, -, -, n4⟩ := site_nodes hQ
  obtain ⟨-, -, -, m4, m5⟩ := n4 (numOrd + s) hr1 hr
  obtain ⟨p1, p2, p3, -, -, -⟩ := HP H.u v4
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := site_cost hu1 hθ (s := s)
  obtain ⟨-, r2⟩ := site_rate hu1 hθ hθ' s
  -- the time
  have hτ : lateScale H.u s ≤ Q.τ (numOrd + s) ∧ Q.τ (numOrd + s) ≤ lateScale H.u s + 1 := by
    have h1 := hQ.times.2.2.1 (numOrd + s)
    have h2 : levelScale H.u (numOrd + s) = lateScale H.u s := by
      unfold levelScale; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rwa [h2] at h1
  -- the dimension
  have hcut : 1 ≤ listCut H.u := by
    unfold listCut
    refine Nat.le_floor ?_
    have h1 : H.u * scaleD H.u ^ (-(5 / 100) : ℝ) = H.u ^ (1 - 5 / 1000000 : ℝ) := by
      unfold scaleD
      rw [← Real.rpow_mul hu0.le, ← Real.rpow_one_add' hu0.le (by norm_num)]; norm_num
    rw [h1, Nat.cast_one]
    exact Real.one_le_rpow hu1 (by norm_num)
  obtain ⟨hdk, hdk'⟩ := hQ.frames.2.2 (listCut H.u) hcut
  rw [hKcV] at hdk'
  have hW := HW H.u v7 s hs hs' _ hdk'
  set b := 10 * G ^ 2 * lateCost H.u K.θ s with hb
  set R := testRate H.u K.θ s with hRd
  have hR0 : 0 ≤ R := by
    have hD0 : 0 < scaleD H.u := Real.rpow_pos_of_pos hu0 _
    rw [hRd]; unfold testRate lateSlope; positivity
  have hGG : G ≤ G ^ 2 := le_self_pow₀ hG1 two_ne_zero
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG1
  have hb1 : 10 * G ^ 2 ≤ b := le_mul_of_one_le_right (by positivity) c1
  have hbR : 2000 * b ≤ R := by
    have h1 := hW.cost
    rw [← hRd] at h1
    have h2 : G ^ 2 * lateCost H.u K.θ s ≤ G ^ 3 * (varCost H.u * lateCost H.u K.θ s) :=
      mul_le_mul (pow_le_pow_right₀ hG1 (by norm_num))
        (le_mul_of_one_le_left (by linarith) (by linarith)) (by linarith) (by positivity)
    have h3 : ε₁ * R ≤ 1 * R := mul_le_mul_of_nonneg_right hε1 hR0
    linarith
  have hpow : ∀ q : ℝ, q ≤ 10 * G → H.u ^ q ≤ Real.exp b := fun q hq => by
    rw [Real.rpow_def_of_pos hu0]
    refine Real.exp_le_exp.2 ?_
    have h3 := Real.log_nonneg hu1
    have h4 : Real.log H.u * q ≤ Real.log H.u * (10 * G) := mul_le_mul_of_nonneg_left hq h3
    have h5 : Real.log H.u * (10 * G) ≤ lateCost H.u K.θ s * (10 * G ^ 2) :=
      mul_le_mul c2 (by linarith) (by positivity) (by linarith)
    linarith
  have hRu : R ≤ H.u := by linarith
  have hkk : k₀ ≤ Q.dm (listCut H.u) := by
    have h1 := hW.product
    have h2 : H.u ^ (3 / 2 : ℝ) = H.u ^ (1 / 2 : ℝ) * H.u := by
      rw [← Real.rpow_add_one hu0.ne']; norm_num
    have h3 : (k₀ : ℝ) ≤ H.u ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le v10
    have h4 : (k₀ : ℝ) * H.u ≤ Q.dm (listCut H.u) * H.u := by
      calc (k₀ : ℝ) * H.u ≤ H.u ^ (1 / 2 : ℝ) * H.u := mul_le_mul_of_nonneg_right h3 hu0.le
        _ ≤ Q.dm (listCut H.u) * R := by rw [← h2]; exact h1
        _ ≤ _ := mul_le_mul_of_nonneg_left hRu (Nat.cast_nonneg _)
    exact_mod_cast le_of_mul_le_mul_right h4 hu0
  refine ⟨by linarith, hW.product, hkk, hdk, fun S y E Z hE hZ g hg' => ?_⟩
  have hLate : Site_Late κ c K.CL ε H (numOrd + s) (Q.dm (listCut H.u)) (Q.τ (numOrd + s)) R b :=
    site_late_ok v9 hθ hs' hG1 hκ.le hGκ hGc hCL (hCL'.trans hG₀) p1 p2 p3 hεε hW hτ.1 hτ.2
  obtain ⟨hNum, hsq, hmass, hcol⟩ := HN v5 hS (site_side hQ hTu) hTu (m5.trans hTu)
    (by linarith) hbR (by linarith : 1000 * R ≤ Q.τ (numOrd + s) / 4) hpow
  obtain ⟨-, -, -, -, -, hmesh, hlen, hden, hsrc⟩ := HL v6 hH le_rfl
    (HV H.u H.T H.M H.d l v8 hH).half (Nat.pos_of_ne_zero (NeZero.ne l))
  have hList : Site_List C₁ cl B H l N (Q.τ (numOrd + s)) R b :=
    { side := hNl, low := hN1, high := hN2, mesh := hmesh
      power := by simpa using hpow 1 (by linarith)
      length := hlen
      source := hsrc _ R (by nlinarith [pow_le_pow_right₀ hG1 (show 2 ≤ 3 by norm_num)]) hW.annuli
      dense := hden R hRu, squares := hsq, mass := hmass, collar := hcol }
  have hdk1 : 1 ≤ Q.dm (listCut H.u) := by
    by_contra h0
    have h1 : Q.dm (listCut H.u) = 0 := by omega
    have h2 := hW.product
    rw [h1, Nat.cast_zero, zero_mul] at h2
    linarith [Real.rpow_pos_of_pos hu0 (3 / 2 : ℝ)]
  have hbl : Real.exp (K.bl H.u Q.τ (numOrd + s) (Q.t H (numOrd + s + 1))) ≤ Real.exp b := by
    rw [hQ.times.2.2.2 _ hr1 hr]
    obtain ⟨h1, h2⟩ := hKl _ hr
    exact Real.exp_le_exp.2 (site_entries hu1 hθ hθ' hQ.times.2.2.1 hs hG1 (hCb.trans hG₀)
      (h1.trans hG₀) (h2.trans hG₀))
  have hslope : 1000 * R ≤ K.θ * levelSlope H.u (numOrd + s) * Q.τ (numOrd + s) := by
    have h1 : levelSlope H.u (numOrd + s) = lateSlope H.u s := by
      unfold levelSlope; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [h1, hRd, (site_rate hu1 hθ hθ' s).1]
    refine mul_le_mul_of_nonneg_left hτ.1 (mul_nonneg hθ.le ?_)
    unfold lateSlope
    exact Real.rpow_nonneg (Real.rpow_nonneg hu0.le _) _
  have hbτ : 16 * b ≤ Q.τ (numOrd + s) := by linarith
  have hub : H.u ≤ Real.exp b := by simpa using hpow 1 (by linarith)
  refine HR (p := p) (N := N) (κr := 2 * κ + 1) v1 hQ hH hT1 hr1 hr hκ.le hCL hrule hNum hList hLate
    hdk1 hdk hbl hslope hg' (fun ω hω => ?_) hZ
  obtain ⟨e1, e2, e3, ⟨e4, e5, e6, e7⟩, e8, e9, e10⟩ := hE ω hω
  obtain ⟨-, -, -, a4, a5, -⟩ := site_state hQ hu0 hr1 hr e1.state
  have hcap : ∀ x z, ‖(site_data Q K H (numOrd + s) ω).G x z‖ +
      1 / (site_data Q K H (numOrd + s) ω).y x ≤ Real.exp (Q.τ (numOrd + s) / 16) := fun x z =>
    ((a5 x z).trans hbl).trans (Real.exp_le_exp.2 (by linarith))
  exact
    { left := e1, tested := e2, fail := e3, good := e6, card := e4, charge := e5
      few := AsmPath.rank_blocks hQ.resid hu1 hQ.charge.2.1 e7
      ext := e8
      charts := e9
      decay := by
        refine HK H K l kt n Ωs Q A₀ a ε' N0 AF D 𝒞 v3 hQ hS (numOrd + s) hr1 hr (c7.trans hτ.1) ?_
          ω S e1.state (partsIn_subset e2.1) e10 (fun x => ?_) fun x => ?_
        · have h1 := hS.log_le
          rw [one_div, Real.log_inv] at h1
          have h2 : 16 * Real.exp b ≤ Real.exp (Q.τ (numOrd + s) / 2) := site_absorb (by linarith)
          linarith
        · have h1 := a4.2.2.1 x
          have h2 : 1 / (site_data Q K H (numOrd + s) ω).y x ≤
              Real.exp (Q.τ (numOrd + s) / 16) := by
            linarith [hcap x x, norm_nonneg ((site_data Q K H (numOrd + s) ω).G x x)]
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1, ← one_div]
          exact h2
        · rw [a4.2.2.2.1 x]
          linarith [hcap x x, one_div_pos.2 (a4.2.2.1 x)]
      diag := fun x => HD H K l kt n Ωs Q A₀ a ε' N0 AF D 𝒞 v2 hQ hS ω _ x }

end AndersonEdge

end
