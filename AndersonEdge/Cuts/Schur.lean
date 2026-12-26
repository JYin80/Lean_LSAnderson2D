module

public import AndersonEdge.Cuts.Operator

/-!
# The Schur complement of a torus operator

The compression of the resolvent to a set `D` when a common shift is added on `D`,
§4.2 [ext:3.2], its action on data outside `D`, §4.4 [ext:3.4], and the interior trace bound
(4.4) [fmm:trace] for both signs of the hopping.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Schur complement of `K` on `D`, §4.2 [ext:3.2]. -/
def schurOn (K : Matrix n n ℂ) (D : Finset n) : Matrix D D ℂ :=
  compress K D - K.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) *
    (compress K Dᶜ)⁻¹ * K.submatrix (fun x : (Dᶜ : Finset n) => (x : n)) fun y : D => (y : n)

/-- The matrix `B₀` of §4.4 [ext:3.4] that carries data outside `D` to `D`. -/
def schurCol (K : Matrix n n ℂ) (D : Finset n) : Matrix D (Dᶜ : Finset n) ℂ :=
  -(K.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) * (compress K Dᶜ)⁻¹)

/-- The matrix `K + t` on `D`, §4.2 [ext:3.2]. -/
def addOn (K : Matrix n n ℂ) (D : Finset n) (t : ℝ) : Matrix n n ℂ :=
  K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0

/-! ### The block equations -/

/-- A block of a product splits into the sum over `D` and the sum over the complement. -/
private theorem schur_mul_split {α β : Type*} (A B : Matrix n n ℂ) (D : Finset n) (f : α → n)
    (g : β → n) :
    (A * B).submatrix f g =
      A.submatrix f (fun z : D => (z : n)) * B.submatrix (fun z : D => (z : n)) g +
        A.submatrix f (fun z : (Dᶜ : Finset n) => (z : n)) *
          B.submatrix (fun z : (Dᶜ : Finset n) => (z : n)) g := by
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [Finset.sum_coe_sort D fun z => A (f x) z * B z (g y),
    Finset.sum_coe_sort Dᶜ fun z => A (f x) z * B z (g y), Finset.sum_add_sum_compl]

/-- The shift on `D` changes the block of `K` on `D` only. -/
private theorem schur_addOn (K : Matrix n n ℂ) (D : Finset n) (t : ℝ) :
    compress (addOn K D t) D = compress K D + (t : ℂ) • (1 : Matrix D D ℂ) ∧
      (addOn K D t).submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) =
        K.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) ∧
      (addOn K D t).submatrix (fun x : (Dᶜ : Finset n) => (x : n)) (fun y : D => (y : n)) =
        K.submatrix (fun x : (Dᶜ : Finset n) => (x : n)) (fun y : D => (y : n)) ∧
      compress (addOn K D t) Dᶜ = compress K Dᶜ := by
  have hne : ∀ (x : D) (y : (Dᶜ : Finset n)), (x : n) ≠ y := fun x y h =>
    Finset.mem_compl.1 y.property (Eq.subst (motive := (· ∈ D)) h x.property)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x y
    by_cases h : x = y
    · subst h
      simp [addOn, compress]
    · simp [addOn, compress, h]
  · ext x y
    simp [addOn, Matrix.diagonal_apply_ne _ (hne x y)]
  · ext x y
    simp [addOn, Matrix.diagonal_apply_ne _ (hne y x).symm]
  · ext x y
    have hx : (x : n) ∉ D := Finset.mem_compl.1 x.property
    by_cases h : (x : n) = y
    · simp [addOn, compress, ← h, hx]
    · simp [addOn, compress, Matrix.diagonal_apply_ne _ h]

/-- The determinant of `K + t` on `D` factors through the Schur complement, §4.2 [ext:3.2]. -/
private theorem schur_det {K : Matrix n n ℂ} {D : Finset n} (hF : IsUnit (compress K Dᶜ).det)
    (t : ℝ) : (addOn K D t).det =
      (compress K Dᶜ).det * (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ)).det := by
  obtain ⟨h1, h2, h3, h4⟩ := schur_addOn K D t
  let e : D ⊕ (Dᶜ : Finset n) ≃ n :=
    ((Equiv.refl D).sumCongr (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans
      (Equiv.sumCompl fun x => x ∈ D)
  have h : (addOn K D t).submatrix e e = Matrix.fromBlocks (compress (addOn K D t) D)
      ((addOn K D t).submatrix (fun x : D => (x : n)) fun y : (Dᶜ : Finset n) => (y : n))
      ((addOn K D t).submatrix (fun x : (Dᶜ : Finset n) => (x : n)) fun y : D => (y : n))
      (compress (addOn K D t) Dᶜ) := by
    ext (i | i) (j | j) <;> rfl
  have := Matrix.invertibleOfIsUnitDet _ hF
  rw [← Matrix.det_submatrix_equiv_self e, h, h1, h2, h3, h4, Matrix.det_fromBlocks₂₂,
    Matrix.invOf_eq_nonsing_inv, schurOn, sub_add_eq_add_sub]

/-- The two block equations of `(K + t)⁻¹`, in the columns of `D` and in those outside `D`,
§4.4 [ext:3.4]. -/
private theorem schur_blocks {K : Matrix n n ℂ} {D : Finset n} (hF : IsUnit (compress K Dᶜ).det)
    {t : ℝ} (ht : IsUnit (addOn K D t).det) :
    (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ)) * compress (addOn K D t)⁻¹ D = 1 ∧
      (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ)) *
        (addOn K D t)⁻¹.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) =
          schurCol K D := by
  obtain ⟨h1, h2, h3, h4⟩ := schur_addOn K D t
  have hMX := Matrix.mul_nonsing_inv (addOn K D t) ht
  generalize (addOn K D t)⁻¹ = X at hMX ⊢
  have hS : schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ) = compress (addOn K D t) D -
      K.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) *
        (compress K Dᶜ)⁻¹ *
          K.submatrix (fun x : (Dᶜ : Finset n) => (x : n)) fun y : D => (y : n) := by
    rw [h1, schurOn, sub_add_eq_add_sub]
  have key : ∀ {α β : Type _} (f : α → n) (g : β → n),
      (addOn K D t).submatrix f (fun z : D => (z : n)) *
          X.submatrix (fun z : D => (z : n)) g +
        (addOn K D t).submatrix f (fun z : (Dᶜ : Finset n) => (z : n)) *
          X.submatrix (fun z : (Dᶜ : Finset n) => (z : n)) g =
        (1 : Matrix n n ℂ).submatrix f g := by
    intro α β f g
    rw [← schur_mul_split, hMX]
  have hDD : (1 : Matrix n n ℂ).submatrix (fun x : D => (x : n)) (fun y : D => (y : n)) = 1 :=
    Matrix.submatrix_one _ Subtype.val_injective
  have hFF : (1 : Matrix n n ℂ).submatrix (fun x : (Dᶜ : Finset n) => (x : n))
      (fun y : (Dᶜ : Finset n) => (y : n)) = 1 :=
    Matrix.submatrix_one _ Subtype.val_injective
  have hDF : (1 : Matrix n n ℂ).submatrix (fun x : D => (x : n))
      (fun y : (Dᶜ : Finset n) => (y : n)) = 0 := by
    ext x y
    exact Matrix.one_apply_ne fun h =>
      Finset.mem_compl.1 y.property (Eq.subst (motive := (· ∈ D)) h x.property)
  have hFD : (1 : Matrix n n ℂ).submatrix (fun x : (Dᶜ : Finset n) => (x : n))
      (fun y : D => (y : n)) = 0 := by
    ext x y
    exact Matrix.one_apply_ne fun h =>
      Finset.mem_compl.1 x.property (Eq.subst (motive := (· ∈ D)) h.symm y.property)
  have e11 : compress (addOn K D t) D * compress X D +
      (addOn K D t).submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) *
        X.submatrix (fun x : (Dᶜ : Finset n) => (x : n)) (fun y : D => (y : n)) =
      (1 : Matrix n n ℂ).submatrix (fun x : D => (x : n)) (fun y : D => (y : n)) := key _ _
  have e21 : (addOn K D t).submatrix (fun x : (Dᶜ : Finset n) => (x : n)) (fun y : D => (y : n)) *
        compress X D +
      compress (addOn K D t) Dᶜ *
        X.submatrix (fun x : (Dᶜ : Finset n) => (x : n)) (fun y : D => (y : n)) =
      (1 : Matrix n n ℂ).submatrix (fun x : (Dᶜ : Finset n) => (x : n)) (fun y : D => (y : n)) :=
    key _ _
  have e12 : compress (addOn K D t) D *
        X.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) +
      (addOn K D t).submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) *
        compress X Dᶜ =
      (1 : Matrix n n ℂ).submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) :=
    key _ _
  have e22 : (addOn K D t).submatrix (fun x : (Dᶜ : Finset n) => (x : n)) (fun y : D => (y : n)) *
        X.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) +
      compress (addOn K D t) Dᶜ * compress X Dᶜ =
      (1 : Matrix n n ℂ).submatrix (fun x : (Dᶜ : Finset n) => (x : n))
        (fun y : (Dᶜ : Finset n) => (y : n)) := key _ _
  rw [h2, hDD] at e11
  rw [h3, h4, hFD] at e21
  rw [h2, hDF] at e12
  rw [h3, h4, hFF] at e22
  have c1 := congrArg (fun M => (compress K Dᶜ)⁻¹ * M) (eq_neg_of_add_eq_zero_right e21)
  have c2 := congrArg (fun M => (compress K Dᶜ)⁻¹ * M) (eq_sub_of_add_eq' e22)
  simp only [Matrix.nonsing_inv_mul_cancel_left _ _ hF] at c1 c2
  refine ⟨?_, ?_⟩
  · rw [hS, Matrix.sub_mul, ← e11, c1]
    simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
  · rw [hS, Matrix.sub_mul, eq_neg_of_add_eq_zero_left e12, c2, schurCol]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel

/-- The Schur complement of a self-adjoint matrix is self-adjoint. -/
theorem schurOn_isHermitian {K : Matrix n n ℂ} (hK : K.IsHermitian) (D : Finset n) :
    (schurOn K D).IsHermitian := by
  have h : (K.submatrix (fun x : D => (x : n))
      fun y : (Dᶜ : Finset n) => (y : n)).conjTranspose =
      K.submatrix (fun x : (Dᶜ : Finset n) => (x : n)) fun y : D => (y : n) := by
    rw [Matrix.conjTranspose_submatrix, hK.eq]
  unfold schurOn
  rw [← h]
  exact (compress_isHermitian hK D).sub
    (Matrix.isHermitian_mul_mul_conjTranspose _ (compress_isHermitian hK Dᶜ).inv)

/-- The resolvent on `D` is `(S + t)⁻¹`, §4.2 [ext:3.2]. -/
theorem schurOn_inv {K : Matrix n n ℂ} {D : Finset n} (hF : IsUnit (compress K Dᶜ).det) (t : ℝ) :
    (IsUnit (addOn K D t).det ↔ IsUnit (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ)).det) ∧
      (IsUnit (addOn K D t).det →
        compress (addOn K D t)⁻¹ D = (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ))⁻¹) := by
  refine ⟨?_, fun ht => (Matrix.inv_eq_right_inv (schur_blocks hF ht).1).symm⟩
  rw [schur_det hF t, IsUnit.mul_iff]
  exact and_iff_right hF

/-- The columns outside `D`: `P_D (K + t)⁻¹ P_F = (S + t)⁻¹ B₀` with `B₀` free of `t`,
§4.4 [ext:3.4]. -/
theorem schurOn_inv_col {K : Matrix n n ℂ} {D : Finset n} (hF : IsUnit (compress K Dᶜ).det)
    {t : ℝ} (ht : IsUnit (addOn K D t).det) :
    (addOn K D t)⁻¹.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) =
      (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ))⁻¹ * schurCol K D := by
  have h := (schurOn_inv hF t).1.1 ht
  rw [← (schur_blocks hF ht).2, Matrix.nonsing_inv_mul_cancel_left _ _ h]

/-- The rows of `S` at the sites that are not joined to the complement are the rows of `K`,
§4.2 [ext:3.2]. -/
theorem schurOn_row (K : Matrix n n ℂ) {D : Finset n} {x : D} (hx : ∀ y ∉ D, K x y = 0) (y : D) :
    schurOn K D x y = K x y := by
  have h : ∀ z : (Dᶜ : Finset n), K x z = 0 := fun z => hx z (Finset.mem_compl.1 z.property)
  simp [schurOn, compress, Matrix.mul_apply, h]

/-! ### Signs and the choice of the eigenbasis -/

omit [DecidableEq n] in
/-- Two orthonormal eigenbases of a self-adjoint matrix give the same mass of a vector on the
spectral subspace of a set of eigenvalues. -/
private theorem schur_basis {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (w v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (μ ν : n → ℝ)
    (hw : ∀ i, S.mulVec ⇑(w i) = (μ i : ℂ) • ⇑(w i))
    (hv : ∀ j, S.mulVec ⇑(v j) = (ν j : ℂ) • ⇑(v j)) (p : ℝ → Prop) [DecidablePred p]
    (u : EuclideanSpace ℂ n) :
    ∑ i with p (μ i), ‖inner ℂ (w i) u‖ ^ 2 = ∑ j with p (ν j), ‖inner ℂ (v j) u‖ ^ 2 := by
  classical
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  have heig : ∀ (a : EuclideanSpace ℂ n) (c : ℝ), S.mulVec ⇑a = (c : ℂ) • ⇑a →
      Matrix.toEuclideanLin S a = (c : ℂ) • a :=
    fun a c h => congrArg (WithLp.toLp 2) h
  have hzero : ∀ i j, μ i ≠ ν j → inner ℂ (w i) (v j) = 0 := by
    intro i j hij
    have h := hsym (w i) (v j)
    rw [heig _ _ (hw i), heig _ _ (hv j), inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at h
    have h0 : ((μ i : ℂ) - ν j) * inner ℂ (w i) (v j) = 0 := by rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (by exact_mod_cast hij))
  set f := ∑ j with p (ν j), inner ℂ (v j) u • v j with hf
  have h1 : ∀ i, inner ℂ (w i) f = if p (μ i) then inner ℂ (w i) u else 0 := by
    intro i
    have h : ∀ j, (if p (ν j) then inner ℂ (w i) (inner ℂ (v j) u • v j) else 0) =
        if p (μ i) then inner ℂ (w i) (v j) * inner ℂ (v j) u else 0 := by
      intro j
      rw [inner_smul_right]
      by_cases h : μ i = ν j
      · rw [h, mul_comm]
      · rw [hzero i j h]
        simp
    rw [hf, inner_sum, Finset.sum_filter, Finset.sum_congr rfl fun j _ => h j]
    split_ifs
    · exact v.sum_inner_mul_inner (w i) u
    · exact Finset.sum_const_zero
  have h2 : ∀ j, inner ℂ (v j) f = if p (ν j) then inner ℂ (v j) u else 0 := by
    intro j
    rw [hf, inner_sum, Finset.sum_filter, Finset.sum_eq_single j]
    · rw [inner_smul_right, orthonormal_iff_ite.1 v.orthonormal]
      simp
    · intro k _ hk
      rw [inner_smul_right, v.orthonormal.2 hk.symm, mul_zero, ite_self]
    · simp
  have h3 := w.sum_sq_norm_inner_right f
  rw [← v.sum_sq_norm_inner_right f] at h3
  simp only [h1, h2, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow two_ne_zero] at h3
  rwa [← Finset.sum_filter, ← Finset.sum_filter] at h3

/-- The trace growth is kept under conjugation by signs and under a smaller set of sites,
§4 [ext:3]. -/
private theorem schur_sign {S S' : Matrix n n ℂ} (hS : S.IsHermitian) (hS' : S'.IsHermitian)
    (ς : n → ℂ) (hς : ∀ x, ς x = 1 ∨ ς x = -1) (h : ∀ x y, S' x y = ς x * S x y * ς y)
    {X X' : Finset n} (hX : X ⊆ X') {U : ℝ} (hU : TraceGrowth hS' X' U) : TraceGrowth hS X U := by
  intro T hT
  let g : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    LinearIsometryEquiv.piLpCongrRight 2 fun x =>
      if ς x = 1 then LinearIsometryEquiv.refl ℂ ℂ else LinearIsometryEquiv.neg ℂ
  have hg : ∀ (a : EuclideanSpace ℂ n) x, g a x = ς x * a x := by
    intro a x
    change (if ς x = 1 then LinearIsometryEquiv.refl ℂ ℂ
      else LinearIsometryEquiv.neg ℂ) (a x) = _
    rcases hς x with h | h
    · simp [h]
    · simp [h, show (-1 : ℂ) ≠ 1 by norm_num]
  set w := hS'.eigenvectorBasis.map g with hw
  have hwx : ∀ i x, w i x = ς x * hS'.eigenvectorBasis i x := fun i x => by
    rw [hw, OrthonormalBasis.map_apply, hg]
  have hweig : ∀ i, S.mulVec ⇑(w i) = (hS'.eigenvalues i : ℂ) • ⇑(w i) := by
    intro i
    funext x
    have hx : ς x * ς x = 1 := by rcases hς x with h | h <;> simp [h]
    have e : S.mulVec ⇑(w i) x = ς x * S'.mulVec ⇑(hS'.eigenvectorBasis i) x := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [h, hwx]
      linear_combination -(S x y * ς y * hS'.eigenvectorBasis i y) * hx
    rw [e, congrFun (hS'.mulVec_eigenvectorBasis i) x]
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, hwx]
    ring
  have hveig : ∀ j, S.mulVec ⇑(hS.eigenvectorBasis j) =
      (hS.eigenvalues j : ℂ) • ⇑(hS.eigenvectorBasis j) := by
    intro j
    rw [hS.mulVec_eigenvectorBasis]
    exact funext fun x => Complex.real_smul
  have hx : ∀ x, ∑ i with |hS.eigenvalues i| ≤ T, ‖hS.eigenvectorBasis i x‖ ^ 2 =
      ∑ i with |hS'.eigenvalues i| ≤ T, ‖hS'.eigenvectorBasis i x‖ ^ 2 := by
    intro x
    have hb := schur_basis hS hS.eigenvectorBasis w hS.eigenvalues hS'.eigenvalues hveig hweig
      (fun a => |a| ≤ T) (EuclideanSpace.single x 1)
    simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwx, norm_mul]
    rcases hς x with h | h <;> simp [h]
  calc ∑ i with |hS.eigenvalues i| ≤ T, ∑ x ∈ X, ‖hS.eigenvectorBasis i x‖ ^ 2
      = ∑ x ∈ X, ∑ i with |hS'.eigenvalues i| ≤ T, ‖hS'.eigenvectorBasis i x‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => hx x
    _ ≤ ∑ x ∈ X', ∑ i with |hS'.eigenvalues i| ≤ T, ‖hS'.eigenvectorBasis i x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hX fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ i with |hS'.eigenvalues i| ≤ T, ∑ x ∈ X', ‖hS'.eigenvectorBasis i x‖ ^ 2 :=
        Finset.sum_comm
    _ ≤ U * (1 + T) := hU T hT

/-! ### The square inside a ball of the torus -/

/-- `K` has no entry between sites that are neither equal nor neighbours, §4 [ext:3]. -/
private theorem schur_far {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (V : Site l → ℝ) {a w : Site l}
    (h0 : w ≠ a) (h1 : w ≠ a + (1, 0)) (h2 : w ≠ a - (1, 0)) (h3 : w ≠ a + (0, 1))
    (h4 : w ≠ a - (0, 1)) : torusK sg lam κ E V a w = 0 := by
  simp [torusK, torusH, hopping, Matrix.one_apply_ne h0.symm, Matrix.diagonal_apply_ne _ h0.symm,
    h1, h2, h3, h4]

/-- A residue offset by at most `r` from `a` is within distance `r`. -/
private theorem schur_near {l : ℕ} [NeZero l] (a : ZMod l) {r k : ℕ} (hk : k < 2 * r + 1) :
    cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := by
  unfold cyclicDist
  rcases le_total r k with h | h
  · refine min_le_of_left_le ?_
    rw [show a - (r : ZMod l) + (k : ZMod l) - a = ((k - r : ℕ) : ZMod l) by
        rw [Nat.cast_sub h]; ring,
      ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · refine min_le_of_right_le ?_
    rw [show a - (a - (r : ZMod l) + (k : ZMod l)) = ((r - k : ℕ) : ZMod l) by
        rw [Nat.cast_sub h]; ring,
      ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

/-- A residue within distance `r` of `a` is an offset of `a - r` by at most `2r`. -/
private theorem schur_coord {l : ℕ} [NeZero l] {a b : ZMod l} {r : ℕ} (h : cyclicDist b a ≤ r) :
    ∃ k < 2 * r + 1, a - (r : ZMod l) + (k : ZMod l) = b := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨r + (b - a).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  · refine ⟨r - (a - b).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring

/-- A square of side at most `l` embeds in the torus. -/
private theorem schur_embed {l m : ℕ} [NeZero l] (hm : m ≤ l) (z : Site l) :
    Function.Injective (squareSite (m := m) z) := by
  have c : ∀ a b : Fin m, ((a : ℕ) : ZMod l) = ((b : ℕ) : ZMod l) → a = b := by
    intro a b h
    refine Fin.ext ?_
    simpa [ZMod.val_natCast_of_lt (a.isLt.trans_le hm),
      ZMod.val_natCast_of_lt (b.isLt.trans_le hm)] using congrArg ZMod.val h
  intro p q h
  simp only [squareSite, Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (c _ _ h.1) (c _ _ h.2)

/-- From a site off the boundary of an embedded square, `K` has no entry out of the square. -/
private theorem schur_inner {l m : ℕ} [NeZero l] (sg lam κ E : ℝ) (V : Site l → ℝ) (z : Site l)
    {p : Fin m × Fin m} (hp : p ∈ deepSet m 1) {w : Site l}
    (hw : ∀ q : Fin m × Fin m, squareSite z q ≠ w) :
    torusK sg lam κ E V (squareSite z p) w = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ : 1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) + 1 < m ∧ 1 ≤ (p.2 : ℕ) ∧
      (p.2 : ℕ) + 1 < m := by
    simpa [deepSet] using hp
  refine schur_far sg lam κ E V (hw p).symm (fun h => hw (⟨p.1 + 1, h2⟩, p.2) ?_)
    (fun h => hw (⟨p.1 - 1, by omega⟩, p.2) ?_) (fun h => hw (p.1, ⟨p.2 + 1, h4⟩) ?_)
    (fun h => hw (p.1, ⟨p.2 - 1, by omega⟩) ?_)
  all_goals
    rw [h]
    ext <;> simp [squareSite, Nat.cast_sub h1, Nat.cast_sub h3, add_assoc, add_sub_assoc]

/-- (4.4) [fmm:trace] on a torus: the interior trace bound for the Schur complement on any set `D`
that contains the ball of radius `ρ` about `z`, for both signs and every potential. Only the local
weight enters. -/
theorem schur_traceGrowth : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg →
    IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (V : Site l → ℝ) (D : Finset (Site l)) (z : Site l)
    (ρ : ℕ), 4 * scaleLen lam s ≤ ρ → 2 * ρ + 2 ≤ l → tball z ρ ⊆ D →
      TraceGrowth (schurOn_isHermitian (torusK_isHermitian sg lam κ E V) D)
        (Finset.univ.filter fun x : D => torusDist (x : Site l) z ≤ ρ - 4 * scaleLen lam s)
        (C * boxWeight sg lam κ E (tball z ρ) V) := by
  obtain ⟨C, hC, htrace⟩ := localTrace_le.{0}
  refine ⟨C, hC, fun sg lam s κ E hsg hsc l _ V D z ρ hρ hl hball => ?_⟩
  have hL : 1 ≤ scaleLen lam s :=
    Nat.one_le_ceil_iff.2 (div_pos one_pos
      (mul_pos hsc.lam_pos (Real.sqrt_pos.2 (by linarith [hsc.one_le]))))
  have hκ : 0 < κ := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hsc.le_kappa) (sq_nonneg _)
  have hκL : κ ≤ (scaleLen lam s : ℝ) ^ 2 := hsc.kappa_le
  generalize scaleLen lam s = L at hρ hL hκL ⊢
  set z' : Site l := (z.1 - (ρ : ZMod l), z.2 - (ρ : ZMod l)) with hz'
  have hmem : ∀ p : Fin (2 * ρ + 1) × Fin (2 * ρ + 1), squareSite z' p ∈ D := fun p =>
    hball (Finset.mem_filter.2
      ⟨Finset.mem_univ _, max_le (schur_near z.1 p.1.isLt) (schur_near z.2 p.2.isLt)⟩)
  let ι : Fin (2 * ρ + 1) × Fin (2 * ρ + 1) ↪ D :=
    ⟨fun p => ⟨squareSite z' p, hmem p⟩,
      fun p q h => schur_embed (by omega) z' (congrArg Subtype.val h)⟩
  set ς : D → ℂ := Function.extend ι (fun p => stagger sg ((p.1 : ℕ), (p.2 : ℕ))) 1 with hςdef
  have hsp : ∀ p, ς (ι p) = stagger sg ((p.1 : ℕ), (p.2 : ℕ)) :=
    fun p => ι.injective.extend_apply _ _ p
  have hst : ∀ y : Plane, stagger sg y = 1 ∨ stagger sg y = -1 := by
    intro y
    unfold stagger
    split_ifs <;> simp
  have hς : ∀ x, ς x = 1 ∨ ς x = -1 := by
    intro x
    by_cases hx : ∃ p, ι p = x
    · obtain ⟨p, rfl⟩ := hx
      rw [hsp]
      exact hst _
    · exact Or.inl (Function.extend_apply' _ _ _ hx)
  have hS := schurOn_isHermitian (torusK_isHermitian sg lam κ E V) D
  set S' : Matrix D D ℂ :=
    Matrix.of fun x y => ς x * schurOn (torusK sg lam κ E V) D x y * ς y with hS'def
  have hS' : S'.IsHermitian := by
    refine Matrix.IsHermitian.ext fun x y => ?_
    have h1 : ∀ x, star (ς x) = ς x := fun x => by rcases hς x with h | h <;> simp [h]
    simp only [hS'def, Matrix.of_apply, star_mul', h1, hS.apply x y]
    ring
  have hrow : ∀ p ∈ deepSet (2 * ρ + 1) 1, ∀ y : D,
      schurOn (torusK sg lam κ E V) D (ι p) y = torusK sg lam κ E V (squareSite z' p) y :=
    fun p hp y => schurOn_row _ (fun w hw =>
      schur_inner sg lam κ E V z' hp fun q e => hw (by rw [← e]; exact hmem q)) y
  obtain ⟨hW, -⟩ := boxWeight_ball hsg lam κ E V z (r := ρ) hl
  have htr := htrace hS' L (2 * ρ + 1) κ
    (dirPot lam κ E (0, 0) (2 * ρ + 1) (torusPull z' V)) ι
    (boxWeight sg lam κ E (tball z ρ) V) hL hκ hκL (by rw [hW]; exact (opWeight_spec _).1)
    (fun p hp q => by
      change ς (ι p) * schurOn (torusK sg lam κ E V) D (ι p) (ι q) * ς (ι q) = _
      rw [hrow p hp, hsp, hsp]
      change _ * torusK sg lam κ E V (squareSite z' p) (squareSite z' q) * _ = _
      rw [torusK_square hsg lam κ E V z' (by omega)]
      rcases hst ((p.1 : ℕ), (p.2 : ℕ)) with h1 | h1 <;>
        rcases hst ((q.1 : ℕ), (q.2 : ℕ)) with h2 | h2 <;> simp [h1, h2])
    (fun p hp w hw => by
      change ς (ι p) * schurOn (torusK sg lam κ E V) D (ι p) w * ς w = 0
      rw [hrow p hp,
        schur_inner sg lam κ E V z' hp fun q e => hw ⟨q, Subtype.ext e⟩, mul_zero, zero_mul])
    (fun T hT => by
      rw [hW]
      exact (opWeight_spec _).2.1 T hT)
  refine schur_sign hS hS' ς hς (fun _ _ => rfl) (fun x hx => ?_) htr
  have hx' : torusDist (x : Site l) z ≤ ρ - 4 * L := (Finset.mem_filter.1 hx).2
  obtain ⟨k1, hk1, e1⟩ := schur_coord ((le_max_left _ _).trans hx')
  obtain ⟨k2, hk2, e2⟩ := schur_coord ((le_max_right _ _).trans hx')
  refine Finset.mem_map.2 ⟨(⟨4 * L + k1, by omega⟩, ⟨4 * L + k2, by omega⟩), ?_,
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · simp only [deepSet, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · change z.1 - (ρ : ZMod l) + ((4 * L + k1 : ℕ) : ZMod l) = (x : Site l).1
    rw [← e1, Nat.cast_sub hρ]
    push_cast
    ring
  · change z.2 - (ρ : ZMod l) + ((4 * L + k2 : ℕ) : ZMod l) = (x : Site l).2
    rw [← e2, Nat.cast_sub hρ]
    push_cast
    ring

end AndersonEdge
