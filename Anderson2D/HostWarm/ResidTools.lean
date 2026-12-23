module

public import Anderson2D.Assign.Defs
public import Anderson2D.Return.CommonJumpRank

/-!
# Linear algebra and tile facts for the residuals of the installation

Bounds for functions of a symmetric matrix, extension by zero along an injective map of indices,
the rank of the residual on one cell from the incident copies `R⁻¹ZR⁻¹` ((27.5) [low:C:5] before
the exponents), and the incidence of the windows with the tiles.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {l : ℕ} [NeZero l]

/-! ### Operator bounds -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma resid_transpose_cfc (f : ℝ → ℝ) (M : Matrix ι ι ℝ) : (cfc f M)ᵀ = cfc f M := by
  have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

omit [DecidableEq ι] in
lemma resid_sum_sq_mulVec {κ : Type*} [Fintype κ] (M : Matrix κ ι ℝ) (v : ι → ℝ) :
    ∑ x, (M *ᵥ v) x ^ 2 = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

lemma resid_isometry {κ : Type*} [Fintype κ] {M : Matrix κ ι ℝ} (hM : Mᵀ * M = 1)
    (v : ι → ℝ) : ∑ x, (M *ᵥ v) x ^ 2 = ∑ x, v x ^ 2 := by
  rw [resid_sum_sq_mulVec, hM, one_mulVec]
  simp [dotProduct, sq]

/-- A function bounded by `δ` of a real matrix is symmetric of norm at most `δ`. -/
lemma resid_cfc_symOpLe (S : Matrix ι ι ℝ) {h : ℝ → ℝ} {δ : ℝ} (hh : ∀ t, |h t| ≤ δ) :
    SymOpLe (cfc h S) δ := by
  refine ⟨resid_transpose_cfc h S, fun u => ?_⟩
  by_cases hS : IsSelfAdjoint S
  · have hS' : S.IsHermitian := hS
    set U : Matrix ι ι ℝ := (hS'.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
    have hstar : star U = Uᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    have hU1 : Uᵀ * U = 1 := by
      rw [← hstar]; exact Unitary.coe_star_mul_self hS'.eigenvectorUnitary
    have hU2 : Uᵀᵀ * Uᵀ = 1 := by
      rw [transpose_transpose, ← hstar]; exact Unitary.coe_mul_star_self hS'.eigenvectorUnitary
    have hc : cfc h S = U * diagonal (h ∘ hS'.eigenvalues) * Uᵀ := by
      rw [hS'.cfc_eq h, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← hstar]
      rfl
    rw [hc, ← mulVec_mulVec, ← mulVec_mulVec, resid_isometry hU1, ← resid_isometry hU2 u,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact sq_le_sq' (abs_le.1 (hh _)).1 (abs_le.1 (hh _)).2
  · rw [cfc_apply_of_not_predicate S hS]
    simp only [zero_mulVec, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
lemma resid_symOpLe_mono {Φ : Matrix ι ι ℝ} {δ δ' : ℝ} (h : SymOpLe Φ δ) (hδ : 0 ≤ δ)
    (hle : δ ≤ δ') : SymOpLe Φ δ' :=
  ⟨h.1, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hle 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

omit [DecidableEq ι] in
lemma resid_symOpLe_add {A B : Matrix ι ι ℝ} {δ : ℝ} (hA : SymOpLe A (δ / 2))
    (hB : SymOpLe B (δ / 2)) : SymOpLe (A + B) δ := by
  refine ⟨hA.1.add hB.1, fun v => ?_⟩
  have h : ∑ x, ((A + B) *ᵥ v) x ^ 2 ≤
      2 * (∑ x, (A *ᵥ v) x ^ 2) + 2 * (∑ x, (B *ᵥ v) x ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [add_mulVec, Pi.add_apply]
    nlinarith [sq_nonneg ((A *ᵥ v) x - (B *ᵥ v) x)]
  have h1 := hA.2 v
  have h2 := hB.2 v
  nlinarith

lemma resid_phi_symOpLe (V : Matrix ι ι ℝ) (g : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    SymOpLe (phi V δ g) δ :=
  resid_cfc_symOpLe _ fun t => by
    split_ifs with h
    · exact h
    · simpa using hδ

omit [DecidableEq ι] in
lemma resid_symOpLe_isEmpty [IsEmpty ι] (M : Matrix ι ι ℝ) (δ : ℝ) : SymOpLe M δ :=
  ⟨IsSymm.ext fun i => isEmptyElim i, fun v => by simp⟩

lemma resid_posSemidef_cfc (S : Matrix ι ι ℝ) (h : ℝ → ℝ)
    (hh : ∀ t ∈ spectrum ℝ S, 0 ≤ h t) : (cfc h S).PosSemidef := by
  open scoped MatrixOrder in
  exact Matrix.nonneg_iff_posSemidef.1 (cfc_nonneg hh)

/-- An eigenvalue of a symmetric matrix of norm at most `1` is at most `1`. -/
lemma resid_abs_spectrum {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {δ : ℝ}
    (hf : ∀ u : ι → ℝ, |u ⬝ᵥ (S *ᵥ u)| ≤ δ * (u ⬝ᵥ u)) : ∀ t ∈ spectrum ℝ S, |t| ≤ δ := by
  intro t ht
  rw [hS.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  set v : ι → ℝ := ⇑(hS.eigenvectorBasis i) with hv
  have hv0 : v ≠ 0 := fun h => hS.eigenvectorBasis.orthonormal.ne_zero i (by
    ext x
    exact congrFun h x)
  have hvv : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun x _ => mul_self_nonneg _)
      (fun h => hv0 (dotProduct_self_eq_zero.1 h.symm))
  have h1 : v ⬝ᵥ (S *ᵥ v) = hS.eigenvalues i * (v ⬝ᵥ v) := by
    rw [hv, hS.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
  have h2 := hf v
  rw [h1, abs_mul, abs_of_pos hvv] at h2
  exact le_of_mul_le_mul_right h2 hvv

lemma resid_metric_facts {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    cfc Real.sqrt V * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V = 1 ∧
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V * cfc Real.sqrt V = 1 ∧
      cfc Real.sqrt V * cfc Real.sqrt V = V := by
  have hsa : IsSelfAdjoint V := hV.isHermitian
  have hpos : ∀ t ∈ spectrum ℝ V, 0 < t := by
    intro t ht
    rw [hV.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hV.eigenvalues_pos i
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ V) := fun f =>
    Matrix.finite_real_spectrum.continuousOn f
  refine ⟨?_, ?_, ?_⟩
  · rw [← cfc_mul _ _ V (hc _) (hc _), ← cfc_const_one ℝ V]
    exact cfc_congr fun t ht => mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (hpos t ht))
  · rw [← cfc_mul _ _ V (hc _) (hc _), ← cfc_const_one ℝ V]
    exact cfc_congr fun t ht => inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (hpos t ht))
  · rw [← cfc_mul _ _ V (hc _) (hc _)]
    conv_rhs => rw [← cfc_id' ℝ V]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hpos t ht).le

/-- The signed cutoff installs a diagonal exactly when `‖V‖` times its sup norm is below the
cutoff level. -/
lemma resid_rest_zero {V : Matrix ι ι ℝ} (hV : V.PosDef) {B T δ : ℝ} (hT : 0 ≤ T)
    (hB : ∀ u : ι → ℝ, u ⬝ᵥ (V *ᵥ u) ≤ B * ∑ x, u x ^ 2) (hTB : T * B ≤ δ) (z : ι → ℝ)
    (hz : ∀ x, |z x| ≤ T) : rest V δ z = 0 := by
  obtain ⟨hAW, hWA, hAA⟩ := resid_metric_facts hV
  set A := cfc Real.sqrt V with hA
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have hAt : Aᵀ = A := resid_transpose_cfc _ _
  set S := scaled V z with hS
  have hSeq : S = A * diagonal z * A := rfl
  have hSt : Sᵀ = S := by
    rw [hSeq]; simp only [transpose_mul, diagonal_transpose, hAt, Matrix.mul_assoc]
  have hSH : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hSt
  have hform : ∀ u : ι → ℝ, |u ⬝ᵥ (S *ᵥ u)| ≤ δ * (u ⬝ᵥ u) := by
    intro u
    have h1 : u ⬝ᵥ (S *ᵥ u) = ∑ x, z x * (A *ᵥ u) x ^ 2 := by
      rw [hSeq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hAt]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x, (A *ᵥ u) x ^ 2 = u ⬝ᵥ (V *ᵥ u) := by
      rw [resid_sum_sq_mulVec, hAt, hAA]
    have h3 : u ⬝ᵥ u = ∑ x, u x ^ 2 := by simp [dotProduct, sq]
    rw [h1, h3]
    calc |∑ x, z x * (A *ᵥ u) x ^ 2| ≤ ∑ x, |z x * (A *ᵥ u) x ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, T * (A *ᵥ u) x ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ((A *ᵥ u) x))]
          exact mul_le_mul_of_nonneg_right (hz x) (sq_nonneg _)
      _ = T * (u ⬝ᵥ (V *ᵥ u)) := by rw [← Finset.mul_sum, h2]
      _ ≤ T * (B * ∑ x, u x ^ 2) := mul_le_mul_of_nonneg_left (hB u) hT
      _ ≤ δ * ∑ x, u x ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hTB (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have heig := resid_abs_spectrum hSH hform
  have hphi : phi V δ z = S := by
    change cfc (fun t : ℝ => if |t| ≤ δ then t else 0) S = S
    conv_rhs => rw [← cfc_id' ℝ S hSH.isSelfAdjoint]
    exact cfc_congr fun t ht => ite_eq_left (heig t ht)
  have h4 : W * S * W = diagonal z := by
    have : W * S * W = (W * A) * diagonal z * (A * W) := by
      rw [hSeq]; simp only [Matrix.mul_assoc]
    rw [this, hWA, hAW, Matrix.one_mul, Matrix.mul_one]
  rw [rest, hphi, CommonJump.install, ← hW, h4, sub_self]

end Spectral

/-! ### Extension by zero along an injective map of indices -/

section Embed

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
lemma resid_emb_compress (e : ι → κ) (N : Matrix κ κ ℝ) :
    N.submatrix e e =
      ((1 : Matrix κ κ ℝ).submatrix id e)ᵀ * N * (1 : Matrix κ κ ℝ).submatrix id e := by
  have h0 : ∀ y i, (1 : Matrix κ κ ℝ).submatrix id e y i = if y = e i then 1 else 0 :=
    fun _ _ => Matrix.one_apply
  ext i j
  rw [submatrix_apply]
  simp only [Matrix.mul_apply, transpose_apply, h0, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype ι] in
lemma resid_emb_isometry {e : ι → κ} (he : Function.Injective e) :
    ((1 : Matrix κ κ ℝ).submatrix id e)ᵀ * (1 : Matrix κ κ ℝ).submatrix id e = 1 := by
  have h := resid_emb_compress e (1 : Matrix κ κ ℝ)
  rw [Matrix.mul_one] at h
  rw [← h, submatrix_one e he]

lemma resid_emb_apply {e : ι → κ} (he : Function.Injective e) (M : Matrix ι ι ℝ)
    (i j : ι) : ((1 : Matrix κ κ ℝ).submatrix id e * M *
      ((1 : Matrix κ κ ℝ).submatrix id e)ᵀ) (e i) (e j) = M i j := by
  have h : ((1 : Matrix κ κ ℝ).submatrix id e * M *
      ((1 : Matrix κ κ ℝ).submatrix id e)ᵀ).submatrix e e = M := by
    rw [resid_emb_compress]
    have : ∀ E : Matrix κ ι ℝ, Eᵀ * (E * M * Eᵀ) * E = (Eᵀ * E) * M * (Eᵀ * E) := fun E => by
      simp only [Matrix.mul_assoc]
    rw [this, resid_emb_isometry he, Matrix.one_mul, Matrix.mul_one]
  exact congrFun (congrFun h i) j

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
lemma resid_emb_row {e : ι → κ} {x : κ} (hx : ∀ i, e i ≠ x) (i : ι) :
    (1 : Matrix κ κ ℝ).submatrix id e x i = 0 := by
  exact Matrix.one_apply_ne fun h : x = e i => hx i h.symm

omit [DecidableEq ι] [Fintype κ] in
lemma resid_emb_zero {e : ι → κ} (M : Matrix ι ι ℝ) {x z : κ}
    (h : (∀ i, e i ≠ x) ∨ ∀ i, e i ≠ z) : ((1 : Matrix κ κ ℝ).submatrix id e * M *
      ((1 : Matrix κ κ ℝ).submatrix id e)ᵀ) x z = 0 := by
  rcases h with h | h
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [resid_emb_row h, zero_mul]
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [transpose_apply, resid_emb_row h, mul_zero]

lemma resid_emb_ext {e : ι → κ} (he : Function.Injective e) (N : Matrix κ κ ℝ)
    (h : ∀ x z, N x z ≠ 0 → (∃ i, e i = x) ∧ ∃ j, e j = z) :
    N = (1 : Matrix κ κ ℝ).submatrix id e * N.submatrix e e *
      ((1 : Matrix κ κ ℝ).submatrix id e)ᵀ := by
  ext x z
  by_cases hx : ∃ i, e i = x
  · by_cases hz : ∃ j, e j = z
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hz
      rw [resid_emb_apply he, submatrix_apply]
    · rw [resid_emb_zero _ (Or.inr (not_exists.1 hz))]
      exact not_not.1 fun h0 => hz (h x z h0).2
  · rw [resid_emb_zero _ (Or.inl (not_exists.1 hx))]
    exact not_not.1 fun h0 => hx (h x z h0).1

omit [DecidableEq ι] in
lemma resid_emb_contract {e : ι → κ} (he : Function.Injective e) (v : κ → ℝ) :
    ∑ i, v (e i) ^ 2 ≤ ∑ x, v x ^ 2 := by
  calc ∑ i, v (e i) ^ 2 = ∑ x ∈ Finset.univ.image e, v x ^ 2 :=
        (Finset.sum_image (f := fun x => v x ^ 2) he.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _

omit [DecidableEq ι] [DecidableEq κ] in
lemma resid_emb_quad (E : Matrix κ ι ℝ) (N : Matrix κ κ ℝ) (u : ι → ℝ) :
    u ⬝ᵥ ((Eᵀ * N * E) *ᵥ u) = (E *ᵥ u) ⬝ᵥ (N *ᵥ (E *ᵥ u)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma resid_symOpLe_compress {e : ι → κ} (he : Function.Injective e)
    {N : Matrix κ κ ℝ} {δ : ℝ} (h : SymOpLe N δ) : SymOpLe (N.submatrix e e) δ := by
  refine ⟨h.1.submatrix e, fun v => ?_⟩
  set E := (1 : Matrix κ κ ℝ).submatrix id e with hE
  have h1 : N.submatrix e e *ᵥ v = fun i => (N *ᵥ (E *ᵥ v)) (e i) := by
    funext i
    rw [mulVec_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : ∀ y, E y j = if y = e j then 1 else 0 := fun y => by
      rw [hE]; exact Matrix.one_apply
    simp only [submatrix_apply, Matrix.mul_apply, h0, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h1, ← resid_isometry (resid_emb_isometry he) v, ← hE]
  exact (resid_emb_contract he _).trans (h.2 _)

lemma resid_symOpLe_emb {e : ι → κ} (he : Function.Injective e) {M : Matrix ι ι ℝ}
    {δ : ℝ} (h : SymOpLe M δ) : SymOpLe ((1 : Matrix κ κ ℝ).submatrix id e * M *
      ((1 : Matrix κ κ ℝ).submatrix id e)ᵀ) δ := by
  set E := (1 : Matrix κ κ ℝ).submatrix id e with hE
  refine ⟨?_, fun v => ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, h.1, Matrix.mul_assoc]
  have h1 : Eᵀ *ᵥ v = fun i => v (e i) := by
    funext i
    have h0 : ∀ x, E x i = if x = e i then 1 else 0 := fun x => by
      rw [hE]; exact Matrix.one_apply
    simp only [mulVec, dotProduct, transpose_apply, h0, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mulVec_mulVec, ← mulVec_mulVec, resid_isometry (resid_emb_isometry he), h1]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left (resid_emb_contract he v) (sq_nonneg _))

lemma resid_finite_quasispectrum {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) : (quasispectrum ℝ M).Finite := by
  rw [quasispectrum_eq_spectrum_union_zero]
  exact Matrix.finite_real_spectrum.union (Set.finite_singleton 0)

lemma resid_cfc_conj (E : Matrix κ ι ℝ) (hE : Eᵀ * E = 1) (f : ℝ → ℝ) (hf : f 0 = 0)
    (V : Matrix ι ι ℝ) : cfc f (E * V * Eᵀ) = E * cfc f V * Eᵀ := by
  have hstar : ∀ M : Matrix ι ι ℝ, star (E * M * Eᵀ) = E * star M * Eᵀ := by
    intro M
    simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  have hback : ∀ M : Matrix ι ι ℝ, Eᵀ * (E * M * Eᵀ) * E = M := by
    intro M
    have : Eᵀ * (E * M * Eᵀ) * E = (Eᵀ * E) * M * (Eᵀ * E) := by simp only [Matrix.mul_assoc]
    rw [this, hE, Matrix.one_mul, Matrix.mul_one]
  by_cases hV : IsSelfAdjoint V
  · let φ : Matrix ι ι ℝ →⋆ₙₐ[ℝ] Matrix κ κ ℝ :=
      { toFun := fun M => E * M * Eᵀ
        map_smul' := fun c M => by simp [Matrix.mul_smul, Matrix.smul_mul]
        map_zero' := by simp
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_mul' := fun M N => by
          have : E * M * Eᵀ * (E * N * Eᵀ) = E * M * (Eᵀ * E) * N * Eᵀ := by
            simp only [Matrix.mul_assoc]
          rw [this, hE, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        map_star' := fun M => (hstar M).symm }
    have hV' : IsSelfAdjoint (E * V * Eᵀ) := by rw [IsSelfAdjoint, hstar, hV.star_eq]
    have hcont : Continuous φ := by
      change Continuous fun M : Matrix ι ι ℝ => E * M * Eᵀ
      exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have hfin := (resid_finite_quasispectrum V).continuousOn f
    have hfin' := (resid_finite_quasispectrum (E * V * Eᵀ)).continuousOn f
    have h := φ.map_cfcₙ f V hfin hf hcont hV hV'
    have h1 : cfcₙ f V = cfc f V := cfcₙ_eq_cfc hfin hf
    have h2 : cfcₙ f (E * V * Eᵀ) = cfc f (E * V * Eᵀ) := cfcₙ_eq_cfc hfin' hf
    change E * cfcₙ f V * Eᵀ = cfcₙ f (E * V * Eᵀ) at h
    rw [h1, h2] at h
    exact h.symm
  · have hV' : ¬ IsSelfAdjoint (E * V * Eᵀ) := fun h => hV (by
      have h2 := congrArg (fun M => Eᵀ * M * E) h.star_eq
      simp only [hstar, hback] at h2
      exact h2)
    rw [cfc_apply_of_not_predicate _ hV', cfc_apply_of_not_predicate _ hV]
    simp

lemma resid_install_conj (E : Matrix κ ι ℝ) (hE : Eᵀ * E = 1) (V : Matrix ι ι ℝ)
    (Φ : Matrix κ κ ℝ) :
    install (E * V * Eᵀ) Φ = E * install V (Eᵀ * Φ * E) * Eᵀ := by
  unfold CommonJump.install
  rw [resid_cfc_conj E hE _ (by simp) V]
  simp only [Matrix.mul_assoc]

lemma resid_rest_conj (E : Matrix κ ι ℝ) (hE : Eᵀ * E = 1) (V : Matrix ι ι ℝ) (δ : ℝ)
    (z : κ → ℝ) (z' : ι → ℝ) (hz : diagonal z = E * diagonal z' * Eᵀ) :
    rest (E * V * Eᵀ) δ z = E * rest V δ z' * Eᵀ := by
  have hmul : ∀ M N : Matrix ι ι ℝ, E * M * Eᵀ * (E * N * Eᵀ) = E * (M * N) * Eᵀ := by
    intro M N
    have : E * M * Eᵀ * (E * N * Eᵀ) = E * M * (Eᵀ * E) * N * Eᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, hE, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hS : scaled (E * V * Eᵀ) z = E * scaled V z' * Eᵀ := by
    unfold scaled
    rw [resid_cfc_conj E hE _ Real.sqrt_zero V, hz, hmul, hmul]
  have hP : phi (E * V * Eᵀ) δ z = E * phi V δ z' * Eᵀ := by
    unfold phi CommonJump.cutoff
    rw [hS, resid_cfc_conj E hE _ (by simp) _]
  have hback : Eᵀ * (E * phi V δ z' * Eᵀ) * E = phi V δ z' := by
    have : Eᵀ * (E * phi V δ z' * Eᵀ) * E = (Eᵀ * E) * phi V δ z' * (Eᵀ * E) := by
      simp only [Matrix.mul_assoc]
    rw [this, hE, Matrix.one_mul, Matrix.mul_one]
  unfold rest
  rw [hP, resid_install_conj E hE, hback, hz, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq ι] [DecidableEq κ] in
lemma resid_rank_conj (E : Matrix κ ι ℝ) (M : Matrix ι ι ℝ) :
    (E * M * Eᵀ).rank ≤ M.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end Embed

/-! ### Restriction to a cell -/

omit [NeZero l] in
lemma resid_cellBlock_self {Q : Type*} {cell : Site l → Q} {q : Q}
    {X : Matrix (Site l) (Site l) ℝ} (h : ∀ x z, X x z ≠ 0 → cell x = q ∧ cell z = q) :
    cellBlock cell q X = X := by
  classical
  ext x z
  change (if cell x = q ∧ cell z = q then X x z else 0) = X x z
  split_ifs with hc
  · rfl
  · exact (not_not.1 fun h0 => hc (h x z h0)).symm

omit [NeZero l] in
lemma resid_cellBlock_supp {Q : Type*} {cell : Site l → Q} {q : Q}
    {X : Matrix (Site l) (Site l) ℝ} {x z : Site l} (h : cellBlock cell q X x z ≠ 0) :
    cell x = q ∧ cell z = q := by
  classical
  change (if cell x = q ∧ cell z = q then X x z else 0) ≠ 0 at h
  by_contra hc
  exact h (ite_eq_right hc)

section Cell

variable {Q : Type*} [DecidableEq Q] (cell : Site l → Q) (q : Q)

lemma resid_cell_ext (N : Matrix (Site l) (Site l) ℝ)
    (h : ∀ x z, N x z ≠ 0 → cell x = q ∧ cell z = q) :
    N = (1 : Matrix (Site l) (Site l) ℝ).submatrix id (Subtype.val : {x // cell x = q} → Site l) *
      N.submatrix Subtype.val Subtype.val *
      ((1 : Matrix (Site l) (Site l) ℝ).submatrix id
        (Subtype.val : {x // cell x = q} → Site l))ᵀ :=
  resid_emb_ext Subtype.val_injective N fun x z h0 =>
    ⟨⟨⟨x, (h x z h0).1⟩, rfl⟩, ⟨⟨z, (h x z h0).2⟩, rfl⟩⟩

lemma resid_cellBlock_eq (X : Matrix (Site l) (Site l) ℝ) :
    cellBlock cell q X =
      (1 : Matrix (Site l) (Site l) ℝ).submatrix id (Subtype.val : {x // cell x = q} → Site l) *
      X.submatrix Subtype.val Subtype.val *
      ((1 : Matrix (Site l) (Site l) ℝ).submatrix id
        (Subtype.val : {x // cell x = q} → Site l))ᵀ := by
  have h : (cellBlock cell q X).submatrix (Subtype.val : {x // cell x = q} → Site l)
      (Subtype.val : {x // cell x = q} → Site l) =
      X.submatrix (Subtype.val : {x // cell x = q} → Site l)
        (Subtype.val : {x // cell x = q} → Site l) := by
    ext a b
    simp [cellBlock, a.2, b.2]
  rw [← h]
  exact resid_cell_ext cell q _ fun x z h0 => resid_cellBlock_supp h0

lemma resid_rest_cell (V : Matrix (Site l) (Site l) ℝ) (δ : ℝ) (z : Site l → ℝ)
    (hz : ∀ x, cell x ≠ q → z x = 0) :
    rest (cellBlock cell q V) δ z =
      (1 : Matrix (Site l) (Site l) ℝ).submatrix id (Subtype.val : {x // cell x = q} → Site l) *
      rest (V.submatrix Subtype.val Subtype.val) δ (fun x => z x.1) *
      ((1 : Matrix (Site l) (Site l) ℝ).submatrix id
        (Subtype.val : {x // cell x = q} → Site l))ᵀ := by
  have hd : (diagonal z).submatrix (Subtype.val : {x // cell x = q} → Site l) Subtype.val =
      diagonal (fun x : {x // cell x = q} => z x.1) :=
    submatrix_diagonal _ _ Subtype.val_injective
  rw [resid_cellBlock_eq]
  refine resid_rest_conj _ (resid_emb_isometry Subtype.val_injective) _ _ _ _ ?_
  rw [← hd]
  refine resid_cell_ext cell q _ fun x w h0 => ?_
  have hxw : x = w := by
    by_contra hne
    exact h0 (diagonal_apply_ne _ hne)
  subst hxw
  rw [diagonal_apply_eq] at h0
  have h1 : cell x = q := not_not.1 fun h => h0 (hz x h)
  exact ⟨h1, h1⟩

end Cell

/-! ### The price on one cell from the incident copies -/

lemma resid_metric_quad {ι τ : Type*} [Fintype ι] [Fintype τ] (r : τ → ι → ℝ)
    (Z : τ → Matrix ι ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ (cellMetric r Z *ᵥ u) =
      ∑ t, (fun x => u x / r t x) ⬝ᵥ (Z t *ᵥ fun x => u x / r t x) := by
  have h1 : u ⬝ᵥ (cellMetric r Z *ᵥ u) =
      ∑ x, ∑ z, ∑ t, u x / r t x * (Z t x z * (u z / r t z)) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [cellMetric, of_apply]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h2 : ∀ t, (fun x => u x / r t x) ⬝ᵥ (Z t *ᵥ fun x => u x / r t x) =
      ∑ x, ∑ z, u x / r t x * (Z t x z * (u z / r t z)) := fun t => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [h1, Finset.sum_congr rfl fun t _ => h2 t,
    Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]

open Classical in
/-- Rank, exact installation and norm on one cell whose metric is the sum of at most nine copies
`R⁻¹ZR⁻¹` with `β/2 ≤ r² ≤ 2β` and `(Z²)_xx ≤ C r_x⁴/β`: (27.5) [low:C:5] before the
exponents. -/
lemma resid_cell {Q : Type*} [DecidableEq Q] (cell : Site l → Q) (q : Q)
    (V : Matrix (Site l) (Site l) ℝ) {β C c : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (h : (∃ x, cell x = q) → ∃ (τ : Type) (_ : Fintype τ) (r : τ → {x // cell x = q} → ℝ)
      (Z : τ → Matrix {x // cell x = q} {x // cell x = q} ℝ),
      Nonempty τ ∧ Fintype.card τ ≤ 9 ∧
      (∀ t x, 0 < r t x ∧ β / 2 ≤ r t x ^ 2 ∧ r t x ^ 2 ≤ 2 * β) ∧
      (∀ t, (Z t).PosDef ∧ (∀ u, u ⬝ᵥ (Z t *ᵥ u) ≤ ∑ x, u x ^ 2) ∧
        (∀ x, (Z t * Z t) x x ≤ C * r t x ^ 4 / β) ∧
        ∀ u, c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (Z t *ᵥ u)) ∧
      V.submatrix Subtype.val Subtype.val = cellMetric r Z) :
    (∀ (δ' : ℝ) (z : Site l → ℝ), 0 < δ' → (∀ x, cell x ≠ q → z x = 0) →
      δ' ^ 2 * ((rest (cellBlock cell q V) δ' z).rank : ℝ) ≤
        81 * C * (β⁻¹ * ∑ x, z x ^ 2)) ∧
    (∀ (δ' T : ℝ) (z : Site l → ℝ), 0 ≤ T → (∀ x, cell x ≠ q → z x = 0) → (∀ x, |z x| ≤ T) →
      T * (18 / β) ≤ δ' → rest (cellBlock cell q V) δ' z = 0) ∧
    (0 < c → ∀ (δ : ℝ) (Φ : Matrix (Site l) (Site l) ℝ), 0 ≤ δ →
      SymOpLe (Φ.submatrix (Subtype.val : {x // cell x = q} → Site l) Subtype.val) δ →
      SymOpLe (install (cellBlock cell q V) Φ) (2 * β * δ / c)) := by
  have hdata : ∃ (τ : Type) (_ : Fintype τ) (r : τ → {x // cell x = q} → ℝ)
      (Z : τ → Matrix {x // cell x = q} {x // cell x = q} ℝ),
      Nonempty τ ∧ Fintype.card τ ≤ 9 ∧
      (∀ t x, 0 < r t x ∧ β / 2 ≤ r t x ^ 2 ∧ r t x ^ 2 ≤ 2 * β) ∧
      (∀ t, (Z t).PosDef ∧ (∀ u, u ⬝ᵥ (Z t *ᵥ u) ≤ ∑ x, u x ^ 2) ∧
        (∀ x, (Z t * Z t) x x ≤ C * r t x ^ 4 / β) ∧
        ∀ u, c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (Z t *ᵥ u)) ∧
      V.submatrix Subtype.val Subtype.val = cellMetric r Z := by
    by_cases hne : ∃ x, cell x = q
    · exact h hne
    · have : IsEmpty {x // cell x = q} := ⟨fun x => hne ⟨x.1, x.2⟩⟩
      refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => 1, inferInstance, by simp,
        fun _ x => isEmptyElim x, fun _ => ⟨PosDef.one, fun u => by simp,
          fun x => isEmptyElim x, fun u => by simp⟩, ?_⟩
      ext x
      exact isEmptyElim x
  obtain ⟨τ, _, r, Z, hτ, hcard, hr, hZ, hV'⟩ := hdata
  have hr0 : ∀ t x, 0 < r t x := fun t x => (hr t x).1
  have hZs : ∀ t, (Z t).IsSymm := fun t => by
    have := (hZ t).1.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hup : ∀ (t : τ) (u : {x // cell x = q} → ℝ),
      ∑ x, (u x / r t x) ^ 2 ≤ 2 / β * ∑ x, u x ^ 2 := fun t u => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := (hr t x).2.1
    have h2 : 0 < r t x ^ 2 := pow_pos (hr0 t x) 2
    rw [div_pow, div_le_iff₀ h2]
    have h3 : 1 ≤ 2 / β * r t x ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (u x))]
  have hlo : ∀ (t : τ) (u : {x // cell x = q} → ℝ),
      (2 * β)⁻¹ * ∑ x, u x ^ 2 ≤ ∑ x, (u x / r t x) ^ 2 := fun t u => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 : 0 < r t x ^ 2 := pow_pos (hr0 t x) 2
    rw [div_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) h2 (hr t x).2.2
  have hsymm : (cellMetric r Z).IsSymm := IsSymm.ext fun x z => by
    simp only [cellMetric, of_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [(hZs t).apply, mul_comm]
  have hPD : (cellMetric r Z).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsymm,
      fun u hu => ?_⟩
    rw [star_trivial, resid_metric_quad]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
    have hne : ∀ t, (fun x => u x / r t x) ≠ 0 := fun t h => hx (by
      have := congrFun h x
      simpa [(hr0 t x).ne'] using this)
    refine Finset.sum_pos (fun t _ => ?_) Finset.univ_nonempty
    simpa using (hZ t).1.dotProduct_mulVec_pos (hne t)
  have hVup : ∀ u, u ⬝ᵥ (cellMetric r Z *ᵥ u) ≤ 18 / β * ∑ x, u x ^ 2 := fun u => by
    have h2 : 0 ≤ 2 / β * ∑ x, u x ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [resid_metric_quad]
    calc _ ≤ ∑ _t : τ, 2 / β * ∑ x, u x ^ 2 :=
          Finset.sum_le_sum fun t _ => ((hZ t).2.1 _).trans (hup t u)
      _ = Fintype.card τ * (2 / β * ∑ x, u x ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ 9 * (2 / β * ∑ x, u x ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h2
      _ = 18 / β * ∑ x, u x ^ 2 := by ring
  refine ⟨fun δ' z hδ' hz => ?_, fun δ' T z hT hz hzT hTδ => ?_, fun hc δ Φ hδ hΦ => ?_⟩
  · rw [resid_rest_cell cell q V δ' z hz, hV']
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (resid_rank_conj _ _))
      (sq_nonneg _)) ?_
    refine (rank_le r Z hβ hδ' hr0 hZs (fun t x => (hZ t).2.2.1 x) hPD _).trans ?_
    have h1 : (Fintype.card τ : ℝ) ^ 2 ≤ 81 := by
      have h9 : (Fintype.card τ : ℝ) ≤ 9 := by exact_mod_cast hcard
      have h0 : (0 : ℝ) ≤ Fintype.card τ := Nat.cast_nonneg _
      nlinarith
    have h2 : ∑ x : {x // cell x = q}, z x.1 ^ 2 ≤ ∑ x, z x ^ 2 :=
      resid_emb_contract Subtype.val_injective z
    have h3 : 0 ≤ β⁻¹ * ∑ x : {x // cell x = q}, z x.1 ^ 2 :=
      mul_nonneg (inv_nonneg.2 hβ.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hC)
      (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hβ.le)) h3 (mul_nonneg (by norm_num) hC)
  · rw [resid_rest_cell cell q V δ' z hz, hV',
      resid_rest_zero hPD (B := 18 / β) hT hVup hTδ _ (fun x => hzT _)]
    simp
  · have hlow : ∀ u, c / (2 * β) * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (cellMetric r Z *ᵥ u) := fun u => by
      rw [resid_metric_quad]
      obtain ⟨t₀⟩ := hτ
      have h0 : ∀ t, c * ∑ x, (u x / r t x) ^ 2 ≤
          (fun x => u x / r t x) ⬝ᵥ (Z t *ᵥ fun x => u x / r t x) := fun t => (hZ t).2.2.2 _
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun t => (fun x => u x / r t x) ⬝ᵥ (Z t *ᵥ fun x => u x / r t x))
        (fun t _ => le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (h0 t)) (Finset.mem_univ t₀))
      refine le_trans ?_ (h0 t₀)
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlo t₀ u) hc.le
    rw [resid_cellBlock_eq, hV',
      resid_install_conj _ (resid_emb_isometry Subtype.val_injective), ← resid_emb_compress]
    refine resid_symOpLe_emb Subtype.val_injective ⟨?_, fun u => ?_⟩
    · unfold Matrix.IsSymm CommonJump.install
      rw [transpose_mul, transpose_mul, resid_transpose_cfc, hΦ.1, Matrix.mul_assoc]
    · have := install_norm_le hPD (div_pos hc (by linarith : 0 < 2 * β)) hδ hlow hΦ.2 u
      rwa [show 2 * β * δ / c = δ / (c / (2 * β)) by field_simp]

/-! ### Tiles and windows -/

section Tiles

variable {L k : ℕ} [NeZero L]

omit [NeZero L] in
lemma resid_tileStart_mono (hk : 0 < k) {a b : ℤ} (h : a ≤ b) :
    Host.tileStart L k a ≤ Host.tileStart L k b := by
  unfold Host.tileStart
  exact Int.ediv_le_ediv (by exact_mod_cast hk)
    (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L))

omit [NeZero L] in
lemma resid_tileStart_add (hk : 0 < k) (j m : ℤ) :
    Host.tileStart L k (j + m * k) = Host.tileStart L k j + m * L := by
  unfold Host.tileStart
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show (j + m * k) * (L : ℤ) = j * L + (m * L) * k by ring,
    Int.add_mul_ediv_right _ _ hk0]

omit [NeZero L] in
lemma resid_winLen (hk : 0 < k) (i : ℕ) : (Host.winLen L k i : ℤ) =
    Host.tileStart L k ((i : ℤ) + 2) - Host.tileStart L k ((i : ℤ) - 1) := by
  unfold Host.winLen
  have := resid_tileStart_mono (L := L) hk (show (i : ℤ) - 1 ≤ (i : ℤ) + 2 by omega)
  rw [Int.toNat_of_nonneg (by omega)]

/-- A coordinate in the window of the tile `i` has its tile within one of `i` modulo `k`. -/
lemma resid_axis (hk : 4 ≤ k) (i : ℕ) (t : ZMod L)
    (h : (t - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val < Host.winLen L k i) :
    ∃ m : ℤ, (i : ℤ) - 1 ≤ (Host.tileOf L k t : ℤ) + m * k ∧
      (Host.tileOf L k t : ℤ) + m * k ≤ (i : ℤ) + 1 := by
  have hk0 : 0 < k := by omega
  have hw := resid_winLen (L := L) hk0 i
  set s := Host.tileStart L k ((i : ℤ) - 1) with hs
  set v := (t - (s : ZMod L)).val with hv
  have hvs : s + (v : ℤ) < Host.tileStart L k ((i : ℤ) + 2) := by
    have : (v : ℤ) < Host.winLen L k i := by exact_mod_cast h
    omega
  have ht : (t.val : ℤ) = (s + v) % (L : ℤ) := by
    have h1 : ((s + (v : ℤ) : ℤ) : ZMod L) = t := by
      rw [Int.cast_add, Int.cast_natCast, hv, ZMod.natCast_zmod_val]
      ring
    rw [← h1, ZMod.val_intCast]
  set m := (s + (v : ℤ)) / (L : ℤ) with hm
  have hdiv : (t.val : ℤ) + m * L = s + v := by
    have := Int.mul_ediv_add_emod (s + (v : ℤ)) L
    rw [ht, hm]
    linarith
  obtain ⟨-, ht1, ht2⟩ := Host.tileOf_spec (L := L) (k := k) (by omega) t
  set j := Host.tileOf L k t
  have hv0 : (0 : ℤ) ≤ v := Int.natCast_nonneg v
  refine ⟨m, ?_, ?_⟩
  · by_contra hcon
    have h2 := resid_tileStart_mono (L := L) hk0
      (show (j : ℤ) + 1 + m * k ≤ (i : ℤ) - 1 by omega)
    rw [resid_tileStart_add hk0, ← hs] at h2
    linarith
  · by_contra hcon
    have h2 := resid_tileStart_mono (L := L) hk0 (show (i : ℤ) + 2 ≤ (j : ℤ) + m * k by omega)
    rw [resid_tileStart_add hk0] at h2
    linarith

lemma resid_axis_same (hk : 4 ≤ k) (i : ℕ) (t t' : ZMod L)
    (htt : Host.tileOf L k t' = Host.tileOf L k t)
    (h : (t - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val < Host.winLen L k i) :
    (t' - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val < Host.winLen L k i := by
  have hk0 : 0 < k := by omega
  obtain ⟨m, hm1, hm2⟩ := resid_axis hk i t h
  obtain ⟨-, ht1, ht2⟩ := Host.tileOf_spec (L := L) (k := k) (by omega) t'
  rw [htt] at ht1 ht2
  have hw := resid_winLen (L := L) hk0 i
  have hwL := (Host.winLen_bounds (L := L) hk i).2.2
  set j := Host.tileOf L k t
  set s := Host.tileStart L k ((i : ℤ) - 1) with hs
  have h1 := resid_tileStart_mono (L := L) hk0 hm1
  have h2 := resid_tileStart_mono (L := L) hk0
    (show (j : ℤ) + 1 + m * k ≤ (i : ℤ) + 2 by omega)
  rw [resid_tileStart_add hk0] at h1 h2
  set d : ℤ := (t'.val : ℤ) + m * L - s with hd
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d < Host.winLen L k i := by linarith
  have h3 : t' - (s : ZMod L) = ((d : ℤ) : ZMod L) := by
    rw [hd]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      ZMod.natCast_zmod_val, mul_zero, add_zero]
  have hdL : d < (L : ℤ) := by omega
  have h4 : ((((d : ℤ) : ZMod L)).val : ℤ) = d := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hd0 hdL]
  rw [h3]
  omega

lemma resid_window_tile (hk : 4 ≤ k) (a : ℕ × ℕ) (x y : Site L)
    (h1 : Host.tileOf L k y.1 = Host.tileOf L k x.1)
    (h2 : Host.tileOf L k y.2 = Host.tileOf L k x.2) (h : Host.inWindow L k a x) :
    Host.inWindow L k a y :=
  ⟨resid_axis_same hk a.1 x.1 y.1 h1 h.1, resid_axis_same hk a.2 x.2 y.2 h2 h.2⟩

lemma resid_exists_tile (hk : 4 ≤ k) (x : Site L) : ∃ a : Tl k, InTile L k a x :=
  ⟨(⟨_, (Host.tileOf_spec (L := L) (k := k) (by omega) x.1).1⟩,
    ⟨_, (Host.tileOf_spec (L := L) (k := k) (by omega) x.2).1⟩), rfl, rfl⟩

lemma resid_window_self (hk : 4 ≤ k) {a : Tl k} {x : Site L} (h : InTile L k a x) :
    Host.inWindow L k (ix a) x := by
  have h0 : torusDist x x ≤ 0 := by simp [torusDist, cyclicDist]
  exact Host.window_depth hk (r := 0) (ρ := 0) (x := x) ⟨x, h.1, h.2, h0⟩ (by omega) x h0

omit [NeZero L] in
lemma resid_tile_unique {a b : Tl k} {x : Site L} (ha : InTile L k a x)
    (hb : InTile L k b x) : a = b :=
  Prod.ext (Fin.ext (ha.1.symm.trans hb.1)) (Fin.ext (ha.2.symm.trans hb.2))

open Classical in
/-- A site lies in at most nine windows. -/
lemma resid_card_windows (hk : 4 ≤ k) (x : Site L) :
    (Finset.univ.filter fun a : Tl k => Host.inWindow L k (ix a) x).card ≤ 9 := by
  have hax : ∀ t : ZMod L, (Finset.univ.filter fun i : Fin k =>
      (t - (Host.tileStart L k ((i.val : ℤ) - 1) : ZMod L)).val <
        Host.winLen L k i.val).card ≤ 3 := by
    intro t
    refine le_trans (Finset.card_le_card_of_injOn Fin.val
      (t := (Finset.Icc (-1 : ℤ) 1).image fun d =>
        (((Host.tileOf L k t : ℤ) - d) % (k : ℤ)).toNat) (fun i hi => ?_)
      Fin.val_injective.injOn) (Finset.card_image_le.trans (by simp))
    obtain ⟨m, h1, h2⟩ := resid_axis hk i.val t (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(Host.tileOf L k t : ℤ) + m * k - i.val,
      Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩)
    have h3 : (Host.tileOf L k t : ℤ) - ((Host.tileOf L k t : ℤ) + m * k - i.val) =
        (i.val : ℤ) + (-m) * k := by ring
    have h4 := i.isLt
    rw [h3, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun i : Fin k =>
      (x.1 - (Host.tileStart L k ((i.val : ℤ) - 1) : ZMod L)).val < Host.winLen L k i.val) ×ˢ
      (Finset.univ.filter fun i : Fin k =>
      (x.2 - (Host.tileStart L k ((i.val : ℤ) - 1) : ZMod L)).val < Host.winLen L k i.val))
    fun a ha => ?_) ?_
  · have h := (Finset.mem_filter.1 ha).2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul (hax x.1) (hax x.2)

end Tiles

end Anderson2D.Assign
