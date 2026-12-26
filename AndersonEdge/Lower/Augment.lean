module

public import Anderson2D.TwoGauss.Truncation

/-!
# Added coordinates without random shifts (§40.2)

The columns `P_+` of §40 add `r₀` coordinates to the `n` varied sites. The shifts are zero there,
and `C`, `B` are the compressions of `C_+`, `B_+` to the first `n` coordinates.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge.Lower

/-- A shift on the varied sites, extended by zero to the added coordinates. -/
def padVec {n : ℕ} (r₀ : ℕ) (x : Fin n → ℝ) : Fin (n + r₀) → ℝ := Fin.append x fun _ => 0

/-- A family of lists of varied sites, as lists of the augmented index set. -/
def padLists {n : ℕ} (r₀ : ℕ) (𝒟 : Finset (Finset (Fin n))) : Finset (Finset (Fin (n + r₀))) :=
  𝒟.image fun D => D.map (Fin.castAddEmb r₀)

/-- The compression `C` of `C_+` to the varied sites. -/
def coreC {n r₀ : ℕ} (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Cp.submatrix (Fin.castAdd r₀) (Fin.castAdd r₀)

/-- The columns `B` of `B_+` on the varied sites. -/
def coreB {n r₀ m : ℕ} (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Bp.submatrix id (Fin.castAdd r₀)

/-- The vectors supported on the added coordinates, the range of `f` in (40.2) [eq:D13]. -/
def addedSpace (n r₀ : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin (n + r₀))) where
  carrier := {f | ∀ i : Fin n, f (Fin.castAdd r₀ i) = 0}
  add_mem' hf hg i := by simp [hf i, hg i]
  zero_mem' i := by simp
  smul_mem' c f hf i := by simp [hf i]

/-- The added coordinates have dimension `r₀`. -/
theorem finrank_addedSpace (n r₀ : ℕ) : Module.finrank ℂ (addedSpace n r₀) = r₀ := by
  obtain ⟨g, hg⟩ : ∃ g : addedSpace n r₀ →ₗ[ℂ] (Fin r₀ → ℂ),
      ∀ f j, g f j = f.val (Fin.natAdd n j) :=
    ⟨{ toFun := fun f j => f.val (Fin.natAdd n j)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  have hinj : Function.Injective g := by
    intro f f' h
    refine Subtype.ext (PiLp.ext fun i => ?_)
    induction i using Fin.addCases with
    | left i => rw [f.property i, f'.property i]
    | right j =>
      rw [← hg, ← hg, h]
  have hsur : Function.Surjective g := by
    intro y
    have hmem : WithLp.toLp 2 (Fin.append (fun _ : Fin n => (0 : ℂ)) y) ∈ addedSpace n r₀ :=
      fun i => Fin.append_left (fun _ : Fin n => (0 : ℂ)) y i
    refine ⟨⟨_, hmem⟩, funext fun j => ?_⟩
    rw [hg]
    exact Fin.append_right (fun _ : Fin n => (0 : ℂ)) y j
  have h := (LinearEquiv.ofBijective g ⟨hinj, hsur⟩).finrank_eq
  rwa [Module.finrank_fin_fun] at h

/-- A linear isometry between the domains does not increase a singular value. -/
private theorem augment_sv_comp_le {E E' F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (T : E →ₗ[ℂ] F) (S : E' →ₗ[ℂ] F)
    (U : E' ≃ₗᵢ[ℂ] E) (hS : ∀ x, S x = T (U x)) (i : ℕ) :
    S.singularValues i ≤ T.singularValues i := by
  by_cases hi : Module.finrank ℂ E' ≤ i
  · rw [LinearMap.singularValues_of_finrank_le _ hi]
    exact LinearMap.singularValues_nonneg _ _
  obtain ⟨W, hW, hle⟩ := singularValues_exists_le T i
  have hfin : Module.finrank ℂ (W.map (U.toLinearEquiv.symm : E →ₗ[ℂ] E')) =
      Module.finrank ℂ W := LinearEquiv.finrank_map_eq U.toLinearEquiv.symm W
  have hdim : Module.finrank ℂ E' = Module.finrank ℂ E := U.toLinearEquiv.finrank_eq
  obtain ⟨v, hv, hv0, hge⟩ := singularValues_exists_ge S (k := i) (by omega)
    (W.map (U.toLinearEquiv.symm : E →ₗ[ℂ] E')) (by omega)
  have hUv : U v ∈ W := by
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 hv
    have h : U v = w := by
      rw [← hwv]
      exact U.apply_symm_apply w
    rwa [h]
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hv0)
  calc _ ≤ ‖S v‖ := hge
    _ = ‖T (U v)‖ := by rw [hS]
    _ ≤ T.singularValues i * ‖U v‖ := hle _ hUv
    _ = _ := by rw [U.norm_map]

/-- Reindexing the columns of a matrix by a bijection does not increase a singular value. -/
private theorem augment_sv_submatrix_le {m : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix (Fin m) β ℂ) (e : α ≃ β) (i : ℕ) :
    sv (A.submatrix id e) i ≤ sv A i := by
  have hU : ∀ (x : EuclideanSpace ℂ α) (a : α),
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e x (e a) = x a := by
    intro x a
    rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, e.symm_apply_apply]
  have hT : ∀ x : EuclideanSpace ℂ α, toEuclideanLin (A.submatrix id e) x =
      toEuclideanLin A (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e x) := by
    intro x
    refine PiLp.ext fun j => ?_
    rw [toLpLin_apply, toLpLin_apply]
    change ∑ a, A j (e a) * x a =
      ∑ b, A j b * (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e x) b
    exact Fintype.sum_equiv e _ _ fun a => by rw [hU]
  exact augment_sv_comp_le _ _ _ hT i

/-- Reindexing the columns of a matrix by a bijection keeps the singular values. -/
private theorem augment_sv_submatrix {m : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix (Fin m) β ℂ) (e : α ≃ β) (i : ℕ) :
    sv (A.submatrix id e) i = sv A i := by
  refine le_antisymm (augment_sv_submatrix_le A e i) ?_
  have h := augment_sv_submatrix_le (A.submatrix id e) e.symm i
  have hA : (A.submatrix id e).submatrix id e.symm = A := by
    ext j b
    simp
  rwa [hA] at h

/-- The entries of `M 1_D` are the entries of `M` in the columns of `D`. -/
private theorem augment_mul_incl {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (D : Finset (Fin n))
    (j : Fin m) (a : D) : (M * incl D) j a = M j a.val := by
  simp [Matrix.mul_apply, incl]

/-- The singular values on a list of varied sites do not change under the extension by zero, §40.2.
-/
theorem sv_padList {n r₀ m : ℕ} (M : Matrix (Fin m) (Fin (n + r₀)) ℂ) (D : Finset (Fin n)) (i : ℕ) :
    sv (M * incl (D.map (Fin.castAddEmb r₀))) i = sv (coreB M * incl D) i := by
  have hb : Function.Bijective fun a : D =>
      (⟨Fin.castAddEmb r₀ a.val, Finset.mem_map_of_mem _ a.property⟩ :
        D.map (Fin.castAddEmb r₀)) := by
    constructor
    · intro a b h
      exact Subtype.ext ((Fin.castAddEmb r₀).injective (congrArg Subtype.val h))
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨⟨a, ha⟩, rfl⟩
  have h : coreB M * incl D =
      (M * incl (D.map (Fin.castAddEmb r₀))).submatrix id (Equiv.ofBijective _ hb) := by
    ext j a
    rw [submatrix_apply, augment_mul_incl, augment_mul_incl]
    rfl
  rw [h, augment_sv_submatrix]

/-- The columns `f` of the identity matrix, multiplied from the right. -/
private theorem augment_mul_cols {α β ι : Type*} [Fintype β] [DecidableEq β] (f : α → β)
    (M : Matrix ι β ℂ) : M * (1 : Matrix β β ℂ).submatrix id f = M.submatrix id f := by
  ext i a
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The adjoint of the columns `f` of the identity matrix, multiplied from the left. -/
private theorem augment_cols_conj_mul {α β ι : Type*} [Fintype β] [DecidableEq β] (f : α → β)
    (M : Matrix β ι ℂ) : ((1 : Matrix β β ℂ).submatrix id f)ᴴ * M = M.submatrix f id := by
  ext a i
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The identity has operator norm at most one, also in dimension zero. -/
private theorem augment_norm_one_le (α : Type*) [Fintype α] [DecidableEq α] :
    ‖(1 : Matrix α α ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  simp

/-- A matrix with orthonormal columns has operator norm at most one. -/
private theorem augment_norm_iso_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (E : Matrix β α ℂ) (hE : Eᴴ * E = 1) : ‖E‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self E
  rw [hE] at h
  have h1 := augment_norm_one_le α
  nlinarith [norm_nonneg E]

/-- Factors of norm at most one do not increase the operator norm. -/
private theorem augment_norm_sandwich {a b c d : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] (A : Matrix a b ℂ)
    (X : Matrix b c ℂ) (B : Matrix c d ℂ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖A * X * B‖ ≤ ‖X‖ := by
  calc ‖A * X * B‖ ≤ ‖A * X‖ * ‖B‖ := l2_opNorm_mul _ _
    _ ≤ (‖A‖ * ‖X‖) * ‖B‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ (1 * ‖X‖) * 1 := by gcongr
    _ = ‖X‖ := by rw [one_mul, mul_one]

/-- §40.2, the matrix `J_1 = [[J_F, −J_FD_1], [0, I]]`: a truncated inverse on the varied sites at
the rate `R'` gives one on the augmented space at the rate `R`, with the same rank of the
complementary projection. The norm costs the factor `1 + ‖D_1‖`, `‖D_1‖ ≤ w₀‖C_+‖`. -/
theorem truncGood_augment {n r₀ m k : ℕ} {R R' σ w₀ : ℝ}
    (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ)
    (𝒟 : Finset (Finset (Fin n))) (d x : Fin n → ℝ) (hσ : 0 ≤ σ) (hR' : 0 ≤ R') (hRR : R' ≤ R)
    (hw : ∀ i, |d i + x i| ≤ w₀) (hJ : Real.exp R' * (1 + w₀ * ‖Cp‖) + 1 ≤ Real.exp R)
    (h : TruncGood k R' σ (coreC Cp) (coreB Bp) 𝒟 d x) :
    TruncGood k R σ Cp Bp (padLists r₀ 𝒟) (padVec r₀ d) (padVec r₀ x) := by
  obtain ⟨hx, J, hJn, hJh, hJi, hJk, hJs⟩ := h
  have hR : 0 ≤ R := hR'.trans hRR
  -- the two blocks of coordinates, as columns of the identity
  obtain ⟨E₁, hE₁⟩ : ∃ E : Matrix (Fin (n + r₀)) (Fin n) ℂ,
      E = (1 : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ).submatrix id (Fin.castAdd r₀) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E : Matrix (Fin (n + r₀)) (Fin r₀) ℂ,
      E = (1 : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ).submatrix id (Fin.natAdd n) := ⟨_, rfl⟩
  have h11 : E₁ᴴ * E₁ = 1 := by
    rw [hE₁, augment_cols_conj_mul, submatrix_submatrix]
    exact submatrix_one _ (Fin.castAdd_injective _ _)
  have h22 : E₂ᴴ * E₂ = 1 := by
    rw [hE₂, augment_cols_conj_mul, submatrix_submatrix]
    exact submatrix_one _ (Fin.natAdd_injective _ _)
  have h12 : E₁ᴴ * E₂ = 0 := by
    rw [hE₁, hE₂, augment_cols_conj_mul, submatrix_submatrix]
    ext i j
    have hij : Fin.castAdd r₀ i ≠ Fin.natAdd n j := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp [hij]
  have h21 : E₂ᴴ * E₁ = 0 := by
    have h := congrArg conjTranspose h12
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h
  have hsum : E₁ * E₁ᴴ + E₂ * E₂ᴴ = 1 := by
    have hstar : ∀ (a b : Fin (n + r₀)),
        star ((1 : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) a b) =
          (1 : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) b a := by
      intro a b
      rw [← conjTranspose_apply, conjTranspose_one]
    ext i j
    have h := Fin.sum_univ_add fun a => (1 : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) i a *
      (1 : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) a j
    rw [← Matrix.mul_apply, Matrix.one_mul] at h
    rw [h]
    simp only [hE₁, hE₂, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
      submatrix_apply, hstar]
    exact Eq.refl _
  have nE₁ : ‖E₁‖ ≤ 1 := augment_norm_iso_le E₁ h11
  have nE₂ : ‖E₂‖ ≤ 1 := augment_norm_iso_le E₂ h22
  have nE₁' : ‖E₁ᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose E₁).trans_le nE₁
  have nE₂' : ‖E₂ᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose E₂).trans_le nE₂
  -- the blocks of `C_+`, `B_+` and of the padded shifts
  have hC : coreC Cp = E₁ᴴ * Cp * E₁ := by
    rw [hE₁, augment_cols_conj_mul, augment_mul_cols, submatrix_submatrix]
    rfl
  have hB : coreB Bp = Bp * E₁ := by
    rw [hE₁, augment_mul_cols]
    rfl
  have hpad : padVec r₀ d + padVec r₀ x = padVec r₀ (d + x) := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [padVec]
    | right j => simp [padVec]
  have hr1 : E₁ᴴ * rdiag (padVec r₀ (d + x)) = rdiag (d + x) * E₁ᴴ := by
    rw [hE₁, augment_cols_conj_mul, conjTranspose_submatrix, conjTranspose_one]
    ext i j
    simp only [rdiag, submatrix_apply, id_eq, Matrix.diagonal_mul]
    by_cases hij : Fin.castAdd r₀ i = j
    · subst hij
      rw [id_eq, Matrix.one_apply_eq, mul_one]
      simp [padVec]
    · simp [hij]
  have hr2 : E₂ᴴ * rdiag (padVec r₀ (d + x)) = 0 := by
    rw [hE₂, augment_cols_conj_mul]
    ext i j
    simp [rdiag, padVec, diagonal_apply]
  have hr : rdiag (padVec r₀ (d + x)) = E₁ * rdiag (d + x) * E₁ᴴ := by
    calc rdiag (padVec r₀ (d + x))
        = (E₁ * E₁ᴴ + E₂ * E₂ᴴ) * rdiag (padVec r₀ (d + x)) := by rw [hsum, Matrix.one_mul]
      _ = E₁ * rdiag (d + x) * E₁ᴴ := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc E₂, hr1, hr2, Matrix.mul_zero,
            add_zero, ← Matrix.mul_assoc]
  -- the matrix `D_1`, the matrix `J_1` and the product `J_1 L_1`
  obtain ⟨D₁, hD₁⟩ : ∃ D : Matrix (Fin n) (Fin r₀) ℂ, D = rdiag (d + x) * (E₁ᴴ * Cp * E₂) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin n) (Fin n) ℂ, L = 1 + rdiag (d + x) * coreC Cp := ⟨_, rfl⟩
  rw [← hL] at hJh hJi hJk
  obtain ⟨J₁, hJ₁⟩ : ∃ X : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ,
      X = E₁ * J * E₁ᴴ - E₁ * (J * D₁) * E₂ᴴ + E₂ * E₂ᴴ := ⟨_, rfl⟩
  have hJE : J₁ * E₁ = E₁ * J := by
    rw [hJ₁, Matrix.add_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, h11, h21, Matrix.mul_zero, Matrix.mul_one, sub_zero, add_zero]
  have hsplit : rdiag (d + x) * (E₁ᴴ * Cp) =
      rdiag (d + x) * coreC Cp * E₁ᴴ + D₁ * E₂ᴴ := by
    calc rdiag (d + x) * (E₁ᴴ * Cp)
        = rdiag (d + x) * (E₁ᴴ * Cp) * (E₁ * E₁ᴴ + E₂ * E₂ᴴ) := by rw [hsum, Matrix.mul_one]
      _ = _ := by
          rw [hC, hD₁]
          simp only [Matrix.mul_add, Matrix.mul_assoc]
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ,
      P = E₁ * (J * L) * E₁ᴴ + E₂ * E₂ᴴ := ⟨_, rfl⟩
  have hprod : J₁ * (1 + rdiag (padVec r₀ d + padVec r₀ x) * Cp) = P := by
    have h1 : J₁ * (E₁ * rdiag (d + x) * E₁ᴴ * Cp) = J₁ * E₁ * (rdiag (d + x) * (E₁ᴴ * Cp)) := by
      simp only [Matrix.mul_assoc]
    rw [hpad, hr, Matrix.mul_add, Matrix.mul_one, h1, hJE, hsplit, hP, hL, hJ₁]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hP1 : E₁ᴴ * P = J * L * E₁ᴴ := by
    rw [hP, Matrix.mul_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E₁ᴴ E₁, ← Matrix.mul_assoc E₁ᴴ E₂, h11, h12, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
  have hP2 : E₂ᴴ * P = E₂ᴴ := by
    rw [hP, Matrix.mul_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E₂ᴴ E₁, ← Matrix.mul_assoc E₂ᴴ E₂, h21, h22, Matrix.one_mul,
      Matrix.zero_mul, zero_add]
  have hPh : P.IsHermitian := by
    rw [hP]
    exact (isHermitian_mul_mul_conjTranspose E₁ hJh).add (isHermitian_mul_conjTranspose_self E₂)
  have hPi : P * P = P := by
    have h : P * P = E₁ * (J * L) * (E₁ᴴ * P) + E₂ * (E₂ᴴ * P) := by
      conv_lhs => arg 1; rw [hP]
      simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [h, hP1, hP2, hP, ← Matrix.mul_assoc (E₁ * (J * L)), Matrix.mul_assoc E₁ (J * L), hJi]
  have hker : Module.finrank ℂ (LinearMap.ker (toEuclideanLin P)) ≤
      Module.finrank ℂ (LinearMap.ker (toEuclideanLin (J * L))) := by
    have hmem : ∀ z ∈ LinearMap.ker (toEuclideanLin P),
        toEuclideanLin E₁ᴴ z ∈ LinearMap.ker (toEuclideanLin (J * L)) := by
      intro z hz
      rw [LinearMap.mem_ker] at hz ⊢
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← hP1, toLpLin_mul_same,
        LinearMap.comp_apply, hz, map_zero]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (toEuclideanLin E₁ᴴ).restrict hmem) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, hz⟩ h0
    have h1 : toEuclideanLin E₁ᴴ z = 0 := congrArg Subtype.val h0
    rw [LinearMap.mem_ker] at hz
    have h2 : toEuclideanLin E₂ᴴ z = 0 := by
      rw [← hP2, toLpLin_mul_same, LinearMap.comp_apply, hz, map_zero]
    refine Subtype.ext ?_
    have h3 : toEuclideanLin (E₁ * E₁ᴴ + E₂ * E₂ᴴ) z = z := by
      rw [hsum, toLpLin_one, LinearMap.id_apply]
    rw [map_add, LinearMap.add_apply, toLpLin_mul_same, toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, map_zero, map_zero, add_zero] at h3
    exact h3.symm
  have hnorm : ‖J₁‖ ≤ Real.exp R := by
    have hle : ‖J₁‖ ≤ ‖J‖ + ‖J‖ * ‖D₁‖ + 1 := by
      rw [hJ₁]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact augment_norm_sandwich E₁ J E₁ᴴ nE₁ nE₁'
      · exact (augment_norm_sandwich E₁ (J * D₁) E₂ᴴ nE₁ nE₂').trans (l2_opNorm_mul _ _)
      · calc ‖E₂ * E₂ᴴ‖ ≤ ‖E₂‖ * ‖E₂ᴴ‖ := l2_opNorm_mul _ _
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hJ0 : J = 0 := Subsingleton.elim _ _
      have h0 : ‖J‖ = 0 := by rw [hJ0, norm_zero]
      rw [h0, zero_mul] at hle
      linarith [Real.one_le_exp hR]
    · have hw0 : 0 ≤ w₀ := (abs_nonneg _).trans (hw ⟨0, hn⟩)
      have hv : ‖rdiag (d + x)‖ ≤ w₀ := by
        rw [rdiag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hw0]
        intro i
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hw i
      have hD : ‖D₁‖ ≤ w₀ * ‖Cp‖ := by
        rw [hD₁]
        refine (l2_opNorm_mul _ _).trans (mul_le_mul hv ?_ (norm_nonneg _) hw0)
        exact augment_norm_sandwich E₁ᴴ Cp E₂ nE₁' nE₂
      calc ‖J₁‖ ≤ ‖J‖ * (1 + ‖D₁‖) + 1 := by rw [mul_add, mul_one]; exact hle
        _ ≤ Real.exp R' * (1 + w₀ * ‖Cp‖) + 1 := by gcongr
        _ ≤ Real.exp R := hJ
  refine ⟨fun i => ?_, J₁, hnorm, ?_, ?_, ?_, fun D hD => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [padVec, Fin.append_left]
      refine (hx i).trans (mul_le_mul (mul_le_mul_of_nonneg_left hRR hσ) ?_
        (Nat.cast_nonneg _) (mul_nonneg hσ hR))
      exact_mod_cast Nat.le_add_right n r₀
    | right j =>
      rw [padVec, Fin.append_right, abs_zero]
      positivity
  · rw [hprod]
    exact hPh
  · rw [hprod]
    exact hPi
  · rw [hprod]
    omega
  · obtain ⟨D₀, hD₀, rfl⟩ := Finset.mem_image.1 hD
    have h1 : coreB (Bp * J₁) = coreB Bp * J := by
      have h2 : coreB (Bp * J₁) = Bp * J₁ * E₁ := by
        rw [hE₁, augment_mul_cols]
        rfl
      rw [h2, hB, Matrix.mul_assoc, hJE, ← Matrix.mul_assoc]
    rw [sv_padList, h1]
    exact (Real.exp_le_exp.2 (neg_le_neg hRR)).trans (hJs D₀ hD₀)

end AndersonEdge.Lower
