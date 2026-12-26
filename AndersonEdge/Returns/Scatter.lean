module

public import AndersonEdge.Returns.Elapsed

/-!
# Scattering by one component in coefficients (§§25.6, 42.2)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ}

/-- `B_e² = Wᵗ(Im G)W + ϖ`, the matrix of the form `coeffSq` of (42.5) [eq:L39]. -/
def coeffMat (d : RespData l) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (toC W)ᵀ * ((1 / (2 * Complex.I)) • (d.G - d.Gᴴ)) * toC W + (ϖ : ℂ) • 1

/-- The coefficients `−DWᵗG^be_x` of the source `e_x − ΔG^be_x` of §25.6. -/
def freeCoef (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (W : Matrix (Site l) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x : Site l) : Fin n → ℂ :=
  -((toC D * (toC W)ᵀ * gB d Δ) *ᵥ Pi.single x 1)

/-! ### Euclidean norms of coefficient vectors -/

private theorem scat_nrm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

private theorem scat_nrm_le {ι : Type*} [Fintype ι] (v : ι → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∑ i, ‖v i‖ ^ 2 ≤ c ^ 2) : ‖WithLp.toLp 2 v‖ ≤ c := by
  rw [← scat_nrm_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) hc).1 h

private theorem scat_cs {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h

private theorem scat_dot_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  rw [scat_nrm_sq]
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem scat_adj_dot {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ)
    (u : α → ℂ) (v : β → ℂ) : star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

private theorem scat_adj_norm {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (a : ℝ)
    (ha : 0 ≤ a) (h : ∀ v : β → ℂ, ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (w : α → ℂ) : ‖WithLp.toLp 2 (Mᴴ *ᵥ w)‖ ≤ a * ‖WithLp.toLp 2 w‖ := by
  have h1 : ‖WithLp.toLp 2 (Mᴴ *ᵥ w)‖ ^ 2 ≤
      ‖WithLp.toLp 2 w‖ * (a * ‖WithLp.toLp 2 (Mᴴ *ᵥ w)‖) := by
    have e := (scat_adj_dot M w (Mᴴ *ᵥ w)).symm
    rw [scat_dot_self] at e
    have h2 := scat_cs w (M *ᵥ (Mᴴ *ᵥ w))
    rw [← e, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 (Mᴴ *ᵥ w))) with h0 | h0
  · rw [← h0]
    exact mul_nonneg ha (norm_nonneg _)
  · refine le_of_mul_le_mul_right ?_ h0
    rw [sq] at h1
    exact h1.trans_eq (by ring)

private theorem scat_entry {α β : Type*} [Fintype β] (M : Matrix α β ℂ) (g : ℝ)
    (h : ∀ a b, ‖M a b‖ ≤ g) (y : β → ℂ) (a : α) : ‖(M *ᵥ y) a‖ ≤ g * ∑ b, ‖y b‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)

private theorem scat_entrySum {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (c : ℝ)
    (y : β → ℂ) (hy : ∀ b, ‖y b‖ ≤ c) : ∑ a, ‖(M *ᵥ y) a‖ ≤ (∑ a, ∑ b, ‖M a b‖) * c := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hy b) (norm_nonneg _)

/-! ### The factors `Δ = WDWᵗ` -/

private theorem scat_toC_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem scat_toC_conj {α β : Type*} (A : Matrix α β ℝ) : (toC A)ᴴ = (toC A)ᵀ := by
  ext a b
  simp [toC]

private theorem scat_toC_symm {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    (toC D)ᵀ = toC D := by
  rw [toC, ← transpose_map, hD.eq]

private theorem scat_factor {Δ : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (hW : Factors Δ W D K) :
    Δ = toC W * toC D * (toC W)ᵀ := by
  rw [hW.eq, scat_toC_mul, scat_toC_mul]
  rfl

private theorem scat_herm {Δ : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (hW : Factors Δ W D K) : Δ.IsHermitian := by
  have h : Δ = toC (W * D * Wᵀ) := hW.eq
  rw [h, IsHermitian, scat_toC_conj, toC, ← transpose_map, transpose_mul, transpose_mul,
    transpose_transpose, hW.symm.eq, Matrix.mul_assoc]

/-! ### The resolvent -/

section Resolvent

variable {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}

private theorem scat_imform {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (((1 / (2 * Complex.I)) • (M - Mᴴ)) *ᵥ v) =
      (((star v ⬝ᵥ (M *ᵥ v)).im : ℝ) : ℂ) := by
  have h : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [scat_adj_dot, conjTranspose_conjTranspose, star_dotProduct]
  rw [smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, h, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  push_cast
  field_simp

private theorem scat_base (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    fieldPencil H E d.β d.ν * d.G = 1 ∧ d.G * fieldPencil H E d.β d.ν = 1 := by
  rw [hG]
  exact ⟨mul_nonsing_inv _ hroot.1, nonsing_inv_mul _ hroot.1⟩

private theorem scat_imG (hH : H.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (1 / (2 * Complex.I)) • (d.G - d.Gᴴ) = (Rmat d * d.G)ᴴ * (Rmat d * d.G) := by
  obtain ⟨h1, -⟩ := scat_base hroot hG
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hadj : (fieldPencil H E d.β d.ν)ᴴ - fieldPencil H E d.β d.ν =
      (2 * Complex.I) • diagonal fun a => ((d.β * d.y a : ℝ) : ℂ) := by
    ext a b
    have hab : star (H b a) = H a b := hH.apply a b
    rw [root_pencil_eq]
    simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      star_sub, hab]
    by_cases h : a = b
    · subst h
      simp only [diagonal_apply_eq]
      have e := Complex.sub_conj ((E : ℂ) + (d.β : ℂ) * d.ν a)
      have e2 : ((E : ℂ) + (d.β : ℂ) * d.ν a).im = d.β * d.y a := by simp [RespData.y]
      rw [e2] at e
      rw [Complex.star_def]
      push_cast at e ⊢
      linear_combination e
    · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  have hGP : d.Gᴴ * (fieldPencil H E d.β d.ν)ᴴ = 1 := by
    rw [← conjTranspose_mul, h1, conjTranspose_one]
  have key : d.G - d.Gᴴ =
      d.Gᴴ * ((fieldPencil H E d.β d.ν)ᴴ - fieldPencil H E d.β d.ν) * d.G := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hGP, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hR : (Rmat d)ᴴ * Rmat d = diagonal fun a => ((d.β * d.y a : ℝ) : ℂ) := by
    unfold Rmat
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext a
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ.le (hy a).le)]
  have h2 : (1 / (2 * Complex.I)) * (2 * Complex.I) = 1 := by
    have : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp
  rw [key, hadj, Matrix.mul_smul, Matrix.smul_mul, smul_smul, h2, one_smul, conjTranspose_mul,
    ← hR]
  simp only [Matrix.mul_assoc]

/-- The Ward identity `Im⟨ξ, Gξ⟩ = ‖RGξ‖²`. -/
private theorem scat_ward (hH : H.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (ξ : Site l → ℂ) :
    (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ ξ)‖ ^ 2 := by
  have h := scat_imform d.G ξ
  rw [scat_imG hH hβ hroot hG, ← mulVec_mulVec, scat_adj_dot, conjTranspose_conjTranspose,
    scat_dot_self] at h
  exact_mod_cast h.symm

private theorem scat_gB (hH : H.IsHermitian) (hΔ : Δ.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (fieldPencil H E d.β d.ν + Δ) * gB d Δ = 1 := by
  have h1 : d.G⁻¹ = fieldPencil H E d.β d.ν := by rw [hG, nonsing_inv_nonsing_inv _ hroot.1]
  have h2 : fieldPencil (H + Δ) E d.β d.ν = fieldPencil H E d.β d.ν + Δ := by
    unfold fieldPencil
    abel
  have h3 := root_det_ne_zero (hH.add hΔ) (E := E) hβ (w := d.ν) hroot.2.2
  rw [h2] at h3
  unfold gB
  rw [h1]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h3)

private theorem scat_res (hH : H.IsHermitian) (hΔ : Δ.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    gB d Δ = d.G - d.G * Δ * gB d Δ ∧ gB d Δ = d.G - gB d Δ * Δ * d.G := by
  obtain ⟨h1, h2⟩ := scat_base hroot hG
  have h3 := scat_gB hH hΔ hβ hroot hG
  have h4 := mul_eq_one_comm.1 h3
  constructor
  · have e := congrArg (fun M => d.G * M) h3
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one] at e
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul] at e
    exact eq_sub_of_add_eq e
  · have e := congrArg (fun M => M * d.G) h4
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul] at e
    rw [Matrix.mul_assoc (gB d Δ) (fieldPencil H E d.β d.ν) d.G, h1, Matrix.mul_one] at e
    exact eq_sub_of_add_eq e

end Resolvent

private theorem scat_VJV {α β : Type*} [Fintype α] [Fintype β] (V : Matrix α β ℂ)
    (D : Matrix β β ℂ) (G : Matrix α α ℂ) :
    V * (D - D * Vᵀ * G * V * D) * Vᵀ = V * D * Vᵀ - V * D * Vᵀ * G * (V * D * Vᵀ) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

private theorem scat_BV {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (V : Matrix α β ℂ)
    (D : Matrix β β ℂ) (G : Matrix α α ℂ) :
    (1 - V * D * Vᵀ * G) * (V * D) = V * (D - D * Vᵀ * G * V * D) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]

/-- `Im G^b = (1 − ΔG^b)^* (Im G)(1 − ΔG^b)`, in the form `G^b − G^{b*}`. -/
private theorem scat_sub_adj {α : Type*} [Fintype α] [DecidableEq α] (G Gb Δ : Matrix α α ℂ)
    (hΔ : Δᴴ = Δ) (h : Gb = G - G * Δ * Gb) :
    Gb - Gbᴴ = (1 - Δ * Gb)ᴴ * (G - Gᴴ) * (1 - Δ * Gb) := by
  have hB : Gb = G * (1 - Δ * Gb) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    exact h
  have hBH : Gbᴴ = (1 - Δ * Gb)ᴴ * Gᴴ := by rw [← conjTranspose_mul, ← hB]
  have e₀ : ∀ C : Matrix α α ℂ, Cᴴ * (G - Gᴴ) * C = Cᴴ * (G * C) - Cᴴ * Gᴴ * C := fun C => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have e : (1 - Δ * Gb)ᴴ * (G - Gᴴ) * (1 - Δ * Gb) =
      (1 - Δ * Gb)ᴴ * Gb - Gbᴴ * (1 - Δ * Gb) := by
    rw [e₀, ← hB, ← hBH]
  rw [e, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hΔ]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- The scattering identities of §25.6 and (42.5) [eq:L39] for `Δ = WDWᵗ`: `G^b = G − GWJWᵗG`,
`Im J = −J*B²J`, and `G(e_x − ΔG^be_x) = G^be_x` with
`e_x − ΔG^be_x = srcVec W x (freeCoef …) 1`. -/
theorem scatter_identity {H Δ : Matrix (Site l) (Site l) ℂ} {E K : ℝ} {d : RespData l}
    (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {W : Matrix (Site l) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hW : Factors Δ W D K) :
    gB d Δ = d.G - d.G * toC W * scatJ d Δ W D * (toC W)ᵀ * d.G ∧
      (1 / (2 * Complex.I)) • (scatJ d Δ W D - (scatJ d Δ W D)ᴴ) =
        -((scatJ d Δ W D)ᴴ * coeffMat d 0 W * scatJ d Δ W D) ∧
      ∀ x, srcVec W x (freeCoef d Δ W D x) 1 = Pi.single x 1 - (Δ * gB d Δ) *ᵥ Pi.single x 1 ∧
        d.G *ᵥ srcVec W x (freeCoef d Δ W D x) 1 = gB d Δ *ᵥ Pi.single x 1 := by
  have hΔ : Δ.IsHermitian := scat_herm hW
  obtain ⟨r1, r2⟩ := scat_res hH.1 hΔ hβ hroot hG
  have hfac := scat_factor hW
  have hVJV : toC W * scatJ d Δ W D * (toC W)ᵀ = Δ - Δ * gB d Δ * Δ := by
    rw [scatJ, scat_VJV, ← hfac]
  have e1 : d.G * Δ * gB d Δ = d.G - gB d Δ := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact eq_sub_iff_add_eq.1 r1
  have e2 : gB d Δ * Δ * d.G = d.G - gB d Δ := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact eq_sub_iff_add_eq.1 r2
  have hVc : (toC W)ᴴ = (toC W)ᵀ := scat_toC_conj W
  have hVt : ((toC W)ᵀ)ᴴ = toC W := by rw [← hVc, conjTranspose_conjTranspose]
  have hDc : (toC D)ᴴ = toC D := by rw [scat_toC_conj, scat_toC_symm hW.symm]
  refine ⟨?_, ?_, fun x => ?_⟩
  · have p1 : d.G * toC W * scatJ d Δ W D * (toC W)ᵀ * d.G = d.G - gB d Δ := by
      have e : d.G * toC W * scatJ d Δ W D * (toC W)ᵀ * d.G =
          d.G * (toC W * scatJ d Δ W D * (toC W)ᵀ) * d.G := by simp only [Matrix.mul_assoc]
      have e' : d.G * (Δ * gB d Δ * Δ) * d.G = (d.G * Δ * gB d Δ) * Δ * d.G := by
        simp only [Matrix.mul_assoc]
      rw [e, hVJV, Matrix.mul_sub, Matrix.sub_mul, e', e1, Matrix.sub_mul, Matrix.sub_mul, e2]
      abel
    rw [p1]
    abel
  · have hJsub : scatJ d Δ W D - (scatJ d Δ W D)ᴴ =
        -((toC D * (toC W)ᵀ) * (gB d Δ - (gB d Δ)ᴴ) * (toC W * toC D)) := by
      rw [scatJ, conjTranspose_sub]
      simp only [conjTranspose_mul, hVt, hVc, hDc, Matrix.mul_assoc, Matrix.mul_sub,
        Matrix.sub_mul]
      abel
    have hBV : (1 - Δ * gB d Δ) * (toC W * toC D) = toC W * scatJ d Δ W D := by
      have h := scat_BV (toC W) (toC D) (gB d Δ)
      rw [← hfac] at h
      exact h
    have h5 : toC D * (toC W)ᵀ * (1 - Δ * gB d Δ)ᴴ = (scatJ d Δ W D)ᴴ * (toC W)ᵀ := by
      have h := congrArg conjTranspose hBV
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hVc, hDc] at h
      exact h
    have hsub := scat_sub_adj d.G (gB d Δ) Δ hΔ.eq r1
    have hco : coeffMat d 0 W = (toC W)ᵀ * ((1 / (2 * Complex.I)) • (d.G - d.Gᴴ)) * toC W := by
      simp [coeffMat]
    have e : toC D * (toC W)ᵀ * ((1 - Δ * gB d Δ)ᴴ * (d.G - d.Gᴴ) * (1 - Δ * gB d Δ)) *
          (toC W * toC D) =
        (scatJ d Δ W D)ᴴ * ((toC W)ᵀ * (d.G - d.Gᴴ) * toC W) * scatJ d Δ W D := by
      calc _ = (toC D * (toC W)ᵀ * (1 - Δ * gB d Δ)ᴴ) * (d.G - d.Gᴴ) *
            ((1 - Δ * gB d Δ) * (toC W * toC D)) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [h5, hBV]
          simp only [Matrix.mul_assoc]
    rw [hJsub, smul_neg, hco, hsub, e]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  · have h6 : srcVec W x (freeCoef d Δ W D x) 1 =
        Pi.single x 1 - (Δ * gB d Δ) *ᵥ Pi.single x 1 := by
      have e : toC W * (toC D * (toC W)ᵀ * gB d Δ) = Δ * gB d Δ := by
        have e' : toC W * (toC D * (toC W)ᵀ * gB d Δ) = toC W * toC D * (toC W)ᵀ * gB d Δ := by
          simp only [Matrix.mul_assoc]
        rw [e', ← hfac]
      unfold srcVec freeCoef
      rw [mulVec_neg, mulVec_mulVec, e, neg_add_eq_sub]
    refine ⟨h6, ?_⟩
    rw [h6, mulVec_sub, mulVec_mulVec, ← sub_mulVec, ← Matrix.mul_assoc, ← r1]

/-! ### The form `B_e² = AᴴA + ϖ` -/

/-- `‖AJAᴴ‖ ≤ 1` from `Im J = −J*AᴴAJ`. -/
private theorem scat_AJA {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ)
    (J : Matrix β β ℂ) (hJ : (1 / (2 * Complex.I)) • (J - Jᴴ) = -(Jᴴ * (Aᴴ * A) * J))
    (w : α → ℂ) : ‖WithLp.toLp 2 ((A * J * Aᴴ) *ᵥ w)‖ ≤ ‖WithLp.toLp 2 w‖ := by
  set u := Aᴴ *ᵥ w with hu
  set v := A *ᵥ (J *ᵥ u) with hv
  have hv' : (A * J * Aᴴ) *ᵥ w = v := by rw [hv, hu, mulVec_mulVec, mulVec_mulVec]
  have h1 := scat_imform J u
  rw [hJ] at h1
  have h2 : star u ⬝ᵥ (-(Jᴴ * (Aᴴ * A) * J) *ᵥ u) = -(star v ⬝ᵥ v) := by
    rw [neg_mulVec, dotProduct_neg]
    congr 1
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, scat_adj_dot,
      conjTranspose_conjTranspose, scat_adj_dot, conjTranspose_conjTranspose]
  have h4 : (star u ⬝ᵥ (J *ᵥ u)).im = -‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [h2, scat_dot_self] at h1
    exact_mod_cast h1.symm
  have h5 : star u ⬝ᵥ (J *ᵥ u) = star w ⬝ᵥ v := by
    rw [hv, scat_adj_dot A w]
  have h3 : ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 v‖ := by
    have h6 : ‖WithLp.toLp 2 v‖ ^ 2 = -(star w ⬝ᵥ v).im := by rw [← h5, h4, neg_neg]
    rw [h6]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (scat_cs w v))
  rw [hv']
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 v)) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · rw [sq] at h3
    exact le_of_mul_le_mul_right h3 h0

/-- The form bound of `M J M`, `M = AᴴA + ϖ`, by the norms `‖Az‖² + ϖ‖z‖²`. -/
private theorem scat_form {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) (J : Matrix β β ℂ)
    (hJ : (1 / (2 * Complex.I)) • (J - Jᴴ) = -(Jᴴ * (Aᴴ * A) * J))
    (ϖ a j : ℝ) (hϖ : 0 ≤ ϖ) (ha : 0 ≤ a) (hj : 0 ≤ j)
    (hA : ∀ z : β → ℂ, ‖WithLp.toLp 2 (A *ᵥ z)‖ ≤ a * ‖WithLp.toLp 2 z‖)
    (hJn : ∀ z : β → ℂ, ‖WithLp.toLp 2 (J *ᵥ z)‖ ≤ j * ‖WithLp.toLp 2 z‖)
    (h1 : Real.sqrt ϖ * a * j ≤ 1) (h2 : ϖ * j ≤ 1) (v v' : β → ℂ) :
    ‖star v' ⬝ᵥ (((Aᴴ * A + (ϖ : ℂ) • 1) * J * (Aᴴ * A + (ϖ : ℂ) • 1)) *ᵥ v)‖ ≤
      2 * Real.sqrt (‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 v‖ ^ 2) *
        Real.sqrt (‖WithLp.toLp 2 (A *ᵥ v')‖ ^ 2 + ϖ * ‖WithLp.toLp 2 v'‖ ^ 2) := by
  set M := Aᴴ * A + (ϖ : ℂ) • 1 with hM
  have hMh : Mᴴ = M := by
    rw [hM, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hMv : ∀ z : β → ℂ, M *ᵥ z = Aᴴ *ᵥ (A *ᵥ z) + (ϖ : ℂ) • z := fun z => by
    rw [hM, add_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]
  have e0 : star v' ⬝ᵥ ((M * J * M) *ᵥ v) = star (M *ᵥ v') ⬝ᵥ (J *ᵥ (M *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, scat_adj_dot, hMh]
  have e1 : star (M *ᵥ v') ⬝ᵥ (J *ᵥ (M *ᵥ v)) =
      star (Aᴴ *ᵥ (A *ᵥ v')) ⬝ᵥ (J *ᵥ (Aᴴ *ᵥ (A *ᵥ v))) +
      (ϖ : ℂ) * (star (Aᴴ *ᵥ (A *ᵥ v')) ⬝ᵥ (J *ᵥ v)) +
      (ϖ : ℂ) * (star v' ⬝ᵥ (J *ᵥ (Aᴴ *ᵥ (A *ᵥ v)))) +
      (ϖ : ℂ) * (ϖ : ℂ) * (star v' ⬝ᵥ (J *ᵥ v)) := by
    rw [hMv v, hMv v', star_add, star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_add,
      mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  have hs : Real.sqrt ϖ ^ 2 = ϖ := Real.sq_sqrt hϖ
  have hs0 := Real.sqrt_nonneg ϖ
  have hsum : ∀ y z : ℝ, y + Real.sqrt ϖ * z ≤
      Real.sqrt 2 * Real.sqrt (y ^ 2 + ϖ * z ^ 2) := fun y z => by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have e : ϖ * z ^ 2 = (Real.sqrt ϖ * z) ^ 2 := by rw [mul_pow, hs]
    rw [e]
    nlinarith [sq_nonneg (y - Real.sqrt ϖ * z)]
  set s := Real.sqrt ϖ
  set x := ‖WithLp.toLp 2 (A *ᵥ v)‖ with hx
  set x' := ‖WithLp.toLp 2 (A *ᵥ v')‖ with hx'
  set p := ‖WithLp.toLp 2 v‖ with hp
  set p' := ‖WithLp.toLp 2 v'‖ with hp'
  have x0 : 0 ≤ x := norm_nonneg _
  have x0' : 0 ≤ x' := norm_nonneg _
  have p0 : 0 ≤ p := norm_nonneg _
  have p0' : 0 ≤ p' := norm_nonneg _
  have b1 : ‖star (Aᴴ *ᵥ (A *ᵥ v')) ⬝ᵥ (J *ᵥ (Aᴴ *ᵥ (A *ᵥ v)))‖ ≤ x' * x := by
    have e : star (Aᴴ *ᵥ (A *ᵥ v')) ⬝ᵥ (J *ᵥ (Aᴴ *ᵥ (A *ᵥ v))) =
        star (A *ᵥ v') ⬝ᵥ ((A * J * Aᴴ) *ᵥ (A *ᵥ v)) := by
      rw [← scat_adj_dot, mulVec_mulVec, mulVec_mulVec]
    rw [e]
    exact (scat_cs _ _).trans (mul_le_mul_of_nonneg_left (scat_AJA A J hJ _) x0')
  have hAH : ∀ w : α → ℂ, ‖WithLp.toLp 2 (Aᴴ *ᵥ w)‖ ≤ a * ‖WithLp.toLp 2 w‖ :=
    scat_adj_norm A a ha hA
  have b2 : ϖ * ‖star (Aᴴ *ᵥ (A *ᵥ v')) ⬝ᵥ (J *ᵥ v)‖ ≤ x' * (s * p) := by
    have h : ‖star (Aᴴ *ᵥ (A *ᵥ v')) ⬝ᵥ (J *ᵥ v)‖ ≤ a * x' * (j * p) :=
      (scat_cs _ _).trans (mul_le_mul (hAH _) (hJn v) (norm_nonneg _) (mul_nonneg ha x0'))
    calc _ ≤ ϖ * (a * x' * (j * p)) := mul_le_mul_of_nonneg_left h hϖ
      _ = s * a * j * (x' * (s * p)) := by linear_combination (-(a * x' * j * p)) * hs
      _ ≤ 1 * (x' * (s * p)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := one_mul _
  have b3 : ϖ * ‖star v' ⬝ᵥ (J *ᵥ (Aᴴ *ᵥ (A *ᵥ v)))‖ ≤ x * (s * p') := by
    have h : ‖star v' ⬝ᵥ (J *ᵥ (Aᴴ *ᵥ (A *ᵥ v)))‖ ≤ p' * (j * (a * x)) :=
      (scat_cs _ _).trans (mul_le_mul_of_nonneg_left
        ((hJn _).trans (mul_le_mul_of_nonneg_left (hAH _) hj)) p0')
    calc _ ≤ ϖ * (p' * (j * (a * x))) := mul_le_mul_of_nonneg_left h hϖ
      _ = s * a * j * (x * (s * p')) := by linear_combination (-(a * x * j * p')) * hs
      _ ≤ 1 * (x * (s * p')) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := one_mul _
  have b4 : ϖ * ϖ * ‖star v' ⬝ᵥ (J *ᵥ v)‖ ≤ (s * p) * (s * p') := by
    have h : ‖star v' ⬝ᵥ (J *ᵥ v)‖ ≤ p' * (j * p) :=
      (scat_cs _ _).trans (mul_le_mul_of_nonneg_left (hJn v) p0')
    calc _ ≤ ϖ * ϖ * (p' * (j * p)) := mul_le_mul_of_nonneg_left h (mul_nonneg hϖ hϖ)
      _ = ϖ * j * (ϖ * (p * p')) := by ring
      _ ≤ 1 * (ϖ * (p * p')) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by linear_combination (-(p * p')) * hs
  have hn : ‖(ϖ : ℂ)‖ = ϖ := by rw [Complex.norm_real, Real.norm_of_nonneg hϖ]
  rw [e0, e1]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hn]
  have q : (x + s * p) * (x' + s * p') ≤
      (Real.sqrt 2 * Real.sqrt (x ^ 2 + ϖ * p ^ 2)) *
        (Real.sqrt 2 * Real.sqrt (x' ^ 2 + ϖ * p' ^ 2)) :=
    mul_le_mul (hsum x p) (hsum x' p') (by positivity) (by positivity)
  have e2 : (Real.sqrt 2 * Real.sqrt (x ^ 2 + ϖ * p ^ 2)) *
        (Real.sqrt 2 * Real.sqrt (x' ^ 2 + ϖ * p' ^ 2)) =
      2 * Real.sqrt (x ^ 2 + ϖ * p ^ 2) * Real.sqrt (x' ^ 2 + ϖ * p' ^ 2) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num), mul_assoc]
  nlinarith

/-- The dual form of the bound: a vector `p` with `|⟨z, p⟩| ≤ c‖B_e z‖` has `‖B_e Jp‖ ≤ 2c`. -/
private theorem scat_dual {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) (J : Matrix β β ℂ) (ϖ c : ℝ) (hϖ : 0 < ϖ) (hc : 0 ≤ c)
    (hf : ∀ v v' : β → ℂ,
      ‖star v' ⬝ᵥ (((Aᴴ * A + (ϖ : ℂ) • 1) * J * (Aᴴ * A + (ϖ : ℂ) • 1)) *ᵥ v)‖ ≤
        2 * Real.sqrt (‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 v‖ ^ 2) *
          Real.sqrt (‖WithLp.toLp 2 (A *ᵥ v')‖ ^ 2 + ϖ * ‖WithLp.toLp 2 v'‖ ^ 2))
    (p : β → ℂ)
    (hp : ∀ z : β → ℂ, ‖star z ⬝ᵥ p‖ ≤
      c * Real.sqrt (‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 z‖ ^ 2)) :
    Real.sqrt (‖WithLp.toLp 2 (A *ᵥ (J *ᵥ p))‖ ^ 2 + ϖ * ‖WithLp.toLp 2 (J *ᵥ p)‖ ^ 2) ≤
      2 * c := by
  set M := Aᴴ * A + (ϖ : ℂ) • 1 with hM
  have hMh : Mᴴ = M := by
    rw [hM, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hq : ∀ z : β → ℂ, star z ⬝ᵥ (M *ᵥ z) =
      ((‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [hM, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_add,
      dotProduct_smul, scat_adj_dot, conjTranspose_conjTranspose, scat_dot_self, scat_dot_self,
      smul_eq_mul]
    push_cast
    ring
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h := hq v
    rw [hv, dotProduct_zero] at h
    have h' : (‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 v‖ ^ 2 : ℝ) = 0 := by
      exact_mod_cast h.symm
    have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 0 := by
      have h2 := sq_nonneg ‖WithLp.toLp 2 (A *ᵥ v)‖
      have h3 := sq_nonneg ‖WithLp.toLp 2 v‖
      nlinarith
    apply hv0
    rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1
    exact (WithLp.toLp_eq_zero 2).1 h1
  set u := M⁻¹ *ᵥ p with hu
  have hMu : M *ᵥ u = p := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  set q : (β → ℂ) → ℝ := fun z => ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 z‖ ^ 2
    with hqd
  have q0 : ∀ z, 0 ≤ q z := fun z => by positivity
  have hsq : ∀ z, Real.sqrt (q z) ^ 2 = q z := fun z => Real.sq_sqrt (q0 z)
  have hu1 : Real.sqrt (q u) ≤ c := by
    have h : q u ≤ c * Real.sqrt (q u) := by
      have h := hp u
      rw [← hMu, hq u, Complex.norm_real, Real.norm_of_nonneg (q0 u)] at h
      exact h
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (q u)) with h0 | h0
    · rw [← h0]
      exact hc
    · rw [← hsq u, sq, Real.sqrt_mul_self (Real.sqrt_nonneg _)] at h
      exact le_of_mul_le_mul_right h h0
  have h := hf u (J *ᵥ p)
  have e : star (J *ᵥ p) ⬝ᵥ ((M * J * M) *ᵥ u) = ((q (J *ᵥ p) : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, hMu, ← mulVec_mulVec, hq]
  rw [e, Complex.norm_real, Real.norm_of_nonneg (q0 _)] at h
  change Real.sqrt (q (J *ᵥ p)) ≤ 2 * c
  have h' : q (J *ᵥ p) ≤ 2 * Real.sqrt (q u) * Real.sqrt (q (J *ᵥ p)) := h
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (q (J *ᵥ p))) with h0 | h0
  · rw [← h0]
    linarith
  · rw [← hsq (J *ᵥ p), sq, Real.sqrt_mul_self (Real.sqrt_nonneg _)] at h'
    exact (le_of_mul_le_mul_right h' h0).trans (by linarith)

/-- `‖B_e z‖` as the norm of one vector. -/
private theorem scat_qnorm {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ) (z : β → ℂ) :
    Real.sqrt (‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 z‖ ^ 2) =
      ‖WithLp.toLp 2 (Sum.elim (A *ᵥ z) ((Real.sqrt ϖ : ℂ) • z))‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (Sum.elim (A *ᵥ z) ((Real.sqrt ϖ : ℂ) • z))))]
  congr 1
  rw [scat_nrm_sq, scat_nrm_sq, scat_nrm_sq, Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hϖ]

private theorem scat_qsum {α β ι : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ) (s : Finset ι) (c : ι → ℂ) (f : ι → β → ℂ) :
    Real.sqrt (‖WithLp.toLp 2 (A *ᵥ ∑ i ∈ s, c i • f i)‖ ^ 2 +
        ϖ * ‖WithLp.toLp 2 (∑ i ∈ s, c i • f i)‖ ^ 2) ≤
      ∑ i ∈ s, ‖c i‖ *
        Real.sqrt (‖WithLp.toLp 2 (A *ᵥ f i)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 (f i)‖ ^ 2) := by
  simp only [scat_qnorm A hϖ]
  have e : WithLp.toLp 2 (Sum.elim (A *ᵥ ∑ i ∈ s, c i • f i)
        ((Real.sqrt ϖ : ℂ) • ∑ i ∈ s, c i • f i)) =
      ∑ i ∈ s, c i • WithLp.toLp 2 (Sum.elim (A *ᵥ f i) ((Real.sqrt ϖ : ℂ) • f i)) := by
    simp only [← WithLp.toLp_smul, ← WithLp.toLp_sum]
    congr 1
    have h : A *ᵥ ∑ i ∈ s, c i • f i = ∑ i ∈ s, c i • (A *ᵥ f i) := by
      rw [mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => mulVec_smul _ _ _
    rw [h]
    ext (a | b)
    · simp [Finset.sum_apply]
    · simp [Finset.sum_apply, Finset.mul_sum, mul_left_comm]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]

/-! ### The bounds of the factors -/

section Factor

variable {Δ : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin n) ℝ}
  {D : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}

/-- `‖Wz‖₁ ≤ √K‖z‖`. -/
private theorem scat_W_l1 (hW : Factors Δ W D K) (z : Fin n → ℂ) :
    ∑ x, ‖(toC W *ᵥ z) x‖ ≤ Real.sqrt K * ‖WithLp.toLp 2 z‖ := by
  have h1 : ∑ x, ‖(toC W *ᵥ z) x‖ ≤ ∑ j, (∑ x, |W x j|) * ‖z j‖ := by
    calc _ ≤ ∑ x, ∑ j, |W x j| * ‖z j‖ := by
          refine Finset.sum_le_sum fun x _ => ?_
          change ‖∑ j, toC W x j * z j‖ ≤ _
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          simp [toC]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  refine mul_le_mul (Real.sqrt_le_sqrt hW.cols_le) (le_of_eq ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  rw [← scat_nrm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem scat_WT (hW : Factors Δ W D K) (hK : 0 ≤ K) (u : Site l → ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hu : ∀ a, ‖u a‖ ≤ c) :
    ‖WithLp.toLp 2 ((toC W)ᵀ *ᵥ u)‖ ≤ Real.sqrt K * c := by
  refine scat_nrm_le _ _ (mul_nonneg (Real.sqrt_nonneg _) hc) ?_
  have h1 : ∀ j, ‖((toC W)ᵀ *ᵥ u) j‖ ≤ (∑ x, |W x j|) * c := fun j => by
    change ‖∑ x, toC W x j * u x‖ ≤ _
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    refine mul_le_mul (le_of_eq (by simp [toC])) (hu x) (norm_nonneg _) (abs_nonneg _)
  calc ∑ j, ‖((toC W)ᵀ *ᵥ u) j‖ ^ 2 ≤ ∑ j, ((∑ x, |W x j|) * c) ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2
    _ = (∑ j, (∑ x, |W x j|) ^ 2) * c ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
    _ ≤ K * c ^ 2 := mul_le_mul_of_nonneg_right hW.cols_le (sq_nonneg _)
    _ = (Real.sqrt K * c) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK]

private theorem scat_D (hW : Factors Δ W D K) (hK : 0 ≤ K) (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 (toC D *ᵥ v)‖ ≤ K * ‖WithLp.toLp 2 v‖ := by
  refine scat_nrm_le _ _ (mul_nonneg hK (norm_nonneg _)) ?_
  have hre : ∀ i, ((toC D *ᵥ v) i).re = (D *ᵥ fun j => (v j).re) i := fun i => by
    simp [toC, mulVec, dotProduct, Complex.re_sum]
  have him : ∀ i, ((toC D *ᵥ v) i).im = (D *ᵥ fun j => (v j).im) i := fun i => by
    simp [toC, mulVec, dotProduct, Complex.im_sum]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [mul_pow, scat_nrm_sq]
  simp only [hsq, hre, him, Finset.sum_add_distrib, mul_add]
  exact add_le_add (hW.coeff_le _) (hW.coeff_le _)

/-- `‖J‖ ≤ K + MK³` when the entries of `G^b` are at most `M`. -/
private theorem scat_Jnorm {d : RespData l} (hW : Factors Δ W D K) (hK : 0 ≤ K) {M : ℝ}
    (hM : 0 ≤ M) (hgB : ∀ a b, ‖gB d Δ a b‖ ≤ M) (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ v)‖ ≤ (K + M * K ^ 3) * ‖WithLp.toLp 2 v‖ := by
  have hy1 := scat_D hW hK v
  have hJ : scatJ d Δ W D *ᵥ v = toC D *ᵥ v -
      toC D *ᵥ ((toC W)ᵀ *ᵥ (gB d Δ *ᵥ (toC W *ᵥ (toC D *ᵥ v)))) := by
    rw [scatJ, sub_mulVec]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  set y := toC D *ᵥ v with hy
  have h1 : ∑ x, ‖(toC W *ᵥ y) x‖ ≤ Real.sqrt K * ‖WithLp.toLp 2 y‖ := scat_W_l1 hW y
  have h2 : ∀ a, ‖(gB d Δ *ᵥ (toC W *ᵥ y)) a‖ ≤ M * (Real.sqrt K * ‖WithLp.toLp 2 y‖) := fun a =>
    (scat_entry _ M hgB _ a).trans (mul_le_mul_of_nonneg_left h1 hM)
  have h3 := scat_WT hW hK _ _
    (mul_nonneg hM (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) h2
  have h4 : Real.sqrt K * (M * (Real.sqrt K * ‖WithLp.toLp 2 y‖)) =
      M * K * ‖WithLp.toLp 2 y‖ := by
    have := Real.mul_self_sqrt hK
    linear_combination (M * ‖WithLp.toLp 2 y‖) * this
  rw [h4] at h3
  have h5 := scat_D hW hK ((toC W)ᵀ *ᵥ (gB d Δ *ᵥ (toC W *ᵥ y)))
  rw [hJ, WithLp.toLp_sub]
  refine (norm_sub_le _ _).trans ?_
  have h6 : ‖WithLp.toLp 2 (toC D *ᵥ ((toC W)ᵀ *ᵥ (gB d Δ *ᵥ (toC W *ᵥ y))))‖ ≤
      K * (M * K * (K * ‖WithLp.toLp 2 v‖)) :=
    h5.trans (mul_le_mul_of_nonneg_left
      (h3.trans (mul_le_mul_of_nonneg_left hy1 (mul_nonneg hM hK))) hK)
  exact (add_le_add hy1 h6).trans_eq (by ring)

/-- `‖DWᵗG^be_x‖ ≤ K^{3/2}M`. -/
private theorem scat_free {d : RespData l} (hW : Factors Δ W D K) (hK : 0 ≤ K) {M : ℝ}
    (hM : 0 ≤ M) (hgB : ∀ a b, ‖gB d Δ a b‖ ≤ M) (x : Site l) :
    ‖WithLp.toLp 2 (freeCoef d Δ W D x)‖ ≤ K * (Real.sqrt K * M) := by
  have h1 : freeCoef d Δ W D x = -(toC D *ᵥ ((toC W)ᵀ *ᵥ (gB d Δ *ᵥ Pi.single x 1))) := by
    unfold freeCoef
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, WithLp.toLp_neg, norm_neg]
  have h2 : ∀ a, ‖(gB d Δ *ᵥ Pi.single x 1) a‖ ≤ M := fun a => by
    rw [mulVec_single_one]
    exact hgB a x
  exact (scat_D hW hK _).trans (mul_le_mul_of_nonneg_left (scat_WT hW hK _ M hM h2) hK)

end Factor

/-! ### The norm form of `coeffMat` -/

private theorem scat_coeffMat {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hH : H.IsHermitian) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ) :
    coeffMat d ϖ W =
      (Rmat d * d.G * toC W)ᴴ * (Rmat d * d.G * toC W) + (ϖ : ℂ) • 1 := by
  unfold coeffMat
  rw [scat_imG hH hβ hroot hG, conjTranspose_mul (Rmat d * d.G), scat_toC_conj]
  simp only [Matrix.mul_assoc]

private theorem scat_coeffSq {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hH : H.IsHermitian) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ)
    (z : Fin n → ℂ) :
    coeffSq d ϖ W z = ‖WithLp.toLp 2 ((Rmat d * d.G * toC W) *ᵥ z)‖ ^ 2 +
      ϖ * ‖WithLp.toLp 2 z‖ ^ 2 := by
  unfold coeffSq
  rw [scat_ward hH hβ hroot hG, scat_nrm_sq z, mulVec_mulVec]

/-- The two bounds of (42.5) [eq:L39] from the entry bounds of `G` and of `G^b`. -/
private theorem scat_norm_core {H Δ : Matrix (Site l) (Site l) ℂ} {E K g M jj ϖ : ℝ}
    {d : RespData l} (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {W : Matrix (Site l) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hW : Factors Δ W D K) (hK : 0 ≤ K) (hKg : K ≤ g)
    (hg : 1 ≤ g) (hGg : ∀ a b, ‖d.G a b‖ ≤ g) (hM : 0 ≤ M) (hgB : ∀ a b, ‖gB d Δ a b‖ ≤ M)
    (hjj : K + M * K ^ 3 ≤ jj) (hϖ : 0 ≤ ϖ) (h1 : Real.sqrt ϖ * g * jj ≤ 1)
    (h2 : ϖ * jj ≤ 1) :
    (∀ v : Fin n → ℂ, ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ v)‖ ≤ jj * ‖WithLp.toLp 2 v‖) ∧
      ∀ v v' : Fin n → ℂ,
        ‖star v' ⬝ᵥ ((coeffMat d ϖ W * scatJ d Δ W D * coeffMat d ϖ W) *ᵥ v)‖ ≤
          2 * Real.sqrt (coeffSq d ϖ W v) * Real.sqrt (coeffSq d ϖ W v') := by
  have hJn : ∀ v : Fin n → ℂ,
      ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ v)‖ ≤ jj * ‖WithLp.toLp 2 v‖ := fun v =>
    (scat_Jnorm hW hK hM hgB v).trans (mul_le_mul_of_nonneg_right hjj (norm_nonneg _))
  refine ⟨hJn, fun v v' => ?_⟩
  have hJid := (scatter_identity hH hβ hroot hG hW).2.1
  have hco0 : coeffMat d 0 W = (Rmat d * d.G * toC W)ᴴ * (Rmat d * d.G * toC W) := by
    rw [scat_coeffMat hH.1 hβ hroot hG]
    simp
  rw [hco0] at hJid
  have hA : ∀ z : Fin n → ℂ,
      ‖WithLp.toLp 2 ((Rmat d * d.G * toC W) *ᵥ z)‖ ≤ g * ‖WithLp.toLp 2 z‖ := fun z => by
    have hw := scat_ward hH.1 hβ hroot hG (toC W *ᵥ z)
    rw [mulVec_mulVec z (Rmat d * d.G)] at hw
    have hl1 := scat_W_l1 hW z
    have h3 : ‖star (toC W *ᵥ z) ⬝ᵥ (d.G *ᵥ (toC W *ᵥ z))‖ ≤
        g * (∑ x, ‖(toC W *ᵥ z) x‖) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have h4 : ∀ a ∈ Finset.univ, ‖star (toC W *ᵥ z) a * (d.G *ᵥ (toC W *ᵥ z)) a‖ ≤
          ‖(toC W *ᵥ z) a‖ * (g * ∑ x, ‖(toC W *ᵥ z) x‖) := fun a _ => by
        rw [norm_mul, Pi.star_apply, norm_star]
        exact mul_le_mul_of_nonneg_left (scat_entry _ g hGg _ a) (norm_nonneg _)
      refine (Finset.sum_le_sum h4).trans_eq ?_
      rw [← Finset.sum_mul]
      ring
    have h5 : (∑ x, ‖(toC W *ᵥ z) x‖) ^ 2 ≤ g * ‖WithLp.toLp 2 z‖ ^ 2 := by
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hl1 2).trans ?_
      rw [mul_pow, Real.sq_sqrt hK]
      exact mul_le_mul_of_nonneg_right hKg (sq_nonneg _)
    have h6 : ‖WithLp.toLp 2 ((Rmat d * d.G * toC W) *ᵥ z)‖ ^ 2 ≤
        (g * ‖WithLp.toLp 2 z‖) ^ 2 := by
      rw [← hw]
      refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (h3.trans ?_))
      refine (mul_le_mul_of_nonneg_left h5 (by linarith)).trans_eq (by ring)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).1 h6
  rw [scat_coeffMat hH.1 hβ hroot hG, scat_coeffSq hH.1 hβ hroot hG,
    scat_coeffSq hH.1 hβ hroot hG]
  exact scat_form _ _ hJid ϖ g jj hϖ (by linarith) (le_trans (by positivity) hjj) hA hJn h1 h2
    v v'

/-! ### The sizes under the hypotheses of a return -/

/-- `t > 0`, `u^{C_pol} ≤ e^{αt}`, `100αt ≤ τt` and `200τt ≤ bt`. -/
private theorem scat_rows {k : ℕ} {b τ α u Cpol C₀ t : ℝ} (h : TestExp k b τ α) (hu : 1 ≤ u)
    (hC : 0 < Cpol) (h0 : 1 ≤ C₀) (h1 : Cpol ≤ C₀)
    (h2 : C₀ * Real.log (Real.exp 1 * u) ≤ α * t) :
    0 < t ∧ C₀ ≤ α * t ∧ 1 ≤ u ^ Cpol ∧ u ^ Cpol ≤ Real.exp (α * t) ∧
      100 * (α * t) ≤ τ * t ∧ 200 * (τ * t) ≤ b * t := by
  have hlog : Real.log (Real.exp 1 * u) = 1 + Real.log u := by
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  rw [hlog] at h2
  have h3 : C₀ ≤ α * t := le_trans (by nlinarith) h2
  have h4 : 0 < α * t := lt_of_lt_of_le (by linarith) h3
  have ht : 0 < t := pos_of_mul_pos_right h4 h.cap.1.le
  refine ⟨ht, h3, Real.one_le_rpow hu hC.le, ?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    nlinarith
  · have := mul_le_mul_of_nonneg_right h.cap.2 ht.le
    linarith
  · have h5 := h.test.2.trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right h5 ht.le
    linarith

/-- From the hypotheses of a return: `H` is real symmetric, `β > 0`, `|G_ab| ≤ e^{αt}`,
`Im G_aa = y_a` and `y_a ≤ e^{αt}`. -/
private theorem scat_data {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    {cg : CellGrid l} {Δall : Matrix (Site l) (Site l) ℂ}
    {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
    {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
    {q Hn An b τ α t X K κ : ℝ}
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ) :
    RealSym H ∧ 0 < d.β ∧ (∀ a b, ‖d.G a b‖ ≤ Real.exp (α * t)) ∧
      (∀ a, (d.G a a).im = d.y a) ∧ ∀ a, d.y a ≤ Real.exp (α * t) := by
  have hr : RealSym H := by
    obtain ⟨Z, B, hZB, -, hB⟩ := h.native
    have e : H = hopping l + (diagonal (fun x => ((Z x : ℝ) : ℂ)) + B) := by
      rw [← hZB]
      abel
    have hd : (diagonal (fun x => ((Z x : ℝ) : ℂ)) : Matrix (Site l) (Site l) ℂ).IsHermitian := by
      rw [IsHermitian, diagonal_conjTranspose]
      congr 1
      funext x
      simp
    refine ⟨?_, fun x z => ?_⟩
    · rw [e]
      exact (Probe.realSym_hopping (l := l)).1.add (hd.add hB.real.1)
    · rw [e]
      have h1 := (Probe.realSym_hopping (l := l)).2 x z
      have h2 := hB.real.2 x z
      by_cases hxz : x = z
      · subst hxz
        simp [h1, h2]
      · simp [diagonal_apply_ne _ hxz, h1, h2]
  have hy : ∀ a, 0 < d.y a := h.root.2.2
  have hβ : 0 < d.β := by
    rw [h.width]
    exact div_pos (Real.exp_pos _) h.size_pos
  have hpre := h.pre.2.1
  refine ⟨hr, hβ, fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · have h1 := hpre a a b
    have h2 := norm_nonneg (d.ν a)
    have h3 : 0 ≤ 1 / d.y a := div_nonneg zero_le_one (hy a).le
    linarith
  · have e : d.ν a = d.G a a := by rw [h.resolvent]; exact h.root.2.1 a
    rw [← e]
    rfl
  · have h1 := hpre a a a
    have h2 : d.y a ≤ ‖d.ν a‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h3 : 0 ≤ 1 / d.y a := div_nonneg zero_le_one (hy a).le
    have h4 := norm_nonneg (d.G a a)
    linarith

/-- The sizes in (42.5) [eq:L39]: `K + 2e^{5τt}K³ ≤ e^{6τt}` and the regularizer `e^{−bt}` is
small against `e^{αt}e^{6τt}`. -/
private theorem scat_norm_rows {K α b τ t : ℝ} (hK0 : 0 ≤ K) (hKe : K ≤ Real.exp (α * t))
    (h1C : 1 ≤ α * t) (h100 : 100 * (α * t) ≤ τ * t) (h200 : 200 * (τ * t) ≤ b * t) :
    K + 2 * Real.exp (5 * τ * t) * K ^ 3 ≤ Real.exp (6 * τ * t) ∧
      Real.sqrt (Real.exp (-(b * t))) * Real.exp (α * t) * Real.exp (6 * τ * t) ≤ 1 ∧
      Real.exp (-(b * t)) * Real.exp (6 * τ * t) ≤ 1 := by
  have hjj : K + 2 * Real.exp (5 * τ * t) * (K) ^ 3 ≤ Real.exp (6 * τ * t) := by
    have h3 : (K) ^ 3 ≤ Real.exp (3 * (α * t)) := by
      rw [show Real.exp (3 * (α * t)) = Real.exp (α * t) ^ 3 by
        rw [← Real.exp_natCast_mul]; norm_num]
      exact pow_le_pow_left₀ hK0 hKe 3
    have h4 : K ≤ Real.exp (5 * τ * t + 3 * (α * t)) :=
      hKe.trans (Real.exp_le_exp.2 (by nlinarith))
    have h5 : 2 * Real.exp (5 * τ * t) * (K) ^ 3 ≤
        2 * Real.exp (5 * τ * t + 3 * (α * t)) := by
      rw [Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        (by norm_num)
    have h6 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h7 : 3 * Real.exp (5 * τ * t + 3 * (α * t)) ≤ Real.exp (6 * τ * t) := by
      calc 3 * Real.exp (5 * τ * t + 3 * (α * t))
          ≤ Real.exp 2 * Real.exp (5 * τ * t + 3 * (α * t)) :=
            mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
        _ = Real.exp (2 + (5 * τ * t + 3 * (α * t))) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hϖ1 : Real.sqrt (Real.exp (-(b * t))) * Real.exp (α * t) * Real.exp (6 * τ * t) ≤ 1 := by
    rw [← Real.exp_half, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
    nlinarith
  have hϖ2 : Real.exp (-(b * t)) * Real.exp (6 * τ * t) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
    nlinarith
  exact ⟨hjj, hϖ1, hϖ2⟩

/-- The norms in (42.5) [eq:L39]: `‖J‖ ≤ e^{6τt}` and `‖B_eJB_e‖ ≤ 2`, the second as a bound of the
form of `B_e²JB_e²` by the norm `coeffSq`. -/
theorem scatter_norm {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      ∀ I, FrozenTests d (Δc I) τ t →
      ∀ (n : ℕ) (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
      PatchCoeff d (Δc I) (d.m ^ Cpol) (Real.exp (-(b * t))) (k + 10) S κ W D →
      (∀ v : Fin n → ℂ, ∑ i, ‖(scatJ d (Δc I) W D *ᵥ v) i‖ ^ 2 ≤
        Real.exp (6 * τ * t) ^ 2 * ∑ i, ‖v i‖ ^ 2) ∧
      ∀ v v' : Fin n → ℂ, ‖star v' ⬝ᵥ ((coeffMat d (Real.exp (-(b * t))) W * scatJ d (Δc I) W D *
          coeffMat d (Real.exp (-(b * t))) W) *ᵥ v)‖ ≤
        2 * Real.sqrt (coeffSq d (Real.exp (-(b * t))) W v) *
          Real.sqrt (coeffSq d (Real.exp (-(b * t))) W v') := by
  refine ⟨max 1 Cpol, le_max_left _ _, ?_⟩
  intro An b τ α hex l _ H Δall E d cg Δc Sc t X κ hm hC hR I hFT n W D hP
  obtain ⟨hr, hβ, hGe, -, -⟩ := scat_data hR
  obtain ⟨ht, hC1, hK1, hKe, h100, h200⟩ :=
    scat_rows hex hm hF.pol (le_max_left _ _) (le_max_right _ _) hC
  have h1C : 1 ≤ α * t := le_trans (le_max_left _ _) hC1
  obtain ⟨hjj, hϖ1, hϖ2⟩ := scat_norm_rows (by linarith) hKe h1C h100 h200
  have core := scat_norm_core (g := Real.exp (α * t)) (M := 2 * Real.exp (5 * τ * t))
    (jj := Real.exp (6 * τ * t)) (ϖ := Real.exp (-(b * t))) hr hβ hR.root hR.resolvent hP.factors
    (by linarith) hKe (Real.one_le_exp (by linarith)) hGe (by positivity)
    (fun a b => (hFT a).2 b) hjj (Real.exp_pos _).le hϖ1 hϖ2
  refine ⟨fun v => ?_, core.2⟩
  rw [← scat_nrm_sq, ← scat_nrm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (core.1 v) 2

private theorem scat_srcForm_free {H Δ : Matrix (Site l) (Site l) ℂ} {E K : ℝ} {d : RespData l}
    (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {W : Matrix (Site l) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hW : Factors Δ W D K) (ϖ : ℝ) (x : Site l) :
    srcForm d ϖ W x (freeCoef d Δ W D x) 1 =
      (gB d Δ x x).im + ϖ * (‖WithLp.toLp 2 (freeCoef d Δ W D x)‖ ^ 2 + 1) := by
  obtain ⟨h1, h2⟩ := (scatter_identity hH hβ hroot hG hW).2.2 x
  have hΔ := scat_herm hW
  unfold srcForm
  rw [h2, h1, scat_nrm_sq (freeCoef d Δ W D x), norm_one, one_pow]
  congr 1
  set y := gB d Δ *ᵥ Pi.single x 1 with hy
  have e : (Δ * gB d Δ) *ᵥ Pi.single x 1 = Δ *ᵥ y := by rw [hy, mulVec_mulVec]
  have es : star (Pi.single x (1 : ℂ) : Site l → ℂ) = Pi.single x 1 := by
    funext a
    by_cases h : a = x
    · subst h
      simp
    · simp [h]
  have eh : star (Δ *ᵥ y) ⬝ᵥ y = star y ⬝ᵥ (Δ *ᵥ y) := by rw [scat_adj_dot Δ y y, hΔ.eq]
  have hyx : y x = gB d Δ x x := by
    rw [hy, mulVec_single_one]
    rfl
  have h0 : (star y ⬝ᵥ (Δ *ᵥ y)).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hΔ y
  rw [e, star_sub, sub_dotProduct, es, single_dotProduct, one_mul, eh, Complex.sub_im, h0,
    sub_zero, hyx]

/-- The source `e_x − ΔG^be_x` has squared norm at most `(1 + o(1))y^b_x`, §25.6 before
(25.9) [eq:G103]; here with the factor `2`. -/
theorem scatter_column {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      ∀ I, FrozenTests d (Δc I) τ t →
      ∀ (n : ℕ) (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
      PatchCoeff d (Δc I) (d.m ^ Cpol) (Real.exp (-(b * t))) (k + 10) S κ W D →
      ∀ x, srcForm d (Real.exp (-(b * t))) W x (freeCoef d (Δc I) W D x) 1 ≤
        2 * (gB d (Δc I) x x).im := by
  refine ⟨max 1 Cpol, le_max_left _ _, ?_⟩
  intro An b τ α hex l _ H Δall E d cg Δc Sc t X κ hm hC hR I hFT n W D hP x
  obtain ⟨hr, hβ, -, -, -⟩ := scat_data hR
  obtain ⟨ht, hC1, hK1, hKe, h100, h200⟩ :=
    scat_rows hex hm hF.pol (le_max_left _ _) (le_max_right _ _) hC
  have h1C : 1 ≤ α * t := le_trans (le_max_left _ _) hC1
  have hK0 : 0 ≤ d.m ^ Cpol := by linarith
  rw [scat_srcForm_free hr hβ hR.root hR.resolvent hP.factors]
  have hz := scat_free (d := d) hP.factors hK0 (M := 2 * Real.exp (5 * τ * t)) (by positivity)
    (fun a b => (hFT a).2 b) x
  have hz2 : ‖WithLp.toLp 2 (freeCoef d (Δc I) W D x)‖ ^ 2 ≤
      4 * Real.exp (3 * (α * t) + 10 * τ * t) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans ?_
    have h3 : (d.m ^ Cpol) ^ 3 ≤ Real.exp (3 * (α * t)) := by
      rw [show Real.exp (3 * (α * t)) = Real.exp (α * t) ^ 3 by
        rw [← Real.exp_natCast_mul]; norm_num]
      exact pow_le_pow_left₀ hK0 hKe 3
    have e : (d.m ^ Cpol * (Real.sqrt (d.m ^ Cpol) * (2 * Real.exp (5 * τ * t)))) ^ 2 =
        4 * ((d.m ^ Cpol) ^ 3 * Real.exp (10 * τ * t)) := by
      have e2 : Real.exp (10 * τ * t) = Real.exp (5 * τ * t) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
        ring_nf
      rw [e2, mul_pow, mul_pow, Real.sq_sqrt hK0]
      ring
    rw [e, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
      (by norm_num)
  have hy := (hFT x).1
  have hsmall : Real.exp (-(b * t)) *
      (‖WithLp.toLp 2 (freeCoef d (Δc I) W D x)‖ ^ 2 + 1) ≤ Real.exp (-(2 * τ * t)) / 2 := by
    have h5 : ‖WithLp.toLp 2 (freeCoef d (Δc I) W D x)‖ ^ 2 + 1 ≤
        5 * Real.exp (3 * (α * t) + 10 * τ * t) := by
      have : 1 ≤ Real.exp (3 * (α * t) + 10 * τ * t) := Real.one_le_exp (by nlinarith)
      linarith
    have h6 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    have h7 : 10 * Real.exp (-(b * t) + (3 * (α * t) + 10 * τ * t) + 2 * τ * t) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
      nlinarith
    have h8 : Real.exp (-(b * t) + (3 * (α * t) + 10 * τ * t) + 2 * τ * t) =
        Real.exp (-(b * t)) * Real.exp (3 * (α * t) + 10 * τ * t) * Real.exp (2 * τ * t) := by
      rw [Real.exp_add, Real.exp_add]
    have h9 : Real.exp (-(2 * τ * t)) * Real.exp (2 * τ * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans ?_
    rw [h8] at h7
    have h10 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-(2 * τ * t))).le
    have h11 : 10 * (Real.exp (-(b * t)) * Real.exp (3 * (α * t) + 10 * τ * t) *
          Real.exp (2 * τ * t)) * Real.exp (-(2 * τ * t)) =
        10 * (Real.exp (-(b * t)) * Real.exp (3 * (α * t) + 10 * τ * t)) := by
      linear_combination (10 * (Real.exp (-(b * t)) * Real.exp (3 * (α * t) + 10 * τ * t))) * h9
    rw [h11, one_mul] at h10
    linarith
  linarith

/-! ### Derivations and chords -/

/-- The entries of `∂^j A`: `(w_a − w_b)^j A_ab`. -/
private theorem scat_der_apply (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    rw [derIter, Function.iterate_succ_apply']
    change der w (derIter w j A) a b = _
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

private theorem scat_der_zero (w : Site l → ℝ) (A : Matrix (Site l) (Site l) ℂ) :
    derIter w 0 A = A := rfl

private theorem scat_der_add (w : Site l → ℝ) (j : ℕ) (A B : Matrix (Site l) (Site l) ℂ) :
    derIter w j (A + B) = derIter w j A + derIter w j B := by
  ext a b
  simp only [scat_der_apply, Matrix.add_apply]
  ring

private theorem scat_der_one (w : Site l → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    derIter w j (1 : Matrix (Site l) (Site l) ℂ) = 0 := by
  ext a b
  rw [scat_der_apply, Matrix.zero_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp [zero_pow (by omega : j ≠ 0)]
  · simp

/-- The Leibniz rule `∂^q(AB) = ∑_p C(q,p) ∂^pA ∂^{q−p}B`. -/
private theorem scat_der_mul (w : Site l → ℝ) (q : ℕ) (A B : Matrix (Site l) (Site l) ℂ) :
    derIter w q (A * B) = ∑ p ∈ Finset.range (q + 1),
      ((q.choose p : ℕ) : ℂ) • (derIter w p A * derIter w (q - p) B) := by
  ext a c
  simp only [scat_der_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ((w a - w c : ℝ) : ℂ) = ((w a - w b : ℝ) : ℂ) + ((w b - w c : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- `|sin(π n/l)|` for an integer `n` depends only on `n mod l`. -/
private theorem scat_abs_sin_shift (x : ℝ) (k : ℤ) :
    |Real.sin (x + k * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  simp

/-- `|sin(π(a − b)/l)| = sin(π d/l)` with `d` the cyclic distance of `a, b`, and Jordan's
inequality `2d/l ≤ sin(π d/l) ≤ π d/l`. -/
private theorem scat_sin_cyc (a b : ZMod l) :
    |Real.sin (Real.pi * ((a.val : ℝ) - b.val) / l)| =
        Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      2 * (cyclicDist a b : ℝ) / l ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤ Real.pi * (cyclicDist a b : ℝ) / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hl' : (l : ℝ) ≠ 0 := hl.ne'
  set v := (a - b).val with hv
  set v' := (b - a).val with hv'
  -- the integer representative
  have hint : ((v : ℕ) : ℤ) = ((a.val : ℤ) - b.val) % l := by
    have e : (a - b : ZMod l) = (((a.val : ℤ) - b.val : ℤ) : ZMod l) := by
      push_cast
      simp
    rw [hv, e, ZMod.val_intCast]
  set k : ℤ := ((a.val : ℤ) - b.val) / l
  have hk : ((a.val : ℝ) - b.val) = v + l * k := by
    have h := Int.emod_add_mul_ediv ((a.val : ℤ) - b.val) l
    rw [← hint] at h
    have h' : (((a.val : ℤ) - b.val : ℤ) : ℝ) = (((v : ℤ) + l * k : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  have h1 : |Real.sin (Real.pi * ((a.val : ℝ) - b.val) / l)| =
      |Real.sin (Real.pi * (v : ℝ) / l)| := by
    rw [hk, show Real.pi * ((v : ℝ) + l * k) / l = Real.pi * v / l + k * Real.pi by
      field_simp, scat_abs_sin_shift]
  -- the two representatives
  have hvl : v < l := ZMod.val_lt _
  have hsum : v' = if a - b = 0 then 0 else l - v := by
    rw [hv', show b - a = -(a - b) by ring, ZMod.neg_val]
  have h2 : |Real.sin (Real.pi * (v' : ℝ) / l)| = |Real.sin (Real.pi * (v : ℝ) / l)| := by
    rw [hsum]
    split_ifs with h0
    · have : v = 0 := by rw [hv, h0, ZMod.val_zero]
      simp [this]
    · rw [Nat.cast_sub hvl.le, show Real.pi * ((l : ℝ) - v) / l = Real.pi - Real.pi * v / l by
        field_simp, Real.sin_pi_sub]
  have h2l : 2 * min v v' ≤ l := by
    rw [hsum]
    split_ifs <;> omega
  have hcyc : cyclicDist a b = min v v' := rfl
  have hc2 : 2 * (cyclicDist a b : ℝ) ≤ l := by
    rw [hcyc]
    exact_mod_cast h2l
  have hc0 : (0 : ℝ) ≤ cyclicDist a b := Nat.cast_nonneg _
  have harg0 : 0 ≤ Real.pi * (cyclicDist a b : ℝ) / l := by positivity
  have harg1 : Real.pi * (cyclicDist a b : ℝ) / l ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
  refine ⟨?_, ?_, Real.sin_le harg0⟩
  · rw [h1, ← abs_of_nonneg hsin0, hcyc]
    rcases le_total v v' with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, h2]
  · have := Real.mul_le_sin harg0 harg1
    have e : 2 / Real.pi * (Real.pi * (cyclicDist a b : ℝ) / l) = 2 * (cyclicDist a b : ℝ) / l := by
      field_simp
    linarith

/-- For one circle coordinate `θ_t = 2π t/l`: each of `|cos θ_a − cos θ_b|`, `|sin θ_a − sin θ_b|`
is at most `2 sin(π d/l)`, and their sum is at least `2 sin(π d/l)`. -/
private theorem scat_circle (a b : ZMod l) :
    |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤
        |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| +
        |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| := by
  obtain ⟨hs, -, -⟩ := scat_sin_cyc a b
  set ψ := Real.pi * ((a.val : ℝ) - b.val) / l
  set μ := (2 * Real.pi * (a.val : ℝ) / l + 2 * Real.pi * (b.val : ℝ) / l) / 2
  have hψ : (2 * Real.pi * (a.val : ℝ) / l - 2 * Real.pi * (b.val : ℝ) / l) / 2 = ψ := by
    simp only [ψ]
    ring
  rw [Real.cos_sub_cos, Real.sin_sub_sin, hψ]
  rw [← hs]
  have hsμ := Real.abs_sin_le_one μ
  have hcμ := Real.abs_cos_le_one μ
  have hψ0 := abs_nonneg (Real.sin ψ)
  have e1 : |-2 * Real.sin μ * Real.sin ψ| = 2 * |Real.sin μ| * |Real.sin ψ| := by
    rw [abs_mul, abs_mul]
    norm_num
  have e2 : |2 * Real.sin ψ * Real.cos μ| = 2 * |Real.sin ψ| * |Real.cos μ| := by
    rw [abs_mul, abs_mul]
    norm_num
  rw [e1, e2]
  have hpy : 1 ≤ |Real.sin μ| + |Real.cos μ| := by
    have h := Real.sin_sq_add_cos_sq μ
    have h1 : Real.sin μ ^ 2 ≤ |Real.sin μ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin μ)]
    have h2 : Real.cos μ ^ 2 ≤ |Real.cos μ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.cos μ)]
    linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The chord coordinates are `ℓ⁻¹`-Lipschitz in the max distance:
`|w_i(a) − w_i(b)| ≤ dist(a, b)/ℓ`. -/
private theorem scat_chord_lip (ℓ : ℝ) (hℓ : 0 < ℓ) (i : Fin 4) (a b : Site l) :
    |chord ℓ i a - chord ℓ i b| ≤ (torusDist a b : ℝ) / ℓ := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  obtain ⟨c1, s1, -⟩ := scat_circle a.1 b.1
  obtain ⟨c2, s2, -⟩ := scat_circle a.2 b.2
  obtain ⟨-, -, u1⟩ := scat_sin_cyc a.1 b.1
  obtain ⟨-, -, u2⟩ := scat_sin_cyc a.2 b.2
  have hd1 : (cyclicDist a.1 b.1 : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_left _ _
  have hd2 : (cyclicDist a.2 b.2 : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_right _ _
  have key : ∀ (X : ℝ) (c : ℕ), X ≤ 2 * Real.sin (Real.pi * (c : ℝ) / l) →
      Real.sin (Real.pi * (c : ℝ) / l) ≤ Real.pi * (c : ℝ) / l →
      (c : ℝ) ≤ torusDist a b → (l : ℝ) / (2 * Real.pi * ℓ) * X ≤ (torusDist a b : ℝ) / ℓ := by
    intro X c hX hs hc
    calc (l : ℝ) / (2 * Real.pi * ℓ) * X ≤ (l : ℝ) / (2 * Real.pi * ℓ) *
          (2 * (Real.pi * (c : ℝ) / l)) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = (c : ℝ) / ℓ := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hc hℓ.le
  unfold chord
  rw [← mul_sub, abs_mul, abs_of_pos hκ]
  fin_cases i
  · exact key _ _ c1 u1 hd1
  · exact key _ _ s1 u1 hd1
  · exact key _ _ c2 u2 hd2
  · exact key _ _ s2 u2 hd2

/-- The chord comparison: `dist(a, x)/ℓ ≤ (π/2) ∑_i |w_i(a) − w_i(x)|`. -/
private theorem scat_chord_lower (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Site l) :
    (torusDist a b : ℝ) / ℓ ≤ Real.pi / 2 * ∑ i : Fin 4, |chord ℓ i a - chord ℓ i b| := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  obtain ⟨-, -, l1⟩ := scat_circle a.1 b.1
  obtain ⟨-, -, l2⟩ := scat_circle a.2 b.2
  obtain ⟨-, j1, -⟩ := scat_sin_cyc a.1 b.1
  obtain ⟨-, j2, -⟩ := scat_sin_cyc a.2 b.2
  have hmax : (torusDist a b : ℝ) ≤ cyclicDist a.1 b.1 + cyclicDist a.2 b.2 := by
    have : torusDist a b ≤ cyclicDist a.1 b.1 + cyclicDist a.2 b.2 := by
      unfold torusDist
      omega
    exact_mod_cast this
  have hsum : ∑ i : Fin 4, |chord ℓ i a - chord ℓ i b| =
      (l : ℝ) / (2 * Real.pi * ℓ) *
        ((|Real.cos (2 * Real.pi * (a.1.val : ℝ) / l) -
              Real.cos (2 * Real.pi * (b.1.val : ℝ) / l)| +
            |Real.sin (2 * Real.pi * (a.1.val : ℝ) / l) -
              Real.sin (2 * Real.pi * (b.1.val : ℝ) / l)|) +
          (|Real.cos (2 * Real.pi * (a.2.val : ℝ) / l) -
              Real.cos (2 * Real.pi * (b.2.val : ℝ) / l)| +
            |Real.sin (2 * Real.pi * (a.2.val : ℝ) / l) -
              Real.sin (2 * Real.pi * (b.2.val : ℝ) / l)|)) := by
    simp only [Fin.sum_univ_four, chord, ← mul_sub, abs_mul, abs_of_pos hκ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hsum]
  have hc1 : 0 ≤ (cyclicDist a.1 b.1 : ℝ) := Nat.cast_nonneg _
  have hc2 : 0 ≤ (cyclicDist a.2 b.2 : ℝ) := Nat.cast_nonneg _
  have e : Real.pi / 2 * ((l : ℝ) / (2 * Real.pi * ℓ) *
      (2 * (2 * (cyclicDist a.1 b.1 : ℝ) / l) + 2 * (2 * (cyclicDist a.2 b.2 : ℝ) / l))) =
      ((cyclicDist a.1 b.1 : ℝ) + cyclicDist a.2 b.2) / ℓ := by
    field_simp
  calc (torusDist a b : ℝ) / ℓ ≤ ((cyclicDist a.1 b.1 : ℝ) + cyclicDist a.2 b.2) / ℓ :=
        div_le_div_of_nonneg_right hmax hℓ.le
    _ = _ := e.symm
    _ ≤ _ := by
        gcongr <;> linarith

private theorem scat_pow_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    (x + y) ^ j ≤ 2 ^ j * (x ^ j + y ^ j) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ j ≤ (2 * y) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ = 2 ^ j * y ^ j := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx j]) (by positivity)
  · calc (x + y) ^ j ≤ (2 * x) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ = 2 ^ j * x ^ j := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hy j]) (by positivity)

/-- `(1 + ρ)^j ≤ 16^j(1 + ∑_i u_i^j)` when `ρ ≤ 2 ∑_i u_i`. -/
private theorem scat_weight (ρ : ℝ) (u : Fin 4 → ℝ) (hρ : 0 ≤ ρ) (hu : ∀ i, 0 ≤ u i)
    (h : ρ ≤ 2 * ∑ i, u i) (j : ℕ) :
    (1 + ρ) ^ j ≤ 16 ^ j * (1 + ∑ i, u i ^ j) := by
  rw [Fin.sum_univ_four] at h ⊢
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have hA := scat_pow_add (1 + 2 * (u 0 + u 1)) (2 * (u 2 + u 3)) (by positivity) (by positivity) j
  have hB := scat_pow_add 1 (2 * (u 0 + u 1)) (by norm_num) (by positivity) j
  have hC := scat_pow_add (u 0) (u 1) h0 h1 j
  have hD := scat_pow_add (u 2) (u 3) h2 h3 j
  have p2 : (0 : ℝ) ≤ 2 ^ j := by positivity
  have p0 := pow_nonneg h0 j
  have p1 := pow_nonneg h1 j
  have p2' := pow_nonneg h2 j
  have p3 := pow_nonneg h3 j
  have e16 : (16 : ℝ) ^ j = 2 ^ j * 2 ^ j * 2 ^ j * 2 ^ j := by
    rw [show (16 : ℝ) = 2 * 2 * 2 * 2 by norm_num, mul_pow, mul_pow, mul_pow]
  have hone : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have e01 : (2 * (u 0 + u 1)) ^ j ≤ 2 ^ j * (2 ^ j * (u 0 ^ j + u 1 ^ j)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hC p2
  have e23 : (2 * (u 2 + u 3)) ^ j ≤ 2 ^ j * (2 ^ j * (u 2 ^ j + u 3 ^ j)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hD p2
  have hlead : (1 + ρ) ^ j ≤ (1 + 2 * (u 0 + u 1) + 2 * (u 2 + u 3)) ^ j :=
    pow_le_pow_left₀ (by linarith) (by linarith) j
  rw [one_pow] at hB
  set P := (2 : ℝ) ^ j
  have hP4 : 0 ≤ P * P * P := by positivity
  calc (1 + ρ) ^ j ≤ P * ((1 + 2 * (u 0 + u 1)) ^ j + (2 * (u 2 + u 3)) ^ j) := hlead.trans hA
    _ ≤ P * (P * (1 + P * (P * (u 0 ^ j + u 1 ^ j))) + P * (P * (u 2 ^ j + u 3 ^ j))) := by
        gcongr
        exact hB.trans (mul_le_mul_of_nonneg_left (by linarith) p2)
    _ ≤ 16 ^ j * (1 + (u 0 ^ j + u 1 ^ j + u 2 ^ j + u 3 ^ j)) := by
        rw [e16]
        nlinarith [mul_nonneg hP4 p0, mul_nonneg hP4 p1, mul_nonneg hP4 p2', mul_nonneg hP4 p3,
          mul_nonneg (mul_nonneg p2 p2) p2', mul_nonneg (mul_nonneg p2 p2) p3]

/-- The commutators of one component, §25.6 and (42.2) [eq:L36]: the diagonal part drops and
`∑_{x,z}|(∂^jΔ)_xz| ≤ K(K e^{−t/2}/u)^j` for `j ≥ 1` and each of the four chords. -/
theorem change_der {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ} {SS : Finset (Site l)}
    {K t X : ℝ} (hK : 0 ≤ K) (hm : 0 < d.m) (hβ : d.β = Real.exp (-(t + X)) / d.m)
    (hΔ : PatchChange Δ SS K X) (i : Fin 4) (j : ℕ) (hj : 1 ≤ j) :
    ∑ x, ∑ z, ‖derIter (chord (ellOf d) i) j Δ x z‖ ≤
      K * (K * Real.exp (-(t / 2)) / d.m) ^ j := by
  obtain ⟨-, Z, B, hΔB, -, hB, hsum⟩ := hΔ
  have hℓ : ellOf d = d.m * Real.exp ((t + X) / 2) := ellOf_elapsed d hm hβ
  have hℓ0 : 0 < ellOf d := by
    rw [hℓ]
    exact mul_pos hm (Real.exp_pos _)
  set c := K * Real.exp (-(t / 2)) / d.m with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hK (Real.exp_pos _).le) hm.le
  have h1 : ∀ x z, ‖derIter (chord (ellOf d) i) j Δ x z‖ ≤ c ^ j * ‖B x z‖ := by
    intro x z
    rw [scat_der_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hxz : x = z
    · subst hxz
      rw [sub_self, abs_zero, zero_pow (by omega), zero_mul]
      exact mul_nonneg (pow_nonneg hc0 j) (norm_nonneg _)
    · have e : Δ x z = B x z := by
        rw [hΔB, Matrix.add_apply, diagonal_apply_ne _ hxz, zero_add]
      rw [e]
      by_cases h0 : B x z = 0
      · simp [h0]
      have hdist : (torusDist x z : ℝ) ≤ K * Real.exp (X / 2) := by
        by_contra h
        exact h0 (hB.range_le x z (not_le.1 h))
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ j) (norm_nonneg _)
      refine (scat_chord_lip _ hℓ0 i x z).trans ?_
      rw [div_le_iff₀ hℓ0]
      have e2 : Real.exp (-(t / 2)) * Real.exp ((t + X) / 2) = Real.exp (X / 2) := by
        rw [← Real.exp_add]
        ring_nf
      have e3 : c * ellOf d = K * Real.exp (X / 2) := by
        rw [hc, hℓ, ← e2]
        field_simp
      rw [e3]
      exact hdist
  calc ∑ x, ∑ z, ‖derIter (chord (ellOf d) i) j Δ x z‖ ≤ ∑ x, ∑ z, c ^ j * ‖B x z‖ :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => h1 x z
    _ = c ^ j * ∑ x, ∑ z, ‖B x z‖ := by simp only [Finset.mul_sum]
    _ ≤ c ^ j * K := mul_le_mul_of_nonneg_left hsum (pow_nonneg hc0 j)
    _ = _ := mul_comm _ _

section Weighted

/-- `‖v‖_{4,c}` as an `ℓ⁴` norm of the rescaled vector `c^{−1/4}|v|`. -/
private theorem scat_w4_def (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v = (∑ a, (c a ^ (-(1 / 4 : ℝ)) * ‖v a‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  norm_num

private theorem scat_w4_mono (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ)
    (h : ∀ a, ‖u a‖ ≤ ‖v a‖) : wNorm 4 c u ≤ wNorm 4 c v := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (h a) (by norm_num)) (Real.rpow_nonneg (hc a).le _))
    (by norm_num)

/-- Minkowski's inequality for `‖·‖_{4,c}`. -/
private theorem scat_w4_add (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  rw [scat_w4_def c hc, scat_w4_def c hc, scat_w4_def c hc]
  have hk : ∀ a, 0 ≤ c a ^ (-(1 / 4 : ℝ)) := fun a => Real.rpow_nonneg (hc a).le _
  have hM := Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := fun a => c a ^ (-(1 / 4 : ℝ)) * ‖u a‖) (g := fun a => c a ^ (-(1 / 4 : ℝ)) * ‖v a‖)
    (p := 4) (by norm_num) (fun a _ => mul_nonneg (hk a) (norm_nonneg _))
    (fun a _ => mul_nonneg (hk a) (norm_nonneg _))
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg
    (mul_nonneg (hk a) (norm_nonneg _)) _) (Finset.sum_le_sum fun a _ => Real.rpow_le_rpow
      (mul_nonneg (hk a) (norm_nonneg _)) ?_ (by norm_num)) (by norm_num)) hM
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hk a)

private theorem scat_w4_zero (c : Site l → ℝ) : wNorm 4 c 0 = 0 := by
  unfold wNorm
  simp

private theorem scat_w4_sum (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℂ) : wNorm 4 c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wNorm 4 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scat_w4_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (scat_w4_add c hc _ _).trans (add_le_add le_rfl ih)

private theorem scat_w4_smul (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (t : ℂ) (v : Site l → ℂ) :
    wNorm 4 c (t • v) = ‖t‖ * wNorm 4 c v := by
  rw [scat_w4_def c hc, scat_w4_def c hc]
  have hk : ∀ a, 0 ≤ c a ^ (-(1 / 4 : ℝ)) * ‖v a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have e : ∀ a, (c a ^ (-(1 / 4 : ℝ)) * ‖(t • v) a‖) ^ (4 : ℝ) =
      ‖t‖ ^ (4 : ℝ) * (c a ^ (-(1 / 4 : ℝ)) * ‖v a‖) ^ (4 : ℝ) := fun a => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, ← Real.mul_rpow (norm_nonneg _) (hk a)]
    ring_nf
  simp_rw [e]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hk a) _), ← Real.rpow_mul (norm_nonneg _)]
  norm_num

end Weighted

/-! ### The norm `‖·‖_{4,c} + ‖·‖₂` -/

private theorem scat_l2 (v : Site l → ℂ) : Real.sqrt (l2sq v) = ‖WithLp.toLp 2 v‖ := by
  rw [l2sq, ← scat_nrm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem scat_N_mono (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ)
    (h : ∀ a, ‖u a‖ ≤ ‖v a‖) :
    wNorm 4 c u + Real.sqrt (l2sq u) ≤ wNorm 4 c v + Real.sqrt (l2sq v) :=
  add_le_add (scat_w4_mono c hc u v h) (Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2))

private theorem scat_N_add (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) + Real.sqrt (l2sq (u + v)) ≤
      (wNorm 4 c u + Real.sqrt (l2sq u)) + (wNorm 4 c v + Real.sqrt (l2sq v)) := by
  simp only [scat_l2, WithLp.toLp_add]
  linarith [scat_w4_add c hc u v, norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)]

private theorem scat_N_sum (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℂ) :
    wNorm 4 c (∑ i ∈ s, f i) + Real.sqrt (l2sq (∑ i ∈ s, f i)) ≤
      ∑ i ∈ s, (wNorm 4 c (f i) + Real.sqrt (l2sq (f i))) := by
  simp only [scat_l2, WithLp.toLp_sum, Finset.sum_add_distrib]
  exact add_le_add (scat_w4_sum c hc s f) (norm_sum_le _ _)

private theorem scat_N_smul (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (t : ℂ) (v : Site l → ℂ) :
    wNorm 4 c (t • v) + Real.sqrt (l2sq (t • v)) =
      ‖t‖ * (wNorm 4 c v + Real.sqrt (l2sq v)) := by
  rw [scat_w4_smul c hc, scat_l2, scat_l2, WithLp.toLp_smul, norm_smul, mul_add]

private theorem scat_N_mulVec (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (M : Matrix (Site l) (Site l) ℂ) (δ : Site l → ℂ) (B : ℝ)
    (h : ∀ z, wNorm 4 c (M *ᵥ Pi.single z 1) + Real.sqrt (l2sq (M *ᵥ Pi.single z 1)) ≤ B) :
    wNorm 4 c (M *ᵥ δ) + Real.sqrt (l2sq (M *ᵥ δ)) ≤ (∑ z, ‖δ z‖) * B := by
  have e : M *ᵥ δ = ∑ z, δ z • (M *ᵥ Pi.single z 1) := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, mulVec_single_one, smul_eq_mul]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [e, Finset.sum_mul]
  refine (scat_N_sum c hc _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [scat_N_smul c hc]
  exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)

private theorem scat_Rcol (d : RespData l) (w : Site l → ℝ) (j : ℕ)
    (A : Matrix (Site l) (Site l) ℂ) (x a : Site l) :
    ((Rmat d * derIter w j A) *ᵥ Pi.single x 1) a =
      ((w a - w x : ℝ) : ℂ) ^ j * ((Rmat d * A) *ᵥ Pi.single x 1) a := by
  rw [mulVec_single_one, mulVec_single_one]
  change (Rmat d * derIter w j A) a x = _ * (Rmat d * A) a x
  simp only [Rmat, Matrix.diagonal_mul, scat_der_apply]
  ring

/-- The weight `(1 + ρ_{·x})^j` from the four chord derivatives of order `j`. -/
private theorem scat_weighted (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hh : 0 < d.h)
    (A : Matrix (Site l) (Site l) ℂ) (x : Site l) (j : ℕ) (Bc B0 : ℝ)
    (hcoord : ∀ i : Fin 4,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ Pi.single x 1) +
        Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ Pi.single x 1)) ≤ Bc)
    (h0 : wNorm 4 d.mass ((Rmat d * A) *ᵥ Pi.single x 1) +
      Real.sqrt (l2sq ((Rmat d * A) *ᵥ Pi.single x 1)) ≤ B0) :
    wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) * ((Rmat d * A) *ᵥ Pi.single x 1) a) +
      Real.sqrt (l2sq fun a =>
        ((1 + d.rho a x) ^ j : ℝ) * ((Rmat d * A) *ᵥ Pi.single x 1) a) ≤
      16 ^ j * (B0 + 4 * Bc) := by
  set ℓ := ellOf d with hℓdef
  have hℓ : 0 < ℓ := by
    rw [hℓdef, ellOf]
    positivity
  set v := (Rmat d * A) *ᵥ Pi.single x 1 with hv
  set vi : Fin 4 → Site l → ℂ := fun i => (Rmat d * derIter (chord ℓ i) j A) *ᵥ Pi.single x 1
    with hvi
  have hrho : ∀ a, d.rho a x = (torusDist a x : ℝ) / ℓ := fun a => by
    rw [RespData.rho, hℓdef, ellOf, div_div_eq_mul_div, div_one]
  have hpt : ∀ a, ‖((1 + d.rho a x) ^ j : ℝ) * v a‖ ≤
      ‖(((16 : ℂ) ^ j) • ((fun b => ((‖v b‖ : ℝ) : ℂ)) +
        ∑ i, fun b => ((‖vi i b‖ : ℝ) : ℂ))) a‖ := by
    intro a
    have hρ0 : 0 ≤ d.rho a x := by
      rw [hrho]
      positivity
    have hw := scat_weight (d.rho a x) (fun i => |chord ℓ i a - chord ℓ i x|) hρ0
      (fun i => abs_nonneg _) (by
        rw [hrho]
        refine (scat_chord_lower ℓ hℓ a x).trans ?_
        have := Real.pi_le_four
        have h0 : 0 ≤ ∑ i : Fin 4, |chord ℓ i a - chord ℓ i x| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith) j
    have hvia : ∀ i, ‖vi i a‖ = |chord ℓ i a - chord ℓ i x| ^ j * ‖v a‖ := fun i => by
      simp only [hvi, hv]
      rw [scat_Rcol, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have e : (((16 : ℂ) ^ j) • ((fun b => ((‖v b‖ : ℝ) : ℂ)) +
        ∑ i, fun b => ((‖vi i b‖ : ℝ) : ℂ))) a =
        (((16 ^ j * (‖v a‖ + ∑ i, ‖vi i a‖)) : ℝ) : ℂ) := by
      simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
      push_cast
      ring
    rw [e, Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    simp_rw [hvia]
    rw [← Finset.sum_mul]
    calc (1 + d.rho a x) ^ j * ‖v a‖ ≤ 16 ^ j * (1 + ∑ i, |chord ℓ i a - chord ℓ i x| ^ j) *
          ‖v a‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = _ := by ring
  have hreal : ∀ u : Site l → ℂ, ∀ b, ‖(((‖u b‖ : ℝ)) : ℂ)‖ = ‖u b‖ := fun u b => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine (scat_N_mono _ hc _ _ hpt).trans ?_
  rw [scat_N_smul _ hc, norm_pow, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ((scat_N_add _ hc _ _).trans (add_le_add ?_ ?_))
    (by positivity)
  · exact (scat_N_mono _ hc _ v fun b => (hreal v b).le).trans h0
  · refine (scat_N_sum _ hc _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        wNorm 4 d.mass (fun b => ((‖vi i b‖ : ℝ) : ℂ)) +
          Real.sqrt (l2sq fun b => ((‖vi i b‖ : ℝ) : ℂ)) ≤ Bc := fun i _ =>
      (scat_N_mono _ hc _ (vi i) fun b => (hreal (vi i) b).le).trans (hcoord i)
    refine (Finset.sum_le_sum this).trans ?_
    simp

/-- The constants of (25.9) [eq:G103]: from the chord bounds `2^{j²+2j}(1+S_j)^{j+1}√2 z + z` and
the bound `(1+S_0)√2 z + z` of order zero, the weighted bound
`16^j(4·2^{j²+2j+1}+7)(1+S_j)^{2j+6} z`. -/
private theorem scat_final (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hh : 0 < d.h)
    (A : Matrix (Site l) (Site l) ℂ) (x : Site l) (j : ℕ) (Sf : ℕ → ℝ) (hSmono : Monotone Sf)
    (hS1 : ∀ i, 1 ≤ Sf i) (z : ℝ) (hz : 0 ≤ z)
    (hcoord : ∀ i : Fin 4,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ Pi.single x 1) +
        Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ Pi.single x 1)) ≤
        2 ^ (j ^ 2 + 2 * j) * (1 + Sf j) ^ (j + 1) * (Real.sqrt 2 * z) + z)
    (h0 : wNorm 4 d.mass ((Rmat d * A) *ᵥ Pi.single x 1) +
      Real.sqrt (l2sq ((Rmat d * A) *ᵥ Pi.single x 1)) ≤ (1 + Sf 0) * (Real.sqrt 2 * z) + z) :
    wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) * ((Rmat d * A) *ᵥ Pi.single x 1) a) +
      Real.sqrt (l2sq fun a =>
        ((1 + d.rho a x) ^ j : ℝ) * ((Rmat d * A) *ᵥ Pi.single x 1) a) ≤
      16 ^ j * (4 * 2 ^ (j ^ 2 + 2 * j + 1) + 7) * (1 + Sf j) ^ (2 * j + 6) * z := by
  refine (scat_weighted d hc hh A x j _ _ hcoord h0).trans ?_
  set s := 1 + Sf j with hs
  have hs2 : 2 ≤ s := by linarith [hS1 j]
  have hs0 : 1 + Sf 0 ≤ s := by linarith [hSmono (Nat.zero_le j)]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hP : (1 : ℝ) ≤ 2 ^ (j ^ 2 + 2 * j) := one_le_pow₀ (by norm_num)
  have hsj : s ≤ s ^ (j + 1) := le_self_pow₀ (by linarith) (by omega)
  have hsj' : s ^ (j + 1) ≤ s ^ (2 * j + 6) := pow_le_pow_right₀ (by linarith) (by omega)
  have hs1 : 1 ≤ s ^ (j + 1) := one_le_pow₀ (by linarith)
  have e : (2 : ℝ) ^ (j ^ 2 + 2 * j + 1) = 2 * 2 ^ (j ^ 2 + 2 * j) := by rw [pow_succ]; ring
  rw [e]
  have hz1 : (1 + Sf 0) * (Real.sqrt 2 * z) ≤ s * (2 * z) :=
    mul_le_mul hs0 (mul_le_mul_of_nonneg_right h2 hz) (by positivity) (by linarith)
  have hz2 : 2 ^ (j ^ 2 + 2 * j) * s ^ (j + 1) * (Real.sqrt 2 * z) ≤
      2 ^ (j ^ 2 + 2 * j) * s ^ (j + 1) * (2 * z) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hz) (by positivity)
  have hz3 : (2 * s + 5) * z ≤ 7 * s ^ (2 * j + 6) * z :=
    mul_le_mul_of_nonneg_right (by nlinarith) hz
  have hz4 : 2 ^ (j ^ 2 + 2 * j) * s ^ (j + 1) * z ≤ 2 ^ (j ^ 2 + 2 * j) * s ^ (2 * j + 6) * z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsj' (by positivity)) hz
  calc 16 ^ j * ((1 + Sf 0) * (Real.sqrt 2 * z) + z +
        4 * (2 ^ (j ^ 2 + 2 * j) * s ^ (j + 1) * (Real.sqrt 2 * z) + z)) ≤
      16 ^ j * ((4 * (2 * 2 ^ (j ^ 2 + 2 * j)) + 7) * s ^ (2 * j + 6) * z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
    _ = _ := by ring

/-! ### The sources on two sites -/

omit [NeZero l] in
private theorem scat_site_vec (x z : Site l) (c : Fin 1 → ℂ) (a : ℂ) :
    srcVec (siteCol z) x c a = Pi.single z (c 0) + Pi.single x a := by
  unfold srcVec
  congr 1
  funext y
  simp [toC, siteCol, mulVec, dotProduct, Pi.single_apply]
  split_ifs <;> simp

omit [NeZero l] in
private theorem scat_star_single {ι : Type*} [DecidableEq ι] (z : ι) :
    star (Pi.single z (1 : ℂ) : ι → ℂ) = Pi.single z 1 := by
  funext a
  by_cases h : a = z
  · subst h
    simp
  · simp [h]

private theorem scat_site_form (d : RespData l) (ϖ : ℝ) (b a : Site l) :
    srcForm d ϖ (siteCol b) a (fun _ => 1) 0 = (d.G b b).im + ϖ ∧
      srcForm d ϖ (siteCol b) a 0 1 = (d.G a a).im + ϖ := by
  constructor <;>
    simp [srcForm, scat_site_vec]

private theorem scat_site_entry {d : RespData l} {ϖ : ℝ} {m0 : ℕ} {S : ℕ → ℝ} {a b : Site l}
    (h : SourceCoeff d ϖ m0 S (siteCol b) a) (i : Fin 4) {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ m0)
    (hS : 0 ≤ S s) {g : ℝ} (hg : 0 ≤ g) (ha : (d.G a a).im + ϖ ≤ g)
    (hb : (d.G b b).im + ϖ ≤ g) :
    ‖derIter (chord (ellOf d) i) s d.G a b‖ ≤ S s * g := by
  have h' := (h i (fun _ => 1) 0).2 s h1 hs 0 1
  rw [(scat_site_form d ϖ b a).1, (scat_site_form d ϖ b a).2, scat_site_vec, scat_site_vec] at h'
  simp only [Pi.zero_apply, Pi.single_zero, zero_add, add_zero, scat_star_single,
    single_dotProduct, one_mul, mulVec_single_one] at h'
  refine h'.trans ?_
  have h2 : Real.sqrt ((d.G b b).im + ϖ) * Real.sqrt ((d.G a a).im + ϖ) ≤ g :=
    (mul_le_mul (Real.sqrt_le_sqrt hb) (Real.sqrt_le_sqrt ha) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hg)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hS

private theorem scat_site_col {d : RespData l} {ϖ : ℝ} {m0 : ℕ} {S : ℕ → ℝ} {z : Site l}
    (h : SourceCoeff d ϖ m0 S (siteCol z) z) (i : Fin 4) {p : ℕ} (hp : p ≤ m0) :
    wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) p d.G) *ᵥ Pi.single z 1) +
      Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) p d.G) *ᵥ Pi.single z 1)) ≤
      S p * Real.sqrt ((d.G z z).im + ϖ) := by
  have h' := (h i (fun _ => 1) 0).1 p hp d.G (Set.mem_insert _ _)
  rw [(scat_site_form d ϖ z z).1, scat_site_vec, Pi.single_zero, add_zero, add_comm] at h'
  exact h'

private theorem scat_src_zero (d : RespData l) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ)
    (x : Site l) (z : Fin n → ℂ) :
    srcForm d ϖ W x z 0 = coeffSq d ϖ W z ∧ srcVec W x z 0 = toC W *ᵥ z := by
  have h : srcVec W x z 0 = toC W *ᵥ z := by simp [srcVec]
  exact ⟨by simp [srcForm, coeffSq, h], h⟩

/-! ### The recursion for `(1 + ΔG)⁻¹` -/

/-- With `B = (1 + ΔG)⁻¹` and `BΔ = S`: for `q ≥ 1` the Leibniz expansion of
`∂^qB = −∑_{s=1}^q C(q,s) B ∂^s(ΔG) ∂^{q−s}B`, §25.6. -/
private theorem scat_rec (w : Site l → ℝ) (G Δ Bm Sb : Matrix (Site l) (Site l) ℂ)
    (h1 : (1 + Δ * G) * Bm = 1) (h2 : Bm * (1 + Δ * G) = 1) (h3 : Bm * Δ = Sb) (q : ℕ)
    (hq : 1 ≤ q) :
    derIter w q Bm = -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
        (Sb * derIter w (p + 1) G * derIter w (q - (p + 1)) Bm +
          ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) •
            (Bm * derIter w (r + 1) Δ * derIter w (p - r) G * derIter w (q - (p + 1)) Bm)) := by
  have h0 : derIter w q ((1 + Δ * G) * Bm) = 0 := by rw [h1, scat_der_one w q hq]
  rw [scat_der_mul, Finset.sum_range_succ'] at h0
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, scat_der_zero, Nat.sub_zero] at h0
  have hd : ∀ p, derIter w (p + 1) (1 + Δ * G) = derIter w (p + 1) (Δ * G) := fun p => by
    rw [scat_der_add, scat_der_one w (p + 1) (by omega), zero_add]
  simp only [hd] at h0
  have h4 : (1 + Δ * G) * derIter w q Bm = -∑ p ∈ Finset.range q,
      ((q.choose (p + 1) : ℕ) : ℂ) • (derIter w (p + 1) (Δ * G) * derIter w (q - (p + 1)) Bm) :=
    eq_neg_of_add_eq_zero_right h0
  have h5 : derIter w q Bm = Bm * ((1 + Δ * G) * derIter w q Bm) := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [h5, h4, Matrix.mul_neg, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul]
  congr 1
  rw [scat_der_mul, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, scat_der_zero, Nat.sub_zero,
    Nat.add_sub_add_right]
  rw [Matrix.add_mul, Matrix.sum_mul, Matrix.mul_add, Matrix.mul_sum, add_comm]
  congr 1
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]

private theorem scat_choose (q : ℕ) :
    ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ (p + 1) ≤ 3 ^ q := by
  have h := add_pow (2 : ℝ) 1 q
  rw [Finset.sum_range_succ'] at h
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at h
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
  have e : ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ (p + 1) =
      ∑ k ∈ Finset.range q, (2 : ℝ) ^ (k + 1) * (q.choose (k + 1) : ℕ) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  linarith

/-- `∑_{p<q} C(q,p+1) 2^{p+1} 8^{(q−p−1)²} ≤ 8^{q²}`. -/
private theorem scat_comb (q : ℕ) (hq : 1 ≤ q) :
    ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ (p + 1) *
      8 ^ ((q - (p + 1)) ^ 2) ≤ 8 ^ (q ^ 2) := by
  have h1 : ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ (p + 1) *
        8 ^ ((q - (p + 1)) ^ 2) ≤
      (∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ (p + 1)) *
        8 ^ ((q - 1) ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) (by positivity)
  have hexp : q + (q - 1) ^ 2 ≤ q ^ 2 := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h2 : (3 : ℝ) ^ q ≤ 8 ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
  refine h1.trans ((mul_le_mul_of_nonneg_right ((scat_choose q).trans h2) (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hexp

/-- `∑_{p<q} C(q,p+1) ≤ 2^q`. -/
private theorem scat_choose_sum (q : ℕ) :
    ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) ≤ 2 ^ q := by
  have h := Nat.sum_range_choose q
  rw [Finset.sum_range_succ'] at h
  have h' : (((∑ p ∈ Finset.range q, q.choose (p + 1)) + q.choose 0 : ℕ) : ℝ) =
      ((2 ^ q : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  simp only [Nat.choose_zero_right, Nat.cast_one] at h'
  linarith

/-- The induction step of the form norms: `2∑ C(q,p+1) S_{p+1} 2^{(q−p−1)²}(2S)^{q−p−1}R`
is at most `2^{q²}(2S)^qR`. -/
private theorem scat_Mstep (q : ℕ) (hq : 1 ≤ q) (Sf : ℕ → ℝ) (SJ R : ℝ) (hSJ : 1 ≤ SJ)
    (hR : 0 ≤ R) (hS : ∀ p < q, 0 ≤ Sf (p + 1) ∧ Sf (p + 1) ≤ SJ) :
    2 * ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
        (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R) ≤
      2 ^ (q ^ 2) * (2 * SJ) ^ q * R := by
  have h2S : 1 ≤ 2 * SJ := by linarith
  have hterm : ∀ p ∈ Finset.range q, 2 * (((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
      (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R)) ≤
      ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    obtain ⟨hS0, hSle⟩ := hS p hp'
    have e1 : (2 : ℝ) ^ ((q - (p + 1)) ^ 2) ≤ 2 ^ ((q - 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have e2 : 2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1)) ≤ (2 * SJ) ^ q := by
      calc 2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1)) ≤ (2 * SJ) * (2 * SJ) ^ (q - (p + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * SJ) ^ (q - (p + 1) + 1) := by ring
        _ ≤ (2 * SJ) ^ q := pow_le_pow_right₀ h2S (by omega)
    have hC : (0 : ℝ) ≤ ((q.choose (p + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 2 * (((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
          (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R))
        = ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - (p + 1)) ^ 2) *
            (2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1))) * R) := by ring
      _ ≤ ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) := by
          gcongr
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hexp : q + (q - 1) ^ 2 ≤ q ^ 2 := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  calc (∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ)) * (2 ^ ((q - 1) ^ 2) *
        (2 * SJ) ^ q * R) ≤ 2 ^ q * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) :=
        mul_le_mul_of_nonneg_right (scat_choose_sum q) (by positivity)
    _ = 2 ^ (q + (q - 1) ^ 2) * (2 * SJ) ^ q * R := by ring
    _ ≤ 2 ^ (q ^ 2) * (2 * SJ) ^ q * R := by
        gcongr
        · norm_num

/-- `∑_p C(j,p) S_p 2^{(j−p)²}(2S_j)^{j−p}R ≤ 2^{j²+2j}(1+S_j)^{j+1}R`. -/
private theorem scat_main_sum (j : ℕ) (Sf : ℕ → ℝ) (hSmono : Monotone Sf) (hS1 : ∀ i, 1 ≤ Sf i)
    (R : ℝ) (hR : 0 ≤ R) :
    ∑ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℝ) * (Sf p *
      (2 ^ ((j - p) ^ 2) * (2 * Sf j) ^ (j - p) * R)) ≤
      2 ^ (j ^ 2 + 2 * j) * (1 + Sf j) ^ (j + 1) * R := by
  have hSj := hS1 j
  have hterm : ∀ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℝ) * (Sf p *
      (2 ^ ((j - p) ^ 2) * (2 * Sf j) ^ (j - p) * R)) ≤
      ((j.choose p : ℕ) : ℝ) * (Sf j * (2 ^ (j ^ 2) * (2 * Sf j) ^ j * R)) := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    have h1 : Sf p ≤ Sf j := hSmono (by omega)
    have h0 : 0 ≤ Sf p := by linarith [hS1 p]
    have e1 : (2 : ℝ) ^ ((j - p) ^ 2) ≤ 2 ^ (j ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have e2 : (2 * Sf j) ^ (j - p) ≤ (2 * Sf j) ^ j := pow_le_pow_right₀ (by linarith) (by omega)
    gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hC : ∑ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℝ) = 2 ^ j := by
    have := Nat.sum_range_choose j
    exact_mod_cast this
  rw [hC]
  have e : (2 : ℝ) ^ j * (Sf j * (2 ^ (j ^ 2) * (2 * Sf j) ^ j * R)) =
      2 ^ (j ^ 2 + 2 * j) * Sf j ^ (j + 1) * R := by
    rw [mul_pow]
    ring
  rw [e]
  gcongr
  · linarith

/-! ### The column of `∂^jG^b` -/

private theorem scat_l1_sum {ι κ : Type*} [Fintype κ] (s : Finset ι) (c : ι → ℂ)
    (f : ι → κ → ℂ) : ∑ a, ‖(-∑ i ∈ s, c i • f i) a‖ ≤ ∑ i ∈ s, ‖c i‖ * ∑ a, ‖f i a‖ := by
  simp only [Pi.neg_apply, norm_neg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]

/-- `‖R∂^jG^be_x‖_{4,c} + ‖R∂^jG^be_x‖₂` for one chord: the term of the source
`e_x − ΔG^be_x` and the term of the commutators of `Δ`, §25.6, (25.9) [eq:G103]. -/
private theorem scat_col_core {H Δ : Matrix (Site l) (Site l) ℂ} {E K : ℝ} {d : RespData l}
    (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hc : ∀ a, 0 < d.mass a)
    {W : Matrix (Site l) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ} (hW : Factors Δ W D K)
    (hK : 0 ≤ K) {ϖ : ℝ} {m0 : ℕ} {S : ℕ → ℝ} (hsrc : ∀ x, SourceCoeff d ϖ m0 S W x)
    (hsites : ∀ x z, SourceCoeff d ϖ m0 S (siteCol z) x) (hS1 : ∀ i, 1 ≤ S i)
    (hSm : Monotone S) (hϖ : 0 < ϖ) (hϖ1 : ϖ ≤ 1) {jj g ε Γ : ℝ} (hjj : 0 ≤ jj)
    (hJn : ∀ v : Fin n → ℂ,
      ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ v)‖ ≤ jj * ‖WithLp.toLp 2 v‖)
    (hform : ∀ v v' : Fin n → ℂ,
      ‖star v' ⬝ᵥ ((coeffMat d ϖ W * scatJ d Δ W D * coeffMat d ϖ W) *ᵥ v)‖ ≤
        2 * Real.sqrt (coeffSq d ϖ W v) * Real.sqrt (coeffSq d ϖ W v'))
    (hg : 1 ≤ g) (hGg : ∀ a b, ‖d.G a b‖ ≤ g) (hyg : ∀ a, (d.G a a).im ≤ g) (i : Fin 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hΔε : ∀ r, 1 ≤ r → ∑ a, ∑ b, ‖derIter (chord (ellOf d) i) r Δ a b‖ ≤ ε) (x : Site l)
    (hΓ : ∑ a, ‖srcVec W x (freeCoef d Δ W D x) 1 a‖ ≤ Γ) {j : ℕ} (hj : j ≤ m0) :
    wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j (gB d Δ)) *ᵥ Pi.single x 1) +
        Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j (gB d Δ)) *ᵥ Pi.single x 1)) ≤
      2 ^ (j ^ 2 + 2 * j) * (1 + S j) ^ (j + 1) *
          Real.sqrt (srcForm d ϖ W x (freeCoef d Δ W D x) 1) +
        2 ^ j * (S j * Real.sqrt (2 * g) *
          (8 ^ (j ^ 2) * ((1 + K * jj * (2 * S m0 * g)) * (2 * S m0 * g)) ^ j * ε * Γ)) := by
  set w := chord (ellOf d) i with hw
  set g2 := 2 * S m0 * g with hg2
  set Λ := (1 + K * jj * g2) * g2 with hΛ
  set z₀ := freeCoef d Δ W D x with hz₀
  set r₀ := Real.sqrt (srcForm d ϖ W x z₀ 1) with hr₀
  have hS0 : ∀ i, 0 ≤ S i := fun i => zero_le_one.trans (hS1 i)
  have hg0 : 0 ≤ g := zero_le_one.trans hg
  have hg2g : g ≤ g2 := by
    rw [hg2]
    nlinarith [hS1 m0]
  have hg20 : 0 ≤ g2 := hg0.trans hg2g
  have hKjg : 0 ≤ K * jj * g2 := mul_nonneg (mul_nonneg hK hjj) hg20
  have hΛ1 : 1 ≤ Λ := by
    have h1 : 1 ≤ g2 := hg.trans hg2g
    rw [hΛ]
    nlinarith
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hKΛ : K * jj * g2 ≤ Λ := by
    have h1 : 1 ≤ g2 := hg.trans hg2g
    rw [hΛ]
    nlinarith [mul_le_mul_of_nonneg_left h1 hKjg]
  have hΓ0 : 0 ≤ Γ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hΓ
  have hyϖ : ∀ a, (d.G a a).im + ϖ ≤ 2 * g := fun a => by linarith [hyg a]
  have hent : ∀ s ≤ m0, ∀ a b, ‖derIter w s d.G a b‖ ≤ g2 := by
    intro s hs a b
    rcases Nat.eq_zero_or_pos s with rfl | h1
    · exact (hGg a b).trans hg2g
    · refine (scat_site_entry (hsites a b) i h1 hs (hS0 s) (by linarith) (hyϖ a)
        (hyϖ b)).trans ?_
      rw [hg2]
      nlinarith [mul_le_mul_of_nonneg_right (hSm hs) (by linarith : (0:ℝ) ≤ 2 * g)]
  -- the resolvent identities
  have hΔh : Δ.IsHermitian := scat_herm hW
  obtain ⟨r1, r2⟩ := scat_res hH.1 hΔh hβ hroot hG
  have hVJV : toC W * scatJ d Δ W D * (toC W)ᵀ = Δ - Δ * gB d Δ * Δ := by
    rw [scatJ, scat_VJV, ← scat_factor hW]
  have e1 : Δ * d.G - Δ * d.G * (Δ * gB d Δ) = Δ * gB d Δ := by
    conv_rhs => rw [r1]
    rw [Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  have e2 : Δ * gB d Δ * (Δ * d.G) = Δ * d.G - Δ * gB d Δ := by
    conv_rhs => arg 2; rw [r2]
    rw [Matrix.mul_sub, sub_sub_cancel]
    simp only [Matrix.mul_assoc]
  have h1 : (1 + Δ * d.G) * (1 - Δ * gB d Δ) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, e1]
    abel
  have h2 : (1 - Δ * gB d Δ) * (1 + Δ * d.G) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, e2]
    abel
  have h3 : (1 - Δ * gB d Δ) * Δ = toC W * scatJ d Δ W D * (toC W)ᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, hVJV]
  have h4 : Δ * gB d Δ = toC W * scatJ d Δ W D * (toC W)ᵀ * d.G := by
    rw [hVJV, Matrix.sub_mul, Matrix.mul_assoc (Δ * gB d Δ), e2]
    abel
  have h5 : gB d Δ = d.G * (1 - Δ * gB d Δ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    exact r1
  have hSb : ∀ y : Site l → ℂ, (toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ y =
      toC W *ᵥ (scatJ d Δ W D *ᵥ ((toC W)ᵀ *ᵥ y)) := fun y => by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  -- first norms
  have lS : ∀ (y : Site l → ℂ) (c : ℝ), 0 ≤ c → (∀ a, ‖y a‖ ≤ c) →
      ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ y) a‖ ≤ K * jj * c := by
    intro y c hc0 hy
    rw [hSb]
    refine (scat_W_l1 hW _).trans ?_
    have h6 := (hJn ((toC W)ᵀ *ᵥ y)).trans
      (mul_le_mul_of_nonneg_left (scat_WT hW hK y c hc0 hy) hjj)
    refine (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)).trans_eq ?_
    have h7 := Real.mul_self_sqrt hK
    linear_combination (jj * c) * h7
  have lG : ∀ s ≤ m0, ∀ (y : Site l → ℂ) (a : Site l),
      ‖(derIter w s d.G *ᵥ y) a‖ ≤ g2 * ∑ b, ‖y b‖ := fun s hs y a =>
    scat_entry _ g2 (hent s hs) y a
  have lSG : ∀ s ≤ m0, ∀ y : Site l → ℂ,
      ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w s d.G *ᵥ y)) a‖ ≤
        Λ * ∑ a, ‖y a‖ := by
    intro s hs y
    have hy0 : 0 ≤ ∑ a, ‖y a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine (lS _ _ (mul_nonneg hg20 hy0) (lG s hs y)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKΛ hy0
  have lB : ∀ y : Site l → ℂ, ∑ a, ‖((1 - Δ * gB d Δ) *ᵥ y) a‖ ≤
      (1 + K * jj * g2) * ∑ a, ‖y a‖ := by
    intro y
    have hy0 : 0 ≤ ∑ a, ‖y a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have e : (1 - Δ * gB d Δ) *ᵥ y =
        y - (toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (d.G *ᵥ y) := by
      rw [sub_mulVec, one_mulVec, h4, ← mulVec_mulVec]
    have h6 := lS (d.G *ᵥ y) _ (mul_nonneg hg20 hy0) (lG 0 (Nat.zero_le _) y)
    have h7 : ∑ a, ‖((1 - Δ * gB d Δ) *ᵥ y) a‖ ≤ (∑ a, ‖y a‖) +
        ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (d.G *ᵥ y)) a‖ := by
      rw [e, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => norm_sub_le _ _
    exact h7.trans ((add_le_add le_rfl h6).trans_eq (by ring))
  have lBD : ∀ r, 1 ≤ r → ∀ s ≤ m0, ∀ y : Site l → ℂ,
      ∑ a, ‖((1 - Δ * gB d Δ) *ᵥ (derIter w r Δ *ᵥ (derIter w s d.G *ᵥ y))) a‖ ≤
        ε * Λ * ∑ a, ‖y a‖ := by
    intro r hr s hs y
    have hy0 : 0 ≤ ∑ a, ‖y a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h6 : ∑ a, ‖(derIter w r Δ *ᵥ (derIter w s d.G *ᵥ y)) a‖ ≤ ε * (g2 * ∑ a, ‖y a‖) :=
      (scat_entrySum _ _ _ (lG s hs y)).trans
        (mul_le_mul_of_nonneg_right (hΔε r hr) (mul_nonneg hg20 hy0))
    refine (lB _).trans ((mul_le_mul_of_nonneg_left h6 (by linarith)).trans_eq ?_)
    rw [hΛ]
    ring
  -- the recursion for the columns of `(1 + ΔG)⁻¹`
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → Site l → ℂ, ∀ q, γ q =
      derIter w q (1 - Δ * gB d Δ) *ᵥ Pi.single x 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → Site l → ℂ, ∀ p q, F p q =
      ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) •
        ((1 - Δ * gB d Δ) *ᵥ (derIter w (r + 1) Δ *ᵥ (derIter w (p - r) d.G *ᵥ
          γ (q - (p + 1))))) := ⟨_, fun _ _ => rfl⟩
  have hrec : ∀ q, 1 ≤ q → γ q = -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
      ((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ γ (q - (p + 1))) +
        F p q) := by
    intro q hq
    conv_lhs => rw [hγ, scat_rec w d.G Δ _ _ h1 h2 h3 q hq]
    rw [neg_mulVec, sum_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hF, smul_mulVec, add_mulVec, sum_mulVec]
    simp only [hγ, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have lF : ∀ q ≤ j, ∀ p < q, ∑ a, ‖F p q a‖ ≤
      (∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℝ)) *
        (ε * Λ * ∑ a, ‖γ (q - (p + 1)) a‖) := by
    intro q hq p hp
    rw [hF, Finset.sum_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_le_sum fun a _ => norm_sum_le _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [norm_mul, Complex.norm_natCast, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (lBD (r + 1) (by omega) (p - r) (by omega) _)
      (Nat.cast_nonneg _)
  have hch : ∀ p : ℕ, 1 + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℝ) =
      2 ^ (p + 1) := fun p => by
    have h := Nat.sum_range_choose (p + 1)
    rw [Finset.sum_range_succ'] at h
    have h' : (((∑ r ∈ Finset.range (p + 1), (p + 1).choose (r + 1)) +
        (p + 1).choose 0 : ℕ) : ℝ) = ((2 ^ (p + 1) : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    simp only [Nat.choose_zero_right, Nat.cast_one] at h'
    linarith
  have hsum : ∀ q, 1 ≤ q → ∀ (B : ℝ), 0 ≤ B → ∀ f : ℕ → ℝ,
      (∀ p < q, f p ≤ 2 ^ (p + 1) * (8 ^ ((q - (p + 1)) ^ 2) * (Λ ^ q * B))) →
      ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * f p ≤ 8 ^ (q ^ 2) * (Λ ^ q * B) := by
    intro q hq B hB f hf
    have h6 : ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * f p ≤
        (∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ (p + 1) *
          8 ^ ((q - (p + 1)) ^ 2)) * (Λ ^ q * B) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      refine (mul_le_mul_of_nonneg_left (hf p (Finset.mem_range.1 hp))
        (Nat.cast_nonneg _)).trans_eq (by ring)
    exact h6.trans (mul_le_mul_of_nonneg_right (scat_comb q hq)
      (mul_nonneg (pow_nonneg hΛ0 q) hB))
  have hγ0 : γ 0 = srcVec W x z₀ 1 := by
    rw [hγ, scat_der_zero, sub_mulVec, one_mulVec, hz₀]
    exact (((scatter_identity hH hβ hroot hG hW).2.2 x).1).symm
  have lγ : ∀ q ≤ j, ∑ a, ‖γ q a‖ ≤ 8 ^ (q ^ 2) * (Λ ^ q * Γ) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      rcases Nat.eq_zero_or_pos q with rfl | hq1
      · rw [hγ0]
        simpa using hΓ
      rw [hrec q hq1]
      refine (scat_l1_sum _ _ _).trans ?_
      simp only [Complex.norm_natCast]
      refine hsum q hq1 Γ hΓ0 _ fun p hp => ?_
      set m := q - (p + 1) with hm
      have hmq : m < q := by omega
      have h6 := ih m hmq (by omega)
      have hl0 : 0 ≤ ∑ a, ‖γ m a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h7 : ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ γ m) +
          F p q) a‖ ≤ 2 ^ (p + 1) * (Λ * ∑ a, ‖γ m a‖) := by
        have h8 : ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ γ m) +
            F p q) a‖ ≤
            (∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ γ m)) a‖) +
              ∑ a, ‖F p q a‖ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun a _ => norm_add_le _ _
        have h9 := lSG (p + 1) (by omega) (γ m)
        have h10 := lF q hq p hp
        rw [← hm] at h10
        have h11 : ε * Λ * ∑ a, ‖γ m a‖ ≤ Λ * ∑ a, ‖γ m a‖ := by
          rw [mul_assoc]
          exact mul_le_of_le_one_left (mul_nonneg hΛ0 hl0) hε1
        have h12 := mul_le_mul_of_nonneg_left h11 (Finset.sum_nonneg
          (s := Finset.range (p + 1)) fun r _ =>
            (Nat.cast_nonneg ((p + 1).choose (r + 1)) : (0:ℝ) ≤ _))
        refine h8.trans ((add_le_add h9 (h10.trans h12)).trans_eq ?_)
        rw [← hch p]
        ring
      refine h7.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h13 : Λ * Λ ^ m ≤ Λ ^ q := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hΛ1 (by omega)
      calc Λ * ∑ a, ‖γ m a‖ ≤ Λ * (8 ^ (m ^ 2) * (Λ ^ m * Γ)) :=
            mul_le_mul_of_nonneg_left h6 hΛ0
        _ = 8 ^ (m ^ 2) * (Λ * Λ ^ m * Γ) := by ring
        _ ≤ 8 ^ (m ^ 2) * (Λ ^ q * Γ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h13 hΓ0) (by positivity)
  -- the decomposition into a source with controlled form and a small rest
  have dec : ∀ q ≤ j, ∃ (z : Fin n → ℂ) (a : ℂ) (δ : Site l → ℂ),
      γ q = srcVec W x z a + δ ∧
      Real.sqrt (srcForm d ϖ W x z a) ≤ 2 ^ (q ^ 2) * (2 * S j) ^ q * r₀ ∧
      ∑ y, ‖δ y‖ ≤ 8 ^ (q ^ 2) * (Λ ^ q * (ε * Γ)) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      rcases Nat.eq_zero_or_pos q with rfl | hq1
      · refine ⟨z₀, 1, 0, by rw [hγ0, add_zero], by simp [← hr₀], ?_⟩
        simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
        positivity
      have key : ∀ p : ℕ, ∃ (z : Fin n → ℂ) (a : ℂ) (δ : Site l → ℂ), p < q →
          γ (q - (p + 1)) = srcVec W x z a + δ ∧
          Real.sqrt (srcForm d ϖ W x z a) ≤
            2 ^ ((q - (p + 1)) ^ 2) * (2 * S j) ^ (q - (p + 1)) * r₀ ∧
          ∑ y, ‖δ y‖ ≤ 8 ^ ((q - (p + 1)) ^ 2) * (Λ ^ (q - (p + 1)) * (ε * Γ)) := by
        intro p
        by_cases hp : p < q
        · obtain ⟨z, a, δ, h⟩ := ih (q - (p + 1)) (by omega) (by omega)
          exact ⟨z, a, δ, fun _ => h⟩
        · exact ⟨0, 0, 0, fun h => absurd h hp⟩
      choose zf af δf hf using key
      obtain ⟨pv, hpv⟩ : ∃ pv : ℕ → Fin n → ℂ, ∀ p, pv p =
          (toC W)ᵀ *ᵥ (derIter w (p + 1) d.G *ᵥ srcVec W x (zf p) (af p)) :=
        ⟨_, fun _ => rfl⟩
      have hA : ∀ z : Fin n → ℂ,
          Real.sqrt (‖WithLp.toLp 2 ((Rmat d * d.G * toC W) *ᵥ z)‖ ^ 2 +
            ϖ * ‖WithLp.toLp 2 z‖ ^ 2) = Real.sqrt (coeffSq d ϖ W z) := fun z => by
        rw [scat_coeffSq hH.1 hβ hroot hG]
      have hdu : ∀ p < q, Real.sqrt (coeffSq d ϖ W (scatJ d Δ W D *ᵥ pv p)) ≤
          2 * (S (p + 1) * Real.sqrt (srcForm d ϖ W x (zf p) (af p))) := by
        intro p hp
        rw [← hA]
        refine scat_dual _ _ ϖ _ hϖ (mul_nonneg (hS0 _) (Real.sqrt_nonneg _))
          (fun v v' => ?_) (pv p) (fun z => ?_)
        · rw [← scat_coeffMat hH.1 hβ hroot hG, hA, hA]
          exact hform v v'
        · rw [hA, hpv]
          have h6 : star z ⬝ᵥ ((toC W)ᵀ *ᵥ (derIter w (p + 1) d.G *ᵥ
                srcVec W x (zf p) (af p))) =
              star (srcVec W x z 0) ⬝ᵥ (derIter w (p + 1) d.G *ᵥ
                srcVec W x (zf p) (af p)) := by
            have hVt : ((toC W)ᵀ)ᴴ = toC W := by
              rw [← scat_toC_conj, conjTranspose_conjTranspose]
            rw [scat_adj_dot, hVt, (scat_src_zero d ϖ W x z).2]
          rw [h6]
          have h7 := (hsrc x i (zf p) (af p)).2 (p + 1) (by omega) (by omega) z 0
          rw [(scat_src_zero d ϖ W x z).1] at h7
          exact h7
      refine ⟨∑ p ∈ Finset.range q, (-((q.choose (p + 1) : ℕ) : ℂ)) •
          (scatJ d Δ W D *ᵥ pv p), 0,
        -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
          ((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ δf p) + F p q),
        ?_, ?_, ?_⟩
      · have e : ∀ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
              ((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ γ (q - (p + 1))) +
                F p q) =
            ((q.choose (p + 1) : ℕ) : ℂ) • (toC W *ᵥ (scatJ d Δ W D *ᵥ pv p)) +
              ((q.choose (p + 1) : ℕ) : ℂ) •
                ((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ δf p) +
                  F p q) := by
          intro p hp
          rw [← smul_add, (hf p (Finset.mem_range.1 hp)).1, mulVec_add, mulVec_add, add_assoc,
            hSb (derIter w (p + 1) d.G *ᵥ srcVec W x (zf p) (af p)), ← hpv]
        rw [hrec q hq1, (scat_src_zero d ϖ W x _).2, mulVec_sum, Finset.sum_congr rfl e,
          Finset.sum_add_distrib, neg_add]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mulVec_smul, neg_smul]
      · rw [(scat_src_zero d ϖ W x _).1, ← hA]
        refine (scat_qsum _ hϖ.le _ _ _).trans ?_
        have h8 : ∀ p ∈ Finset.range q, ‖-((q.choose (p + 1) : ℕ) : ℂ)‖ *
              Real.sqrt (‖WithLp.toLp 2 ((Rmat d * d.G * toC W) *ᵥ
                  (scatJ d Δ W D *ᵥ pv p))‖ ^ 2 +
                ϖ * ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ pv p)‖ ^ 2) ≤
            2 * (((q.choose (p + 1) : ℕ) : ℝ) * S (p + 1) *
              (2 ^ ((q - (p + 1)) ^ 2) * (2 * S j) ^ (q - (p + 1)) * r₀)) := by
          intro p hp
          have hp' := Finset.mem_range.1 hp
          rw [norm_neg, Complex.norm_natCast, hA]
          have h9 := (hdu p hp').trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hf p hp').2.1 (hS0 (p + 1))) (by norm_num))
          refine (mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg _)).trans_eq (by ring)
        refine (Finset.sum_le_sum h8).trans ?_
        rw [← Finset.mul_sum]
        exact scat_Mstep q hq1 S (S j) r₀ (hS1 j) (Real.sqrt_nonneg _)
          fun p hp => ⟨hS0 _, hSm (by omega)⟩
      · refine (scat_l1_sum _ _ _).trans ?_
        simp only [Complex.norm_natCast]
        refine hsum q hq1 (ε * Γ) (mul_nonneg hε hΓ0) _ fun p hp => ?_
        have hδ := (hf p hp).2.2
        set m := q - (p + 1) with hm
        have h6 := lγ m (by omega)
        have h7 : ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ δf p) +
            F p q) a‖ ≤ 2 ^ (p + 1) * (Λ * (8 ^ (m ^ 2) * (Λ ^ m * (ε * Γ)))) := by
          have h8 : ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ δf p) +
              F p q) a‖ ≤
              (∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ δf p)) a‖) +
                ∑ a, ‖F p q a‖ := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun a _ => norm_add_le _ _
          have h9 := (lSG (p + 1) (by omega) (δf p)).trans (mul_le_mul_of_nonneg_left hδ hΛ0)
          have h10 := lF q hq p hp
          rw [← hm] at h10
          have h11 : ε * Λ * ∑ a, ‖γ m a‖ ≤ Λ * (8 ^ (m ^ 2) * (Λ ^ m * (ε * Γ))) := by
            refine (mul_le_mul_of_nonneg_left h6 (mul_nonneg hε hΛ0)).trans_eq (by ring)
          have h12 := mul_le_mul_of_nonneg_left h11 (Finset.sum_nonneg
            (s := Finset.range (p + 1)) fun r _ =>
              (Nat.cast_nonneg ((p + 1).choose (r + 1)) : (0:ℝ) ≤ _))
          refine h8.trans ((add_le_add h9 (h10.trans h12)).trans_eq ?_)
          rw [← hch p]
          ring
        refine h7.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h13 : Λ * Λ ^ m ≤ Λ ^ q := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hΛ1 (by omega)
        calc Λ * (8 ^ (m ^ 2) * (Λ ^ m * (ε * Γ))) = 8 ^ (m ^ 2) * (Λ * Λ ^ m * (ε * Γ)) := by
              ring
          _ ≤ 8 ^ (m ^ 2) * (Λ ^ q * (ε * Γ)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h13 (mul_nonneg hε hΓ0)) (by positivity)
  -- the column
  have hcol : (Rmat d * derIter w j (gB d Δ)) *ᵥ Pi.single x 1 =
      ∑ p ∈ Finset.range (j + 1), ((j.choose p : ℕ) : ℂ) •
        ((Rmat d * derIter w p d.G) *ᵥ γ (j - p)) := by
    rw [congrArg (derIter w j) h5, scat_der_mul, Matrix.mul_sum, sum_mulVec]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, smul_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec, hγ]
  have hterm : ∀ p ∈ Finset.range (j + 1),
      wNorm 4 d.mass (((j.choose p : ℕ) : ℂ) • ((Rmat d * derIter w p d.G) *ᵥ γ (j - p))) +
        Real.sqrt (l2sq (((j.choose p : ℕ) : ℂ) •
          ((Rmat d * derIter w p d.G) *ᵥ γ (j - p)))) ≤
      ((j.choose p : ℕ) : ℝ) * (S p * (2 ^ ((j - p) ^ 2) * (2 * S j) ^ (j - p) * r₀)) +
        ((j.choose p : ℕ) : ℝ) * (S j * Real.sqrt (2 * g) *
          (8 ^ (j ^ 2) * Λ ^ j * ε * Γ)) := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    have hpm : p ≤ m0 := by omega
    rw [scat_N_smul _ hc, Complex.norm_natCast, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨z, a, δ, h6, h7, h8⟩ := dec (j - p) (by omega)
    rw [h6, mulVec_add]
    refine (scat_N_add _ hc _ _).trans (add_le_add ?_ ?_)
    · have h9 := (hsrc x i z a).1 p hpm d.G (Set.mem_insert _ _)
      rw [add_comm] at h9
      exact h9.trans (mul_le_mul_of_nonneg_left h7 (hS0 p))
    · have h9 := scat_N_mulVec d.mass hc (Rmat d * derIter w p d.G) δ (S p * Real.sqrt (2 * g))
        (fun y => (scat_site_col (hsites y y) i hpm).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hyϖ y)) (hS0 p)))
      refine h9.trans ?_
      have h10 : 8 ^ ((j - p) ^ 2) * (Λ ^ (j - p) * (ε * Γ)) ≤ 8 ^ (j ^ 2) * Λ ^ j * ε * Γ := by
        have h11 : (8 : ℝ) ^ ((j - p) ^ 2) ≤ 8 ^ (j ^ 2) :=
          pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
        have h12 : Λ ^ (j - p) ≤ Λ ^ j := pow_le_pow_right₀ hΛ1 (by omega)
        have h13 := mul_le_mul h11 (mul_le_mul_of_nonneg_right h12 (mul_nonneg hε hΓ0))
          (mul_nonneg (pow_nonneg hΛ0 _) (mul_nonneg hε hΓ0)) (by positivity)
        exact h13.trans_eq (by ring)
      calc (∑ y, ‖δ y‖) * (S p * Real.sqrt (2 * g))
          ≤ (8 ^ (j ^ 2) * Λ ^ j * ε * Γ) * (S j * Real.sqrt (2 * g)) :=
            mul_le_mul (h8.trans h10)
              (mul_le_mul_of_nonneg_right (hSm (by omega)) (Real.sqrt_nonneg _))
              (mul_nonneg (hS0 p) (Real.sqrt_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hΛ0 _)) hε) hΓ0)
        _ = _ := by ring
  rw [hcol]
  refine (scat_N_sum _ hc _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib]
  refine add_le_add (scat_main_sum j S hSm hS1 r₀ (Real.sqrt_nonneg _)) (le_of_eq ?_)
  rw [← Finset.sum_mul]
  congr 1
  have h := Nat.sum_range_choose j
  exact_mod_cast h

/-- The term of the commutators of `Δ` in (25.9) [eq:G103] is at most `e^{−τt−1}`: its size is
`e^{−t/2}` times powers `e^{O(τt)}` with exponent at most `7τ(k+15)t`. -/
private theorem scat_small {k i : ℕ} {b τ α t K Si Sm ε Γ : ℝ} (hex : TestExp k b τ α) (ht : 0 < t)
    (htl : 100 ≤ t) (h1C : 1 ≤ α * t) (h100 : 100 * (α * t) ≤ τ * t) (hi : i ≤ k + 10)
    (h3k : 3 * ((k : ℝ) + 10) ^ 2 ≤ α * t) (hK0 : 0 ≤ K) (hKe : K ≤ Real.exp (α * t))
    (hSi : 0 ≤ Si) (hSim : Si ≤ Sm) (hSm : 1 ≤ Sm) (hS2 : 2 * Sm ≤ α * t) (hε0 : 0 ≤ ε)
    (hεe : ε ≤ Real.exp (2 * (α * t) - t / 2)) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ Real.exp (6 * τ * t)) :
    2 ^ i * (Si * Real.sqrt (2 * Real.exp (α * t)) * (8 ^ (i ^ 2) *
      ((1 + K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp (α * t))) *
        (2 * Sm * Real.exp (α * t))) ^ i * ε * Γ)) ≤ Real.exp (-(τ * t) - 1) := by
  have hiR : (i : ℝ) ≤ k + 10 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3i : 3 * (i : ℝ) ^ 2 ≤ α * t := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi0 hiR 2) (by norm_num)) h3k
  have hiα : (i : ℝ) ≤ α * t := by
    have h1 : (i : ℝ) ≤ 3 * (i : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp
      · have : (1 : ℝ) ≤ i := by exact_mod_cast h
        nlinarith
    linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have heα : α * t ≤ Real.exp (α * t) := by linarith [Real.add_one_le_exp (α * t)]
  have he2 : 2 ≤ Real.exp (α * t) := h2e.trans (Real.exp_le_exp.2 h1C)
  have he0 : 0 ≤ Real.exp (α * t) := (Real.exp_pos _).le
  have b1 : (2 : ℝ) ^ i ≤ Real.exp (α * t) := by
    refine (pow_le_pow_left₀ zero_le_two h2e i).trans ?_
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.exp_le_exp.2 hiα
  have b2 : Si ≤ Real.exp (α * t) := by linarith
  have b3 : Real.sqrt (2 * Real.exp (α * t)) ≤ Real.exp (α * t) := by
    rw [Real.sqrt_le_left he0, sq]
    exact mul_le_mul_of_nonneg_right he2 he0
  have b4 : (8 : ℝ) ^ (i ^ 2) ≤ Real.exp (α * t) := by
    have h1 : (8 : ℝ) ≤ Real.exp 3 := by
      have h3 := pow_le_pow_left₀ zero_le_two h2e 3
      rw [← Real.exp_natCast_mul] at h3
      norm_num at h3
      exact h3
    refine (pow_le_pow_left₀ (by norm_num) h1 _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    push_cast
    linarith
  have hg2 : 2 * Sm * Real.exp (α * t) ≤ Real.exp (2 * (α * t)) := by
    rw [two_mul (α * t), Real.exp_add]
    exact mul_le_mul_of_nonneg_right (hS2.trans heα) he0
  have hg20 : 0 ≤ 2 * Sm * Real.exp (α * t) := mul_nonneg (by linarith) he0
  have hτt : 0 ≤ τ * t := mul_nonneg hex.test.1.le ht.le
  have b5 : (1 + K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp (α * t))) *
      (2 * Sm * Real.exp (α * t)) ≤ Real.exp (6 * (α * t) + 6 * τ * t) := by
    have h1 : K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp (α * t)) ≤
        Real.exp (3 * (α * t) + 6 * τ * t) := by
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hKe (Real.exp_pos (6 * τ * t)).le) hg2
        hg20 (mul_nonneg he0 (Real.exp_pos _).le)
      refine h2.trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h3 : 1 + K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp (α * t)) ≤
        Real.exp (4 * (α * t) + 6 * τ * t) := by
      have h4 : (1 : ℝ) ≤ Real.exp (3 * (α * t) + 6 * τ * t) := Real.one_le_exp (by linarith)
      have h5 : 2 * Real.exp (3 * (α * t) + 6 * τ * t) ≤
          Real.exp (4 * (α * t) + 6 * τ * t) := by
        have h6 := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (3 * (α * t) + 6 * τ * t)).le
        rw [← Real.exp_add] at h6
        exact h6.trans (Real.exp_le_exp.2 (by linarith))
      linarith
    refine (mul_le_mul h3 hg2 hg20 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hΛ0 : 0 ≤ (1 + K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp (α * t))) *
      (2 * Sm * Real.exp (α * t)) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) hg20))
      hg20
  have b7 := pow_le_pow_left₀ hΛ0 b5 i
  rw [← Real.exp_natCast_mul] at b7
  generalize (1 + K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp (α * t))) *
    (2 * Sm * Real.exp (α * t)) = Λ at b7 hΛ0 ⊢
  have prod : 2 ^ i * (Si * Real.sqrt (2 * Real.exp (α * t)) * (8 ^ (i ^ 2) * Λ ^ i * ε * Γ)) ≤
      Real.exp (α * t) * (Real.exp (α * t) * Real.exp (α * t) * (Real.exp (α * t) *
        Real.exp ((i : ℝ) * (6 * (α * t) + 6 * τ * t)) * Real.exp (2 * (α * t) - t / 2) *
        Real.exp (6 * τ * t))) := by
    have p1 := mul_le_mul b4 b7 (pow_nonneg hΛ0 _) he0
    have p2 := mul_le_mul p1 hεe hε0 (mul_nonneg he0 (Real.exp_pos _).le)
    have p3 := mul_le_mul p2 hΓ hΓ0
      (mul_nonneg (mul_nonneg he0 (Real.exp_pos _).le) (Real.exp_pos _).le)
    have p4 := mul_le_mul b2 b3 (Real.sqrt_nonneg _) he0
    have p5 := mul_le_mul p4 p3
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hΛ0 _)) hε0) hΓ0)
      (mul_nonneg he0 he0)
    exact mul_le_mul b1 p5 (mul_nonneg (mul_nonneg hSi (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hΛ0 _)) hε0) hΓ0)) he0
  refine prod.trans ?_
  simp only [← Real.exp_add]
  rw [Real.exp_le_exp]
  have hτ0 := hex.test.1
  have hα := hex.cap
  have hτk : τ * (1000 * ((k : ℝ) + 15)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hex.test.2.trans (min_le_right _ _))
  have h1 : 6 * α + (i : ℝ) * (6 * α + 6 * τ) + 7 * τ ≤ 7 * τ * ((k : ℝ) + 15) := by
    have h2 : (i : ℝ) * (6 * α + 6 * τ) ≤ ((k : ℝ) + 10) * (6 * (τ / 100) + 6 * τ) :=
      mul_le_mul hiR (by linarith [hα.2]) (by linarith [hα.1]) (by positivity)
    nlinarith [hα.2, mul_nonneg hτ0.le hk0]
  have h3 : (6 * α + (i : ℝ) * (6 * α + 6 * τ) + 7 * τ) * t ≤ 7 / 1000 * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht.le
  have h4 : 6 * (α * t) + (i : ℝ) * (6 * (α * t) + 6 * τ * t) + 7 * (τ * t) =
      (6 * α + (i : ℝ) * (6 * α + 6 * τ) + 7 * τ) * t := by ring
  linarith

/-- (25.9) [eq:G103]: for `0 ≤ j ≤ m = k + 10`,
`‖(1+ρ_{·x})^jRG^be_x‖_{4,c} + ‖(1+ρ_{·x})^jRG^be_x‖₂ ≤ C_j(1+S_j)^{2j+6}√(y^b_x)`, where `C_j`
depends on `j` and the source constants enter through the order `j` only. -/
theorem patch_columns : ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ},
      FixedConst κm κp clo chi k S q Hn Cpol →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      ∀ I, FrozenTests d (Δc I) τ t → ∀ x, ∀ j ≤ k + 10,
        wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc I)) *ᵥ Pi.single x 1) a) +
          Real.sqrt (l2sq fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc I)) *ᵥ Pi.single x 1) a) ≤
        Cj j * (1 + S j) ^ (2 * j + 6) * Real.sqrt (gB d (Δc I) x x).im := by
  refine ⟨fun j => 16 ^ j * (4 * 2 ^ (j ^ 2 + 2 * j + 1) + 7), fun j => by positivity, ?_⟩
  intro κm κp clo chi k S q Hn Cpol hF
  obtain ⟨C₁, hC₁, hcolumn⟩ := scatter_column hF
  have hS1 := hF.sources_one
  have hSk := hS1 (k + 10)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpol := hF.pol
  set C₀ := C₁ + Cpol + 2 * S (k + 10) + 3 * ((k : ℝ) + 10) ^ 2 with hC₀
  have hq : 0 ≤ 3 * ((k : ℝ) + 10) ^ 2 := by positivity
  refine ⟨C₀, by rw [hC₀]; linarith, ?_⟩
  intro An b τ α hex l _ H Δall E d cg Δc Sc t X κ hm hC hR I hFT x j hj
  have hlu : 0 ≤ Real.log (Real.exp 1 * d.m) := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have hC1' : C₁ * Real.log (Real.exp 1 * d.m) ≤ α * t :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [hC₀]; linarith) hlu) hC
  obtain ⟨hr, hβ, hGe, hGy, hye⟩ := scat_data hR
  obtain ⟨ht, hC0, hK1, hKe, h100, h200⟩ :=
    scat_rows (C₀ := C₀) (Cpol := Cpol) hex hm hF.pol (by rw [hC₀]; linarith)
      (by rw [hC₀]; linarith) hC
  have h1C : 1 ≤ α * t := le_trans (by rw [hC₀]; linarith) hC0
  have hS2 : 2 * S (k + 10) ≤ α * t := le_trans (by rw [hC₀]; linarith) hC0
  have h3k : 3 * ((k : ℝ) + 10) ^ 2 ≤ α * t := le_trans (by rw [hC₀]; linarith) hC0
  obtain ⟨n, W, D, hP⟩ := hR.coeff I
  have hz := hcolumn An b τ α hex l H Δall E d cg Δc Sc t X κ hm hC1' hR I hFT n W D hP x
  obtain ⟨K, hKdef⟩ : ∃ K, K = d.m ^ Cpol := ⟨_, rfl⟩
  rw [← hKdef] at hK1 hKe hP hR
  have hK0 : 0 ≤ K := by linarith
  have he1 : 1 ≤ Real.exp (α * t) := Real.one_le_exp (by linarith)
  have hτ := hex.test
  have hα := hex.cap
  have htl : 100 ≤ t := by
    have h1 : α ≤ 1 / 100 := by
      have h2 : τ ≤ 1 / 200 / 200 := hτ.2.trans ((min_le_left _ _).trans (by
        have := hex.reg.2
        linarith))
      linarith [hα.2]
    nlinarith
  obtain ⟨hjj, hϖ1, hϖ2⟩ := scat_norm_rows hK0 hKe h1C h100 h200
  have core := scat_norm_core (g := Real.exp (α * t)) (M := 2 * Real.exp (5 * τ * t))
    (jj := Real.exp (6 * τ * t)) (ϖ := Real.exp (-(b * t))) hr hβ hR.root hR.resolvent hP.factors
    hK0 hKe he1 hGe (by positivity) (fun a b => (hFT a).2 b) hjj (Real.exp_pos _).le hϖ1 hϖ2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = K * Real.exp (-(t / 2)) / d.m := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ div_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) hR.size_pos.le
  have hρe : ρ ≤ Real.exp (α * t - t / 2) := by
    rw [hρ]
    refine (div_le_self (mul_nonneg hK0 (Real.exp_pos _).le) hm).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hKe (Real.exp_pos _).le
  have hαt : α * t ≤ t / 100 := by
    have h1 : α ≤ 1 / 100 := by
      have h2 : τ ≤ 1 / 200 / 200 := hτ.2.trans ((min_le_left _ _).trans (by
        have := hex.reg.2
        linarith))
      linarith [hα.2]
    nlinarith
  have hρ1 : ρ ≤ 1 := hρe.trans (by
    rw [← Real.exp_zero, Real.exp_le_exp]
    linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = K * ρ := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := hε ▸ mul_nonneg hK0 hρ0
  have hεe : ε ≤ Real.exp (2 * (α * t) - t / 2) := by
    rw [hε]
    refine (mul_le_mul hKe hρe hρ0 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  have hε1 : ε ≤ 1 := hεe.trans (by
    rw [← Real.exp_zero, Real.exp_le_exp]
    linarith)
  have hΔε : ∀ i : Fin 4, ∀ r, 1 ≤ r →
      ∑ a, ∑ b, ‖derIter (chord (ellOf d) i) r (Δc I) a b‖ ≤ ε := fun i r hr1 => by
    refine (change_der hK0 hR.size_pos hR.width (hR.change I) i r hr1).trans ?_
    rw [hε, ← hρ]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ0 hρ1 (by omega)) hK0
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ, Γ = 1 + 2 * K ^ 2 * Real.exp (5 * τ * t) := ⟨_, rfl⟩
  have hΓ : ∑ a, ‖srcVec W x (freeCoef d (Δc I) W D x) 1 a‖ ≤ Γ := by
    have h1 := scat_free (d := d) hP.factors hK0 (M := 2 * Real.exp (5 * τ * t)) (by positivity)
      (fun a b => (hFT a).2 b) x
    have h2 := (scat_W_l1 hP.factors (freeCoef d (Δc I) W D x)).trans
      (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    have h3 : Real.sqrt K * (K * (Real.sqrt K * (2 * Real.exp (5 * τ * t)))) =
        2 * K ^ 2 * Real.exp (5 * τ * t) := by
      have := Real.mul_self_sqrt hK0
      linear_combination (2 * K * Real.exp (5 * τ * t)) * this
    have h4 : ∑ a, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) a‖ = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    have h5 : ∑ a, ‖srcVec W x (freeCoef d (Δc I) W D x) 1 a‖ ≤
        (∑ a, ‖(toC W *ᵥ freeCoef d (Δc I) W D x) a‖) +
          ∑ a, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) a‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => norm_add_le _ _
    rw [h4] at h5
    rw [h3] at h2
    rw [hΓdef]
    linarith
  obtain ⟨z, hzdef⟩ : ∃ z, z = Real.sqrt (gB d (Δc I) x x).im := ⟨_, rfl⟩
  rw [← hzdef]
  have hyb := (hFT x).1
  have hy0 : 0 ≤ (gB d (Δc I) x x).im := le_trans (by positivity) hyb
  have hzlow : Real.exp (-(τ * t) - 1) ≤ z := by
    rw [hzdef]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hyb)
    have h1 : Real.exp (-(τ * t) - 1) ^ 2 = Real.exp (-(2 * τ * t)) * Real.exp (-2) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      push_cast
      ring_nf
    have h2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (2 : ℝ)])
    rw [h1, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hz0 : 0 ≤ z := hzdef ▸ Real.sqrt_nonneg _
  have hr0 : Real.sqrt (srcForm d (Real.exp (-(b * t))) W x (freeCoef d (Δc I) W D x) 1) ≤
      Real.sqrt 2 * z := by
    rw [hzdef, ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt hz
  -- the term of the commutators of `Δ`
  have hΓ0 : 0 ≤ Γ := by
    rw [hΓdef]
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (Real.exp_pos _).le)
  have b6 : Γ ≤ Real.exp (6 * τ * t) := by
    have h1 : K ^ 2 ≤ Real.exp (2 * (α * t)) := by
      rw [two_mul (α * t), Real.exp_add, sq]
      exact mul_le_mul hKe hKe hK0 (Real.exp_pos _).le
    have h2 : 2 * K ^ 2 * Real.exp (5 * τ * t) ≤ 2 * Real.exp (2 * (α * t) + 5 * τ * t) := by
      rw [Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
        zero_le_two
    have h3 : (1 : ℝ) ≤ Real.exp (2 * (α * t) + 5 * τ * t) := Real.one_le_exp (by linarith)
    have h4 : 3 * Real.exp (2 * (α * t) + 5 * τ * t) ≤
        Real.exp 2 * Real.exp (2 * (α * t) + 5 * τ * t) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
    rw [← Real.exp_add] at h4
    have h5 : Real.exp (2 + (2 * (α * t) + 5 * τ * t)) ≤ Real.exp (6 * τ * t) :=
      Real.exp_le_exp.2 (by linarith)
    rw [hΓdef]
    linarith
  have hT : ∀ i : ℕ, i ≤ k + 10 →
      2 ^ i * (S i * Real.sqrt (2 * Real.exp (α * t)) * (8 ^ (i ^ 2) *
        ((1 + K * Real.exp (6 * τ * t) * (2 * S (k + 10) * Real.exp (α * t))) *
          (2 * S (k + 10) * Real.exp (α * t))) ^ i * ε * Γ)) ≤ z := by
    intro i hi
    have h := scat_small (i := i) (K := K) (Si := S i) (Sm := S (k + 10)) (ε := ε) (Γ := Γ)
      hex ht htl h1C h100 hi h3k hK0 hKe (zero_le_one.trans (hS1 i))
      (hF.sources_mono hi) hSk hS2 hε0 hεe hΓ0 b6
    exact h.trans hzlow
  have hmass : ∀ a, 0 < d.mass a := fun a => by
    have h1 : 0 < d.y a := hR.root.2.2 a
    exact mul_pos (div_pos hβ hR.size_pos) (pow_pos h1 2)
  have hh : 0 < d.h := div_pos hβ hR.size_pos
  have col : ∀ (i : Fin 4) (p : ℕ), p ≤ k + 10 →
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) p (gB d (Δc I))) *ᵥ Pi.single x 1) +
        Real.sqrt (l2sq
          ((Rmat d * derIter (chord (ellOf d) i) p (gB d (Δc I))) *ᵥ Pi.single x 1)) ≤
        2 ^ (p ^ 2 + 2 * p) * (1 + S p) ^ (p + 1) * (Real.sqrt 2 * z) + z := by
    intro i p hp
    refine (scat_col_core hr hβ hR.root hR.resolvent hmass hP.factors hK0 hP.sources hR.sites
      hS1 hF.sources_mono (Real.exp_pos _) (by
        rw [← Real.exp_zero, Real.exp_le_exp]
        have := hex.reg.1
        nlinarith) (Real.exp_pos _).le core.1 core.2 he1 hGe
      (fun a => (hGy a).le.trans (hye a)) i hε0 hε1 (hΔε i) x hΓ hp).trans
      (add_le_add ?_ (hT p hp))
    have hSp : 0 ≤ S p := by linarith [hS1 p]
    exact mul_le_mul_of_nonneg_left hr0
      (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
  refine scat_final d hmass hh _ x j S hF.sources_mono hS1 z hz0 (fun i => col i j hj) ?_
  have h0 := col 0 0 (Nat.zero_le _)
  simpa [derIter] using h0

end AndersonEdge
