module

public import AndersonEdge.Returns.FrozenDecay
public import AndersonEdge.Returns.Scatter

/-!
# One component: coefficients from the rank, mixed blocks and the trace bound (§25.6)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ}

/-! ### Preliminaries: norms, the resolvent, the source bounds and the chords -/

private theorem blk_nrm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

private theorem blk_nrm_le {ι : Type*} [Fintype ι] (v : ι → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∑ i, ‖v i‖ ^ 2 ≤ c ^ 2) : ‖WithLp.toLp 2 v‖ ≤ c := by
  rw [← blk_nrm_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) hc).1 h

private theorem blk_dot_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  rw [blk_nrm_sq]
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem blk_adj_dot {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ)
    (u : α → ℂ) (v : β → ℂ) : star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

private theorem blk_entry {α β : Type*} [Fintype β] (M : Matrix α β ℂ) (g : ℝ)
    (h : ∀ a b, ‖M a b‖ ≤ g) (y : β → ℂ) (a : α) : ‖(M *ᵥ y) a‖ ≤ g * ∑ b, ‖y b‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)

private theorem blk_entrySum {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (c : ℝ)
    (y : β → ℂ) (hy : ∀ b, ‖y b‖ ≤ c) : ∑ a, ‖(M *ᵥ y) a‖ ≤ (∑ a, ∑ b, ‖M a b‖) * c := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hy b) (norm_nonneg _)

private theorem blk_toC_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem blk_toC_conj {α β : Type*} (A : Matrix α β ℝ) : (toC A)ᴴ = (toC A)ᵀ := by
  ext a b
  simp [toC]

private theorem blk_factor {Δ : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (hW : Factors Δ W D K) :
    Δ = toC W * toC D * (toC W)ᵀ := by
  rw [hW.eq, blk_toC_mul, blk_toC_mul]
  rfl

private theorem blk_herm {Δ : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (hW : Factors Δ W D K) : Δ.IsHermitian := by
  have h : Δ = toC (W * D * Wᵀ) := hW.eq
  rw [h, IsHermitian, blk_toC_conj, toC, ← transpose_map, transpose_mul, transpose_mul,
    transpose_transpose, hW.symm.eq, Matrix.mul_assoc]

section Resolvent

variable {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}

private theorem blk_imform {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (((1 / (2 * Complex.I)) • (M - Mᴴ)) *ᵥ v) =
      (((star v ⬝ᵥ (M *ᵥ v)).im : ℝ) : ℂ) := by
  have h : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [blk_adj_dot, conjTranspose_conjTranspose, star_dotProduct]
  rw [smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, h, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  push_cast
  field_simp

private theorem blk_base (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    fieldPencil H E d.β d.ν * d.G = 1 ∧ d.G * fieldPencil H E d.β d.ν = 1 := by
  rw [hG]
  exact ⟨mul_nonsing_inv _ hroot.1, nonsing_inv_mul _ hroot.1⟩

private theorem blk_imG (hH : H.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (1 / (2 * Complex.I)) • (d.G - d.Gᴴ) = (Rmat d * d.G)ᴴ * (Rmat d * d.G) := by
  obtain ⟨h1, -⟩ := blk_base hroot hG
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
private theorem blk_ward (hH : H.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (ξ : Site l → ℂ) :
    (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ ξ)‖ ^ 2 := by
  have h := blk_imform d.G ξ
  rw [blk_imG hH hβ hroot hG, ← mulVec_mulVec, blk_adj_dot, conjTranspose_conjTranspose,
    blk_dot_self] at h
  exact_mod_cast h.symm

private theorem blk_gB (hH : H.IsHermitian) (hΔ : Δ.IsHermitian) (hβ : 0 < d.β)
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

private theorem blk_res (hH : H.IsHermitian) (hΔ : Δ.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    gB d Δ = d.G - d.G * Δ * gB d Δ ∧ gB d Δ = d.G - gB d Δ * Δ * d.G := by
  obtain ⟨h1, h2⟩ := blk_base hroot hG
  have h3 := blk_gB hH hΔ hβ hroot hG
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

private theorem blk_VJV {α β : Type*} [Fintype α] [Fintype β] (V : Matrix α β ℂ)
    (D : Matrix β β ℂ) (G : Matrix α α ℂ) :
    V * (D - D * Vᵀ * G * V * D) * Vᵀ = V * D * Vᵀ - V * D * Vᵀ * G * (V * D * Vᵀ) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- The dual form of the bound: a vector `p` with `|⟨z, p⟩| ≤ c‖B_e z‖` has `‖B_e Jp‖ ≤ 2c`. -/
private theorem blk_dual {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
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
      dotProduct_smul, blk_adj_dot, conjTranspose_conjTranspose, blk_dot_self, blk_dot_self,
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
private theorem blk_qnorm {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ) (z : β → ℂ) :
    Real.sqrt (‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 z‖ ^ 2) =
      ‖WithLp.toLp 2 (Sum.elim (A *ᵥ z) ((Real.sqrt ϖ : ℂ) • z))‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (Sum.elim (A *ᵥ z) ((Real.sqrt ϖ : ℂ) • z))))]
  congr 1
  rw [blk_nrm_sq, blk_nrm_sq, blk_nrm_sq, Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hϖ]

private theorem blk_qsum {α β ι : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ) (s : Finset ι) (c : ι → ℂ) (f : ι → β → ℂ) :
    Real.sqrt (‖WithLp.toLp 2 (A *ᵥ ∑ i ∈ s, c i • f i)‖ ^ 2 +
        ϖ * ‖WithLp.toLp 2 (∑ i ∈ s, c i • f i)‖ ^ 2) ≤
      ∑ i ∈ s, ‖c i‖ *
        Real.sqrt (‖WithLp.toLp 2 (A *ᵥ f i)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 (f i)‖ ^ 2) := by
  simp only [blk_qnorm A hϖ]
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

section Factor

variable {Δ : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin n) ℝ}
  {D : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}

/-- `‖Wz‖₁ ≤ √K‖z‖`. -/
private theorem blk_W_l1 (hW : Factors Δ W D K) (z : Fin n → ℂ) :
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
  rw [← blk_nrm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem blk_WT (hW : Factors Δ W D K) (hK : 0 ≤ K) (u : Site l → ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hu : ∀ a, ‖u a‖ ≤ c) :
    ‖WithLp.toLp 2 ((toC W)ᵀ *ᵥ u)‖ ≤ Real.sqrt K * c := by
  refine blk_nrm_le _ _ (mul_nonneg (Real.sqrt_nonneg _) hc) ?_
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

end Factor

private theorem blk_coeffMat {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hH : H.IsHermitian) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ) :
    coeffMat d ϖ W =
      (Rmat d * d.G * toC W)ᴴ * (Rmat d * d.G * toC W) + (ϖ : ℂ) • 1 := by
  unfold coeffMat
  rw [blk_imG hH hβ hroot hG, conjTranspose_mul (Rmat d * d.G), blk_toC_conj]
  simp only [Matrix.mul_assoc]

private theorem blk_coeffSq {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hH : H.IsHermitian) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ)
    (z : Fin n → ℂ) :
    coeffSq d ϖ W z = ‖WithLp.toLp 2 ((Rmat d * d.G * toC W) *ᵥ z)‖ ^ 2 +
      ϖ * ‖WithLp.toLp 2 z‖ ^ 2 := by
  unfold coeffSq
  rw [blk_ward hH hβ hroot hG, blk_nrm_sq z, mulVec_mulVec]

/-- `t > 0`, `u^{C_pol} ≤ e^{αt}`, `100αt ≤ τt` and `200τt ≤ bt`. -/
private theorem blk_rows {k : ℕ} {b τ α u Cpol C₀ t : ℝ} (h : TestExp k b τ α) (hu : 1 ≤ u)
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
private theorem blk_data {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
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

/-- The entries of `∂^j A`: `(w_a − w_b)^j A_ab`. -/
private theorem blk_der_apply (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    rw [derIter, Function.iterate_succ_apply']
    change der w (derIter w j A) a b = _
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

private theorem blk_der_zero (w : Site l → ℝ) (A : Matrix (Site l) (Site l) ℂ) :
    derIter w 0 A = A := rfl

private theorem blk_der_add (w : Site l → ℝ) (j : ℕ) (A B : Matrix (Site l) (Site l) ℂ) :
    derIter w j (A + B) = derIter w j A + derIter w j B := by
  ext a b
  simp only [blk_der_apply, Matrix.add_apply]
  ring

private theorem blk_der_one (w : Site l → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    derIter w j (1 : Matrix (Site l) (Site l) ℂ) = 0 := by
  ext a b
  rw [blk_der_apply, Matrix.zero_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp [zero_pow (by omega : j ≠ 0)]
  · simp

/-- The Leibniz rule `∂^q(AB) = ∑_p C(q,p) ∂^pA ∂^{q−p}B`. -/
private theorem blk_der_mul (w : Site l → ℝ) (q : ℕ) (A B : Matrix (Site l) (Site l) ℂ) :
    derIter w q (A * B) = ∑ p ∈ Finset.range (q + 1),
      ((q.choose p : ℕ) : ℂ) • (derIter w p A * derIter w (q - p) B) := by
  ext a c
  simp only [blk_der_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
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
private theorem blk_abs_sin_shift (x : ℝ) (k : ℤ) :
    |Real.sin (x + k * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  simp

/-- `|sin(π(a − b)/l)| = sin(π d/l)` with `d` the cyclic distance of `a, b`, and Jordan's
inequality `2d/l ≤ sin(π d/l) ≤ π d/l`. -/
private theorem blk_sin_cyc (a b : ZMod l) :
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
      field_simp, blk_abs_sin_shift]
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
private theorem blk_circle (a b : ZMod l) :
    |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤
        |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| +
        |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| := by
  obtain ⟨hs, -, -⟩ := blk_sin_cyc a b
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
private theorem blk_chord_lip (ℓ : ℝ) (hℓ : 0 < ℓ) (i : Fin 4) (a b : Site l) :
    |chord ℓ i a - chord ℓ i b| ≤ (torusDist a b : ℝ) / ℓ := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  obtain ⟨c1, s1, -⟩ := blk_circle a.1 b.1
  obtain ⟨c2, s2, -⟩ := blk_circle a.2 b.2
  obtain ⟨-, -, u1⟩ := blk_sin_cyc a.1 b.1
  obtain ⟨-, -, u2⟩ := blk_sin_cyc a.2 b.2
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
private theorem blk_chord_lower (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Site l) :
    (torusDist a b : ℝ) / ℓ ≤ Real.pi / 2 * ∑ i : Fin 4, |chord ℓ i a - chord ℓ i b| := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  obtain ⟨-, -, l1⟩ := blk_circle a.1 b.1
  obtain ⟨-, -, l2⟩ := blk_circle a.2 b.2
  obtain ⟨-, j1, -⟩ := blk_sin_cyc a.1 b.1
  obtain ⟨-, j2, -⟩ := blk_sin_cyc a.2 b.2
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

omit [NeZero l] in
private theorem blk_site_vec (x z : Site l) (c : Fin 1 → ℂ) (a : ℂ) :
    srcVec (siteCol z) x c a = Pi.single z (c 0) + Pi.single x a := by
  unfold srcVec
  congr 1
  funext y
  simp [toC, siteCol, mulVec, dotProduct, Pi.single_apply]
  split_ifs <;> simp

omit [NeZero l] in
private theorem blk_star_single {ι : Type*} [DecidableEq ι] (z : ι) :
    star (Pi.single z (1 : ℂ) : ι → ℂ) = Pi.single z 1 := by
  funext a
  by_cases h : a = z
  · subst h
    simp
  · simp [h]

private theorem blk_site_form (d : RespData l) (ϖ : ℝ) (b a : Site l) :
    srcForm d ϖ (siteCol b) a (fun _ => 1) 0 = (d.G b b).im + ϖ ∧
      srcForm d ϖ (siteCol b) a 0 1 = (d.G a a).im + ϖ := by
  constructor <;>
    simp [srcForm, blk_site_vec]

private theorem blk_site_entry {d : RespData l} {ϖ : ℝ} {m0 : ℕ} {S : ℕ → ℝ} {a b : Site l}
    (h : SourceCoeff d ϖ m0 S (siteCol b) a) (i : Fin 4) {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ m0)
    (hS : 0 ≤ S s) {g : ℝ} (hg : 0 ≤ g) (ha : (d.G a a).im + ϖ ≤ g)
    (hb : (d.G b b).im + ϖ ≤ g) :
    ‖derIter (chord (ellOf d) i) s d.G a b‖ ≤ S s * g := by
  have h' := (h i (fun _ => 1) 0).2 s h1 hs 0 1
  rw [(blk_site_form d ϖ b a).1, (blk_site_form d ϖ b a).2, blk_site_vec, blk_site_vec] at h'
  simp only [Pi.zero_apply, Pi.single_zero, zero_add, add_zero, blk_star_single,
    single_dotProduct, one_mul, mulVec_single_one] at h'
  refine h'.trans ?_
  have h2 : Real.sqrt ((d.G b b).im + ϖ) * Real.sqrt ((d.G a a).im + ϖ) ≤ g :=
    (mul_le_mul (Real.sqrt_le_sqrt hb) (Real.sqrt_le_sqrt ha) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hg)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hS

private theorem blk_site_col {d : RespData l} {ϖ : ℝ} {m0 : ℕ} {S : ℕ → ℝ} {z : Site l}
    (h : SourceCoeff d ϖ m0 S (siteCol z) z) (i : Fin 4) {p : ℕ} (hp : p ≤ m0) :
    wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) p d.G) *ᵥ Pi.single z 1) +
      Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) p d.G) *ᵥ Pi.single z 1)) ≤
      S p * Real.sqrt ((d.G z z).im + ϖ) := by
  have h' := (h i (fun _ => 1) 0).1 p hp d.G (Set.mem_insert _ _)
  rw [(blk_site_form d ϖ z z).1, blk_site_vec, Pi.single_zero, add_zero, add_comm] at h'
  exact h'

private theorem blk_src_zero (d : RespData l) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ)
    (x : Site l) (z : Fin n → ℂ) :
    srcForm d ϖ W x z 0 = coeffSq d ϖ W z ∧ srcVec W x z 0 = toC W *ᵥ z := by
  have h : srcVec W x z 0 = toC W *ᵥ z := by simp [srcVec]
  exact ⟨by simp [srcForm, coeffSq, h], h⟩

/-- With `B = (1 + ΔG)⁻¹` and `BΔ = S`: for `q ≥ 1` the Leibniz expansion of
`∂^qB = −∑_{s=1}^q C(q,s) B ∂^s(ΔG) ∂^{q−s}B`, §25.6. -/
private theorem blk_rec (w : Site l → ℝ) (G Δ Bm Sb : Matrix (Site l) (Site l) ℂ)
    (h1 : (1 + Δ * G) * Bm = 1) (h2 : Bm * (1 + Δ * G) = 1) (h3 : Bm * Δ = Sb) (q : ℕ)
    (hq : 1 ≤ q) :
    derIter w q Bm = -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
        (Sb * derIter w (p + 1) G * derIter w (q - (p + 1)) Bm +
          ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) •
            (Bm * derIter w (r + 1) Δ * derIter w (p - r) G * derIter w (q - (p + 1)) Bm)) := by
  have h0 : derIter w q ((1 + Δ * G) * Bm) = 0 := by rw [h1, blk_der_one w q hq]
  rw [blk_der_mul, Finset.sum_range_succ'] at h0
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, blk_der_zero, Nat.sub_zero] at h0
  have hd : ∀ p, derIter w (p + 1) (1 + Δ * G) = derIter w (p + 1) (Δ * G) := fun p => by
    rw [blk_der_add, blk_der_one w (p + 1) (by omega), zero_add]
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
  rw [blk_der_mul, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, blk_der_zero, Nat.sub_zero,
    Nat.add_sub_add_right]
  rw [Matrix.add_mul, Matrix.sum_mul, Matrix.mul_add, Matrix.mul_sum, add_comm]
  congr 1
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]

private theorem blk_choose (q : ℕ) :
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
private theorem blk_comb (q : ℕ) (hq : 1 ≤ q) :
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
  refine h1.trans ((mul_le_mul_of_nonneg_right ((blk_choose q).trans h2) (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hexp

/-- `∑_{p<q} C(q,p+1) ≤ 2^q`. -/
private theorem blk_choose_sum (q : ℕ) :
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
private theorem blk_Mstep (q : ℕ) (hq : 1 ≤ q) (Sf : ℕ → ℝ) (SJ R : ℝ) (hSJ : 1 ≤ SJ)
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
        mul_le_mul_of_nonneg_right (blk_choose_sum q) (by positivity)
    _ = 2 ^ (q + (q - 1) ^ 2) * (2 * SJ) ^ q * R := by ring
    _ ≤ 2 ^ (q ^ 2) * (2 * SJ) ^ q * R := by
        gcongr
        · norm_num

private theorem blk_l1_sum {ι κ : Type*} [Fintype κ] (s : Finset ι) (c : ι → ℂ)
    (f : ι → κ → ℂ) : ∑ a, ‖(-∑ i ∈ s, c i • f i) a‖ ≤ ∑ i ∈ s, ‖c i‖ * ∑ a, ‖f i a‖ := by
  simp only [Pi.neg_apply, norm_neg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]

/-! ### Coefficients from the rank, the sources and the charge -/

/-- The regularized source bounds of (24.6) [eq:G62] with the first norm of the source,
`Im⟨ξ, Gξ⟩ + ϖ(‖Wz‖₁ + |a|)²`, for `ξ = Wz + ae_x`. -/
def SourceFirst (d : RespData l) (ϖ : ℝ) (m : ℕ) (S : ℕ → ℝ) (W : Matrix (Site l) (Fin n) ℝ)
    (x : Site l) : Prop :=
  let F : (Fin n → ℂ) → ℂ → ℝ := fun z a =>
    (star (srcVec W x z a) ⬝ᵥ (d.G *ᵥ srcVec W x z a)).im +
      ϖ * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2
  ∀ (i : Fin 4) (z : Fin n → ℂ) (a : ℂ),
    (∀ j ≤ m, ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ srcVec W x z a)) +
          wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ srcVec W x z a) ≤
        S j * Real.sqrt (F z a)) ∧
    ∀ j, 1 ≤ j → j ≤ m → ∀ (z' : Fin n → ℂ) (a' : ℂ),
      ‖star (srcVec W x z' a') ⬝ᵥ (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec W x z a)‖ ≤
        S j * Real.sqrt (F z a) * Real.sqrt (F z' a')

/-- The spectral decomposition of a real symmetric matrix, entrywise. -/
private theorem blk_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : ∃ (lam : ι → ℝ) (V : Matrix ι ι ℝ), Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      A = V * diagonal lam * Vᵀ := by
  have h1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h3 := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h3
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1 h3
  rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h2
  exact ⟨hA.eigenvalues, _, h1, h2, by simpa using h3⟩

/-- (25.3) [eq:G97] gives the factorization (42.1) [eq:L35]: a signed part of rank at most `r` on
at most `Ke^X` sites is `WDWᵗ` with at most `r` columns, `‖D‖ ≤ 1`, and
`∑_j‖We_j‖₁² ≤ rK²`; the absolute sum of its entries is at most `rK²`. -/
theorem factors_of_rank {B : Matrix (Site l) (Site l) ℂ} {SS : Finset (Site l)} {K X : ℝ} {r : ℕ}
    (hK : 1 ≤ K) (hB : SignedPart B K X) (hsupp : ∀ x z, (x ∉ SS ∨ z ∉ SS) → B x z = 0)
    (hcard : (SS.card : ℝ) ≤ K * Real.exp X) (hr : B.rank ≤ r) :
    (∑ x, ∑ z, ‖B x z‖ ≤ r * K ^ 2) ∧ ∃ n ≤ r, ∃ (W : Matrix (Site l) (Fin n) ℝ)
      (D : Matrix (Fin n) (Fin n) ℝ), Factors B W D (1 + r * K ^ 2) := by
  classical
  have hK0 : 0 ≤ K := by linarith
  set A : Matrix (Site l) (Site l) ℝ := of fun x z => (B x z).re with hAdef
  have hAB : toC A = B := by
    ext x z
    simp only [toC, map_apply, hAdef, of_apply]
    exact Complex.ext (by simp) (by simp [hB.real.2 x z])
  have hA : A.IsHermitian := by
    ext x z
    have h := congrArg Complex.re (congrFun (congrFun hB.real.1 x) z)
    simpa [hAdef, conjTranspose_apply] using h
  obtain ⟨lam, V, hV1, hV2, hAV⟩ := blk_spec hA
  have hcol1 : ∀ j, ∑ x, V x j ^ 2 = 1 := fun j => by
    have h := congrFun (congrFun hV1 j) j
    simpa [Matrix.mul_apply, sq] using h
  -- the rank counts the eigenvalues that are not zero
  have hcount : Fintype.card {j // lam j ≠ 0} ≤ r := by
    refine le_trans (le_of_eq ?_) hr
    have hu : toC V * toC Vᵀ = 1 := by
      rw [← blk_toC_mul, hV2]
      ext a b
      by_cases hab : a = b <;> simp [toC, hab, Matrix.one_apply]
    have hdet : (toC V).det * (toC Vᵀ).det = 1 := by rw [← det_mul, hu, det_one]
    have hBV : B = toC V * diagonal (fun j => ((lam j : ℝ) : ℂ)) * toC Vᵀ := by
      rw [← hAB, hAV, blk_toC_mul, blk_toC_mul]
      congr 2
      ext a b
      by_cases hab : a = b <;> simp [toC, hab]
    rw [hBV, rank_mul_eq_left_of_isUnit_det _ _ (IsUnit.of_mul_eq_one_right _ hdet),
      rank_mul_eq_right_of_isUnit_det _ _ (IsUnit.of_mul_eq_one _ hdet), rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
  -- `B v_j = λ_j v_j`
  have heig : ∀ j x, ∑ z, A x z * V z j = lam j * V x j := fun j x => by
    have h : A * V = V * diagonal lam := by
      rw [hAV, Matrix.mul_assoc, hV1, Matrix.mul_one]
    have h2 := congrFun (congrFun h x) j
    rw [Matrix.mul_apply, mul_diagonal] at h2
    rw [h2, mul_comm]
  have hsuppV : ∀ j, lam j ≠ 0 → ∀ x ∉ SS, V x j = 0 := fun j hj x hx => by
    have h := heig j x
    rw [Finset.sum_eq_zero fun z _ => by simp [hAdef, hsupp x z (Or.inl hx)]] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hj
  have hlam : ∀ j, |lam j| ≤ K * Real.exp (-X) := fun j => by
    have h := hB.norm_le fun x => ((V x j : ℝ) : ℂ)
    have e1 : ∀ x, (B *ᵥ fun z => ((V z j : ℝ) : ℂ)) x = ((lam j * V x j : ℝ) : ℂ) := fun x => by
      rw [← heig j x, ← hAB]
      simp [toC, mulVec, dotProduct]
    simp only [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow] at h
    rw [← Finset.mul_sum, hcol1, mul_one, mul_one, ← sq_abs (lam j), ← mul_pow] at h
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h
  -- the columns
  set e := (Fintype.equivFin {j // lam j ≠ 0}).symm with he
  set W : Matrix (Site l) (Fin (Fintype.card {j // lam j ≠ 0})) ℝ :=
    of fun x i => Real.sqrt |lam (e i).val| * V x (e i).val with hW
  set s : Fin (Fintype.card {j // lam j ≠ 0}) → ℝ :=
    fun i => lam (e i).val / |lam (e i).val| with hs
  have hs1 : ∀ i, |s i| = 1 := fun i => by
    rw [hs]
    simp only [abs_div, abs_abs]
    exact div_self (abs_ne_zero.2 (e i).property)
  have hWcol : ∀ i, (∑ x, |W x i|) ^ 2 ≤ K ^ 2 := fun i => by
    have h1 : ∑ x, |W x i| = Real.sqrt |lam (e i).val| * ∑ x ∈ SS, |V x (e i).val| := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ SS) fun x _ hx => by
        simp [hW, hsuppV _ (e i).property x hx]]
      exact Finset.sum_congr rfl fun x _ => by
        simp [hW, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : (∑ x ∈ SS, |V x (e i).val|) ^ 2 ≤ K * Real.exp X := by
      refine (sq_sum_le_card_mul_sum_sq).trans (le_trans ?_ hcard)
      refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
      rw [← hcol1 (e i).val]
      simp only [sq_abs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    rw [h1, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    calc _ ≤ K * Real.exp (-X) * (K * Real.exp X) :=
          mul_le_mul (hlam _) h2 (sq_nonneg _) (by positivity)
      _ = K ^ 2 := by
          have h3 : Real.exp (-X) * Real.exp X = 1 := by rw [← Real.exp_add]; simp
          linear_combination K ^ 2 * h3
  have hcols : ∑ i, (∑ x, |W x i|) ^ 2 ≤ r * K ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hWcol i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (sq_nonneg _)
  have hAent : ∀ x z, A x z = ∑ i, W x i * s i * W z i := fun x z => by
    have h1 : A x z = ∑ j, V x j * lam j * V z j := by
      conv_lhs => rw [hAV, Matrix.mul_apply]
      simp only [mul_diagonal, transpose_apply]
    have h2 : ∑ i, W x i * s i * W z i =
        ∑ j : {j // lam j ≠ 0}, V x j.val * lam j.val * V z j.val := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 := Real.mul_self_sqrt (abs_nonneg (lam (e i).val))
      have h4 : |lam (e i).val| ≠ 0 := abs_ne_zero.2 (e i).property
      simp only [hW, hs, of_apply]
      calc _ = V x (e i).val * (Real.sqrt |lam (e i).val| * Real.sqrt |lam (e i).val|) *
            (lam (e i).val / |lam (e i).val|) * V z (e i).val := by ring
        _ = _ := by rw [h3]; field_simp
    rw [h1, h2, ← Finset.sum_subtype (Finset.univ.filter fun j => lam j ≠ 0) (by simp)
      (fun j => V x j * lam j * V z j), Finset.sum_filter_of_ne]
    exact fun j _ hj h0 => hj (by rw [h0, mul_zero, zero_mul])
  refine ⟨?_, _, hcount, W, diagonal s, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hcols
    calc ∑ x, ∑ z, ‖B x z‖ ≤ ∑ x, ∑ z, ∑ i, |W x i| * |W z i| := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
          rw [← hAB, toC, map_apply, Complex.norm_real, Real.norm_eq_abs, hAent]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_mul, hs1, mul_one]
      _ = ∑ i, (∑ x, |W x i|) ^ 2 := by
          simp only [sq, Finset.sum_mul_sum]
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  · exact isSymm_diagonal _
  · rw [← hAB]
    congr 1
    ext x z
    rw [hAent, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply]
  · intro v
    have h1 : 1 ≤ (1 + (r : ℝ) * K ^ 2) ^ 2 := one_le_pow₀ (by
      have : 0 ≤ (r : ℝ) * K ^ 2 := by positivity
      linarith)
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left
      (Finset.sum_nonneg fun i _ => sq_nonneg (v i)) h1)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, mul_pow, ← sq_abs (s i), hs1, one_pow, one_mul]
  · linarith

/-- The sources (24.6) [eq:G62] with the first norm give `SourceCoeff`: if `∑_j‖We_j‖₁² ≤ K`,
`1 ≤ K` and `2Kϖ₀ ≤ ϖ`, then the regularizer in coefficients is `ϖ`. -/
theorem sources_of_first {d : RespData l} {ϖ₀ ϖ K : ℝ} {m : ℕ} {S : ℕ → ℝ}
    {W : Matrix (Site l) (Fin n) ℝ} {x : Site l} (hS : ∀ j, 0 ≤ S j) (hK : 1 ≤ K) (hϖ₀ : 0 ≤ ϖ₀)
    (hϖ : 2 * K * ϖ₀ ≤ ϖ) (hW : ∑ j, (∑ y, |W y j|) ^ 2 ≤ K)
    (hform : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im) (h : SourceFirst d ϖ₀ m S W x) :
    SourceCoeff d ϖ m S W x := by
  have hF : ∀ (z : Fin n → ℂ) (a : ℂ),
      (star (srcVec W x z a) ⬝ᵥ (d.G *ᵥ srcVec W x z a)).im +
        ϖ₀ * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2 ≤ srcForm d ϖ W x z a := fun z a => by
    have hz : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (∑ y, ‖(toC W *ᵥ z) y‖) ^ 2 ≤ K * ∑ i, ‖z i‖ ^ 2 := by
      have h2 : ∑ y, ‖(toC W *ᵥ z) y‖ ≤ ∑ j, (∑ y, |W y j|) * ‖z j‖ := by
        calc ∑ y, ‖(toC W *ᵥ z) y‖ ≤ ∑ y, ∑ j, |W y j| * ‖z j‖ :=
              Finset.sum_le_sum fun y _ => by
                refine (norm_sum_le Finset.univ fun j => toC W y j * z j).trans
                  (Finset.sum_le_sum fun j _ => ?_)
                rw [norm_mul, toC, map_apply, Complex.norm_real, Real.norm_eq_abs]
          _ = _ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) h2 2).trans ?_
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right hW hz)
    have ha := sq_nonneg ‖a‖
    have h3 : ϖ₀ * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2 ≤ ϖ * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) := by
      calc _ ≤ ϖ₀ * (2 * (K * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ hϖ₀
            nlinarith [sq_nonneg ((∑ y, ‖(toC W *ᵥ z) y‖) - ‖a‖),
              mul_le_mul_of_nonneg_right hK ha]
        _ = 2 * K * ϖ₀ * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hϖ (add_nonneg hz ha)
    unfold srcForm
    linarith
  have hpos : ∀ (z : Fin n → ℂ) (a : ℂ), 0 ≤ srcForm d ϖ W x z a := fun z a =>
    add_nonneg (hform _) (mul_nonneg (le_trans (by positivity) hϖ) (by positivity))
  have hsq := fun (z : Fin n → ℂ) (a : ℂ) => (Real.sqrt_le_sqrt_iff (hpos z a)).2 (hF z a)
  intro i z a
  obtain ⟨h1, h2⟩ := h i z a
  refine ⟨fun j hj A hA => (h1 j hj A hA).trans (mul_le_mul_of_nonneg_left (hsq z a) (hS j)),
    fun j hj hjm z' a' => (h2 j hj hjm z' a').trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hsq z a) (hS j)) (hsq z' a') (Real.sqrt_nonneg _)
    (mul_nonneg (hS j) (Real.sqrt_nonneg _))

/-- A positive definite matrix is `CᴴC` with an invertible `C`. -/
private theorem blk_root {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hpos : ∀ z : ι → ℂ, z ≠ 0 → 0 < (star z ⬝ᵥ (A *ᵥ z)).re) :
    ∃ C : Matrix ι ι ℂ, IsUnit C.det ∧ A = Cᴴ * C := by
  have h1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h3 := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h3
  obtain ⟨U, hU⟩ : ∃ U : Matrix ι ι ℂ, U = hA.eigenvectorUnitary := ⟨_, rfl⟩
  rw [star_eq_conjTranspose, ← hU] at h1 h3
  obtain ⟨lam, hlam⟩ : ∃ lam : ι → ℝ, lam = hA.eigenvalues := ⟨_, rfl⟩
  rw [← hlam] at h3
  have hl : ∀ j, 0 < lam j := fun j => by
    have hz : U *ᵥ Pi.single j 1 ≠ 0 := fun h0 => by
      have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single j 1) = Pi.single j (1 : ℂ) := by
        rw [mulVec_mulVec, h1, one_mulVec]
      rw [h0, mulVec_zero] at h2
      simpa using congrFun h2 j
    have h2 := hpos _ hz
    have e : star (U *ᵥ Pi.single j 1) ⬝ᵥ (A *ᵥ (U *ᵥ Pi.single j 1)) = ((lam j : ℝ) : ℂ) := by
      have e1 : Uᴴ * (A * U) = diagonal (RCLike.ofReal ∘ lam) := by
        conv_lhs => rw [h3]
        rw [Matrix.mul_assoc (U * _), h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      have e2 : star (U *ᵥ Pi.single j 1) ⬝ᵥ (A *ᵥ (U *ᵥ Pi.single j 1)) =
          star (Pi.single j (1 : ℂ)) ⬝ᵥ ((Uᴴ * (A * U)) *ᵥ Pi.single j 1) := by
        rw [← mulVec_mulVec, blk_adj_dot Uᴴ, conjTranspose_conjTranspose, mulVec_mulVec]
      rw [e2, e1, blk_star_single, single_dotProduct, one_mul]
      simp
    rwa [e, Complex.ofReal_re] at h2
  have hs : ∀ j, ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ) =
      ((lam j : ℝ) : ℂ) := fun j => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl j).le]
  refine ⟨diagonal (fun j => ((Real.sqrt (lam j) : ℝ) : ℂ)) * Uᴴ, ?_, ?_⟩
  · rw [det_mul, det_diagonal]
    refine IsUnit.mul (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)) ?_
    · exact_mod_cast (Real.sqrt_pos.2 (hl j)).ne'
    · exact IsUnit.of_mul_eq_one U.det (by rw [← det_mul, h1, det_one])
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
    conv_lhs => rw [h3]
    congr 3
    funext j
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, hs]
    rfl

/-- The matrix `B_e²` represents the form `coeffSq`. -/
private theorem blk_coeffForm (d : RespData l) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ)
    (z : Fin n → ℂ) : star z ⬝ᵥ (coeffMat d ϖ W *ᵥ z) = ((coeffSq d ϖ W z : ℝ) : ℂ) := by
  have hVt : ((toC W)ᵀ)ᴴ = toC W := by rw [← blk_toC_conj, conjTranspose_conjTranspose]
  unfold coeffMat coeffSq
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, blk_adj_dot, hVt, blk_imform,
    smul_mulVec, one_mulVec, dotProduct_smul, blk_dot_self, blk_nrm_sq, smul_eq_mul]
  push_cast
  rfl

/-- The charge of one component with `n` coefficients is at most `2n`, from `‖B_eJB_e‖ ≤ 2`;
this is the rank in (25.10) [eq:G104]. -/
theorem charge_of_coeff {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ} {ϖ : ℝ}
    {W : Matrix (Site l) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ} (hϖ : 0 < ϖ)
    (hform : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im)
    (h : ∀ v v' : Fin n → ℂ, ‖star v' ⬝ᵥ ((coeffMat d ϖ W * scatJ d Δ W D * coeffMat d ϖ W) *ᵥ v)‖ ≤
      2 * Real.sqrt (coeffSq d ϖ W v) * Real.sqrt (coeffSq d ϖ W v')) :
    ChargeCoeff d ϖ Δ W D (2 * n) := by
  have hpos : ∀ z : Fin n → ℂ, z ≠ 0 → 0 < coeffSq d ϖ W z := fun z hz => by
    refine add_pos_of_nonneg_of_pos (hform _) (mul_pos hϖ ?_)
    rw [← blk_nrm_sq]
    have h0 : (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) ≠ 0 := fun h0 =>
      hz (by simpa using congrArg WithLp.ofLp h0)
    exact pow_pos (norm_pos_iff.2 h0) 2
  have hherm : (coeffMat d ϖ W).IsHermitian := by
    have hVt : ((toC W)ᵀ)ᴴ = toC W := by rw [← blk_toC_conj, conjTranspose_conjTranspose]
    have e : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
      simp
    unfold coeffMat
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hVt, blk_toC_conj,
      conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, conjTranspose_smul,
      conjTranspose_one, e, neg_smul, ← smul_neg, neg_sub, Matrix.mul_assoc]
    simp
  obtain ⟨C, hdet, hC⟩ := blk_root hherm fun z hz => by
    rw [blk_coeffForm, Complex.ofReal_re]
    exact hpos z hz
  have hCP : C * C⁻¹ = 1 := mul_nonsing_inv C hdet
  have hPC : C⁻¹ * C = 1 := nonsing_inv_mul C hdet
  -- the form in the coordinates `Cz`
  have hq : ∀ v : Fin n → ℂ, Real.sqrt (coeffSq d ϖ W (C⁻¹ *ᵥ v)) = ‖WithLp.toLp 2 v‖ := fun v => by
    have h1 := blk_coeffForm d ϖ W (C⁻¹ *ᵥ v)
    rw [hC, ← mulVec_mulVec, blk_adj_dot, conjTranspose_conjTranspose, mulVec_mulVec, hCP,
      one_mulVec, blk_dot_self] at h1
    rw [← Complex.ofReal_injective h1, Real.sqrt_sq (norm_nonneg _)]
  have hw : ∀ v : Fin n → ℂ, v = C *ᵥ (C⁻¹ *ᵥ v) := fun v => by
    rw [mulVec_mulVec, hCP, one_mulVec]
  intro M hM
  set J := scatJ d Δ W D with hJ
  set Xm := (C⁻¹)ᴴ * M * C⁻¹ with hXm
  set Y := C * J * Cᴴ with hY
  have hX : ∀ v v' : Fin n → ℂ, ‖star v' ⬝ᵥ (Xm *ᵥ v)‖ ≤
      ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 v'‖ := fun v v' => by
    have e : star v' ⬝ᵥ (Xm *ᵥ v) = star (C⁻¹ *ᵥ v') ⬝ᵥ (M *ᵥ (C⁻¹ *ᵥ v)) := by
      rw [hXm, ← mulVec_mulVec, ← mulVec_mulVec, blk_adj_dot, conjTranspose_conjTranspose]
    rw [e, ← hq v, ← hq v']
    exact hM _ _
  have hYn : ∀ v : Fin n → ℂ, ‖WithLp.toLp 2 (Y *ᵥ v)‖ ≤ 2 * ‖WithLp.toLp 2 v‖ := fun v => by
    have h1 := h (C⁻¹ *ᵥ v) (C⁻¹ *ᵥ (Y *ᵥ v))
    have e : star (C⁻¹ *ᵥ (Y *ᵥ v)) ⬝ᵥ ((coeffMat d ϖ W * J * coeffMat d ϖ W) *ᵥ (C⁻¹ *ᵥ v)) =
        star (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) := by
      have e1 : (coeffMat d ϖ W * J * coeffMat d ϖ W) *ᵥ (C⁻¹ *ᵥ v) = Cᴴ *ᵥ (Y *ᵥ v) := by
        rw [hC, hY]
        simp only [mulVec_mulVec, Matrix.mul_assoc, hCP, Matrix.mul_one]
      rw [e1, blk_adj_dot, conjTranspose_conjTranspose, ← hw]
    rw [e, hq, hq, blk_dot_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at h1
    rcases (norm_nonneg (WithLp.toLp 2 (Y *ᵥ v))).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_right h1 h0
  have htr : (M * J).trace = (Xm * Y).trace := by
    have e1 : M * J = Cᴴ * (Xm * (C * J)) := by
      have e2 : Cᴴ * (C⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hPC, conjTranspose_one]
      calc M * J = (Cᴴ * (C⁻¹)ᴴ) * M * (C⁻¹ * C) * J := by
            rw [e2, hPC, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by rw [hXm]; simp only [Matrix.mul_assoc]
    rw [e1, trace_mul_comm, hY]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  have hone : ∀ i : Fin n, ‖WithLp.toLp 2 (Pi.single i (1 : ℂ) : Fin n → ℂ)‖ = 1 := fun i => by
    simp
  calc _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
        have e : (Xm * Y).diag i = star (Pi.single i (1 : ℂ)) ⬝ᵥ (Xm *ᵥ (Y *ᵥ Pi.single i 1)) := by
          rw [blk_star_single, single_dotProduct, one_mul, mulVec_mulVec, mulVec_single_one]
          rfl
        rw [e]
        refine (hX _ _).trans ?_
        rw [hone, mul_one]
        exact (hYn _).trans (by rw [hone, mul_one])
    _ = 2 * n := by simp [mul_comm]

/-! ### The derivatives of `(1 + ΔG)⁻¹` and of the mixed blocks -/

/-- The resolvent identities for `B = (1 + ΔG)⁻¹ = 1 − ΔG^b` and `S_b = WJWᵗ`, §25.6. -/
private theorem blk_ids {H Δ : Matrix (Site l) (Site l) ℂ} {E K : ℝ} {d : RespData l}
    (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    {W : Matrix (Site l) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ} (hW : Factors Δ W D K) :
    (1 + Δ * d.G) * (1 - Δ * gB d Δ) = 1 ∧ (1 - Δ * gB d Δ) * (1 + Δ * d.G) = 1 ∧
      (1 - Δ * gB d Δ) * Δ = toC W * scatJ d Δ W D * (toC W)ᵀ ∧
      Δ * gB d Δ = toC W * scatJ d Δ W D * (toC W)ᵀ * d.G ∧
      gB d Δ = d.G - d.G * (toC W * scatJ d Δ W D * (toC W)ᵀ) * d.G := by
  have hΔh : Δ.IsHermitian := blk_herm hW
  obtain ⟨r1, r2⟩ := blk_res hH.1 hΔh hβ hroot hG
  have hVJV : toC W * scatJ d Δ W D * (toC W)ᵀ = Δ - Δ * gB d Δ * Δ := by
    rw [scatJ, blk_VJV, ← blk_factor hW]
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
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [(scatter_identity hH hβ hroot hG hW).1]
  simp only [Matrix.mul_assoc]

/-- The derivatives of `B = (1 + ΔG)⁻¹` along one chord on a vector `u₀`, §25.6: a bound of
`‖∂^qBu₀‖₁`, and, when `Bu₀ = Wz₀`, a splitting `∂^qBu₀ = Wz + δ` where `z` is bounded in the norm
of `B_e` and `δ` collects the terms with a derivative of `Δ`. -/
private theorem blk_recursion {H Δ : Matrix (Site l) (Site l) ℂ} {E K : ℝ} {d : RespData l}
    (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    {W : Matrix (Site l) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ} (hW : Factors Δ W D K)
    (hK : 0 ≤ K) {ϖ : ℝ} {m0 : ℕ} {S : ℕ → ℝ} (hsrc : ∀ x, SourceCoeff d ϖ m0 S W x)
    (hsites : ∀ x z, SourceCoeff d ϖ m0 S (siteCol z) x) (hS1 : ∀ i, 1 ≤ S i)
    (hSm : Monotone S) (hϖ : 0 < ϖ) (hϖ1 : ϖ ≤ 1) {jj g ε : ℝ} (hjj : 0 ≤ jj)
    (hJn : ∀ v : Fin n → ℂ,
      ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ v)‖ ≤ jj * ‖WithLp.toLp 2 v‖)
    (hform : ∀ v v' : Fin n → ℂ,
      ‖star v' ⬝ᵥ ((coeffMat d ϖ W * scatJ d Δ W D * coeffMat d ϖ W) *ᵥ v)‖ ≤
        2 * Real.sqrt (coeffSq d ϖ W v) * Real.sqrt (coeffSq d ϖ W v'))
    (hg : 1 ≤ g) (hGg : ∀ a b, ‖d.G a b‖ ≤ g) (hyg : ∀ a, (d.G a a).im ≤ g) (i : Fin 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hΔε : ∀ r, 1 ≤ r → ∑ a, ∑ b, ‖derIter (chord (ellOf d) i) r Δ a b‖ ≤ ε) (u₀ : Site l → ℂ)
    {Γ : ℝ} (hΓ : ∑ a, ‖((1 - Δ * gB d Δ) *ᵥ u₀) a‖ ≤ Γ) {j : ℕ} (hj : j ≤ m0) :
    (∀ q ≤ j, ∑ a, ‖(derIter (chord (ellOf d) i) q (1 - Δ * gB d Δ) *ᵥ u₀) a‖ ≤
      8 ^ (q ^ 2) * (((1 + K * jj * (2 * S m0 * g)) * (2 * S m0 * g)) ^ q * Γ)) ∧
    ∀ z₀ : Fin n → ℂ, (1 - Δ * gB d Δ) *ᵥ u₀ = toC W *ᵥ z₀ → ∀ q ≤ j,
      ∃ (z : Fin n → ℂ) (δ : Site l → ℂ),
        derIter (chord (ellOf d) i) q (1 - Δ * gB d Δ) *ᵥ u₀ = toC W *ᵥ z + δ ∧
        Real.sqrt (coeffSq d ϖ W z) ≤
          2 ^ (q ^ 2) * (2 * S j) ^ q * Real.sqrt (coeffSq d ϖ W z₀) ∧
        ∑ y, ‖δ y‖ ≤
          8 ^ (q ^ 2) * (((1 + K * jj * (2 * S m0 * g)) * (2 * S m0 * g)) ^ q * (ε * Γ)) := by
  set w := chord (ellOf d) i with hw
  set g2 := 2 * S m0 * g with hg2
  set Λ := (1 + K * jj * g2) * g2 with hΛ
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
    · refine (blk_site_entry (hsites a b) i h1 hs (hS0 s) (by linarith) (hyϖ a)
        (hyϖ b)).trans ?_
      rw [hg2]
      nlinarith [mul_le_mul_of_nonneg_right (hSm hs) (by linarith : (0:ℝ) ≤ 2 * g)]
  -- the resolvent identities
  obtain ⟨h1, h2, h3, h4, -⟩ := blk_ids hH hβ hroot hG hW
  have hSb : ∀ y : Site l → ℂ, (toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ y =
      toC W *ᵥ (scatJ d Δ W D *ᵥ ((toC W)ᵀ *ᵥ y)) := fun y => by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  -- first norms
  have lS : ∀ (y : Site l → ℂ) (c : ℝ), 0 ≤ c → (∀ a, ‖y a‖ ≤ c) →
      ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ y) a‖ ≤ K * jj * c := by
    intro y c hc0 hy
    rw [hSb]
    refine (blk_W_l1 hW _).trans ?_
    have h6 := (hJn ((toC W)ᵀ *ᵥ y)).trans
      (mul_le_mul_of_nonneg_left (blk_WT hW hK y c hc0 hy) hjj)
    refine (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)).trans_eq ?_
    have h7 := Real.mul_self_sqrt hK
    linear_combination (jj * c) * h7
  have lG : ∀ s ≤ m0, ∀ (y : Site l → ℂ) (a : Site l),
      ‖(derIter w s d.G *ᵥ y) a‖ ≤ g2 * ∑ b, ‖y b‖ := fun s hs y a =>
    blk_entry _ g2 (hent s hs) y a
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
      (blk_entrySum _ _ _ (lG s hs y)).trans
        (mul_le_mul_of_nonneg_right (hΔε r hr) (mul_nonneg hg20 hy0))
    refine (lB _).trans ((mul_le_mul_of_nonneg_left h6 (by linarith)).trans_eq ?_)
    rw [hΛ]
    ring
  -- the recursion for the columns of `(1 + ΔG)⁻¹`
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → Site l → ℂ, ∀ q, γ q =
      derIter w q (1 - Δ * gB d Δ) *ᵥ u₀ := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → Site l → ℂ, ∀ p q, F p q =
      ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) •
        ((1 - Δ * gB d Δ) *ᵥ (derIter w (r + 1) Δ *ᵥ (derIter w (p - r) d.G *ᵥ
          γ (q - (p + 1))))) := ⟨_, fun _ _ => rfl⟩
  have hrec : ∀ q, 1 ≤ q → γ q = -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
      ((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (derIter w (p + 1) d.G *ᵥ γ (q - (p + 1))) +
        F p q) := by
    intro q hq
    conv_lhs => rw [hγ, blk_rec w d.G Δ _ _ h1 h2 h3 q hq]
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
    exact h6.trans (mul_le_mul_of_nonneg_right (blk_comb q hq)
      (mul_nonneg (pow_nonneg hΛ0 q) hB))
  have hγ0 : γ 0 = (1 - Δ * gB d Δ) *ᵥ u₀ := by rw [hγ, blk_der_zero]
  have lγ : ∀ q ≤ j, ∑ a, ‖γ q a‖ ≤ 8 ^ (q ^ 2) * (Λ ^ q * Γ) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      rcases Nat.eq_zero_or_pos q with rfl | hq1
      · rw [hγ0]
        simpa using hΓ
      rw [hrec q hq1]
      refine (blk_l1_sum _ _ _).trans ?_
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
  refine ⟨fun q hq => by rw [← hγ]; exact lγ q hq, fun z₀ hz₀ => ?_⟩
  set r₀ := Real.sqrt (coeffSq d ϖ W z₀) with hr₀
  simp only [← hγ]
  have dec : ∀ q ≤ j, ∃ (z : Fin n → ℂ) (δ : Site l → ℂ),
      γ q = toC W *ᵥ z + δ ∧
      Real.sqrt (coeffSq d ϖ W z) ≤ 2 ^ (q ^ 2) * (2 * S j) ^ q * r₀ ∧
      ∑ y, ‖δ y‖ ≤ 8 ^ (q ^ 2) * (Λ ^ q * (ε * Γ)) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      rcases Nat.eq_zero_or_pos q with rfl | hq1
      · refine ⟨z₀, 0, by rw [hγ0, hz₀, add_zero], by simp [← hr₀], ?_⟩
        simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
        positivity
      have key : ∀ p : ℕ, ∃ (z : Fin n → ℂ) (δ : Site l → ℂ), p < q →
          γ (q - (p + 1)) = toC W *ᵥ z + δ ∧
          Real.sqrt (coeffSq d ϖ W z) ≤
            2 ^ ((q - (p + 1)) ^ 2) * (2 * S j) ^ (q - (p + 1)) * r₀ ∧
          ∑ y, ‖δ y‖ ≤ 8 ^ ((q - (p + 1)) ^ 2) * (Λ ^ (q - (p + 1)) * (ε * Γ)) := by
        intro p
        by_cases hp : p < q
        · obtain ⟨z, δ, h⟩ := ih (q - (p + 1)) (by omega) (by omega)
          exact ⟨z, δ, fun _ => h⟩
        · exact ⟨0, 0, fun h => absurd h hp⟩
      choose zf δf hf using key
      obtain ⟨pv, hpv⟩ : ∃ pv : ℕ → Fin n → ℂ, ∀ p, pv p =
          (toC W)ᵀ *ᵥ (derIter w (p + 1) d.G *ᵥ (toC W *ᵥ zf p)) :=
        ⟨_, fun _ => rfl⟩
      have hA : ∀ z : Fin n → ℂ,
          Real.sqrt (‖WithLp.toLp 2 ((Rmat d * d.G * toC W) *ᵥ z)‖ ^ 2 +
            ϖ * ‖WithLp.toLp 2 z‖ ^ 2) = Real.sqrt (coeffSq d ϖ W z) := fun z => by
        rw [blk_coeffSq hH.1 hβ hroot hG]
      have hdu : ∀ p < q, Real.sqrt (coeffSq d ϖ W (scatJ d Δ W D *ᵥ pv p)) ≤
          2 * (S (p + 1) * Real.sqrt (coeffSq d ϖ W (zf p))) := by
        intro p hp
        rw [← hA]
        refine blk_dual _ _ ϖ _ hϖ (mul_nonneg (hS0 _) (Real.sqrt_nonneg _))
          (fun v v' => ?_) (pv p) (fun z => ?_)
        · rw [← blk_coeffMat hH.1 hβ hroot hG, hA, hA]
          exact hform v v'
        · rw [hA, hpv]
          have h6 : star z ⬝ᵥ ((toC W)ᵀ *ᵥ (derIter w (p + 1) d.G *ᵥ (toC W *ᵥ zf p))) =
              star (toC W *ᵥ z) ⬝ᵥ (derIter w (p + 1) d.G *ᵥ (toC W *ᵥ zf p)) := by
            have hVt : ((toC W)ᵀ)ᴴ = toC W := by
              rw [← blk_toC_conj, conjTranspose_conjTranspose]
            rw [blk_adj_dot, hVt]
          rw [h6]
          have h7 := (hsrc 0 i (zf p) 0).2 (p + 1) (by omega) (by omega) z 0
          rw [(blk_src_zero d ϖ W 0 z).1, (blk_src_zero d ϖ W 0 z).2,
            (blk_src_zero d ϖ W 0 (zf p)).1, (blk_src_zero d ϖ W 0 (zf p)).2] at h7
          exact h7
      refine ⟨∑ p ∈ Finset.range q, (-((q.choose (p + 1) : ℕ) : ℂ)) •
          (scatJ d Δ W D *ᵥ pv p),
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
            hSb (derIter w (p + 1) d.G *ᵥ (toC W *ᵥ zf p)), ← hpv]
        rw [hrec q hq1, mulVec_sum, Finset.sum_congr rfl e,
          Finset.sum_add_distrib, neg_add]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mulVec_smul, neg_smul]
      · rw [← hA]
        refine (blk_qsum _ hϖ.le _ _ _).trans ?_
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
        exact blk_Mstep q hq1 S (S j) r₀ (hS1 j) (Real.sqrt_nonneg _)
          fun p hp => ⟨hS0 _, hSm (by omega)⟩
      · refine (blk_l1_sum _ _ _).trans ?_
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
  exact dec

/-- `R∂^q(M)R = ∂^q(RMR)`. -/
private theorem blk_der_R (d : RespData l) (w : Site l → ℝ) (q : ℕ)
    (M : Matrix (Site l) (Site l) ℂ) :
    derIter w q (Rmat d * M * Rmat d) = Rmat d * derIter w q M * Rmat d := by
  ext a b
  simp only [blk_der_apply, Rmat, diagonal_mul, mul_diagonal]
  ring

/-- The three-term expansion of `(w_{a₀} − w_{b₀})^m(Ev)_a` through `w_{a₀} − w_a`,
`w_a − w_b` and `w_b − w_{b₀}`. -/
private theorem blk_expand (w : Site l → ℝ) (E : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ)
    (a₀ b₀ a : Site l) (m : ℕ) :
    (E *ᵥ v) a * ((w a₀ - w b₀ : ℝ) : ℂ) ^ m =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        ((m.choose p * (m - p).choose q : ℕ) : ℂ) * ((w a₀ - w a : ℝ) : ℂ) ^ p *
          (derIter w q E *ᵥ fun b => ((w b - w b₀ : ℝ) : ℂ) ^ (m - p - q) * v b) a := by
  have key : ∀ b, E a b * v b * ((w a₀ - w b₀ : ℝ) : ℂ) ^ m =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        ((m.choose p * (m - p).choose q : ℕ) : ℂ) * ((w a₀ - w a : ℝ) : ℂ) ^ p *
          (((w a - w b : ℝ) : ℂ) ^ q * E a b * (((w b - w b₀ : ℝ) : ℂ) ^ (m - p - q) * v b)) := by
    intro b
    have hD : ((w a₀ - w b₀ : ℝ) : ℂ) = ((w a₀ - w a : ℝ) : ℂ) +
        (((w a - w b : ℝ) : ℂ) + ((w b - w b₀ : ℝ) : ℂ)) := by push_cast; ring
    rw [hD, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_pow]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    rw [Nat.sub_sub]
    ring
  rw [show (E *ᵥ v) a = ∑ b, E a b * v b from rfl, Finset.sum_mul]
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [mulVec, dotProduct, blk_der_apply, Finset.mul_sum]

/-- The decay of a block of an operator `RE'R` with weighted derivative bounds: if
`‖R∂_i^qE'Ry‖_{4,c} ≤ K‖y‖_{4/3,c}` for every chord coordinate and `q ≤ m`, then on a cyclically
ordered comparable grid `‖1_I RE'R v‖_{4,c} ≤ c_m K (1 + g)^{−m}‖v‖_{4/3,c}` for `v` on `J`,
`g = dist_grid(I, J)`, `c_m = (32π max(1,κ₊)/κ₋)^m + (1 + 2(κ₊ + 1)/κ₋)^m`. -/
private theorem blk_cell_geo (d : RespData l) (cg : CellGrid l)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm ∧ κm ≤ κp) (hh : 0 < d.h)
    (hG : cg.Comparable κm κp (ellOf d)) (hc : ∀ a, 0 < d.mass a)
    (E' : Matrix (Site l) (Site l) ℂ) (m : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hop : ∀ i : Fin 4, ∀ q ≤ m, ∀ y : Site l → ℂ,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) q E' * Rmat d) *ᵥ y) ≤
        K * wNorm (4 / 3) d.mass y)
    (I J : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ) (hv : ∀ a ∉ Probe.cellSet cg J, v a = 0) :
    wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) ≤
      ((32 * Real.pi * max 1 κp / κm) ^ m + (1 + 2 * (κp + 1) / κm) ^ m) * K /
        (1 + (Host.cellDist cg I J : ℝ)) ^ m * wNorm (4 / 3) d.mass v := by
  set ℓ := ellOf d with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef, ellOf]; positivity
  set g : ℝ := (Host.cellDist cg I J : ℝ) with hg
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  have hκp : 0 < κp := lt_of_lt_of_le hκ.1 hκ.2
  have hκm : 0 < κm := hκ.1
  set M := max 1 κp with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set E := Rmat d * E' * Rmat d with hE
  set nv := wNorm (4 / 3) d.mass v with hnv
  have hnv0 : 0 ≤ nv := transferSquares_wp_nonneg _ d.mass hc v
  set c1 := (32 * Real.pi * M / κm) ^ m with hc1
  set c2 := (1 + 2 * (κp + 1) / κm) ^ m with hc2
  have hM0 : 0 ≤ M := by linarith
  have hc10 : 0 ≤ c1 := pow_nonneg (div_nonneg (by positivity) hκ.1.le) _
  have hc20 : 0 ≤ c2 := by
    have := div_nonneg (by linarith : (0 : ℝ) ≤ 2 * (κp + 1)) hκ.1.le
    exact pow_nonneg (by linarith) _
  have hpos : 0 < (1 + g) ^ m := by positivity
  have hPI : ∀ X : Site l → ℂ, wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ X) ≤
      wNorm 4 d.mass X := fun X => transferSquares_w4_mono d.mass hc _ _ fun a => by
    rw [transferSquares_proj_apply]
    split_ifs <;> simp
  have h0 : wNorm 4 d.mass (E *ᵥ v) ≤ K * nv := by
    have := hop 0 0 (Nat.zero_le m) v
    rwa [blk_der_zero] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  by_cases hnear : g * κm ≤ 2 * (κp + 1)
  · -- near cells: order zero
    have hg' : (1 + g) ^ m ≤ c2 := by
      rw [hc2]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have : g ≤ 2 * (κp + 1) / κm := by rw [le_div_iff₀ hκ.1]; linarith
      linarith
    calc wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (E *ᵥ v)) * (1 + g) ^ m
        ≤ K * nv * c2 := mul_le_mul ((hPI _).trans h0) hg' hpos.le (by positivity)
      _ ≤ (c1 + c2) * K * nv := by nlinarith [mul_nonneg hK hnv0]
  push Not at hnear
  -- far cells
  by_cases hIe : (Probe.cellSet cg I).Nonempty
  swap
  · have hz : projOn (Probe.cellSet cg I) *ᵥ (E *ᵥ v) = 0 := by
      funext a
      rw [transferSquares_proj_apply]
      have : a ∉ Probe.cellSet cg I := fun h => hIe ⟨a, h⟩
      simp [this]
    rw [hz, transferSquares_w4_zero, zero_mul]
    positivity
  by_cases hJe : (Probe.cellSet cg J).Nonempty
  swap
  · have hz : v = 0 := by
      funext a
      exact hv a fun h => hJe ⟨a, h⟩
    rw [hz, mulVec_zero, mulVec_zero, transferSquares_w4_zero, zero_mul]
    positivity
  obtain ⟨a₀, ha₀⟩ := hIe
  obtain ⟨b₀, hb₀⟩ := hJe
  have hca₀ : cg.cell a₀ = I := (Finset.mem_filter.1 ha₀).2
  have hcb₀ : cg.cell b₀ = J := (Finset.mem_filter.1 hb₀).2
  -- the distance of the anchors
  have hfar := transferSquares_cell_far cg hox hoy hκ.1 hℓ hG a₀ b₀
  rw [hca₀, hcb₀] at hfar
  have hρ : g * κm / 2 ≤ (torusDist a₀ b₀ : ℝ) / ℓ := by
    rw [le_div_iff₀ hℓ]
    nlinarith
  -- a chord coordinate carrying the distance
  have hlow := blk_chord_lower ℓ hℓ a₀ b₀
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, (torusDist a₀ b₀ : ℝ) / ℓ / (2 * Real.pi) ≤
      |chord ℓ i a₀ - chord ℓ i b₀| := by
    by_contra hne
    push Not at hne
    have hs : ∑ i : Fin 4, |chord ℓ i a₀ - chord ℓ i b₀| <
        ∑ _i : Fin 4, (torusDist a₀ b₀ : ℝ) / ℓ / (2 * Real.pi) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hne i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hpi := Real.pi_pos
    have : Real.pi / 2 * ∑ i : Fin 4, |chord ℓ i a₀ - chord ℓ i b₀| <
        (torusDist a₀ b₀ : ℝ) / ℓ := by
      calc _ < Real.pi / 2 * (4 * ((torusDist a₀ b₀ : ℝ) / ℓ / (2 * Real.pi))) :=
            mul_lt_mul_of_pos_left hs (by positivity)
        _ = _ := by field_simp; ring
    linarith
  set w := chord ℓ i with hw
  set D : ℝ := w a₀ - w b₀ with hD
  have hg1 : 1 ≤ g := by
    have : (0 : ℝ) < g := by
      by_contra h0
      push Not at h0
      have : g = 0 := le_antisymm h0 hg0
      rw [this] at hnear
      linarith
    have hn : 1 ≤ Host.cellDist cg I J := by
      rw [hg] at this
      have : 0 < Host.cellDist cg I J := by exact_mod_cast this
      omega
    rw [hg]
    exact_mod_cast hn
  have hDlow : κm * (1 + g) / (8 * Real.pi) ≤ |D| := by
    refine le_trans ?_ hi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : κm * (1 + g) ≤ 2 * (g * κm) := by nlinarith
    nlinarith [Real.pi_pos]
  have hDpos : 0 < |D| := lt_of_lt_of_le (div_pos (mul_pos hκ.1 (by linarith))
    (by positivity)) hDlow
  -- the bounds on the anchors
  have hα : ∀ a ∈ Probe.cellSet cg I, |w a₀ - w a| ≤ M := fun a ha => by
    have hca : cg.cell a = I := (Finset.mem_filter.1 ha).2
    refine (blk_chord_lip ℓ hℓ i a₀ a).trans ?_
    rw [div_le_iff₀ hℓ]
    exact (transferSquares_diam cg hG a₀ a (by rw [hca₀, hca])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ.le)
  have hγ : ∀ b ∈ Probe.cellSet cg J, |w b - w b₀| ≤ M := fun b hb => by
    have hcb : cg.cell b = J := (Finset.mem_filter.1 hb).2
    refine (blk_chord_lip ℓ hℓ i b b₀).trans ?_
    rw [div_le_iff₀ hℓ]
    exact (transferSquares_diam cg hG b b₀ (by rw [hcb₀, hcb])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ.le)
  -- the expansion
  set X : ℕ → ℕ → Site l → ℂ := fun p q => derIter w q E *ᵥ
    fun b => ((w b - w b₀ : ℝ) : ℂ) ^ (m - p - q) * v b with hX
  have hXb : ∀ p q, q ≤ m → wNorm 4 d.mass (X p q) ≤ K * (M ^ (m - p - q) * nv) := fun p q hq => by
    have h := hop i q hq (fun b => ((w b - w b₀ : ℝ) : ℂ) ^ (m - p - q) * v b)
    rw [← blk_der_R] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    calc _ ≤ wNorm (4 / 3) d.mass (((M ^ (m - p - q) : ℝ) : ℂ) • v) := by
          refine transferSquares_wp_mono _ (by norm_num) d.mass hc _ _ fun b => ?_
          by_cases hb : b ∈ Probe.cellSet cg J
          · rw [norm_mul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hγ b hb) _)
              (norm_nonneg _)
          · rw [hv b hb]
            simp only [mul_zero, norm_zero]
            exact norm_nonneg _
      _ = M ^ (m - p - q) * nv := by
          rw [transferSquares_wp_smul _ (by norm_num) d.mass hc, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
  have hvec : projOn (Probe.cellSet cg I) *ᵥ (E *ᵥ v) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        (((m.choose p * (m - p).choose q : ℕ) : ℂ) / ((D : ℝ) : ℂ) ^ m) •
          (fun a => (if a ∈ Probe.cellSet cg I then ((w a₀ - w a : ℝ) : ℂ) ^ p else 0) *
            X p q a) := by
    funext a
    have hD0 : ((D : ℝ) : ℂ) ^ m ≠ 0 := by
      have : (D : ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at hDpos; exact lt_irrefl _ hDpos
      exact pow_ne_zero _ (by exact_mod_cast this)
    rw [transferSquares_proj_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a ∈ Probe.cellSet cg I
    · simp only [ha, ↓reduceIte]
      have hx := blk_expand w E v a₀ b₀ a m
      rw [← hD] at hx
      have he : (E *ᵥ v) a = (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
          ((m.choose p * (m - p).choose q : ℕ) : ℂ) * ((w a₀ - w a : ℝ) : ℂ) ^ p *
            X p q a) / ((D : ℝ) : ℂ) ^ m := by
        rw [eq_div_iff hD0, hx]
      rw [he, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    · simp [ha]
  rw [hvec]
  have hYb : ∀ p q, p ≤ m → q ≤ m - p → wNorm 4 d.mass (fun a => (if a ∈ Probe.cellSet cg I then
      ((w a₀ - w a : ℝ) : ℂ) ^ p else 0) * X p q a) ≤ K * M ^ m * nv := fun p q hpm hq => by
    have h1 : wNorm 4 d.mass (fun a => (if a ∈ Probe.cellSet cg I then
        ((w a₀ - w a : ℝ) : ℂ) ^ p else 0) * X p q a) ≤
          wNorm 4 d.mass (((M ^ p : ℝ) : ℂ) • X p q) :=
      transferSquares_w4_mono d.mass hc _ _ fun a => by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        split_ifs with ha
        · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hα a ha) _
        · rw [norm_zero]
          positivity
    rw [transferSquares_w4_smul d.mass hc, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h1
    refine h1.trans ?_
    calc M ^ p * wNorm 4 d.mass (X p q) ≤ M ^ p * (K * (M ^ (m - p - q) * nv)) :=
          mul_le_mul_of_nonneg_left (hXb p q (by omega)) (by positivity)
      _ = K * (M ^ (p + (m - p - q)) * nv) := by ring
      _ ≤ K * (M ^ m * nv) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hM1 (by omega)) hnv0) hK
      _ = K * M ^ m * nv := by ring
  set Z := K * M ^ m * nv with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hsum : wNorm 4 d.mass (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
      (((m.choose p * (m - p).choose q : ℕ) : ℂ) / ((D : ℝ) : ℂ) ^ m) •
        (fun a => (if a ∈ Probe.cellSet cg I then ((w a₀ - w a : ℝ) : ℂ) ^ p else 0) *
          X p q a)) ≤
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        ((m.choose p * (m - p).choose q : ℕ) : ℝ) / |D| ^ m * Z := by
    refine (transferSquares_w4_sum d.mass hc _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (transferSquares_w4_sum d.mass hc _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [transferSquares_w4_smul d.mass hc, norm_div, Complex.norm_natCast, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hYb p q (by have := Finset.mem_range.1 hp; omega)
      (by have := Finset.mem_range.1 hq; omega)) (by positivity)
  have hs : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℕ) : ℝ) = 2 ^ k := fun k => by
    exact_mod_cast Nat.sum_range_choose k
  have hcoef : ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
      ((m.choose p * (m - p).choose q : ℕ) : ℝ) ≤ 4 ^ m := by
    calc _ = ∑ p ∈ Finset.range (m + 1), ((m.choose p : ℕ) : ℝ) * 2 ^ (m - p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← hs, Finset.mul_sum]
          push_cast
          rfl
      _ ≤ ∑ p ∈ Finset.range (m + 1), ((m.choose p : ℕ) : ℝ) * 2 ^ m :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)
      _ = 4 ^ m := by
          rw [← Finset.sum_mul, hs, ← mul_pow]
          norm_num
  have hD8 : (κm * (1 + g) / (8 * Real.pi)) ^ m ≤ |D| ^ m :=
    pow_le_pow_left₀ (by positivity) hDlow m
  calc _ ≤ (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        ((m.choose p * (m - p).choose q : ℕ) : ℝ) / |D| ^ m * Z) * (1 + g) ^ m :=
        mul_le_mul_of_nonneg_right hsum hpos.le
    _ = (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
          ((m.choose p * (m - p).choose q : ℕ) : ℝ)) * (Z * (1 + g) ^ m / |D| ^ m) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ 4 ^ m * (Z * (1 + g) ^ m / (κm * (1 + g) / (8 * Real.pi)) ^ m) :=
        mul_le_mul hcoef (div_le_div_of_nonneg_left (mul_nonneg hZ0 hpos.le) (by positivity) hD8)
          (div_nonneg (mul_nonneg hZ0 hpos.le) (by positivity)) (by positivity)
    _ = c1 * K * nv := by
        rw [hc1, hZ, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp
        rw [show (32 : ℝ) ^ m = 4 ^ m * 8 ^ m by rw [← mul_pow]; norm_num]
        ring
    _ ≤ (c1 + c2) * K * nv := by nlinarith [mul_nonneg hK hnv0]

/-- The reference block: from the bound `CellWeighted` of the cells at order `n ≥ m`,
`‖1_I Cv‖_{4,c} ≤ c₀^{−n}A_n(1 + g)^{−m}‖v‖_{4/3,c}` for `v` on `J`,
`c₀ = κ₋/(2(κ₋ + κ₊ + 1))`. -/
private theorem blk_cell_ref (d : RespData l) (cg : CellGrid l)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm ∧ κm ≤ κp) (hh : 0 < d.h)
    (hG : cg.Comparable κm κp (ellOf d)) (hc : ∀ a, 0 < d.mass a) (n m : ℕ) (hnm : m ≤ n)
    (An : ℝ) (hW : CellWeighted d n An cg) (I J : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ)
    (hv : ∀ a ∉ Probe.cellSet cg J, v a = 0) :
    wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v)) ≤
      (2 * (κm + κp + 1) / κm) ^ n * An / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass v := by
  set ℓ := ellOf d with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef, ellOf]; positivity
  have hκm : 0 < κm := hκ.1
  have hκp : 0 ≤ κp := (lt_of_lt_of_le hκ.1 hκ.2).le
  set c₀ := κm / (2 * (κm + κp + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set g : ℝ := (Host.cellDist cg I J : ℝ) with hg
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  by_cases hJe : (Probe.cellSet cg J).Nonempty
  swap
  · have hz : v = 0 := funext fun a => hv a fun h => hJe ⟨a, h⟩
    rw [hz, mulVec_zero, mulVec_zero, transferSquares_w4_zero]
    have : wNorm (4 / 3) d.mass (0 : Site l → ℂ) = 0 := by
      have := transferSquares_wp_smul (4 / 3) (by norm_num) d.mass hc 0 (0 : Site l → ℂ)
      rwa [zero_smul, norm_zero, zero_mul] at this
    rw [this, mul_zero]
  have hrv : Probe.restrictTo (Probe.cellSet cg J) v = v := by
    funext a
    simp only [Probe.restrictTo]
    split_ifs with h
    · rfl
    · exact (hv a h).symm
  have hW1 := hW d.C (Set.mem_insert _ _) J v
  rw [hrv] at hW1
  have hsh : Real.sqrt d.h = 1 / ℓ := by rw [hℓdef, ellOf, one_div_one_div]
  -- the weight on `I`
  have hwt : ∀ a ∈ Probe.cellSet cg I, c₀ * (1 + g) ≤
      1 + Probe.rhoSet d (Probe.cellSet cg J) a := fun a ha => by
    have hca : cg.cell a = I := (Finset.mem_filter.1 ha).2
    · rw [Probe.rhoSet, dite_eq_left_of_eq_true (eq_true hJe)]
      have : c₀ * (1 + g) - 1 ≤ (Probe.cellSet cg J).inf' hJe (d.rho a) := by
        refine Finset.le_inf' _ _ fun b hb => ?_
        have hcb : cg.cell b = J := (Finset.mem_filter.1 hb).2
        have hfar := transferSquares_cell_far cg hox hoy hκm hℓ hG a b
        rw [hca, hcb] at hfar
        have hρ : d.rho a b = (torusDist a b : ℝ) / ℓ := by
          rw [RespData.rho, hsh]
          ring
        have h1 := transferSquares_rho_lower hκm hκp g ((torusDist a b : ℝ) / ℓ) (by positivity) (by
          rw [div_add' _ _ _ hℓ.ne', le_div_iff₀ hℓ]
          linarith)
        rw [hρ]
        linarith
      linarith
  set t : ℝ := (1 / c₀) ^ n / (1 + g) ^ m with ht
  have ht0 : 0 ≤ t := by positivity
  have hpt : wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v)) ≤
      wNorm 4 d.mass ((t : ℂ) • fun y => ((1 + Probe.rhoSet d (Probe.cellSet cg J) y) ^ n : ℝ) *
        (d.C *ᵥ v) y) := transferSquares_w4_mono d.mass hc _ _ fun a => by
    rw [transferSquares_proj_apply]
    split_ifs with ha
    · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0, Complex.norm_real, ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      have hw := hwt a ha
      have hw0 : 0 ≤ c₀ * (1 + g) := by positivity
      have h1 : (c₀ * (1 + g)) ^ n ≤ (1 + Probe.rhoSet d (Probe.cellSet cg J) a) ^ n :=
        pow_le_pow_left₀ hw0 hw n
      have h2 : c₀ ^ n * (1 + g) ^ m ≤ (c₀ * (1 + g)) ^ n := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hnm) (by positivity)
      rw [Real.norm_of_nonneg (pow_nonneg (le_trans hw0 hw) _), ht, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity),
        one_mul, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    · rw [norm_zero]
      exact norm_nonneg _
  rw [transferSquares_w4_smul d.mass hc, Complex.norm_real, Real.norm_of_nonneg ht0] at hpt
  refine hpt.trans ?_
  have e : (2 * (κm + κp + 1) / κm) ^ n = (1 / c₀) ^ n := by
    rw [hc₀, one_div_div]
  rw [e]
  calc t * wNorm 4 d.mass _ ≤ t * (An * wNorm (4 / 3) d.mass v) :=
        mul_le_mul_of_nonneg_left hW1 ht0
    _ = _ := by rw [ht]; ring

/-- `C = RGR` for the data `⟨𝔪, β, M, ν⟩`. -/
private theorem blk_C (d : RespData l) (hβ : 0 ≤ d.β) (M : Matrix (Site l) (Site l) ℂ) :
    RespData.C ⟨d.m, d.β, M, d.ν⟩ = Rmat d * M * Rmat d := by
  ext a b
  have hb : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  simp only [RespData.C, RespData.y, Rmat, of_apply, diagonal_mul, mul_diagonal,
    Real.sqrt_mul hβ, Complex.ofReal_mul]
  linear_combination (-(((Real.sqrt (d.ν a).im : ℝ) : ℂ) * M a b *
    ((Real.sqrt (d.ν b).im : ℝ) : ℂ))) * hb

/-- `2^{m²+1}(2S)^mS² + 1 ≤ (2^{m²+m+1} + 1)(1 + S)^{2m+6}` for `S ≥ 1`. -/
private theorem blk_const (m : ℕ) {S : ℝ} (hS : 1 ≤ S) :
    2 ^ (m ^ 2 + 1) * (2 * S) ^ m * S ^ 2 + 1 ≤
      (2 ^ (m ^ 2 + m + 1) + 1) * (1 + S) ^ (2 * m + 6) := by
  have h1 : S ^ (m + 2) ≤ (1 + S) ^ (2 * m + 6) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h2 : (1 : ℝ) ≤ (1 + S) ^ (2 * m + 6) := one_le_pow₀ (by linarith)
  have e : 2 ^ (m ^ 2 + 1) * (2 * S) ^ m * S ^ 2 = 2 ^ (m ^ 2 + m + 1) * S ^ (m + 2) := by
    rw [mul_pow, pow_add, pow_add, pow_add]
    ring
  rw [e, add_mul, one_mul]
  have : (0 : ℝ) < 2 ^ (m ^ 2 + m + 1) := by positivity
  nlinarith

private theorem blk_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (h : OpNormLe M t) : OpNormLe M t' := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `∑_a C(n,a) ∑_c C(n−a,c) ∑_p C(c,p) ≤ 8^n`. -/
private theorem blk_coef3 (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℝ) *
      ∑ c ∈ Finset.range (n - a + 1), (((n - a).choose c : ℕ) : ℝ) *
        ∑ p ∈ Finset.range (c + 1), ((c.choose p : ℕ) : ℝ) ≤ 8 ^ n := by
  have hs : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℕ) : ℝ) = 2 ^ k := fun k => by
    exact_mod_cast Nat.sum_range_choose k
  calc _ ≤ ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℝ) *
        ∑ c ∈ Finset.range (n - a + 1), (((n - a).choose c : ℕ) : ℝ) * 2 ^ n := by
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
        rw [hs]
        have := Finset.mem_range.1 ha
        have := Finset.mem_range.1 hc
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℝ) * (2 ^ n * 2 ^ n) := by
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← Finset.sum_mul, hs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity)
    _ = 8 ^ n := by
        rw [← Finset.sum_mul, hs, ← mul_pow, ← mul_pow]
        norm_num

/-- The dual seed: `|ζ*(∂^cG)(Ry)| ≤ ‖R∂^cG conj ζ‖_{4,c}‖y‖_{4/3,c}` for a symmetric `G`. -/
private theorem blk_seed (d : RespData l) (w : Site l → ℝ) (hc : ∀ a, 0 < d.mass a)
    (hGs : d.Gᵀ = d.G) (c : ℕ)
    (ζ y : Site l → ℂ) :
    ‖star ζ ⬝ᵥ (derIter w c d.G *ᵥ (Rmat d *ᵥ y))‖ ≤
      wNorm 4 d.mass ((Rmat d * derIter w c d.G) *ᵥ star ζ) * wNorm (4 / 3) d.mass y := by
  have hsym : ∀ a b, d.G a b = d.G b a := fun a b => by
    have := congrFun (congrFun hGs b) a
    rwa [transpose_apply] at this
  have hRy : Rmat d *ᵥ y = fun b => ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) * y b := by
    funext b
    simp [Rmat, mulVec_diagonal]
  have e : star ζ ⬝ᵥ (derIter w c d.G *ᵥ (Rmat d *ᵥ y)) =
      ∑ b, ((Rmat d * derIter w c d.G) *ᵥ star ζ) b * ((-1 : ℂ) ^ c * y b) := by
    rw [hRy]
    simp only [dotProduct, mulVec, Rmat, diagonal_mul, blk_der_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hp : ((w a - w b : ℝ) : ℂ) ^ c = ((w b - w a : ℝ) : ℂ) ^ c * (-1 : ℂ) ^ c := by
      rw [← mul_pow]
      congr 1
      push_cast
      ring
    rw [hp, hsym a b]
    ring
  rw [e]
  refine (transferSquares_holder d.mass hc _ _).trans (le_of_eq ?_)
  congr 1
  refine transferSquares_wp_congr _ d.mass _ _ fun b => ?_
  simp

/-- `‖conj‖`: the norm of `B_e` is the same for `z` and `conj z` when `G` is symmetric. -/
private theorem blk_conj {d : RespData l} (hGs : d.Gᵀ = d.G) (ϖ : ℝ)
    (W : Matrix (Site l) (Fin n) ℝ) (z : Fin n → ℂ) :
    star (toC W *ᵥ z) = toC W *ᵥ star z ∧ coeffSq d ϖ W (star z) = coeffSq d ϖ W z := by
  have h : star (toC W *ᵥ z) = toC W *ᵥ star z := by
    funext a
    simp [toC, mulVec, dotProduct]
  refine ⟨h, ?_⟩
  unfold coeffSq
  have e : star (toC W *ᵥ star z) ⬝ᵥ (d.G *ᵥ (toC W *ᵥ star z)) =
      star (toC W *ᵥ z) ⬝ᵥ (d.G *ᵥ (toC W *ᵥ z)) := by
    rw [← h, star_star, dotProduct_mulVec, ← mulVec_transpose, hGs, dotProduct_comm]
  rw [e]
  simp

/-- `‖Mδ‖_{4,c} ≤ ‖δ‖₁ sup_z‖Me_z‖_{4,c}`. -/
private theorem blk_w4_l1 (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (M : Matrix (Site l) (Site l) ℂ) (δ : Site l → ℂ) (B : ℝ)
    (h : ∀ z, wNorm 4 c (M *ᵥ Pi.single z 1) ≤ B) :
    wNorm 4 c (M *ᵥ δ) ≤ (∑ z, ‖δ z‖) * B := by
  have e : M *ᵥ δ = ∑ z, δ z • (M *ᵥ Pi.single z 1) := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, mulVec_single_one, smul_eq_mul]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [e, Finset.sum_mul]
  refine (transferSquares_w4_sum c hc _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [transferSquares_w4_smul c hc]
  exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)

/-- The expansion of `∂^n(GS_bG)` with `S_b = BΔ` into products of derivatives of the factors. -/
private theorem blk_triple (d : RespData l) (w : Site l → ℝ) (Bm Δ Sb : Matrix (Site l) (Site l) ℂ)
    (h : Bm * Δ = Sb) (n : ℕ) (y : Site l → ℂ) :
    (Rmat d * derIter w n (d.G * Sb * d.G) * Rmat d) *ᵥ y =
      ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℂ) •
        ∑ c ∈ Finset.range (n - a + 1), (((n - a).choose c : ℕ) : ℂ) •
          ∑ p ∈ Finset.range (c + 1), ((c.choose p : ℕ) : ℂ) •
            ((Rmat d * derIter w a d.G) *ᵥ (derIter w p Bm *ᵥ (derIter w (c - p) Δ *ᵥ
              (derIter w (n - a - c) d.G *ᵥ (Rmat d *ᵥ y))))) := by
  rw [← h, Matrix.mul_assoc d.G, blk_der_mul, ← mulVec_mulVec, Matrix.mul_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec, blk_der_mul,
    Matrix.sum_mulVec, mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mulVec, mulVec_smul, blk_der_mul, Matrix.sum_mul, Matrix.sum_mulVec, mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mulVec, mulVec_smul]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- `‖Bu‖₁ ≤ (1 + K‖J‖g)‖u‖₁` for `B = 1 − ΔG^b`. -/
private theorem blk_B_l1 {H Δ : Matrix (Site l) (Site l) ℂ} {E K : ℝ} {d : RespData l}
    (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    {W : Matrix (Site l) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ} (hW : Factors Δ W D K)
    (hK : 0 ≤ K) {jj g : ℝ} (hjj : 0 ≤ jj)
    (hJn : ∀ v : Fin n → ℂ,
      ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ v)‖ ≤ jj * ‖WithLp.toLp 2 v‖)
    (hg : 0 ≤ g) (hGg : ∀ a b, ‖d.G a b‖ ≤ g) (y : Site l → ℂ) :
    ∑ a, ‖((1 - Δ * gB d Δ) *ᵥ y) a‖ ≤ (1 + K * jj * g) * ∑ a, ‖y a‖ := by
  obtain ⟨-, -, -, h4, -⟩ := blk_ids hH hβ hroot hG hW
  have hy0 : 0 ≤ ∑ a, ‖y a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSb : (toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (d.G *ᵥ y) =
      toC W *ᵥ (scatJ d Δ W D *ᵥ ((toC W)ᵀ *ᵥ (d.G *ᵥ y))) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have h6 : ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (d.G *ᵥ y)) a‖ ≤
      K * jj * (g * ∑ a, ‖y a‖) := by
    rw [hSb]
    refine (blk_W_l1 hW _).trans ?_
    have h6 := (hJn ((toC W)ᵀ *ᵥ (d.G *ᵥ y))).trans (mul_le_mul_of_nonneg_left
      (blk_WT hW hK _ _ (mul_nonneg hg hy0) (blk_entry _ g hGg y)) hjj)
    refine (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)).trans_eq ?_
    have h7 := Real.mul_self_sqrt hK
    linear_combination (jj * (g * ∑ a, ‖y a‖)) * h7
  have e : (1 - Δ * gB d Δ) *ᵥ y =
      y - (toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (d.G *ᵥ y) := by
    rw [sub_mulVec, one_mulVec, h4, ← mulVec_mulVec]
  have h7 : ∑ a, ‖((1 - Δ * gB d Δ) *ᵥ y) a‖ ≤ (∑ a, ‖y a‖) +
      ∑ a, ‖((toC W * scatJ d Δ W D * (toC W)ᵀ) *ᵥ (d.G *ᵥ y)) a‖ := by
    rw [e, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => norm_sub_le _ _
  exact h7.trans ((add_le_add le_rfl h6).trans_eq (by ring))

/-- The mixed norm of the derivatives of `E = GWJWᵗG`, §25.6: for `n ≤ m₀` and one chord,
`‖R∂^nE Ry‖_{4,c} ≤ 8^n(2^{m₀²+1}(2S)^{m₀}S² + 1)‖y‖_{4/3,c}` with `S = S_{m₀}`, when the terms with
a derivative of `Δ` are small. -/
private theorem blk_opE {H Δ : Matrix (Site l) (Site l) ℂ} {E K : ℝ} {d : RespData l}
    (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    {W : Matrix (Site l) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ} (hW : Factors Δ W D K)
    (hK : 0 ≤ K) {ϖ : ℝ} {m0 : ℕ} {S : ℕ → ℝ} (hsrc : ∀ x, SourceCoeff d ϖ m0 S W x)
    (hsites : ∀ x z, SourceCoeff d ϖ m0 S (siteCol z) x) (hS1 : ∀ i, 1 ≤ S i)
    (hSm : Monotone S) (hϖ : 0 < ϖ) (hϖ1 : ϖ ≤ 1) {jj g ε : ℝ} (hjj : 0 ≤ jj)
    (hJn : ∀ v : Fin n → ℂ,
      ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ v)‖ ≤ jj * ‖WithLp.toLp 2 v‖)
    (hform : ∀ v v' : Fin n → ℂ,
      ‖star v' ⬝ᵥ ((coeffMat d ϖ W * scatJ d Δ W D * coeffMat d ϖ W) *ᵥ v)‖ ≤
        2 * Real.sqrt (coeffSq d ϖ W v) * Real.sqrt (coeffSq d ϖ W v'))
    (hg : 1 ≤ g) (hGg : ∀ a b, ‖d.G a b‖ ≤ g) (hyg : ∀ a, (d.G a a).im ≤ g) (i : Fin 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hΔε : ∀ r, 1 ≤ r → ∑ a, ∑ b, ‖derIter (chord (ellOf d) i) r Δ a b‖ ≤ ε)
    (hc : ∀ a, 0 < d.mass a) (hGs : d.Gᵀ = d.G)
    (herr : 8 ^ (m0 ^ 2) * ((1 + K * jj * (2 * S m0 * g)) * (2 * S m0 * g)) ^ (m0 + 3) * ε ≤ 1) :
    ∀ n₀ ≤ m0, ∀ y : Site l → ℂ,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) n₀
          (d.G * (toC W * scatJ d Δ W D * (toC W)ᵀ) * d.G) * Rmat d) *ᵥ y) ≤
        8 ^ n₀ * (2 ^ (m0 ^ 2 + 1) * (2 * S m0) ^ m0 * S m0 ^ 2 + 1) *
          wNorm (4 / 3) d.mass y := by
  intro n₀ hn y
  set ny := wNorm (4 / 3) d.mass y with hnydef
  have hny : 0 ≤ ny := transferSquares_wp_nonneg _ d.mass hc y
  set SJ := S m0 with hSJ
  set Mb := 2 ^ (m0 ^ 2 + 1) * (2 * SJ) ^ m0 * SJ ^ 2 with hMb
  set g2 := 2 * SJ * g with hg2
  set Λ := (1 + K * jj * g2) * g2 with hΛ
  set Tt := SJ * Real.sqrt (2 * g) with hTt
  have hSJ1 : 1 ≤ SJ := hS1 m0
  have hSJ0 : 0 ≤ SJ := by linarith
  have hS0 : ∀ i, 0 ≤ S i := fun i => zero_le_one.trans (hS1 i)
  have hSle : ∀ p ≤ m0, S p ≤ SJ := fun p hp => hSm hp
  have hg0 : 0 ≤ g := zero_le_one.trans hg
  have hg21 : 1 ≤ g2 := by rw [hg2]; nlinarith
  have hg20 : 0 ≤ g2 := by linarith
  have hKj : 0 ≤ K * jj := mul_nonneg hK hjj
  have hKjg : 0 ≤ K * jj * g2 := mul_nonneg hKj hg20
  have hΛg : g2 ≤ Λ := by rw [hΛ]; nlinarith
  have hΛB : 1 + K * jj * g2 ≤ Λ := by rw [hΛ]; nlinarith
  have hΛK : K * jj ≤ Λ := by nlinarith
  have hΛ1 : 1 ≤ Λ := hg21.trans hΛg
  have hΛ0 : 0 ≤ Λ := by linarith
  have hTt0 : 0 ≤ Tt := mul_nonneg hSJ0 (Real.sqrt_nonneg _)
  have hTt2 : Tt * Tt ≤ Λ ^ 2 := by
    have h1 : Tt * Tt = SJ ^ 2 * (2 * g) := by
      rw [hTt]
      have := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 2 * g)
      linear_combination SJ ^ 2 * this
    have h2 : SJ ^ 2 * (2 * g) ≤ g2 ^ 2 := by
      rw [hg2]
      nlinarith [mul_nonneg (sq_nonneg SJ) hg0,
        mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg SJ) hg0)]
    rw [h1]
    exact h2.trans (pow_le_pow_left₀ hg20 hΛg 2)
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  obtain ⟨-, -, h3, -, -⟩ := blk_ids hH hβ hroot hG hW
  -- the columns of `R∂^aG`
  have hcol : ∀ a ≤ m0, ∀ z, wNorm 4 d.mass
      ((Rmat d * derIter (chord (ellOf d) i) a d.G) *ᵥ Pi.single z 1) ≤ Tt := fun a ha z => by
    refine (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      ((blk_site_col (hsites z z) i ha).trans ?_)
    exact mul_le_mul (hSle a ha) (Real.sqrt_le_sqrt (by linarith [hyg z])) (Real.sqrt_nonneg _)
      hSJ0
  have hsrcW : ∀ a ≤ m0, ∀ z : Fin n → ℂ, wNorm 4 d.mass
      ((Rmat d * derIter (chord (ellOf d) i) a d.G) *ᵥ (toC W *ᵥ z)) ≤
        S a * Real.sqrt (coeffSq d ϖ W z) := fun a ha z => by
    have h := (hsrc 0 i z 0).1 a ha d.G (Set.mem_insert _ _)
    rw [(blk_src_zero d ϖ W 0 z).1, (blk_src_zero d ϖ W 0 z).2] at h
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h
  -- one term
  have hterm : ∀ a c p b, a ≤ m0 → p ≤ c → c ≤ m0 → b ≤ m0 →
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) a d.G) *ᵥ
        (derIter (chord (ellOf d) i) p (1 - Δ * gB d Δ) *ᵥ
          (derIter (chord (ellOf d) i) (c - p) Δ *ᵥ
            (derIter (chord (ellOf d) i) b d.G *ᵥ (Rmat d *ᵥ y))))) ≤ (Mb + 1) * ny := by
    intro a c p b ha hpc hc' hb
    have hpm : p ≤ m0 := hpc.trans hc'
    set χ := derIter (chord (ellOf d) i) b d.G *ᵥ (Rmat d *ᵥ y) with hχ
    have hχe : ∀ s : Site l, ‖χ s‖ ≤ Tt * ny := fun s => by
      have h := blk_seed d (chord (ellOf d) i) hc hGs b (Pi.single s (1 : ℂ)) y
      rw [blk_star_single, single_dotProduct, one_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hcol b hb s) hny)
    have hχ0 : 0 ≤ Tt * ny := mul_nonneg hTt0 hny
    have hχd : ∀ z : Fin n → ℂ, ‖star z ⬝ᵥ ((toC W)ᵀ *ᵥ χ)‖ ≤
        (S b * ny) * Real.sqrt (coeffSq d ϖ W z) := fun z => by
      have hVt : ((toC W)ᵀ)ᴴ = toC W := by rw [← blk_toC_conj, conjTranspose_conjTranspose]
      rw [blk_adj_dot, hVt]
      have h := blk_seed d (chord (ellOf d) i) hc hGs b (toC W *ᵥ z) y
      have h2 := hsrcW b hb (star z)
      rw [(blk_conj hGs ϖ W z).2] at h2
      calc ‖star (toC W *ᵥ z) ⬝ᵥ χ‖ ≤ wNorm 4 d.mass
            ((Rmat d * derIter (chord (ellOf d) i) b d.G) *ᵥ (toC W *ᵥ star z)) * ny := by
              rw [← (blk_conj hGs ϖ W z).1]
              exact h
        _ ≤ S b * Real.sqrt (coeffSq d ϖ W z) * ny := mul_le_mul_of_nonneg_right h2 hny
        _ = _ := by ring
    -- the size of the terms with a derivative of `Δ`
    have hsmall : 8 ^ (p ^ 2) * (Λ ^ p * (Λ * (ε * (Tt * ny)))) * Tt ≤ ny := by
      have e1 : (8 : ℝ) ^ (p ^ 2) ≤ 8 ^ (m0 ^ 2) :=
        pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hpm 2)
      have e2 : Λ ^ p ≤ Λ ^ m0 := pow_le_pow_right₀ hΛ1 hpm
      calc 8 ^ (p ^ 2) * (Λ ^ p * (Λ * (ε * (Tt * ny)))) * Tt
          = 8 ^ (p ^ 2) * Λ ^ p * (Λ * (ε * ny) * (Tt * Tt)) := by ring
        _ ≤ 8 ^ (m0 ^ 2) * Λ ^ m0 * (Λ * (ε * ny) * Λ ^ 2) :=
            mul_le_mul (mul_le_mul e1 e2 (pow_nonneg hΛ0 _) (by positivity))
              (mul_le_mul_of_nonneg_left hTt2 (mul_nonneg hΛ0 (mul_nonneg hε hny)))
              (mul_nonneg (mul_nonneg hΛ0 (mul_nonneg hε hny)) (mul_nonneg hTt0 hTt0))
              (mul_nonneg (by positivity) (pow_nonneg hΛ0 _))
        _ = 8 ^ (m0 ^ 2) * Λ ^ (m0 + 3) * ε * ny := by ring
        _ ≤ 1 * ny := mul_le_mul_of_nonneg_right herr hny
        _ = ny := one_mul _
    have hout := fun (δ : Site l → ℂ) => blk_w4_l1 d.mass hc
      (Rmat d * derIter (chord (ellOf d) i) a d.G) δ Tt (hcol a ha)
    rcases eq_or_lt_of_le hpc with hpc' | hpc'
    · subst hpc'
      rw [Nat.sub_self, blk_der_zero]
      have hBu : (1 - Δ * gB d Δ) *ᵥ (Δ *ᵥ χ) =
          toC W *ᵥ (scatJ d Δ W D *ᵥ ((toC W)ᵀ *ᵥ χ)) := by
        rw [mulVec_mulVec, h3]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      have hΓ : ∑ s, ‖((1 - Δ * gB d Δ) *ᵥ (Δ *ᵥ χ)) s‖ ≤ Λ * (Tt * ny) := by
        rw [hBu]
        refine (blk_W_l1 hW _).trans ?_
        have h6 := (hJn ((toC W)ᵀ *ᵥ χ)).trans
          (mul_le_mul_of_nonneg_left (blk_WT hW hK χ _ hχ0 hχe) hjj)
        refine (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)).trans ?_
        have h7 := Real.mul_self_sqrt hK
        calc Real.sqrt K * (jj * (Real.sqrt K * (Tt * ny))) = K * jj * (Tt * ny) := by
              linear_combination (jj * (Tt * ny)) * h7
          _ ≤ _ := mul_le_mul_of_nonneg_right hΛK hχ0
      obtain ⟨z, δ, hs, hz, hδ⟩ := (blk_recursion hH hβ hroot hG hW hK hsrc hsites hS1 hSm hϖ hϖ1
        hjj hJn hform hg hGg hyg i hε hε1 hΔε (Δ *ᵥ χ) hΓ le_rfl).2 _ hBu p hpm
      have hA : ∀ z : Fin n → ℂ,
          Real.sqrt (‖WithLp.toLp 2 ((Rmat d * d.G * toC W) *ᵥ z)‖ ^ 2 +
            ϖ * ‖WithLp.toLp 2 z‖ ^ 2) = Real.sqrt (coeffSq d ϖ W z) := fun z => by
        rw [blk_coeffSq hH.1 hβ hroot hG]
      have hz0 : Real.sqrt (coeffSq d ϖ W (scatJ d Δ W D *ᵥ ((toC W)ᵀ *ᵥ χ))) ≤
          2 * (S b * ny) := by
        rw [← hA]
        refine blk_dual _ _ ϖ _ hϖ (mul_nonneg (hS0 _) hny) (fun v v' => ?_) _ (fun z => ?_)
        · rw [← blk_coeffMat hH.1 hβ hroot hG, hA, hA]
          exact hform v v'
        · rw [hA]
          exact hχd z
      rw [hs, mulVec_add]
      refine (transferSquares_w4_add d.mass hc _ _).trans ?_
      have t1 : wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) a d.G) *ᵥ (toC W *ᵥ z)) ≤
          Mb * ny := by
        refine (hsrcW a ha z).trans ?_
        calc S a * Real.sqrt (coeffSq d ϖ W z)
            ≤ SJ * (2 ^ (m0 ^ 2) * (2 * SJ) ^ m0 * (2 * (SJ * ny))) := by
              refine mul_le_mul (hSle a ha) (hz.trans ?_) (Real.sqrt_nonneg _) hSJ0
              refine mul_le_mul (mul_le_mul
                (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hpm 2))
                (pow_le_pow_right₀ (by linarith) hpm) (by positivity) (by positivity))
                (hz0.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hSle b hb) hny) (by norm_num)))
                (Real.sqrt_nonneg _) (by positivity)
          _ = Mb * ny := by rw [hMb]; ring
      have t2 : wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) a d.G) *ᵥ δ) ≤ ny := by
        refine (hout δ).trans ((mul_le_mul_of_nonneg_right hδ hTt0).trans ?_)
        refine le_trans (le_of_eq ?_) hsmall
        ring
      linarith
    · have hcp : 1 ≤ c - p := by omega
      set u₀ := derIter (chord (ellOf d) i) (c - p) Δ *ᵥ χ with hu₀
      have hu : ∑ s, ‖u₀ s‖ ≤ ε * (Tt * ny) :=
        (blk_entrySum _ _ _ hχe).trans (mul_le_mul_of_nonneg_right (hΔε _ hcp) hχ0)
      have hΓ : ∑ s, ‖((1 - Δ * gB d Δ) *ᵥ u₀) s‖ ≤ Λ * (ε * (Tt * ny)) := by
        have h0 := blk_B_l1 hH hβ hroot hG hW hK hjj hJn (by linarith : 0 ≤ g2)
          (fun s t => (hGg s t).trans (by rw [hg2]; nlinarith)) u₀
        refine h0.trans (mul_le_mul hΛB hu (Finset.sum_nonneg fun _ _ => norm_nonneg _) hΛ0)
      have hcr := (blk_recursion hH hβ hroot hG hW hK hsrc hsites hS1 hSm hϖ hϖ1
        hjj hJn hform hg hGg hyg i hε hε1 hΔε u₀ hΓ le_rfl).1 p hpm
      refine (hout _).trans ((mul_le_mul_of_nonneg_right hcr hTt0).trans (hsmall.trans ?_))
      nlinarith
  -- the sum
  rw [blk_triple d _ _ Δ _ h3]
  refine (transferSquares_w4_sum d.mass hc _ _).trans ?_
  have hK0 : 0 ≤ (Mb + 1) * ny := by positivity
  calc _ ≤ ∑ a ∈ Finset.range (n₀ + 1), ((n₀.choose a : ℕ) : ℝ) *
          ∑ c ∈ Finset.range (n₀ - a + 1), (((n₀ - a).choose c : ℕ) : ℝ) *
            ∑ p ∈ Finset.range (c + 1), ((c.choose p : ℕ) : ℝ) * ((Mb + 1) * ny) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha' := Finset.mem_range.1 ha
        rw [transferSquares_w4_smul d.mass hc, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (transferSquares_w4_sum d.mass hc _ _).trans (Finset.sum_le_sum fun c hcm => ?_)
        have hc'' := Finset.mem_range.1 hcm
        rw [transferSquares_w4_smul d.mass hc, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (transferSquares_w4_sum d.mass hc _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hp' := Finset.mem_range.1 hp
        rw [transferSquares_w4_smul d.mass hc, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hterm a c p (n₀ - a - c) (by omega) (by omega)
          (by omega) (by omega)) (Nat.cast_nonneg _)
    _ = (∑ a ∈ Finset.range (n₀ + 1), ((n₀.choose a : ℕ) : ℝ) *
          ∑ c ∈ Finset.range (n₀ - a + 1), (((n₀ - a).choose c : ℕ) : ℝ) *
            ∑ p ∈ Finset.range (c + 1), ((c.choose p : ℕ) : ℝ)) * ((Mb + 1) * ny) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ 8 ^ n₀ * ((Mb + 1) * ny) := mul_le_mul_of_nonneg_right (blk_coef3 n₀) hK0
    _ = _ := by rw [hMb]; ring

/-! ### The trace bound -/

section Trace

variable {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin n) ℝ}
  {D : Matrix (Fin n) (Fin n) ℝ} {ϖ κ S0 : ℝ}

/-- The charge tested against a matrix `M` with `|⟨z', Mz⟩| ≤ λ‖B_e z‖‖B_e z'‖`. -/
private theorem blk_charge_scale (hch : ChargeCoeff d ϖ Δ W D κ) (M : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hM : ∀ z z' : Fin n → ℂ, ‖star z' ⬝ᵥ (M *ᵥ z)‖ ≤
      lam * (Real.sqrt (coeffSq d ϖ W z) * Real.sqrt (coeffSq d ϖ W z'))) :
    ‖(M * scatJ d Δ W D).trace‖ ≤ κ * lam := by
  have hb : ∀ u v, 0 ≤ Real.sqrt (coeffSq d ϖ W u) * Real.sqrt (coeffSq d ϖ W v) :=
    fun u v => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- the bound for every larger `λ > 0`
  have hpos : ∀ mu, 0 < mu → lam ≤ mu → ‖(M * scatJ d Δ W D).trace‖ ≤ κ * mu := by
    intro mu hmu hle
    have h := hch (((mu⁻¹ : ℝ) : ℂ) • M) (fun u v => by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hmu.le)]
      calc mu⁻¹ * ‖star v ⬝ᵥ (M *ᵥ u)‖ ≤
          mu⁻¹ * (mu * (Real.sqrt (coeffSq d ϖ W u) * Real.sqrt (coeffSq d ϖ W v))) :=
            mul_le_mul_of_nonneg_left ((hM u v).trans (mul_le_mul_of_nonneg_right hle (hb u v)))
              (inv_nonneg.2 hmu.le)
        _ = _ := by field_simp)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hmu.le), inv_mul_le_iff₀ hmu] at h
    linarith
  rcases hlam.eq_or_lt with h0 | h0
  · refine le_of_forall_pos_le_add fun e he => ?_
    have hκ : 0 ≤ κ := by
      have h := hch 0 (fun u v => by
        rw [zero_mulVec, dotProduct_zero, norm_zero]
        exact hb u v)
      rwa [Matrix.zero_mul, Matrix.trace_zero, norm_zero] at h
    have h := hpos (e / (κ + 1)) (by positivity) (by rw [← h0]; positivity)
    refine h.trans ?_
    rw [← h0, mul_zero, zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · exact hpos lam h0 le_rfl

/-- The pairing of `G^b − G` with a matrix `Φ`: it is `−tr(Wᵗ(GΦᵗG)W J)`. -/
private theorem blk_pair (hch : ChargeCoeff d ϖ Δ W D κ)
    (hgB : gB d Δ = d.G - d.G * (toC W * scatJ d Δ W D * (toC W)ᵀ) * d.G) (hGs : d.Gᵀ = d.G)
    (Φ : Matrix (Site l) (Site l) ℂ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hadm : ∀ z z' : Fin n → ℂ,
      ‖∑ x, ∑ y, (d.G *ᵥ (toC W *ᵥ star z')) y * Φ x y * (d.G *ᵥ (toC W *ᵥ z)) x‖ ≤
        lam * (Real.sqrt (coeffSq d ϖ W z) * Real.sqrt (coeffSq d ϖ W z'))) :
    ‖∑ x, ∑ y, (gB d Δ - d.G) x y * Φ x y‖ ≤ κ * lam := by
  have e : ∑ x, ∑ y, (gB d Δ - d.G) x y * Φ x y =
      -((toC W)ᵀ * (d.G * Φᵀ * d.G) * toC W * scatJ d Δ W D).trace := by
    rw [hgB, sub_sub_cancel_left, transferSquares_sum_entry, Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    have e1 : d.G * (toC W * scatJ d Δ W D * (toC W)ᵀ) * d.G * Φᵀ =
        (d.G * toC W * scatJ d Δ W D) * ((toC W)ᵀ * d.G * Φᵀ) := by
      simp only [Matrix.mul_assoc]
    have e2 : (toC W)ᵀ * (d.G * Φᵀ * d.G) * toC W * scatJ d Δ W D =
        ((toC W)ᵀ * d.G * Φᵀ) * (d.G * toC W * scatJ d Δ W D) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, Matrix.trace_mul_comm]
  rw [e, norm_neg]
  refine blk_charge_scale hch _ lam hlam fun z z' => ?_
  have hVt : ((toC W)ᵀ)ᴴ = toC W := by rw [← blk_toC_conj, conjTranspose_conjTranspose]
  have e3 : star z' ⬝ᵥ (((toC W)ᵀ * (d.G * Φᵀ * d.G) * toC W) *ᵥ z) =
      star (toC W *ᵥ z') ⬝ᵥ ((d.G * Φᵀ * d.G) *ᵥ (toC W *ᵥ z)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, blk_adj_dot, hVt]
  rw [e3, transferSquares_adm_eq hGs, (blk_conj hGs ϖ W z').1]
  exact hadm z z'

variable (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)

include hm hβ hy in
private theorem blk_mass_pos (a : Site l) : 0 < d.mass a := by
  have := hy a
  have : 0 < d.h := div_pos hβ hm
  unfold RespData.mass
  positivity

include hm hβ hy in
/-- The diagonal test: `|∑_z(Gζ)_z√h f_z(Gξ)_z| ≤ ‖f‖₂‖RGζ‖_{4,c}‖RGξ‖_{4,c}/u`. -/
private theorem blk_diag_adm (f ζ ξ : Site l → ℂ) :
    ‖∑ x, ∑ z, (d.G *ᵥ ζ) z *
        (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * f a) x z * (d.G *ᵥ ξ) x‖ ≤
      Real.sqrt (l2sq f) * wNorm 4 d.mass ((Rmat d * d.G) *ᵥ ζ) *
        wNorm 4 d.mass ((Rmat d * d.G) *ᵥ ξ) / d.m := by
  have hc := blk_mass_pos hm hβ hy
  have e : ∑ x, ∑ z, (d.G *ᵥ ζ) z *
        (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * f a) x z * (d.G *ᵥ ξ) x =
      ∑ z, f z * ((Rmat d * d.G) *ᵥ ζ) z * ((Rmat d * d.G) *ᵥ ξ) z /
        ((d.m * Real.sqrt (d.mass z) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [diagonal_apply_ne _ (Ne.symm hz)])
      (by simp), diagonal_apply_eq]
    have := transferSquares_GG hm hβ hy ζ ξ x
    linear_combination f x * this
  rw [e]
  have hcs := transferSquares_cs3 d.mass hc f ((Rmat d * d.G) *ᵥ ζ) ((Rmat d * d.G) *ᵥ ξ)
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hcs hm.le))
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hm.le (Real.sqrt_nonneg _))]
  field_simp

include hm hβ hy in
/-- The block test: for `N` with `‖1_I diag(√y)N diag(√y)w‖_{4,c} ≤ L_b‖w‖_{4/3,c}` on `w` supported
in `J`, `|∑(Gζ)_z(1_I f)_xN_xz(1_J g)_z(Gξ)_x| ≤ L_b‖f‖₂‖g‖₂‖RGζ‖_{4,c}‖RGξ‖_{4,c}/u`. -/
private theorem blk_block_adm
    (I J : Finset (Site l)) (N : Matrix (Site l) (Site l) ℂ) (Lb : ℝ) (hLb : 0 ≤ Lb)
    (hN : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
      wNorm 4 d.mass (projOn I *ᵥ ((of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
        ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w)) ≤ Lb * wNorm (4 / 3) d.mass w)
    (f g ζ ξ : Site l → ℂ) :
    ‖∑ x, ∑ z, (d.G *ᵥ ζ) z *
        ((projOn I *ᵥ f) x * N x z * (projOn J *ᵥ g) z) * (d.G *ᵥ ξ) x‖ ≤
      Lb * (Real.sqrt (l2sq g) * wNorm 4 d.mass ((Rmat d * d.G) *ᵥ ζ)) *
        (Real.sqrt (l2sq f) * wNorm 4 d.mass ((Rmat d * d.G) *ᵥ ξ)) / d.m := by
  have hc := blk_mass_pos hm hβ hy
  set X := (Rmat d * d.G) *ᵥ ξ
  set Y := (Rmat d * d.G) *ᵥ ζ
  set V : Site l → ℂ := fun x => (projOn I *ᵥ f) x * X x / ((Real.sqrt (d.mass x) : ℝ) : ℂ)
  set Z : Site l → ℂ := fun z => (projOn J *ᵥ g) z * Y z / ((Real.sqrt (d.mass z) : ℝ) : ℂ)
  set Nt : Matrix (Site l) (Site l) ℂ := of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
    ((Real.sqrt (d.y b) : ℝ) : ℂ)
  have hZJ : ∀ a ∉ J, Z a = 0 := fun a ha => by
    simp only [Z, transferSquares_proj_apply, ha, ↓reduceIte, zero_mul, zero_div]
  have hsc0 : ∀ a, ((Real.sqrt (d.mass a) : ℝ) : ℂ) ≠ 0 := fun a => by
    exact_mod_cast (Real.sqrt_pos.2 (hc a)).ne'
  have hsm : ((Real.sqrt d.m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hm).ne'
  have hyx : ∀ a, (d.G *ᵥ ξ) a = X a * ((Real.sqrt (d.y a) : ℝ) : ℂ) /
      ((Real.sqrt d.m * Real.sqrt (d.mass a) : ℝ) : ℂ) := transferSquares_Gy hm hβ hy ξ
  have hyz : ∀ a, (d.G *ᵥ ζ) a = Y a * ((Real.sqrt (d.y a) : ℝ) : ℂ) /
      ((Real.sqrt d.m * Real.sqrt (d.mass a) : ℝ) : ℂ) := transferSquares_Gy hm hβ hy ζ
  have e : ∑ x, ∑ z, (d.G *ᵥ ζ) z *
        ((projOn I *ᵥ f) x * N x z * (projOn J *ᵥ g) z) * (d.G *ᵥ ξ) x =
      (∑ x, V x * (Nt *ᵥ Z) x) / ((d.m : ℝ) : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hyx x]
    simp_rw [hyz]
    rw [show (Nt *ᵥ Z) x = ∑ z, Nt x z * Z z from rfl, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [V, Z, Nt, of_apply]
    have hm2 : ((Real.sqrt d.m : ℝ) : ℂ) * ((Real.sqrt d.m : ℝ) : ℂ) = ((d.m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]
    have hm0 : ((d.m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hcx := hsc0 x
    have hcz := hsc0 z
    push_cast
    field_simp
    rw [sq, hm2]
    ring
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
  have hl2P : ∀ (U : Finset (Site l)) (h : Site l → ℂ),
      Real.sqrt (l2sq (projOn U *ᵥ h)) ≤ Real.sqrt (l2sq h) := fun U h => by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
    rw [transferSquares_proj_apply]
    split_ifs <;> simp
  have hV : wNorm (4 / 3) d.mass V ≤ Real.sqrt (l2sq f) * wNorm 4 d.mass X :=
    (transferSquares_mulw d.mass hc (projOn I *ᵥ f) X).trans
      (mul_le_mul_of_nonneg_right (hl2P I f) (transferSquares_w4_nonneg _ hc _))
  have hZ : wNorm (4 / 3) d.mass Z ≤ Real.sqrt (l2sq g) * wNorm 4 d.mass Y :=
    (transferSquares_mulw d.mass hc (projOn J *ᵥ g) Y).trans
      (mul_le_mul_of_nonneg_right (hl2P J g) (transferSquares_w4_nonneg _ hc _))
  have hNZ : wNorm 4 d.mass (projOn I *ᵥ (Nt *ᵥ Z)) ≤ Lb * wNorm (4 / 3) d.mass Z := hN Z hZJ
  have hVI : ∑ x, V x * (Nt *ᵥ Z) x = ∑ x, (projOn I *ᵥ (Nt *ᵥ Z)) x * V x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [transferSquares_proj_apply]
    by_cases hx : x ∈ I
    · rw [ite_eq_left_iff.2 (fun h => absurd hx h), mul_comm]
    · simp only [V, transferSquares_proj_apply, hx, ↓reduceIte, zero_mul, zero_div]
  rw [hVI]
  refine div_le_div_of_nonneg_right ((transferSquares_holder d.mass hc _ V).trans ?_) hm.le
  exact mul_le_mul (hNZ.trans (mul_le_mul_of_nonneg_left hZ hLb)) hV
    (transferSquares_wp_nonneg (4 / 3) d.mass hc V)
    (mul_nonneg hLb (mul_nonneg (Real.sqrt_nonneg _) (transferSquares_w4_nonneg _ hc _)))

variable (hGs : d.Gᵀ = d.G) (hS0 : 0 ≤ S0)
  (hsrc : ∀ z : Fin n → ℂ,
    wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (toC W *ᵥ z)) ≤ S0 * Real.sqrt (coeffSq d ϖ W z))
  (hch : ChargeCoeff d ϖ Δ W D κ)
  (hgB : gB d Δ = d.G - d.G * (toC W * scatJ d Δ W D * (toC W)ᵀ) * d.G)

include hm hβ hy hGs hS0 hsrc hch hgB

/-- One block of `G^b − G` against a full block:
`|∑(G^b − G)_xz(1_I f)_xN_xz(1_J g)_z| ≤ κL_b‖f‖₂‖g‖₂S₀²/u`. -/
private theorem blk_pairN
    (I J : Finset (Site l)) (N : Matrix (Site l) (Site l) ℂ) (Lb : ℝ) (hLb : 0 ≤ Lb)
    (hN : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
      wNorm 4 d.mass (projOn I *ᵥ ((of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
        ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w)) ≤ Lb * wNorm (4 / 3) d.mass w)
    (f g : Site l → ℂ) :
    ‖∑ x, ∑ z, (gB d Δ - d.G) x z * ((projOn I *ᵥ f) x * N x z * (projOn J *ᵥ g) z)‖ ≤
      κ * (Lb * Real.sqrt (l2sq f) * Real.sqrt (l2sq g) * S0 ^ 2 / d.m) := by
  refine blk_pair hch hgB hGs
    (of fun x z => (projOn I *ᵥ f) x * N x z * (projOn J *ᵥ g) z) _ (by positivity)
    fun z z' => (blk_block_adm hm hβ hy I J N Lb hLb hN f g _ _).trans ?_
  have h1 := hsrc z
  have h2 := hsrc (star z')
  rw [(blk_conj hGs ϖ W z').2] at h2
  have hc := blk_mass_pos hm hβ hy
  have h10 := transferSquares_w4_nonneg d.mass hc ((Rmat d * d.G) *ᵥ (toC W *ᵥ z))
  calc _ ≤ Lb * (Real.sqrt (l2sq g) * (S0 * Real.sqrt (coeffSq d ϖ W z'))) *
        (Real.sqrt (l2sq f) * (S0 * Real.sqrt (coeffSq d ϖ W z))) / d.m := by gcongr
    _ = _ := by ring

/-- (25.10) [eq:G104], the diagonal: `‖√(β/u) diag(G^b − G)‖_loc ≤ S₀²κ/u`. -/
private theorem blk_loc (cg : CellGrid l) :
    LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δ z z - d.G z z))
      (S0 ^ 2 * (κ / d.m)) := by
  intro I
  set U := Probe.cellSet cg I
  set F : Site l → ℂ := fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δ z z - d.G z z) with hF
  set fv : Site l → ℂ := fun z => if z ∈ U then star (F z) else 0 with hfv
  set s := ∑ a ∈ U, ‖F a‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl2 : l2sq fv = s := by
    have e : ∀ a, ‖fv a‖ ^ 2 = if a ∈ U then ‖F a‖ ^ 2 else 0 := fun a => by
      simp only [hfv]
      split_ifs <;> simp
    simp only [l2sq, e]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hpr := blk_pair hch hgB hGs
    (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * fv a) (Real.sqrt (l2sq fv) * S0 ^ 2 / d.m)
    (by positivity) (fun z z' => (blk_diag_adm hm hβ hy fv _ _).trans (by
      have h1 := hsrc z
      have h2 := hsrc (star z')
      rw [(blk_conj hGs ϖ W z').2] at h2
      have hc := blk_mass_pos hm hβ hy
      have h10 := transferSquares_w4_nonneg d.mass hc ((Rmat d * d.G) *ᵥ (toC W *ᵥ z))
      calc _ ≤ Real.sqrt (l2sq fv) * (S0 * Real.sqrt (coeffSq d ϖ W z')) *
            (S0 * Real.sqrt (coeffSq d ϖ W z)) / d.m := by gcongr
        _ = _ := by ring))
  have he : ∑ x, ∑ z, (gB d Δ - d.G) x z *
      (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * fv a) x z = ((s : ℝ) : ℂ) := by
    have h1 : ∀ x, ∑ z, (gB d Δ - d.G) x z *
        (diagonal fun a => ((Real.sqrt d.h : ℝ) : ℂ) * fv a) x z =
          if x ∈ U then ((‖F x‖ ^ 2 : ℝ) : ℂ) else 0 := fun x => by
      rw [Finset.sum_eq_single x (fun z _ hz => by simp [diagonal_apply_ne _ (Ne.symm hz)])
        (by simp), diagonal_apply_eq]
      by_cases hx : x ∈ U
      · have h2 : ((‖F x‖ ^ 2 : ℝ) : ℂ) = F x * star (F x) := by
          rw [Complex.star_def, Complex.mul_conj']
          push_cast
          rfl
        simp only [hfv, hx, ↓reduceIte]
        rw [h2]
        simp only [hF, Matrix.sub_apply]
        ring
      · simp [hfv, hx]
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_of_nonneg hs0, hl2] at hpr
  have hsq := Real.mul_self_sqrt hs0
  rcases (Real.sqrt_nonneg s).eq_or_lt with h0 | hpos
  · have : s = 0 := by rw [← hsq, ← h0, mul_zero]
    rw [this]
    positivity
  · have h2 : Real.sqrt s ≤ S0 ^ 2 * (κ / d.m) := by
      have h3 : Real.sqrt s * Real.sqrt s ≤ (S0 ^ 2 * (κ / d.m)) * Real.sqrt s := by
        rw [hsq]
        calc s ≤ κ * (Real.sqrt s * S0 ^ 2 / d.m) := hpr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 hpos
    calc s = Real.sqrt s ^ 2 := by rw [sq, hsq]
      _ ≤ (S0 ^ 2 * (κ / d.m)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-- (25.10) [eq:G104] on one block: the differences of `Q` and of `K` are at most `S₀²L_bκ/u` when
the block of `C^b + C` is at most `L_b`. -/
private theorem blk_QK (hκ : 0 ≤ κ)
    (I J : Finset (Site l)) (Lb : ℝ) (hLb : 0 ≤ Lb)
    (hB : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
      wNorm 4 d.mass (projOn I *ᵥ ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w)) ≤
        Lb * wNorm (4 / 3) d.mass w) :
    OpNormLe (projOn I * (analyticQ (gB d Δ) d.β - analyticQ d.G d.β) * projOn J)
        (S0 ^ 2 * Lb * (κ / d.m)) ∧
      OpNormLe (projOn I * (kMat ⟨d.m, d.β, gB d Δ, d.ν⟩ - kMat d) * projOn J)
        (S0 ^ 2 * Lb * (κ / d.m)) := by
  set M := RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C with hM
  constructor
  · set N : Matrix (Site l) (Site l) ℂ := of fun a b => ((d.β : ℝ) : ℂ) * (gB d Δ a b + d.G a b)
    have hNC : (of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
        ((Real.sqrt (d.y b) : ℝ) : ℂ)) = M := by
      ext a b
      simp only [M, N, of_apply, Matrix.add_apply, RespData.C, RespData.y]
      ring
    refine transferSquares_op_of_pair _ _ (by positivity) fun u g => ?_
    rw [transferSquares_block_sum]
    have e : ∑ a, ∑ b, (analyticQ (gB d Δ) d.β - analyticQ d.G d.β) a b *
        ((projOn I *ᵥ u) a * (projOn J *ᵥ g) b) =
        ∑ x, ∑ z, (gB d Δ - d.G) x z * ((projOn I *ᵥ u) x * N x z * (projOn J *ᵥ g) z) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [analyticQ, N, Matrix.sub_apply, of_apply]
      ring
    rw [e]
    refine (blk_pairN hm hβ hy hGs hS0 hsrc hch hgB I J N Lb hLb
      (by rw [hNC]; exact hB) u g).trans (le_of_eq ?_)
    ring
  · set N : Matrix (Site l) (Site l) ℂ :=
      of fun a b => ((d.β : ℝ) : ℂ) * star (gB d Δ a b + d.G a b) with hN
    have hNC : ∀ w : Site l → ℂ, (of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
        ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w = star (M *ᵥ star w) := by
      intro w
      funext a
      simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star, N, M, of_apply,
        Matrix.add_apply, RespData.C, RespData.y]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Complex.star_def, map_mul, map_add, Complex.conj_ofReal]
      ring
    have hB' : ∀ w : Site l → ℂ, (∀ a ∉ J, w a = 0) →
        wNorm 4 d.mass (projOn I *ᵥ ((of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) * N a b *
          ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w)) ≤ Lb * wNorm (4 / 3) d.mass w := by
      intro w hw
      have h := hB (star w) (fun a ha => by simp [hw a ha])
      have e1 : wNorm 4 d.mass (projOn I *ᵥ ((of fun a b => ((Real.sqrt (d.y a) : ℝ) : ℂ) *
          N a b * ((Real.sqrt (d.y b) : ℝ) : ℂ)) *ᵥ w)) =
          wNorm 4 d.mass (projOn I *ᵥ (M *ᵥ star w)) := by
        refine transferSquares_wp_congr 4 d.mass _ _ fun a => ?_
        rw [hNC, transferSquares_proj_apply, transferSquares_proj_apply]
        split_ifs <;> simp
      have e2 : wNorm (4 / 3) d.mass (star w) = wNorm (4 / 3) d.mass w :=
        transferSquares_wp_congr _ d.mass _ _ fun a => by simp
      rw [e1, ← e2]
      exact h
    refine transferSquares_op_of_pair _ _ (by positivity) fun u g => ?_
    rw [transferSquares_block_sum]
    set P1 := ∑ x, ∑ z, (gB d Δ - d.G) x z * ((projOn I *ᵥ u) x * N x z * (projOn J *ᵥ g) z)
    set P2 := ∑ x, ∑ z, (gB d Δ - d.G) x z *
      ((projOn I *ᵥ star u) x * N x z * (projOn J *ᵥ star g) z)
    have e : ∑ a, ∑ b, (kMat ⟨d.m, d.β, gB d Δ, d.ν⟩ - kMat d) a b *
        ((projOn I *ᵥ u) a * (projOn J *ᵥ g) b) = (P1 + star P2) / 2 := by
      simp only [P1, P2, star_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [transferSquares_proj_apply, transferSquares_proj_apply, transferSquares_proj_apply,
        transferSquares_proj_apply]
      simp only [kMat, N, Matrix.sub_apply, of_apply, Pi.star_apply]
      have k1 : ((‖gB d Δ a b‖ : ℝ) : ℂ) ^ 2 = gB d Δ a b * star (gB d Δ a b) := by
        rw [Complex.star_def, Complex.mul_conj']
      have k2 : ((‖d.G a b‖ : ℝ) : ℂ) ^ 2 = d.G a b * star (d.G a b) := by
        rw [Complex.star_def, Complex.mul_conj']
      push_cast
      rw [k1, k2]
      split_ifs <;> simp only [Complex.star_def, map_mul, map_add, map_sub, Complex.conj_ofReal,
        Complex.conj_conj, map_zero] <;> ring
    rw [e]
    have h1 := blk_pairN hm hβ hy hGs hS0 hsrc hch hgB I J N Lb hLb hB' u g
    have h2 := blk_pairN hm hβ hy hGs hS0 hsrc hch hgB I J N Lb hLb hB' (star u) (star g)
    rw [transferSquares_l2_star, transferSquares_l2_star] at h2
    rw [norm_div, Complex.norm_ofNat]
    calc ‖P1 + star P2‖ / 2 ≤ (‖P1‖ + ‖P2‖) / 2 := by
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ ≤ (κ * (Lb * Real.sqrt (l2sq u) * Real.sqrt (l2sq g) * S0 ^ 2 / d.m) +
            κ * (Lb * Real.sqrt (l2sq u) * Real.sqrt (l2sq g) * S0 ^ 2 / d.m)) / 2 := by
          gcongr
      _ = _ := by ring

end Trace

/-! ### One anchor -/

/-- The terms of (25.10) [eq:G104] with a derivative of `Δ` are small: for `m = k + 10`,
`8^{m²}((1 + KJg₂)g₂)^{m+3}ε ≤ 1` with `g₂ = 2S_mg`, `g = e^{αt}`, `J = e^{6τt}` and
`ε = K²e^{−t/2}/u`. -/
private theorem blk_small {k : ℕ} {b τ α t K Sm ε : ℝ} (hex : TestExp k b τ α) (ht : 0 < t)
    (hS1 : 1 ≤ Sm) (hS : 2 * Sm ≤ α * t) (h3 : 3 * ((k : ℝ) + 10) ^ 2 ≤ α * t)
    (hK : 1 ≤ K) (hKe : K ≤ Real.exp (α * t)) (hε : 0 ≤ ε)
    (hεe : ε ≤ Real.exp (2 * (α * t) - t / 2)) :
    8 ^ ((k + 10) ^ 2) * ((1 + K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp (α * t))) *
      (2 * Sm * Real.exp (α * t))) ^ (k + 10 + 3) * ε ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hτ0 := hex.test.1
  have hτt : 0 < τ * t := mul_pos hτ0 ht
  obtain ⟨A, hA⟩ : ∃ A, A = α * t := ⟨_, rfl⟩
  rw [← hA] at hS h3 hKe hεe ⊢
  have h1 : 1 ≤ A := by linarith
  have hg2 : 2 * Sm * Real.exp A ≤ Real.exp (2 * A) := by
    rw [two_mul A, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (hS.trans (by linarith [Real.add_one_le_exp A]))
      (Real.exp_pos _).le
  have hg0 : 0 ≤ 2 * Sm * Real.exp A := by positivity
  have h2 : K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp A) ≤ Real.exp (3 * A + 6 * τ * t) := by
    calc _ ≤ Real.exp A * Real.exp (6 * τ * t) * Real.exp (2 * A) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h4 : 1 + K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp A) ≤
      Real.exp (4 * A + 6 * τ * t) := by
    have e1 : Real.exp (4 * A + 6 * τ * t) = Real.exp A * Real.exp (3 * A + 6 * τ * t) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : 1 ≤ Real.exp (3 * A + 6 * τ * t) := Real.one_le_exp (by nlinarith)
    have e3 : 2 ≤ Real.exp A := by linarith [Real.add_one_le_exp A, h1]
    rw [e1]
    nlinarith
  have hΛ : (1 + K * Real.exp (6 * τ * t) * (2 * Sm * Real.exp A)) * (2 * Sm * Real.exp A) ≤
      Real.exp (6 * A + 6 * τ * t) := by
    refine (mul_le_mul h4 hg2 hg0 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; ring_nf
  have h8 : (8 : ℝ) ^ ((k + 10) ^ 2) ≤ Real.exp A := by
    have e8 : (8 : ℝ) ≤ Real.exp 3 := by
      have h := Real.exp_one_gt_d9
      have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    refine (pow_le_pow_left₀ (by norm_num) e8 _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    push_cast
    linarith
  calc _ ≤ Real.exp A * Real.exp (6 * A + 6 * τ * t) ^ (k + 10 + 3) *
        Real.exp (2 * A - t / 2) := by gcongr
    _ = Real.exp (A + ((k : ℝ) + 13) * (6 * A + 6 * τ * t) + (2 * A - t / 2)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        push_cast
        ring_nf
    _ ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        have q1 : τ * ((k : ℝ) + 15) ≤ 1 / 1000 := by
          have := hex.test.2.trans (min_le_right _ _)
          rw [le_div_iff₀ (by positivity)] at this
          linarith
        have q2 : A ≤ τ * t / 100 := by
          have := mul_le_mul_of_nonneg_right hex.cap.2 ht.le
          rw [hA]
          linarith
        have q3 : τ * t * ((k : ℝ) + 15) ≤ t / 1000 := by
          have := mul_le_mul_of_nonneg_right q1 ht.le
          linarith
        have q4 : A * ((k : ℝ) + 13) ≤ τ * t / 100 * ((k : ℝ) + 15) :=
          mul_le_mul q2 (by linarith) (by linarith) (by positivity)
        nlinarith

/-- §25.6 through (25.10) [eq:G104] at one anchor: the columns (25.9) [eq:G103], the mixed blocks
of `C^b`, the three differences of (25.10) [eq:G104] with the charge `κ` in the place of the rank,
and the tests for the sum of all changes. The constant `C₀` is chosen after `C_pol` and before
`b, τ, α`; `C, s, m₀` are chosen before `b, τ, α` too. -/
theorem elapsed_patch {κm κp clo chi : ℝ} (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj Cgeo : ℕ → ℝ, (∀ j, 0 < Cj j ∧ 0 < Cgeo j) ∧
    ∀ {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}, FixedConst κm κp clo chi k S q Hn Cpol →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s → ∀ x : Site l,
        let db : RespData l := ⟨d.m, d.β, gB d (Δc (cg.cell x)), d.ν⟩
        (∀ j ≤ k + 10, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc (cg.cell x))) *ᵥ Pi.single x 1) a) ≤
          Cj j * (1 + S j) ^ (2 * j + 6) * Real.sqrt (gB d (Δc (cg.cell x)) x x).im) ∧
        (∀ I J, ∀ v : Site l → ℂ, (∀ a ∉ Probe.cellSet cg J, v a = 0) →
          wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (db.C *ᵥ v)) ≤
            Cgeo (k + 10) * (1 + An + Cj (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6)) /
              (1 + (Host.cellDist cg I J : ℝ)) ^ (k + 10) * wNorm (4 / 3) d.mass v) ∧
        LocLe cg (fun z => (Real.sqrt d.h : ℂ) * (gB d (Δc (cg.cell x)) z z - d.G z z))
          (C * (κ / d.m)) ∧
        GridNormLe cg ((k : ℝ) + 10) (analyticQ db.G d.β - analyticQ d.G d.β) (C * (κ / d.m)) ∧
        GridNormLe cg ((k : ℝ) + 10) (kMat db - kMat d) (C * (κ / d.m)) ∧
        FrozenTests d Δall τ t := by
  obtain ⟨Cj, hCj, hcol⟩ := patch_columns
  have hκm : 0 < κm := hκ.1
  have hκp : 0 < κp := lt_of_lt_of_le hκ.1 hκ.2
  refine ⟨Cj, fun j => (2 * (κm + κp + 1) / κm) ^ (4 * j) +
    ((32 * Real.pi * max 1 κp / κm) ^ j + (1 + 2 * (κp + 1) / κm) ^ j) * 8 ^ j *
      (2 ^ (j ^ 2 + j + 1) + 1) / Cj j, fun j => ⟨hCj j, by have := hCj j; positivity⟩, ?_⟩
  intro k S q Hn Cpol hF
  obtain ⟨C₁, hC₁, hT⟩ := frozen_tests hF
  obtain ⟨C₂, hC₂, hN⟩ := scatter_norm hF
  obtain ⟨C₃, hC₃, hcolA⟩ := hcol hF
  have hk := hF.order
  have hSmono := hF.sources_mono
  have hS1 := hF.sources_one
  have hSk := hS1 (k + 10)
  have hpol := hF.pol
  have hq : 0 ≤ 3 * ((k : ℝ) + 10) ^ 2 := by positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₃ + Cpol + 2 * S (k + 10) +
    3 * ((k : ℝ) + 10) ^ 2 := ⟨_, rfl⟩
  refine ⟨C₀, by linarith, fun An hAn => ?_⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = k + 10 := ⟨_, rfl⟩
  rw [← hmdef]
  set D := Cj m * (1 + S m) ^ (2 * m + 6) with hDdef
  set base := 2 * (κm + κp + 1) / κm with hbase
  set cm := (32 * Real.pi * max 1 κp / κm) ^ m + (1 + 2 * (κp + 1) / κm) ^ m with hcmdef
  set Cg := base ^ (4 * m) + cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m with hCg
  have hS0 : 1 ≤ S 0 := hS1 0
  have hD0 : 0 < D := by have := hCj m; have := hS1 m; positivity
  have hCg0 : 0 < Cg := by have := hCj m; positivity
  refine ⟨S 0 ^ 2 * (1 + 2 * Cg * (1 + An + D)), 1, 1, by positivity, one_pos, ?_⟩
  intro b τ α hex l _ H Δall E d cg Δc Sc t X κ hm hC hR hκ01 hsκ x db
  have hlu : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hm)
  have hCi : ∀ c, c ≤ C₀ → c * Real.log (Real.exp 1 * d.m) ≤ α * t := fun c h =>
    (mul_le_mul_of_nonneg_right h hlu).trans hC
  obtain ⟨hFall, hFT⟩ := hT An b τ α hex l H Δall E d cg Δc Sc t X κ hm (hCi _ (by linarith)) hR
  obtain ⟨hr, hβpos, hGe, hGy, hye⟩ := blk_data hR
  obtain ⟨ht, hC0, hK1, hKe, -, -⟩ :=
    blk_rows (C₀ := C₀) (Cpol := Cpol) hex hm hpol (by linarith) (by linarith) hC
  set I₀ := cg.cell x with hI₀
  have hcolx := hcolA An b τ α hex l H Δall E d cg Δc Sc t X κ hm (hCi _ (by linarith)) hR I₀
    (hFT I₀) x
  obtain ⟨n, W, DW, hP⟩ := hR.coeff I₀
  obtain ⟨hJ2, hform⟩ := hN An b τ α hex l H Δall E d cg Δc Sc t X κ hm (hCi _ (by linarith)) hR
    I₀ (hFT I₀) n W DW hP
  set Δ := Δc I₀ with hΔdef
  have hy : ∀ a, 0 < d.y a := hR.root.2.2
  have hmpos : 0 < d.m := hR.size_pos
  have hh : 0 < d.h := div_pos hβpos hmpos
  have hcm : ∀ a, 0 < d.mass a := blk_mass_pos hmpos hβpos hy
  have hGs : d.Gᵀ = d.G := by rw [hR.resolvent]; exact transferSquares_G_symm hr
  have hgB : gB d Δ = d.G - d.G * (toC W * scatJ d Δ W DW * (toC W)ᵀ) * d.G :=
    (blk_ids hr hβpos hR.root hR.resolvent hP.factors).2.2.2.2
  set E' := d.G * (toC W * scatJ d Δ W DW * (toC W)ᵀ) * d.G with hE'
  have hdC : d.C = Rmat d * d.G * Rmat d := blk_C d hβpos.le d.G
  have hdbC : RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ = d.C - Rmat d * E' * Rmat d := by
    rw [blk_C d hβpos.le, hgB, hdC, Matrix.mul_sub, Matrix.sub_mul]
  -- the derivatives of `Δ`
  have h1C : 1 ≤ α * t := by linarith
  have hαt : α * t ≤ t / 100 := by
    have h1 : α ≤ 1 / 100 := by
      have h2 : τ ≤ 1 / 200 / 200 := hex.test.2.trans ((min_le_left _ _).trans (by
        have := hex.reg.2
        linarith))
      linarith [hex.cap.2]
    nlinarith
  have hK0 : 0 ≤ d.m ^ Cpol := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = d.m ^ Cpol * Real.exp (-(t / 2)) / d.m := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ div_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) hmpos.le
  have hρe : ρ ≤ Real.exp (α * t - t / 2) := by
    rw [hρ]
    refine (div_le_self (mul_nonneg hK0 (Real.exp_pos _).le) hm).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hKe (Real.exp_pos _).le
  have hρ1 : ρ ≤ 1 := hρe.trans (by
    rw [← Real.exp_zero, Real.exp_le_exp]
    linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = d.m ^ Cpol * ρ := ⟨_, rfl⟩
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
      ∑ a, ∑ b, ‖derIter (chord (ellOf d) i) r Δ a b‖ ≤ ε := fun i r hr1 => by
    refine (change_der hK0 hmpos hR.width (hR.change I₀) i r hr1).trans ?_
    rw [hε, ← hρ]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ0 hρ1 (by omega)) hK0
  have hJn : ∀ v : Fin n → ℂ, ‖WithLp.toLp 2 (scatJ d Δ W DW *ᵥ v)‖ ≤
      Real.exp (6 * τ * t) * ‖WithLp.toLp 2 v‖ := fun v => by
    refine blk_nrm_le _ _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_
    rw [mul_pow, blk_nrm_sq v]
    exact hJ2 v
  have herr := blk_small (Sm := S (k + 10)) hex ht hSk (by linarith) (by linarith) hK1 hKe hε0
    hεe
  -- the two blocks of the mixed norm
  set Kc := 8 ^ m * (2 ^ (m ^ 2 + 1) * (2 * S m) ^ m * S m ^ 2 + 1) with hKc
  have hKc0 : 0 ≤ Kc := by have := hS1 m; positivity
  have hop : ∀ i : Fin 4, ∀ q ≤ m, ∀ y : Site l → ℂ,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) q E' * Rmat d) *ᵥ y) ≤
        Kc * wNorm (4 / 3) d.mass y := fun i q hq y => by
    subst hmdef
    refine (blk_opE hr hβpos hR.root hR.resolvent hP.factors hK0 hP.sources hR.sites hS1 hSmono
      (Real.exp_pos _) (Real.exp_le_one_iff.2 (by
        have := mul_pos hex.reg.1 ht
        linarith)) (Real.exp_pos _).le hJn hform (Real.one_le_exp (by linarith)) hGe
      (fun a => (hGy a).trans_le (hye a)) i hε0 hε1 (hΔε i) hcm hGs herr q hq y).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (transferSquares_wp_nonneg _ d.mass hcm y)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq) ?_
    positivity
  have hCW := hR.pre.2.2.2
  have hblock : ∀ I J (v : Site l → ℂ), (∀ a ∉ Probe.cellSet cg J, v a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v)) +
        wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) ≤
        Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
          wNorm (4 / 3) d.mass v := fun I J v hv => by
    have h1 := blk_cell_ref d cg hR.order_fst hR.order_snd hκ hh hR.grid hcm (4 * k) m (by omega) An
      hCW I J v hv
    have h2 := blk_cell_geo d cg hR.order_fst hR.order_snd hκ hh hR.grid hcm E' m Kc hKc0 hop
      I J v hv
    set g : ℝ := (Host.cellDist cg I J : ℝ)
    have hg : 0 < (1 + g) ^ m := by positivity
    have hnv := transferSquares_wp_nonneg (4 / 3) d.mass hcm v
    have hb1 : 1 ≤ base := by
      rw [hbase, le_div_iff₀ hκm]
      linarith
    have hA : base ^ (4 * k) * An ≤ base ^ (4 * m) * An :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) hAn.le
    have hB : cm * Kc ≤ cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * D := by
      have hc0 : 0 ≤ cm := by positivity
      have hQ : Kc ≤ 8 ^ m * ((2 ^ (m ^ 2 + m + 1) + 1) * (1 + S m) ^ (2 * m + 6)) :=
        mul_le_mul_of_nonneg_left (blk_const m (hS1 m)) (by positivity)
      have e : cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * D =
          cm * (8 ^ m * ((2 ^ (m ^ 2 + m + 1) + 1) * (1 + S m) ^ (2 * m + 6))) := by
        have key : ∀ a b c e P : ℝ, e ≠ 0 → a * b * c / e * (e * P) = a * (b * (c * P)) :=
          fun a b c e P he => by rw [div_mul_eq_mul_div, div_eq_iff he]; ring
        rw [hDdef]
        exact key _ _ _ _ _ (hCj m).ne'
      rw [e]
      exact mul_le_mul_of_nonneg_left hQ hc0
    have hsum : base ^ (4 * k) * An + cm * Kc ≤ Cg * (1 + An + D) := by
      have hb0 : 0 ≤ base ^ (4 * m) := by positivity
      have hX : 0 ≤ cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m := by
        have := hCj m; positivity
      have e : Cg * (1 + An + D) = base ^ (4 * m) * (1 + An + D) +
          cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * (1 + An + D) := by rw [hCg, add_mul]
      have h3 := mul_le_mul_of_nonneg_left (by linarith : An ≤ 1 + An + D) hb0
      have h4 := mul_le_mul_of_nonneg_left (by linarith : D ≤ 1 + An + D) hX
      rw [e]
      exact (add_le_add hA hB).trans (add_le_add h3 h4)
    calc _ ≤ base ^ (4 * k) * An / (1 + g) ^ m * wNorm (4 / 3) d.mass v +
          cm * Kc / (1 + g) ^ m * wNorm (4 / 3) d.mass v := add_le_add h1 h2
      _ = (base ^ (4 * k) * An + cm * Kc) / (1 + g) ^ m * wNorm (4 / 3) d.mass v := by
          rw [← add_mul, ← add_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum hg.le) hnv
  -- the charge and the sources
  have hch := hP.charge
  have hsrc : ∀ z : Fin n → ℂ, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (toC W *ᵥ z)) ≤
      S 0 * Real.sqrt (coeffSq d (Real.exp (-(b * t))) W z) := fun z => by
    have h := (hP.sources x 0 z 0).1 0 (Nat.zero_le _) d.G (Set.mem_insert _ _)
    rw [(blk_src_zero d (Real.exp (-(b * t))) W x z).1,
      (blk_src_zero d (Real.exp (-(b * t))) W x z).2, blk_der_zero] at h
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · exact h.1.ge
  have hρκ : 0 ≤ κ / d.m := by positivity
  set C := S 0 ^ 2 * (1 + 2 * Cg * (1 + An + D)) with hCdef
  have hBC : ∀ I J (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg J, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ
        ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w)) ≤
        2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
          wNorm (4 / 3) d.mass w := fun I J w hw => by
    have e : projOn (Probe.cellSet cg I) *ᵥ ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w) =
        (2 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ w)) +
          (-1 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ w)) := by
      rw [hdbC]
      simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
      funext a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (transferSquares_w4_add _ hcm _ _).trans ?_
    rw [transferSquares_w4_smul _ hcm, transferSquares_w4_smul _ hcm, norm_neg, norm_one,
      one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := hblock I J w hw
    have h0 := transferSquares_w4_nonneg d.mass hcm
      (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ w))
    have h0' := transferSquares_w4_nonneg d.mass hcm
      (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ w))
    have hq : 0 ≤ Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w := by
      have := transferSquares_wp_nonneg (4 / 3) d.mass hcm w
      positivity
    have e2 : 2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w = 2 * (Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w) := by
      have key : ∀ a b c n : ℝ, 2 * a * b / c * n = 2 * (a * b / c * n) := fun a b c n => by ring
      exact key _ _ _ _
    rw [e2]
    linarith
  have hgrid : ∀ (M : Matrix (Site l) (Site l) ℂ), (∀ I J, OpNormLe
      (projOn (Probe.cellSet cg I) * M * projOn (Probe.cellSet cg J))
      (S 0 ^ 2 * (2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m) * (κ / d.m))) →
      GridNormLe cg ((k : ℝ) + 10) M (C * (κ / d.m)) := fun M hM I J => by
    have hpow : (1 + (Host.cellDist cg I J : ℝ)) ^ ((k : ℝ) + 10) =
        (1 + (Host.cellDist cg I J : ℝ)) ^ m := by
      rw [← Real.rpow_natCast]
      congr 1
      rw [hmdef]
      push_cast
      ring
    rw [hpow]
    have hg : 0 < (1 + (Host.cellDist cg I J : ℝ)) ^ m := by positivity
    refine blk_op_mono (by positivity) ?_ (hM I J)
    have e : S 0 ^ 2 * (2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m) *
        (κ / d.m) = S 0 ^ 2 * (2 * Cg * (1 + An + D)) * (κ / d.m) /
          (1 + (Host.cellDist cg I J : ℝ)) ^ m := by
      have key : ∀ a b c e : ℝ, a * (b / e) * c = a * b * c / e := fun a b c e => by ring
      exact key _ _ _ _
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hρκ) hg.le
    rw [hCdef]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨fun j hj => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hcolx j (hmdef ▸ hj)),
    fun I J v hv => ?_, ?_, hgrid _ fun I J => ?_, hgrid _ fun I J => ?_, hFall⟩
  · have e : projOn (Probe.cellSet cg I) *ᵥ (RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ *ᵥ v) =
        projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v) +
          (-1 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) := by
      rw [hdbC, sub_mulVec, mulVec_sub, neg_one_smul, sub_eq_add_neg]
    change wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ
      (RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ *ᵥ v)) ≤ _
    rw [e]
    refine (transferSquares_w4_add _ hcm _ _).trans ?_
    rw [transferSquares_w4_smul _ hcm, norm_neg, norm_one, one_mul]
    exact hblock I J v hv
  · intro I
    refine (blk_loc hmpos hβpos hy hGs (by linarith) hsrc hch hgB cg I).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hρκ) 2)
    rw [hCdef]
    have : 0 ≤ 2 * Cg * (1 + An + D) := by positivity
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · exact (blk_QK hmpos hβpos hy hGs (by linarith) hsrc hch hgB hκ0 _ _ _
      (by positivity) (hBC I J)).1
  · exact (blk_QK hmpos hβpos hy hGs (by linarith) hsrc hch hgB hκ0 _ _ _
      (by positivity) (hBC I J)).2

end AndersonEdge
