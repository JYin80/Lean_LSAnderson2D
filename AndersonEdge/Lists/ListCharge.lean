module

public import Anderson2D.Source.Defs
public import Anderson2D.Source.PairOps

/-!
# The two charges of a list and the cuts (§19.2 [inw:13.2])
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The fourth charge `F = K∑_x c_xp_x²` of §19.2 [inw:13.2], `p_x = ‖(RGS)_x‖²/(Kc_x)`. -/
def listF (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) : ℝ := d.m * srcI d S

/-- The real matrix `Re(U*[p]U)`, `U = RGS`, of the second cut of §19.2 [inw:13.2]. -/
def listPhi (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) : Matrix (Fin kk) (Fin kk) ℝ :=
  of fun i j => ∑ x, srcPhi d S x * (star (srcU d S x i) * srcU d S x j).re

/-- A source `(S, P)` made from the columns of `S₀`: `S = S₀B` with a real `B`, `‖B‖² ≤ b`, and an
orthogonal projection `P` on the kept directions with `BP = B` (§19.2 [inw:13.2]). -/
def ListSrc (S₀ : Matrix (Site l) (Fin kk) ℝ) (b : ℝ) (q : Src l kk) : Prop :=
  IsOrthProj q.2 ∧ ∃ B : Matrix (Fin kk) (Fin kk) ℝ, q.1 = S₀ * B ∧ B * q.2 = B ∧
    ∀ v : Fin kk → ℝ, ∑ j, (B *ᵥ v) j ^ 2 ≤ b * ∑ j, v j ^ 2

/-- The two cuts of §19.2 [inw:13.2] at one state for `S` and the projection `P`: first the
eigendirections of the Gram outside `(1 − δ, 1 + δ)`, then the eigenspace `≥ 1` of `Re(U*[p]U)`. -/
def listDel (δ : ℝ) (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (P : Matrix (Fin kk) (Fin kk) ℝ) : Matrix (Fin kk) (Fin kk) ℝ := by
  classical
  exact
    let P₁ := srcDel (1 - δ) (1 + δ) (srcGram d (S * P)) P
    P₁ * cfc (fun t : ℝ => if t < 1 then (1 : ℝ) else 0) (listPhi d (S * P₁))

/-- The projections along the states `ds 0, ds 1, …` of a stage, with the cuts at every state and
`S` fixed. -/
def listRun (δ : ℝ) (ds : ℕ → RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (P : Matrix (Fin kk) (Fin kk) ℝ) : ℕ → Matrix (Fin kk) (Fin kk) ℝ
  | 0 => listDel δ (ds 0) S P
  | i + 1 => listDel δ (ds (i + 1)) S (listRun δ ds S P i)

/-! ### Real matrices and projections -/

/-- A symmetric matrix moves from one side of the dot product to the other. -/
private theorem listCharge_move {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : E.IsSymm)
    (u z : Fin kk → ℝ) : u ⬝ᵥ (E *ᵥ z) = (E *ᵥ u) ⬝ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hE.eq]

/-- The square norm of a vector as a dot product. -/
private theorem listCharge_sq (w : Fin kk → ℝ) : ∑ j, w j ^ 2 = w ⬝ᵥ w := by
  simp only [dotProduct, sq]

/-- A dot product of a vector with itself is nonnegative. -/
private theorem listCharge_self_nonneg (w : Fin kk → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (w j)

/-- The square norm splits along an orthogonal projection. -/
private theorem listCharge_split {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) :
    v ⬝ᵥ v = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) + ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) := by
  have h1 : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [← listCharge_move hP.1, mulVec_mulVec, hP.2]
  rw [sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1,
    dotProduct_comm (P *ᵥ v) v]
  ring

/-- An orthogonal projection does not increase the square norm. -/
private theorem listCharge_proj_le {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v := by
  have h := listCharge_split hP v
  have h' := listCharge_self_nonneg ((1 - P) *ᵥ v)
  linarith

/-- The complement of an orthogonal projection is an orthogonal projection. -/
private theorem listCharge_compl {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) :
    IsOrthProj (1 - P) := by
  refine ⟨isSymm_one.sub hP.1, ?_⟩
  rw [sub_mul, one_mul, mul_sub, mul_one, hP.2, sub_self, sub_zero]

/-- The rank of an idempotent matrix is its trace. -/
private theorem listCharge_rank {M : Matrix (Fin kk) (Fin kk) ℝ} (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' M)) (Matrix.toLin' M) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by
      rintro x ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h]⟩
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]

/-- The form of `Tᵀ diag(a) T`. -/
private theorem listCharge_form (T : Matrix (Site l) (Fin kk) ℝ) (a : Site l → ℝ)
    (v : Fin kk → ℝ) :
    v ⬝ᵥ ((Tᵀ * diagonal a * T) *ᵥ v) = ∑ x, a x * (T *ᵥ v) x ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The form of `TᵀT`. -/
private theorem listCharge_formT (T : Matrix (Site l) (Fin kk) ℝ) (v : Fin kk → ℝ) :
    v ⬝ᵥ ((Tᵀ * T) *ᵥ v) = ∑ x, (T *ᵥ v) x ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

/-- The trace of `E Tᵀ diag(a) T` for a projection `E`: the rows of `T` are projected. -/
private theorem listCharge_trace (T : Matrix (Site l) (Fin kk) ℝ) (a : Site l → ℝ)
    {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : IsOrthProj E) :
    (E * (Tᵀ * diagonal a * T)).trace = ∑ x, a x * ((E *ᵥ T x) ⬝ᵥ (E *ᵥ T x)) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (T * E * Tᵀ) x x = (E *ᵥ T x) ⬝ᵥ (E *ᵥ T x) := by
    have h2 : (T * E * Tᵀ) x x = T x ⬝ᵥ (E *ᵥ T x) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply]
      rfl
    rw [h2, ← listCharge_move hE.1, mulVec_mulVec, hE.2]
  rw [diag_apply, mul_diagonal, h1, mul_comm]

/-- If the form of `Φ` is at least the square norm on the range of the projection `E`, then
`Tr E Φ` is at least `rank E`. -/
private theorem listCharge_rank_le {E Φ : Matrix (Fin kk) (Fin kk) ℝ} (hE : IsOrthProj E)
    (h : ∀ v : Fin kk → ℝ, ∑ j, (E *ᵥ v) j ^ 2 ≤ (E *ᵥ v) ⬝ᵥ (Φ *ᵥ (E *ᵥ v))) :
    (E.rank : ℝ) ≤ (E * Φ).trace := by
  have h1 : (E * Φ * E).trace = (E * Φ).trace := by
    rw [trace_mul_cycle, hE.2]
  rw [listCharge_rank hE.2, ← h1]
  unfold Matrix.trace
  refine Finset.sum_le_sum fun j _ => ?_
  have hd : ∀ M : Matrix (Fin kk) (Fin kk) ℝ, M.diag j = Pi.single j 1 ⬝ᵥ (M *ᵥ Pi.single j 1) :=
    fun M => by rw [single_one_dotProduct, mulVec_single_one, col_apply, diag_apply]
  have h2 : E.diag j = (E *ᵥ Pi.single j 1) ⬝ᵥ (E *ᵥ Pi.single j 1) := by
    rw [← listCharge_move hE.1, mulVec_mulVec, hE.2, hd]
  have h3 : (E * Φ * E).diag j = (E *ᵥ Pi.single j 1) ⬝ᵥ (Φ *ᵥ (E *ᵥ Pi.single j 1)) := by
    rw [← listCharge_move hE.1, mulVec_mulVec, mulVec_mulVec, hd]
  rw [h2, h3, ← listCharge_sq]
  exact h _

/-- Compression by an orthogonal projection does not increase the square Hilbert–Schmidt norm. -/
private theorem listCharge_hs {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : IsOrthProj E)
    (M : Matrix (Fin kk) (Fin kk) ℝ) :
    ∑ i, ∑ j, (E * M * E) i j ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  have hr : ∀ N : Matrix (Fin kk) (Fin kk) ℝ, ∑ i, ∑ j, (N * E) i j ^ 2 ≤ ∑ i, ∑ j, N i j ^ 2 := by
    intro N
    refine Finset.sum_le_sum fun i _ => ?_
    have h : (fun j => (N * E) i j) = E *ᵥ N i := by
      funext j
      rw [Matrix.mul_apply, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by rw [hE.1.apply j k, mul_comm]
    have h' := listCharge_proj_le hE (N i)
    rw [← h, ← listCharge_sq, ← listCharge_sq] at h'
    exact h'
  have hl : ∑ i, ∑ j, (E * M) i j ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => M i j ^ 2)]
    refine Finset.sum_le_sum fun j _ => ?_
    have h : (fun i => (E * M) i j) = E *ᵥ fun i => M i j := by
      funext i
      rw [Matrix.mul_apply, mulVec, dotProduct]
    have h' := listCharge_proj_le hE fun i => M i j
    rw [← h, ← listCharge_sq, ← listCharge_sq] at h'
    exact h'
  exact (hr _).trans hl

/-! ### The source at a positive solution -/

/-- At a positive solution `G` is symmetric and `G*R²G = Im G`, from `C⁻¹ = L − i`. -/
private theorem listCharge_ward {d : RespData l} (hd : SrcRoot d) :
    d.Gᵀ = d.G ∧
      d.Gᴴ * (diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) *
          diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ))) * d.G =
        (d.G.map Complex.im).map Complex.ofReal := by
  obtain ⟨-, hβ, hy, -, hL, hC⟩ := hd
  set r : Site l → ℂ := fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) with hr
  have hr0 : ∀ x, r x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  set R : Matrix (Site l) (Site l) ℂ := diagonal r with hR
  have hRu : IsUnit R := by
    rw [hR, isUnit_diagonal, Pi.isUnit_iff]
    exact fun x => isUnit_iff_ne_zero.2 (hr0 x)
  have hRH : Rᴴ = R := by
    rw [hR, diagonal_conjTranspose]
    congr 1
    funext x
    simp [hr, Complex.conj_ofReal]
  have hCR : d.C = R * d.G * R := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [hR, mul_diagonal, diagonal_mul]
    simp only [hr, RespData.C, of_apply, Real.sqrt_mul hβ.le]
    push_cast
    linear_combination -(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  set A : Matrix (Site l) (Site l) ℂ :=
    (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) with hA
  have hdet : IsUnit d.C.det := by
    by_contra h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp [hA] at this
  have hAC : A * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hdet
  have hAT : Aᵀ = A := by
    rw [hA, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hAH : Aᴴ - A = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    have hs : realL d b a = realL d a b := hL.apply a b
    by_cases h : a = b
    · subst h
      simp [hA]
      ring
    · simp [hA, h, hs]
  have hsym : d.Cᵀ = d.C := by
    have h1 : d.Cᵀ * A = 1 := by
      rw [← transpose_one, ← hAC, transpose_mul, hAT]
    calc d.Cᵀ = d.Cᵀ * (A * d.C) := by rw [hAC, Matrix.mul_one]
      _ = d.C := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    have h1 : d.Cᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, hAC, conjTranspose_one]
    have h2 : d.Cᴴ * (Aᴴ - A) * d.C = d.C - d.Cᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, hAC,
        Matrix.mul_one]
    rw [← h2, hAH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hGs : d.Gᵀ = d.G := by
    ext a b
    have h1 := congrFun (congrFun hsym a) b
    rw [transpose_apply, hCR, hR, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul] at h1
    have h2 : (r a * r b) * d.G b a = (r a * r b) * d.G a b := by linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero (hr0 a) (hr0 b)) h2
  refine ⟨hGs, ?_⟩
  have hdiff : d.G - d.Gᴴ = (2 * Complex.I) • (d.Gᴴ * (R * R) * d.G) := by
    have h1 : R * (d.G - d.Gᴴ) * R = R * ((2 * Complex.I) • (d.Gᴴ * (R * R) * d.G)) * R := by
      have h2 := hskew
      rw [hCR, conjTranspose_mul, conjTranspose_mul, hRH] at h2
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc] at h2 ⊢
      exact h2
    exact hRu.mul_left_cancel (hRu.mul_right_cancel h1)
  ext a b
  have h := congrFun (congrFun hdiff a) b
  have hGab : d.G b a = d.G a b := congrFun (congrFun hGs a) b
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, hGab, Complex.star_def,
    Complex.sub_conj, smul_eq_mul] at h
  rw [map_apply, map_apply]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (h.symm.trans ?_)
  push_cast
  ring

/-- The Gram of `U = RGS` is `Sᵀ(Im G)S`. -/
private theorem listCharge_UU {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcU d S)ᴴ * srcU d S = (srcGram d S).map Complex.ofReal := by
  have hW := (listCharge_ward hd).2
  set R : Matrix (Site l) (Site l) ℂ :=
    diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) with hR
  have hRH : Rᴴ = R := by
    rw [hR, diagonal_conjTranspose]
    congr 1
    funext x
    simp [Complex.conj_ofReal]
  have hSH : (S.map Complex.ofReal)ᴴ = Sᵀ.map Complex.ofReal := by
    ext i x
    simp [Complex.conj_ofReal]
  have hU : srcU d S = R * d.G * S.map Complex.ofReal := rfl
  have hg : (srcGram d S).map Complex.ofReal =
      Sᵀ.map Complex.ofReal * (d.G.map Complex.im).map Complex.ofReal * S.map Complex.ofReal := by
    change (Sᵀ * d.G.map Complex.im * S).map Complex.ofRealHom = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [hg, ← hW, hU, conjTranspose_mul, conjTranspose_mul, hRH, hSH]
  simp only [Matrix.mul_assoc]

/-- The real and imaginary parts of `U*U = 𝒜`. -/
private theorem listCharge_parts {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) :
    srcGram d S = ((srcU d S).map Complex.re)ᵀ * (srcU d S).map Complex.re +
        ((srcU d S).map Complex.im)ᵀ * (srcU d S).map Complex.im ∧
      ((srcU d S).map Complex.re)ᵀ * (srcU d S).map Complex.im =
        ((srcU d S).map Complex.im)ᵀ * (srcU d S).map Complex.re := by
  have h := listCharge_UU hd S
  constructor
  · ext i j
    have h1 := congrArg Complex.re (congrFun (congrFun h i) j)
    rw [Matrix.mul_apply, Complex.re_sum, map_apply, Complex.ofReal_re] at h1
    rw [← h1, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_re]
  · ext i j
    have h1 := congrArg Complex.im (congrFun (congrFun h i) j)
    rw [Matrix.mul_apply, Complex.im_sum, map_apply, Complex.ofReal_im] at h1
    rw [Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_im, sub_eq_add_neg]

/-- The form of the Gram: the square norm of `Ua` for a real `a`. -/
private theorem listCharge_gram_form {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) (v : Fin kk → ℝ) :
    v ⬝ᵥ (srcGram d S *ᵥ v) =
      ∑ x, (((srcU d S).map Complex.re *ᵥ v) x ^ 2 +
        ((srcU d S).map Complex.im *ᵥ v) x ^ 2) := by
  rw [(listCharge_parts hd S).1, add_mulVec, dotProduct_add, listCharge_formT, listCharge_formT,
    Finset.sum_add_distrib]

/-- `Re(U*[p]U)` in real and imaginary parts. -/
private theorem listCharge_Phi_parts (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) :
    listPhi d S =
      ((srcU d S).map Complex.re)ᵀ * diagonal (srcPhi d S) * (srcU d S).map Complex.re +
        ((srcU d S).map Complex.im)ᵀ * diagonal (srcPhi d S) * (srcU d S).map Complex.im := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, listPhi,
    of_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_diagonal, Complex.mul_re]
  ring

/-- The form of `Re(U*[p]U)`. -/
private theorem listCharge_Phi_form (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (v : Fin kk → ℝ) :
    v ⬝ᵥ (listPhi d S *ᵥ v) =
      ∑ x, srcPhi d S x * (((srcU d S).map Complex.re *ᵥ v) x ^ 2 +
        ((srcU d S).map Complex.im *ᵥ v) x ^ 2) := by
  rw [listCharge_Phi_parts, add_mulVec, dotProduct_add, listCharge_form, listCharge_form,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `Re(U*[p]U)` is symmetric. -/
private theorem listCharge_Phi_symm (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) :
    (listPhi d S).IsSymm := by
  rw [listCharge_Phi_parts]
  refine IsSymm.add ?_ ?_ <;>
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]

/-- The real part of `U` after a restriction by a real matrix. -/
private theorem listCharge_re_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (M : Matrix (Fin kk) (Fin kk) ℝ) :
    (srcU d (S * M)).map Complex.re = (srcU d S).map Complex.re * M ∧
      (srcU d (S * M)).map Complex.im = (srcU d S).map Complex.im * M := by
  have hU : srcU d (S * M) = srcU d S * M.map Complex.ofReal := by
    have hm : (S * M).map Complex.ofReal = S.map Complex.ofReal * M.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [srcU, srcU, hm, Matrix.mul_assoc _ (S.map Complex.ofReal)]
  constructor <;>
  · ext x j
    rw [hU, map_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp [Complex.re_sum, Complex.im_sum]

omit [NeZero l] in
/-- A row of `TE` for a symmetric `E`. -/
private theorem listCharge_row_mul (T : Matrix (Site l) (Fin kk) ℝ)
    {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : E.IsSymm) (x : Site l) : (T * E) x = E *ᵥ T x := by
  funext j
  rw [Matrix.mul_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [hE.apply j k, mul_comm]

/-- The weight `βy²` is positive. -/
private theorem listCharge_w {d : RespData l} (hd : SrcRoot d) (x : Site l) : 0 < jumpW d x :=
  mul_pos hd.2.1 (pow_pos (hd.2.2.1 x) 2)

/-- `‖U_x‖²` in real and imaginary parts. -/
private theorem listCharge_norm_parts (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (x : Site l) :
    ∑ j, ‖srcU d S x j‖ ^ 2 =
      (srcU d S).map Complex.re x ⬝ᵥ (srcU d S).map Complex.re x +
        (srcU d S).map Complex.im x ⬝ᵥ (srcU d S).map Complex.im x := by
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, map_apply, map_apply]

/-- `‖U_x‖² = w_xp_x`. -/
private theorem listCharge_row {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) (x : Site l) :
    ∑ j, ‖srcU d S x j‖ ^ 2 = jumpW d x * srcPhi d S x := by
  rw [srcPhi, mul_div_cancel₀ _ (listCharge_w hd x).ne']

/-- `p ≥ 0`. -/
private theorem listCharge_p {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) (x : Site l) : 0 ≤ srcPhi d S x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (listCharge_w hd x).le

/-- `w_x` times `p_x` after a projection is the square norm of the projected row. -/
private theorem listCharge_row_proj {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : IsOrthProj E)
    (x : Site l) :
    jumpW d x * srcPhi d (S * E) x =
      (E *ᵥ (srcU d S).map Complex.re x) ⬝ᵥ (E *ᵥ (srcU d S).map Complex.re x) +
        (E *ᵥ (srcU d S).map Complex.im x) ⬝ᵥ (E *ᵥ (srcU d S).map Complex.im x) := by
  rw [← listCharge_row hd, listCharge_norm_parts, (listCharge_re_mul d S E).1,
    (listCharge_re_mul d S E).2, listCharge_row_mul _ hE.1, listCharge_row_mul _ hE.1]

/-- The row norms split along a projection: `p(SE) + p(S(1 − E)) = p(S)`. -/
private theorem listCharge_p_split {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : IsOrthProj E)
    (x : Site l) : srcPhi d (S * E) x + srcPhi d (S * (1 - E)) x = srcPhi d S x := by
  refine mul_left_cancel₀ (listCharge_w hd x).ne' ?_
  rw [mul_add, listCharge_row_proj hd S hE, listCharge_row_proj hd S (listCharge_compl hE),
    ← listCharge_row hd, listCharge_norm_parts,
    listCharge_split hE ((srcU d S).map Complex.re x),
    listCharge_split hE ((srcU d S).map Complex.im x)]
  ring

/-- A projection lowers every `p_x`. -/
private theorem listCharge_p_le {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : IsOrthProj E)
    (x : Site l) : srcPhi d (S * E) x ≤ srcPhi d S x := by
  have h := listCharge_p_split hd S hE x
  have h' := listCharge_p hd (S * (1 - E)) x
  linarith

/-- `F = ∑_x w_xp_x²` with `w = βy²`. -/
private theorem listCharge_F {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) : listF d S = ∑ x, jumpW d x * srcPhi d S x ^ 2 := by
  rw [listF, srcI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hm : d.m ≠ 0 := hd.1.ne'
  simp only [RespData.mass, RespData.h, jumpW]
  field_simp

/-- The Gram of a restricted source. -/
private theorem listCharge_gram_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (P : Matrix (Fin kk) (Fin kk) ℝ) : srcGram d (S * P) = Pᵀ * srcGram d S * P := by
  simp only [srcGram, transpose_mul, Matrix.mul_assoc]

/-! ### The charges -/

/-- (19.2) [eq:G11]: the restriction off the range of an orthogonal projection `E` lowers `F` by at
least `Tr E Re(U*[p]U)E`; for `E` in the eigenspace `≥ 1` this is at least `rank E`. -/
theorem listCharge_drop {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    {E : Matrix (Fin kk) (Fin kk) ℝ} (hE : IsOrthProj E) :
    (E * listPhi d S).trace ≤ listF d S - listF d (S * (1 - E)) ∧
      ((∀ v : Fin kk → ℝ, ∑ j, (E *ᵥ v) j ^ 2 ≤ (E *ᵥ v) ⬝ᵥ (listPhi d S *ᵥ (E *ᵥ v))) →
        (E.rank : ℝ) ≤ listF d S - listF d (S * (1 - E))) := by
  have h1 : (E * listPhi d S).trace ≤ listF d S - listF d (S * (1 - E)) := by
    have htr : (E * listPhi d S).trace =
        ∑ x, jumpW d x * (srcPhi d S x * srcPhi d (S * E) x) := by
      rw [listCharge_Phi_parts, mul_add, trace_add, listCharge_trace _ _ hE,
        listCharge_trace _ _ hE, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, listCharge_row_proj hd S hE, mul_add]
    rw [htr, listCharge_F hd, listCharge_F hd, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hs := listCharge_p_split hd S hE x
    have hq := listCharge_p hd (S * E) x
    have hr := listCharge_p hd (S * (1 - E)) x
    have hw := (listCharge_w hd x).le
    have e : srcPhi d (S * (1 - E)) x = srcPhi d S x - srcPhi d (S * E) x := by linarith
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hw
    have hqp : srcPhi d (S * E) x ≤ srcPhi d S x := by linarith
    rw [e]
    nlinarith [mul_nonneg hq (sub_nonneg.2 hqp)]
  exact ⟨h1, fun h => (listCharge_rank_le hE h).trans h1⟩

/-- Every restriction decreases both charges (§19.2 [inw:13.2]), by row contraction for `F` and by
Hilbert–Schmidt compression for `H`. -/
theorem listCharge_mono {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    {P E : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (hE : IsOrthProj E) (hPE : P * E = E) :
    0 ≤ listF d (S * E) ∧ listF d (S * E) ≤ listF d (S * P) ∧
      srcH d (S * E, E) ≤ srcH d (S * P, P) := by
  have hSE : S * P * E = S * E := by rw [Matrix.mul_assoc, hPE]
  have hEP : E * P = E := by
    have h := congrArg transpose hPE
    rwa [transpose_mul, hE.1.eq, hP.1.eq] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [listCharge_F hd]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (listCharge_w hd x).le (sq_nonneg _)
  · rw [listCharge_F hd, listCharge_F hd, ← hSE]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (listCharge_w hd x).le
    exact pow_le_pow_left₀ (listCharge_p hd _ x) (listCharge_p_le hd (S * P) hE x) 2
  · have h : srcGram d (S * E) - E = E * (srcGram d (S * P) - P) * E := by
      have h1 : E * srcGram d (S * P) * E = srcGram d (S * E) := by
        rw [listCharge_gram_mul, listCharge_gram_mul, hP.1.eq, hE.1.eq]
        simp only [← Matrix.mul_assoc]
        rw [hEP, Matrix.mul_assoc (E * srcGram d S), hPE]
      have h2 : E * P * E = E := by rw [hEP, hE.2]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    change ∑ i, ∑ j, (srcGram d (S * E) - E) i j ^ 2 ≤
      ∑ i, ∑ j, (srcGram d (S * P) - P) i j ^ 2
    rw [h]
    exact listCharge_hs hE _

/-! ### The two cuts -/

/-- The cut of the eigenspace `≥ 1` of a real symmetric `Φ` that lives on the range of a
projection `P₁`: the kept projection lies below `P₁`, the form of `Φ` on it is at most the square
norm, and on the removed directions it is at least the square norm. -/
private theorem listCharge_cut {Φ P₁ : Matrix (Fin kk) (Fin kk) ℝ} (hΦ : Φ.IsSymm)
    (hP₁ : IsOrthProj P₁) (h1 : P₁ * Φ = Φ) (ind : ℝ → ℝ) (hi1 : ∀ t, t < 1 → ind t = 1)
    (hi0 : ∀ t, ¬ t < 1 → ind t = 0) :
    let P' := P₁ * cfc ind Φ
    IsOrthProj P' ∧ P₁ * P' = P' ∧ IsOrthProj (P₁ - P') ∧
      (∀ v : Fin kk → ℝ, (P' *ᵥ v) ⬝ᵥ (Φ *ᵥ (P' *ᵥ v)) ≤ (P' *ᵥ v) ⬝ᵥ (P' *ᵥ v)) ∧
      ∀ v : Fin kk → ℝ, ((P₁ - P') *ᵥ v) ⬝ᵥ ((P₁ - P') *ᵥ v) ≤
        ((P₁ - P') *ᵥ v) ⬝ᵥ (Φ *ᵥ ((P₁ - P') *ᵥ v)) := by
  intro P'
  have hH : Φ.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hΦ.eq]
  have hsa : IsSelfAdjoint Φ := hH
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ Φ) := fun f =>
    (Matrix.finite_real_spectrum (A := Φ)).continuousOn f
  have hsymm : ∀ f : ℝ → ℝ, (cfc f Φ).IsSymm := fun f => by
    have h : (cfc f Φ)ᴴ = cfc f Φ := cfc_predicate f Φ
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hpos : ∀ g : ℝ → ℝ, (∀ t, 0 ≤ g t) → ∀ w : Fin kk → ℝ, 0 ≤ w ⬝ᵥ (cfc g Φ *ᵥ w) := by
    intro g hg w
    have e : cfc g Φ = cfc (fun t => Real.sqrt (g t)) Φ * cfc (fun t => Real.sqrt (g t)) Φ := by
      rw [← cfc_mul _ _ Φ (hc _) (hc _)]
      exact congrArg (fun f => cfc f Φ) (funext fun t => (Real.mul_self_sqrt (hg t)).symm)
    rw [e, ← mulVec_mulVec, listCharge_move (hsymm _)]
    exact listCharge_self_nonneg _
  set Q := cfc ind Φ with hQ
  have hQs : Q.IsSymm := hsymm ind
  have hQQ : Q * Q = Q := by
    rw [hQ, ← cfc_mul ind ind Φ (hc _) (hc _)]
    refine congrArg (fun f => cfc f Φ) (funext fun t => ?_)
    by_cases h : t < 1
    · rw [hi1 t h, mul_one]
    · rw [hi0 t h, mul_zero]
  have h2 : Φ * P₁ = Φ := by
    have h := congrArg transpose h1
    rwa [transpose_mul, hΦ.eq, hP₁.1.eq] at h
  have hQP : Q * P₁ = P₁ * Q := by
    have h : Commute Φ P₁ := by
      change Φ * P₁ = P₁ * Φ
      rw [h1, h2]
    exact (h.cfc_real ind).eq
  have hP' : P' = P₁ * Q := rfl
  have hQP' : Q * P' = P' := by
    rw [hP', ← Matrix.mul_assoc, hQP, Matrix.mul_assoc, hQQ]
  have h11 : P₁ * P' = P' := by rw [hP', ← Matrix.mul_assoc, hP₁.2]
  have hP'1 : P' * P₁ = P' := by
    rw [hP', Matrix.mul_assoc, hQP, ← Matrix.mul_assoc, hP₁.2]
  have hP's : P'.IsSymm := by
    rw [hP', IsSymm, transpose_mul, hQs.eq, hP₁.1.eq, hQP]
  have hP'i : P' * P' = P' := by
    conv_lhs => arg 1; rw [hP']
    rw [Matrix.mul_assoc, hQP', h11]
  have hEi : (P₁ - P') * (P₁ - P') = P₁ - P' := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP₁.2, h11, hP'1, hP'i, sub_self,
      sub_zero]
  refine ⟨⟨hP's, hP'i⟩, h11, ⟨hP₁.1.sub hP's, hEi⟩, fun v => ?_, fun v => ?_⟩
  · set u := P' *ᵥ v with hu
    have hQu : Q *ᵥ u = u := by rw [hu, mulVec_mulVec, hQP']
    have h := hpos (fun t => ind t * (1 - t)) (fun t => by
      by_cases ht : t < 1
      · rw [hi1 t ht, one_mul]; linarith
      · rw [hi0 t ht, zero_mul]) u
    have e : cfc (fun t => ind t * (1 - t)) Φ = Q * (1 - Φ) := by
      rw [cfc_mul ind (fun t => 1 - t) Φ (hc _) (hc _), cfc_sub (fun _ => 1) (fun t => t) Φ
        (hc _) (hc _), cfc_const_one ℝ Φ hsa, cfc_id' ℝ Φ hsa]
    rw [e, ← mulVec_mulVec, listCharge_move hQs, hQu, sub_mulVec, one_mulVec, dotProduct_sub] at h
    linarith
  · set u := (P₁ - P') *ᵥ v with hu
    have hQE : Q * (P₁ - P') = 0 := by
      rw [Matrix.mul_sub, hQP', hQP, ← hP', sub_self]
    have hQu : Q *ᵥ u = 0 := by rw [hu, mulVec_mulVec, hQE, zero_mulVec]
    have h := hpos (fun t => (1 - ind t) * (t - 1)) (fun t => by
      by_cases ht : t < 1
      · rw [hi1 t ht, sub_self, zero_mul]
      · rw [hi0 t ht, sub_zero, one_mul]; linarith [not_lt.1 ht]) u
    have e : cfc (fun t => (1 - ind t) * (t - 1)) Φ = (1 - Q) * (Φ - 1) := by
      rw [cfc_mul (fun t => 1 - ind t) (fun t => t - 1) Φ (hc _) (hc _),
        cfc_sub (fun _ => 1) ind Φ (hc _) (hc _), cfc_sub (fun t => t) (fun _ => 1) Φ
        (hc _) (hc _), cfc_const_one ℝ Φ hsa, cfc_id' ℝ Φ hsa]
    rw [e, ← mulVec_mulVec, listCharge_move (isSymm_one.sub hQs), sub_mulVec 1 Q, one_mulVec, hQu,
      sub_zero, sub_mulVec, one_mulVec, dotProduct_sub] at h
    linarith

/-- `listDel` as the product of the Gram cut and the indicator of `(−∞, 1)` at `Re(U*[p]U)`. -/
private theorem listCharge_unfold (δ : ℝ) (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (P : Matrix (Fin kk) (Fin kk) ℝ) :
    ∃ ind : ℝ → ℝ, (∀ t, t < 1 → ind t = 1) ∧ (∀ t, ¬ t < 1 → ind t = 0) ∧
      listDel δ d S P = srcDel (1 - δ) (1 + δ) (srcGram d (S * P)) P *
        cfc ind (listPhi d (S * srcDel (1 - δ) (1 + δ) (srcGram d (S * P)) P)) := by
  classical
  exact ⟨fun t => if t < 1 then 1 else 0, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h, rfl⟩

/-- The two cuts of §19.2 [inw:13.2] at one state: afterwards the Gram is within `δ` of the identity
and `Re(U*[p]U) ≤ 1` on the kept range; neither charge increases, and the lost directions are paid
by `δ²` each from `H` and by one each from `F`. -/
theorem listCharge_del {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let P' := listDel δ d S P
    IsOrthProj P' ∧ P * P' = P' ∧
      (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d (S * P') - P') *ᵥ v)| ≤ δ * ∑ j, (P' *ᵥ v) j ^ 2) ∧
      (∀ v : Fin kk → ℝ, v ⬝ᵥ (listPhi d (S * P') *ᵥ v) ≤ ∑ j, (P' *ᵥ v) j ^ 2) ∧
      listF d (S * P') ≤ listF d (S * P) ∧ srcH d (S * P', P') ≤ srcH d (S * P, P) ∧
      (P.rank : ℝ) - P'.rank ≤ (srcH d (S * P, P) - srcH d (S * P', P')) / δ ^ 2 +
        (listF d (S * P) - listF d (S * P')) := by
  intro P'
  have hA : (srcGram d (S * P)).IsSymm := by
    rw [(listCharge_parts hd (S * P)).1]
    refine IsSymm.add ?_ ?_ <;>
    · rw [IsSymm, transpose_mul, transpose_transpose]
  have hPA : P * srcGram d (S * P) = srcGram d (S * P) := by
    rw [listCharge_gram_mul, hP.1.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.2]
  obtain ⟨ind, hi1, hi0, hdel⟩ := listCharge_unfold δ d S P
  obtain ⟨hP₁, hPP₁, -, hwin, hprice⟩ := srcDel_spec hA hP hPA (show 1 - δ < 1 by linarith)
    (show 1 < 1 + δ by linarith)
  have hprice := hprice δ hδ.le le_rfl le_rfl
  generalize hP₁def : srcDel (1 - δ) (1 + δ) (srcGram d (S * P)) P = P₁
    at hdel hP₁ hPP₁ hwin hprice
  have hSP₁ : S * P * P₁ = S * P₁ := by rw [Matrix.mul_assoc, hPP₁]
  have hgr₁ : srcGram d (S * P₁) = P₁ * srcGram d (S * P) * P₁ := by
    rw [← hSP₁, listCharge_gram_mul, hP₁.1.eq]
  have hΦs := listCharge_Phi_symm d (S * P₁)
  have hPΦ : P₁ * listPhi d (S * P₁) = listPhi d (S * P₁) := by
    have h : listPhi d (S * P₁) =
        P₁ * (((srcU d (S * P₁)).map Complex.re)ᵀ * diagonal (srcPhi d (S * P₁)) *
            (srcU d (S * P₁)).map Complex.re +
          ((srcU d (S * P₁)).map Complex.im)ᵀ * diagonal (srcPhi d (S * P₁)) *
            (srcU d (S * P₁)).map Complex.im) := by
      have hid : S * P₁ * P₁ = S * P₁ := by rw [Matrix.mul_assoc, hP₁.2]
      have hre : (srcU d (S * P₁)).map Complex.re * P₁ = (srcU d (S * P₁)).map Complex.re := by
        rw [← (listCharge_re_mul d (S * P₁) P₁).1, hid]
      have him : (srcU d (S * P₁)).map Complex.im * P₁ = (srcU d (S * P₁)).map Complex.im := by
        rw [← (listCharge_re_mul d (S * P₁) P₁).2, hid]
      have hre' : P₁ * ((srcU d (S * P₁)).map Complex.re)ᵀ =
          ((srcU d (S * P₁)).map Complex.re)ᵀ := by
        have h := congrArg transpose hre
        rwa [transpose_mul, hP₁.1.eq] at h
      have him' : P₁ * ((srcU d (S * P₁)).map Complex.im)ᵀ =
          ((srcU d (S * P₁)).map Complex.im)ᵀ := by
        have h := congrArg transpose him
        rwa [transpose_mul, hP₁.1.eq] at h
      rw [Matrix.mul_add, ← Matrix.mul_assoc P₁, ← Matrix.mul_assoc P₁, ← Matrix.mul_assoc P₁,
        ← Matrix.mul_assoc P₁, hre', him', ← listCharge_Phi_parts]
    conv_lhs => arg 2; rw [h]
    rw [← Matrix.mul_assoc, hP₁.2, ← h]
  obtain ⟨hP', h1P', hEproj, hΦle, hΦge⟩ :=
    listCharge_cut hΦs hP₁ hPΦ ind hi1 hi0
  have hP'def : P' = P₁ * cfc ind (listPhi d (S * P₁)) := hdel
  rw [← hP'def] at hP' h1P' hEproj hΦle hΦge
  have hPP' : P * P' = P' := by
    conv_lhs => arg 2; rw [← h1P']
    rw [← Matrix.mul_assoc, hPP₁, h1P']
  have hSP' : S * P₁ * P' = S * P' := by rw [Matrix.mul_assoc, h1P']
  have hm := listCharge_mono hd S hP hP' hPP'
  have hm₁ := listCharge_mono hd S hP hP₁ hPP₁
  have hm₂ := listCharge_mono hd S hP₁ hP' h1P'
  refine ⟨hP', hPP', fun v => ?_, fun v => ?_, hm.2.1, hm.2.2, ?_⟩
  · have hgr : srcGram d (S * P') = P' * srcGram d (S * P₁) * P' := by
      rw [← hSP', listCharge_gram_mul, hP'.1.eq]
    set u := P' *ᵥ v with hu
    have hPu : P₁ *ᵥ u = u := by rw [hu, mulVec_mulVec, h1P']
    have h1 : v ⬝ᵥ (srcGram d (S * P') *ᵥ v) = u ⬝ᵥ (srcGram d (S * P₁) *ᵥ u) := by
      rw [hgr, ← mulVec_mulVec, ← mulVec_mulVec, listCharge_move hP'.1]
    have h2 : v ⬝ᵥ (P' *ᵥ v) = u ⬝ᵥ u := by
      rw [hu, ← listCharge_move hP'.1, mulVec_mulVec, hP'.2]
    have h3 := hwin u
    rw [← hgr₁, hPu] at h3
    rw [sub_mulVec, dotProduct_sub, h1, h2, listCharge_sq, abs_le]
    rw [listCharge_sq] at h3
    constructor <;> linarith [h3.1, h3.2]
  · rw [listCharge_sq]
    refine le_trans ?_ (hΦle v)
    rw [← hSP', listCharge_Phi_form, listCharge_Phi_form,
      (listCharge_re_mul d (S * P₁) P').1, (listCharge_re_mul d (S * P₁) P').2]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact mul_le_mul_of_nonneg_right (listCharge_p_le hd (S * P₁) hP' x)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · have hrank : ((P₁ - P').rank : ℝ) = P₁.rank - P'.rank := by
      rw [listCharge_rank hEproj.2, listCharge_rank hP₁.2, listCharge_rank hP'.2, trace_sub]
    have hcompl : S * P₁ * (1 - (P₁ - P')) = S * P' := by
      have h : P₁ * (1 - (P₁ - P')) = P' := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, hP₁.2, h1P']
        abel
      rw [Matrix.mul_assoc, h]
    have h2 := (listCharge_drop hd (S * P₁) hEproj).2 fun v => by
      rw [listCharge_sq]; exact hΦge v
    rw [hcompl, hrank] at h2
    have hH₁ : srcH d (S * P₁, P₁) =
        ∑ i, ∑ j, (P₁ * srcGram d (S * P) * P₁ - P₁) i j ^ 2 := by
      rw [← hgr₁]; rfl
    have hH : srcH d (S * P, P) = ∑ i, ∑ j, (srcGram d (S * P) - P) i j ^ 2 := rfl
    rw [← hH₁, ← hH] at hprice
    have h3 : (P.rank : ℝ) - P₁.rank ≤
        (srcH d (S * P, P) - srcH d (S * P', P')) / δ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hδ 2)]
      have h4 := hm₂.2.2
      nlinarith
    have h5 := hm₁.2.1
    linarith

/-- The bounds between the cuts (§19.2 [inw:13.2]): `‖U‖² ≤ 2`, `‖[p]^{1/2}U‖² ≤ 2` on complex
vectors and `∑_x c_xp_x ≤ 2k/K`. -/
theorem listCharge_clip {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (hS : S * P = S)
    (hA : ∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d S - P) *ᵥ v)| ≤ ∑ j, (P *ᵥ v) j ^ 2)
    (hΦ : ∀ v : Fin kk → ℝ, v ⬝ᵥ (listPhi d S *ᵥ v) ≤ ∑ j, (P *ᵥ v) j ^ 2) :
    (∀ v : Fin kk → ℂ, ∑ x, ‖(srcU d S *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ j, ‖v j‖ ^ 2) ∧
      (∀ v : Fin kk → ℂ, ∑ x, srcPhi d S x * ‖(srcU d S *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ j, ‖v j‖ ^ 2) ∧
      ∑ x, d.mass x * srcPhi d S x ≤ 2 * kk / d.m := by
  set Ur := (srcU d S).map Complex.re with hUr
  set Ui := (srcU d S).map Complex.im with hUi
  have hPa : ∀ a : Fin kk → ℝ, ∑ j, (P *ᵥ a) j ^ 2 ≤ a ⬝ᵥ a := fun a => by
    rw [listCharge_sq]; exact listCharge_proj_le hP a
  have hgram : ∀ a : Fin kk → ℝ, a ⬝ᵥ (srcGram d S *ᵥ a) ≤ 2 * a ⬝ᵥ a := fun a => by
    have h1 := (le_abs_self _).trans (hA a)
    have h2 : a ⬝ᵥ (P *ᵥ a) = (P *ᵥ a) ⬝ᵥ (P *ᵥ a) := by
      rw [← listCharge_move hP.1, mulVec_mulVec, hP.2]
    rw [sub_mulVec, dotProduct_sub, h2, ← listCharge_sq] at h1
    linarith [hPa a]
  have hre : ∀ (v : Fin kk → ℂ) x, ((srcU d S *ᵥ v) x).re =
      (Ur *ᵥ fun j => (v j).re) x - (Ui *ᵥ fun j => (v j).im) x := fun v x => by
    simp only [mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib, hUr,
      hUi, map_apply]
  have him : ∀ (v : Fin kk → ℂ) x, ((srcU d S *ᵥ v) x).im =
      (Ur *ᵥ fun j => (v j).im) x + (Ui *ᵥ fun j => (v j).re) x := fun v x => by
    simp only [mulVec, dotProduct, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib, hUr,
      hUi, map_apply]
  have hz : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hv : ∀ v : Fin kk → ℂ, ∑ j, ‖v j‖ ^ 2 =
      (fun j => (v j).re) ⬝ᵥ (fun j => (v j).re) +
        (fun j => (v j).im) ⬝ᵥ (fun j => (v j).im) := fun v => by
    rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hz, sq, sq]
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · set a := fun j => (v j).re
    set b := fun j => (v j).im
    have hcross : ∑ x, (Ur *ᵥ a) x * (Ui *ᵥ b) x = ∑ x, (Ui *ᵥ a) x * (Ur *ᵥ b) x := by
      have h : ∀ A B : Matrix (Site l) (Fin kk) ℝ,
          ∑ x, (A *ᵥ a) x * (B *ᵥ b) x = a ⬝ᵥ ((Aᵀ * B) *ᵥ b) := fun A B => by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
      rw [h, h, (listCharge_parts hd S).2]
    have e : ∑ x, ‖(srcU d S *ᵥ v) x‖ ^ 2 =
        a ⬝ᵥ (srcGram d S *ᵥ a) + b ⬝ᵥ (srcGram d S *ᵥ b) := by
      have h1 : ∀ x, ‖(srcU d S *ᵥ v) x‖ ^ 2 =
          (((Ur *ᵥ a) x ^ 2 + (Ui *ᵥ a) x ^ 2) + ((Ur *ᵥ b) x ^ 2 + (Ui *ᵥ b) x ^ 2)) -
            (2 * ((Ur *ᵥ a) x * (Ui *ᵥ b) x) - 2 * ((Ui *ᵥ a) x * (Ur *ᵥ b) x)) := fun x => by
        rw [hz, hre, him]
        ring
      rw [listCharge_gram_form hd, listCharge_gram_form hd, Finset.sum_congr rfl fun x _ => h1 x,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hcross, sub_self, sub_zero]
    rw [e, hv]
    change _ ≤ 2 * (a ⬝ᵥ a + b ⬝ᵥ b)
    linarith [hgram a, hgram b]
  · set a := fun j => (v j).re
    set b := fun j => (v j).im
    have hside : ∀ c : Fin kk → ℝ,
        ∑ x, srcPhi d S x * ((Ur *ᵥ c) x ^ 2 + (Ui *ᵥ c) x ^ 2) ≤ c ⬝ᵥ c := fun c => by
      rw [hUr, hUi, ← listCharge_Phi_form]
      exact (hΦ c).trans (hPa c)
    have hx : ∀ x, srcPhi d S x * ‖(srcU d S *ᵥ v) x‖ ^ 2 ≤
        2 * (srcPhi d S x * ((Ur *ᵥ a) x ^ 2 + (Ui *ᵥ a) x ^ 2)) +
          2 * (srcPhi d S x * ((Ur *ᵥ b) x ^ 2 + (Ui *ᵥ b) x ^ 2)) := fun x => by
      rw [← mul_add, ← mul_add, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (listCharge_p hd S x)
      rw [hz, hre, him]
      nlinarith [sq_nonneg ((Ur *ᵥ a) x + (Ui *ᵥ b) x), sq_nonneg ((Ur *ᵥ b) x - (Ui *ᵥ a) x)]
    refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv]
    change _ ≤ 2 * (a ⬝ᵥ a + b ⬝ᵥ b)
    linarith [hside a, hside b]
  · have hm : 0 < d.m := hd.1
    have h1 : ∑ x, d.mass x * srcPhi d S x = (srcGram d S).trace / d.m := by
      have h2 : (srcGram d S).trace = ∑ x, jumpW d x * srcPhi d S x := by
        rw [(listCharge_parts hd S).1, trace_add]
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
        rw [Finset.sum_comm, Finset.sum_comm (f := fun i x => (srcU d S).map Complex.im x i *
          (srcU d S).map Complex.im x i), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← listCharge_row hd, listCharge_norm_parts, dotProduct, dotProduct]
      rw [h2, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [RespData.mass, RespData.h, jumpW]
      ring
    have h3 : (srcGram d S).trace ≤ 2 * kk := by
      have h4 : ∀ j, (srcGram d S).diag j ≤ 2 := fun j => by
        have h5 := hgram (Pi.single j 1)
        rwa [single_one_dotProduct, single_one_dotProduct, mulVec_single_one, col_apply,
          Pi.single_eq_same, mul_one] at h5
      unfold Matrix.trace
      refine (Finset.sum_le_sum fun j _ => h4 j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rw [h1]
    exact div_le_div_of_nonneg_right h3 hm.le

end AndersonEdge
