module

public import AndersonEdge.Returns.Scatter

/-!
# The coefficients of a late component (§§42.1, 42.2)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ}

/-! ### Euclidean norms and real matrices -/

private theorem late_nrm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

private theorem late_cs {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h

private theorem late_dot_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  rw [late_nrm_sq]
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem late_adj_dot {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ)
    (u : α → ℂ) (v : β → ℂ) : star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

private theorem late_toC_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem late_toC_conj {α β : Type*} (A : Matrix α β ℝ) : (toC A)ᴴ = (toC A)ᵀ := by
  ext a b
  simp [toC]

private theorem late_toC_symm {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    (toC D)ᵀ = toC D := by
  rw [toC, ← transpose_map, hD.eq]

private theorem late_toC_one_sub (P : Matrix (Fin n) (Fin n) ℝ) : toC (1 - P) = 1 - toC P := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [toC]
  · simp [toC, h]

private theorem late_toC_star {α β : Type*} [Fintype β] (A : Matrix α β ℝ) (z : β → ℂ) :
    star (toC A *ᵥ z) = toC A *ᵥ star z := by
  funext a
  simp [toC, mulVec, dotProduct]

/-- A real symmetric idempotent is a contraction. -/
private theorem late_proj_le {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (hPP : P * P = P)
    (z : Fin n → ℂ) : ‖WithLp.toLp 2 (toC P *ᵥ z)‖ ≤ ‖WithLp.toLp 2 z‖ := by
  have hH : (toC P)ᴴ = toC P := by rw [late_toC_conj, late_toC_symm hP]
  have hI : toC P * toC P = toC P := by rw [← late_toC_mul, hPP]
  have e : star (toC P *ᵥ z) ⬝ᵥ (toC P *ᵥ z) = star (toC P *ᵥ z) ⬝ᵥ z := by
    rw [late_adj_dot, hH, mulVec_mulVec, hI]
  have h := late_cs (toC P *ᵥ z) z
  rw [← e, late_dot_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at h
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 (toC P *ᵥ z))) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left h h0

/-! ### The Ward identity and the symmetry of `G` -/

section Resolvent

variable {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}

private theorem late_imform {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (((1 / (2 * Complex.I)) • (M - Mᴴ)) *ᵥ v) =
      (((star v ⬝ᵥ (M *ᵥ v)).im : ℝ) : ℂ) := by
  have h : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [late_adj_dot, conjTranspose_conjTranspose, star_dotProduct]
  rw [smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, h, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  push_cast
  field_simp

private theorem late_imG (hH : H.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (1 / (2 * Complex.I)) • (d.G - d.Gᴴ) = (Rmat d * d.G)ᴴ * (Rmat d * d.G) := by
  have h1 : fieldPencil H E d.β d.ν * d.G = 1 := by
    rw [hG]
    exact mul_nonsing_inv _ hroot.1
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
    refine congrArg diagonal (funext fun a => ?_)
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ.le (hy a).le)]
  have h2 : (1 / (2 * Complex.I)) * (2 * Complex.I) = 1 := by
    have : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp
  rw [key, hadj, Matrix.mul_smul, Matrix.smul_mul, smul_smul, h2, one_smul, conjTranspose_mul,
    ← hR]
  simp only [Matrix.mul_assoc]

/-- The Ward identity `Im⟨ξ, Gξ⟩ = ‖RGξ‖²`. -/
private theorem late_ward (hH : H.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (ξ : Site l → ℂ) :
    (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ ξ)‖ ^ 2 := by
  have h := late_imform d.G ξ
  rw [late_imG hH hβ hroot hG, ← mulVec_mulVec, late_adj_dot, conjTranspose_conjTranspose,
    late_dot_self] at h
  exact_mod_cast h.symm

private theorem late_G_symm (hH : RealSym H) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    d.Gᵀ = d.G := by
  have hHt : Hᵀ = H := by
    ext a b
    have h1 : star (H a b) = H b a := hH.1.apply b a
    rw [transpose_apply, ← h1, Complex.star_def, Complex.conj_eq_iff_im.2 (hH.2 a b)]
  have hP : (fieldPencil H E d.β d.ν)ᵀ = fieldPencil H E d.β d.ν := by
    unfold fieldPencil
    rw [transpose_sub, transpose_sub, transpose_smul, transpose_smul, transpose_one,
      diagonal_transpose, hHt]
  rw [hG, transpose_nonsing_inv, hP]

end Resolvent

private theorem late_der_apply (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    rw [derIter, Function.iterate_succ_apply']
    change der w (derIter w j A) a b = _
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- `(∂^jG)ᵗ = (−1)^j ∂^jG` for a symmetric `G`, as an identity of pairings. -/
private theorem late_swap {G : Matrix (Site l) (Site l) ℂ} (hG : Gᵀ = G) (w : Site l → ℝ) (j : ℕ)
    (u v : Site l → ℂ) :
    u ⬝ᵥ (derIter w j G *ᵥ v) = (-1 : ℂ) ^ j * (v ⬝ᵥ (derIter w j G *ᵥ u)) := by
  have ht : (derIter w j G)ᵀ = (-1 : ℂ) ^ j • derIter w j G := by
    ext a b
    have e : G b a = G a b := by
      have h := congrFun (congrFun hG a) b
      rwa [transpose_apply] at h
    have e' : ((w b - w a : ℝ) : ℂ) = -1 * ((w a - w b : ℝ) : ℂ) := by
      push_cast
      ring
    rw [transpose_apply, Matrix.smul_apply, smul_eq_mul, late_der_apply, late_der_apply, e, e',
      mul_pow, mul_assoc]
  rw [dotProduct_mulVec, ← mulVec_transpose, ht, smul_mulVec, smul_dotProduct, smul_eq_mul,
    dotProduct_comm]

/-! ### The norm `‖·‖₂ + ‖·‖_{4,c}` -/

/-- Minkowski's inequality for `‖·‖_{4,c}` with weights `c ≥ 0`. -/
private theorem late_w4_add_nonneg (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  have hdef : ∀ v : Site l → ℂ,
      wNorm 4 c v = (∑ a, (c a ^ (-(1 / 4 : ℝ)) * ‖v a‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := fun v => by
    unfold wNorm
    refine congrArg (· ^ (1 / 4 : ℝ)) (Finset.sum_congr rfl fun a _ => ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a) _) (norm_nonneg _), ← Real.rpow_mul (hc a)]
    norm_num
  rw [hdef, hdef, hdef]
  have hk : ∀ a, 0 ≤ c a ^ (-(1 / 4 : ℝ)) := fun a => Real.rpow_nonneg (hc a) _
  have hM := Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := fun a => c a ^ (-(1 / 4 : ℝ)) * ‖u a‖) (g := fun a => c a ^ (-(1 / 4 : ℝ)) * ‖v a‖)
    (p := 4) (by norm_num) (fun a _ => mul_nonneg (hk a) (norm_nonneg _))
    (fun a _ => mul_nonneg (hk a) (norm_nonneg _))
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg
    (mul_nonneg (hk a) (norm_nonneg _)) _) (Finset.sum_le_sum fun a _ => Real.rpow_le_rpow
      (mul_nonneg (hk a) (norm_nonneg _)) ?_ (by norm_num)) (by norm_num)) hM
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hk a)

private theorem late_w4_nonneg_of (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) (v : Site l → ℂ) :
    0 ≤ wNorm 4 c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- For weights `c ≤ 0` the real power gives `‖·‖_{4,c} = cos(π/4) ‖·‖_{4,−c}`. -/
private theorem late_w4_neg (c : Site l → ℝ) (hc : ∀ a, c a ≤ 0) (v : Site l → ℂ) :
    wNorm 4 c v = Real.cos (1 / 4 * Real.pi) * wNorm 4 (fun a => -c a) v := by
  have e : (1 - 4 / 2 : ℝ) = -1 := by norm_num
  have hS : (∑ a, c a ^ (1 - 4 / 2 : ℝ) * ‖v a‖ ^ (4 : ℝ)) =
      -∑ a, (-c a) ^ (1 - 4 / 2 : ℝ) * ‖v a‖ ^ (4 : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [e, Real.rpow_neg_one, Real.rpow_neg_one, inv_neg]
    ring
  have h0 : 0 ≤ ∑ a, (-c a) ^ (1 - 4 / 2 : ℝ) * ‖v a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (by linarith [hc a]) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [hS]
  set S := ∑ a, (-c a) ^ (1 - 4 / 2 : ℝ) * ‖v a‖ ^ (4 : ℝ)
  rcases h0.eq_or_lt with h | h
  · rw [← h, neg_zero, Real.zero_rpow (by norm_num), mul_zero]
  · rw [Real.rpow_def_of_neg (neg_lt_zero.2 h), Real.log_neg_eq_log, Real.rpow_def_of_pos h,
      mul_comm]

/-- The norm `‖·‖_{4,c}` of the masses is nonnegative and subadditive for every sign of `u`. -/
private theorem late_w4_mass (d : RespData l) (u v : Site l → ℂ) :
    0 ≤ wNorm 4 d.mass u ∧
      wNorm 4 d.mass (u + v) ≤ wNorm 4 d.mass u + wNorm 4 d.mass v := by
  rcases le_total 0 d.h with h | h
  · have hc : ∀ a, 0 ≤ d.mass a := fun a => mul_nonneg h (sq_nonneg _)
    exact ⟨late_w4_nonneg_of _ hc u, late_w4_add_nonneg _ hc u v⟩
  · have hc : ∀ a, d.mass a ≤ 0 := fun a => mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
    have hc' : ∀ a, 0 ≤ -d.mass a := fun a => by linarith [hc a]
    have hcos : 0 ≤ Real.cos (1 / 4 * Real.pi) := by
      rw [show 1 / 4 * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
      positivity
    simp only [late_w4_neg d.mass hc]
    refine ⟨mul_nonneg hcos (late_w4_nonneg_of _ hc' u), ?_⟩
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (late_w4_add_nonneg _ hc' u v) hcos

private theorem late_l2 (v : Site l → ℂ) : Real.sqrt (l2sq v) = ‖WithLp.toLp 2 v‖ := by
  rw [l2sq, ← late_nrm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem late_N_add (d : RespData l) (u v : Site l → ℂ) :
    Real.sqrt (l2sq (u + v)) + wNorm 4 d.mass (u + v) ≤
      (Real.sqrt (l2sq u) + wNorm 4 d.mass u) + (Real.sqrt (l2sq v) + wNorm 4 d.mass v) := by
  simp only [late_l2, WithLp.toLp_add]
  linarith [(late_w4_mass d u v).2, norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)]

/-! ### The split `ξ = WPz + ae_x + W(1−P)z` -/

omit [NeZero l] in
private theorem late_split (W : Matrix (Site l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : Site l) (z : Fin n → ℂ) (a : ℂ) :
    srcVec W x z a = srcVec (W * P) x z a + toC (W * (1 - P)) *ᵥ z := by
  have e : toC W = toC (W * P) + toC (W * (1 - P)) := by
    rw [late_toC_mul, late_toC_mul, late_toC_one_sub, Matrix.mul_sub, Matrix.mul_one,
      add_sub_cancel]
  unfold srcVec
  rw [e, add_mulVec, add_right_comm]

omit [NeZero l] in
private theorem late_src_proj (W : Matrix (Site l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : Site l) (z : Fin n → ℂ) (a : ℂ) :
    srcVec (W * P) x z a = srcVec W x (toC P *ᵥ z) a := by
  unfold srcVec
  rw [late_toC_mul, mulVec_mulVec]

omit [NeZero l] in
private theorem late_src_star (W : Matrix (Site l) (Fin n) ℝ) (x : Site l) (z : Fin n → ℂ)
    (a : ℂ) : star (srcVec W x z a) = srcVec W x (star z) (star a) := by
  have e : star (Pi.single x a : Site l → ℂ) = Pi.single x (star a) := by
    funext b
    by_cases h : b = x
    · subst h
      simp
    · simp [h]
  unfold srcVec
  rw [star_add, late_toC_star, e]

/-! ### The factors and the sources -/

/-- The sources with the form (42.3) [eq:L37] on the entire input map: the retained coefficients
`Pz` have source bounds with the regularizer `ϖ₀`, and the outputs and the pairings of the
discarded coefficients `(1−P)z` are at most `ε`. If `ϖ₀ + 2ε² ≤ ϖ` and `ε ≤ ϖ`, then `SourceCoeff`
holds with `5S`. -/
theorem late_sources {H : Matrix (Site l) (Site l) ℂ} {E ϖ₀ ϖ ε : ℝ} {d : RespData l} {m : ℕ}
    {S : ℕ → ℝ} (hH : RealSym H) (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hS : ∀ j, 1 ≤ S j) {W : Matrix (Site l) (Fin n) ℝ}
    {x : Site l} (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsSymm) (hPP : P * P = P) (hϖ₀ : 0 ≤ ϖ₀)
    (hε : 0 ≤ ε) (hϖ : ϖ₀ + 2 * ε ^ 2 ≤ ϖ) (hϖ1 : ϖ ≤ 1) (hεϖ : ε ≤ ϖ)
    (hret : SourceCoeff d ϖ₀ m S (W * P) x)
    (hout : ∀ (i : Fin 4), ∀ j ≤ m, ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ z : Fin n → ℂ,
      Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ (toC (W * (1 - P)) *ᵥ z))) +
          wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ (toC (W * (1 - P)) *ᵥ z)) ≤
        ε * Real.sqrt (∑ i, ‖z i‖ ^ 2))
    (hpair : ∀ (i : Fin 4), ∀ j, 1 ≤ j → j ≤ m → ∀ (z z' : Fin n → ℂ) (a' : ℂ),
      ‖star (srcVec W x z' a') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ (toC (W * (1 - P)) *ᵥ z))‖ ≤
        ε * Real.sqrt (∑ i, ‖z i‖ ^ 2) * Real.sqrt ((∑ i, ‖z' i‖ ^ 2) + ‖a'‖ ^ 2)) :
    SourceCoeff d ϖ m (fun j => 5 * S j) W x := by
  intro i z a
  have hϖ0 : 0 ≤ ϖ := le_trans (add_nonneg hϖ₀ (by positivity)) hϖ
  have hform : ∀ (κ : ℝ) (V : Matrix (Site l) (Fin n) ℝ) (z : Fin n → ℂ) (a : ℂ),
      srcForm d κ V x z a = ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ srcVec V x z a)‖ ^ 2 +
        κ * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) := fun κ V z a => by
    unfold srcForm
    rw [late_ward hH.1 hβ hroot hG]
  have h0out : ∀ z : Fin n → ℂ,
      ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ (toC (W * (1 - P)) *ᵥ z))‖ ≤
        ε * Real.sqrt (∑ i, ‖z i‖ ^ 2) := fun z => by
    have h := hout i 0 (Nat.zero_le m) d.G (Set.mem_insert _ _) z
    simp only [derIter, Function.iterate_zero, id_eq] at h
    rw [late_l2] at h
    linarith [(late_w4_mass d ((Rmat d * d.G) *ᵥ (toC (W * (1 - P)) *ᵥ z)) 0).1]
  have hkey : ∀ (z : Fin n → ℂ) (a : ℂ),
      srcForm d ϖ₀ (W * P) x z a ≤ 2 * srcForm d ϖ W x z a ∧
      ε * Real.sqrt (∑ i, ‖z i‖ ^ 2) ≤ Real.sqrt (srcForm d ϖ W x z a) ∧
      Real.sqrt ϖ * Real.sqrt ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) ≤
        Real.sqrt (srcForm d ϖ W x z a) := by
    intro z a
    have hs0 : (0 : ℝ) ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsn : ∑ i, ‖z i‖ ^ 2 ≤ (∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    have hn0 : (0 : ℝ) ≤ (∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2 := hs0.trans hsn
    have htri : ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ srcVec (W * P) x z a)‖ ≤
        ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ srcVec W x z a)‖ +
          ε * Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
      have e : (Rmat d * d.G) *ᵥ srcVec (W * P) x z a = (Rmat d * d.G) *ᵥ srcVec W x z a -
          (Rmat d * d.G) *ᵥ (toC (W * (1 - P)) *ᵥ z) := by
        rw [late_split W P x z a, mulVec_add, add_sub_cancel_right]
      rw [e, WithLp.toLp_sub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (h0out z))
    have hε2 : ε ^ 2 * (∑ i, ‖z i‖ ^ 2) ≤ ε ^ 2 * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsn (sq_nonneg _)
    have hq : (ϖ₀ + 2 * ε ^ 2) * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) ≤
        ϖ * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) := mul_le_mul_of_nonneg_right hϖ hn0
    have hε0 : 0 ≤ ε ^ 2 * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) := mul_nonneg (sq_nonneg _) hn0
    have hw0 : 0 ≤ ϖ₀ * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) := mul_nonneg hϖ₀ hn0
    refine ⟨?_, ?_, ?_⟩
    · have h2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h3 := add_sq_le (a := ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ srcVec W x z a)‖)
        (b := ε * Real.sqrt (∑ i, ‖z i‖ ^ 2))
      rw [mul_pow ε, Real.sq_sqrt hs0] at h3
      rw [hform, hform]
      nlinarith
    · refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hs0, hform]
      nlinarith [sq_nonneg ‖WithLp.toLp 2 ((Rmat d * d.G) *ᵥ srcVec W x z a)‖]
    · refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hϖ0, Real.sq_sqrt hn0, hform]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hSj : ∀ j, 0 ≤ S j := fun j => zero_le_one.trans (hS j)
  have hroot2 : ∀ (z : Fin n → ℂ) (a : ℂ), Real.sqrt (srcForm d ϖ₀ (W * P) x z a) ≤
      Real.sqrt 2 * Real.sqrt (srcForm d ϖ W x z a) := fun z a => by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (hkey z a).1
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  refine ⟨fun j hj A hA => ?_, fun j hj1 hj2 z' a' => ?_⟩
  · have r1 := (hret i z a).1 j hj A hA
    have r2 := hout i j hj A hA z
    have hsum := late_N_add d
      ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ srcVec (W * P) x z a)
      ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ (toC (W * (1 - P)) *ᵥ z))
    rw [← mulVec_add, ← late_split W P x z a] at hsum
    have h3 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    have h4 := (hkey z a).2.1
    have h5 : Real.sqrt (srcForm d ϖ₀ (W * P) x z a) ≤ 2 * Real.sqrt (srcForm d ϖ W x z a) :=
      (hroot2 z a).trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
    have h6 := mul_le_mul_of_nonneg_left h5 (hSj j)
    have h7 := mul_le_mul_of_nonneg_right (hS j)
      (Real.sqrt_nonneg (srcForm d ϖ W x z a))
    have h8 := mul_nonneg (hSj j) (Real.sqrt_nonneg (srcForm d ϖ W x z a))
    change _ ≤ 5 * S j * Real.sqrt (srcForm d ϖ W x z a)
    linarith
  · have esplit : star (srcVec W x z' a') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec W x z a) =
        star (srcVec (W * P) x z' a') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec (W * P) x z a) +
        star (srcVec (W * P) x z' a') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ (toC (W * (1 - P)) *ᵥ z)) +
        star (toC (W * (1 - P)) *ᵥ z') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec W x z a) := by
      rw [← dotProduct_add, ← mulVec_add, ← late_split W P x z a, ← add_dotProduct, ← star_add,
        ← late_split W P x z' a']
    have p1 := (hret i z a).2 j hj1 hj2 z' a'
    have p2 := hpair i j hj1 hj2 z (toC P *ᵥ z') a'
    rw [← late_src_proj] at p2
    have p3 := hpair i j hj1 hj2 (star z') (star z) (star a)
    have e3 : ‖star (toC (W * (1 - P)) *ᵥ z') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec W x z a)‖ =
        ‖star (srcVec W x (star z) (star a)) ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ (toC (W * (1 - P)) *ᵥ star z'))‖ := by
      rw [late_swap (late_G_symm hH hG), norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        late_toC_star, ← late_src_star, star_star]
    have estar : ∀ w : Fin n → ℂ, ∑ i, ‖(star w) i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := fun w =>
      Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, norm_star]
    rw [estar, estar, norm_star, ← e3] at p3
    have hsn : ∀ (z : Fin n → ℂ) (a : ℂ), Real.sqrt (∑ i, ‖z i‖ ^ 2) ≤
        Real.sqrt ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) := fun z a =>
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hPz : Real.sqrt ((∑ i, ‖(toC P *ᵥ z') i‖ ^ 2) + ‖a'‖ ^ 2) ≤
        Real.sqrt ((∑ i, ‖z' i‖ ^ 2) + ‖a'‖ ^ 2) := by
      refine Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)
      rw [← late_nrm_sq, ← late_nrm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (late_proj_le hP hPP z') 2
    set N := Real.sqrt ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2) with hN
    set N' := Real.sqrt ((∑ i, ‖z' i‖ ^ 2) + ‖a'‖ ^ 2) with hN'
    set R := Real.sqrt (srcForm d ϖ W x z a) with hR
    set R' := Real.sqrt (srcForm d ϖ W x z' a') with hR'
    have hNR : ε * (N * N') ≤ R * R' := by
      have h1 : ε * (N * N') ≤ ϖ * (N * N') :=
        mul_le_mul_of_nonneg_right hεϖ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have h3 : ϖ * (N * N') = (Real.sqrt ϖ * N) * (Real.sqrt ϖ * N') := by
        have := Real.mul_self_sqrt hϖ0
        linear_combination (-(N * N')) * this
      exact h1.trans (h3.le.trans (mul_le_mul (hkey z a).2.2 (hkey z' a').2.2
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    have q1 : ‖star (srcVec (W * P) x z' a') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec (W * P) x z a)‖ ≤ S j * (2 * (R * R')) := by
      refine p1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hSj j)
      refine (mul_le_mul (hroot2 z a) (hroot2 z' a') (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
      rw [← hR, ← hR']
      linear_combination (R * R') * h2
    have q2 : ‖star (srcVec (W * P) x z' a') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ (toC (W * (1 - P)) *ᵥ z))‖ ≤ R * R' := by
      refine p2.trans (le_trans ?_ hNR)
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hsn z a) hε) hPz (Real.sqrt_nonneg _)
        (mul_nonneg hε (Real.sqrt_nonneg _))
    have q3 : ‖star (toC (W * (1 - P)) *ᵥ z') ⬝ᵥ
          (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec W x z a)‖ ≤ R * R' := by
      refine p3.trans (le_trans ?_ hNR)
      rw [mul_comm N N', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsn z' a') hε)
        (Real.sqrt_nonneg _)
    change _ ≤ 5 * S j * R * R'
    have hRR : 0 ≤ R * R' := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h9 := mul_le_mul_of_nonneg_right (hS j) hRR
    have h10 := mul_nonneg (hSj j) hRR
    rw [esplit]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    linarith

/-! ### The trace in a basis orthonormal for a form -/

/-- `|tr X| ≤ (dim U)·c` if `X` maps into `U` and `‖ΦXp‖ ≤ c` for the unit vectors `Φp`, `p ∈ U`,
with `Φ` injective into a Euclidean space. -/
private theorem late_trace {ι β : Type*} [Fintype ι] [Fintype β]
    (Φ : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ β) (hΦ : Function.Injective Φ) (U : Submodule ℂ (ι → ℂ))
    (X : Matrix ι ι ℂ) (hX : ∀ z, X *ᵥ z ∈ U) (c : ℝ)
    (h : ∀ p ∈ U, ‖Φ p‖ = 1 → ‖Φ (X *ᵥ p)‖ ≤ c) :
    ‖X.trace‖ ≤ Module.finrank ℂ U * c := by
  classical
  have hdim : Module.finrank ℂ (U.map Φ) = Module.finrank ℂ U :=
    (Submodule.equivMapOfInjective Φ hΦ U).finrank_eq.symm
  set e := stdOrthonormalBasis ℂ (U.map Φ)
  have hp : ∀ i, ∃ p ∈ U, Φ p = (e i : EuclideanSpace ℂ β) := fun i =>
    Submodule.mem_map.1 (e i).property
  choose p hpU hpe using hp
  have hnorm : ∀ i, ‖Φ (p i)‖ = 1 := fun i => by
    rw [hpe]
    exact e.orthonormal.1 i
  have hexp : ∀ w ∈ U, w = ∑ i, inner ℂ (Φ (p i)) (Φ w) • p i := by
    intro w hw
    apply hΦ
    have h1 := congrArg (fun v : U.map Φ => (v : EuclideanSpace ℂ β))
      (e.sum_repr' ⟨Φ w, Submodule.mem_map_of_mem hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h1
    rw [map_sum]
    simp only [map_smul, hpe]
    exact h1.symm
  have hlin : ∀ i (q : ι → ℂ), inner ℂ (Φ (p i)) (Φ (X *ᵥ q)) =
      ∑ k, inner ℂ (Φ (p i)) (Φ (X *ᵥ Pi.single k 1)) * q k := by
    intro i q
    have eq : q = ∑ k, q k • (Pi.single k 1 : ι → ℂ) := by
      conv_lhs => rw [← Finset.univ_sum_single q]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [eq]
    rw [mulVec_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, map_smul, inner_smul_right, mul_comm]
  have hdiag : ∀ k, X k k = ∑ i, inner ℂ (Φ (p i)) (Φ (X *ᵥ Pi.single k 1)) * p i k := by
    intro k
    have h1 := congrFun (hexp _ (hX (Pi.single k 1))) k
    have h2 : (X *ᵥ Pi.single k 1) k = X k k := by
      rw [mulVec_single_one]
      rfl
    rw [h2] at h1
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
  have htr : X.trace = ∑ i, inner ℂ (Φ (p i)) (Φ (X *ᵥ p i)) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, hdiag]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (hlin i (p i)).symm
  have hterm : ∀ i, ‖inner ℂ (Φ (p i)) (Φ (X *ᵥ p i))‖ ≤ c := fun i => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hnorm, one_mul]
    exact h _ (hpU i) (hnorm i)
  rw [htr, ← hdim]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The embedding `z ↦ (Az, √ϖ z)`, whose norm is `‖B_e z‖` of (42.5) [eq:L39]. -/
private theorem late_embed {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) {ϖ : ℝ}
    (hϖ : 0 < ϖ) : ∃ Φ : (β → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (α ⊕ β), Function.Injective Φ ∧
      ∀ z, ‖Φ z‖ ^ 2 = ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 z‖ ^ 2 := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (β → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (α ⊕ β),
      ∀ z, Φ z = WithLp.toLp 2 (Sum.elim (A *ᵥ z) ((Real.sqrt ϖ : ℂ) • z)) :=
    ⟨{ toFun := fun z => WithLp.toLp 2 (Sum.elim (A *ᵥ z) ((Real.sqrt ϖ : ℂ) • z))
       map_add' := fun x y => by
         rw [← WithLp.toLp_add]
         refine congrArg (WithLp.toLp 2) (funext fun k => ?_)
         cases k <;> simp [mulVec_add]
       map_smul' := fun c x => by
         rw [RingHom.id_apply, ← WithLp.toLp_smul]
         refine congrArg (WithLp.toLp 2) (funext fun k => ?_)
         cases k <;> simp [mulVec_smul, mul_left_comm] }, fun _ => rfl⟩
  have h : ∀ z, ‖Φ z‖ ^ 2 =
      ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 z‖ ^ 2 := fun z => by
    rw [hΦ, late_nrm_sq, late_nrm_sq, late_nrm_sq, Fintype.sum_sum_type, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by rw [Sum.elim_inl])
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hϖ.le]
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).2 fun z hz => ?_, h⟩
  have h1 := h z
  rw [hz, norm_zero] at h1
  have h2 : ‖WithLp.toLp 2 z‖ ^ 2 = 0 := by
    have h3 := sq_nonneg ‖WithLp.toLp 2 (A *ᵥ z)‖
    have h4 := sq_nonneg ‖WithLp.toLp 2 z‖
    nlinarith
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h2
  exact (WithLp.toLp_eq_zero 2).1 h2

/-! ### The bound `‖B_e J B_e‖ ≤ 2` of (42.5) [eq:L39] -/

/-- `‖AJAᴴ‖ ≤ 1` from `Im J = −J*AᴴAJ`. -/
private theorem late_AJA {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ)
    (J : Matrix β β ℂ) (hJ : (1 / (2 * Complex.I)) • (J - Jᴴ) = -(Jᴴ * (Aᴴ * A) * J))
    (w : α → ℂ) : ‖WithLp.toLp 2 ((A * J * Aᴴ) *ᵥ w)‖ ≤ ‖WithLp.toLp 2 w‖ := by
  set u := Aᴴ *ᵥ w with hu
  set v := A *ᵥ (J *ᵥ u) with hv
  have hv' : (A * J * Aᴴ) *ᵥ w = v := by rw [hv, hu, mulVec_mulVec, mulVec_mulVec]
  have h1 := late_imform J u
  rw [hJ] at h1
  have h2 : star u ⬝ᵥ (-(Jᴴ * (Aᴴ * A) * J) *ᵥ u) = -(star v ⬝ᵥ v) := by
    rw [neg_mulVec, dotProduct_neg]
    refine congrArg Neg.neg ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, late_adj_dot,
      conjTranspose_conjTranspose, late_adj_dot, conjTranspose_conjTranspose]
  have h4 : (star u ⬝ᵥ (J *ᵥ u)).im = -‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [h2, late_dot_self] at h1
    exact_mod_cast h1.symm
  have h5 : star u ⬝ᵥ (J *ᵥ u) = star w ⬝ᵥ v := by
    rw [hv, late_adj_dot A w]
  have h3 : ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 v‖ := by
    have h6 : ‖WithLp.toLp 2 v‖ ^ 2 = -(star w ⬝ᵥ v).im := by rw [← h5, h4, neg_neg]
    rw [h6]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (late_cs w v))
  rw [hv']
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 v)) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · rw [sq] at h3
    exact le_of_mul_le_mul_right h3 h0

/-- A vector `q` with `|⟨z, q⟩| ≤ ‖B_e z‖` has `‖q‖ ≤ 2a` and `‖B_e Jq‖ ≤ 2`. -/
private theorem late_dual {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (J : Matrix β β ℂ)
    (hJ : (1 / (2 * Complex.I)) • (J - Jᴴ) = -(Jᴴ * (Aᴴ * A) * J)) {ϖ a j : ℝ}
    (hϖ : 0 < ϖ) (hϖ1 : ϖ ≤ 1) (ha : 1 ≤ a) (hj : 0 ≤ j)
    (hA : ∀ z : β → ℂ, ‖WithLp.toLp 2 (A *ᵥ z)‖ ≤ a * ‖WithLp.toLp 2 z‖)
    (hJn : ∀ z : β → ℂ, ‖WithLp.toLp 2 (J *ᵥ z)‖ ≤ j * ‖WithLp.toLp 2 z‖)
    (hs : Real.sqrt ϖ * a * j ≤ 1 / 10) (Φ : (β → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (α ⊕ β))
    (hΦ : ∀ z, ‖Φ z‖ ^ 2 = ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + ϖ * ‖WithLp.toLp 2 z‖ ^ 2)
    (q : β → ℂ) (hq : ∀ z, ‖star z ⬝ᵥ q‖ ≤ ‖Φ z‖) :
    ‖WithLp.toLp 2 q‖ ≤ 2 * a ∧ ‖Φ (J *ᵥ q)‖ ≤ 2 := by
  classical
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hs0 := Real.sqrt_nonneg ϖ
  have hss : Real.sqrt ϖ ^ 2 = ϖ := Real.sq_sqrt hϖ.le
  have hq2 : ‖WithLp.toLp 2 q‖ ≤ 2 * a := by
    have h1 : ‖Φ q‖ ≤ 2 * a * ‖WithLp.toLp 2 q‖ := by
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two ha0) (norm_nonneg _))).1 ?_
      rw [hΦ]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hA q) 2
      have h3 : ϖ * ‖WithLp.toLp 2 q‖ ^ 2 ≤ a ^ 2 * ‖WithLp.toLp 2 q‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hϖ1.trans (one_le_pow₀ ha)) (sq_nonneg _)
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg ‖WithLp.toLp 2 q‖)]
    have h2 := (hq q).trans h1
    rw [late_dot_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at h2
    rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 q)) with h0 | h0
    · rw [← h0]
      exact mul_nonneg zero_le_two ha0
    · exact le_of_mul_le_mul_right h2 h0
  refine ⟨hq2, ?_⟩
  set M := Aᴴ * A + (ϖ : ℂ) • 1 with hM
  have hMv : ∀ z : β → ℂ, M *ᵥ z = Aᴴ *ᵥ (A *ᵥ z) + (ϖ : ℂ) • z := fun z => by
    rw [hM, add_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]
  have hquad : ∀ z : β → ℂ, star z ⬝ᵥ (M *ᵥ z) = ((‖Φ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [hMv, dotProduct_add, dotProduct_smul, late_adj_dot, conjTranspose_conjTranspose,
      late_dot_self, late_dot_self, hΦ, smul_eq_mul]
    push_cast
    ring
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h := hquad v
    rw [hv, dotProduct_zero] at h
    have h' : ‖Φ v‖ ^ 2 = 0 := by exact_mod_cast h.symm
    rw [hΦ] at h'
    have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 0 := by
      have h2 := sq_nonneg ‖WithLp.toLp 2 (A *ᵥ v)‖
      have h3 := sq_nonneg ‖WithLp.toLp 2 v‖
      nlinarith
    rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1
    exact hv0 ((WithLp.toLp_eq_zero 2).1 h1)
  obtain ⟨u, hMu⟩ : ∃ u : β → ℂ, M *ᵥ u = q := ⟨M⁻¹ *ᵥ q, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]⟩
  have hu1 : ‖Φ u‖ ≤ 1 := by
    have h := hq u
    rw [← hMu, hquad u, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at h
    rcases eq_or_lt_of_le (norm_nonneg (Φ u)) with h0 | h0
    · rw [← h0]
      exact zero_le_one
    · exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) h0
  have hu2 : ‖Φ u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu1
  rw [hΦ] at hu2
  have hAu : ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ 1 := by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    have := mul_nonneg hϖ.le (sq_nonneg ‖WithLp.toLp 2 u‖)
    linarith
  have hsu : Real.sqrt ϖ * ‖WithLp.toLp 2 u‖ ≤ 1 := by
    refine (sq_le_sq₀ (mul_nonneg hs0 (norm_nonneg _)) zero_le_one).1 ?_
    rw [mul_pow, hss]
    have := sq_nonneg ‖WithLp.toLp 2 (A *ᵥ u)‖
    linarith
  have eAJq : A *ᵥ (J *ᵥ q) =
      (A * J * Aᴴ) *ᵥ (A *ᵥ u) + (ϖ : ℂ) • (A *ᵥ (J *ᵥ u)) := by
    rw [← hMu, hMv, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hAJq : ‖WithLp.toLp 2 (A *ᵥ (J *ᵥ q))‖ ≤ 1 + 1 / 10 := by
    rw [eAJq, WithLp.toLp_add, WithLp.toLp_smul]
    refine (norm_add_le _ _).trans (add_le_add ((late_AJA A J hJ _).trans hAu) ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
    have h1 : ‖WithLp.toLp 2 (A *ᵥ (J *ᵥ u))‖ ≤ a * (j * ‖WithLp.toLp 2 u‖) :=
      (hA _).trans (mul_le_mul_of_nonneg_left (hJn _) ha0)
    have h2 : Real.sqrt ϖ * a * j * (Real.sqrt ϖ * ‖WithLp.toLp 2 u‖) ≤ 1 / 10 * 1 :=
      mul_le_mul hs hsu (mul_nonneg hs0 (norm_nonneg _)) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h1 hϖ.le
    have h4 : Real.sqrt ϖ * a * j * (Real.sqrt ϖ * ‖WithLp.toLp 2 u‖) =
        ϖ * (a * (j * ‖WithLp.toLp 2 u‖)) := by
      linear_combination (a * j * ‖WithLp.toLp 2 u‖) * hss
    linarith
  have hJq : Real.sqrt ϖ * ‖WithLp.toLp 2 (J *ᵥ q)‖ ≤ 1 / 5 := by
    have h1 := (hJn q).trans (mul_le_mul_of_nonneg_left hq2 hj)
    have h2 := mul_le_mul_of_nonneg_left h1 hs0
    have h3 : Real.sqrt ϖ * (j * (2 * a)) = 2 * (Real.sqrt ϖ * a * j) := by ring
    linarith
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_two).1 ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hAJq 2
  have h2 := pow_le_pow_left₀ (mul_nonneg hs0 (norm_nonneg _)) hJq 2
  rw [mul_pow, hss] at h2
  rw [hΦ]
  norm_num at h1 h2 ⊢
  linarith

/-! ### The bounds of the factors -/

section Factor

variable {Δ : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin n) ℝ}
  {D : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}

/-- `‖Wz‖₁ ≤ √K‖z‖`. -/
private theorem late_W_l1 (hW : Factors Δ W D K) (z : Fin n → ℂ) :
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
  rw [← late_nrm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem late_WT (hW : Factors Δ W D K) (hK : 0 ≤ K) (u : Site l → ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hu : ∀ a, ‖u a‖ ≤ c) :
    ‖WithLp.toLp 2 ((toC W)ᵀ *ᵥ u)‖ ≤ Real.sqrt K * c := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hc)).1 ?_
  have h1 : ∀ j, ‖((toC W)ᵀ *ᵥ u) j‖ ≤ (∑ x, |W x j|) * c := fun j => by
    change ‖∑ x, toC W x j * u x‖ ≤ _
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (le_of_eq (by simp [toC])) (hu x) (norm_nonneg _) (abs_nonneg _)
  rw [late_nrm_sq]
  calc ∑ j, ‖((toC W)ᵀ *ᵥ u) j‖ ^ 2 ≤ ∑ j, ((∑ x, |W x j|) * c) ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2
    _ = (∑ j, (∑ x, |W x j|) ^ 2) * c ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
    _ ≤ K * c ^ 2 := mul_le_mul_of_nonneg_right hW.cols_le (sq_nonneg _)
    _ = (Real.sqrt K * c) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK]

private theorem late_D (hW : Factors Δ W D K) (hK : 0 ≤ K) (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 (toC D *ᵥ v)‖ ≤ K * ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).1 ?_
  have hre : ∀ i, ((toC D *ᵥ v) i).re = (D *ᵥ fun j => (v j).re) i := fun i => by
    simp [toC, mulVec, dotProduct, Complex.re_sum]
  have him : ∀ i, ((toC D *ᵥ v) i).im = (D *ᵥ fun j => (v j).im) i := fun i => by
    simp [toC, mulVec, dotProduct, Complex.im_sum]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [mul_pow, late_nrm_sq, late_nrm_sq]
  simp only [hsq, hre, him, Finset.sum_add_distrib, mul_add]
  exact add_le_add (hW.coeff_le _) (hW.coeff_le _)

/-- `‖J‖ ≤ K + MK³` when the entries of `G^b` are at most `M`. -/
private theorem late_Jnorm {d : RespData l} (hW : Factors Δ W D K) (hK : 0 ≤ K) {M : ℝ}
    (hM : 0 ≤ M) (hgB : ∀ a b, ‖gB d Δ a b‖ ≤ M) (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 (scatJ d Δ W D *ᵥ v)‖ ≤ (K + M * K ^ 3) * ‖WithLp.toLp 2 v‖ := by
  have hy1 := late_D hW hK v
  have hJ : scatJ d Δ W D *ᵥ v = toC D *ᵥ v -
      toC D *ᵥ ((toC W)ᵀ *ᵥ (gB d Δ *ᵥ (toC W *ᵥ (toC D *ᵥ v)))) := by
    rw [scatJ, sub_mulVec]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  set y := toC D *ᵥ v with hy
  have h1 : ∑ x, ‖(toC W *ᵥ y) x‖ ≤ Real.sqrt K * ‖WithLp.toLp 2 y‖ := late_W_l1 hW y
  have h2 : ∀ a, ‖(gB d Δ *ᵥ (toC W *ᵥ y)) a‖ ≤ M * (Real.sqrt K * ‖WithLp.toLp 2 y‖) := by
    intro a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hM)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hgB a b) (norm_nonneg _)
  have h3 := late_WT hW hK _ _
    (mul_nonneg hM (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) h2
  have h4 : Real.sqrt K * (M * (Real.sqrt K * ‖WithLp.toLp 2 y‖)) =
      M * K * ‖WithLp.toLp 2 y‖ := by
    have := Real.mul_self_sqrt hK
    linear_combination (M * ‖WithLp.toLp 2 y‖) * this
  rw [h4] at h3
  have h5 := late_D hW hK ((toC W)ᵀ *ᵥ (gB d Δ *ᵥ (toC W *ᵥ y)))
  rw [hJ, WithLp.toLp_sub]
  refine (norm_sub_le _ _).trans ?_
  have h6 : ‖WithLp.toLp 2 (toC D *ᵥ ((toC W)ᵀ *ᵥ (gB d Δ *ᵥ (toC W *ᵥ y))))‖ ≤
      K * (M * K * (K * ‖WithLp.toLp 2 v‖)) :=
    h5.trans (mul_le_mul_of_nonneg_left
      (h3.trans (mul_le_mul_of_nonneg_left hy1 (mul_nonneg hM hK))) hK)
  exact (add_le_add hy1 h6).trans_eq (by ring)

end Factor

/-! ### The charge -/

/-- The rank of a real idempotent is the same over `ℂ`: both are its trace. -/
private theorem late_rank (P : Matrix (Fin n) (Fin n) ℝ) (hPP : P * P = P) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (toC P))) = P.rank := by
  have key : ∀ (F : Type) [Field F] (Q : Matrix (Fin n) (Fin n) F), Q * Q = Q →
      (Module.finrank F (LinearMap.range (Matrix.toLin' Q)) : F) = Q.trace := by
    intro F _ Q hQ
    have h : IsIdempotentElem (Matrix.toLin' Q) := by
      unfold IsIdempotentElem
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hQ]
    have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h).trace
    rw [Matrix.trace_toLin'_eq] at h2
    exact h2.symm
  have hI : toC P * toC P = toC P := by rw [← late_toC_mul, hPP]
  have h1 := key ℂ (toC P) hI
  have h2 := key ℝ P hPP
  have h3 : (toC P).trace = ((P.trace : ℝ) : ℂ) := by
    simp [Matrix.trace, toC]
  rw [h3, ← h2] at h1
  have h4 : P.rank = Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) := by
    rw [← Matrix.finrank_range_mulVecLin, Matrix.toLin'_apply']
  rw [h4]
  exact_mod_cast h1

/-- `1 ≤ αt`, `0 ≤ u^{C_pol} ≤ e^{αt}`, `100αt ≤ τt` and `200τt ≤ bt`. -/
private theorem late_sizes {k : ℕ} {b τ α u Cpol t : ℝ} (h : TestExp k b τ α) (hu : 1 ≤ u)
    (hC : 0 < Cpol) (h2 : max 1 Cpol * Real.log (Real.exp 1 * u) ≤ α * t) :
    1 ≤ α * t ∧ 0 ≤ u ^ Cpol ∧ u ^ Cpol ≤ Real.exp (α * t) ∧
      100 * (α * t) ≤ τ * t ∧ 200 * (τ * t) ≤ b * t := by
  have h0 : (1 : ℝ) ≤ max 1 Cpol := le_max_left _ _
  have h1 : Cpol ≤ max 1 Cpol := le_max_right _ _
  have hlog : Real.log (Real.exp 1 * u) = 1 + Real.log u := by
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  rw [hlog] at h2
  have h3 : 1 ≤ α * t := le_trans (by nlinarith) h2
  have ht : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h3) h.cap.1.le
  refine ⟨h3, zero_le_one.trans (Real.one_le_rpow hu hC.le), ?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hu), Real.exp_le_exp]
    nlinarith
  · have := mul_le_mul_of_nonneg_right h.cap.2 ht.le
    linarith
  · have h5 := h.test.2.trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right h5 ht.le
    linarith

/-- The charge before (42.6) [eq:L41]: with a projection `P` of rank at most `r` (the number
`m₀d₁`) and `‖B(1−P)z‖² ≤ e^{−bt}‖z‖²` on the discarded coefficients, the trace norm of `B_eJB_e`
is at most `2r + 1` as soon as the number of columns is at most `e^{bt/8}`. -/
theorem late_charge {Cpol : ℝ} (hC : 0 < Cpol) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (k : ℕ) (b τ α : ℝ), 120 ≤ k → TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (n r : ℕ) (H Δ : Matrix (Site l) (Site l) ℂ) (E t : ℝ) (d : RespData l)
      (W : Matrix (Site l) (Fin n) ℝ) (D P : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t → RealSym H → 0 < d.β →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      (∀ x z, ‖d.G x z‖ ≤ Real.exp (α * t)) → FrozenTests d Δ τ t →
      Factors Δ W D (d.m ^ Cpol) → P.IsSymm → P * P = P → P.rank ≤ r →
      (∀ z : Fin n → ℂ, coeffSq d 0 (W * (1 - P)) z ≤ Real.exp (-(b * t)) * ∑ i, ‖z i‖ ^ 2) →
      (n : ℝ) ≤ Real.exp (b * t / 8) →
      ChargeCoeff d (Real.exp (-(b * t))) Δ W D (2 * r + 1) := by
  refine ⟨max 1 Cpol, le_max_left _ _, ?_⟩
  intro k b τ α _ hex l _ n r H Δ E t d W D P hm hC₀ hH hβ hroot hG hGe hFT hW hP hPP hr hdisc
    hn M hM
  obtain ⟨h1C, hK0, hKe, h100, h200⟩ := late_sizes hex hm hC hC₀
  set ϖ := Real.exp (-(b * t)) with hϖdef
  set a := Real.exp (α * t) with hadef
  set j := Real.exp (6 * τ * t) with hjdef
  have hϖ : 0 < ϖ := Real.exp_pos _
  have ha : 1 ≤ a := Real.one_le_exp (zero_le_one.trans h1C)
  have hj : 0 ≤ j := (Real.exp_pos _).le
  have hϖ1 : ϖ ≤ 1 := by
    rw [hϖdef, ← Real.exp_zero, Real.exp_le_exp]
    nlinarith
  -- the smallness
  have hs : Real.sqrt ϖ * a * j = Real.exp (-(b * t) / 2 + α * t + 6 * τ * t) := by
    rw [hϖdef, hadef, hjdef, ← Real.exp_half, ← Real.exp_add, ← Real.exp_add]
  have hten : Real.exp (-9) ≤ 1 / 10 := by
    have h9 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h9
  have hs1 : Real.sqrt ϖ * a * j ≤ 1 / 10 := by
    rw [hs]
    refine le_trans (Real.exp_le_exp.2 ?_) hten
    nlinarith
  have hns : (n : ℝ) * (Real.sqrt ϖ * a * j) ≤ 1 / 10 := by
    have h1 := mul_le_mul_of_nonneg_right hn (Real.exp_pos (-(b * t) / 2 + α * t + 6 * τ * t)).le
    rw [hs]
    refine h1.trans ?_
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 ?_) hten
    nlinarith
  -- the factors
  set A := Rmat d * d.G * toC W with hAdef
  set J := scatJ d Δ W D with hJdef
  have hcoeff : ∀ (κ : ℝ) (z : Fin n → ℂ),
      coeffSq d κ W z = ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 + κ * ‖WithLp.toLp 2 z‖ ^ 2 := by
    intro κ z
    unfold coeffSq
    rw [late_ward hH.1 hβ hroot hG, late_nrm_sq z, mulVec_mulVec]
  have hJid : (1 / (2 * Complex.I)) • (J - Jᴴ) = -(Jᴴ * (Aᴴ * A) * J) := by
    have h := (scatter_identity hH hβ hroot hG hW).2.1
    have e : coeffMat d 0 W = Aᴴ * A := by
      unfold coeffMat
      rw [late_imG hH.1 hβ hroot hG, Complex.ofReal_zero, zero_smul, add_zero, hAdef,
        conjTranspose_mul (Rmat d * d.G), late_toC_conj]
      simp only [Matrix.mul_assoc]
    rwa [e] at h
  have hA : ∀ z : Fin n → ℂ, ‖WithLp.toLp 2 (A *ᵥ z)‖ ≤ a * ‖WithLp.toLp 2 z‖ := by
    intro z
    have hw := late_ward hH.1 hβ hroot hG (toC W *ᵥ z)
    rw [mulVec_mulVec z (Rmat d * d.G), ← hAdef] at hw
    have h3 : ‖star (toC W *ᵥ z) ⬝ᵥ (d.G *ᵥ (toC W *ᵥ z))‖ ≤
        a * (∑ x, ‖(toC W *ᵥ z) x‖) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have h4 : ∀ x ∈ Finset.univ, ‖star (toC W *ᵥ z) x * (d.G *ᵥ (toC W *ᵥ z)) x‖ ≤
          ‖(toC W *ᵥ z) x‖ * (a * ∑ y, ‖(toC W *ᵥ z) y‖) := fun x _ => by
        rw [norm_mul, Pi.star_apply, norm_star]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hGe x y) (norm_nonneg _)
      refine (Finset.sum_le_sum h4).trans_eq ?_
      rw [← Finset.sum_mul]
      ring
    have h5 : (∑ x, ‖(toC W *ᵥ z) x‖) ^ 2 ≤ a * ‖WithLp.toLp 2 z‖ ^ 2 := by
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (late_W_l1 hW z) 2).trans ?_
      rw [mul_pow, Real.sq_sqrt hK0]
      exact mul_le_mul_of_nonneg_right hKe (sq_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (zero_le_one.trans ha) (norm_nonneg _))).1 ?_
    rw [← hw]
    refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (h3.trans ?_))
    refine (mul_le_mul_of_nonneg_left h5 (zero_le_one.trans ha)).trans_eq (by ring)
  have hjj : d.m ^ Cpol + 2 * Real.exp (5 * τ * t) * (d.m ^ Cpol) ^ 3 ≤ j := by
    have h3 : (d.m ^ Cpol) ^ 3 ≤ Real.exp (3 * (α * t)) := by
      rw [show Real.exp (3 * (α * t)) = a ^ 3 by rw [hadef, ← Real.exp_natCast_mul]; norm_num]
      exact pow_le_pow_left₀ hK0 hKe 3
    have h4 : d.m ^ Cpol ≤ Real.exp (5 * τ * t + 3 * (α * t)) :=
      hKe.trans (Real.exp_le_exp.2 (by nlinarith))
    have h5 : 2 * Real.exp (5 * τ * t) * (d.m ^ Cpol) ^ 3 ≤
        2 * Real.exp (5 * τ * t + 3 * (α * t)) := by
      rw [Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        zero_le_two
    have h6 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h7 : 3 * Real.exp (5 * τ * t + 3 * (α * t)) ≤ j := by
      refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hJn : ∀ z : Fin n → ℂ, ‖WithLp.toLp 2 (J *ᵥ z)‖ ≤ j * ‖WithLp.toLp 2 z‖ := fun z =>
    (late_Jnorm hW hK0 (M := 2 * Real.exp (5 * τ * t)) (by positivity)
      (fun x y => (hFT x).2 y) z).trans (mul_le_mul_of_nonneg_right hjj (norm_nonneg _))
  obtain ⟨Φ, hinj, hΦ⟩ := late_embed A hϖ
  -- the premise on `M` at a unit vector
  have hprem : ∀ p, ‖Φ p‖ = 1 → ∀ y, ‖star y ⬝ᵥ (M *ᵥ p)‖ ≤ ‖Φ y‖ := fun p hp y => by
    have hroot' : ∀ z, Real.sqrt (coeffSq d ϖ W z) = ‖Φ z‖ := fun z => by
      rw [hcoeff, ← hΦ, Real.sqrt_sq (norm_nonneg _)]
    have h := hM p y
    rwa [hroot', hroot', hp, one_mul] at h
  have hsub : (1 - P).IsSymm := isSymm_one.sub hP
  have hidem : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hQ : ∀ w : Fin n → ℂ,
      ‖Φ (toC (1 - P) *ᵥ w)‖ ≤ 2 * Real.sqrt ϖ * ‖WithLp.toLp 2 w‖ := by
    intro w
    have h1 : ‖WithLp.toLp 2 (A *ᵥ (toC (1 - P) *ᵥ w))‖ ^ 2 ≤ ϖ * ‖WithLp.toLp 2 w‖ ^ 2 := by
      have h := hdisc w
      unfold coeffSq at h
      rw [late_ward hH.1 hβ hroot hG, zero_mul, add_zero, late_toC_mul,
        ← mulVec_mulVec w (toC W), mulVec_mulVec (toC (1 - P) *ᵥ w) (Rmat d * d.G), ← hAdef,
        ← late_nrm_sq w] at h
      exact h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (late_proj_le hsub hidem w) 2
    have h3 := mul_le_mul_of_nonneg_left h2 hϖ.le
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (norm_nonneg _))).1 ?_
    rw [hΦ, mul_pow, mul_pow, Real.sq_sqrt hϖ.le]
    nlinarith [mul_nonneg hϖ.le (sq_nonneg ‖WithLp.toLp 2 w‖)]
  have hdual : ∀ p, ‖Φ p‖ = 1 → ‖Φ (J *ᵥ (M *ᵥ p))‖ ≤ 2 ∧
      ‖Φ (toC (1 - P) *ᵥ (J *ᵥ (M *ᵥ p)))‖ ≤ 4 * (Real.sqrt ϖ * a * j) := by
    intro p hp
    obtain ⟨h1, h2⟩ := late_dual A J hJid hϖ hϖ1 ha hj hA hJn hs1 Φ hΦ (M *ᵥ p) (hprem p hp)
    refine ⟨h2, (hQ _).trans ?_⟩
    have h3 := (hJn (M *ᵥ p)).trans (mul_le_mul_of_nonneg_left h1 hj)
    refine (mul_le_mul_of_nonneg_left h3
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _))).trans_eq (by ring)
  have htr : (M * J).trace = (toC P * J * M).trace + (toC (1 - P) * J * M).trace := by
    rw [trace_mul_comm, ← trace_add, ← Matrix.add_mul, ← Matrix.add_mul, late_toC_one_sub,
      add_sub_cancel, Matrix.one_mul]
  have hP1 : ‖(toC P * J * M).trace‖ ≤
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' (toC P))) *
        (2 + 4 * (Real.sqrt ϖ * a * j)) := by
    refine late_trace Φ hinj _ _ (fun z => ?_) _ (fun p _ hp => ?_)
    · refine ⟨J *ᵥ (M *ᵥ z), ?_⟩
      simp only [Matrix.toLin'_apply, mulVec_mulVec, Matrix.mul_assoc]
    · have e : (toC P * J * M) *ᵥ p =
          J *ᵥ (M *ᵥ p) - toC (1 - P) *ᵥ (J *ᵥ (M *ᵥ p)) := by
        rw [late_toC_one_sub, sub_mulVec, one_mulVec, sub_sub_cancel, mulVec_mulVec,
          mulVec_mulVec, Matrix.mul_assoc]
      rw [e, map_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hdual p hp).1 (hdual p hp).2)
  have hQ1 : ‖(toC (1 - P) * J * M).trace‖ ≤
      Module.finrank ℂ (⊤ : Submodule ℂ (Fin n → ℂ)) * (4 * (Real.sqrt ϖ * a * j)) := by
    refine late_trace Φ hinj _ _ (fun _ => Submodule.mem_top) _ (fun p _ hp => ?_)
    have e : (toC (1 - P) * J * M) *ᵥ p = toC (1 - P) *ᵥ (J *ᵥ (M *ᵥ p)) := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rw [e]
    exact (hdual p hp).2
  have hρr : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (toC P))) ≤ r :=
    (late_rank P hPP).le.trans hr
  have hρn : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (toC P))) ≤ n :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)
  rw [finrank_top, Module.finrank_fin_fun] at hQ1
  rw [htr]
  refine (norm_add_le _ _).trans ((add_le_add hP1 hQ1).trans ?_)
  have hs0 : 0 ≤ Real.sqrt ϖ * a * j := by
    rw [hs]
    exact (Real.exp_pos _).le
  have h1 : (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (toC P))) : ℝ) ≤ r := by
    exact_mod_cast hρr
  have h2 : (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (toC P))) : ℝ) ≤ n := by
    exact_mod_cast hρn
  have h3 := mul_le_mul_of_nonneg_right h2 hs0
  nlinarith

end AndersonEdge
