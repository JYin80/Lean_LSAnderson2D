module

public import AndersonEdge.Lists.ListDrift
public import AndersonEdge.Stage.JoinRest
public import Anderson2D.Source.PairJoin

/-!
# The charge of a list at a join (§20.1 [sub:closure-3], §20.2 [sub:closure-4])
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.CommonJump Anderson2D.Stage
open Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Complex vectors and the operator norm -/

section Complex

open scoped Matrix.Norms.L2Operator

variable {β γ : Type*} [Fintype β] [Fintype γ]

/-- `Σ ‖(Av)_i‖² ≤ ‖A‖² Σ ‖v_j‖²` for the operator norm. -/
private theorem listJoin_sum_le [DecidableEq γ] (A : Matrix β γ ℂ) (v : γ → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- An operator norm bound from the quadratic bound `Σ ‖(Av)_i‖² ≤ c² Σ ‖v_j‖²`. -/
private theorem listJoin_opNorm_le [DecidableEq γ] {A : Matrix β γ ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : γ → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- `Σ ‖y_i‖² = Σ (Re y_i)² + Σ (Im y_i)²`. -/
private theorem listJoin_split (y : β → ℂ) :
    ∑ i, ‖y i‖ ^ 2 = (∑ i, (y i).re ^ 2) + ∑ i, (y i).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A real quadratic bound `Σ (Mu)_i² ≤ c Σ u_j²` holds for complex vectors. -/
private theorem listJoin_of_real {M : Matrix β γ ℝ} {c : ℝ}
    (h : ∀ u : γ → ℝ, ∑ i, (M *ᵥ u) i ^ 2 ≤ c * ∑ j, u j ^ 2) (v : γ → ℂ) :
    ∑ i, ‖(M.map Complex.ofReal *ᵥ v) i‖ ^ 2 ≤ c * ∑ j, ‖v j‖ ^ 2 := by
  have hre : ∀ i, (M.map Complex.ofReal *ᵥ v) i =
      ((M *ᵥ fun j => (v j).re) i : ℂ) + ((M *ᵥ fun j => (v j).im) i : ℂ) * Complex.I := by
    intro i
    simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (v j)]
    ring
  rw [listJoin_split, listJoin_split]
  have h1 := h fun j => (v j).re
  have h2 := h fun j => (v j).im
  simp only [hre, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  linarith

/-- The squared norm of row `x` of `A` is the squared norm of `A* e_x`. -/
private theorem listJoin_row [DecidableEq β] (A : Matrix β γ ℂ) (x : β) :
    ∑ j, ‖A x j‖ ^ 2 = ∑ j, ‖(Aᴴ *ᵥ Pi.single x 1) j‖ ^ 2 := by
  rw [mulVec_single_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [col_apply, conjTranspose_apply]

omit [Fintype β] [Fintype γ] in
/-- The adjoint of a real matrix is its transpose. -/
private theorem listJoin_conjTranspose_map (A : Matrix β γ ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply]

omit [Fintype β] in
/-- `ofReal` commutes with matrix products. -/
private theorem listJoin_map_mul {δ : Type*} (A : Matrix β γ ℝ) (B : Matrix γ δ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The form `Σ ‖(Mv)_x‖²` of a matrix with the real Gram `G = M*M`. -/
private theorem listJoin_quad {M : Matrix β γ ℂ} {G : Matrix γ γ ℝ}
    (h : Mᴴ * M = G.map Complex.ofReal) (v : γ → ℂ) :
    ∑ x, ‖(M *ᵥ v) x‖ ^ 2 = (fun j => (v j).re) ⬝ᵥ (G *ᵥ fun j => (v j).re) +
      (fun j => (v j).im) ⬝ᵥ (G *ᵥ fun j => (v j).im) := by
  have h1 : ((∑ x, ‖(M *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h2
  rw [h2]
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, map_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

omit [Fintype β] in
/-- The squared norm of row `x` of `MA` is `(M AAᵀ M*)_xx`. -/
private theorem listJoin_row_form {δ : Type*} [Fintype δ] (M : Matrix β γ ℂ)
    (A : Matrix γ δ ℝ) (x : β) :
    ((∑ j, ‖(M * A.map Complex.ofReal) x j‖ ^ 2 : ℝ) : ℂ) =
      (M * (A * Aᵀ).map Complex.ofReal * Mᴴ) x x := by
  have h : M * (A * Aᵀ).map Complex.ofReal * Mᴴ =
      (M * A.map Complex.ofReal) * (M * A.map Complex.ofReal)ᴴ := by
    rw [conjTranspose_mul, listJoin_conjTranspose_map, listJoin_map_mul]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
  push_cast
  rfl

end Complex

/-! ### Real symmetric matrices and projections -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {kk : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- A real symmetric matrix is Hermitian. -/
private theorem listJoin_herm {M : Matrix ι ι ℝ} (hM : M.IsSymm) : M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hM

omit [Fintype ι] [DecidableEq ι] in
/-- A real Hermitian matrix is symmetric. -/
private theorem listJoin_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : M.IsSymm := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hM; exact hM

/-- Every function is continuous on the spectrum of a matrix. -/
private theorem listJoin_cont (M : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) :=
  (Matrix.finite_real_spectrum (A := M)).continuousOn f

/-- `f(B)` is positive semidefinite for `f ≥ 0`. -/
private theorem listJoin_psd (B : Matrix ι ι ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    (cfc f B).PosSemidef := by
  have h := cfc_mul (fun t => √(f t)) (fun t => √(f t)) B (listJoin_cont B _) (listJoin_cont B _)
  simp only [Real.mul_self_sqrt (hf _)] at h
  have h2 := posSemidef_conjTranspose_mul_self (cfc (fun t => √(f t)) B)
  rwa [conjTranspose_eq_transpose_of_trivial,
    (listJoin_symm (cfc_predicate (fun t => √(f t)) B)).eq, ← h] at h2

/-- `Σ (Mu)_x² = u · (Mᵀ M u)`. -/
private theorem listJoin_sum_sq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix β α ℝ)
    (u : α → ℝ) : ∑ x, (M *ᵥ u) x ^ 2 = u ⬝ᵥ ((Mᵀ * M) *ᵥ u) := by
  have h : ∑ x, (M *ᵥ u) x ^ 2 = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by simp only [dotProduct, sq]
  rw [h, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]

/-- The form of `VᵀAV` at `v` is the form of `A` at `Vv`. -/
private theorem listJoin_form {α β : Type*} [Fintype α] [Fintype β] (V : Matrix β α ℝ)
    (A : Matrix β β ℝ) (v : α → ℝ) : v ⬝ᵥ ((Vᵀ * A * V) *ᵥ v) = (V *ᵥ v) ⬝ᵥ (A *ᵥ (V *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

/-- `|C|^{.51}` is symmetric, its square is `|C|^{1.02}`, which is positive semidefinite, and its
norm is at most one. -/
private theorem listJoin_half {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    (dpow 0.51 L)ᵀ = dpow 0.51 L ∧ dpow 0.51 L * dpow 0.51 L = dpow 1.02 L ∧
      (dpow 1.02 L).PosSemidef ∧
      ∀ u : ι → ℝ, ∑ x, (dpow 0.51 L *ᵥ u) x ^ 2 ≤ 1 * ∑ x, u x ^ 2 := by
  have hs : (dpow 0.51 L)ᵀ = dpow 0.51 L := listJoin_symm (cfc_predicate _ L)
  have hH : dpow 0.51 L * dpow 0.51 L = dpow 1.02 L := by
    unfold dpow
    rw [← cfc_mul _ _ L (listJoin_cont L _) (listJoin_cont L _)]
    refine cfc_congr fun t _ => ?_
    change (1 + t ^ 2) ^ (-(0.51 : ℝ) / 2) * (1 + t ^ 2) ^ (-(0.51 : ℝ) / 2) = _
    rw [← Real.rpow_add (by positivity)]
    norm_num
  refine ⟨hs, hH, listJoin_psd L fun t => by positivity, fun u => ?_⟩
  have hsq : ∑ x, u x ^ 2 = u ⬝ᵥ u := by simp only [dotProduct, sq]
  rw [listJoin_sum_sq, hs, hH, one_mul, hsq]
  have h1 : (1 - dpow 1.02 L).PosSemidef := by
    have h2 : 1 - dpow 1.02 L = cfc (fun t : ℝ => 1 - (1 + t ^ 2) ^ (-(1.02 : ℝ) / 2)) L := by
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) _ L (listJoin_cont L _) (listJoin_cont L _),
        cfc_const_one ℝ L (show IsSelfAdjoint L from listJoin_herm hL)]
      rfl
    rw [h2]
    refine listJoin_psd L fun t => sub_nonneg.2 ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num)
  have h3 := h1.dotProduct_mulVec_nonneg u
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h3
  linarith

/-- The rank of an idempotent matrix is its trace. -/
private theorem listJoin_rank {M : Matrix (Fin kk) (Fin kk) ℝ} (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' M)) (Matrix.toLin' M) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by
      rintro x ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h]⟩
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]

/-- The low spectral projection `E = 1(A ≤ τ)` of a positive `A` with `AP = A` commutes with the
orthogonal projection `P`, and `PE` is an orthogonal projection below `P` with `τ(rank P −
rank PE) ≤ Tr A` on which the form of `A` is at most `τ`. -/
private theorem listJoin_cut {A P : Matrix (Fin kk) (Fin kk) ℝ} (hA : A.PosSemidef)
    (hP : IsOrthProj P) (hAP : A * P = A) {τ : ℝ} (hτ : 0 < τ) :
    IsOrthProj (P * lowProj τ A) ∧ P * (P * lowProj τ A) = P * lowProj τ A ∧
      τ * ((P.rank : ℝ) - ((P * lowProj τ A).rank : ℝ)) ≤ A.trace ∧
      ∀ u : Fin kk → ℝ, u ⬝ᵥ (((P * lowProj τ A)ᵀ * A * (P * lowProj τ A)) *ᵥ u) ≤
        τ * ∑ x, u x ^ 2 := by
  have hAs : A.IsSymm := listJoin_symm hA.isHermitian
  have hPA : P * A = A := by
    have h := congrArg transpose hAP
    rwa [transpose_mul, hAs.eq, hP.1.eq] at h
  obtain ⟨hEs, hEE, hEr, hEf⟩ := lowProj_spec hA hτ
  have hcom : lowProj τ A * P = P * lowProj τ A := by
    have h : Commute A P := by
      change A * P = P * A
      rw [hAP, hPA]
    exact (h.cfc_real _).eq
  set E := lowProj τ A with hE
  have hker : (1 - E) * P = 1 - E := by
    have h1 : 1 - E = cfc (fun t : ℝ => if t ≤ τ then (0 : ℝ) else t⁻¹) A * A := by
      have h2 : 1 - E = cfc (fun t : ℝ => 1 - if t ≤ τ then (1 : ℝ) else 0) A := by
        rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) _ A (listJoin_cont A _) (listJoin_cont A _),
          cfc_const_one ℝ A (show IsSelfAdjoint A from hA.isHermitian)]
        rfl
      have h3 := cfc_mul (fun t : ℝ => if t ≤ τ then (0 : ℝ) else t⁻¹) (fun t => t) A
        (listJoin_cont A _) (listJoin_cont A _)
      rw [cfc_id' ℝ A (show IsSelfAdjoint A from hA.isHermitian)] at h3
      rw [h2, ← h3]
      refine cfc_congr fun t _ => ?_
      by_cases h : t ≤ τ
      · simp [h]
      · have ht : t ≠ 0 := (hτ.trans (not_le.1 h)).ne'
        simp [h, ht]
    rw [h1, Matrix.mul_assoc, hAP]
  have hidem : P * E * (P * E) = P * E := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc E P E, hcom, Matrix.mul_assoc P E E, hEE,
      ← Matrix.mul_assoc, hP.2]
  refine ⟨⟨?_, hidem⟩, by rw [← Matrix.mul_assoc, hP.2], ?_, fun u => ?_⟩
  · rw [IsSymm, transpose_mul, hEs.eq, hP.1.eq, hcom]
  · have hI : (1 - E) * (1 - E) = 1 - E := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hEE, sub_self, sub_zero]
    have h1 : P - P * E = 1 - E := by
      rw [← hcom, ← hker, sub_mul, one_mul]
    rw [listJoin_rank hP.2, listJoin_rank hidem, ← trace_sub, h1, ← listJoin_rank hI]
    exact hEr
  · have h1 : (P * E)ᵀ * A * (P * E) = E * A * E := by
      rw [transpose_mul, hEs.eq, hP.1.eq, Matrix.mul_assoc E P A, hPA, ← Matrix.mul_assoc _ P E,
        Matrix.mul_assoc E A P, hAP]
    rw [h1]
    exact hEf u

/-- An orthonormal frame `V` of the range of a real orthogonal projection, `VVᵀ = P`. -/
private theorem listJoin_frame {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) :
    ∃ (m : ℕ) (V : Matrix (Fin kk) (Fin m) ℝ), Vᵀ * V = 1 ∧ V * Vᵀ = P ∧ m ≤ kk := by
  have hA : P.IsHermitian := listJoin_herm hP.1
  obtain ⟨U, lam, h1, h2⟩ : ∃ (U : Matrix (Fin kk) (Fin kk) ℝ) (lam : Fin kk → ℝ),
      Uᵀ * U = 1 ∧ P = U * diagonal lam * Uᵀ := by
    have hU := hA.eigenvectorUnitary.property
    refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_⟩
    · have h := Unitary.star_mul_self_of_mem hU
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    · have h := hA.cfc_eq id
      rw [cfc_id (R := ℝ) P (by exact hA), Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
      exact h
  have hlam : ∀ i, lam i = 0 ∨ lam i = 1 := by
    have hD : Uᵀ * P * U = diagonal lam := by
      rw [h2]
      simp only [Matrix.mul_assoc]
      rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    have hDD : diagonal lam * diagonal lam = diagonal lam := by
      have hUU : U * Uᵀ = 1 := mul_eq_one_comm.1 h1
      conv_rhs => rw [← hD, ← hP.2]
      rw [← hD]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
    intro i
    have h := congrFun (congrFun hDD i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
    have h0 : lam i * (lam i - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card {i // lam i = 1}) ≃ {i // lam i = 1}, True :=
    ⟨(Fintype.equivFin _).symm, trivial⟩
  have hinj : Function.Injective fun j => (e j).val := fun a b h =>
    e.injective (Subtype.val_injective h)
  refine ⟨_, U.submatrix id fun j => (e j).val, ?_, ?_,
    (Fintype.card_subtype_le _).trans (Fintype.card_fin kk).le⟩
  · have h : (U.submatrix id fun j => (e j).val)ᵀ * (U.submatrix id fun j => (e j).val) =
        (Uᵀ * U).submatrix (fun j => (e j).val) fun j => (e j).val := by
      ext a b
      simp [Matrix.mul_apply]
    rw [h, h1, submatrix_one _ hinj]
  · rw [h2]
    ext x z
    have h : ∑ j, U x (e j).val * U z (e j).val = ∑ i, U x i * lam i * U z i := by
      rw [Equiv.sum_comp e fun i : {i // lam i = 1} => U x i.val * U z i.val,
        ← Finset.sum_subtype (Finset.univ.filter fun i => lam i = 1) (by simp)
          fun i => U x i * U z i, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hlam i with h | h <;> simp [h]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [submatrix_apply, id_eq, transpose_apply, mul_diagonal]
    exact h

end Spectral

/-! ### The output of a source at a positive solution -/

section Source

variable {kk : ℕ}

/-- The root identity `C⁻¹ = L − i` forces `C` to be invertible. -/
private theorem listJoin_unit {d : RespData l} (hd : SrcRoot d) : IsUnit d.C.det := by
  obtain ⟨-, -, -, -, -, hroot⟩ := hd
  by_contra hn
  rw [Matrix.nonsing_inv_apply_not_isUnit d.C hn] at hroot
  obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
  have := congrArg (fun M => (M x x).im) hroot
  simp at this

/-- The Ward identity `Im C = C*C` entrywise, for a positive solution. -/
private theorem listJoin_ward {d : RespData l} (hd : SrcRoot d) :
    (d.C.map Complex.im).map Complex.ofReal = d.Cᴴ * d.C := by
  have hu : IsUnit d.C.det := listJoin_unit hd
  obtain ⟨-, -, -, -, hL, hroot⟩ := hd
  set M := d.C with hM
  set A : Matrix (Site l) (Site l) ℂ := (realL d).map Complex.ofReal with hA
  have huH : IsUnit Mᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_star.2 hu
  have hAH : Aᴴ = A := by rw [hA, listJoin_conjTranspose_map, hL.eq]
  have hMH : (Mᴴ)⁻¹ = A + Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [← conjTranspose_nonsing_inv, hroot, conjTranspose_sub, hAH, conjTranspose_smul,
      conjTranspose_one]
    simp [sub_eq_add_neg]
  have hMT : Mᵀ = M := by
    have h1 : (M⁻¹)ᵀ = M⁻¹ := by
      rw [hroot, transpose_sub, transpose_smul, transpose_one, hA, ← transpose_map, hL.eq]
    rw [transpose_nonsing_inv] at h1
    have h2 := congrArg Inv.inv h1
    rwa [nonsing_inv_nonsing_inv _ hu, nonsing_inv_nonsing_inv _ (by rwa [det_transpose])] at h2
  have key : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M) := by
    have h1 : M - Mᴴ = Mᴴ * ((Mᴴ)⁻¹ - M⁻¹) * M := by
      rw [Matrix.mul_sub, Matrix.sub_mul, mul_nonsing_inv _ huH, Matrix.one_mul,
        Matrix.mul_assoc Mᴴ M⁻¹, nonsing_inv_mul _ hu, Matrix.mul_one]
    have h2 : (Mᴴ)⁻¹ - M⁻¹ = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hMH, hroot, add_sub_sub_cancel, ← add_smul, two_mul]
    rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  ext x z
  have hxz := congrFun (congrFun key x) z
  have hT : M z x = M x z := congrFun (congrFun hMT x) z
  rw [Matrix.sub_apply, conjTranspose_apply, hT, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, Complex.sub_conj] at hxz
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
  refine mul_left_cancel₀ h2I ?_
  rw [← hxz, map_apply, map_apply]
  push_cast
  ring

/-- `C = RGR` entrywise with `R = diag √(βy)`. -/
private theorem listJoin_C {d : RespData l} (hβ : 0 < d.β) (x z : Site l) :
    d.C x z = ((√(d.β * d.y x) : ℝ) : ℂ) * d.G x z * ((√(d.β * d.y z) : ℝ) : ℂ) := by
  rw [RespData.C, of_apply, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  have h : ((√d.β : ℝ) : ℂ) * ((√d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  push_cast
  linear_combination (-(((√(d.y x) : ℝ) : ℂ) * d.G x z * ((√(d.y z) : ℝ) : ℂ))) * h

/-- `U = RGS = C(R⁻¹S)`. -/
private theorem listJoin_U {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    srcU d S = d.C * (diagonal (jumpRinv d) * S).map Complex.ofReal := by
  obtain ⟨-, hβ, hy, -, -, -⟩ := hd
  ext x j
  rw [srcU, Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : ((√(d.β * d.y z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy z))).ne'
  rw [listJoin_C hβ, map_apply, map_apply, diagonal_mul, jumpRinv]
  push_cast
  field_simp

/-- The Gram of a source is `U*U`. -/
private theorem listJoin_gram {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcU d S)ᴴ * srcU d S = (srcGram d S).map Complex.ofReal := by
  have h1 : srcGram d S =
      (diagonal (jumpRinv d) * S)ᵀ * d.C.map Complex.im * (diagonal (jumpRinv d) * S) := by
    obtain ⟨-, hβ, hy, -, -, -⟩ := hd
    have h2 : d.G.map Complex.im =
        diagonal (jumpRinv d) * d.C.map Complex.im * diagonal (jumpRinv d) := by
      ext x z
      have hz : √(d.β * d.y z) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy z))).ne'
      have hx : √(d.β * d.y x) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
      rw [mul_diagonal, diagonal_mul, map_apply, map_apply, listJoin_C hβ, jumpRinv, jumpRinv,
        Complex.im_mul_ofReal, Complex.im_ofReal_mul]
      field_simp
    rw [srcGram, h2, transpose_mul, diagonal_transpose]
    simp only [Matrix.mul_assoc]
  refine Eq.symm ?_
  rw [h1, listJoin_U hd, conjTranspose_mul, listJoin_conjTranspose_map, listJoin_map_mul,
    listJoin_map_mul, listJoin_ward hd]
  simp only [Matrix.mul_assoc]

/-- The Gram of a source is symmetric. -/
private theorem listJoin_gram_symm {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) : (srcGram d S).IsSymm := by
  refine Matrix.map_injective Complex.ofReal_injective ?_
  change (srcGram d S)ᵀ.map Complex.ofReal = (srcGram d S).map Complex.ofReal
  rw [← listJoin_conjTranspose_map, ← listJoin_gram hd, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- Real right multiplication acts on the output. -/
private theorem listJoin_U_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (M : Matrix (Fin kk) (Fin kk) ℝ) :
    srcU d (S * M) = srcU d S * M.map Complex.ofReal := by
  rw [srcU, srcU, listJoin_map_mul]
  simp only [Matrix.mul_assoc]

/-- Real right multiplication acts on the Gram. -/
private theorem listJoin_gram_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (M : Matrix (Fin kk) (Fin kk) ℝ) : srcGram d (S * M) = Mᵀ * srcGram d S * M := by
  rw [srcGram, srcGram, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The correction `E = |C|^{.51}FX` with `‖X‖² ≤ τ`, `‖F‖ ≤ ε`, `|C|^{1.02}_xx ≤ C₇w_x`: for
`ζ = ε√τ`, `‖E‖ ≤ ζ` and `‖E_x‖² ≤ C₇ζ²w_x`. -/
private theorem listJoin_corr {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm) {F : Matrix ι ι ℂ}
    {X : Matrix ι γ ℝ} {w : ι → ℝ} {C₇ τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (h𝔥 : ∀ x, dpow 1.02 L x x ≤ C₇ * w x)
    (hF : ∀ f : ι → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ ε ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (hX : ∀ v : γ → ℝ, ∑ x, (X *ᵥ v) x ^ 2 ≤ τ * ∑ j, v j ^ 2) :
    (∀ v : γ → ℂ, ∑ x, ‖(((dpow 0.51 L).map Complex.ofReal * F * X.map Complex.ofReal) *ᵥ v)
      x‖ ^ 2 ≤ (ε * √τ) ^ 2 * ∑ j, ‖v j‖ ^ 2) ∧
    ∀ x, ∑ j, ‖((dpow 0.51 L).map Complex.ofReal * F * X.map Complex.ofReal) x j‖ ^ 2 ≤
      C₇ * (ε * √τ) ^ 2 * w x := by
  classical
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨hHt, hHH, -, hHn⟩ := listJoin_half hL
  set H := dpow 0.51 L with hHdef
  set Hc : Matrix ι ι ℂ := H.map Complex.ofReal with hHcdef
  set Xc : Matrix ι γ ℂ := X.map Complex.ofReal with hXcdef
  have hζ2 : (ε * √τ) ^ 2 = ε ^ 2 * τ := by rw [mul_pow, Real.sq_sqrt hτ.le]
  have hXq : ∀ v : γ → ℂ, ∑ x, ‖(Xc *ᵥ v) x‖ ^ 2 ≤ τ * ∑ j, ‖v j‖ ^ 2 :=
    fun v => listJoin_of_real hX v
  constructor
  · intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    calc ∑ x, ‖(Hc *ᵥ (F *ᵥ (Xc *ᵥ v))) x‖ ^ 2 ≤ 1 * ∑ x, ‖(F *ᵥ (Xc *ᵥ v)) x‖ ^ 2 :=
          listJoin_of_real hHn _
      _ ≤ 1 * (ε ^ 2 * ∑ x, ‖(Xc *ᵥ v) x‖ ^ 2) := by gcongr; exact hF _
      _ ≤ 1 * (ε ^ 2 * (τ * ∑ j, ‖v j‖ ^ 2)) := by gcongr; exact hXq v
      _ = (ε * √τ) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by rw [hζ2]; ring
  · intro x
    open scoped Matrix.Norms.L2Operator in
    have hXn : ‖Xc‖ ≤ √τ :=
      listJoin_opNorm_le (Real.sqrt_nonneg _) fun v => by rw [Real.sq_sqrt hτ.le]; exact hXq v
    open scoped Matrix.Norms.L2Operator in
    have hFn : ‖F‖ ≤ ε := listJoin_opNorm_le hε hF
    have hHc : ∑ j, ‖(Hcᴴ *ᵥ Pi.single x 1) j‖ ^ 2 = dpow 1.02 L x x := by
      rw [← listJoin_row, ← hHH, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : H j x = H x j := congrFun (congrFun hHt x) j
      rw [hHcdef, map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, h1, sq]
    open scoped Matrix.Norms.L2Operator in
    rw [listJoin_row, conjTranspose_mul, conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    open scoped Matrix.Norms.L2Operator in
    calc ∑ j, ‖(Xcᴴ *ᵥ (Fᴴ *ᵥ (Hcᴴ *ᵥ Pi.single x 1))) j‖ ^ 2
        ≤ ‖Xcᴴ‖ ^ 2 * ∑ j, ‖(Fᴴ *ᵥ (Hcᴴ *ᵥ Pi.single x 1)) j‖ ^ 2 := listJoin_sum_le _ _
      _ ≤ ‖Xcᴴ‖ ^ 2 * (‖Fᴴ‖ ^ 2 * ∑ j, ‖(Hcᴴ *ᵥ Pi.single x 1) j‖ ^ 2) := by
          gcongr
          exact listJoin_sum_le _ _
      _ ≤ τ * (ε ^ 2 * dpow 1.02 L x x) := by
          rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, hHc]
          have h0 : 0 ≤ dpow 1.02 L x x := by
            rw [← hHc]
            exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h1 : ‖Xc‖ ^ 2 ≤ τ := by
            rw [← Real.sq_sqrt hτ.le]
            exact pow_le_pow_left₀ (norm_nonneg _) hXn 2
          have h2 : ‖F‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFn 2
          gcongr
      _ ≤ τ * (ε ^ 2 * (C₇ * w x)) := by gcongr; exact h𝔥 x
      _ = C₇ * (ε * √τ) ^ 2 * w x := by rw [hζ2]; ring

/-- The output at the new state: `U' = diag(r)(U + |C|^{.51}F|C|^{.51}R⁻¹S)` and the new weights
`Kc'_x = r_x⁴Kc_x`, from the sandwich of (20.1) [eq:W23]. -/
private theorem listJoin_out {d d' : RespData l} (hd : SrcRoot d) (hd' : SrcRoot d')
    (S : Matrix (Site l) (Fin kk) ℝ) {u : Site l → ℂ} {F : Matrix (Site l) (Site l) ℂ}
    (hβ : d'.β = d.β) (hr : ∀ x, 0 < √(1 + (u x).im))
    (hν : d'.ν = fun x => d.ν x + (d.y x : ℂ) * u x)
    (hC : d'.C = diagonal (fun x => ((√(1 + (u x).im) : ℝ) : ℂ)) *
      (d.C + (dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d)).map Complex.ofReal) *
      diagonal (fun x => ((√(1 + (u x).im) : ℝ) : ℂ))) :
    srcU d' S = diagonal (fun x => ((√(1 + (u x).im) : ℝ) : ℂ)) *
      (srcU d S + (dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d) * (diagonal (jumpRinv d) * S)).map Complex.ofReal) ∧
    jumpW d' = fun x => √(1 + (u x).im) ^ 4 * jumpW d x := by
  have hy' : ∀ x, d'.y x = d.y x * √(1 + (u x).im) ^ 2 := fun x => by
    rw [Real.sq_sqrt (Real.sqrt_pos.1 (hr x)).le, mul_add, mul_one]
    simp only [RespData.y, hν, Complex.add_im, Complex.im_ofReal_mul]
  constructor
  · have hR : diagonal (fun x => √(1 + (u x).im)) * (diagonal (jumpRinv d') * S) =
        diagonal (jumpRinv d) * S := by
      rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
      congr 2
      funext x
      have h1 : √(d'.β * d'.y x) = √(d.β * d.y x) * √(1 + (u x).im) := by
        rw [hβ, hy', ← mul_assoc, Real.sqrt_mul (mul_pos hd.2.1 (hd.2.2.1 x)).le,
          Real.sqrt_sq (hr x).le]
      rw [jumpRinv, jumpRinv, h1, mul_inv, mul_left_comm, mul_inv_cancel₀ (hr x).ne', mul_one]
    have hD : diagonal (fun x => ((√(1 + (u x).im) : ℝ) : ℂ)) =
        (diagonal (fun x => √(1 + (u x).im))).map Complex.ofReal := by
      rw [diagonal_map Complex.ofReal_zero]
    rw [listJoin_U hd', hC, listJoin_U hd, listJoin_map_mul (dpow 0.51 (realL d))]
    nth_rewrite 2 [hD]
    rw [Matrix.mul_assoc, ← listJoin_map_mul, hR]
    simp only [Matrix.mul_assoc, Matrix.add_mul]
  · funext x
    rw [jumpW, jumpW, hβ, hy']
    ring

/-- `F = k·F_k` with the fourth charge `F_k` of the rows of `U` with the weights `Kc`. -/
private theorem listJoin_F {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (hkk : 1 ≤ kk) : listF d S = kk * fourth (srcU d S) (jumpW d) kk := by
  have hm := hd.1.ne'
  have hk : (kk : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [listF, srcI, fourth, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : jumpW d x ≠ 0 := (mul_pos hd.2.1 (pow_pos (hd.2.2.1 x) 2)).ne'
  have hc : d.mass x = jumpW d x / d.m := by
    rw [RespData.mass, RespData.h, jumpW]; ring
  rw [srcPhi, hc]
  field_simp

end Source

/-! ### The charge at a join -/

/-- The convexity bound `sᵀHs ≤ max_x H_xx` for a positive `H` and a probability vector `s`. -/
private theorem listJoin_convex {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.PosSemidef) {K : ℝ} (hK : ∀ x, H x x ≤ K) {s : ι → ℝ} (h0 : ∀ x, 0 ≤ s x)
    (h1 : ∑ x, s x = 1) : ∑ x, ∑ z, s x * H x z * s z ≤ K := by
  classical
  have h2 : ∀ x z, H x z + H z x ≤ 2 * K := fun x z => by
    have h := hH.dotProduct_mulVec_nonneg (Pi.single x 1 - Pi.single z 1)
    rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h
    simp only [single_dotProduct, mulVec_single_one, one_mul, col_apply] at h
    linarith [hK x, hK z]
  have h3 : 2 * ∑ x, ∑ z, s x * H x z * s z ≤ 2 * K := by
    have h4 : 2 * ∑ x, ∑ z, s x * H x z * s z =
        ∑ x, ∑ z, s x * s z * (H x z + H z x) := by
      have h5 : ∑ x, ∑ z, s x * H x z * s z = ∑ x, ∑ z, s x * s z * H z x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
      rw [two_mul]
      nth_rewrite 2 [h5]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h4]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (h2 x z) (mul_nonneg (h0 x) (h0 z))).trans_eq ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one, one_mul]
  linarith

/-- The trace of §20.2 [sub:closure-4] on probability columns, by convexity: for a positive
semidefinite `𝔥` with `𝔥_xx ≤ C₇Kc_x` and `y ≤ 2`, `Tr Sᵗ(R⁻¹𝔥R⁻¹)S ≤ 2C₇bk` for a source of
`S₀`. -/
theorem listJoin_trace {kk : ℕ} {d : RespData l} (hd : SrcRoot d) (hy : ∀ x, d.y x ≤ 2)
    {𝔥 : Matrix (Site l) (Site l) ℝ} (h𝔥 : 𝔥.PosSemidef) {C₇ : ℝ}
    (hdiag : ∀ x, 𝔥 x x ≤ C₇ * jumpW d x) {S₀ : Matrix (Site l) (Fin kk) ℝ}
    (h0 : ∀ x i, 0 ≤ S₀ x i) (h1 : ∀ i, ∑ x, S₀ x i = 1) {b : ℝ} (hb : 0 ≤ b) {q : Src l kk}
    (hq : ListSrc S₀ b q) :
    ((diagonal (jumpRinv d) * q.1)ᵀ * 𝔥 * (diagonal (jumpRinv d) * q.1)).trace ≤
      2 * C₇ * b * kk := by
  obtain ⟨-, B, hq1, -, hB⟩ := hq
  obtain ⟨-, hβ, hy0, -, -, -⟩ := hd
  set H := diagonal (jumpRinv d) * 𝔥 * diagonal (jumpRinv d) with hHdef
  have hH : H.PosSemidef := by
    have h := h𝔥.mul_mul_conjTranspose_same (diagonal (jumpRinv d))
    rwa [conjTranspose_eq_transpose_of_trivial, diagonal_transpose] at h
  have hM : (S₀ᵀ * H * S₀).PosSemidef := by
    have h := hH.conjTranspose_mul_mul_same S₀
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have he : (diagonal (jumpRinv d) * q.1)ᵀ * 𝔥 * (diagonal (jumpRinv d) * q.1) =
      Bᵀ * (S₀ᵀ * H * S₀) * B := by
    rw [hq1, hHdef]
    simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  have htr := trace_support_le hM B Finset.univ (fun x hx => absurd (Finset.mem_univ x) hx)
    (s := √b) (by simpa only [Real.sq_sqrt hb] using hB)
  rw [Real.sq_sqrt hb] at htr
  have hC₇ : 0 ≤ C₇ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have h := h𝔥.diag_nonneg.trans (hdiag x)
    exact nonneg_of_mul_nonneg_left h (mul_pos hβ (pow_pos (hy0 x) 2))
  have hHd : ∀ x, H x x ≤ 2 * C₇ := fun x => by
    have hby : 0 < d.β * d.y x := mul_pos hβ (hy0 x)
    have hinv : jumpRinv d x * jumpRinv d x = (d.β * d.y x)⁻¹ := by
      rw [jumpRinv, ← mul_inv, Real.mul_self_sqrt hby.le]
    have h4 : (d.β * d.y x)⁻¹ * jumpW d x = d.y x := by
      have := hβ.ne'
      have := (hy0 x).ne'
      rw [jumpW]
      field_simp
    rw [hHdef, mul_diagonal, diagonal_mul]
    calc jumpRinv d x * 𝔥 x x * jumpRinv d x
        = (d.β * d.y x)⁻¹ * 𝔥 x x := by rw [← hinv]; ring
      _ ≤ (d.β * d.y x)⁻¹ * (C₇ * jumpW d x) :=
          mul_le_mul_of_nonneg_left (hdiag x) (inv_nonneg.2 hby.le)
      _ = C₇ * d.y x := by rw [mul_left_comm, h4]
      _ ≤ 2 * C₇ := by nlinarith [hy x]
  have hcol : ∀ i, (S₀ᵀ * H * S₀) i i ≤ 2 * C₇ := fun i => by
    have h : (S₀ᵀ * H * S₀) i i = ∑ x, ∑ z, S₀ x i * H x z * S₀ z i := by
      rw [Matrix.mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    rw [h]
    exact listJoin_convex hH hHd (fun x => h0 x i) (h1 i)
  rw [he]
  refine htr.trans ?_
  calc b * ∑ i, (S₀ᵀ * H * S₀) i i ≤ b * ∑ _i : Fin kk, 2 * C₇ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcol i) hb
    _ = 2 * C₇ * b * kk := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The join of the charge (§20.2 [sub:closure-4]) for a source of probability columns: with the
sandwich of (20.1) [eq:W23] at width one, `‖F₁‖ ≤ ε`, the restriction at `τ` and `ζ = ε√τ`, the new
source is again a source of `S₀`, has Gram the identity on its range, loses at most `4C₇bk/τ`
directions, and the fourth roots of the charge satisfy the triangle inequality with the error
`Ck^{1/4}ζ`. -/
theorem listJoin_pair (C₇ : ℝ) (hC₇ : 1 ≤ C₇) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (d d' : RespData l) (S₀ : Matrix (Site l) (Fin kk) ℝ)
      (q : Src l kk) (b θ τ ε : ℝ), 1 ≤ kk → SrcRoot d → SrcRoot d' →
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) → (∀ x, dpow 1.02 (realL d) x x ≤ C₇ * jumpW d x) →
    (∀ x i, 0 ≤ S₀ x i) → (∀ i, ∑ x, S₀ x i = 1) → 0 < τ → 0 ≤ ε →
    C * (ε * Real.sqrt τ) ≤ 1 / 4 → JumpSand d d' ε (ε * Real.sqrt τ) → 0 ≤ b → 0 ≤ θ → θ ≤ 1 / 4 →
    ListSrc S₀ b q →
    (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤ θ * ∑ j, (q.2 *ᵥ v) j ^ 2) →
    let q' := srcJoin τ d d' q
    let ζ := ε * Real.sqrt τ
    ListSrc S₀ (b * (1 + C * (θ + ζ)) ^ 2) q' ∧ srcGram d' q'.1 = q'.2 ∧
      listF d' q'.1 ≤ ((1 + C * (θ + ζ)) *
        (listF d q.1 ^ (1 / 4 : ℝ) + C * (kk : ℝ) ^ (1 / 4 : ℝ) * ζ)) ^ 4 ∧
      (q.2.rank : ℝ) - 4 * C₇ * b * kk / τ ≤ q'.2.rank := by
  obtain ⟨Cs, hCs, hsn⟩ := source_normalize C₇
  refine ⟨max 1 Cs, le_max_left _ _, ?_⟩
  intro l _ kk d d' S₀ q b θ τ ε hkk hd hd' hy h𝔥 h0 h1 hτ hε hCζ hsand hb hθ0 hθ hq hgram q' ζ
  have htr := listJoin_trace (𝔥 := dpow 1.02 (realL d)) hd (fun x => (hy x).2)
    (listJoin_half hd.2.2.2.2.1).2.2.1 h𝔥 h0 h1 hb hq
  obtain ⟨S, P⟩ := q
  obtain ⟨hP, B, hSB, hBP, hB⟩ := hq
  dsimp only at hP hSB hBP hgram htr ⊢
  have hSP : S * P = S := by rw [hSB, Matrix.mul_assoc, hBP]
  obtain ⟨u, F, -, hβ, hr, hr1, hF, hν, hC⟩ := hsand
  have hζ0 : 0 ≤ ζ := mul_nonneg hε (Real.sqrt_nonneg _)
  have hCsζ : Cs * ζ ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hζ0).trans hCζ
  have hL : (realL d).IsSymm := hd.2.2.2.2.1
  have hw : ∀ x, 0 < jumpW d x := fun x => mul_pos hd.2.1 (pow_pos (hd.2.2.1 x) 2)
  -- the restriction
  set B₀ := diagonal (jumpRinv d) * S with hB₀
  set A₀ := B₀ᵀ * dpow 1.02 (realL d) * B₀ with hA₀
  obtain ⟨hHt, hHH, h𝔥psd, -⟩ := listJoin_half hL
  have hB₀P : B₀ * P = B₀ := by rw [hB₀, Matrix.mul_assoc, hSP]
  have hA₀psd : A₀.PosSemidef := by
    have h := h𝔥psd.conjTranspose_mul_mul_same B₀
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hP', hPP', hdim, hform⟩ :=
    listJoin_cut hA₀psd hP (by rw [hA₀, Matrix.mul_assoc, hB₀P]) hτ
  obtain ⟨P', hP'def⟩ : ∃ P', P' = P * lowProj τ A₀ := ⟨_, rfl⟩
  rw [← hP'def] at hP' hPP' hdim hform
  have hq' : q' = (S * P' * srcNorm (srcGram d' (S * P')) P', P') := by rw [hP'def]; rfl
  -- a frame of the range
  obtain ⟨m, V, hVV, hVP, hmk⟩ := listJoin_frame hP'
  have hP'V : P' * V = V := by rw [← hVP, Matrix.mul_assoc, hVV, Matrix.mul_one]
  have hPV : P * V = V := by rw [← hP'V, ← Matrix.mul_assoc, hPP']
  have hViso : ∀ v : Fin m → ℝ, (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = v ⬝ᵥ v := fun v => by
    have h := listJoin_form V 1 v
    rw [Matrix.mul_one, hVV, one_mulVec, one_mulVec] at h
    exact h.symm
  have hsq : ∀ {n : ℕ} (v : Fin n → ℝ), ∑ j, v j ^ 2 = v ⬝ᵥ v := fun v => by
    simp only [dotProduct, sq]
  -- the correction of the output
  set U := srcU d S * V.map Complex.ofReal with hUdef
  set X := dpow 0.51 (realL d) * (B₀ * V) with hXdef
  have hX : ∀ v : Fin m → ℝ, ∑ x, (X *ᵥ v) x ^ 2 ≤ τ * ∑ j, v j ^ 2 := fun v => by
    have h1 : Xᵀ * X = Vᵀ * A₀ * V := by
      rw [hXdef, hA₀, ← hHH, transpose_mul, transpose_mul, hHt]
      simp only [Matrix.mul_assoc]
    have h2 := hform (V *ᵥ v)
    rw [listJoin_form, mulVec_mulVec, hP'V, hsq, hViso] at h2
    rw [listJoin_sum_sq, h1, listJoin_form, hsq]
    exact h2
  obtain ⟨hE, hErow⟩ := listJoin_corr hL hτ hε h𝔥 hF hX
  set E := (dpow 0.51 (realL d)).map Complex.ofReal * F * X.map Complex.ofReal with hEdef
  obtain ⟨hU', hW'⟩ := listJoin_out hd hd' (S * P') hβ hr hν hC
  set M := srcU d' (S * P') * V.map Complex.ofReal with hMdef
  have hM : M = diagonal (fun x => ((√(1 + (u x).im) : ℝ) : ℂ)) * (U + E) := by
    have h1 : srcU d (S * P') * V.map Complex.ofReal = U := by
      rw [listJoin_U_mul, Matrix.mul_assoc, ← listJoin_map_mul, hP'V]
    have h2 : (dpow 0.51 (realL d) * (diagonal (jumpRinv d) * (S * P'))).map Complex.ofReal *
        V.map Complex.ofReal = X.map Complex.ofReal := by
      rw [← listJoin_map_mul, hXdef, hB₀]
      simp only [Matrix.mul_assoc, hP'V]
    rw [hMdef, hU', Matrix.mul_assoc, Matrix.add_mul, h1, Matrix.mul_assoc _ _ (V.map _), h2]
  set A := srcGram d S with hAdef
  set A' := srcGram d' (S * P') with hA'def
  set G := Vᵀ * A' * V with hGdef
  have hMG : Mᴴ * M = G.map Complex.ofReal := by
    rw [hMdef, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (srcU d' (S * P'))ᴴ,
      listJoin_gram hd', listJoin_conjTranspose_map, hGdef, listJoin_map_mul, listJoin_map_mul,
      Matrix.mul_assoc]
  have hUG : Uᴴ * U = (Vᵀ * A * V).map Complex.ofReal := by
    rw [hUdef, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (srcU d S)ᴴ,
      listJoin_gram hd, listJoin_conjTranspose_map, listJoin_map_mul, listJoin_map_mul,
      Matrix.mul_assoc]
  have hUθ : ∀ v : Fin m → ℂ,
      |(∑ x, ‖(U *ᵥ v) x‖ ^ 2) - ∑ j, ‖v j‖ ^ 2| ≤ θ * ∑ j, ‖v j‖ ^ 2 := by
    intro v
    have hreal : ∀ a : Fin m → ℝ, |a ⬝ᵥ ((Vᵀ * A * V) *ᵥ a) - a ⬝ᵥ a| ≤ θ * (a ⬝ᵥ a) := by
      intro a
      have h := hgram (V *ᵥ a)
      rw [sub_mulVec, dotProduct_sub, mulVec_mulVec a P, hPV, hsq, hViso] at h
      rwa [listJoin_form]
    have h1 := abs_le.1 (hreal fun j => (v j).re)
    have h2 := abs_le.1 (hreal fun j => (v j).im)
    have h3 : ∑ j, ‖v j‖ ^ 2 = (fun j => (v j).re) ⬝ᵥ (fun j => (v j).re) +
        (fun j => (v j).im) ⬝ᵥ (fun j => (v j).im) := by
      rw [listJoin_split, hsq (fun j => (v j).re), hsq (fun j => (v j).im)]
    rw [listJoin_quad hUG, h3, abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hre : ∀ i j, (((diagonal (fun x => ((√(1 + (u x).im) : ℝ) : ℂ)) * (U + E))ᴴ *
      (diagonal (fun x => ((√(1 + (u x).im) : ℝ) : ℂ)) * (U + E))) i j).im = 0 := by
    intro i j
    rw [← hM, hMG, map_apply, Complex.ofReal_im]
  have hcard : Fintype.card (Fin m) ≤ kk := by rwa [Fintype.card_fin]
  obtain ⟨N, hN1, hN2, hN3⟩ := hsn U E (fun x => √(1 + (u x).im)) (jumpW d) kk θ ζ hw hr hcard
    hθ0 hθ hζ0 hCsζ hUθ hE hErow hr1 hre
  rw [← hM] at hN1 hN3
  set nb := 1 + Cs * (θ + ζ) with hnbdef
  have hnb : 0 < nb := by
    have := mul_nonneg hCs.le (add_nonneg hθ0 hζ0)
    linarith
  have hNGN : Nᵀ * G * N = 1 := by
    refine Matrix.map_injective Complex.ofReal_injective ?_
    change (Nᵀ * G * N).map Complex.ofReal = (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal
    rw [listJoin_map_mul, listJoin_map_mul, ← hMG, ← listJoin_conjTranspose_map,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, ← hN1,
      conjTranspose_mul M (N.map Complex.ofReal)]
    simp only [Matrix.mul_assoc]
  have hNNG : N * (Nᵀ * G) = 1 := mul_eq_one_comm.1 hNGN
  -- the normalization
  have hAs : A'.IsSymm := listJoin_gram_symm hd' _
  have hP'A : P' * A' = A' := by
    rw [hA'def, listJoin_gram_mul, hP'.1.eq]
    simp only [← Matrix.mul_assoc]
    rw [hP'.2]
  have hAP' : A' * P' = A' := by
    have h := congrArg transpose hP'A
    rwa [transpose_mul, hAs.eq, hP'.1.eq] at h
  have hlow : ∀ v : Fin kk → ℝ, (nb ^ 2)⁻¹ * ∑ j, (P' *ᵥ v) j ^ 2 ≤ v ⬝ᵥ (A' *ᵥ v) := by
    intro v
    set a := Vᵀ *ᵥ v with ha
    have hVa : V *ᵥ a = P' *ᵥ v := by rw [ha, mulVec_mulVec, hVP]
    have h1 : v ⬝ᵥ (A' *ᵥ v) = a ⬝ᵥ (G *ᵥ a) := by
      have h2 : P'ᵀ * A' * P' = A' := by rw [hP'.1.eq, hP'A, hAP']
      conv_lhs => rw [← h2]
      rw [listJoin_form, hGdef, listJoin_form, hVa]
    set t := (Nᵀ * G) *ᵥ a with ht
    have hNt : N *ᵥ t = a := by rw [ht, mulVec_mulVec, hNNG, one_mulVec]
    have h3 : a ⬝ᵥ (G *ᵥ a) = t ⬝ᵥ t := by
      conv_lhs => arg 1; rw [← hNt]
      rw [ht, ← mulVec_mulVec a Nᵀ G, dotProduct_comm, dotProduct_mulVec (G *ᵥ a),
        ← mulVec_transpose]
    have h4 : ∑ j, (P' *ᵥ v) j ^ 2 ≤ nb ^ 2 * (t ⬝ᵥ t) := by
      rw [hsq, ← hVa, hViso, ← hsq, ← hsq, ← hNt]
      exact hN2 t
    rw [h1, h3, inv_mul_le_iff₀ (pow_pos hnb 2)]
    exact h4
  obtain ⟨hNs, hPN, hNAN, hNn⟩ := srcNorm_spec hAs hP' hP'A (inv_pos.2 (pow_pos hnb 2)) hlow
  rw [hq']
  set N' := srcNorm A' P' with hN'def
  have hNP : N' * P' = N' := by
    have h := congrArg transpose hPN
    rwa [transpose_mul, hNs.eq, hP'.1.eq] at h
  have hnbC : nb ≤ 1 + max 1 Cs * (θ + ζ) := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 Cs) (add_nonneg hθ0 hζ0)
    linarith
  have hNn' : ∀ v : Fin kk → ℝ, ∑ j, (N' *ᵥ v) j ^ 2 ≤ nb ^ 2 * ∑ j, v j ^ 2 := by
    simpa only [one_div, inv_inv] using hNn
  refine ⟨⟨hP', B * P' * N', ?_, ?_, fun v => ?_⟩, ?_, ?_, ?_⟩
  · change S * P' * N' = S₀ * (B * P' * N')
    rw [hSB]
    simp only [Matrix.mul_assoc]
  · change B * P' * N' * P' = B * P' * N'
    rw [Matrix.mul_assoc (B * P'), hNP]
  · have h1 : (B * P' * N') *ᵥ v = B *ᵥ (N' *ᵥ v) := by
      rw [Matrix.mul_assoc, hPN, mulVec_mulVec]
    rw [h1]
    calc ∑ j, (B *ᵥ (N' *ᵥ v)) j ^ 2 ≤ b * ∑ j, (N' *ᵥ v) j ^ 2 := hB _
      _ ≤ b * (nb ^ 2 * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_left (hNn' v) hb
      _ ≤ b * ((1 + max 1 Cs * (θ + ζ)) ^ 2 * ∑ j, v j ^ 2) := by gcongr
      _ = b * (1 + max 1 Cs * (θ + ζ)) ^ 2 * ∑ j, v j ^ 2 := by ring
  · change srcGram d' (S * P' * N') = P'
    rw [listJoin_gram_mul, hNs.eq, ← hA'def, hNAN]
  · change listF d' (S * P' * N') ≤ _
    set T := Vᵀ * N' * V with hTdef
    have hTs : Tᵀ = T := by
      rw [hTdef, transpose_mul, transpose_mul, transpose_transpose, hNs.eq, Matrix.mul_assoc]
    have hTV : T * Vᵀ = Vᵀ * N' := by
      rw [hTdef, Matrix.mul_assoc, hVP, Matrix.mul_assoc, hNP]
    have hTGT : T * G * T = 1 := by
      have h1 : T * G * T = Vᵀ * (N' * (P' * A' * P') * N') * V := by
        rw [hTdef, hGdef, ← hVP]
        simp only [Matrix.mul_assoc]
      rw [h1, hP'A, hAP', hNAN, Matrix.mul_assoc, hP'V, hVV]
    have hTT : T * T = N * Nᵀ := by
      have h1 : T * (T * G) = 1 := mul_eq_one_comm.1 hTGT
      have h2 : N * Nᵀ * G = 1 := by rw [Matrix.mul_assoc, hNNG]
      have h3 : G * (N * Nᵀ) = 1 := mul_eq_one_comm.1 h2
      calc T * T = T * T * (G * (N * Nᵀ)) := by rw [h3, Matrix.mul_one]
        _ = T * (T * G) * (N * Nᵀ) := by simp only [Matrix.mul_assoc]
        _ = N * Nᵀ := by rw [h1, Matrix.one_mul]
    have hout : srcU d' (S * P' * N') = M * (T * Vᵀ).map Complex.ofReal := by
      have h1 : srcU d' (S * P') = M * Vᵀ.map Complex.ofReal := by
        rw [hMdef, Matrix.mul_assoc, ← listJoin_map_mul, hVP, ← listJoin_U_mul,
          Matrix.mul_assoc, hP'.2]
      rw [listJoin_U_mul, h1, hTV, listJoin_map_mul, Matrix.mul_assoc]
    have hrows : ∀ x, ∑ j, ‖srcU d' (S * P' * N') x j‖ ^ 2 =
        ∑ j, ‖(M * N.map Complex.ofReal) x j‖ ^ 2 := by
      intro x
      apply Complex.ofReal_injective
      have h1 : T * Vᵀ * (T * Vᵀ)ᵀ = N * Nᵀ := by
        rw [transpose_mul, transpose_transpose, hTs, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ,
          hVV, Matrix.one_mul, hTT]
      rw [hout, listJoin_row_form, listJoin_row_form, h1]
    have hUrows : ∀ x, ∑ j, ‖U x j‖ ^ 2 ≤ ∑ j, ‖srcU d S x j‖ ^ 2 := by
      intro x
      have h1 : (1 - P') * (1 - P')ᵀ = 1 - P' := by
        rw [transpose_sub, transpose_one, hP'.1.eq, sub_mul, one_mul, mul_sub, mul_one, hP'.2,
          sub_self, sub_zero]
      have h2 : ∑ j, ‖srcU d S x j‖ ^ 2 = (∑ j, ‖U x j‖ ^ 2) +
          ∑ j, ‖(srcU d S * (1 - P').map Complex.ofReal) x j‖ ^ 2 := by
        apply Complex.ofReal_injective
        have h3 : srcU d S = srcU d S * (1 : Matrix (Fin kk) (Fin kk) ℝ).map Complex.ofReal := by
          rw [Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
        conv_lhs => rw [h3]
        rw [Complex.ofReal_add, hUdef, listJoin_row_form, listJoin_row_form, listJoin_row_form,
          hVP, h1, transpose_one, Matrix.mul_one, ← Matrix.add_apply, ← Matrix.add_mul,
          ← Matrix.mul_add]
        have h4 : P'.map Complex.ofReal + (1 - P').map Complex.ofReal =
            (1 : Matrix (Fin kk) (Fin kk) ℝ).map Complex.ofReal := by
          ext i j
          simp
        rw [h4]
      have h5 : 0 ≤ ∑ j, ‖(srcU d S * (1 - P').map Complex.ofReal) x j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hnew : fourth (srcU d' (S * P' * N')) (jumpW d') kk =
        fourth (M * N.map Complex.ofReal) (fun x => √(1 + (u x).im) ^ 4 * jumpW d x) kk := by
      rw [fourth, fourth]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hrows x, hW']
    have hmono : fourth U (jumpW d) kk ≤ fourth (srcU d S) (jumpW d) kk :=
      Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hUrows x) 2)
        (mul_nonneg (Nat.cast_nonneg kk) (hw x).le)
    have hf0 : ∀ {κ : Type} [Fintype κ] (W : Matrix (Site l) κ ℂ) (w : Site l → ℝ),
        (∀ x, 0 ≤ w x) → 0 ≤ fourth W w kk := fun W w hw0 =>
      Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg kk) (hw0 x))
    have hF0 : 0 ≤ listF d' (S * P' * N') := by
      rw [listJoin_F hd' _ hkk]
      exact mul_nonneg (Nat.cast_nonneg kk)
        (hf0 _ _ fun x => (mul_pos hd'.2.1 (pow_pos (hd'.2.2.1 x) 2)).le)
    have hroot : listF d' (S * P' * N') ^ (1 / 4 : ℝ) ≤ (1 + max 1 Cs * (θ + ζ)) *
        (listF d S ^ (1 / 4 : ℝ) + max 1 Cs * (kk : ℝ) ^ (1 / 4 : ℝ) * ζ) := by
      have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg kk
      have hk4 : 0 ≤ (kk : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hk0 _
      have hfS : 0 ≤ fourth (srcU d S) (jumpW d) kk := hf0 _ _ fun x => (hw x).le
      have hfU : 0 ≤ fourth U (jumpW d) kk := hf0 _ _ fun x => (hw x).le
      have hf' : 0 ≤ fourth (srcU d' (S * P' * N')) (jumpW d') kk :=
        hf0 _ _ fun x => (mul_pos hd'.2.1 (pow_pos (hd'.2.2.1 x) 2)).le
      rw [listJoin_F hd' _ hkk, listJoin_F hd _ hkk, Real.mul_rpow hk0 hf',
        Real.mul_rpow hk0 hfS, hnew]
      calc (kk : ℝ) ^ (1 / 4 : ℝ) *
            fourth (M * N.map Complex.ofReal) (fun x => √(1 + (u x).im) ^ 4 * jumpW d x) kk ^
              (1 / 4 : ℝ)
          ≤ (kk : ℝ) ^ (1 / 4 : ℝ) *
              (nb * (fourth U (jumpW d) kk ^ (1 / 4 : ℝ) + Cs * ζ)) :=
            mul_le_mul_of_nonneg_left hN3 hk4
        _ ≤ (kk : ℝ) ^ (1 / 4 : ℝ) * ((1 + max 1 Cs * (θ + ζ)) *
              (fourth (srcU d S) (jumpW d) kk ^ (1 / 4 : ℝ) + max 1 Cs * ζ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hnbC (add_le_add
              (Real.rpow_le_rpow hfU hmono (by norm_num))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hζ0)) ?_ (hnb.le.trans hnbC)) hk4
            exact add_nonneg (Real.rpow_nonneg hfU _) (mul_nonneg hCs.le hζ0)
        _ = _ := by ring
    have h4 : (listF d' (S * P' * N') ^ (1 / 4 : ℝ)) ^ 4 = listF d' (S * P' * N') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hF0]
      norm_num
    rw [← h4]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hF0 _) hroot 4
  · change (P.rank : ℝ) - 4 * C₇ * b * kk / τ ≤ (P'.rank : ℝ)
    have h1 := hdim.trans htr
    have h2 : (P.rank : ℝ) - P'.rank ≤ 4 * C₇ * b * kk / τ := by
      rw [le_div_iff₀ hτ, mul_comm]
      have : 0 ≤ C₇ * b * kk :=
        mul_nonneg (mul_nonneg (by linarith) hb) (Nat.cast_nonneg kk)
      linarith
    linarith

/-- For `C⁻¹ = L − i` with `L` symmetric, the diagonal of `N_ω` is that of `ω(L² + ω²)⁻¹`. -/
private theorem listJoin_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) (x : Site l) :
    (passiveN d.C w x x).re = passive w (realL d) x x := by
  set L := realL d with hLdef
  have hsa : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; exact hL
  set N := passive w L with hN
  have hfin : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ L) := fun f =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn f
  have hNL : N * L = L * N := by
    have h := (cfc_commute_cfc (fun t : ℝ => w / (t ^ 2 + w ^ 2)) id L).eq
    rwa [cfc_id ℝ L hsa] at h
  have hNw : N * (L * L + (w ^ 2) • 1) = w • (1 : Matrix (Site l) (Site l) ℝ) := by
    have e1 : L * L + (w ^ 2) • (1 : Matrix (Site l) (Site l) ℝ) =
        cfc (fun t : ℝ => t ^ 2 + w ^ 2) L := by
      rw [cfc_add_const (w ^ 2) (fun t : ℝ => t ^ 2) L (hfin _) hsa, cfc_pow_id L 2 hsa,
        Algebra.algebraMap_eq_smul_one, pow_two L]
    have e2 : w • (1 : Matrix (Site l) (Site l) ℝ) = cfc (fun _ : ℝ => w) L := by
      rw [cfc_const w L hsa, Algebra.algebraMap_eq_smul_one]
    rw [e1, e2, hN, passive, ← cfc_mul _ _ L (hfin _) (hfin _)]
    refine cfc_congr fun t _ => ?_
    have : t ^ 2 + w ^ 2 ≠ 0 := by positivity
    field_simp
  set Lc : Matrix (Site l) (Site l) ℂ := L.map Complex.ofReal with hLc
  set Nc : Matrix (Site l) (Site l) ℂ := N.map Complex.ofReal with hNc
  have hmm : ∀ A B : Matrix (Site l) (Site l) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have hcomm : Nc * Lc = Lc * Nc := by rw [hNc, hLc, ← hmm, ← hmm, hNL]
  have hNc2 : Nc * (Lc * Lc + ((w : ℂ) ^ 2) • 1) = (w : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have h := congrArg (fun M : Matrix (Site l) (Site l) ℝ => M.map Complex.ofReal) hNw
    simp only [hmm] at h
    have e1 : (L * L + (w ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)).map Complex.ofReal =
        Lc * Lc + ((w : ℂ) ^ 2) • 1 := by
      rw [hLc, ← hmm]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have e2 : (w • (1 : Matrix (Site l) (Site l) ℝ)).map Complex.ofReal = (w : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rwa [e1, e2] at h
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hR : passiveC d.C w = (w : ℂ)⁻¹ • ((Lc + (Complex.I * w) • 1) * Nc) := by
    unfold passiveC
    rw [hroot]
    refine Matrix.inv_eq_right_inv ?_
    have e : Lc - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) -
        (Complex.I * ((w - 1 : ℝ) : ℂ)) • 1 = Lc - (Complex.I * w) • 1 := by
      rw [sub_sub, ← add_smul]; congr 2; push_cast; ring
    rw [e, Matrix.mul_smul, ← Matrix.mul_assoc]
    have e2 : (Lc - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ)) *
        (Lc + (Complex.I * w) • 1) = Lc * Lc + ((w : ℂ) ^ 2) • 1 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      have : Complex.I * (w : ℂ) * (Complex.I * w) = -(w : ℂ) ^ 2 := by
        linear_combination (w : ℂ) ^ 2 * hI
      rw [this, neg_smul]; abel
    have e3 : (Lc * Lc + ((w : ℂ) ^ 2) • 1) * Nc = Nc * (Lc * Lc + ((w : ℂ) ^ 2) • 1) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← hcomm,
        Matrix.mul_assoc]
      simp
    rw [e2, e3, hNc2, smul_smul, inv_mul_cancel₀ hwc, one_smul]
  have hLh : Lcᴴ = Lc := by
    ext i j
    have h := congrFun (congrFun hL i) j
    simp only [transpose_apply] at h
    simp [hLc, h]
  have hNs : N.IsSymm := by
    have h : IsSelfAdjoint N := cfc_predicate _ _
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hNh : Ncᴴ = Nc := by
    ext i j
    have h := congrFun (congrFun hNs i) j
    simp only [transpose_apply] at h
    simp [hNc, h]
  have hfin' : passiveN d.C w = Nc := by
    unfold passiveN
    rw [hR, conjTranspose_smul, conjTranspose_mul, conjTranspose_add, conjTranspose_smul,
      conjTranspose_one, hLh, hNh]
    have e1 : star ((w : ℂ)⁻¹) = (w : ℂ)⁻¹ := by simp
    have e2 : star (Complex.I * (w : ℂ)) = -(Complex.I * w) := by simp
    rw [e1, e2, ← smul_sub, Matrix.add_mul, Matrix.mul_add, hcomm]
    have e3 : Lc * Nc + ((Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ)) * Nc -
        (Lc * Nc + Nc * ((-(Complex.I * w)) • (1 : Matrix (Site l) (Site l) ℂ))) =
        (2 * (Complex.I * w)) • Nc := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, neg_smul, two_mul,
        add_smul]
      abel
    rw [e3, smul_smul, smul_smul]
    have : (2 * Complex.I)⁻¹ * (w : ℂ)⁻¹ * (2 * (Complex.I * w)) = 1 := by
      have := Complex.I_ne_zero
      field_simp
    rw [this, one_smul]
  rw [hfin']
  simp [hNc]

/-- A correction keeps the mass scale and the width of a state. -/
private theorem listJoin_jumpState (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) :
    (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β := by
  unfold jumpState
  split_ifs <;> simp

/-- (20.1) [eq:W23] at width one at a join of the warm stage: the outputs of the correction give
positive solutions on both sides and the sandwich with `‖F₁‖ ≤ 𝔟^{−b_s}`, for the constant `C₁` of
the passive diagonals. -/
theorem listJoin_sand (C aS bS CL Ab Cc Cg CP ϑ : ℝ) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS)
    (hb1 : bS < 1) (hAb : 1 ≤ Ab) (hCc : 0 < Cc) (hCg : 0 < Cg) (hCP : 0 < CP) (hϑ : 0 < ϑ) :
    ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → (l : ℝ) ≤ u ^ CL → (l : ℝ) ≤ 𝔟 ^ (30 * Ab) →
    ∀ R : ℝ, 1 ≤ R → R ≤ 𝔟 ^ dExp →
    ∀ (d d₀ : RespData l) (c₀ s A B C₁ : ℝ), RootState d → (∀ x, |d.y x - 1| ≤ 𝔟 ^ (-ϑ)) →
    PassiveDiagLine d CP → (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP ≤ C₁ →
    JumpHyp d d₀ c₀ s u 𝔟 A B C aS bS R → 0 < A → LocalPoinc d Cg →
    ∀ (κ : Type) (cell : Site l → κ) (V Φ : κ → Matrix (Site l) (Site l) ℝ), CellGeom d cell Cc →
    (∀ i, SymOpLe (Φ i) (𝔟 ^ (-bcExp)) ∧ cellBlock cell i (Φ i) = Φ i ∧
      OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) →
    SrcJoinOK d (jumpState d (cellEtot cell V Φ) (tStar 𝔟)) 𝔟 C₁ := by
  have _ := hCP
  obtain ⟨m₀, hj⟩ := joinRest_state C aS bS CL Ab Cc Cg hC haS hbS hb1 hAb hCc hCg
  have hbs : (0 : ℝ) < bsExp := by norm_num [bsExp]
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = max (2 ^ (1 / ϑ)) (2 ^ (1 / (3 * bsExp / 4))) := ⟨_, rfl⟩
  refine ⟨max m₀ (b₀ ^ Ab), ?_⟩
  intro u 𝔟 hu h𝔟 h𝔟2 hub l _ heven hlC h30 R hR1 hRb d d₀ c₀ s A B C₁ hR hy hpass hC₁ hJ hA hP κ
    cell V Φ hcell hall
  have hAb0 : 0 < Ab := by linarith
  have h𝔟b : b₀ ≤ 𝔟 := by
    by_contra hn
    have h1 : 𝔟 ^ Ab < b₀ ^ Ab := Real.rpow_lt_rpow h𝔟.le (not_le.1 hn) hAb0
    linarith [(le_max_right m₀ (b₀ ^ Ab)).trans hu]
  have h𝔟1 : 1 ≤ 𝔟 :=
    (Real.one_le_rpow one_le_two (by positivity)).trans
      ((le_max_left _ _).trans (hb₀.symm.le.trans h𝔟b))
  have hbig : ∀ e : ℝ, 0 < e → 2 ^ (1 / e) ≤ 𝔟 → 𝔟 ^ (-e) ≤ 1 / 2 := by
    intro e he h
    have h1 : (2 : ℝ) ≤ 𝔟 ^ e := by
      have h2 := Real.rpow_le_rpow (by positivity) h he.le
      rwa [← Real.rpow_mul two_pos.le, one_div_mul_cancel he.ne', Real.rpow_one] at h2
    rw [Real.rpow_neg h𝔟.le, one_div]
    exact inv_anti₀ two_pos h1
  have hyh : 𝔟 ^ (-ϑ) ≤ 1 / 2 := hbig ϑ hϑ ((le_max_left _ _).trans (hb₀.symm.le.trans h𝔟b))
  have hζh : 𝔟 ^ (-(3 * bsExp / 4)) ≤ 1 / 2 :=
    hbig _ (by positivity) ((le_max_right _ _).trans (hb₀.symm.le.trans h𝔟b))
  have hyb : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := fun x => by
    have h := abs_le.1 ((hy x).trans hyh)
    constructor <;> linarith [h.1, h.2]
  have hβ : 0 < d.β := hR.1
  have hm : 0 < d.m := hR.2.1
  obtain ⟨hL, hinv0⟩ := conjPassiveCol_lap d hR
  have hinv : d.C⁻¹ = (realL d).map Complex.ofReal -
      Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by simpa using hinv0
  have hdiag : ∀ x, d.ν x = d.G x x := by
    obtain ⟨-, -, H, E', -, hν, hG⟩ := hR
    intro x
    rw [hG]
    exact hν.2.1 x
  have hsrc : SrcRoot d :=
    ⟨hm, hβ, fun x => by linarith [(hyb x).1], hdiag, hL, hinv⟩
  have h𝔥 : ∀ x, dpow 1.02 (realL d) x x ≤ C₁ * jumpW d x := by
    intro x
    have hw : ∀ z, 0 < jumpW d z := fun z =>
      mul_pos hβ (pow_pos (by linarith [(hyb z).1]) 2)
    refine le_trans (diag_le (by norm_num) (by norm_num) hL (w := jumpW d) (Cp := CP)
      (fun k z => ?_) x) (mul_le_mul_of_nonneg_right hC₁ (hw x).le)
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h := hpass (2 ^ k) h2 z
    have hmw : d.m * d.mass z = jumpW d z := by
      have := hm.ne'
      rw [RespData.mass, RespData.h, jumpW]
      field_simp
    rw [hmw, div_le_iff₀ (hw z), listJoin_passive d hinv hL (by positivity) z] at h
    exact h
  obtain ⟨-, ⟨v, F, t₁, t₂, t₃, ht, ht3, hv1, hv2, hF, hν', hC', hsand⟩, hdiag', hβ', hinv', hL',
    -⟩ := hj u 𝔟 ((le_max_left _ _).trans hu) h𝔟 h𝔟2 hub l heven hlC h30 R hR1 hRb d d₀ c₀ s A B hJ
      hA hβ hinv hL hdiag hP κ cell V Φ hcell hall
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Site l))
  have ht1 : 0 ≤ t₁ := (norm_nonneg _).trans (hv1 x₀)
  have ht2 : 0 ≤ t₂ := (abs_nonneg _).trans (hv2 x₀)
  have hbj : ∀ e : ℝ, e ≤ bjExp → 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-e) := fun e he =>
    Real.rpow_le_rpow_of_exponent_le h𝔟1 (neg_le_neg he)
  have ht3' : t₃ ≤ 𝔟 ^ (-bsExp) :=
    (by linarith : t₃ ≤ 𝔟 ^ (-bjExp)).trans (hbj _ (by norm_num [bsExp, bjExp]))
  have ht2' : t₂ ≤ 𝔟 ^ (-(3 * bsExp / 4)) :=
    (by linarith : t₂ ≤ 𝔟 ^ (-bjExp)).trans (hbj _ (by norm_num [bsExp, bjExp]))
  obtain ⟨hm', hβe⟩ := listJoin_jumpState d (cellEtot cell V Φ) (tStar 𝔟)
  have hy' : ∀ x, 0 < (jumpState d (cellEtot cell V Φ) (tStar 𝔟)).y x := by
    intro x
    have h1 := (abs_le.1 ((hv2 x).trans (ht2'.trans hζh))).1
    have h2 : 0 < 1 + (v x).im := Real.sqrt_pos.1 (by linarith)
    have h3 : (jumpState d (cellEtot cell V Φ) (tStar 𝔟)).y x = d.y x * (1 + (v x).im) := by
      rw [mul_add, mul_one]
      simp only [RespData.y, hν', Complex.add_im, Complex.im_ofReal_mul]
    rw [h3]
    exact mul_pos (by linarith [(hyb x).1]) h2
  have hsrc' : SrcRoot (jumpState d (cellEtot cell V Φ) (tStar 𝔟)) :=
    ⟨by rw [hm']; exact hm, hβ', hy', hdiag', hL', hinv'⟩
  exact ⟨hsrc, hsrc', hyb, h𝔥, jumpSand_of_rest hm' hβe hζh
    ⟨v, F, _, t₂, t₃, ht3, ht3', ht2', hv2, hF, hν', hC', hsand⟩⟩

/-- The join before `i_*` (§20.2 [sub:closure-4]): the trace cut at `𝔟^{b_s/2}` and the
normalization bring `F ≤ F_cap/8` with the Gram within `(log u)^{−4}` back to `F ≤ F_cap/4` with
Gram the identity. The cut loses at most `Ck𝔟^{−b_s/2}` directions and `‖B‖²` grows by the factor
`1 + C(log u)^{−4}`. -/
theorem listJoin_stage (C₁ Ab b₁ : ℝ) (hC₁ : 1 ≤ C₁) (hAb : 1 ≤ Ab) (hb₁ : 0 < b₁) :
    ∃ C u₀ : ℝ, 0 < C ∧ ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (d d' : RespData l) (S₀ : Matrix (Site l) (Fin kk) ℝ)
      (q : Src l kk) (b : ℝ), 1 ≤ kk → SrcJoinOK d d' 𝔟 C₁ → (∀ x i, 0 ≤ S₀ x i) →
    (∀ i, ∑ x, S₀ x i = 1) → 0 ≤ b → b ≤ b₁ → ListSrc S₀ b q →
    (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤
      Real.log u ^ (-4 : ℤ) * ∑ j, (q.2 *ᵥ v) j ^ 2) →
    listF d q.1 ≤ listCap kk 𝔟 / 8 →
    let q' := srcJoin (𝔟 ^ (bsExp / 2)) d d' q
    ListSrc S₀ (b * (1 + C * Real.log u ^ (-4 : ℤ))) q' ∧ srcGram d' q'.1 = q'.2 ∧
      listF d' q'.1 ≤ listCap kk 𝔟 / 4 ∧
      (q.2.rank : ℝ) - C * kk * 𝔟 ^ (-(bsExp / 2)) ≤ q'.2.rank := by
  have _ := hb₁
  obtain ⟨Cp, hCp, hpair⟩ := listJoin_pair C₁ hC₁
  have hCp0 : 0 < Cp := by linarith
  have hbs : (0 : ℝ) < bsExp := by norm_num [bsExp]
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 3 * bsExp / 4 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : 0 < e - dExp / 160000 := by rw [he]; norm_num [bsExp, dExp]
  have hev : ∀ᶠ u : ℝ in Filter.atTop, 1 < u ∧ max 2 (20 * Cp) ≤ Real.log u ∧
      Real.log u ^ 4 ≤ u ^ (e / Ab) ∧ 4 * Cp ≤ u ^ (e / Ab) ∧
      200 * Cp ≤ u ^ ((e - dExp / 160000) / Ab) := by
    have hlog : ∀ᶠ u : ℝ in Filter.atTop, Real.log u ^ 4 ≤ u ^ (e / Ab) := by
      have h := (isLittleO_log_rpow_atTop (show 0 < e / Ab / 4 by positivity)).bound one_pos
      filter_upwards [h, Filter.eventually_ge_atTop 1] with u h1 h2
      have h3 : 0 ≤ u ^ (e / Ab / 4) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg (Real.log_nonneg h2), one_mul, Real.norm_of_nonneg h3] at h1
      refine (pow_le_pow_left₀ (Real.log_nonneg h2) h1 4).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    filter_upwards [Filter.eventually_gt_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (20 * Cp)), hlog,
      (tendsto_rpow_atTop (show 0 < e / Ab by positivity)).eventually_ge_atTop (4 * Cp),
      (tendsto_rpow_atTop (show 0 < (e - dExp / 160000) / Ab by
        exact div_pos he1 hAb0)).eventually_ge_atTop (200 * Cp)] with u h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (4 * Cp * (1 + Cp)) (4 * C₁ * b₁), u₀,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro u 𝔟 hu h𝔟 hub l _ kk d d' S₀ q b hkk hJ h0 h1 hb hbb hq hgram hF q'
  obtain ⟨hu1, hlog, hlog4, h4C, h200⟩ := hu₀ u hu
  have hu0 : 0 < u := by linarith
  have hlog2 : 2 ≤ Real.log u := (le_max_left _ _).trans hlog
  have hpow : ∀ a : ℝ, 0 ≤ a → u ^ (a / Ab) ≤ 𝔟 ^ a := by
    intro a ha
    refine (Real.rpow_le_rpow hu0.le hub (div_nonneg ha hAb0.le)).trans_eq ?_
    rw [← Real.rpow_mul h𝔟.le]
    congr 1
    field_simp
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟.le (not_le.1 hn).le hAb0.le
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.log u ^ (-4 : ℤ) := ⟨_, rfl⟩
  have hθ' : θ = (Real.log u ^ 4)⁻¹ := by
    rw [hθ, _root_.zpow_neg]
    norm_cast
  have hθ0 : 0 < θ := by rw [hθ']; exact inv_pos.2 (pow_pos (by linarith) 4)
  have hθ4 : θ ≤ 1 / 4 := by
    rw [hθ', one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ two_pos.le hlog2 4
    linarith
  have hθC : θ ≤ 1 / (20 * Cp) := by
    rw [hθ', one_div]
    refine inv_anti₀ (by positivity) (((le_max_right _ _).trans hlog).trans ?_)
    exact le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = 𝔟 ^ (-(3 * bsExp / 4)) := ⟨_, rfl⟩
  have hζ' : ζ = (𝔟 ^ e)⁻¹ := by rw [hζ, he, Real.rpow_neg h𝔟.le]
  have hζ0 : 0 < ζ := by rw [hζ]; exact Real.rpow_pos_of_pos h𝔟 _
  have hbe : 0 < 𝔟 ^ e := Real.rpow_pos_of_pos h𝔟 _
  have hζθ : ζ ≤ θ := by
    rw [hζ', hθ']
    exact inv_anti₀ (pow_pos (by linarith) 4) (hlog4.trans (hpow e he0.le))
  have hsqrt : 𝔟 ^ (-bsExp) * Real.sqrt (𝔟 ^ (bsExp / 2)) = ζ := by
    rw [hζ, Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟.le, ← Real.rpow_add h𝔟]
    congr 1
    ring
  have hsmall : Cp * (𝔟 ^ (-bsExp) * Real.sqrt (𝔟 ^ (bsExp / 2))) ≤ 1 / 4 := by
    rw [hsqrt, hζ', ← div_eq_mul_inv, div_le_iff₀ hbe]
    linarith [h4C.trans (hpow e he0.le)]
  obtain ⟨hroot, hroot', hy, hdiag, hsand⟩ := hJ
  have hτ : 0 < 𝔟 ^ (bsExp / 2) := Real.rpow_pos_of_pos h𝔟 _
  have h := hpair l kk d d' S₀ q b θ (𝔟 ^ (bsExp / 2)) (𝔟 ^ (-bsExp)) hkk hroot hroot' hy hdiag
    h0 h1 hτ (Real.rpow_nonneg h𝔟.le _) hsmall (by rw [hsqrt, hζ]; exact hsand) hb hθ0.le hθ4 hq
    (by rw [hθ]; exact hgram)
  dsimp only at h
  rw [hsqrt] at h
  obtain ⟨⟨k1, B₁, k2, k3, k4⟩, j2, j3, j4⟩ := h
  have hcθ : Cp * (θ + ζ) ≤ 2 * Cp * θ := by
    have := mul_le_mul_of_nonneg_left hζθ hCp0.le
    linarith
  have hcθ0 : 0 ≤ Cp * (θ + ζ) := mul_nonneg hCp0.le (add_nonneg hθ0.le hζ0.le)
  have hten : 2 * Cp * θ ≤ 1 / 10 := by
    have h1 := mul_le_mul_of_nonneg_left hθC (show 0 ≤ 2 * Cp by positivity)
    have h2 : 2 * Cp * (1 / (20 * Cp)) = 1 / 10 := by field_simp; ring
    linarith
  refine ⟨⟨k1, B₁, k2, k3, fun v => (k4 v).trans ?_⟩, j2, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : (1 + Cp * (θ + ζ)) ^ 2 ≤ 1 + 4 * Cp * (1 + Cp) * θ := by
      have h2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + Cp * (θ + ζ))
        (show 1 + Cp * (θ + ζ) ≤ 1 + 2 * Cp * θ by linarith) 2
      have h3 : θ * θ ≤ θ := mul_le_of_le_one_left hθ0.le (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg Cp)
      nlinarith
    rw [← hθ]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) hb
    have := mul_le_mul_of_nonneg_right
      (le_max_left (4 * Cp * (1 + Cp)) (4 * C₁ * b₁)) hθ0.le
    linarith
  · refine j3.trans ?_
    have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg kk
    have hF0 : 0 ≤ listF d q.1 := by
      rw [listJoin_F hroot _ hkk]
      exact mul_nonneg hk0 (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _)
        (mul_nonneg hk0 (mul_pos hroot.2.1 (pow_pos (hroot.2.2.1 x) 2)).le))
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (kk : ℝ) ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 160000)) := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by
      rw [hQ]
      exact mul_nonneg (Real.rpow_nonneg hk0 _) (Real.rpow_nonneg h𝔟.le _)
    have hQ4 : Q ^ 4 = listCap kk 𝔟 := by
      rw [hQ, listCap, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (𝔟 ^ _),
        ← Real.rpow_mul hk0, ← Real.rpow_mul h𝔟.le]
      congr 1
      · norm_num
      · congr 1
        push_cast
        ring
    have hcap0 : 0 ≤ listCap kk 𝔟 := by rw [← hQ4]; positivity
    have hFQ : listF d q.1 ^ (1 / 4 : ℝ) ≤ 0.595 * Q := by
      have h1 : listF d q.1 ≤ (0.595 * Q) ^ 4 := by
        rw [mul_pow, hQ4]
        refine hF.trans ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) hcap0
      refine (Real.rpow_le_rpow hF0 h1 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (by norm_num) hQ0)]
      norm_num
    have herr : Cp * (kk : ℝ) ^ (1 / 4 : ℝ) * ζ ≤ 0.005 * Q := by
      have h1 : Cp * ζ ≤ 0.005 * 𝔟 ^ (-(dExp / 160000)) := by
        rw [hζ', ← div_eq_mul_inv, div_le_iff₀ hbe]
        have h2 := h200.trans (hpow _ he1.le)
        have h3 : 𝔟 ^ (-(dExp / 160000)) * 𝔟 ^ e = 𝔟 ^ (e - dExp / 160000) := by
          rw [← Real.rpow_add h𝔟]
          congr 1
          ring
        rw [mul_assoc, h3]
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hk0 (1 / 4 : ℝ))
      rw [hQ]
      linarith
    have hX : (1 + Cp * (θ + ζ)) *
        (listF d q.1 ^ (1 / 4 : ℝ) + Cp * (kk : ℝ) ^ (1 / 4 : ℝ) * ζ) ≤ 0.66 * Q := by
      have h1 : listF d q.1 ^ (1 / 4 : ℝ) + Cp * (kk : ℝ) ^ (1 / 4 : ℝ) * ζ ≤ 0.6 * Q := by
        linarith
      refine (mul_le_mul (show 1 + Cp * (θ + ζ) ≤ 1.1 by linarith) h1 ?_ (by norm_num)).trans
        (by linarith)
      exact add_nonneg (Real.rpow_nonneg hF0 _)
        (mul_nonneg (mul_nonneg hCp0.le (Real.rpow_nonneg hk0 _)) hζ0.le)
    refine (pow_le_pow_left₀ (mul_nonneg (by linarith) (add_nonneg (Real.rpow_nonneg hF0 _)
      (mul_nonneg (mul_nonneg hCp0.le (Real.rpow_nonneg hk0 _)) hζ0.le))) hX 4).trans ?_
    rw [mul_pow, hQ4, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hcap0
  · refine le_trans ?_ j4
    have h1 : 4 * C₁ * b * kk / 𝔟 ^ (bsExp / 2) ≤
        max (4 * Cp * (1 + Cp)) (4 * C₁ * b₁) * kk * 𝔟 ^ (-(bsExp / 2)) := by
      rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg kk)) hτ.le
      exact (mul_le_mul_of_nonneg_left hbb (by linarith)).trans (le_max_right _ _)
    linarith

end AndersonEdge
