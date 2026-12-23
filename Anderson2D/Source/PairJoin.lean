module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists
public import Anderson2D.Source.PairOps
public import Anderson2D.Return.SourceSpace
public import Anderson2D.Return.JumpRest

/-!
# A source at a join

Lemma 10 [co:source] for pairs of a source and a projection.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### Complex vectors and the operator norm -/

section Complex

open scoped Matrix.Norms.L2Operator

variable {β γ : Type*} [Fintype β] [Fintype γ]

/-- `Σ ‖(A v)_i‖² ≤ ‖A‖² Σ ‖v_j‖²` for the operator norm. -/
private theorem pj_sum_le [DecidableEq γ] (A : Matrix β γ ℂ) (v : γ → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- An operator norm bound from the quadratic bound `Σ ‖(A v)_i‖² ≤ c² Σ ‖v_j‖²`. -/
private theorem pj_opNorm_le [DecidableEq γ] {A : Matrix β γ ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : γ → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- `Σ ‖y_i‖² = Σ (Re y_i)² + Σ (Im y_i)²`. -/
private theorem pj_split (y : β → ℂ) :
    ∑ i, ‖y i‖ ^ 2 = (∑ i, (y i).re ^ 2) + ∑ i, (y i).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A real quadratic bound `Σ (M u)_i² ≤ c Σ u_j²` holds for complex vectors. -/
private theorem pj_of_real {M : Matrix β γ ℝ} {c : ℝ}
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
  rw [pj_split, pj_split]
  have h1 := h fun j => (v j).re
  have h2 := h fun j => (v j).im
  simp only [hre, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  linarith

/-- The triangle inequality for `√(Σ ‖v_i‖²)`. -/
private theorem pj_sqrt_add_le (a b : β → ℂ) :
    √(∑ i, ‖a i + b i‖ ^ 2) ≤ √(∑ i, ‖a i‖ ^ 2) + √(∑ i, ‖b i‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℂ β) (WithLp.toLp 2 b)
  rw [← WithLp.toLp_add] at h
  simpa [EuclideanSpace.norm_eq] using h

/-- The squared norm of row `x` of `A` is the squared norm of `A* e_x`. -/
private theorem pj_row [DecidableEq β] (A : Matrix β γ ℂ) (x : β) :
    ∑ j, ‖A x j‖ ^ 2 = ∑ j, ‖(Aᴴ *ᵥ Pi.single x 1) j‖ ^ 2 := by
  rw [mulVec_single_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [col_apply, conjTranspose_apply]

omit [Fintype β] [Fintype γ] in
/-- The adjoint of a real matrix is its transpose. -/
private theorem pj_conjTranspose_map (A : Matrix β γ ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply]

omit [Fintype β] in
/-- `ofReal` commutes with matrix products. -/
private theorem pj_map_mul {δ : Type*} (A : Matrix β γ ℝ) (B : Matrix γ δ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- `Σ_x Σ_j ‖E_xj‖² ≤ |γ| ζ²` when `Σ ‖(E v)_x‖² ≤ ζ² Σ ‖v_j‖²`. -/
private theorem pj_hs_le {E : Matrix β γ ℂ} {ζ : ℝ}
    (hE : ∀ v : γ → ℂ, ∑ x, ‖(E *ᵥ v) x‖ ^ 2 ≤ ζ ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    ∑ x, ∑ j, ‖E x j‖ ^ 2 ≤ Fintype.card γ * ζ ^ 2 := by
  classical
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ x, ‖E x j‖ ^ 2 ≤ ζ ^ 2 := fun j => by
    have h1 := hE (Pi.single j 1)
    rw [mulVec_single_one] at h1
    have h2 : ∑ l, ‖(Pi.single j (1 : ℂ) : γ → ℂ) l‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
      simp
    simpa [col_apply, h2] using h1
  calc ∑ j, ∑ x, ‖E x j‖ ^ 2 ≤ ∑ _j : γ, ζ ^ 2 := Finset.sum_le_sum fun j _ => h j
    _ = Fintype.card γ * ζ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end Complex

/-! ### Elementary inequalities -/

/-- `(x⁴)^{1/4} = x` for `x ≥ 0`. -/
private theorem pj_rpow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ (1 / 4 : ℝ) = x := by
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hx (by norm_num)

/-- Minkowski's inequality in a weighted `ℓ⁴`: for `a, b, t ≥ 0`,
`(Σ (a + b)⁴ t)^{1/4} ≤ (Σ a⁴ t)^{1/4} + (Σ b⁴ t)^{1/4}`. -/
private theorem pj_mink_four {β : Type*} [Fintype β] (a b t : β → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, 0 ≤ b x) (ht : ∀ x, 0 ≤ t x) :
    (∑ x, (a x + b x) ^ 4 * t x) ^ (1 / 4 : ℝ) ≤
      (∑ x, a x ^ 4 * t x) ^ (1 / 4 : ℝ) + (∑ x, b x ^ 4 * t x) ^ (1 / 4 : ℝ) := by
  set s : β → ℝ := fun x => t x ^ (1 / 4 : ℝ) with hsdef
  have hs0 : ∀ x, 0 ≤ s x := fun x => Real.rpow_nonneg (ht x) _
  have hs4 : ∀ x, s x ^ 4 = t x := fun x => by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul (ht x)]
    norm_num
  have key : ∀ c : β → ℝ, ∑ x, c x ^ 4 * t x = ∑ x, (s x * c x) ^ (4 : ℝ) := by
    intro c
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, hs4]
    ring
  rw [key, key a, key b]
  have h := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun x => s x * a x)
    (g := fun x => s x * b x) (p := 4) (by norm_num)
    (fun x _ => mul_nonneg (hs0 x) (ha x)) (fun x _ => mul_nonneg (hs0 x) (hb x))
  simpa only [mul_add] using h

/-! ### The functional calculus of a real symmetric matrix -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A real symmetric matrix is Hermitian. -/
private lemma pj_herm {M : Matrix ι ι ℝ} (hM : M.IsSymm) : M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hM

omit [Fintype ι] [DecidableEq ι] in
/-- A real Hermitian matrix is symmetric. -/
private lemma pj_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : M.IsSymm := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hM; exact hM

/-- Every function is continuous on the spectrum of a matrix. -/
private lemma pj_cont (M : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) :=
  (Matrix.finite_real_spectrum (A := M)).continuousOn f

/-- `f(B)` is symmetric. -/
private lemma pj_cfc_symm (B : Matrix ι ι ℝ) (f : ℝ → ℝ) : (cfc f B).IsSymm :=
  pj_symm (cfc_predicate f B)

/-- `f(B)` is positive semidefinite for `f ≥ 0`. -/
private lemma pj_psd (B : Matrix ι ι ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    (cfc f B).PosSemidef := by
  have h := cfc_mul (fun t => √(f t)) (fun t => √(f t)) B (pj_cont B _) (pj_cont B _)
  simp only [Real.mul_self_sqrt (hf _)] at h
  have h2 := posSemidef_conjTranspose_mul_self (cfc (fun t => √(f t)) B)
  rwa [conjTranspose_eq_transpose_of_trivial, (pj_cfc_symm B _).eq, ← h] at h2

/-- The square norm of a vector as a dot product. -/
private lemma pj_sq {β : Type*} [Fintype β] (w : β → ℝ) : ∑ j, w j ^ 2 = w ⬝ᵥ w := by
  simp only [dotProduct, sq]

/-- `Σ (M u)_x² = u · (Mᵀ M u)`. -/
private lemma pj_sum_sq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix β α ℝ) (u : α → ℝ) :
    ∑ x, (M *ᵥ u) x ^ 2 = u ⬝ᵥ ((Mᵀ * M) *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, pj_sq]

/-- `|C|^{.51}` is symmetric, its square is `|C|^{1.02}`, which is positive semidefinite, and its
norm is at most one. -/
private lemma pj_half {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    (dpow 0.51 L)ᵀ = dpow 0.51 L ∧ dpow 0.51 L * dpow 0.51 L = dpow 1.02 L ∧
      (dpow 1.02 L).PosSemidef ∧
      ∀ u : ι → ℝ, ∑ x, (dpow 0.51 L *ᵥ u) x ^ 2 ≤ 1 * ∑ x, u x ^ 2 := by
  have hs : (dpow 0.51 L)ᵀ = dpow 0.51 L := pj_cfc_symm L _
  have hH : dpow 0.51 L * dpow 0.51 L = dpow 1.02 L := by
    unfold dpow
    rw [← cfc_mul _ _ L (pj_cont L _) (pj_cont L _)]
    refine cfc_congr fun t _ => ?_
    change (1 + t ^ 2) ^ (-(0.51 : ℝ) / 2) * (1 + t ^ 2) ^ (-(0.51 : ℝ) / 2) = _
    rw [← Real.rpow_add (by positivity)]
    norm_num
  refine ⟨hs, hH, pj_psd L fun t => by positivity, fun u => ?_⟩
  rw [pj_sum_sq, hs, hH, one_mul, pj_sq]
  have h1 : (1 - dpow 1.02 L).PosSemidef := by
    have h2 : 1 - dpow 1.02 L = cfc (fun t : ℝ => 1 - (1 + t ^ 2) ^ (-(1.02 : ℝ) / 2)) L := by
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) _ L (pj_cont L _) (pj_cont L _),
        cfc_const_one ℝ L (show IsSelfAdjoint L from pj_herm hL)]
      rfl
    rw [h2]
    refine pj_psd L fun t => sub_nonneg.2 ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num)
  have h3 := h1.dotProduct_mulVec_nonneg u
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h3
  linarith

/-- The rank of an idempotent matrix is its trace. -/
private lemma pj_rank {M : Matrix (Fin kk) (Fin kk) ℝ} (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' M)) (Matrix.toLin' M) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by
      rintro x ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h]⟩
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]

end Spectral

/-- The low spectral projection `E = 1(A ≤ τ)` of a positive `A` with `AP = A` commutes with the
orthogonal projection `P`, and `PE` is an orthogonal projection below `P` with `τ(rank P −
rank PE) ≤ Tr A` on which the form of `A` is at most `τ`. -/
private lemma pj_cut {A P : Matrix (Fin kk) (Fin kk) ℝ} (hA : A.PosSemidef) (hP : IsOrthProj P)
    (hAP : A * P = A) {τ : ℝ} (hτ : 0 < τ) :
    IsOrthProj (P * lowProj τ A) ∧ P * (P * lowProj τ A) = P * lowProj τ A ∧
      τ * ((P.rank : ℝ) - ((P * lowProj τ A).rank : ℝ)) ≤ A.trace ∧
      ∀ u : Fin kk → ℝ, u ⬝ᵥ (((P * lowProj τ A)ᵀ * A * (P * lowProj τ A)) *ᵥ u) ≤
        τ * ∑ x, u x ^ 2 := by
  have hAs : A.IsSymm := pj_symm hA.isHermitian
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
  -- `1 - E` is a multiple of `A`
  have hker : (1 - E) * P = 1 - E := by
    have h1 : 1 - E = cfc (fun t : ℝ => if t ≤ τ then (0 : ℝ) else t⁻¹) A * A := by
      have h2 : 1 - E = cfc (fun t : ℝ => 1 - if t ≤ τ then (1 : ℝ) else 0) A := by
        rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) _ A (pj_cont A _) (pj_cont A _),
          cfc_const_one ℝ A (show IsSelfAdjoint A from hA.isHermitian)]
        rfl
      have h3 := cfc_mul (fun t : ℝ => if t ≤ τ then (0 : ℝ) else t⁻¹) (fun t => t) A
        (pj_cont A _) (pj_cont A _)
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
    rw [pj_rank hP.2, pj_rank hidem, ← trace_sub, h1, ← pj_rank hI]
    exact hEr
  · have h1 : (P * E)ᵀ * A * (P * E) = E * A * E := by
      rw [transpose_mul, hEs.eq, hP.1.eq, Matrix.mul_assoc E P A, hPA, ← Matrix.mul_assoc _ P E,
        Matrix.mul_assoc E A P, hAP]
    rw [h1]
    exact hEf u

/-! ### The output of a source at a positive solution -/

/-- The root identity `C⁻¹ = L − i` forces `C` to be invertible. -/
private lemma pj_unit {d : RespData l} (hd : SrcRoot d) : IsUnit d.C.det := by
  obtain ⟨-, -, -, -, -, hroot⟩ := hd
  by_contra hn
  rw [Matrix.nonsing_inv_apply_not_isUnit d.C hn] at hroot
  obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
  have := congrArg (fun M => (M x x).im) hroot
  simp at this

/-- The Ward identity `Im C = C*C` entrywise, for a positive solution. -/
private lemma pj_ward {d : RespData l} (hd : SrcRoot d) :
    (d.C.map Complex.im).map Complex.ofReal = d.Cᴴ * d.C := by
  have hu : IsUnit d.C.det := pj_unit hd
  obtain ⟨-, -, -, -, hL, hroot⟩ := hd
  set M := d.C with hM
  set A : Matrix (Site l) (Site l) ℂ := (realL d).map Complex.ofReal with hA
  have huH : IsUnit Mᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_star.2 hu
  have hAH : Aᴴ = A := by rw [hA, pj_conjTranspose_map, hL.eq]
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
      rw [hMH, hroot, add_sub_sub_cancel, ← add_smul]
      congr 1
      ring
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
private lemma pj_C {d : RespData l} (hβ : 0 < d.β) (x z : Site l) :
    d.C x z = ((√(d.β * d.y x) : ℝ) : ℂ) * d.G x z * ((√(d.β * d.y z) : ℝ) : ℂ) := by
  rw [RespData.C, of_apply, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  have h : ((√d.β : ℝ) : ℂ) * ((√d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  push_cast
  linear_combination (-(((√(d.y x) : ℝ) : ℂ) * d.G x z * ((√(d.y z) : ℝ) : ℂ))) * h

/-- `U = RGS = C(R⁻¹S)`. -/
private lemma pj_U {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    srcU d S = d.C * (diagonal (jumpRinv d) * S).map Complex.ofReal := by
  obtain ⟨-, hβ, hy, -, -, -⟩ := hd
  ext x j
  rw [srcU, Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : ((√(d.β * d.y z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy z))).ne'
  rw [pj_C hβ, map_apply, map_apply, diagonal_mul, jumpRinv]
  push_cast
  field_simp

/-- The Gram of a source is `U*U`. -/
private lemma pj_gram {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcGram d S).map Complex.ofReal = (srcU d S)ᴴ * srcU d S := by
  have h1 : srcGram d S =
      (diagonal (jumpRinv d) * S)ᵀ * d.C.map Complex.im * (diagonal (jumpRinv d) * S) := by
    obtain ⟨-, hβ, hy, -, -, -⟩ := hd
    have h2 : d.G.map Complex.im =
        diagonal (jumpRinv d) * d.C.map Complex.im * diagonal (jumpRinv d) := by
      ext x z
      have hz : √(d.β * d.y z) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy z))).ne'
      have hx : √(d.β * d.y x) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
      rw [mul_diagonal, diagonal_mul, map_apply, map_apply, pj_C hβ, jumpRinv, jumpRinv,
        Complex.im_mul_ofReal, Complex.im_ofReal_mul]
      field_simp
    rw [srcGram, h2, transpose_mul, diagonal_transpose]
    simp only [Matrix.mul_assoc]
  rw [h1, pj_U hd, conjTranspose_mul, pj_conjTranspose_map, pj_map_mul, pj_map_mul, pj_ward hd]
  simp only [Matrix.mul_assoc]

/-- The Gram of a source is symmetric. -/
private lemma pj_gram_symm {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcGram d S).IsSymm := by
  refine Matrix.map_injective Complex.ofReal_injective ?_
  change (srcGram d S)ᵀ.map Complex.ofReal = (srcGram d S).map Complex.ofReal
  rw [← pj_conjTranspose_map, pj_gram hd, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The form of the Gram is the square norm of the output. -/
private lemma pj_quad {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (v : Fin kk → ℝ) :
    v ⬝ᵥ (srcGram d S *ᵥ v) = ∑ x, ‖(srcU d S *ᵥ fun j => (v j : ℂ)) x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : ((∑ x, ‖(srcU d S *ᵥ fun j => (v j : ℂ)) x‖ ^ 2 : ℝ) : ℂ) =
      star (srcU d S *ᵥ fun j => (v j : ℂ)) ⬝ᵥ (srcU d S *ᵥ fun j => (v j : ℂ)) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [h1, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← pj_gram hd]
  simp [dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Real right multiplication acts on the output. -/
private lemma pj_U_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (M : Matrix (Fin kk) (Fin kk) ℝ) :
    srcU d (S * M) = srcU d S * M.map Complex.ofReal := by
  rw [srcU, srcU, pj_map_mul]
  simp only [Matrix.mul_assoc]

/-- Real right multiplication acts on the Gram. -/
private lemma pj_gram_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (M : Matrix (Fin kk) (Fin kk) ℝ) : srcGram d (S * M) = Mᵀ * srcGram d S * M := by
  rw [srcGram, srcGram, transpose_mul]
  simp only [Matrix.mul_assoc]

/-! ### The correction of the output and the fourth powers -/

section Core

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The correction `E = 𝔥^{1/2}FX` with `‖X‖² ≤ τ`, `‖F‖ ≤ ε`, `𝔥_xx ≤ C₇w_x`: for `ζ = ε√τ`,
`‖E‖ ≤ ζ` and `‖E_x‖² ≤ C₇ζ²w_x`, proof of Lemma 10 [co:source]. -/
private lemma pj_corr {L : Matrix ι ι ℝ} (hL : L.IsSymm) {F : Matrix ι ι ℂ}
    {X : Matrix ι (Fin kk) ℝ} {w : ι → ℝ} {C₇ τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (h𝔥 : ∀ x, dpow 1.02 L x x ≤ C₇ * w x)
    (hF : ∀ f : ι → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ ε ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (hX : ∀ v : Fin kk → ℝ, ∑ x, (X *ᵥ v) x ^ 2 ≤ τ * ∑ j, v j ^ 2) :
    (∀ v : Fin kk → ℂ, ∑ x, ‖(((dpow 0.51 L).map Complex.ofReal * F * X.map Complex.ofReal) *ᵥ v)
      x‖ ^ 2 ≤ (ε * √τ) ^ 2 * ∑ j, ‖v j‖ ^ 2) ∧
    ∀ x, ∑ j, ‖((dpow 0.51 L).map Complex.ofReal * F * X.map Complex.ofReal) x j‖ ^ 2 ≤
      C₇ * (ε * √τ) ^ 2 * w x := by
  obtain ⟨hHt, hHH, -, hHn⟩ := pj_half hL
  set H := dpow 0.51 L with hHdef
  set Hc : Matrix ι ι ℂ := H.map Complex.ofReal with hHcdef
  set Xc : Matrix ι (Fin kk) ℂ := X.map Complex.ofReal with hXcdef
  have hζ2 : (ε * √τ) ^ 2 = ε ^ 2 * τ := by rw [mul_pow, Real.sq_sqrt hτ.le]
  have hXq : ∀ v : Fin kk → ℂ, ∑ x, ‖(Xc *ᵥ v) x‖ ^ 2 ≤ τ * ∑ j, ‖v j‖ ^ 2 :=
    fun v => pj_of_real hX v
  constructor
  · intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    calc ∑ x, ‖(Hc *ᵥ (F *ᵥ (Xc *ᵥ v))) x‖ ^ 2 ≤ 1 * ∑ x, ‖(F *ᵥ (Xc *ᵥ v)) x‖ ^ 2 :=
          pj_of_real hHn _
      _ ≤ 1 * (ε ^ 2 * ∑ x, ‖(Xc *ᵥ v) x‖ ^ 2) := by gcongr; exact hF _
      _ ≤ 1 * (ε ^ 2 * (τ * ∑ j, ‖v j‖ ^ 2)) := by gcongr; exact hXq v
      _ = (ε * √τ) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by rw [hζ2]; ring
  · intro x
    have hXn : ‖Xc‖ ≤ √τ :=
      pj_opNorm_le (Real.sqrt_nonneg _) fun v => by rw [Real.sq_sqrt hτ.le]; exact hXq v
    have hFn : ‖F‖ ≤ ε := pj_opNorm_le hε hF
    have hHc : ∑ j, ‖(Hcᴴ *ᵥ Pi.single x 1) j‖ ^ 2 = dpow 1.02 L x x := by
      rw [← pj_row, ← hHH, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : H j x = H x j := congrFun (congrFun hHt x) j
      rw [hHcdef, map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, h1, sq]
    rw [pj_row, conjTranspose_mul, conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    calc ∑ j, ‖(Xcᴴ *ᵥ (Fᴴ *ᵥ (Hcᴴ *ᵥ Pi.single x 1))) j‖ ^ 2
        ≤ ‖Xcᴴ‖ ^ 2 * ∑ j, ‖(Fᴴ *ᵥ (Hcᴴ *ᵥ Pi.single x 1)) j‖ ^ 2 := pj_sum_le _ _
      _ ≤ ‖Xcᴴ‖ ^ 2 * (‖Fᴴ‖ ^ 2 * ∑ j, ‖(Hcᴴ *ᵥ Pi.single x 1) j‖ ^ 2) := by
          gcongr
          exact pj_sum_le _ _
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

omit [Fintype ι] [DecidableEq ι] in
/-- Right multiplication by a real matrix of norm at most `b` costs `b²` in each row. -/
private lemma pj_row_mul [Finite ι] (A : Matrix ι (Fin kk) ℂ) {M : Matrix (Fin kk) (Fin kk) ℝ}
    {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ v : Fin kk → ℝ, ∑ j, (M *ᵥ v) j ^ 2 ≤ b ^ 2 * ∑ j, v j ^ 2) (x : ι) :
    ∑ j, ‖(A * M.map Complex.ofReal) x j‖ ^ 2 ≤ b ^ 2 * ∑ j, ‖A x j‖ ^ 2 := by
  classical
  cases nonempty_fintype ι
  rw [pj_row, conjTranspose_mul, ← mulVec_mulVec]
  refine (pj_sum_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose, ← pj_row]
  have hMop : ‖M.map Complex.ofReal‖ ≤ b := pj_opNorm_le hb fun v => pj_of_real hM v
  gcongr

/-- The quantity `F` of the changed output `diag(r)(U + E)N` with the weights `r⁴w`: the factor
`r⁴` cancels, `N` costs its norm, and `E` adds `C₇^{1/4}ζ` to the fourth root, by Minkowski's
inequality; the last step of the proof of Lemma 10 [co:source]. -/
private lemma pj_fourth (U E : Matrix ι (Fin kk) ℂ) (N : Matrix (Fin kk) (Fin kk) ℝ)
    {r w : ι → ℝ} {C₇ ζ nb : ℝ} (hw : ∀ x, 0 < w x) (hr : ∀ x, 0 < r x) (hC : 0 ≤ C₇)
    (hζ0 : 0 ≤ ζ) (hnb0 : 0 ≤ nb)
    (hN : ∀ v : Fin kk → ℝ, ∑ j, (N *ᵥ v) j ^ 2 ≤ nb ^ 2 * ∑ j, v j ^ 2)
    (hE : ∀ v : Fin kk → ℂ, ∑ x, ‖(E *ᵥ v) x‖ ^ 2 ≤ ζ ^ 2 * ∑ j, ‖v j‖ ^ 2)
    (hErow : ∀ x, ∑ j, ‖E x j‖ ^ 2 ≤ C₇ * ζ ^ 2 * w x) :
    fourth (diagonal (fun x => (r x : ℂ)) * (U + E) * N.map Complex.ofReal)
        (fun x => r x ^ 4 * w x) kk ≤
      (nb * (fourth U w kk ^ (1 / 4 : ℝ) + C₇ ^ (1 / 4 : ℝ) * ζ)) ^ 4 := by
  set R : Matrix ι ι ℂ := diagonal (fun x => (r x : ℂ)) with hRdef
  set a : ι → ℝ := fun x => √(∑ j, ‖U x j‖ ^ 2) with hadef
  set b : ι → ℝ := fun x => √(∑ j, ‖E x j‖ ^ 2) with hbdef
  have ha0 : ∀ x, 0 ≤ a x := fun x => Real.sqrt_nonneg _
  have hb0 : ∀ x, 0 ≤ b x := fun x => Real.sqrt_nonneg _
  have ha2 : ∀ x, a x ^ 2 = ∑ j, ‖U x j‖ ^ 2 := fun x =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb2 : ∀ x, b x ^ 2 = ∑ j, ‖E x j‖ ^ 2 := fun x =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set t : ι → ℝ := fun x => ((kk : ℝ) * w x)⁻¹ with htdef
  have ht0 : ∀ x, 0 ≤ t x := fun x =>
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg kk) (hw x).le)
  -- rows of the new output
  have hrow : ∀ x, ∑ j, ‖(R * (U + E) * N.map Complex.ofReal) x j‖ ^ 2 ≤
      nb ^ 2 * (r x ^ 2 * (a x + b x) ^ 2) := by
    intro x
    refine (pj_row_mul _ hnb0 hN x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have h1 : ∀ j, (R * (U + E)) x j = (r x : ℂ) * (U x j + E x j) := fun j => by
      rw [hRdef, diagonal_mul, Matrix.add_apply]
    simp only [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr x).le, mul_pow,
      ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 := pj_sqrt_add_le (fun j => U x j) (fun j => E x j)
    have h3 : 0 ≤ ∑ j, ‖U x j + E x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sq_sqrt h3]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  -- the fourth power of the new output
  have hF : fourth (R * (U + E) * N.map Complex.ofReal) (fun x => r x ^ 4 * w x) kk ≤
      nb ^ 4 * ∑ x, (a x + b x) ^ 4 * t x := by
    rw [fourth, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hr4 : r x ^ 4 ≠ 0 := pow_ne_zero _ (hr x).ne'
    have h0 : 0 ≤ ∑ j, ‖(R * (U + E) * N.map Complex.ofReal) x j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ j, ‖(R * (U + E) * N.map Complex.ofReal) x j‖ ^ 2) ^ 2 /
          (kk * (r x ^ 4 * w x))
        ≤ (nb ^ 2 * (r x ^ 2 * (a x + b x) ^ 2)) ^ 2 / (kk * (r x ^ 4 * w x)) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 (hrow x) 2)
            (mul_nonneg (Nat.cast_nonneg kk) (mul_nonneg (by positivity) (hw x).le))
      _ = r x ^ 4 * (nb ^ 4 * (a x + b x) ^ 4) / (r x ^ 4 * (kk * w x)) := by ring_nf
      _ = nb ^ 4 * ((a x + b x) ^ 4 * t x) := by
          rw [mul_div_mul_left _ _ hr4, htdef, div_eq_mul_inv]
          ring
  have hFU : fourth U w kk = ∑ x, a x ^ 4 * t x := by
    rw [fourth]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ha2, htdef, div_eq_mul_inv]
    ring
  -- the fourth power of `E`
  have hFE : ∑ x, b x ^ 4 * t x ≤ C₇ * ζ ^ 4 := by
    have h1 : ∀ x, b x ^ 4 * t x ≤ C₇ * ζ ^ 2 / kk * b x ^ 2 := fun x => by
      have hw0 : w x ≠ 0 := (hw x).ne'
      calc b x ^ 4 * t x = (b x ^ 2 * b x ^ 2) / (kk * w x) := by
            rw [htdef, div_eq_mul_inv]; ring
        _ ≤ (b x ^ 2 * (C₇ * ζ ^ 2 * w x)) / (kk * w x) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((hb2 x).le.trans (hErow x)) (sq_nonneg _))
              (mul_nonneg (Nat.cast_nonneg kk) (hw x).le)
        _ = (b x ^ 2 * (C₇ * ζ ^ 2)) / kk := by
            rw [← mul_assoc, mul_div_mul_right _ _ hw0]
        _ = C₇ * ζ ^ 2 / kk * b x ^ 2 := by ring
    have hHS : ∑ x, b x ^ 2 ≤ kk * ζ ^ 2 := by
      have h := pj_hs_le hE
      rw [Fintype.card_fin] at h
      simpa only [hb2] using h
    calc ∑ x, b x ^ 4 * t x ≤ ∑ x, C₇ * ζ ^ 2 / kk * b x ^ 2 := Finset.sum_le_sum fun x _ => h1 x
      _ = C₇ * ζ ^ 2 / kk * ∑ x, b x ^ 2 := by rw [Finset.mul_sum]
      _ ≤ C₇ * ζ ^ 2 / kk * (kk * ζ ^ 2) :=
          mul_le_mul_of_nonneg_left hHS (div_nonneg (by positivity) (Nat.cast_nonneg kk))
      _ ≤ C₇ * ζ ^ 4 := by
          rcases Nat.eq_zero_or_pos kk with h0 | hpos
          · rw [h0, Nat.cast_zero, div_zero, zero_mul]
            positivity
          · have hkR : (kk : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
            refine le_of_eq ?_
            field_simp
  have hS0 : 0 ≤ ∑ x, (a x + b x) ^ 4 * t x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (ht0 x)
  have hFE0 : 0 ≤ ∑ x, b x ^ 4 * t x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (ht0 x)
  have hFEr : (∑ x, b x ^ 4 * t x) ^ (1 / 4 : ℝ) ≤ C₇ ^ (1 / 4 : ℝ) * ζ := by
    calc (∑ x, b x ^ 4 * t x) ^ (1 / 4 : ℝ) ≤ (C₇ * ζ ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hFE0 hFE (by norm_num)
      _ = C₇ ^ (1 / 4 : ℝ) * ζ := by rw [Real.mul_rpow hC (by positivity), pj_rpow_four hζ0]
  have hroot : (∑ x, (a x + b x) ^ 4 * t x) ^ (1 / 4 : ℝ) ≤
      fourth U w kk ^ (1 / 4 : ℝ) + C₇ ^ (1 / 4 : ℝ) * ζ := by
    rw [hFU]
    exact (pj_mink_four a b t ha0 hb0 ht0).trans (add_le_add le_rfl hFEr)
  have hpow : ((∑ x, (a x + b x) ^ 4 * t x) ^ (1 / 4 : ℝ)) ^ 4 = ∑ x, (a x + b x) ^ 4 * t x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  refine hF.trans ?_
  rw [mul_pow, ← hpow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) hroot 4)
    (by positivity)

omit [DecidableEq ι] in
/-- `F` is monotone in the row norms of the output. -/
private lemma pj_fourth_mono {U V : Matrix ι (Fin kk) ℂ} {w : ι → ℝ} (hw : ∀ x, 0 < w x)
    (h : ∀ x, ∑ j, ‖U x j‖ ^ 2 ≤ ∑ j, ‖V x j‖ ^ 2) : fourth U w kk ≤ fourth V w kk :=
  Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (h x) 2)
    (mul_nonneg (Nat.cast_nonneg kk) (hw x).le)

end Core

/-! ### Lemma 10 for pairs -/

/-- The output at the new state: `U' = diag(r)(U + 𝔥^{1/2}F𝔥^{1/2}R⁻¹S)` and the new weights
`Kc'_x = r_x⁴Kc_x`, from (15.11) [co:sand]. -/
private lemma pj_out {d d' : RespData l} (hd : SrcRoot d) (hd' : SrcRoot d')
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
    rw [Real.sq_sqrt (Real.sqrt_pos.1 (hr x)).le, RespData.y, hν]
    simp only [Complex.add_im, Complex.im_ofReal_mul]
    rw [mul_add, mul_one]
    rfl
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
    rw [pj_U hd', hC, pj_U hd, pj_map_mul (dpow 0.51 (realL d))]
    nth_rewrite 2 [hD]
    rw [Matrix.mul_assoc, ← pj_map_mul, hR]
    simp only [Matrix.mul_assoc, Matrix.add_mul]
  · funext x
    rw [jumpW, jumpW, hβ, hy']
    ring

/-- The trace bound behind the dimension loss: `Tr((R⁻¹S)ᵀ𝔥(R⁻¹S)) ≤ 2C₇Bk`, first display of
the proof of Lemma 10 [co:source]. -/
private lemma pj_trace {d : RespData l} (hd : SrcRoot d) (p : Fin kk → Site l)
    {S : Matrix (Site l) (Fin kk) ℝ} {C₇ B : ℝ} (hC₇ : 0 ≤ C₇) (hB : 0 ≤ B)
    (hy : ∀ x, d.y x ≤ 2) (h𝔥 : ∀ x, dpow 1.02 (realL d) x x ≤ C₇ * jumpW d x)
    (hsupp : ∀ x, (∀ i, p i ≠ x) → ∀ j, S x j = 0)
    (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) :
    ((diagonal (jumpRinv d) * S)ᵀ * dpow 1.02 (realL d) * (diagonal (jumpRinv d) * S)).trace ≤
      2 * C₇ * B * kk := by
  classical
  obtain ⟨-, hβ, hy0, -, hL, -⟩ := hd
  have hpsd : (diagonal (jumpRinv d) * dpow 1.02 (realL d) * diagonal (jumpRinv d)).PosSemidef := by
    have h := (pj_half hL).2.2.1.mul_mul_conjTranspose_same (diagonal (jumpRinv d))
    rwa [conjTranspose_eq_transpose_of_trivial, diagonal_transpose] at h
  have h1 := trace_support_le (s := √B) hpsd S (Finset.univ.image p)
    (fun x hx j => hsupp x (fun i hi => hx (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)) j)
    (by simpa only [Real.sq_sqrt hB] using hS)
  have h2 : (diagonal (jumpRinv d) * S)ᵀ * dpow 1.02 (realL d) * (diagonal (jumpRinv d) * S) =
      Sᵀ * (diagonal (jumpRinv d) * dpow 1.02 (realL d) * diagonal (jumpRinv d)) * S := by
    rw [transpose_mul, diagonal_transpose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  refine h1.trans ?_
  rw [Real.sq_sqrt hB]
  have h3 : ∀ x, (diagonal (jumpRinv d) * dpow 1.02 (realL d) * diagonal (jumpRinv d)) x x ≤
      2 * C₇ := by
    intro x
    have hby : 0 < d.β * d.y x := mul_pos hβ (hy0 x)
    have hinv : jumpRinv d x * jumpRinv d x = (d.β * d.y x)⁻¹ := by
      rw [jumpRinv, ← mul_inv, Real.mul_self_sqrt hby.le]
    have h4 : (d.β * d.y x)⁻¹ * jumpW d x = d.y x := by
      have := hβ.ne'
      have := (hy0 x).ne'
      rw [jumpW]
      field_simp
    rw [mul_diagonal, diagonal_mul]
    calc jumpRinv d x * dpow 1.02 (realL d) x x * jumpRinv d x
        = (d.β * d.y x)⁻¹ * dpow 1.02 (realL d) x x := by rw [← hinv]; ring
      _ ≤ (d.β * d.y x)⁻¹ * (C₇ * jumpW d x) :=
          mul_le_mul_of_nonneg_left (h𝔥 x) (inv_nonneg.2 hby.le)
      _ = C₇ * d.y x := by rw [mul_left_comm, h4]
      _ ≤ 2 * C₇ := by nlinarith [hy x]
  have hcard : ((Finset.univ.image p).card : ℝ) ≤ kk := by
    have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin kk))) (f := p)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  calc B * ∑ x ∈ Finset.univ.image p,
        (diagonal (jumpRinv d) * dpow 1.02 (realL d) * diagonal (jumpRinv d)) x x
      ≤ B * ∑ _x ∈ Finset.univ.image p, 2 * C₇ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h3 x) hB
    _ = 2 * C₇ * B * (Finset.univ.image p).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * C₇ * B * kk := mul_le_mul_of_nonneg_left hcard (by positivity)

/-- The lower bound `‖diag(r)(Uv + Ev)‖ ≥ (1 − θ − 2ζ)‖v‖` in the proof of Lemma 10 [co:source]. -/
private lemma pj_lower {ι : Type*} [Fintype ι] {a b : ι → ℂ} {r : ι → ℝ}
    {θ ζ s : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 4) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1 / 16) (hs : 0 ≤ s)
    (hr : ∀ x, 0 < r x) (hr1 : ∀ x, |r x - 1| ≤ ζ) (ha : (1 - θ) * s ≤ ∑ x, ‖a x‖ ^ 2)
    (hb : ∑ x, ‖b x‖ ^ 2 ≤ ζ ^ 2 * s) :
    (1 - θ - 2 * ζ) ^ 2 * s ≤ ∑ x, ‖(r x : ℂ) * (a x + b x)‖ ^ 2 := by
  set σ := √s with hσdef
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = s := Real.sq_sqrt hs
  have h1 : (1 - θ) * σ ≤ √(∑ x, ‖a x‖ ^ 2) := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ (1 - θ) * σ)]
    refine Real.sqrt_le_sqrt (le_trans ?_ ha)
    rw [← hσ2]
    nlinarith [mul_nonneg (mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ)) (sq_nonneg σ)]
  have h2 : √(∑ x, ‖b x‖ ^ 2) ≤ ζ * σ := by
    rw [← Real.sqrt_sq (mul_nonneg hζ0 hσ0)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, hσ2]
    exact hb
  set Y := √(∑ x, ‖a x + b x‖ ^ 2) with hYdef
  have hY2 : Y ^ 2 = ∑ x, ‖a x + b x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h3 : (1 - θ - ζ) * σ ≤ Y := by
    have htri := pj_sqrt_add_le (fun x => a x + b x) (fun x => -b x)
    simp only [add_neg_cancel_right, norm_neg] at htri
    linarith
  have h4 : (1 - ζ) ^ 2 * Y ^ 2 ≤ ∑ x, ‖(r x : ℂ) * (a x + b x)‖ ^ 2 := by
    rw [hY2, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr x).le, mul_pow]
    have h5 : 1 - ζ ≤ r x := by linarith [(abs_le.mp (hr1 x)).1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h5 2) (sq_nonneg _)
  refine le_trans ?_ h4
  have h6 : (1 - θ - 2 * ζ) * σ ≤ (1 - ζ) * Y := by
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ ζ * θ + ζ ^ 2) hσ0,
      mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - ζ)]
  rw [← hσ2, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith) hσ0) h6 2

/-- Lemma 10 [co:source] for pairs: the source after a join. -/
theorem source_pair : SourcePairStmt := by
  intro C₇ hC₇
  refine ⟨4 * C₇, by linarith, ?_⟩
  intro l _ kk p d d' q B θ τ ε _ hd hd' hy h𝔥 hτ hε hCζ hsand hB hθ0 hθ hsupp hP hSP hS hgram q' ζ
  obtain ⟨S, P⟩ := q
  dsimp only at hsupp hP hSP hS hgram ⊢
  obtain ⟨u, F, -, hβ, hr, hr1, hF, hν, hC⟩ := hsand
  have hζ0 : 0 ≤ ζ := mul_nonneg hε (Real.sqrt_nonneg _)
  have hζ16 : ζ ≤ 1 / 16 := by
    have : 4 * C₇ * ζ ≤ 1 / 4 := hCζ
    nlinarith
  have hL : (realL d).IsSymm := hd.2.2.2.2.1
  have hw : ∀ x, 0 < jumpW d x := fun x => mul_pos hd.2.1 (pow_pos (hd.2.2.1 x) 2)
  -- the restriction
  set B₀ := diagonal (jumpRinv d) * S with hB₀
  set A₀ := B₀ᵀ * dpow 1.02 (realL d) * B₀ with hA₀
  obtain ⟨hHt, hHH, h𝔥psd, -⟩ := pj_half hL
  have hB₀P : B₀ * P = B₀ := by rw [hB₀, Matrix.mul_assoc, hSP]
  have hA₀psd : A₀.PosSemidef := by
    have h := h𝔥psd.conjTranspose_mul_mul_same B₀
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hP', hPP', hdim, hform⟩ :=
    pj_cut hA₀psd hP (by rw [hA₀, Matrix.mul_assoc, hB₀P]) hτ
  obtain ⟨P', hP'def⟩ : ∃ P', P' = P * lowProj τ A₀ := ⟨_, rfl⟩
  rw [← hP'def] at hP' hPP' hdim hform
  have hq' : q' = (S * P' * srcNorm (srcGram d' (S * P')) P', P') := by rw [hP'def]; rfl
  -- the correction of the output
  set X := dpow 0.51 (realL d) * (B₀ * P') with hXdef
  have hX : ∀ v : Fin kk → ℝ, ∑ x, (X *ᵥ v) x ^ 2 ≤ τ * ∑ j, v j ^ 2 := fun v => by
    have h1 : Xᵀ * X = P'ᵀ * A₀ * P' := by
      rw [hXdef, hA₀, ← hHH, transpose_mul, transpose_mul, hHt]
      simp only [Matrix.mul_assoc]
    rw [pj_sum_sq, h1]
    exact hform v
  obtain ⟨hE, hErow⟩ := pj_corr hL hτ hε h𝔥 hF hX
  set E := (dpow 0.51 (realL d)).map Complex.ofReal * F * X.map Complex.ofReal with hEdef
  obtain ⟨hU', hW'⟩ := pj_out hd hd' (S * P') hβ hr hν hC
  rw [← Matrix.mul_assoc (diagonal (jumpRinv d)) S P', ← hB₀, ← hXdef, ← hEdef] at hU'
  -- the form bound of the new Gram on the range of `P'`
  set c : ℝ := 1 - θ - 2 * ζ with hcdef
  have hc58 : 5 / 8 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hP'v : ∀ v : Fin kk → ℝ, P' *ᵥ (P' *ᵥ v) = P' *ᵥ v := fun v => by
    rw [mulVec_mulVec, hP'.2]
  have hlow : ∀ v : Fin kk → ℝ, c ^ 2 * ∑ j, (P' *ᵥ v) j ^ 2 ≤
      v ⬝ᵥ (srcGram d' (S * P') *ᵥ v) := by
    intro v
    have hv : v ⬝ᵥ (srcGram d' (S * P') *ᵥ v) =
        (P' *ᵥ v) ⬝ᵥ (srcGram d' (S * P') *ᵥ (P' *ᵥ v)) := by
      have h1 : srcGram d' (S * P') = P'ᵀ * srcGram d' (S * P') * P' := by
        rw [← pj_gram_mul, Matrix.mul_assoc, hP'.2]
      conv_lhs => rw [h1]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hv]
    set v' := P' *ᵥ v with hv'
    have hPv : P *ᵥ v' = v' := by rw [hv', mulVec_mulVec, hPP']
    have hPv' : P' *ᵥ v' = v' := hP'v v
    have hs0 : 0 ≤ ∑ j, v' j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hU : (1 - θ) * ∑ j, v' j ^ 2 ≤
        ∑ x, ‖(srcU d (S * P') *ᵥ fun j => (v' j : ℂ)) x‖ ^ 2 := by
      have h1 := (abs_le.1 (hgram v')).1
      rw [sub_mulVec, dotProduct_sub, hPv, ← pj_sq] at h1
      have h2 : v' ⬝ᵥ (srcGram d (S * P') *ᵥ v') = v' ⬝ᵥ (srcGram d S *ᵥ v') := by
        rw [pj_gram_mul, ← mulVec_mulVec, ← mulVec_mulVec, hPv', dotProduct_mulVec,
          vecMul_transpose, hPv']
      rw [← pj_quad hd, h2]
      linarith
    have hEv := hE fun j => (v' j : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hEv
    have h3 := pj_lower hθ0 hθ hζ0 hζ16 hs0 hr hr1 hU hEv
    rw [pj_quad hd', hU', ← mulVec_mulVec]
    simpa only [mulVec_diagonal, add_mulVec, Pi.add_apply] using h3
  -- the normalization
  have hAs : (srcGram d' (S * P')).IsSymm := pj_gram_symm hd' _
  have hP'A : P' * srcGram d' (S * P') = srcGram d' (S * P') := by
    rw [pj_gram_mul, hP'.1.eq]
    simp only [← Matrix.mul_assoc]
    rw [hP'.2]
  obtain ⟨hNs, hPN, hNAN, hNn⟩ := srcNorm_spec hAs hP' hP'A (pow_pos hc0 2) hlow
  rw [hq']
  set N := srcNorm (srcGram d' (S * P')) P' with hNdef
  have hNP : N * P' = N := by
    have h := congrArg transpose hPN
    rwa [transpose_mul, hNs.eq, hP'.1.eq] at h
  set nb : ℝ := 1 / c with hnbdef
  have hnb0 : 0 ≤ nb := by positivity
  have hN : ∀ v : Fin kk → ℝ, ∑ j, (N *ᵥ v) j ^ 2 ≤ nb ^ 2 * ∑ j, v j ^ 2 := by
    simpa only [hnbdef, div_pow, one_pow] using hNn
  have hC0 : 0 ≤ 4 * C₇ * (θ + ζ) := by positivity
  have hnbC : nb ≤ 1 + 4 * C₇ * (θ + ζ) := by
    have h1 : nb ≤ 1 + 4 * (θ + ζ) := by
      rw [hnbdef, div_le_iff₀ hc0]
      nlinarith [mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ 1 / 4 - θ),
        mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ 1 / 16 - ζ),
        mul_nonneg hζ0 (by linarith : (0 : ℝ) ≤ 1 / 16 - ζ)]
    have h2 : 4 * (θ + ζ) ≤ 4 * C₇ * (θ + ζ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  refine ⟨fun x hx j => ?_, hP', ?_, ?_, fun v => ?_, ?_, ?_⟩
  · change (S * P' * N) x j = 0
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hsupp x hx i, zero_mul]
  · change S * P' * N * P' = S * P' * N
    rw [Matrix.mul_assoc, hNP]
  · change srcGram d' (S * P' * N) = P'
    rw [pj_gram_mul, hNs.eq, hNAN]
  · change ∑ x, ((S * P' * N) *ᵥ v) x ^ 2 ≤ _
    rw [Matrix.mul_assoc, hPN, ← mulVec_mulVec]
    calc ∑ x, (S *ᵥ (N *ᵥ v)) x ^ 2 ≤ B * ∑ j, (N *ᵥ v) j ^ 2 := hS _
      _ ≤ B * (nb ^ 2 * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_left (hN v) hB
      _ ≤ B * ((1 + 4 * C₇ * (θ + ζ)) ^ 2 * ∑ j, v j ^ 2) := by gcongr
      _ = B * (1 + 4 * C₇ * (θ + ζ)) ^ 2 * ∑ j, v j ^ 2 := by ring
  · change srcF d' (S * P' * N) ≤ _
    have hC₇0 : (0 : ℝ) ≤ C₇ := by linarith
    have hfour := pj_fourth (srcU d (S * P')) E N hw hr hC₇0 hζ0 hnb0 hN hE hErow
    rw [srcF, pj_U_mul, hU', hW']
    refine hfour.trans ?_
    have hFm : fourth (srcU d (S * P')) (jumpW d) kk ≤ srcF d S := by
      refine pj_fourth_mono hw fun x => ?_
      rw [pj_U_mul]
      have hP'n : ∀ v : Fin kk → ℝ, ∑ j, (P' *ᵥ v) j ^ 2 ≤ 1 ^ 2 * ∑ j, v j ^ 2 := fun v => by
        have h1 : (1 - P').PosSemidef := by
          have h2 := posSemidef_conjTranspose_mul_self (1 - P')
          rwa [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, hP'.1.eq,
            sub_mul, one_mul, mul_sub, mul_one, hP'.2, sub_self, sub_zero] at h2
        have h3 := h1.dotProduct_mulVec_nonneg v
        rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h3
        rw [pj_sum_sq, hP'.1.eq, hP'.2, pj_sq]
        linarith
      have h4 := pj_row_mul (srcU d S) zero_le_one hP'n x
      rwa [one_pow, one_mul] at h4
    have hF0 : 0 ≤ fourth (srcU d (S * P')) (jumpW d) kk :=
      Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg kk) (hw x).le)
    have hC₇r : C₇ ^ (1 / 4 : ℝ) ≤ 4 * C₇ := by
      have h1 : C₇ ^ (1 / 4 : ℝ) ≤ C₇ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hC₇ (by norm_num)
      rw [Real.rpow_one] at h1
      linarith
    have hr0 : 0 ≤ fourth (srcU d (S * P')) (jumpW d) kk ^ (1 / 4 : ℝ) := Real.rpow_nonneg hF0 _
    gcongr
  · change (P.rank : ℝ) - 2 * C₇ * B * kk / τ ≤ (P'.rank : ℝ)
    have h1 := hdim.trans (pj_trace hd p (by linarith) hB (fun x => (hy x).2) h𝔥 hsupp hS)
    have h2 : (P.rank : ℝ) - P'.rank ≤ 2 * C₇ * B * kk / τ := by
      rw [le_div_iff₀ hτ, mul_comm]
      exact h1
    linarith

/-- The join adapter: the first line of (15.3) as exported by `jump_rest'` is the sandwich form
with every `ε ≥ t₃`, `ζ ≥ t₂`. -/
theorem jumpSand_of_rest {d d' : RespData l} {ε ζ : ℝ} (hm : d'.m = d.m) (hβ : d'.β = d.β)
    (hζ : ζ ≤ 1 / 2)
    (h : ∃ (u : Site l → ℂ) (F : Matrix (Site l) (Site l) ℂ) (R : Matrix (Site l) (Site l) ℂ)
      (t₂ t₃ : ℝ), 0 ≤ t₃ ∧ t₃ ≤ ε ∧ t₂ ≤ ζ ∧ (∀ x, |Real.sqrt (1 + (u x).im) - 1| ≤ t₂) ∧
      (∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ t₃ ^ 2 * ∑ x, ‖f x‖ ^ 2) ∧
      d'.ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
      d'.C = diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) * R *
        diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) ∧
      R - d.C = (dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d)).map Complex.ofReal) : JumpSand d d' ε ζ := by
  obtain ⟨u, F, R, t₂, t₃, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨u, F, hm, hβ, fun x => ?_, fun x => (h3 x).trans h2, fun f => (h4 f).trans ?_, h5, ?_⟩
  · have := (abs_le.1 ((h3 x).trans h2)).1
    change 0 < Real.sqrt (1 + (u x).im)
    linarith
  · have := pow_le_pow_left₀ h0 h1 2
    gcongr
  · rw [h6, ← h7, add_sub_cancel]

end Anderson2D.Stage
