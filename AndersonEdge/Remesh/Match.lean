module

public import AndersonEdge.Cuts.Operator
public import AndersonEdge.Gap.Levels
public import AndersonEdge.Volume.Project

/-!
# The matching of eigenvectors through the inverses

Two self-adjoint invertible matrices whose inverses are close after isometric embeddings into one
space: an isolated eigenvalue of the first has a unique partner, §69.5 [ss:limit:5].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-! ### Norms and the eigenbasis -/

/-- The norm on all indices is the `ℓ²` norm. -/
private theorem match_vecOn {n : Type*} [Fintype n] (f : n → ℂ) :
    vecOn f Finset.univ = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ n)‖ := by
  rw [EuclideanSpace.norm_eq, vecOn]

/-- The norm of a difference does not depend on the order. -/
private theorem match_vecOn_sub_comm {n : Type*} [Fintype n] (f g : n → ℂ) :
    vecOn (f - g) Finset.univ = vecOn (g - f) Finset.univ := by
  rw [match_vecOn, match_vecOn, WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

/-- The Cauchy-Schwarz inequality in coordinates. -/
private theorem match_cs {n : Type*} [Fintype n] (y r : n → ℂ) :
    ‖∑ x, star (y x) * r x‖ ≤ vecOn y Finset.univ * vecOn r Finset.univ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 y : EuclideanSpace ℂ n) (WithLp.toLp 2 r)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  rw [match_vecOn, match_vecOn]
  exact h

/-- The operator norm on all indices bounds the image of a vector. -/
private theorem match_opOn {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix m n ℂ) (v : n → ℂ) :
    vecOn (G.mulVec v) Finset.univ ≤ opOn G Finset.univ Finset.univ * vecOn v Finset.univ := by
  set T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (G.submatrix (fun x : (Finset.univ : Finset m) => (x : m))
      fun y : (Finset.univ : Finset n) => (y : n))) with hT
  set w : EuclideanSpace ℂ (Finset.univ : Finset n) := WithLp.toLp 2 fun y => v y with hw
  have h := T.le_opNorm w
  have e1 : ‖w‖ = vecOn v Finset.univ := by
    rw [EuclideanSpace.norm_eq, vecOn]
    exact congrArg _ (Finset.sum_coe_sort Finset.univ fun i => ‖v i‖ ^ 2)
  have e2 : ‖T w‖ = vecOn (G.mulVec v) Finset.univ := by
    have e3 : ∀ i : (Finset.univ : Finset m), T w i = G.mulVec v i := fun i => by
      simp only [hT, hw, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
      exact Finset.sum_coe_sort Finset.univ fun y => G i y * v y
    rw [EuclideanSpace.norm_eq, vecOn]
    simp only [e3]
    exact congrArg _ (Finset.sum_coe_sort Finset.univ fun i => ‖G.mulVec v i‖ ^ 2)
  rw [e1, e2] at h
  exact h

/-- The eigenvector equation of the eigenbasis, with a complex scalar. -/
private theorem match_basis_eigen {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (i : n) :
    K.mulVec (hK.eigenvectorBasis i) = (hK.eigenvalues i : ℂ) • ⇑(hK.eigenvectorBasis i) :=
  (hK.mulVec_eigenvectorBasis i).trans (Complex.coe_smul _ _).symm

/-- The eigenbasis is orthonormal, in coordinates. -/
private theorem match_basis_ortho {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (i j : n) :
    star ⇑(hK.eigenvectorBasis i) ⬝ᵥ ⇑(hK.eigenvectorBasis j) = if i = j then 1 else 0 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact orthonormal_iff_ite.1 hK.eigenvectorBasis.orthonormal i j

/-- The vectors of the eigenbasis have norm one, in coordinates. -/
private theorem match_basis_sq {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (i : n) : ∑ x, ‖hK.eigenvectorBasis i x‖ ^ 2 = 1 := by
  have h := hK.eigenvectorBasis.orthonormal.norm_eq_one i
  rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h

/-- The coordinate of an eigenvector at another eigenvalue vanishes. -/
private theorem match_basis_coord {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {b : ℝ} {f : n → ℂ} (hf : K.mulVec f = (b : ℂ) • f) {i : n}
    (hi : hK.eigenvalues i ≠ b) : star ⇑(hK.eigenvectorBasis i) ⬝ᵥ f = 0 := by
  have h1 := match_basis_eigen hK i
  set e : n → ℂ := ⇑(hK.eigenvectorBasis i) with he
  have h2 : star e ⬝ᵥ K.mulVec f = star (K.mulVec e) ⬝ᵥ f := by
    rw [Matrix.star_mulVec, hK.eq, ← Matrix.dotProduct_mulVec]
  rw [hf, h1, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, smul_eq_mul] at h2
  have h3 : ((b : ℂ) - (hK.eigenvalues i : ℂ)) * (star e ⬝ᵥ f) = 0 := by
    rw [sub_mul, h2, sub_self]
  refine (mul_eq_zero.1 h3).resolve_left fun h => hi ?_
  exact_mod_cast (sub_eq_zero.1 h).symm

/-- The expansion of a vector in the eigenbasis. -/
private theorem match_basis_expand {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (f : n → ℂ) (x : n) :
    f x = ∑ i, (star ⇑(hK.eigenvectorBasis i) ⬝ᵥ f) * hK.eigenvectorBasis i x := by
  have h := hK.eigenvectorBasis.sum_repr (WithLp.toLp 2 f)
  have h2 := congrArg (fun v : EuclideanSpace ℂ n => v x) h
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hK.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

/-! ### Isometries -/

/-- An isometry keeps products. -/
private theorem match_iso_dot {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {J : Matrix m n ℂ} (hJ : J.conjTranspose * J = 1) (f g : n → ℂ) :
    star (J.mulVec f) ⬝ᵥ J.mulVec g = star f ⬝ᵥ g := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]

/-- The sum of the squares as a product. -/
private theorem match_sq_dot {n : Type*} [Fintype n] (f : n → ℂ) :
    ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) = star f ⬝ᵥ f := by
  rw [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- An isometry keeps the sum of the squares. -/
private theorem match_iso_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {J : Matrix m n ℂ} (hJ : J.conjTranspose * J = 1) (f : n → ℂ) :
    ∑ i, ‖J.mulVec f i‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  rw [match_sq_dot, match_sq_dot, match_iso_dot hJ]

/-- An eigenvector of the embedded inverse at a nonzero eigenvalue comes from the matrix. -/
private theorem match_lift_eigen {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (u : IsUnit K.det) {J : Matrix m n ℂ} (hJ : J.conjTranspose * J = 1)
    {t : ℝ} (ht : t ≠ 0) {w : m → ℂ}
    (hw : (J * K⁻¹ * J.conjTranspose).mulVec w = (t : ℂ) • w) :
    K.mulVec (J.conjTranspose.mulVec w) = ((t⁻¹ : ℝ) : ℂ) • J.conjTranspose.mulVec w ∧
      J.mulVec (J.conjTranspose.mulVec w) = w := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  set g := J.conjTranspose.mulVec w with hg
  have h1 : J.mulVec (K⁻¹.mulVec g) = (t : ℂ) • w := by
    rw [hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact hw
  have h2 : K⁻¹.mulVec g = (t : ℂ) • g := by
    have := congrArg J.conjTranspose.mulVec h1
    rwa [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec, Matrix.mulVec_smul, ← hg] at this
  have h3 : g = (t : ℂ) • K.mulVec g := by
    have := congrArg K.mulVec h2
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ u, Matrix.one_mulVec,
      Matrix.mulVec_smul] at this
  constructor
  · rw [Complex.ofReal_inv]
    conv_rhs => rw [h3]
    rw [smul_smul, inv_mul_cancel₀ htc, one_smul]
  · rw [h2, Matrix.mulVec_smul] at h1
    have := congrArg (fun v => (t : ℂ)⁻¹ • v) h1
    simpa only [smul_smul, inv_mul_cancel₀ htc, one_smul] using this

/-! ### The matching -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two orthonormal eigenvectors with close eigenvalues, the lower one at most `R`, are a small
gap, also at a multiple eigenvalue, §69.2 [ss:limit:2]. -/
theorem lowGap_of_pair {K : Matrix n n ℂ} (hK : K.IsHermitian) {R ε b b' : ℝ} {f g : n → ℂ}
    (hf : K.mulVec f = (b : ℂ) • f) (hg : K.mulVec g = (b' : ℂ) • g)
    (hf1 : ∑ x, ‖f x‖ ^ 2 = 1) (hg1 : ∑ x, ‖g x‖ ^ 2 = 1) (hfg : ∑ x, star (f x) * g x = 0)
    (hb : min b b' ≤ R) (h : |b - b'| ≤ ε) : LowGap hK R ε := by
  -- an index of the eigenbasis at which the coordinate of the eigenvector does not vanish
  have key : ∀ {b : ℝ} {f : n → ℂ}, K.mulVec f = (b : ℂ) • f → ∑ x, ‖f x‖ ^ 2 = 1 →
      ∃ i, hK.eigenvalues i = b ∧ star ⇑(hK.eigenvectorBasis i) ⬝ᵥ f ≠ 0 := by
    intro b f hf hf1
    by_contra hno
    push Not at hno
    have h0 : ∀ i, star ⇑(hK.eigenvectorBasis i) ⬝ᵥ f = 0 := fun i => by
      by_cases hi : hK.eigenvalues i = b
      · exact hno i hi
      · exact match_basis_coord hK hf hi
    have : f = 0 := by
      funext x
      rw [match_basis_expand hK f x]
      exact Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_mul]
    rw [this] at hf1
    simp at hf1
  obtain ⟨i, hi, hic⟩ := key hf hf1
  obtain ⟨j, hj, hjc⟩ := key hg hg1
  -- two different indices with the eigenvalues `b` and `b'`
  have hij : ∃ i j, i ≠ j ∧ hK.eigenvalues i = b ∧ hK.eigenvalues j = b' := by
    by_cases hne : i = j
    · by_contra hno
      rw [← hne] at hj hjc
      have h1 : ∀ k, k ≠ i → hK.eigenvalues k ≠ b := fun k hk hkb => hno ⟨k, i, hk, hkb, hj⟩
      -- the eigenvector at `b` is a multiple of one vector of the eigenbasis
      have hfx : ∀ x, f x = (star ⇑(hK.eigenvectorBasis i) ⬝ᵥ f) * hK.eigenvectorBasis i x := by
        intro x
        refine (match_basis_expand hK f x).trans (Finset.sum_eq_single i (fun k _ hk => ?_)
          (by simp))
        rw [match_basis_coord hK hf (h1 k hk), zero_mul]
      obtain ⟨c, hc⟩ : ∃ c, star ⇑(hK.eigenvectorBasis i) ⬝ᵥ f = c := ⟨_, rfl⟩
      rw [hc] at hfx hic
      have hz : ∑ x, star (f x) * g x = star c * (star ⇑(hK.eigenvectorBasis i) ⬝ᵥ g) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hfx x, star_mul', Pi.star_apply, mul_assoc]
      rw [hfg] at hz
      rcases mul_eq_zero.1 hz.symm with h2 | h2
      · exact hic (star_eq_zero.1 h2)
      · exact hjc h2
    · exact ⟨i, j, hne, hi, hj⟩
  obtain ⟨i, j, hne, hi, hj⟩ := hij
  have h' := abs_le.1 h
  rcases le_total b b' with hle | hle
  · rw [min_eq_left hle] at hb
    exact ⟨i, j, hne, hi.trans_le hb, by rw [hi, hj]; exact hle, by rw [hi, hj]; linarith [h'.1]⟩
  · rw [min_eq_right hle] at hb
    exact ⟨j, i, hne.symm, hj.trans_le hb, by rw [hi, hj]; exact hle,
      by rw [hi, hj]; linarith [h'.2]⟩

/-- **The matching through the inverses, §69.5 [ss:limit:5].** `K₁`, `K₂` are self-adjoint and
invertible, `J₁`, `J₂` isometries into one space, and the embedded inverses differ by at most `ε` in
operator norm. If `1/a` has distance at least `2δ` from zero and no two orthonormal eigenvectors of
`K₂` have inverse eigenvalues within `δ` of `1/a`, then a unit eigenvector of `K₁` at `a` has a
partner of `K₂` with inverse eigenvalue within `δ` and embedded distance at most `4ε/δ` up to a
phase. The zero eigenspace of the step extension does not take part. -/
theorem inverse_match {m n₁ n₂ : Type} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {K₁ : Matrix n₁ n₁ ℂ} {K₂ : Matrix n₂ n₂ ℂ}
    (h₂ : K₂.IsHermitian) (u₁ : IsUnit K₁.det) (u₂ : IsUnit K₂.det)
    {J₁ : Matrix m n₁ ℂ} {J₂ : Matrix m n₂ ℂ} (i₁ : J₁.conjTranspose * J₁ = 1)
    (i₂ : J₂.conjTranspose * J₂ = 1) {a ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 2 * ε / δ < 1)
    (hop : opOn (J₁ * K₁⁻¹ * J₁.conjTranspose - J₂ * K₂⁻¹ * J₂.conjTranspose) Finset.univ
      Finset.univ ≤ ε) (ha : 2 * δ ≤ |a⁻¹|)
    (hsep : ∀ (b b' : ℝ) (g g' : n₂ → ℂ), K₂.mulVec g = (b : ℂ) • g →
      K₂.mulVec g' = (b' : ℂ) • g' → ∑ x, ‖g x‖ ^ 2 = 1 → ∑ x, ‖g' x‖ ^ 2 = 1 →
      ∑ x, star (g x) * g' x = 0 → |b⁻¹ - a⁻¹| ≤ δ → |b'⁻¹ - a⁻¹| ≤ δ → False)
    {f : n₁ → ℂ} (hf : K₁.mulVec f = (a : ℂ) • f) (hf1 : ∑ x, ‖f x‖ ^ 2 = 1) :
    ∃ (b : ℝ) (g : n₂ → ℂ) (θ : ℂ), b ≠ 0 ∧ |b⁻¹ - a⁻¹| ≤ δ ∧ K₂.mulVec g = (b : ℂ) • g ∧
      ∑ x, ‖g x‖ ^ 2 = 1 ∧ ‖θ‖ = 1 ∧
      Real.sqrt (∑ i, ‖J₁.mulVec f i - θ * J₂.mulVec g i‖ ^ 2) ≤ 4 * ε / δ := by
  set T := J₂ * K₂⁻¹ * J₂.conjTranspose with hT
  have hTh : T.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose J₂ h₂.inv
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [inv_zero, abs_zero] at ha
    linarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hop
  -- the first inverse on the embedded vector
  have e1 : (J₁ * K₁⁻¹ * J₁.conjTranspose).mulVec (J₁.mulVec f) =
      ((a⁻¹ : ℝ) : ℂ) • J₁.mulVec f := by
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
    have h1 : K₁⁻¹.mulVec f = ((a⁻¹ : ℝ) : ℂ) • f := by
      have h := congrArg K₁⁻¹.mulVec hf
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ u₁, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h
      rw [Complex.ofReal_inv]
      conv_rhs => rw [h]
      rw [smul_smul, inv_mul_cancel₀ hac, one_smul]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, i₁, Matrix.mul_one, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_smul]
  have hφ : vecOn (J₁.mulVec f) Finset.univ = 1 := by
    rw [vecOn, match_iso_sq i₁, hf1, Real.sqrt_one]
  -- the defect of the embedded vector for the second inverse
  have hres : vecOn (T.mulVec (J₁.mulVec f) - ((a⁻¹ : ℝ) : ℂ) • J₁.mulVec f) Finset.univ ≤ ε := by
    have h1 := match_opOn (J₁ * K₁⁻¹ * J₁.conjTranspose - T) (J₁.mulVec f)
    rw [hφ, mul_one, Matrix.sub_mulVec, e1, match_vecOn_sub_comm] at h1
    exact h1.trans hop
  have hnz : ∀ t : ℝ, |t - a⁻¹| ≤ δ → t ≠ 0 := by
    rintro t ht rfl
    rw [zero_sub, abs_neg] at ht
    linarith
  -- at most one eigenvalue of the second inverse, with multiplicity, lies in the window
  have hu : ∀ i j, |hTh.eigenvalues i - a⁻¹| ≤ δ → |hTh.eigenvalues j - a⁻¹| ≤ δ → i = j := by
    intro i j hi hj
    by_contra hij
    obtain ⟨p1, p2⟩ := match_lift_eigen u₂ i₂ (hnz _ hi) (match_basis_eigen hTh i)
    obtain ⟨q1, q2⟩ := match_lift_eigen u₂ i₂ (hnz _ hj) (match_basis_eigen hTh j)
    refine hsep _ _ _ _ p1 q1 ?_ ?_ ?_ (by rwa [inv_inv]) (by rwa [inv_inv])
    · rw [← match_iso_sq i₂, p2]
      exact match_basis_sq hTh i
    · rw [← match_iso_sq i₂, q2]
      exact match_basis_sq hTh j
    · have h := match_iso_dot i₂
        (J₂.conjTranspose.mulVec (hTh.eigenvectorBasis i))
        (J₂.conjTranspose.mulVec (hTh.eigenvectorBasis j))
      rw [p2, q2, match_basis_ortho hTh i j, ite_eq_right hij] at h
      exact h.symm
  obtain ⟨i, g, hi, hg1, hg, hd⟩ := eigen_match hTh (a := a⁻¹) (τ := 0) (φ := J₁.mulVec f)
    hδ hδ1 hε0 hφ.le (by rw [sub_zero, hφ]) (fun y => by
      refine (match_cs y _).trans ?_
      rw [mul_comm ε]
      exact mul_le_mul (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hres (Real.sqrt_nonneg _)
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (by rwa [add_zero]) hu
  obtain ⟨p1, p2⟩ := match_lift_eigen u₂ i₂ (hnz _ hi) hg
  refine ⟨(hTh.eigenvalues i)⁻¹, J₂.conjTranspose.mulVec g, 1, inv_ne_zero (hnz _ hi),
    by rwa [inv_inv], p1, ?_, norm_one, ?_⟩
  · rw [← match_iso_sq i₂, p2, hg1]
  · rw [p2]
    simpa only [vecOn, Pi.sub_apply, one_mul, zero_add] using hd

end AndersonEdge
