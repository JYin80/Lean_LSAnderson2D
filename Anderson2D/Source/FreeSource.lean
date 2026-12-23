module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists
public import Anderson2D.Source.ListGeom
public import Anderson2D.Source.FreeLower
public import Anderson2D.Source.Edges
public import Anderson2D.Source.EdgeRows
public import Anderson2D.Source.PairOps
public import Anderson2D.Free.Central
public import Anderson2D.Free.Kernel

/-!
# The free source

(16.4) [pa:initial] of Proposition 12 [pa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The free resolvent `(A − z)⁻¹` is a symmetric matrix off the real axis. -/
private lemma free_symm (z : ℂ) (hz : z.im ≠ 0) : (freeKernel l z)ᵀ = freeKernel l z := by
  have hA : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ))ᵀ =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [transpose_sub, transpose_smul, transpose_one]
    congr 1
    ext x y
    rw [transpose_apply, ← (hopping_isHermitian (l := l)).apply x y]
    simp only [hopping, of_apply, star_add, apply_ite star, star_one, star_zero]
  rw [← Matrix.inv_eq_right_inv (Fourier.hopping_sub_smul_mul_freeKernel z hz),
    transpose_nonsing_inv, hA]

/-- The Ward identity of (12.4) [fr:mom] as a quadratic form: `η Σ_x |(F f)_x|² = ⟨f, (Im F) f⟩`
for a real input `f`, where `F = (A − z)⁻¹` and `η = Im z`. -/
private lemma free_ward (z : ℂ) (hz : z.im ≠ 0) (f : Site l → ℝ) :
    z.im * ∑ x, ‖(freeKernel l z *ᵥ fun y => (f y : ℂ)) x‖ ^ 2 =
      f ⬝ᵥ ((freeKernel l z).map Complex.im *ᵥ f) := by
  set g : Site l → ℂ := freeKernel l z *ᵥ fun y => (f y : ℂ) with hg
  have hAg : (hopping l - z • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ g = fun y => (f y : ℂ) := by
    rw [hg, mulVec_mulVec, Fourier.hopping_sub_smul_mul_freeKernel z hz, one_mulVec]
  have h1 : (star g ⬝ᵥ fun y => (f y : ℂ)).im = -(z.im * ∑ x, ‖g x‖ ^ 2) := by
    rw [← hAg, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_im]
    have hH : (star g ⬝ᵥ (hopping l *ᵥ g)).im = 0 :=
      (hopping_isHermitian (l := l)).im_star_dotProduct_mulVec_self g
    have hn : star g ⬝ᵥ g = ((∑ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [hH, hn, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (star g ⬝ᵥ fun y => (f y : ℂ)).im = -(∑ x, f x * (g x).im) := by
    rw [dotProduct, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_im, mul_comm]
  have h3 : ∀ x, (g x).im = ((freeKernel l z).map Complex.im *ᵥ f) x := by
    intro x
    simp [hg, mulVec, dotProduct, Complex.mul_im]
  have h4 := h2.symm.trans h1
  rw [neg_inj] at h4
  rw [← h4, dotProduct]
  exact Finset.sum_congr rfl fun x _ => by rw [h3]

/-- The orthogonal projection on a real subspace of the coordinates, as a matrix of rank equal to
the dimension of the subspace. -/
private lemma free_proj (W : Submodule ℝ (Fin kk → ℝ)) :
    ∃ P : Matrix (Fin kk) (Fin kk) ℝ, IsOrthProj P ∧ (∀ v, P *ᵥ v ∈ W) ∧
      P.rank = Module.finrank ℝ W := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin kk)),
      ∀ x, x ∈ U ↔ WithLp.ofLp x ∈ W :=
    ⟨W.comap (WithLp.linearEquiv 2 ℝ (Fin kk → ℝ)).toLinearMap, fun _ => Iff.rfl⟩
  set Φ := Matrix.toEuclideanCLM (n := Fin kk) (𝕜 := ℝ) with hΦdef
  set P := Φ.symm U.starProjection with hPdef
  have hΦ : Φ P = U.starProjection := Φ.apply_symm_apply _
  have h1 : P * P = P := by
    have e : Φ (P * P) = Φ P := by
      rw [map_mul, hΦ]; exact U.isIdempotentElem_starProjection
    exact Φ.injective e
  have h2 : star P = P := by
    have e : Φ (star P) = Φ P := by
      rw [map_star, hΦ]; exact isSelfAdjoint_starProjection U
    exact Φ.injective e
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h2
  have happ : ∀ v, P *ᵥ v = WithLp.ofLp (U.starProjection (WithLp.toLp 2 v)) := by
    intro v
    rw [← hΦ, hΦdef, ofLp_toEuclideanCLM]
  have hmem : ∀ v, P *ᵥ v ∈ W := fun v => by
    rw [happ]
    exact (hU _).1 (U.starProjection_apply_mem _)
  refine ⟨P, ⟨h2, h1⟩, hmem, ?_⟩
  have hr : LinearMap.range P.mulVecLin = W := by
    refine le_antisymm ?_ fun w hw => ⟨w, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact hmem v
    · have : WithLp.toLp 2 w ∈ U := (hU _).2 hw
      rw [mulVecLin_apply, happ, Submodule.starProjection_eq_self_iff.2 this]
  rw [← Matrix.finrank_range_mulVecLin, hr]

/-- The part of `W` that `w` sends into `U` loses at most the codimension of `U`. -/
private lemma free_finrank {j k : ℕ} (W : Submodule ℝ (Fin j → ℝ)) (U : Submodule ℝ (Fin k → ℝ))
    (w : (Fin j → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    Module.finrank ℝ W + Module.finrank ℝ U ≤
      Module.finrank ℝ (W ⊓ U.comap w : Submodule ℝ (Fin j → ℝ)) + k := by
  set φ : W →ₗ[ℝ] ((Fin k → ℝ) ⧸ U) := U.mkQ ∘ₗ w ∘ₗ W.subtype with hφ
  have h1 := φ.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range φ).finrank_le
  have h3 := U.finrank_quotient_add_finrank
  have h4 : (LinearMap.ker φ).map W.subtype = W ⊓ U.comap w := by
    rw [hφ, LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_comp,
      Submodule.map_comap_subtype]
  have h5 := Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)
  rw [h4] at h5
  rw [Module.finrank_fin_fun] at h3
  omega

/-- The source `S = √Y ι N` of (16.4) [pa:initial]: from a subspace `W` of inputs on the sites with
`Im G_* ≥ c` and rows at most `C'`, the normalization `N` of the projection on `W` gives Gram the
identity, `‖S‖² ≤ Y/c` and `F ≤ 2C'/(cY)`, where `G_* = (A − z)⁻¹` and `Y = Im m`. -/
private lemma free_core {𝔪 E c C' : ℝ} {m z : ℂ} (h𝔪 : 0 < 𝔪) (hm : 0 < m.im)
    (hz : z = (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) (hc : 0 < c) (hC' : 0 ≤ C') (hk : 0 < kk)
    {p : Fin kk → Site l} (hp : Function.Injective p) (W : Submodule ℝ (Fin kk → ℝ))
    (hlow : ∀ v ∈ W, c * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * (freeKernel l z (p i) (p j)).im * v j)
    (hrow : ∀ v ∈ W, ∀ x, ‖∑ i, (v i : ℂ) * freeKernel l z x (p i)‖ ^ 2 ≤ C' * ∑ i, v i ^ 2) :
    ∃ q : Src l kk, SrcGood (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) p (m.im / c)
      (2 * C' / c / m.im) (Module.finrank ℝ W) q := by
  have hzim : z.im = m.im / 𝔪 := by
    rw [hz, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]; ring
  have hzim0 : z.im ≠ 0 := by rw [hzim]; positivity
  set F : Matrix (Site l) (Site l) ℂ := freeKernel l z with hF
  set d := clData E (1 / 𝔪) m.im (0, 0) (fun _ : Site l => m) with hd
  -- the state at time zero
  have hG : d.G = ((m.im⁻¹ : ℝ) : ℂ) • F := by
    have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar (1 / 𝔪) 0) (fun _ => m) =
        hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
      have h0 : respHam (0 : Site l → ℝ) = hopping l := by simp [respHam]
      have h1 : remVar (1 / 𝔪) 0 = 1 / 𝔪 := by simp [remVar]
      rw [fieldPencil, h0, h1, ← smul_one_eq_diagonal, hz, add_smul, mul_smul, sub_sub]
    change ((m.im⁻¹ : ℝ) : ℂ) •
      (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar (1 / 𝔪) 0) (fun _ => m))⁻¹ = _
    rw [hpen, Matrix.inv_eq_right_inv (Fourier.hopping_sub_smul_mul_freeKernel z hzim0)]
  have hβ : d.β = m.im ^ 2 / 𝔪 := by
    change m.im ^ 2 * remVar (1 / 𝔪) 0 = _
    simp [remVar, div_eq_mul_inv]
  have hy : ∀ x, d.y x = 1 := fun x => by
    change (m / (m.im : ℂ)).im = 1
    rw [Complex.div_ofReal_im, div_self hm.ne']
  -- the sites
  set J : Matrix (Site l) (Fin kk) ℝ := (1 : Matrix (Site l) (Site l) ℝ).submatrix id p with hJ
  set M : Matrix (Fin kk) (Fin kk) ℝ := (F.map Complex.im).submatrix p p with hM
  have hJX : ∀ X : Matrix (Site l) (Site l) ℝ, Jᵀ * X * J = X.submatrix p p := by
    intro X
    ext i j
    simp [Matrix.mul_apply, hJ, Matrix.one_apply]
  have hJJ : Jᵀ * J = 1 := by
    have := hJX 1
    rwa [Matrix.mul_one, submatrix_one p hp] at this
  have hMs : M.IsSymm := by
    ext i j
    have := congrFun (congrFun (free_symm (l := l) z hzim0) (p i)) (p j)
    rw [transpose_apply] at this
    simp only [hM, hF, transpose_apply, submatrix_apply, map_apply, this]
  -- the normalization
  obtain ⟨P, hP, hPW, hPr⟩ := free_proj W
  have hA : (P * M * P).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hP.1.eq, hMs.eq, Matrix.mul_assoc]
  have hPA : P * (P * M * P) = P * M * P := by
    simp only [← Matrix.mul_assoc, hP.2]
  have hlowA : ∀ v : Fin kk → ℝ, c * ∑ j, (P *ᵥ v) j ^ 2 ≤ v ⬝ᵥ ((P * M * P) *ᵥ v) := by
    intro v
    have e : v ⬝ᵥ ((P * M * P) *ᵥ v) = (P *ᵥ v) ⬝ᵥ (M *ᵥ (P *ᵥ v)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hP.1.eq]
    rw [e]
    refine (hlow _ (hPW v)).trans (le_of_eq ?_)
    simp only [dotProduct, mulVec, Finset.mul_sum, hM, submatrix_apply, map_apply,
      mul_assoc]
  obtain ⟨hNs, hPN, hNAN, hNn⟩ := srcNorm_spec hA hP hPA hc hlowA
  set N := srcNorm (P * M * P) P with hN
  have hNP : N * P = N := by
    have := congrArg transpose hPN
    rwa [transpose_mul, hNs.eq, hP.1.eq] at this
  have hNMN : N * M * N = P := by
    have e : N * (P * M * P) * N = (N * P) * M * (P * N) := by
      simp only [Matrix.mul_assoc]
    rw [e, hNP, hPN] at hNAN
    exact hNAN
  have hNW : ∀ v, N *ᵥ v ∈ W := fun v => by
    have := hPW (N *ᵥ v)
    rwa [mulVec_mulVec, hPN] at this
  -- the rows `T_{x j} = Σ_i G_*(x, p_i) N_{ij}`
  set T : Matrix (Site l) (Fin kk) ℂ := of fun x j => ∑ i, F x (p i) * (N i j : ℂ) with hT
  have hTF : ∀ j x, T x j =
      (F *ᵥ fun y => ((J *ᵥ fun i => N i j) y : ℂ)) x := by
    intro j x
    have hcast : ∀ y, (((J *ᵥ fun i => N i j) y : ℝ) : ℂ) =
        ∑ i, if y = p i then (N i j : ℂ) else 0 := by
      intro y
      rw [mulVec, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hJ, submatrix_apply, id_eq, Matrix.one_apply]
      split_ifs <;> simp
    have e : (F *ᵥ fun y => ((J *ᵥ fun i => N i j) y : ℂ)) x =
        ∑ y, ∑ i, if y = p i then F x y * (N i j : ℂ) else 0 := by
      rw [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hcast, Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    rw [e, Finset.sum_comm]
    simp only [hT, of_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set r : Site l → ℝ := fun x => ∑ j, ‖T x j‖ ^ 2 with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpart : ∀ α : Fin kk → ℝ, (∀ u ∈ W, (u ⬝ᵥ α) ^ 2 ≤ C' * ∑ i, u i ^ 2) →
      ∑ j, (N *ᵥ α) j ^ 2 ≤ C' / c := by
    intro α hα
    set t := N *ᵥ α with ht
    set Q : ℝ := ∑ j, t j ^ 2 with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => sq_nonneg _
    have e : (N *ᵥ t) ⬝ᵥ α = Q := by
      have e1 : (N *ᵥ t) ⬝ᵥ α = t ⬝ᵥ (N *ᵥ α) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hNs.eq]
      rw [e1, ← ht]
      simp only [dotProduct, hQ, sq]
    have h1 := hα _ (hNW t)
    rw [e] at h1
    have h2 : Q ^ 2 ≤ C' / c * Q := by
      refine h1.trans (le_trans (mul_le_mul_of_nonneg_left (hNn t) hC') (le_of_eq ?_))
      rw [← hQ]; ring
    rcases hQ0.lt_or_eq with h | h
    · rw [sq] at h2
      exact le_of_mul_le_mul_right h2 h
    · rw [← h]; positivity
  have hrb : ∀ x, r x ≤ 2 * C' / c := by
    intro x
    have hre : ∀ j, (T x j).re = (N *ᵥ fun i => (F x (p i)).re) j := fun j => by
      simp only [hT, of_apply, Complex.re_sum, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_mul_ofReal, hNs.apply i j, mul_comm]
    have him : ∀ j, (T x j).im = (N *ᵥ fun i => (F x (p i)).im) j := fun j => by
      simp only [hT, of_apply, Complex.im_sum, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.im_mul_ofReal, hNs.apply i j, mul_comm]
    have h1 := hpart (fun i => (F x (p i)).re) fun u hu => by
      have e : u ⬝ᵥ (fun i => (F x (p i)).re) = (∑ i, (u i : ℂ) * F x (p i)).re := by
        simp [dotProduct, Complex.re_sum]
      rw [e, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans (hrow u hu x)
    have h2 := hpart (fun i => (F x (p i)).im) fun u hu => by
      have e : u ⬝ᵥ (fun i => (F x (p i)).im) = (∑ i, (u i : ℂ) * F x (p i)).im := by
        simp [dotProduct, Complex.im_sum]
      rw [e, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans (hrow u hu x)
    have e : r x = (∑ j, (N *ᵥ fun i => (F x (p i)).re) j ^ 2) +
        ∑ j, (N *ᵥ fun i => (F x (p i)).im) j ^ 2 := by
      rw [hr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hre, ← him, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [e, two_mul, add_div]
    exact add_le_add h1 h2
  have hPd : ∀ j, P j j ≤ 1 := by
    intro j
    have h1 : P j j = ∑ i, P j i ^ 2 := by
      conv_lhs => rw [← hP.2]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hP.1.apply j i, sq]
    have h2 : P j j ^ 2 ≤ ∑ i, P j i ^ 2 :=
      Finset.single_le_sum (f := fun i => P j i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    rw [← h1] at h2
    nlinarith
  have hrs : ∑ x, r x ≤ kk * (𝔪 / m.im) := by
    have hcol : ∀ j, ∑ x, ‖T x j‖ ^ 2 ≤ 𝔪 / m.im := by
      intro j
      have hw := free_ward (l := l) z hzim0 (J *ᵥ fun i => N i j)
      rw [← hF] at hw
      have e1 : ∑ x, ‖T x j‖ ^ 2 =
          ∑ x, ‖(F *ᵥ fun y => ((J *ᵥ fun i => N i j) y : ℂ)) x‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [hTF j x]
      have e2 : (J *ᵥ fun i => N i j) ⬝ᵥ (F.map Complex.im *ᵥ (J *ᵥ fun i => N i j)) =
          P j j := by
        have h1 : (J *ᵥ fun i => N i j) ⬝ᵥ (F.map Complex.im *ᵥ (J *ᵥ fun i => N i j)) =
            (fun i => N i j) ⬝ᵥ ((Jᵀ * F.map Complex.im * J) *ᵥ fun i => N i j) := by
          rw [← mulVec_mulVec, ← mulVec_mulVec,
            dotProduct_mulVec (fun i => N i j) Jᵀ, vecMul_transpose]
        rw [h1, hJX, ← hM, ← hNMN, Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hNs.apply i j]
        rfl
      rw [← e1, e2, hzim] at hw
      have h3 : ∑ x, ‖T x j‖ ^ 2 = 𝔪 / m.im * P j j := by
        rw [← hw]; field_simp
      rw [h3]
      exact mul_le_of_le_one_right (by positivity) (hPd j)
    calc ∑ x, r x = ∑ j, ∑ x, ‖T x j‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _j : Fin kk, 𝔪 / m.im := Finset.sum_le_sum fun j _ => hcol j
      _ = kk * (𝔪 / m.im) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the source
  set S : Matrix (Site l) (Fin kk) ℝ := Real.sqrt m.im • (J * N) with hS
  have hsq : Real.sqrt m.im ^ 2 = m.im := Real.sq_sqrt hm.le
  have hGim : d.G.map Complex.im = m.im⁻¹ • F.map Complex.im := by
    rw [hG]
    ext x y
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]
  have hGram : srcGram d S = P := by
    rw [srcGram, hGim, hS, transpose_smul, transpose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : Nᵀ * Jᵀ * F.map Complex.im * (J * N) = Nᵀ * (Jᵀ * F.map Complex.im * J) * N := by
      simp only [Matrix.mul_assoc]
    rw [e, hJX, ← hM, hNs.eq, hNMN]
    have e2 : Real.sqrt m.im * (m.im⁻¹ * Real.sqrt m.im) = 1 := by
      rw [mul_comm m.im⁻¹, ← mul_assoc, ← sq, hsq, mul_inv_cancel₀ hm.ne']
    rw [e2, one_smul]
  have hnorm : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ m.im / c * ∑ j, v j ^ 2 := by
    intro v
    have h1 : ∀ u : Fin kk → ℝ, ∑ x, (J *ᵥ u) x ^ 2 = ∑ i, u i ^ 2 := by
      intro u
      have e : (J *ᵥ u) ⬝ᵥ (J *ᵥ u) = u ⬝ᵥ u := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hJJ, one_mulVec]
      simpa only [dotProduct, ← sq] using e
    have h2 : ∑ x, (S *ᵥ v) x ^ 2 = m.im * ∑ i, (N *ᵥ v) i ^ 2 := by
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hS, smul_mulVec, ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, hsq]
    rw [h2]
    calc m.im * ∑ i, (N *ᵥ v) i ^ 2 ≤ m.im * (1 / c * ∑ j, v j ^ 2) :=
          mul_le_mul_of_nonneg_left (hNn v) hm.le
      _ = _ := by ring
  have hU : ∀ x, ∑ j, ‖srcU d S x j‖ ^ 2 = m.im / 𝔪 * r x := by
    intro x
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : srcU d S x j = ((Real.sqrt (m.im ^ 2 / 𝔪) * m.im⁻¹ * Real.sqrt m.im : ℝ) : ℂ) *
        T x j := by
      have hFS : (d.G * S.map Complex.ofReal) x j =
          ((m.im⁻¹ : ℝ) : ℂ) * (Real.sqrt m.im : ℂ) * T x j := by
        have h1 : ∀ y, ((S y j : ℝ) : ℂ) =
            (Real.sqrt m.im : ℂ) * ((J *ᵥ fun i => N i j) y : ℂ) := by
          intro y
          rw [← Complex.ofReal_mul]
          rfl
        rw [hTF, hG]
        simp only [Matrix.mul_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
          map_apply, h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [srcU, Matrix.mul_assoc, diagonal_mul, hFS, hβ, hy, mul_one]
      push_cast
      ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      hsq, Real.sq_sqrt (by positivity)]
    field_simp
  have hFb : srcF d S ≤ 2 * C' / c / m.im := by
    have hk0 : (0 : ℝ) < kk := by exact_mod_cast hk
    have e : srcF d S = (∑ x, r x ^ 2) / (kk * 𝔪) := by
      rw [srcF, fourth, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hU, jumpW, hβ, hy]
      field_simp
    have h1 : ∑ x, r x ^ 2 ≤ 2 * C' / c * (kk * (𝔪 / m.im)) := by
      calc ∑ x, r x ^ 2 ≤ ∑ x, 2 * C' / c * r x :=
            Finset.sum_le_sum fun x _ => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hrb x) (hr0 x)
        _ = 2 * C' / c * ∑ x, r x := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hrs (by positivity)
    rw [e, div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    field_simp
  refine ⟨(S, P), fun x hx j => ?_, hP, ?_, hGram, hnorm, hFb, ?_⟩
  · have h0 : ∀ i, J x i = 0 := fun i => by
      rw [hJ, submatrix_apply, id_eq, one_apply_ne (hx i).symm]
    simp [hS, Matrix.mul_apply, h0]
  · change S * P = S
    rw [hS, Matrix.smul_mul, Matrix.mul_assoc, hNP]
  · exact_mod_cast hPr.ge

/-- The thresholds of (16.4) [pa:initial] in the base `𝔟`: the slope deletion and the gaps cost
`o(k)`. -/
private lemma free_base (Ab h₀ Ce δ : ℝ) (hh₀ : 0 < h₀) (hδ : 0 < δ) :
    ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟, 𝔟₀ ≤ 𝔟 →
      (1080 * Ab * Real.log 𝔟 + 540) * 𝔟 ^ (-(0.0002 : ℝ)) ≤ δ / 8 ∧
      90 * Ce * 𝔟 ^ (-h₀) ≤ δ / 8 ∧ 1 ≤ 𝔟 := by
  have t1 : Filter.Tendsto
      (fun x : ℝ => (1080 * Ab * Real.log x + 540) * x ^ (-(0.0002 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.0002)).tendsto_div_nhds_zero
    have h2 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.0002)
    have h3 := (h1.const_mul (1080 * Ab)).add (h2.const_mul 540)
    rw [mul_zero, mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le]
    ring
  have t2 : Filter.Tendsto (fun x : ℝ => 90 * Ce * x ^ (-h₀)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop hh₀).const_mul (90 * Ce)
  have hδ8 : 0 < δ / 8 := by positivity
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 ((t1.eventually_le_const hδ8).and
    ((t2.eventually_le_const hδ8).and (Filter.eventually_ge_atTop 1)))
  exact ⟨max b 1, le_max_right _ _, fun x hx => hb x ((le_max_left _ _).trans hx)⟩

/-- The thresholds of (16.4) [pa:initial] in `𝔪`: the coordinates and edges fit the windows and
`D₀ = log Y` is large. -/
private lemma free_mass (a Ce K : ℝ) (ha : 0 < a) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪, 𝔪₀ ≤ 𝔪 → 270 ≤ 𝔪 ∧ Ce ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧
      K ≤ a * Real.log 𝔪 / (4 * Real.pi) ∧ Real.log 𝔪 ≤ 𝔪 ^ (0.5 : ℝ) / 2 := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ (0.5 : ℝ) / 2 := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.5)).bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    linarith
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, K ≤ a * Real.log x / (4 * Real.pi) :=
    ((Real.tendsto_log_atTop.const_mul_atTop ha).atTop_div_const
      (by positivity : (0 : ℝ) < 4 * Real.pi)).eventually_ge_atTop K
  exact Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop (270 : ℝ)).and
    ((Filter.eventually_ge_atTop Ce).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
    (h2.and h1))))

/-- (16.4) [pa:initial] of Proposition 12 [pa:prop]: the source at time 0. -/
theorem free_source : FreeSourceStmt := by
  obtain ⟨c, hc, hgram⟩ := gram_of_slope
  obtain ⟨Ce, hCe, hedge⟩ := edge_rep
  obtain ⟨Cr, hCr, hrows⟩ := edge_rows
  refine ⟨max 1 (max (1 / c) (2 * Cr * Ce / c)), le_max_left _ _, ?_⟩
  intro aE h₀ aμ Ab δ haE hh₀ haμ hAb hδ
  obtain ⟨δ₁, hδ₁0, hδ₁δ, hδ₁1⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ δ₁ ≤ 1 :=
    ⟨min δ 1, lt_min hδ one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨a₀, ha₀, ha₀E, ha₀1⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ aE ∧ a₀ ≤ 1 :=
    ⟨min aE 1, lt_min haE one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Th, hTh1, hThC⟩ : ∃ Th : ℝ, 1 ≤ Th ∧ 32 * Ce / δ₁ ≤ Th :=
    ⟨max 1 (32 * Ce / δ₁), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨𝔪g, hg⟩ := hgram Ab (δ₁ / 8) hAb (by positivity)
  obtain ⟨𝔪r, hr⟩ := hrows Ab hAb
  obtain ⟨𝔪f, hf⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  obtain ⟨𝔟₀, h𝔟₀, hbase⟩ := free_base Ab h₀ Ce δ₁ hh₀ hδ₁0
  obtain ⟨𝔪₁, hmass⟩ := free_mass a₀ Ce (Real.exp Th) ha₀
  refine ⟨max (max (max 𝔪g 𝔪r) 𝔪f) (max 𝔪₁ (𝔟₀ ^ Ab)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ hl2 hl E m hE1 hE2 hroot root n h H D hD hwin
  have h𝔪g : 𝔪g ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪r : 𝔪r ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪f : 𝔪f ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪
  obtain ⟨h270, hCe𝔪, hΛ1, hTY, hΛsmall⟩ :=
    hmass 𝔪 (((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟𝔟 : 𝔟₀ ≤ 𝔟 := by
    have h1 : 𝔟₀ ^ Ab ≤ 𝔟 ^ Ab :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪).trans h𝔪𝔟
    exact (Real.rpow_le_rpow_iff (by linarith) h𝔟.le (by linarith)).1 h1
  obtain ⟨hslopeb, hgapb, h𝔟1⟩ := hbase 𝔟 h𝔟𝔟
  -- the root and the spectral window
  have hY0 : 0 < m.im := by
    have h1 := hroot.1
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl
  obtain ⟨-, hheight, hre0, -⟩ := (hf 𝔪 h𝔪f l hl4 E hE1).2 m hroot
  have hEa : |E| + 1 / 𝔪 ≤ 2 * 𝔪 ^ (-a₀) := by
    have h1 : |E| ≤ 𝔪 ^ (-a₀) :=
      hE1.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith))
    have h2 : 1 / 𝔪 ≤ 𝔪 ^ (-a₀) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    linarith
  have hsum0 : 0 < |E| + 1 / 𝔪 := by
    have := abs_nonneg E
    have : 0 < 1 / 𝔪 := by positivity
    linarith
  have hhlo : a₀ * Real.log 𝔪 ≤ freeHeight E (1 / 𝔪) := by
    have h1 := Real.log_le_log hsum0 hEa
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos h𝔪0 _).ne', Real.log_rpow h𝔪0] at h1
    have h2 : Real.log 2 ≤ Real.log 16 := Real.log_le_log two_pos (by norm_num)
    rw [freeHeight, Real.log_div (by norm_num) hsum0.ne']
    linarith
  have hhhi : freeHeight E (1 / 𝔪) ≤ Real.log 16 + Real.log 𝔪 := by
    have h1 : 1 / 𝔪 ≤ |E| + 1 / 𝔪 := le_add_of_nonneg_left (abs_nonneg E)
    have h2 := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv] at h2
    rw [freeHeight, Real.log_div (by norm_num) hsum0.ne', one_div]
    linarith
  have hπ := Real.pi_pos
  have hh0 : 0 ≤ freeHeight E (1 / 𝔪) :=
    le_trans (mul_nonneg ha₀.le (by linarith)) hhlo
  rw [abs_le] at hheight
  have hYlo : a₀ * Real.log 𝔪 / (4 * Real.pi) ≤ m.im := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hheight.1]
  have hYhi : m.im ≤ Real.log 𝔪 := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have h2 := Real.log_two_lt_d9
    have h3 := Real.pi_gt_three
    have h4 : 4 * Real.pi * m.im ≤ 3 * (Real.log 16 + Real.log 𝔪) := by
      linarith [hheight.2]
    have h5 : 3 * (Real.log 16 + Real.log 𝔪) ≤ 4 * Real.pi * Real.log 𝔪 := by
      have : 12 * Real.log 𝔪 ≤ 4 * Real.pi * Real.log 𝔪 :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    exact le_of_mul_le_mul_left (h4.trans h5) (by positivity)
  have hexp : Real.exp Th ≤ m.im := hTY.trans hYlo
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = Real.log m.im := ⟨_, rfl⟩
  have hD₀T : Th ≤ D₀ := by
    rw [hD₀]
    exact (Real.le_log_iff_exp_le hY0).2 hexp
  have hD₀1 : 1 ≤ D₀ := hTh1.trans hD₀T
  have hY1 : 1 ≤ m.im := (Real.one_le_exp (by linarith)).trans hexp
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m := ⟨_, rfl⟩
  have hzim : z.im = m.im / 𝔪 := by
    rw [hz, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]; ring
  have hzre : |z.re| ≤ 4 * 𝔟 ^ (-(0.003 : ℝ)) := by
    rw [← hz] at hre0
    have h1 : 1 / 𝔪 / 2 ≤ 𝔟 ^ (-(0.003 : ℝ)) := by
      have h2 : 1 / 𝔪 / 2 ≤ 𝔟 ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, div_div, ← one_div]
        exact one_div_le_one_div_of_le h𝔟 (by linarith)
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num))
    have h3 := abs_sub_abs_le_abs_sub z.re E
    linarith
  have hzlo : 1 / 𝔪 ^ 2 ≤ z.im := by
    rw [hzim, div_le_div_iff₀ (by positivity) h𝔪0, one_mul, sq, ← mul_assoc]
    exact le_mul_of_one_le_left h𝔪0.le (one_le_mul_of_one_le_of_one_le hY1 h𝔪1)
  have hzhi : z.im ≤ 𝔟 ^ (-(0.003 : ℝ)) := by
    rw [hzim, div_le_iff₀ h𝔪0]
    have h1 : (2 * 𝔪) ^ (-(0.003 : ℝ)) ≤ 𝔟 ^ (-(0.003 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h𝔟 h𝔟2 (by norm_num)
    have h2 : (1 / 2 : ℝ) * 𝔪 ^ (-(0.003 : ℝ)) ≤ (2 * 𝔪) ^ (-(0.003 : ℝ)) := by
      rw [Real.mul_rpow two_pos.le h𝔪0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔪0.le _)
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have h3 : 𝔪 ^ (0.5 : ℝ) ≤ 𝔪 ^ (-(0.003 : ℝ)) * 𝔪 := by
      conv_rhs => arg 2; rw [← Real.rpow_one 𝔪]
      rw [← Real.rpow_add h𝔪0]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right (h2.trans h1) h𝔪0.le
    linarith
  -- the list
  obtain ⟨hn, hH, hh, hk⟩ := hwin
  have hinj : Function.Injective (listSite l D) :=
    listSite_inj (by linarith) hh₀.le haμ.le hAb h𝔟 h𝔪𝔟 hl hD ⟨hn, hH, hh, hk⟩
  have hH1 : (1 : ℝ) ≤ H := (Real.one_le_rpow h𝔟1 hh₀.le).trans hH
  have hnH : (n : ℝ) * H ≤ 45 * D.length := by exact_mod_cast hD.length_ge
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hk0 : 0 < D.length := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * H := one_le_mul_of_one_le_of_one_le hn1 hH1
    have h2 : (0 : ℝ) < D.length := by linarith
    exact_mod_cast h2
  have hk𝔪 : (D.length : ℝ) ≤ 𝔪 := by
    refine hk.trans (mul_le_of_le_one_right h𝔪0.le ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by linarith)
  have hkr : (0 : ℝ) ≤ D.length := Nat.cast_nonneg _
  have hnk : (n : ℝ) ≤ 45 * D.length :=
    (le_mul_of_one_le_right hn0 hH1).trans hnH
  obtain ⟨σ, τ, a, b, hσ, hτ, ha, hb, hpar, hsite, hsize, hgaps⟩ := list_coords hD
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 * n * (2 * h + 1) := ⟨_, rfl⟩
  have hR : ∀ i, |(a i : ℝ)| ≤ R ∧ |(b i : ℝ)| ≤ R := by
    intro i
    rw [hRdef]
    exact ⟨by exact_mod_cast (hsize i).1, by exact_mod_cast (hsize i).2⟩
  have hRk : R ≤ (180 * Real.log 𝔪 + 90) * D.length := by
    have h1 : (n : ℝ) * h ≤ 45 * D.length * Real.log 𝔪 := by
      calc (n : ℝ) * h ≤ n * (H * Real.log 𝔪) := mul_le_mul_of_nonneg_left hh hn0
        _ = (n * H) * Real.log 𝔪 := by ring
        _ ≤ 45 * D.length * Real.log 𝔪 := mul_le_mul_of_nonneg_right hnH (by linarith)
    have e : R = 4 * ((n : ℝ) * h) + 2 * n := by rw [hRdef]; ring
    rw [e]
    linarith
  have hR𝔪 : R ≤ 𝔪 ^ 3 := by
    have hlog : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
    calc R ≤ (180 * Real.log 𝔪 + 90) * D.length := hRk
      _ ≤ (270 * 𝔪) * 𝔪 := mul_le_mul (by linarith) hk𝔪 hkr (by positivity)
      _ ≤ (𝔪 * 𝔪) * 𝔪 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h270 h𝔪0.le) h𝔪0.le
      _ = 𝔪 ^ 3 := by ring
  -- the slope deletion and the lower bound on the kept indices
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 𝔟 ^ (0.0002 : ℝ) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := hlam ▸ Real.rpow_pos_of_pos h𝔟 _
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨s, hscard, hsl⟩ := slope_delete ha hb (lam := lam) (Δ := 2 * R) hlam0 (by linarith)
    (fun i j => by
      have h1 := abs_le.1 (hR i).2
      have h2 := abs_le.1 (hR j).2
      push_cast
      linarith [h1.1, h2.2])
  obtain ⟨ι, hιs⟩ : ∃ ι : Fin s.card ↪o Fin D.length, ∀ i, ι i ∈ s :=
    ⟨s.orderEmbOfFin rfl, fun i => s.orderEmbOfFin_mem rfl i⟩
  have hsk : s.card ≤ D.length := by simpa using s.card_le_univ
  have hskr : (s.card : ℝ) ≤ D.length := by exact_mod_cast hsk
  obtain ⟨W', hW'dim, hW'low⟩ := hg 𝔪 𝔟 h𝔪g h𝔟 h𝔟2 h𝔪𝔟 l hl2 hl z hzre hzlo hzhi s.card
    (a ∘ ι) (b ∘ ι) root σ τ (hskr.trans hk𝔪) hσ hτ (ha.comp ι.strictMono)
    (hb.comp ι.monotone) (fun i => hpar _)
    (fun i => ⟨(hR _).1.trans hR𝔪, (hR _).2.trans hR𝔪⟩)
    (fun i j hij => hlam ▸ hsl _ (hιs i) _ (hιs j) (ι.strictMono hij))
  obtain ⟨ext0, hext0⟩ : ∃ f : (Fin s.card → ℝ) →ₗ[ℝ] (Fin D.length → ℝ),
      ∀ u, f u = Function.extend ι u 0 :=
    ⟨Function.ExtendByZero.linearMap ℝ ℝ ι, fun _ => rfl⟩
  have hexti : ∀ u i, ext0 u (ι i) = u i := fun u i => by
    rw [hext0, ι.injective.extend_apply]
  have hext_off : ∀ u i, i ∉ Set.range ι → ext0 u i = 0 := fun u i hi => by
    rw [hext0, Function.extend_apply' _ _ _ hi, Pi.zero_apply]
  have hext_inj : Function.Injective ext0 := fun u v huv => by
    funext i
    rw [← hexti u i, ← hexti v i, huv]
  have hW1 : Module.finrank ℝ (W'.map ext0) = Module.finrank ℝ W' :=
    (Submodule.equivMapOfInjective ext0 hext_inj W').finrank_eq.symm
  -- the edges and the rows
  obtain ⟨ne, e, We, w, hne, hedges, hWe, hWev⟩ :=
    hedge D.length a b n D₀ R ha hb hpar hD₀1 hR hgaps
  have hne𝔪 : (ne : ℝ) ≤ 𝔪 ^ 2 := by
    refine hne.trans ?_
    rw [sq]
    exact mul_le_mul hCe𝔪 hk𝔪 hkr h𝔪0.le
  obtain ⟨Wr, hWr, hWrv⟩ := hr 𝔪 𝔟 h𝔪r h𝔟 h𝔟2 h𝔪𝔟 l hl2 hl z hzre hzlo hzhi ne e root σ τ D₀
    hσ hτ hD₀1 hne𝔪 (fun i => ⟨(hedges i).1, (hedges i).2.1.trans hR𝔪,
      (hedges i).2.2.trans hR𝔪⟩)
  obtain ⟨W2, hW2⟩ : ∃ W2 : Submodule ℝ (Fin D.length → ℝ), W2 = We ⊓ Wr.comap w := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ (Fin D.length → ℝ), W = W'.map ext0 ⊓ W2 := ⟨_, rfl⟩
  -- the dimension
  have hdim : (1 - δ) * D.length ≤ (Module.finrank ℝ W : ℝ) := by
    have h2 : Module.finrank ℝ We + Module.finrank ℝ Wr ≤ Module.finrank ℝ W2 + ne := by
      rw [hW2]; exact free_finrank We Wr w
    have h3 : Module.finrank ℝ (W'.map ext0) + Module.finrank ℝ W2 ≤
        Module.finrank ℝ W + D.length := by
      have h4 := Submodule.finrank_sup_add_finrank_inf_eq (W'.map ext0) W2
      have h5 := (W'.map ext0 ⊔ W2).finrank_le
      rw [Module.finrank_fin_fun] at h5
      rw [hW]
      omega
    rw [hW1] at h3
    have h2r : (Module.finrank ℝ We : ℝ) + Module.finrank ℝ Wr ≤
        Module.finrank ℝ W2 + ne := by exact_mod_cast h2
    have h3r : (Module.finrank ℝ W' : ℝ) + Module.finrank ℝ W2 ≤
        Module.finrank ℝ W + D.length := by exact_mod_cast h3
    -- the four losses
    have hL1 : (D.length : ℝ) - s.card ≤ δ₁ / 8 * D.length := by
      have h4 : lam * ((D.length : ℝ) - s.card) ≤ lam * (δ₁ / 8 * D.length) := by
        have h5 : 3 * (2 * R) ≤ (1080 * Ab * Real.log 𝔟 + 540) * D.length := by
          have h6 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
            rw [← Real.log_rpow h𝔟]
            exact Real.log_le_log h𝔪0 h𝔪𝔟
          have h7 : (180 * Real.log 𝔪 + 90) * D.length ≤
              (180 * (Ab * Real.log 𝔟) + 90) * D.length :=
            mul_le_mul_of_nonneg_right (by linarith) hkr
          linarith
        have h8 : (1080 * Ab * Real.log 𝔟 + 540) ≤ δ₁ / 8 * lam := by
          rw [Real.rpow_neg h𝔟.le, ← hlam] at hslopeb
          rwa [← div_eq_mul_inv, div_le_iff₀ hlam0] at hslopeb
        refine hscard.trans (h5.trans (le_trans (mul_le_mul_of_nonneg_right h8 hkr)
          (le_of_eq ?_)))
        ring
      exact le_of_mul_le_mul_left h4 hlam0
    have hD₀0 : 0 < D₀ := by linarith
    have h32 : 32 * Ce ≤ δ₁ * D₀ := by
      have h4 := hThC.trans hD₀T
      rwa [div_le_iff₀' hδ₁0] at h4
    have hL2 : Ce * (D.length / D₀) ≤ δ₁ / 32 * D.length := by
      rw [mul_div_assoc', div_le_iff₀ hD₀0]
      have := mul_le_mul_of_nonneg_right h32 hkr
      linarith
    have hL3 : Ce * (n + 1) ≤ δ₁ / 8 * D.length := by
      have h4 : (n : ℝ) * 𝔟 ^ h₀ ≤ 45 * D.length :=
        (mul_le_mul_of_nonneg_left hH hn0).trans hnH
      have h5 : (n : ℝ) ≤ 45 * D.length * 𝔟 ^ (-h₀) := by
        rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h𝔟 _)]
        exact h4
      have h6 : Ce * (n + 1) ≤ Ce * (2 * (45 * D.length * 𝔟 ^ (-h₀))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h7 := mul_le_mul_of_nonneg_right hgapb hkr
      linarith
    have hL4 : 4 * (ne / D₀ ^ 2) ≤ δ₁ / 8 * D.length := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_right h32 hkr
      have h5 : D₀ ≤ D₀ ^ 2 := le_self_pow₀ hD₀1 two_ne_zero
      have h6 : δ₁ * D.length * D₀ ≤ δ₁ * D.length * D₀ ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg hδ₁0.le hkr)
      linarith
    have h8 : (1 - δ₁ / 8) * (s.card : ℝ) ≥ s.card - δ₁ / 8 * D.length := by
      have := mul_le_mul_of_nonneg_left hskr (by positivity : 0 ≤ δ₁ / 8)
      linarith
    have h9 : δ₁ * D.length ≤ δ * D.length := mul_le_mul_of_nonneg_right hδ₁δ hkr
    have h10 : 0 ≤ δ₁ * D.length := mul_nonneg hδ₁0.le hkr
    linarith
  -- the two properties on the intersection
  have hlow : ∀ v ∈ W, c * ∑ i, v i ^ 2 ≤
      ∑ i, ∑ j, v i * (freeKernel l z (listSite l D i) (listSite l D j)).im * v j := by
    intro v hv
    rw [hW] at hv
    obtain ⟨u, hu, rfl⟩ := (Submodule.mem_inf.1 hv).1
    have e1 : ∑ i, u i ^ 2 = ∑ i, ext0 u i ^ 2 :=
      Fintype.sum_of_injective ι ι.injective _ _
        (fun i hi => by rw [hext_off u i hi]; ring) (fun i => by rw [hexti])
    have e2 : ∑ i, ∑ j, u i *
          (freeKernel l z (abSite l root σ τ ((a ∘ ι) i, (b ∘ ι) i))
            (abSite l root σ τ ((a ∘ ι) j, (b ∘ ι) j))).im * u j =
        ∑ i, ∑ j, ext0 u i *
          (freeKernel l z (listSite l D i) (listSite l D j)).im * ext0 u j := by
      refine Fintype.sum_of_injective ι ι.injective _ _ (fun i hi => ?_) (fun i => ?_)
      · exact Finset.sum_eq_zero fun j _ => by rw [hext_off u i hi]; ring
      · refine Fintype.sum_of_injective ι ι.injective _ _ (fun j hj => ?_) (fun j => ?_)
        · rw [hext_off u j hj]; ring
        · rw [hexti, hexti, hsite, hsite]
          rfl
    rw [← e1, ← e2]
    exact hW'low u hu
  have hrow : ∀ v ∈ W, ∀ x, ‖∑ i, (v i : ℂ) * freeKernel l z x (listSite l D i)‖ ^ 2 ≤
      Cr * Ce * D₀ ^ 4 * ∑ i, v i ^ 2 := by
    intro v hv x
    rw [hW, hW2] at hv
    obtain ⟨hve, hvr⟩ := Submodule.mem_inf.1 (Submodule.mem_inf.1 hv).2
    obtain ⟨hwn, hwf⟩ := hWev v hve
    have hsum : ∑ i, (v i : ℂ) * freeKernel l z x (listSite l D i) =
        ∑ i, (w v i : ℂ) * (freeKernel l z x (abSite l root σ τ (e i).1) +
          freeKernel l z x (abSite l root σ τ (edgeEnd (e i)))) := by
      apply Complex.ext
      · simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.add_re, hsite]
        exact hwf fun q => (freeKernel l z x (abSite l root σ τ q)).re
      · simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.add_im, hsite]
        exact hwf fun q => (freeKernel l z x (abSite l root σ τ q)).im
    rw [hsum]
    refine (hWrv (w v) hvr x).trans ?_
    calc Cr * D₀ ^ 2 * ∑ i, w v i ^ 2 ≤ Cr * D₀ ^ 2 * (Ce * D₀ ^ 2 * ∑ i, v i ^ 2) :=
          mul_le_mul_of_nonneg_left hwn (by have : 0 ≤ Cr := (by linarith); positivity)
      _ = _ := by ring
  -- the source
  have hC' : 0 ≤ Cr * Ce * D₀ ^ 4 := by
    have : 0 ≤ Cr := by linarith
    have : 0 ≤ Ce := by linarith
    positivity
  obtain ⟨q, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩ :=
    free_core (E := E) (m := m) (z := z) h𝔪0 hY0 hz hc hC' hk0 hinj W hlow hrow
  refine ⟨q, hq1, hq2, hq3, hq4, fun v => (hq5 v).trans ?_, hq6.trans ?_, hdim.trans hq7⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => sq_nonneg _)
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hY0.le
  · rw [← hD₀]
    refine div_le_div_of_nonneg_right ?_ hY0.le
    have e1 : 2 * (Cr * Ce * D₀ ^ 4) / c = 2 * Cr * Ce / c * D₀ ^ 4 := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity)

end Anderson2D.Stage
