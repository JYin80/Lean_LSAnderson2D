module

public import AndersonEdge.Assembly.PathSites

/-!
# The record of the path at `s_w`

§§33.6 [sub:hybrid-6] and 43.2 [sub:joint-2]: the state of the reference operator with the static
mask, and the frames of the lists.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Forest Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### The tiles without a charge -/

/-- The threshold `u^{0.00014}` of (32.4) [eq:L9] is nonnegative for every real `u`. -/
private lemma pathStart_act (u : ℝ) : 0 ≤ selAct u := by
  unfold selAct
  rcases le_or_gt 0 u with h | h
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h]
    have := Real.pi_pos
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;> nlinarith

/-- A site lies in the region of a supertile exactly if a fine tile of the supertile lies below it,
§33.1 [sub:hybrid-1]. -/
private lemma pathStart_reg {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q]
    {a : TileIndex D.W.q D.W.q} {x : Site l} : x ∈ D.reg a ↔
      ∃ b, InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b ∧ D.W.Above b x := by
  classical
  unfold PathSel.reg SelObj.AboveSet InSet SelObj.Above
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]

/-- On the event a supertile without a positive charge has no block and no diagonal, (33.1)
[eq:L11]: all its endpoint charges vanish. -/
private lemma pathStart_zero {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar}
    {c : SelConst} (hD : D.SelOk H c) {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ D.A)
    {a : TileIndex D.W.q D.W.q} (ha : ¬ 0 < D.ch ω a) :
    D.blk H ω a = 0 ∧ ∀ x, D.dg H ω a x = 0 := by
  classical
  have h0 : ∀ j b, 0 ≤ D.W.bp ω j b := fun j b => by
    rcases hD.sel.charge.floor ω j b with h | h
    · exact h.ge
    · exact (pathStart_act _).trans h.le
  have e : D.ch ω a = ∑ b ∈ Finset.univ.filter
      (InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a)), ∑ j, D.W.bp ω j b := by
    unfold PathSel.ch
    rw [ite_eq_left hω]
    unfold SelObj.chg
    convert hD.sel.charge.sum ω ((tileIdx D.W.q).symm a)
  have hr : ∀ b, InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b → ∀ j,
      D.W.Bl ω j b = 0 ∧ ∀ x, InTile l' D.W.k b x → D.W.r ω j x = 0 := fun b hb j => by
    have h1 : D.W.bp ω j b ≤ D.ch ω a := by
      rw [e]
      refine le_trans ?_ (Finset.single_le_sum
        (fun b _ => Finset.sum_nonneg fun j _ => h0 j b)
        (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
      exact Finset.single_le_sum (fun j _ => h0 j b) (Finset.mem_univ j)
    exact hD.sel.resid.zero ω j b (le_antisymm (h1.trans (not_lt.1 ha)) (h0 j b))
  refine ⟨?_, fun x => ?_⟩
  · unfold PathSel.blk
    rw [ite_eq_left hω]
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun j _ => ?_
    rw [(hr b (Finset.mem_filter.1 hb).2.2 j).1]
    simp only [liftMat, Matrix.mul_zero, Matrix.zero_mul]
  · unfold PathSel.dg
    split_ifs with h
    · obtain ⟨b, hb, hx⟩ := (pathStart_reg D).1 h.2
      unfold SelObj.dPhys liftDiag SelObj.dg
      split_ifs
      · rw [Finset.sum_eq_zero fun j _ => (hr b hb j).2 _ hx, zero_div]
      · rw [zero_div]
    · rfl

/-! ### The state at `s_w` -/

/-- At `β ≤ 0` a Hermitian matrix has no positive root, since
`Im G_xx = β∑_z |G_xz|² Im ν_z`. -/
private lemma pathStart_noroot {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    (hM : M.IsHermitian) {E β : ℝ} (hβ : β ≤ 0) (ν : Site l → ℂ) : ¬ IsPositiveRoot M E β ν := by
  rintro ⟨hdet, hdiag, hpos⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fieldPencil M E β ν := ⟨_, rfl⟩
  rw [← hA] at hdet hdiag
  obtain ⟨G, hG⟩ : ∃ G, G = A⁻¹ := ⟨_, rfl⟩
  have h2 : G * A = 1 := hG ▸ Matrix.nonsing_inv_mul _ hdet
  have h3 : Aᴴ - A = diagonal fun z => (β : ℂ) * (ν z - star (ν z)) := by
    ext a b
    have hs : star (M b a) = M a b := hM.apply a b
    rw [Matrix.sub_apply, conjTranspose_apply, hA]
    unfold fieldPencil
    by_cases h : a = b
    · subst h
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
        smul_eq_mul, mul_one, star_sub, star_mul', hs, Complex.star_def, Complex.conj_ofReal]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Ne.symm h),
        diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h), smul_zero, sub_zero, hs, sub_self]
  have h4 : G - Gᴴ = G * (Aᴴ - A) * Gᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc,
      ← conjTranspose_mul, h2, conjTranspose_one, Matrix.mul_one]
  have h5 := congrArg Complex.im (congrFun (congrFun h4 0) 0)
  rw [h3, Matrix.sub_apply, conjTranspose_apply, Matrix.mul_apply] at h5
  simp only [mul_diagonal, conjTranspose_apply, Complex.im_sum] at h5
  have h6 : ∀ z, (G 0 z * ((β : ℂ) * (ν z - (starRingEnd ℂ) (ν z))) *
      (starRingEnd ℂ) (G 0 z)).im = β * (2 * (Complex.normSq (G 0 z) * (ν z).im)) := fun z => by
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add] at h5
  simp only [h6] at h5
  have h7 : ∑ z, β * (2 * (Complex.normSq (G 0 z) * (ν z).im)) ≤ 0 :=
    Finset.sum_nonpos fun z _ => mul_nonpos_of_nonpos_of_nonneg hβ
      (mul_nonneg zero_le_two (mul_nonneg (Complex.normSq_nonneg _) (hpos z).le))
  have h8 : G 0 0 = ν 0 := by rw [hG]; exact (hdiag 0).symm
  rw [h8] at h5
  have := hpos 0
  linarith

/-- The state of a real symmetric matrix at `γ ≤ 0` has a real resolvent and no field, since there
is no positive root. -/
private lemma pathStart_off {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E : ℝ) {γ : ℝ} (hγ : γ ≤ 0) (p : (Site l → ℝ) × ℝ) :
    (∀ x z, ((stateData' H0 E γ p).G x z).im = 0) ∧ ∀ x, (stateData' H0 E γ p).ν x = 0 := by
  have hZ : (respHam' H0 p.1).IsHermitian := hH.1.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (p.1 x)))
  have hβ : remVar γ p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ (Real.exp_pos _).le
  have hno : p ∉ rootDomain' H0 E γ := by
    rintro ⟨ν, q, h⟩
    exact pathStart_noroot hZ hβ ν h.1
  have hν : rootField' H0 E γ p = 0 := by
    unfold rootField'
    exact dite_eq_right hno
  refine ⟨fun x z => ?_, fun x => congrFun hν x⟩
  obtain ⟨A, hA⟩ : ∃ A, A = respHam' H0 p.1 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) :=
    ⟨_, rfl⟩
  have hG : (stateData' H0 E γ p).G = A⁻¹ := by
    have h : fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) = A := by
      rw [hν, hA]
      unfold fieldPencil
      rw [show diagonal (0 : Site l → ℂ) = 0 from diagonal_zero, smul_zero, sub_zero]
    exact congrArg (fun B => B⁻¹) h
  have hAH : A.IsHermitian := by
    rw [hA]
    refine hZ.sub ?_
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hAT : Aᵀ = A := by
    have h0 : H0ᵀ = H0 := by
      ext a b
      have h1 : star (H0 a b) = H0 b a := hH.1.apply b a
      rw [transpose_apply, ← h1]
      exact Complex.conj_eq_iff_im.2 (hH.2 a b)
    rw [hA]
    unfold respHam'
    rw [transpose_sub, transpose_add, transpose_smul, transpose_one, diagonal_transpose, h0]
  have hsym : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAT]
  have h1 : star (A⁻¹ x z) = A⁻¹ z x := hAH.inv.apply z x
  have h2 : A⁻¹ z x = A⁻¹ x z := congrFun (congrFun hsym x) z
  rw [hG]
  exact Complex.conj_eq_iff_im.1 (h1.trans h2)

/-- The forms of a list vanish at a state with a real resolvent and no field. -/
private lemma pathStart_null {l : ℕ} [NeZero l] {kk : ℕ} {d : RespData l}
    (hG : ∀ x z, (d.G x z).im = 0) (hν : ∀ x, d.ν x = 0) (S : Matrix (Site l) (Fin kk) ℝ)
    (f : Fin kk → ℝ) :
    f ⬝ᵥ (srcGram d S *ᵥ f) = 0 ∧ Fq d (colVec S f) = 0 ∧ Rq d (colVec S f) = 0 := by
  have h1 : d.G.map Complex.im = 0 := by
    ext x z
    exact hG x z
  have h2 : Rmat d = 0 := by
    unfold Rmat
    rw [← diagonal_zero]
    refine congrArg diagonal (funext fun a => ?_)
    simp only [RespData.y, hν a, Complex.zero_im, mul_zero, Real.sqrt_zero, Complex.ofReal_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold srcGram
    rw [h1, Matrix.mul_zero, Matrix.zero_mul, zero_mulVec, dotProduct_zero]
  all_goals simp [Fq, Rq, fourthC, l2sq, h2]

/-- The forms of a list are measurable functions of the data of the state. -/
private lemma pathStart_forms {Ω : Type*} [MeasurableSpace Ω] {l : ℕ} [NeZero l] {kk : ℕ}
    {d : Ω → RespData l} (hm : Measurable fun ω => (d ω).m) (hβ : Measurable fun ω => (d ω).β)
    (hG : ∀ x z, Measurable fun ω => (d ω).G x z) (hν : ∀ x, Measurable fun ω => (d ω).ν x)
    (S : Matrix (Site l) (Fin kk) ℝ) (f : Fin kk → ℝ) :
    (Measurable fun ω => f ⬝ᵥ (srcGram (d ω) S *ᵥ f)) ∧
      (Measurable fun ω => Fq (d ω) (colVec S f)) ∧ Measurable fun ω => Rq (d ω) (colVec S f) := by
  have hy : ∀ x, Measurable fun ω => (d ω).y x := fun x => Complex.measurable_im.comp (hν x)
  have hw : ∀ x, Measurable fun ω => ((Rmat (d ω) * (d ω).G) *ᵥ colVec S f) x := fun x => by
    simp only [Rmat, mulVec, dotProduct, diagonal_mul]
    exact Finset.measurable_sum _ fun z _ => ((Complex.measurable_ofReal.comp
      ((hβ.mul (hy x)).sqrt)).mul (hG x z)).mul_const _
  refine ⟨?_, ?_, ?_⟩
  · simp only [srcGram, dotProduct, mulVec]
    refine Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
    refine (Finset.measurable_sum _ fun z _ => ?_).mul_const _
    refine (Finset.measurable_sum _ fun x _ => ?_).mul_const _
    exact measurable_const.mul (Complex.measurable_im.comp (hG x z))
  · unfold Fq fourthC RespData.mass RespData.h
    exact Finset.measurable_sum _ fun x _ =>
      ((hw x).norm.pow_const 4).div ((hβ.div hm).mul ((hy x).pow_const 2))
  · unfold Rq l2sq
    exact Finset.measurable_sum _ fun x _ => (hw x).norm.pow_const 2

/-- The diffusion length of a state with `γ = 1/u` at the time `s` is `ue^{s/2}`. -/
private lemma pathStart_ell {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {u : ℝ}
    (hu : 0 < u) (p : (Site l → ℝ) × ℝ) : ellOf (stateData' H0 E (1 / u) p) = ellAt u p.2 := by
  have h : (stateData' H0 E (1 / u) p).h = ((u * Real.exp (p.2 / 2))⁻¹) ^ 2 := by
    have e : Real.exp (p.2 / 2) ^ 2 = Real.exp p.2 := by
      rw [sq, ← Real.exp_add, add_halves]
    change remVar (1 / u) p.2 / (1 / (1 / u)) = _
    unfold remVar
    rw [one_div_one_div, inv_pow, mul_pow, e, Real.exp_neg]
    field_simp
  unfold ellOf ellAt
  rw [h, Real.sqrt_sq (by positivity), one_div, inv_inv]

/-! ### The forms of a list -/

/-- The Gram matrix of `SB`. -/
private lemma pathStart_gram {l : ℕ} [NeZero l] (d : RespData l) {kk r : ℕ}
    (S : Matrix (Site l) (Fin kk) ℝ) (B : Matrix (Fin kk) (Fin r) ℝ) :
    srcGram d (S * B) = Bᵀ * srcGram d S * B := by
  unfold srcGram
  simp only [transpose_mul, Matrix.mul_assoc]

/-- The quadratic form of `SB` at `v` is that of `S` at `Bv`. -/
private lemma pathStart_quad {l : ℕ} [NeZero l] (d : RespData l) {kk r : ℕ}
    (S : Matrix (Site l) (Fin kk) ℝ) (B : Matrix (Fin kk) (Fin r) ℝ) (v : Fin r → ℝ) :
    v ⬝ᵥ (srcGram d (S * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (srcGram d S *ᵥ (B *ᵥ v)) := by
  rw [pathStart_gram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The vector `SBv` is the image of `v` under `SB`. -/
private lemma pathStart_col {l : ℕ} [NeZero l] {kk r : ℕ} (S : Matrix (Site l) (Fin kk) ℝ)
    (B : Matrix (Fin kk) (Fin r) ℝ) (v : Fin r → ℝ) : colVec (S * B) v = colVec S (B *ᵥ v) := by
  funext a
  unfold colVec
  rw [mulVec_mulVec]

/-- `RGSBv` is `Uv` for the source matrix `U = RG(SB)` of (20.5) [eq:L6]. -/
private lemma pathStart_source {l : ℕ} [NeZero l] (d : RespData l) {kk r : ℕ}
    (S : Matrix (Site l) (Fin kk) ℝ) (B : Matrix (Fin kk) (Fin r) ℝ) (v : Fin r → ℝ) :
    (Rmat d * d.G) *ᵥ colVec S (B *ᵥ v) = srcU d (S * B) *ᵥ fun j => (v j : ℂ) := by
  have h : colVec S (B *ᵥ v) = (S * B).map Complex.ofReal *ᵥ fun j => (v j : ℂ) := by
    funext a
    unfold colVec
    rw [mulVec_mulVec]
    exact RingHom.map_mulVec Complex.ofRealHom (S * B) v a
  rw [h, mulVec_mulVec]
  simp only [srcU, Rmat]

/-- A matrix with `UᴴU = 1` keeps the second norm of a real vector. -/
private lemma pathStart_iso {κ : Type*} [Fintype κ] {r : ℕ} {U : Matrix κ (Fin r) ℂ}
    (hU : Uᴴ * U = 1) (v : Fin r → ℝ) :
    ∑ a, ‖(U *ᵥ fun j => (v j : ℂ)) a‖ ^ 2 = ∑ j, v j ^ 2 := by
  have h : star (U *ᵥ fun j => (v j : ℂ)) ⬝ᵥ (U *ᵥ fun j => (v j : ℂ)) =
      star (fun j => (v j : ℂ)) ⬝ᵥ fun j => (v j : ℂ) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  simp only [dotProduct, Pi.star_apply, e, ← Complex.ofReal_sum] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using Complex.ofReal_injective h

/-- The forms of a list are continuous in the vector. -/
private lemma pathStart_cont {l : ℕ} [NeZero l] (d : RespData l) {kk : ℕ}
    (S : Matrix (Site l) (Fin kk) ℝ) :
    (Continuous fun θ : Fin kk → ℝ => θ ⬝ᵥ (srcGram d S *ᵥ θ)) ∧
      (Continuous fun θ : Fin kk → ℝ => Fq d (colVec S θ)) ∧
      Continuous fun θ : Fin kk → ℝ => Rq d (colVec S θ) := by
  have hc : Continuous fun θ : Fin kk → ℝ => colVec S θ := by
    unfold colVec
    exact continuous_pi fun a => Complex.continuous_ofReal.comp
      ((continuous_apply a).comp (continuous_const.matrix_mulVec continuous_id))
  have hw : ∀ a, Continuous fun θ : Fin kk → ℝ => ((Rmat d * d.G) *ᵥ colVec S θ) a := fun a =>
    (continuous_apply a).comp (continuous_const.matrix_mulVec hc)
  refine ⟨continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id), ?_, ?_⟩
  · unfold Fq fourthC
    exact continuous_finsetSum _ fun a _ => ((hw a).norm.pow 4).div_const _
  · unfold Rq l2sq
    exact continuous_finsetSum _ fun a _ => (hw a).norm.pow 2

/-- The forms of a list have the degrees `2`, `4` and `2`. -/
private lemma pathStart_smul {l : ℕ} [NeZero l] (d : RespData l) {kk : ℕ}
    (S : Matrix (Site l) (Fin kk) ℝ) (θ : Fin kk → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (t • θ) ⬝ᵥ (srcGram d S *ᵥ (t • θ)) = t ^ 2 * (θ ⬝ᵥ (srcGram d S *ᵥ θ)) ∧
      √(Fq d (colVec S (t • θ))) = t ^ 2 * √(Fq d (colVec S θ)) ∧
      Rq d (colVec S (t • θ)) = t ^ 2 * Rq d (colVec S θ) := by
  have hc : colVec S (t • θ) = (t : ℂ) • colVec S θ := by
    funext a
    simp only [colVec, mulVec_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hw : ∀ a, ‖((Rmat d * d.G) *ᵥ colVec S (t • θ)) a‖ =
      t * ‖((Rmat d * d.G) *ᵥ colVec S θ) a‖ := fun a => by
    rw [hc, mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht]
  refine ⟨?_, ?_, ?_⟩
  · rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  · have h : Fq d (colVec S (t • θ)) = (t ^ 2) ^ 2 * Fq d (colVec S θ) := by
      unfold Fq fourthC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hw]
      ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  · unfold Rq l2sq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hw, mul_pow]

/-! ### The frames -/

/-- A real matrix with an injective action has an orthonormal frame of its range. -/
private lemma pathStart_orth {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (hB : ∀ c, B *ᵥ c = 0 → c = 0) : ∃ N : Matrix (Fin m) (Fin m) ℝ, (B * N)ᵀ * (B * N) = 1 := by
  obtain ⟨b, hb⟩ : ∃ b : Fin m → EuclideanSpace ℝ (Fin k),
      ∀ j, b j = WithLp.toLp 2 fun i => B i j := ⟨_, fun _ => rfl⟩
  have hsum : ∀ (g : Fin m → ℝ) (i : Fin k), (∑ j, g j • b j) i = (B *ᵥ g) i := fun g i => by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, hb, smul_eq_mul, mulVec,
      dotProduct, mul_comm]
  have hli : LinearIndependent ℝ b := by
    refine Fintype.linearIndependent_iff.2 fun g hg => congrFun (hB g (funext fun i => ?_))
    rw [← hsum, hg]
    rfl
  have on := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  have hsp : ∀ j, ∃ c : Fin m → ℝ,
      ∑ t, c t • b t = InnerProductSpace.gramSchmidtNormed ℝ b j := fun j => by
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).1 ?_
    rw [← InnerProductSpace.span_gramSchmidt ℝ b,
      ← InnerProductSpace.span_gramSchmidtNormed_range b]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose C hC using hsp
  refine ⟨Matrix.of fun t j => C j t, ?_⟩
  have e : ∀ i j, (B * Matrix.of fun t j => C j t) i j =
      (InnerProductSpace.gramSchmidtNormed ℝ b j) i := fun i j => by
    rw [← hC j, hsum]
    simp only [Matrix.mul_apply, Matrix.of_apply, mulVec, dotProduct]
  ext i j
  have h := orthonormal_iff_ite.1 on i j
  rw [PiLp.inner_apply] at h
  rw [Matrix.one_apply, Matrix.mul_apply, ← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [transpose_apply, e, e, RCLike.inner_apply, conj_trivial, mul_comm]

/-- From (20.5) [eq:L6] at one state: an orthonormal frame of dimension `m` on whose unit sphere the
two bounds of (43.1) [eq:L43] hold strictly, with the constants doubled. -/
private lemma pathStart_good {l : ℕ} [NeZero l] {d : RespData l} {kk m : ℕ}
    {S : Matrix (Site l) (Fin kk) ℝ} {cw Cw : ℝ} (hC : 0 < Cw)
    (hm : ∀ r : ℕ, cw * (kk / Real.log (2 + kk)) ≤ r → m ≤ r) (h : ListOut d S cw Cw) :
    ∃ V : Matrix (Fin kk) (Fin m) ℝ, Vᵀ * V = 1 ∧ ∀ f : Fin m → ℝ, ∑ j, f j ^ 2 = 1 →
      1 / (2 * Cw) < (V *ᵥ f) ⬝ᵥ (srcGram d S *ᵥ (V *ᵥ f)) ∧
        √(Fq d (colVec S (V *ᵥ f))) < 2 * √Cw * Rq d (colVec S (V *ᵥ f)) := by
  obtain ⟨r, B, hr, hB, hU, hG, hF⟩ := h
  have hmr : m ≤ r := hm r hr
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin r) (Fin m) ℝ,
      E = (1 : Matrix (Fin r) (Fin r) ℝ).submatrix id (Fin.castLE hmr) := ⟨_, rfl⟩
  have hEE : Eᵀ * E = 1 := by
    rw [hE, transpose_submatrix, transpose_one,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
      submatrix_one _ (Fin.castLE_injective hmr)]
  have hinj : ∀ c, (B * E) *ᵥ c = 0 → c = 0 := fun c hc => by
    have h1 : (B * E)ᵀ * srcGram d S * (B * E) = 1 := by
      have h2 : (B * E)ᵀ * srcGram d S * (B * E) = Eᵀ * (Bᵀ * srcGram d S * B) * E := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [h2, ← pathStart_gram, hG, Matrix.mul_one, hEE]
    rw [← one_mulVec c, ← h1, ← mulVec_mulVec, hc, mulVec_zero]
  obtain ⟨N, hN⟩ := pathStart_orth (B * E) hinj
  have hV : B * E * N = B * (E * N) := Matrix.mul_assoc _ _ _
  rw [hV] at hN
  refine ⟨B * (E * N), hN, fun f hf => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (E * N) *ᵥ f := ⟨_, rfl⟩
  have hVf : (B * (E * N)) *ᵥ f = B *ᵥ v := by rw [hv, mulVec_mulVec]
  have hsq : ∀ (n : ℕ) (w : Fin n → ℝ), w ⬝ᵥ w = ∑ j, w j ^ 2 := fun n w => by
    simp only [dotProduct, sq]
  have h1 : 1 ≤ Cw * ∑ j, v j ^ 2 := by
    have h2 : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = f ⬝ᵥ f := by
      rw [← hVf, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hN, one_mulVec]
    rw [hsq, hsq, hf] at h2
    exact h2 ▸ hB v
  have hR : Rq d (colVec S (B *ᵥ v)) = ∑ j, v j ^ 2 := by
    unfold Rq l2sq
    rw [pathStart_source]
    exact pathStart_iso hU v
  have hFq : Fq d (colVec S (B *ᵥ v)) ≤ Cw * (∑ j, v j ^ 2) ^ 2 := by
    unfold Fq fourthC
    rw [pathStart_source]
    refine (hF _).trans_eq ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hQ : (B *ᵥ v) ⬝ᵥ (srcGram d S *ᵥ (B *ᵥ v)) = ∑ j, v j ^ 2 := by
    rw [← pathStart_quad, hG, one_mulVec, hsq]
  have hx : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx0 : 0 < ∑ j, v j ^ 2 := pos_of_mul_pos_right (by linarith) hC.le
  rw [hVf, hQ, hR]
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · have h3 : √(Fq d (colVec S (B *ᵥ v))) ≤ √Cw * ∑ j, v j ^ 2 := by
      refine (Real.sqrt_le_sqrt hFq).trans_eq ?_
      rw [Real.sqrt_mul hC.le, Real.sqrt_sq hx]
    have h4 : 0 < √Cw * ∑ j, v j ^ 2 := mul_pos (Real.sqrt_pos.2 hC) hx0
    linarith

/-- A measurable choice over a dense sequence: the value lies in the predicate at every parameter at
which the predicate holds on a nonempty open set. -/
private lemma pathStart_choice {Ω Y β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [TopologicalSpace Y] [TopologicalSpace.SeparableSpace Y] [Nonempty Y] (P : Ω → Y → Prop)
    (hP : ∀ y, MeasurableSet {ω | P ω y}) (g : Y → β) :
    ∃ v : Ω → Y, (Measurable fun ω => g (v ω)) ∧
      ∀ ω, (∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, P ω y) → P ω (v ω) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ → Y, DenseRange e := ⟨_, TopologicalSpace.denseRange_denseSeq Y⟩
  have hex : ∀ ω, ∃ i, P ω (e i) ∨ ∀ j, ¬ P ω (e j) := fun ω => by
    by_cases h : ∃ j, P ω (e j)
    · exact h.imp fun _ h => Or.inl h
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hm : Measurable fun ω => Nat.find (hex ω) := by
    refine measurable_find hex fun i => ?_
    have h : {ω | P ω (e i) ∨ ∀ j, ¬ P ω (e j)} =
        {ω | P ω (e i)} ∪ ⋂ j, {ω | P ω (e j)}ᶜ := by
      ext ω
      simp
    rw [h]
    exact (hP _).union (MeasurableSet.iInter fun j => (hP _).compl)
  refine ⟨fun ω => e (Nat.find (hex ω)),
    (measurable_from_nat (f := fun i => g (e i))).comp hm, fun ω ⟨U, hUo, hUne, hU⟩ => ?_⟩
  obtain ⟨i, hi⟩ := he.exists_mem_open hUo hUne
  exact (Nat.find_spec (hex ω)).resolve_right fun h => h i (hU _ hi)

/-- One list: an orthonormal frame of dimension `m` as a measurable function of the parameter, with
the bounds of (43.1) [eq:L43] wherever (20.5) [eq:L6] holds. -/
private lemma pathStart_list {Ω : Type*} [MeasurableSpace Ω] {l : ℕ} [NeZero l] {kk m : ℕ}
    (hmk : m ≤ kk) (st : Ω → RespData l) (S : Matrix (Site l) (Fin kk) ℝ) {cw Cw : ℝ}
    (hC : 0 < Cw) (hm : ∀ r : ℕ, cw * (kk / Real.log (2 + kk)) ≤ r → m ≤ r)
    (h1 : ∀ θ : Fin kk → ℝ, Measurable fun ω => θ ⬝ᵥ (srcGram (st ω) S *ᵥ θ))
    (h2 : ∀ θ : Fin kk → ℝ, Measurable fun ω => Fq (st ω) (colVec S θ))
    (h3 : ∀ θ : Fin kk → ℝ, Measurable fun ω => Rq (st ω) (colVec S θ)) :
    ∃ V : Ω → Matrix (Fin kk) (Fin m) ℝ, Measurable V ∧ (∀ ω, (V ω)ᵀ * V ω = 1) ∧
      ∀ ω, ListOut (st ω) S cw Cw → ∀ f : Fin m → ℝ,
        1 / (2 * Cw) * ∑ j, f j ^ 2 ≤ (V ω *ᵥ f) ⬝ᵥ (srcGram (st ω) S *ᵥ (V ω *ᵥ f)) ∧
          √(Fq (st ω) (colVec S (V ω *ᵥ f))) ≤ 2 * √Cw * Rq (st ω) (colVec S (V ω *ᵥ f)) := by
  classical
  have hne : Nonempty {V : Fin kk → Fin m → ℝ // (Matrix.of V)ᵀ * Matrix.of V = 1} := by
    have h : ((1 : Matrix (Fin kk) (Fin kk) ℝ).submatrix id (Fin.castLE hmk))ᵀ *
        (1 : Matrix (Fin kk) (Fin kk) ℝ).submatrix id (Fin.castLE hmk) = 1 := by
      rw [transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul, submatrix_one _ (Fin.castLE_injective hmk)]
    exact ⟨⟨_, h⟩⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Ω → (Fin kk → ℝ) → ℝ → Prop, ∀ ω θ q, Q ω θ q ↔
      1 / (2 * Cw) * q ≤ θ ⬝ᵥ (srcGram (st ω) S *ᵥ θ) ∧
        √(Fq (st ω) (colVec S θ)) ≤ 2 * √Cw * Rq (st ω) (colVec S θ) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hmul : ∀ {X : Type} [TopologicalSpace X]
      (y : X → Fin kk → Fin m → ℝ) (f : X → Fin m → ℝ), Continuous y → Continuous f →
      Continuous fun p => Matrix.of (y p) *ᵥ f p := fun y f hy hf =>
    Continuous.matrix_mulVec (continuous_matrix fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp hy)) hf
  have hsum : Continuous fun f : Fin m → ℝ => ∑ j, f j ^ 2 :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
  obtain ⟨v, hv, hgood⟩ := pathStart_choice
    (fun ω (y : {V : Fin kk → Fin m → ℝ // (Matrix.of V)ᵀ * Matrix.of V = 1}) =>
      ∀ f : Fin m → ℝ, Q ω (Matrix.of y.val *ᵥ f) (∑ j, f j ^ 2))
    (fun y => by
      obtain ⟨e, he⟩ : ∃ e : ℕ → Fin m → ℝ, DenseRange e :=
        ⟨_, TopologicalSpace.denseRange_denseSeq _⟩
      have heq : {ω | ∀ f : Fin m → ℝ, Q ω (Matrix.of y.val *ᵥ f) (∑ j, f j ^ 2)} =
          ⋂ i, {ω | Q ω (Matrix.of y.val *ᵥ e i) (∑ j, e i j ^ 2)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine ⟨fun h i => h (e i), fun h f => ?_⟩
        have hc := pathStart_cont (st ω) S
        have hA : Continuous fun f : Fin m → ℝ => Matrix.of y.val *ᵥ f :=
          hmul (fun _ => y.val) id continuous_const continuous_id
        have hcl : IsClosed {f : Fin m → ℝ | Q ω (Matrix.of y.val *ᵥ f) (∑ j, f j ^ 2)} := by
          simp only [hQ, Set.ofPred_and]
          exact (isClosed_le (continuous_const.mul hsum) (hc.1.comp hA)).inter
            (isClosed_le (hc.2.1.comp hA).sqrt (continuous_const.mul (hc.2.2.comp hA)))
        have h4 := hcl.closure_subset_iff.2 (Set.range_subset_iff.2 h)
        rw [he.closure_range] at h4
        exact h4 (Set.mem_univ f)
      rw [heq]
      refine MeasurableSet.iInter fun i => ?_
      simp only [hQ, Set.ofPred_and]
      exact (measurableSet_le measurable_const (h1 _)).inter
        (measurableSet_le (h2 _).sqrt ((h3 _).const_mul _)))
    (fun y => (Matrix.of y.val : Matrix (Fin kk) (Fin m) ℝ))
  refine ⟨fun ω => Matrix.of (v ω).val, hv, fun ω => (v ω).property, fun ω hout f => ?_⟩
  refine (hQ _ _ _).1 (hgood ω ?_ f)
  obtain ⟨V₀, hV₀, hstrict⟩ := pathStart_good hC hm hout
  have hc := pathStart_cont (st ω) S
  have hK : IsCompact {f : Fin m → ℝ | ∑ j, f j ^ 2 = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hsum continuous_const)
      (Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 1) fun f hf => ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h4 : f j ^ 2 ≤ 1 := hf ▸ Finset.single_le_sum (f := fun j => f j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact (sq_le_one_iff_abs_le_one _).1 h4
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : {V : Fin kk → Fin m → ℝ // (Matrix.of V)ᵀ * Matrix.of V = 1},
      Matrix.of y₀.val = V₀ := ⟨⟨fun i j => V₀ i j, hV₀⟩, rfl⟩
  have hev : ∀ᶠ y : {V : Fin kk → Fin m → ℝ // (Matrix.of V)ᵀ * Matrix.of V = 1} in
      nhds y₀, ∀ f ∈ {f : Fin m → ℝ | ∑ j, f j ^ 2 = 1},
        1 / (2 * Cw) < (Matrix.of y.val *ᵥ f) ⬝ᵥ (srcGram (st ω) S *ᵥ (Matrix.of y.val *ᵥ f)) ∧
          √(Fq (st ω) (colVec S (Matrix.of y.val *ᵥ f))) <
            2 * √Cw * Rq (st ω) (colVec S (Matrix.of y.val *ᵥ f)) := by
    refine hK.eventually_forall_of_forall_eventually fun f hf => ?_
    have hA := hmul (fun p : {V : Fin kk → Fin m → ℝ // (Matrix.of V)ᵀ * Matrix.of V = 1} ×
      (Fin m → ℝ) => p.fst.val) (fun p => p.snd) (continuous_subtypeVal.comp continuous_fst)
      continuous_snd
    refine IsOpen.mem_nhds ((isOpen_lt continuous_const (hc.1.comp hA)).inter
      (isOpen_lt (hc.2.1.comp hA).sqrt (continuous_const.mul (hc.2.2.comp hA)))) ?_
    have h4 := hstrict f hf
    rw [← hy₀] at h4
    exact h4
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 hev
  refine ⟨U, hUo, ⟨y₀, hyU⟩, fun y hy f => (hQ _ _ _).2 ?_⟩
  by_cases h0 : ∑ j, f j ^ 2 = 0
  · have hf : f = 0 := funext fun j => (pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (f j)).1 h0 j (Finset.mem_univ j))
    rw [h0, hf, mulVec_zero, mulVec_zero, dotProduct_zero, mul_zero]
    have h4 := (pathStart_smul (st ω) S 0 le_rfl).2
    rw [zero_smul, zero_pow two_ne_zero, zero_mul, zero_mul] at h4
    rw [h4.1, h4.2, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hpos : 0 < ∑ j, f j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    obtain ⟨t, ht⟩ : ∃ t, t = √(∑ j, f j ^ 2) := ⟨_, rfl⟩
    have ht0 : 0 < t := ht ▸ Real.sqrt_pos.2 hpos
    have ht2 : ∑ j, f j ^ 2 = t ^ 2 := by rw [ht, Real.sq_sqrt hpos.le]
    obtain ⟨g, hg⟩ : ∃ g : Fin m → ℝ, g = t⁻¹ • f := ⟨_, rfl⟩
    have hfg : f = t • g := by rw [hg, smul_inv_smul₀ ht0.ne']
    have hg1 : ∑ j, g j ^ 2 = 1 := by
      simp only [hg, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ht2]
      rw [← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
    obtain ⟨e1, e2, e3⟩ := pathStart_smul (st ω) S (Matrix.of y.val *ᵥ g) ht0.le
    have h4 := hU y hy g hg1
    rw [ht2, hfg, mulVec_smul, e1, e2, e3]
    refine ⟨?_, ?_⟩
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h4.1.le (sq_nonneg t)
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h4.2.le (sq_nonneg t)

/-- On the event the operator of the stage `0` is the reference operator with the static mask,
(33.1) [eq:L11]: the tiles without a charge have no residual. -/
theorem op_zero {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar}
    {c : SelConst} (hD : D.SelOk H c) (K : StageConst) (dm : ℕ → ℕ)
    (V : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Fin s.1) (Fin (dm s.1)) ℝ) :
    ∀ ω ∈ D.A, (D.path H dm V).op K H 0 ω = D.base H ω := by
  classical
  intro ω hω
  obtain ⟨A, hA⟩ : ∃ A : Tl D.W.k → Tl D.W.q, ∀ b B, InSuper D.W.k D.W.q B b ↔ A b = B := by
    choose A hA using fun b => (hD.sel.charge.super b).exists
    exact ⟨A, fun b B => ⟨fun h => (hD.sel.charge.super b).unique (hA b) h,
      fun h => h ▸ hA b⟩⟩
  have hR : (D.path H dm V).R 0 ω = fun a =>
      D.blk H ω a + diagonal fun x => ((D.dg H ω a x : ℝ) : ℂ) := by
    funext a
    unfold AsmPath.R
    simp only [ite_true, PathSel.path]
  have hS : (D.path H dm V).left K H ω 0 = Finset.univ.filter fun a => 0 < D.ch ω a := by
    unfold AsmPath.left
    rw [ite_eq_left (Nat.zero_le _), Nat.zero_sub]
    unfold AsmPath.out
    exact Finset.filter_congr fun a _ => by simp only [PathSel.path]
  have hblk : ∑ a, D.blk H ω a =
      ∑ j, ∑ b ∈ Finset.univ \ D.msk H ω, liftMat D.W.a₀ (D.W.Bl ω j b) := by
    rw [Finset.sum_comm, ← Finset.sum_fiberwise (Finset.univ \ D.msk H ω)
      (fun b => tileIdx D.W.q (A b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold PathSel.blk
    rw [ite_eq_left hω]
    refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hA]
    exact and_congr_right fun _ => Equiv.eq_symm_apply _
  have hdg : ∑ a, (diagonal fun x => ((D.dg H ω a x : ℝ) : ℂ)) =
      diagonal fun x => ((D.W.dPhys ω (D.msk H ω) x : ℝ) : ℂ) := by
    ext x z
    rw [Matrix.sum_apply]
    by_cases h : x = z
    · subst h
      simp only [diagonal_apply_eq, ← Complex.ofReal_sum]
      refine congrArg _ ?_
      obtain ⟨b, hb, huniq⟩ := (hybrid_tiles hD.geom hD.sel.charge.super).1 x
      have hmem : ∀ a, x ∈ D.reg a ↔ tileIdx D.W.q (A b) = a := fun a => by
        rw [pathStart_reg, ← Equiv.eq_symm_apply, ← hA]
        exact ⟨fun ⟨b', hb', hx⟩ => huniq b' hx ▸ hb', fun h => ⟨b, h, hb⟩⟩
      unfold PathSel.dg
      simp only [hω, true_and, hmem, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [diagonal_apply_ne _ h, Finset.sum_const_zero]
  unfold AsmPath.op
  rw [show min 0 1 = 0 from rfl, hR, hS]
  unfold tileOp PathSel.base
  rw [(hybrid_reference D.W (D.X₀ H) ω (D.msk H ω)).1]
  refine congrArg (Anderson2D.hopping l - ·) ?_
  rw [Finset.sum_filter_of_ne, Finset.sum_add_distrib, hblk, hdg]
  intro a _ h
  by_contra ha
  obtain ⟨h1, h2⟩ := pathStart_zero D hD hω ha
  refine h ?_
  rw [h1, zero_add]
  simp only [h2, Complex.ofReal_zero, diagonal_zero]

/-- The quadratic and the quartic forms of a list at `s_w` are functions of the past of `s_w`, §33.6
[sub:hybrid-6]. -/
theorem forms_meas {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar}
    {c : SelConst} (hD : D.SelOk H c) (s : ListIx l) (f : Fin s.1 → ℝ) :
    (Measurable[gridPast (D.nd 0)] fun ω => f ⬝ᵥ (srcGram (D.st H ω) s.2 *ᵥ f)) ∧
      (Measurable[gridPast (D.nd 0)] fun ω => Fq (D.st H ω) (colVec s.2 f)) ∧
      Measurable[gridPast (D.nd 0)] fun ω => Rq (D.st H ω) (colVec s.2 f) := by
  have hm : ∀ M, MeasurableSet[gridPast (D.nd 0)] {ω | D.msk H ω = M} :=
    mask_measurable D.W (schedLevels H.u D.τ) hD.sel.meas.2.2.2.2.2
  obtain ⟨hb, hr⟩ := mask_base hD.sel (D.msk H) hm
  have hbase : Measurable[gridPast (D.nd 0)] (D.base H) := hb
  have hsym : ∀ ω, RealSym (D.base H ω) := fun ω => hr ω (D.msk H ω)
  rcases lt_or_ge 0 H.u with hu | hu
  · obtain ⟨-, h1, h2, h3, h4⟩ := stateDat_node D.g hu (4 - H.d) (n₀ := D.n₀) (k₀ := D.nd 0)
      (k := D.nd 0) hD.node.1.le le_rfl hbase hsym
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (D.nd 0)
    exact pathStart_forms (d := D.st H) h1 h2
      (fun x z => (measurable_pi_apply z).comp ((measurable_pi_apply x).comp h3))
      (fun x => (measurable_pi_apply x).comp h4) s.2 f
  · have h : ∀ ω, f ⬝ᵥ (srcGram (D.st H ω) s.2 *ᵥ f) = 0 ∧
        Fq (D.st H ω) (colVec s.2 f) = 0 ∧ Rq (D.st H ω) (colVec s.2 f) = 0 := fun ω => by
      obtain ⟨h1, h2⟩ := pathStart_off (hsym ω) (4 - H.d) (one_div_nonpos.2 hu)
        (nodePt D.g H.u D.n₀ (D.nd 0) ω)
      exact pathStart_null (d := D.st H ω) h1 h2 s.2 f
    simp only [(h _).1, (h _).2.1, (h _).2.2]
    exact ⟨measurable_const, measurable_const, measurable_const⟩

/-- **The record at `s_w`** from the interval that starts there with the static mask, §33.6
[sub:hybrid-6]: the state, the kernel, the constants of §38 and the lists. The error `e₀` of the
output is half of the one of the record, because the center is known up to `3/u`. -/
theorem start_rec (κ C₀ : ℝ) (hC₀ : 0 < C₀) (cl : LegLow) (k : ℕ) (Ck : ℝ) (w : WarmConst)
    (c : SelConst) (he : 0 < c.e₀) (hcl : cl.κm = 1 / 6 ∧ cl.κp = 46) (hw : w.Ok κ) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar) (K : StageConst) (ι : Type) [Fintype ι]
      (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (cw Cw : ℝ) (dm : ℕ → ℕ)
      (V : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Fin s.1) (Fin (dm s.1)) ℝ),
      u₀ ≤ H.u → D.SelOk H c → D.A.Nonempty →
      D.G 0 = liftCells D.W.a₀ D.W.part →
      (K.c 0 = cl ∧ K.k 0 = k ∧ K.Ck 0 = Ck ∧ K.e 0 = 2 * c.e₀ ∧ K.w = w) →
      C₀ ≤ K.Cb → C₀ / 60 ≤ K.CG →
      (∀ (mk : GridSpace (Site l) n Ωs → Finset (Tl D.W.k)) (L : Leg l n Ωs),
        L.AtMask (D.X₀ H) D.W mk C₀ c.e₀ → L.Low cl ∧ L.High k Ck ∧
          (L.m₀ = D.W.m + (liftShift D.W.h D.W.h' : ℂ) →
            ∀ ω ∈ L.A, WarmState w H.u H.h L.m₀ (L.dat ω 0)) ∧
          ∀ ω ∈ L.A, KernelStart (L.dat ω 0) (C₀ / 60) (60 * Real.log H.u)
              (-(2 * Real.log H.h)) ∧ ∀ i, ListOut (L.dat ω 0) (S i) cw Cw) →
      (D.G 0).Comparable (1 / 6) 46 (ellAt H.u (gridTime D.g (D.nd 0))) ∧
        ∀ ω ∈ D.A, (D.path H dm V).StartRec K H 0 ω ∧ (D.path H dm V).WarmRec K H ω ∧
          ∀ i, ListOut (D.st H ω) (S i) cw Cw := by
  refine ⟨max 2 (6 / c.e₀), le_max_left _ _, ?_⟩
  intro l l' n _ _ Ωs _ D _ H K ι _ kk S cw Cw dm V hu hD hne hG0 ⟨hKc, hKk, hKCk, hKe, hKw⟩
    hCb hCG hprem
  have hu2 : 2 ≤ H.u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ H.u := by linarith
  have hu0 : 0 < H.u := by linarith
  have hlog : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  have herr : c.e₀ + 3 / H.u ≤ 2 * c.e₀ := by
    have h1 := (le_max_right _ _).trans hu
    rw [div_le_iff₀ he] at h1
    have h2 : 3 / H.u ≤ c.e₀ := by
      rw [div_le_iff₀ hu0]
      linarith
    linarith
  obtain ⟨hWu, hWd, hWh⟩ := hD.host
  have htime : gridTime D.g (D.nd 0) = liftTime H.u H.h := by
    have h := hD.node.2.2.2.2
    unfold physTime at h
    unfold liftTime
    linarith
  obtain ⟨L, hL⟩ : ∃ L : Leg l n Ωs, L =
      { E := 4 - H.d, γ := 1 / H.u, gp := ⟨1, 1, 1, 1, 1⟩, g := D.g, x := 1, k₀ := D.nd 0,
        z₀ := D.X₀ H, H0 := D.base H, nT := 1, Ng := 1, p := 1, bi := C₀ * Real.log H.u, bs := 0,
        ei := c.e₀ + 3 / H.u, m₀ := D.W.m + (liftShift D.W.h D.W.h' : ℂ),
        part := liftCells D.W.a₀ D.W.part, Gs := fun _ => liftCells D.W.a₀ D.W.part, cut := ∅,
        lab := id, Hev := Set.univ, A := D.W.A } := ⟨_, rfl⟩
  have hLg : L.γ = 1 / H.u := by rw [hL]
  have hLE : L.E = 4 - H.d := by rw [hL]
  have hLH : L.H0 = D.base H := by rw [hL]
  have hLz : L.z₀ = D.X₀ H := by rw [hL]
  have hLA : L.A = D.W.A := by rw [hL]
  have hLbi : L.bi = C₀ * Real.log H.u := by rw [hL]
  have hLei : L.ei = c.e₀ + 3 / H.u := by rw [hL]
  have hLm : L.m₀ = D.W.m + (liftShift D.W.h D.W.h' : ℂ) := by rw [hL]
  have hLp : L.part = D.G 0 := by rw [hG0, hL]
  have hLt : L.t 0 = gridTime D.g (D.nd 0) := by
    rw [hL]
    simp only [Run.t, Nat.add_zero]
  have hA : ∀ ω ∈ D.A, ω ∈ L.A := fun ω hω => hLA ▸ hD.event.1 hω
  have hat : L.AtMask (D.X₀ H) D.W (D.msk H) C₀ c.e₀ := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨hLA, hne.mono hD.event.1⟩, fun ω _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hLg]
      exact one_div_pos.2 hu0
    · unfold Leg.uSize
      rw [hLg, one_div_one_div, hWu]
    · rw [hLt, hWu, hWh, htime]
    · rw [hLE, hWd]
    · rw [hLz]
    · rw [hLH]
      simp only [PathSel.base]
    · rw [hLp, hG0]
    · rw [hLm, add_sub_cancel_left, sub_self, norm_zero, hWu]
      exact one_div_nonneg.2 hu0.le
    · rw [hLbi, hWu]
    · rw [hLei, hWu]
  obtain ⟨hlow, hhigh, hwarm, hstart⟩ := hprem (D.msk H) L hat
  have hd : ∀ ω, L.dat ω 0 = stateData' (D.base H ω) (4 - H.d) (1 / H.u)
      (D.X₀ H ω, gridTime D.g (D.nd 0)) := fun ω => by
    have h : (L.st ω 0).2 = D.X₀ H ω := by
      simp only [Run.st, frozenSeq, hLz]
    unfold Run.dat
    rw [h, hLt, hLH, hLE, hLg]
  have hst : ∀ ω, D.st H ω = stateData' (D.base H ω) (4 - H.d) (1 / H.u)
      (D.X₀ H ω, gridTime D.g (D.nd 0)) := fun ω => by
    simp only [PathSel.st, nodeSt, nodePt, PathSel.X₀]
  refine ⟨?_, fun ω hω => ?_⟩
  · obtain ⟨ω, hω⟩ := hne
    have h := hlow.part_cmp ω (hA ω hω)
    rw [hLp, hcl.1, hcl.2, hd ω, pathStart_ell _ _ hu0] at h
    exact h
  have hω' := hA ω hω
  have hop := op_zero D hD K dm V ω hω
  have est : nodeSt (D.path H dm V).g H.u (4 - H.d) (D.path H dm V).n₀
      ((D.path H dm V).op K H 0 ω) ((D.path H dm V).nd 0) ω = D.st H ω := by
    rw [hop]
    simp only [PathSel.path, PathSel.st]
  have etime : (D.path H dm V).t H 0 = 60 * Real.log H.u := by
    simp only [AsmPath.t, PathSel.path]
    exact hD.node.2.2.2.2
  have hLd : L.dat ω 0 = D.st H ω := (hd ω).trans (hst ω).symm
  obtain ⟨hker, hlist⟩ := hstart ω hω'
  have hS : StartState cl k Ck (K.Cb * (1 + Real.log H.u)) (2 * c.e₀)
      (D.W.m + (liftShift D.W.h D.W.h' : ℂ)) (D.G 0) (D.base H ω) (4 - H.d) (1 / H.u)
      (gridTime D.g (D.nd 0)) (D.X₀ H ω) := by
    refine ⟨?_, ?_, fun x z => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hlow.root ω hω'
      rw [hLz, hLt, hLH, hLE, hLg] at h
      exact h
    · have h := hlow.gap ω hω'
      rw [hd ω] at h
      exact h
    · have h := hlow.cap ω hω' x z
      rw [hd ω, hLbi] at h
      refine h.trans ?_
      have h1 := mul_le_mul_of_nonneg_right hCb hlog
      nlinarith
    · have h := hlow.center
      rw [hLm] at h
      exact h
    · have h := hlow.emp ω hω'
      rw [hd ω, hLm, hLei] at h
      exact fun x₀ y₀ R hR => (h x₀ y₀ R hR).trans
        (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg _))
    · have h := hlow.part_cmp ω hω'
      rw [hd ω, hLp] at h
      exact h
    · have h := hlow.form ω hω'
      rw [hd ω, hLp] at h
      exact h
    · have h := hlow.moments ω hω'
      rw [hd ω] at h
      exact h
    · have h := hhigh ω hω'
      rw [hd ω, hLp] at h
      exact h
  refine ⟨⟨?_, ?_⟩, ?_, fun i => hLd ▸ hlist i⟩
  · rw [hop]
    simp only [PathSel.path, hKc, hKk, hKCk, hKe, StageConst.b, nodePt]
    exact hS
  · rw [est, etime]
    exact kernelStart_mono hCG (by positivity) (hLd ▸ hker)
  · have h := hwarm hLm ω hω'
    rw [hLm, hLd] at h
    unfold AsmPath.WarmRec
    rw [est, hKw]
    simp only [PathSel.path]
    exact h

/-- **The frames of the lists**, §43.2 [sub:joint-2]: from (20.5) [eq:L6] at `s_w` an orthonormal
frame for every list of a finite family, as a function of the past, with the dimension
`ck/log(2 + k)` for the length `k`. The frame is the first one of a dense sequence that works, so
the constants lose a factor two. -/
theorem frames_exist (cw Cw : ℝ) (hc : 0 < cw) (hC : 0 < Cw) : ∃ cV CL₀ C4₀ : ℝ, 0 < cV ∧ 0 ≤ CL₀ ∧
    ∀ (Ω : Type) (mp : MeasurableSpace Ω) (A : Set Ω) (l : ℕ) [NeZero l] (st : Ω → RespData l)
      (fam : Set (ListIx l)), fam.Finite → (∀ s ∈ fam, 1 ≤ s.1) → MeasurableSet[mp] A →
      (∀ s ∈ fam, ∀ f : Fin s.1 → ℝ,
        (Measurable[mp] fun ω => f ⬝ᵥ (srcGram (st ω) s.2 *ᵥ f)) ∧
        (Measurable[mp] fun ω => Fq (st ω) (colVec s.2 f)) ∧
        Measurable[mp] fun ω => Rq (st ω) (colVec s.2 f)) →
      (∀ ω ∈ A, ∀ s ∈ fam, ListOut (st ω) s.2 cw Cw) →
      ∃ (dm : ℕ → ℕ) (V : ∀ s : ListIx l, Ω → Matrix (Fin s.1) (Fin (dm s.1)) ℝ),
        ((∀ s, Measurable[mp] (V s)) ∧ (∀ ω, ∀ s ∈ fam, (V s ω)ᵀ * V s ω = 1) ∧
          ∀ k : ℕ, 1 ≤ k → dm k ≤ k ∧ cV * (k / Real.log (2 + k)) ≤ dm k) ∧
        ∀ ω ∈ A, ∀ s ∈ fam, ∀ f : Fin (dm s.1) → ℝ,
          Real.exp (-CL₀) * ∑ j, f j ^ 2 ≤ f ⬝ᵥ (srcGram (st ω) (s.2 * V s ω) *ᵥ f) ∧
            √(Fq (st ω) (colVec (s.2 * V s ω) f)) ≤ C4₀ * Rq (st ω) (colVec (s.2 * V s ω) f) := by
  refine ⟨min cw 1, max 0 (Real.log (2 * Cw)), 2 * √Cw, lt_min hc one_pos, le_max_left _ _, ?_⟩
  intro Ω mp A l _ st fam _ _ _ hmeas hout
  classical
  obtain ⟨dm, hdm⟩ : ∃ dm : ℕ → ℕ, ∀ k : ℕ, dm k = ⌈min cw 1 * (k / Real.log (2 + k))⌉₊ :=
    ⟨_, fun _ => rfl⟩
  have hdim : ∀ k : ℕ, dm k ≤ k := fun k => by
    rw [hdm, Nat.ceil_le]
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    have h1 : 1 ≤ Real.log (2 + k) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast h
      linarith [Real.exp_one_lt_d9]
    calc min cw 1 * (k / Real.log (2 + k)) ≤ 1 * (k : ℝ) :=
          mul_le_mul (min_le_right _ _) (div_le_self (Nat.cast_nonneg _) h1)
            (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h1)) zero_le_one
      _ = k := one_mul _
  have key : ∀ s : ListIx l, ∃ V : Ω → Matrix (Fin s.1) (Fin (dm s.1)) ℝ,
      Measurable[mp] V ∧ (∀ ω, (V ω)ᵀ * V ω = 1) ∧
      (s ∈ fam → ∀ ω ∈ A, ∀ f : Fin (dm s.1) → ℝ,
        1 / (2 * Cw) * ∑ j, f j ^ 2 ≤ (V ω *ᵥ f) ⬝ᵥ (srcGram (st ω) s.2 *ᵥ (V ω *ᵥ f)) ∧
          √(Fq (st ω) (colVec s.2 (V ω *ᵥ f))) ≤
            2 * √Cw * Rq (st ω) (colVec s.2 (V ω *ᵥ f))) := fun s => by
    by_cases hs : s ∈ fam
    · have hlog : 0 ≤ Real.log (2 + s.1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s.1])
      have hm : ∀ r : ℕ, cw * (s.1 / Real.log (2 + s.1)) ≤ r → dm s.1 ≤ r := fun r hr => by
        rw [hdm, Nat.ceil_le]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (div_nonneg (Nat.cast_nonneg _) hlog)).trans hr
      obtain ⟨V, h1, h2, h3⟩ := pathStart_list (hdim s.1) st s.2 hC hm
        (fun θ => (hmeas s hs θ).1) (fun θ => (hmeas s hs θ).2.1) (fun θ => (hmeas s hs θ).2.2)
      exact ⟨V, h1, h2, fun _ ω hω => h3 ω (hout ω hω s hs)⟩
    · have h : ((1 : Matrix (Fin s.1) (Fin s.1) ℝ).submatrix id (Fin.castLE (hdim s.1)))ᵀ *
          (1 : Matrix (Fin s.1) (Fin s.1) ℝ).submatrix id (Fin.castLE (hdim s.1)) = 1 := by
        rw [transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
          Matrix.one_mul, submatrix_one _ (Fin.castLE_injective (hdim s.1))]
      exact ⟨fun _ => _, measurable_const, fun _ => h, fun h' => absurd h' hs⟩
  choose V hV using key
  refine ⟨dm, V, ⟨fun s => (hV s).1, fun ω s _ => (hV s).2.1 ω,
    fun k _ => ⟨hdim k, by rw [hdm]; exact Nat.le_ceil _⟩⟩, fun ω hω s hs f => ?_⟩
  obtain ⟨h1, h2⟩ := (hV s).2.2 hs ω hω f
  rw [pathStart_quad, pathStart_col]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun j _ => sq_nonneg _)) h1, h2⟩
  have h2Cw : 0 < 2 * Cw := by linarith
  rw [one_div]
  refine (Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log h2Cw]

/-- **(43.1) [eq:L43] at `s_w`** from the frames: the loss of the first stage is at least `C_*`. -/
theorem lists_zero {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar}
    {c : SelConst} (hD : D.SelOk H c) (hu : 1 ≤ H.u) (K : StageConst) {dm : ℕ → ℕ}
    {V : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Fin s.1) (Fin (dm s.1)) ℝ} {CL₀ C4₀ : ℝ}
    (h0 : 0 ≤ CL₀) (hCL : CL₀ ≤ K.CL) (hC4 : C4₀ ≤ K.C4 0) {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ D.A)
    (h : ∀ s ∈ K.rule.fam H l, ∀ f : Fin (dm s.1) → ℝ,
      Real.exp (-CL₀) * ∑ j, f j ^ 2 ≤ f ⬝ᵥ (srcGram (D.st H ω) (s.2 * V s ω) *ᵥ f) ∧
        √(Fq (D.st H ω) (colVec (s.2 * V s ω) f)) ≤ C4₀ * Rq (D.st H ω) (colVec (s.2 * V s ω) f)) :
    (D.path H dm V).ListRec K H 0 ω := by
  have ht : 0 ≤ physTime D.g H.h (D.nd 0) := by
    rw [hD.node.2.2.2.2]; have := Real.log_nonneg hu; positivity
  intro s hs f
  have e : nodeSt (D.path H dm V).g H.u (4 - H.d) (D.path H dm V).n₀ ((D.path H dm V).op K H 0 ω)
      ((D.path H dm V).nd 0) ω = D.st H ω := by
    rw [op_zero D hD K dm V ω hω]
    simp only [PathSel.path, PathSel.st]
  obtain ⟨t, htd⟩ : ∃ t, t = physTime D.g H.h (D.nd 0) := ⟨_, rfl⟩
  have e2 : physTime (D.path H dm V).g H.h ((D.path H dm V).nd 0) = t := by
    rw [htd]; simp only [PathSel.path]
  rw [← htd] at ht
  obtain ⟨h1, h2⟩ := h s hs.1 f
  rw [e, e2]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_))
    (Finset.sum_nonneg fun j _ => sq_nonneg _)) h1, h2.trans (mul_le_mul_of_nonneg_right hC4 ?_)⟩
  · have hl := Real.log_nonneg hu
    have h3 : 1 ≤ 1 + Real.log H.u + √t + t / √H.u + t * s.1 / H.u := by
      have h4 : 0 ≤ t / √H.u := div_nonneg ht (Real.sqrt_nonneg _)
      have h5 : 0 ≤ t * s.1 / H.u := by
        have := Nat.cast_nonneg (α := ℝ) s.1
        exact div_nonneg (mul_nonneg ht this) (by linarith)
      have := Real.sqrt_nonneg t
      linarith
    have h6 : K.CL * (((0 : ℕ) : ℝ) + 1) = K.CL := by push_cast; ring
    rw [h6]
    calc CL₀ ≤ K.CL := hCL
      _ = K.CL * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (h0.trans hCL)
  · unfold Rq l2sq
    positivity

end AndersonEdge
