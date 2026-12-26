module

public import AndersonEdge.Lists.ListCharge
public import Anderson2D.Source.Drift
public import Anderson2D.PathWarm.TwWarmStmt
public import Anderson2D.Stage.ConjPassiveCol

/-!
# The brackets and drifts of the two charges at one state (§19.1, §19.3, §20.2)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.CommonJump Anderson2D.Stage
open Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The cap `F_cap = k𝔟^{−dExp/40000}` of §20.2 [sub:closure-4]. -/
def listCap (kk : ℕ) (𝔟 : ℝ) : ℝ := kk * 𝔟 ^ (-(dExp / 40000))

/-- The bracket rate of `F` in §19.3 [inw:13.3]: the squared derivatives along the noise
`−C[ξ_j]U`. -/
def listBrF (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) : ℝ :=
  ∑ j, (d.m * ∑ x, d.mass x * (2 * srcPhi d S x * (2 * srcRowRe d (srcU d S) (srcN d S j) x))) ^ 2

/-- The bracket rate of `H` in §19.3 [inw:13.3], with the noise `−Im(Uᵗ[ξ_j]U)` of the Gram. -/
def listBrH (d : RespData l) (q : Src l kk) : ℝ :=
  ∑ j, (∑ i, ∑ i', 2 * (srcGram d q.1 - q.2) i i' *
    (-(((srcU d q.1)ᵀ * diagonal (d.ξ j) * srcU d q.1) i i').im)) ^ 2

/-- The hypotheses of §19.1 [inw:13.1] at one state: a positive solution with `1/2 ≤ y ≤ 2`,
`‖(1 − Q)⁻¹‖ ≤ C₁`, `J/K + ‖𝒱‖² ≤ 𝔟^{−dExp/13}`, and either `J ≤ 𝔟^{.0033}` (the first piece) or
(19.1) [eq:G10] with the coefficient `𝔟^{−dExp/10000}` of (17.8) [eq:W8]. -/
def ListState (d : RespData l) (C₁ 𝔟 : ℝ) : Prop :=
  SrcRoot d ∧ (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧ IsUnit (1 - analyticQ d.G d.β).det ∧
    OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ ∧
    d.J 0 / d.m + opNorm d.Vc ^ 2 ≤ 𝔟 ^ (-(dExp / 13)) ∧
    (d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∨ ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      C₁ * fieldNorm 1 d.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d.mass f)

/-- The conditions between the cuts of §19.2 [inw:13.2] for `S` and the projection `P`: `SP = S`,
the Gram within `δ` of the identity on the range of `P`, and `Re(U*[p]U) ≤ 1` there. -/
def ListClip (d : RespData l) (δ : ℝ) (q : Src l kk) : Prop :=
  IsOrthProj q.2 ∧ q.1 * q.2 = q.1 ∧
    (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤ δ * ∑ j, (q.2 *ᵥ v) j ^ 2) ∧
    ∀ v : Fin kk → ℝ, v ⬝ᵥ (listPhi d q.1 *ᵥ v) ≤ ∑ j, (q.2 *ᵥ v) j ^ 2

/-! ### Weights and rows -/

/-- The weight `w_x = βy_x²` is positive. -/
private theorem listDrift_w_pos {d : RespData l} (hd : SrcRoot d) (x : Site l) : 0 < jumpW d x :=
  mul_pos hd.2.1 (pow_pos (hd.2.2.1 x) 2)

/-- `c_x = w_x/K`. -/
private theorem listDrift_mass (d : RespData l) (x : Site l) : d.mass x = jumpW d x / d.m := by
  rw [RespData.mass, RespData.h, jumpW]; ring

/-- `c_x ≥ 0`. -/
private theorem listDrift_mass_nonneg {d : RespData l} (hd : SrcRoot d) (x : Site l) :
    0 ≤ d.mass x := by
  rw [listDrift_mass]; exact div_nonneg (listDrift_w_pos hd x).le hd.1.le

/-- `‖U_x‖² = w_xφ_x`. -/
private theorem listDrift_row {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ)
    (x : Site l) : ∑ i, ‖srcU d S x i‖ ^ 2 = jumpW d x * srcPhi d S x := by
  rw [srcPhi, mul_div_cancel₀ _ (listDrift_w_pos hd x).ne']

/-- `φ ≥ 0`. -/
private theorem listDrift_phi_nonneg {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) (x : Site l) : 0 ≤ srcPhi d S x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (listDrift_w_pos hd x).le

/-- `F = Σ_x w_xφ_x²`. -/
private theorem listDrift_F {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    listF d S = ∑ x, jumpW d x * srcPhi d S x ^ 2 := by
  have hm := hd.1.ne'
  rw [listF, srcI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [listDrift_mass]
  field_simp

/-- `F ≥ 0`. -/
private theorem listDrift_F_nonneg {d : RespData l} (hd : SrcRoot d)
    (S : Matrix (Site l) (Fin kk) ℝ) : 0 ≤ listF d S := by
  rw [listDrift_F hd]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (listDrift_w_pos hd x).le (sq_nonneg _)

/-- `C` is symmetric, from `C⁻¹ = L − i`. -/
private theorem listDrift_symm {d : RespData l} (hd : SrcRoot d) (a b : Site l) :
    d.C a b = d.C b a := by
  obtain ⟨-, -, -, -, hL, hC⟩ := hd
  set A : Matrix (Site l) (Site l) ℂ :=
    (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) with hA
  have hdet : IsUnit d.C.det := by
    by_contra h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp [hA] at this
  have hAT : Aᵀ = A := by
    rw [hA, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hsym : d.Cᵀ = d.C := by
    rw [← Matrix.nonsing_inv_nonsing_inv d.C hdet, Matrix.transpose_nonsing_inv, hC, hAT]
  exact (congrFun (congrFun hsym a) b).symm

/-- `K⟨p, Pp⟩_c = Σ_xΣ_z|C_xz|²p_xp_z`. -/
private theorem listDrift_W {d : RespData l} (hd : SrcRoot d) (p : Site l → ℝ) :
    d.m * ∑ x, d.mass x * p x * (pKer d *ᵥ p) x = ∑ x, ∑ z, ‖d.C x z‖ ^ 2 * p x * p z := by
  have hm := hd.1.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hx := (listDrift_w_pos hd x).ne'
  have hz := (listDrift_w_pos hd z).ne'
  rw [pKer, of_apply, RespData.P, RespData.D, listDrift_mass, listDrift_mass]
  field_simp

/-! ### The projection -/

/-- `|Pv|² = ⟨v, Pv⟩` for an orthogonal projection. -/
private theorem listDrift_proj_dot {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : v ⬝ᵥ (P *ᵥ v) = ∑ j, (P *ᵥ v) j ^ 2 := by
  have e : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
  rw [← e]
  simp only [dotProduct, sq]

/-- `|Pv|² ≤ |v|²` for an orthogonal projection. -/
private theorem listDrift_proj_le {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h1 : (∑ j, v j * (P *ᵥ v) j) ^ 2 ≤ (∑ j, v j ^ 2) * ∑ j, (P *ᵥ v) j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ j, v j * (P *ᵥ v) j = ∑ j, (P *ᵥ v) j ^ 2 := listDrift_proj_dot hP v
  rw [h2] at h1
  have h3 : 0 ≤ ∑ j, (P *ᵥ v) j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h3.eq_or_lt with h0 | h0
  · rw [← h0]; exact h4
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0

/-- Between the cuts with `δ ≤ 1`: `‖√φU‖² ≤ 2`, `Σ_xc_xφ_x ≤ 2k/K` and `𝒜 ≤ 2`. -/
private theorem listDrift_clip {d : RespData l} (hd : SrcRoot d) {δ : ℝ} (hδ : δ ≤ 1)
    {q : Src l kk} (hq : ListClip d δ q) :
    (∀ v : Fin kk → ℂ, ∑ x, srcPhi d q.1 x * ‖(srcU d q.1 *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ j, ‖v j‖ ^ 2) ∧
      ∑ x, d.mass x * srcPhi d q.1 x ≤ 2 * kk / d.m ∧
      ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d q.1 *ᵥ v) ≤ 2 * ∑ j, v j ^ 2 := by
  obtain ⟨hP, hS, hA, hΦ⟩ := hq
  have hA1 : ∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤ ∑ j, (q.2 *ᵥ v) j ^ 2 :=
    fun v => (hA v).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hδ)
  obtain ⟨-, h2, h3⟩ := listCharge_clip hd q.1 hP hS hA1 hΦ
  refine ⟨h2, h3, fun v => ?_⟩
  have h4 := (le_abs_self _).trans (hA1 v)
  have h5 := listDrift_proj_dot hP v
  have h6 := listDrift_proj_le hP v
  rw [sub_mulVec, dotProduct_sub] at h4
  linarith

/-! ### The noise -/

/-- The `ℓ²` bound of a matrix passes to its transpose. -/
private theorem listDrift_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ v : κ → ℂ, ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ t * ∑ i, ‖v i‖ ^ 2)
    (b : ι → ℂ) : ∑ i, ‖∑ x, b x * M x i‖ ^ 2 ≤ t * ∑ x, ‖b x‖ ^ 2 := by
  set a : κ → ℂ := fun i => star (∑ x, b x * M x i) with ha
  have hna : ∀ i, ‖∑ x, b x * M x i‖ = ‖a i‖ := fun i => by rw [ha]; exact (norm_star _).symm
  simp only [hna]
  set N := ∑ i, ‖a i‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ x, ‖b x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (N : ℂ) = ∑ x, b x * (M *ᵥ a) x := by
    have e1 : ∀ i, ((‖a i‖ ^ 2 : ℝ) : ℂ) = ∑ x, b x * M x i * a i := fun i => by
      rw [← Finset.sum_mul]
      have : ∑ x, b x * M x i = star (a i) := by rw [ha]; exact (star_star _).symm
      rw [this, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hN]
    push_cast at e1 ⊢
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : N ≤ ∑ x, ‖b x‖ * ‖(M *ᵥ a) x‖ := by
    have : N = ‖(N : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hN0]
    rw [this, e]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  have h2 : N * N ≤ (t * ∑ x, ‖b x‖ ^ 2) * N := by
    calc N * N = N ^ 2 := by ring
      _ ≤ (∑ x, ‖b x‖ * ‖(M *ᵥ a) x‖) ^ 2 := pow_le_pow_left₀ hN0 h1 2
      _ ≤ (∑ x, ‖b x‖ ^ 2) * ∑ x, ‖(M *ᵥ a) x‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ x, ‖b x‖ ^ 2) * (t * N) := mul_le_mul_of_nonneg_left (h a) hB0
      _ = _ := by ring
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ht hB0
  · exact le_of_mul_le_mul_right h2 h0

/-- `ξ(j)_z = T_zj/√w_z` with `T = (1 − Q)⁻¹`. -/
private theorem listDrift_xi_eq {d : RespData l} (hd : SrcRoot d)
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (j z : Site l) :
    d.ξ j z = ((Real.sqrt (jumpW d z) : ℝ) : ℂ)⁻¹ * (1 - analyticQ d.G d.β)⁻¹ z j := by
  have hw := listDrift_w_pos hd
  obtain ⟨hm, hβ, hy, -, -, -⟩ := hd
  set T := (1 - analyticQ d.G d.β)⁻¹ with hT
  have hy0 : ∀ x, (d.y x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hy x).ne'
  have hmc : ∀ x, d.m * d.mass x = jumpW d x := fun x => by
    rw [listDrift_mass]; field_simp
  have hsw : ∀ x, Real.sqrt (jumpW d x) = Real.sqrt d.β * d.y x := fun x => by
    rw [jumpW, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy x).le]
  have hsβ : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
  set Y : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ) with hY
  set Yi : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ)⁻¹ with hYi
  have hYY : Y * Yi = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun a => mul_inv_cancel₀ (hy0 a))
  have hYY' : Yi * Y = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun a => inv_mul_cancel₀ (hy0 a))
  have hQ : 1 - d.Qd = Yi * (1 - analyticQ d.G d.β) * Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hYY']
    refine congrArg (fun M => (1 : Matrix (Site l) (Site l) ℂ) - M) ?_
    ext a b
    rw [hY, hYi, mul_diagonal, diagonal_mul]
    simp only [RespData.Qd, analyticQ, of_apply]
    push_cast
    ring
  have hr : (1 - d.Qd) * (Yi * T * Y) = 1 := by
    calc (1 - d.Qd) * (Yi * T * Y) =
        Yi * ((1 - analyticQ d.G d.β) * (Y * Yi) * T) * Y := by
          rw [hQ]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYY, Matrix.mul_one, hT, mul_nonsing_inv _ hu, Matrix.mul_one, hYY']
  have hS : d.S = Yi * T * Y := Matrix.inv_eq_right_inv hr
  have hξ : d.ξ j z = d.S z j * ((Real.sqrt (jumpW d j) : ℝ) : ℂ)⁻¹ := by
    rw [RespData.ξ, mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [RespData.Zdir, hmc]
    · intro b _ hb
      simp [RespData.Zdir, hb]
    · exact fun h => absurd (Finset.mem_univ j) h
  rw [hξ, hS, hY, hYi, mul_diagonal, diagonal_mul, hsw, hsw]
  push_cast
  have := hy0 j
  have := hy0 z
  field_simp

/-- The covariance bound of the noise: `Σ_j|Σ_z a_zξ(j)_z|² ≤ C₁²Σ_z|a_z|²/w_z`. -/
private theorem listDrift_xi {d : RespData l} (hd : SrcRoot d) {C₁ : ℝ}
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁)
    (a : Site l → ℂ) :
    ∑ j, ‖∑ z, a z * d.ξ j z‖ ^ 2 ≤ C₁ ^ 2 * ∑ z, ‖a z‖ ^ 2 / jumpW d z := by
  have hw := listDrift_w_pos hd
  have h := listDrift_transpose _ (sq_nonneg C₁) hC
    fun z => a z * ((Real.sqrt (jumpW d z) : ℝ) : ℂ)⁻¹
  simp only [listDrift_xi_eq hd hu]
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · simp only [mul_assoc]
  · refine congrArg (C₁ ^ 2 * ·) (Finset.sum_congr rfl fun z _ => ?_)
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (hw z).le, div_eq_mul_inv]

/-! ### The brackets -/

/-- Cauchy–Schwarz for a sum of products of complex numbers. -/
private theorem listDrift_pair {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The complex bilinear form of a real matrix with `|⟨v, Rv⟩| ≤ δ|v|²` on real vectors is at most
`δ|u|²`: the phase of `u` is rotated so that the form is real. -/
private theorem listDrift_rot {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) {δ : ℝ}
    (h : ∀ v : ι → ℝ, |v ⬝ᵥ (R *ᵥ v)| ≤ δ * ∑ j, v j ^ 2) (u : ι → ℂ) :
    ‖∑ i, ∑ i', (R i i' : ℂ) * (u i * u i')‖ ≤ δ * ∑ j, ‖u j‖ ^ 2 := by
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = ∑ i, ∑ i', (R i i' : ℂ) * (u i * u i') := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, μ = Complex.exp (((-(b.arg / 2) : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hμ1 : ‖μ‖ = 1 := by rw [hμ]; exact Complex.norm_exp_ofReal_mul_I _
  have hμ3 : μ * μ * Complex.exp ((b.arg : ℂ) * Complex.I) = 1 := by
    rw [hμ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    exact congrArg Complex.exp (by push_cast; ring)
  have hμ2 : μ * μ * b = (‖b‖ : ℂ) := by
    calc μ * μ * b = μ * μ * ((‖b‖ : ℂ) * Complex.exp ((b.arg : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖b‖ : ℂ) * (μ * μ * Complex.exp ((b.arg : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hμ3, mul_one]
  have h1 : ∑ i, ∑ i', (R i i' : ℂ) * ((μ * u i) * (μ * u i')) = (‖b‖ : ℂ) := by
    rw [← hμ2, hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have h2 : ‖b‖ = (fun i => (μ * u i).re) ⬝ᵥ (R *ᵥ fun i => (μ * u i).re) -
      (fun i => (μ * u i).im) ⬝ᵥ (R *ᵥ fun i => (μ * u i).im) := by
    have h3 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h3
    rw [← h3]
    simp only [Complex.re_sum, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [Complex.re_ofReal_mul, Complex.mul_re]
    ring
  have h4 : ∑ j, ‖u j‖ ^ 2 = (∑ j, (μ * u j).re ^ 2) + ∑ j, (μ * u j).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ‖μ * u j‖ = ‖u j‖ := by rw [norm_mul, hμ1, one_mul]
    rw [← this, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [← hb, h2, h4, mul_add]
  have ha := (le_abs_self _).trans (h fun i => (μ * u i).re)
  have hc := (neg_le_abs _).trans (h fun i => (μ * u i).im)
  linarith

/-- The bracket of `F` against the self-interaction, when `‖√φU‖² ≤ 2`. -/
private theorem listDrift_brF {d : RespData l} (hd : SrcRoot d) {C₁ : ℝ}
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁)
    (S : Matrix (Site l) (Fin kk) ℝ)
    (hΦ : ∀ v : Fin kk → ℂ, ∑ x, srcPhi d S x * ‖(srcU d S *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ j, ‖v j‖ ^ 2) :
    listBrF d S ≤
      32 * C₁ ^ 2 * (d.m * ∑ x, d.mass x * srcPhi d S x * (pKer d *ᵥ srcPhi d S) x) := by
  have hw := listDrift_w_pos hd
  have hm := hd.1
  have hφ0 := listDrift_phi_nonneg hd S
  set U := srcU d S with hU
  set φ := srcPhi d S with hφ
  set M : Fin kk → Site l → ℂ := fun i z => ∑ x, ((φ x : ℝ) : ℂ) * (star (U x i) * d.C x z) with hM
  set a : Site l → ℂ := fun z => ∑ i, M i z * U z i with ha
  have h1 : ∀ j, d.m * ∑ x, d.mass x * (2 * φ x * (2 * srcRowRe d U (srcN d S j) x)) =
      -(4 * (∑ z, a z * d.ξ j z).re) := fun j => by
    have hN : ∀ x i, srcN d S j x i = -∑ z, d.C x z * d.ξ j z * U z i := fun x i => by
      rw [srcN, Matrix.neg_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, hU]
    have e : ∑ x, ((φ x : ℝ) : ℂ) * ∑ i, star (U x i) * srcN d S j x i =
        -∑ z, a z * d.ξ j z := by
      have e1 : ∑ x, ((φ x : ℝ) : ℂ) * ∑ i, star (U x i) * srcN d S j x i =
          -∑ x, ∑ i, ∑ z, ((φ x : ℝ) : ℂ) * (star (U x i) * d.C x z) * U z i * d.ξ j z := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hN, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun z _ => by ring)
      have e2 : ∑ z, a z * d.ξ j z =
          ∑ z, ∑ i, ∑ x, ((φ x : ℝ) : ℂ) * (star (U x i) * d.C x z) * U z i * d.ξ j z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [ha, hM, Finset.sum_mul]
      rw [e1, e2]
      refine congrArg Neg.neg ?_
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
    have e3 := congrArg Complex.re e
    rw [Complex.re_sum, Complex.neg_re] at e3
    simp only [Complex.re_ofReal_mul] at e3
    have e4 : d.m * ∑ x, d.mass x * (2 * φ x * (2 * srcRowRe d U (srcN d S j) x)) =
        4 * ∑ x, φ x * (∑ i, star (U x i) * srcN d S j x i).re := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := (hw x).ne'
      have := hm.ne'
      rw [listDrift_mass, srcRowRe]
      field_simp
      ring
    rw [e4, e3]
    ring
  have h2 : listBrF d S ≤ 16 * ∑ j, ‖∑ z, a z * d.ξ j z‖ ^ 2 := by
    rw [listBrF, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hU, ← hφ, h1 j]
    have h3 := pow_le_pow_left₀ (abs_nonneg _)
      (Complex.abs_re_le_norm (∑ z, a z * d.ξ j z)) 2
    rw [sq_abs] at h3
    nlinarith
  have h4 : ∀ z, ‖a z‖ ^ 2 / jumpW d z ≤ (∑ i, ‖M i z‖ ^ 2) * φ z := fun z => by
    have h5 : ‖a z‖ ^ 2 ≤ (∑ i, ‖M i z‖ ^ 2) * (jumpW d z * φ z) := by
      have := listDrift_pair (fun i => M i z) (fun i => U z i)
      rwa [show ∑ i, ‖U z i‖ ^ 2 = jumpW d z * φ z from listDrift_row hd S z] at this
    rw [div_le_iff₀ (hw z)]
    exact h5.trans_eq (by ring)
  have h6 : ∀ z, ∑ i, ‖M i z‖ ^ 2 ≤ 2 * ∑ x, φ x * ‖d.C x z‖ ^ 2 := fun z => by
    set M' : Matrix (Site l) (Fin kk) ℂ := of fun x i => ((Real.sqrt (φ x) : ℝ) : ℂ) * U x i
      with hM'
    have hb : ∀ v : Fin kk → ℂ, ∑ x, ‖(M' *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ i, ‖v i‖ ^ 2 := fun v => by
      refine (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)).trans (hΦ v)
      have e : (M' *ᵥ v) x = ((Real.sqrt (φ x) : ℝ) : ℂ) * (U *ᵥ v) x := by
        simp only [hM', mulVec, dotProduct, of_apply, Finset.mul_sum, mul_assoc]
      rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hφ0 x)]
    have ht := listDrift_transpose M' (by norm_num : (0 : ℝ) ≤ 2) hb
      fun x => ((Real.sqrt (φ x) : ℝ) : ℂ) * star (d.C x z)
    have e1 : ∀ i, ‖∑ x, (((Real.sqrt (φ x) : ℝ) : ℂ) * star (d.C x z)) * M' x i‖ = ‖M i z‖ := by
      intro i
      rw [← norm_star (M i z), hM, star_sum]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      have hsq : ((Real.sqrt (φ x) : ℝ) : ℂ) * ((Real.sqrt (φ x) : ℝ) : ℂ) = (φ x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hφ0 x)]
      simp only [hM', of_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj]
      rw [← hsq]
      ring
    have e2 : ∀ x, ‖((Real.sqrt (φ x) : ℝ) : ℂ) * star (d.C x z)‖ ^ 2 = φ x * ‖d.C x z‖ ^ 2 := by
      intro x
      rw [norm_mul, norm_star, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hφ0 x)]
    simpa only [e1, e2] using ht
  have h7 : ∑ z, ‖a z‖ ^ 2 / jumpW d z ≤ 2 * ∑ x, ∑ z, ‖d.C x z‖ ^ 2 * φ x * φ z := by
    have h8 : ∑ z, ‖a z‖ ^ 2 / jumpW d z ≤ ∑ z, (2 * ∑ x, φ x * ‖d.C x z‖ ^ 2) * φ z :=
      Finset.sum_le_sum fun z _ => (h4 z).trans (mul_le_mul_of_nonneg_right (h6 z) (hφ0 z))
    refine h8.trans_eq ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h9 := listDrift_xi hd hu hC a
  rw [listDrift_W hd]
  calc listBrF d S ≤ 16 * ∑ j, ‖∑ z, a z * d.ξ j z‖ ^ 2 := h2
    _ ≤ 16 * (C₁ ^ 2 * (2 * ∑ x, ∑ z, ‖d.C x z‖ ^ 2 * φ x * φ z)) := by
        gcongr
        exact h9.trans (mul_le_mul_of_nonneg_left h7 (sq_nonneg _))
    _ = _ := by ring

/-- The bracket of `H` against `F`, between the cuts. -/
private theorem listDrift_brH {d : RespData l} (hd : SrcRoot d) {C₁ : ℝ}
    (hu : IsUnit (1 - analyticQ d.G d.β).det) (hC : OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁)
    {δ : ℝ} (hδ : 0 < δ) {q : Src l kk} (hq : ListClip d δ q) :
    listBrH d q ≤ 4 * C₁ ^ 2 * δ ^ 2 * listF d q.1 := by
  have hw := listDrift_w_pos hd
  obtain ⟨hP, -, hA, -⟩ := hq
  set U := srcU d q.1 with hU
  set R := srcGram d q.1 - q.2 with hR
  have hR1 : ∀ v : Fin kk → ℝ, |v ⬝ᵥ (R *ᵥ v)| ≤ δ * ∑ j, v j ^ 2 := fun v =>
    (hA v).trans (mul_le_mul_of_nonneg_left (listDrift_proj_le hP v) hδ.le)
  set b : Site l → ℂ := fun z => ∑ i, ∑ i', (R i i' : ℂ) * (U z i * U z i') with hb
  have h1 : ∀ j, ∑ i, ∑ i', 2 * R i i' * (-((Uᵀ * diagonal (d.ξ j) * U) i i').im) =
      -(2 * (∑ z, b z * d.ξ j z).im) := fun j => by
    have e : ∑ i, ∑ i', (R i i' : ℂ) * (Uᵀ * diagonal (d.ξ j) * U) i i' =
        ∑ z, b z * d.ξ j z := by
      have e1 : ∀ i i', (R i i' : ℂ) * (Uᵀ * diagonal (d.ξ j) * U) i i' =
          ∑ z, (R i i' : ℂ) * (U z i * U z i') * d.ξ j z := fun i i' => by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.mul_diagonal, transpose_apply]
        ring
      simp only [e1, hb, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    have e3 := congrArg Complex.im e
    simp only [Complex.im_sum, Complex.im_ofReal_mul] at e3
    rw [Complex.im_sum, ← e3, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have h2 : listBrH d q ≤ 4 * ∑ j, ‖∑ z, b z * d.ξ j z‖ ^ 2 := by
    rw [listBrH, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hU, ← hR, h1 j]
    have h3 := pow_le_pow_left₀ (abs_nonneg _)
      (Complex.abs_im_le_norm (∑ z, b z * d.ξ j z)) 2
    rw [sq_abs] at h3
    nlinarith
  have h4 : ∀ z, ‖b z‖ ^ 2 / jumpW d z ≤ δ ^ 2 * (jumpW d z * srcPhi d q.1 z ^ 2) := fun z => by
    have h5 : ‖b z‖ ≤ δ * (jumpW d z * srcPhi d q.1 z) := by
      have := listDrift_rot R hR1 (fun i => U z i)
      rwa [show ∑ i, ‖U z i‖ ^ 2 = jumpW d z * srcPhi d q.1 z from listDrift_row hd q.1 z] at this
    rw [div_le_iff₀ (hw z)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans_eq (by ring)
  have h6 := listDrift_xi hd hu hC b
  have h7 : ∑ z, ‖b z‖ ^ 2 / jumpW d z ≤ δ ^ 2 * listF d q.1 := by
    rw [listDrift_F hd, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => h4 z
  calc listBrH d q ≤ 4 * ∑ j, ‖∑ z, b z * d.ξ j z‖ ^ 2 := h2
    _ ≤ 4 * (C₁ ^ 2 * (δ ^ 2 * listF d q.1)) := by
        gcongr
        exact h6.trans (mul_le_mul_of_nonneg_left h7 (sq_nonneg _))
    _ = _ := by ring

/-- (19.3) [eq:G12] and the bracket of `H`: `𝔮F ≤ CK⟨p, Pp⟩_c` and `𝔮H ≤ Cδ²F` between the cuts. -/
theorem listDrift_brackets (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (d : RespData l) (q : Src l kk) (δ : ℝ), SrcRoot d →
    IsUnit (1 - analyticQ d.G d.β).det → OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ →
    0 < δ → δ ≤ 1 → ListClip d δ q →
    listBrF d q.1 ≤
        C * (d.m * ∑ x, d.mass x * srcPhi d q.1 x * (pKer d *ᵥ srcPhi d q.1) x) ∧
      listBrH d q ≤ C * δ ^ 2 * listF d q.1 := by
  have hC0 : (0 : ℝ) < 32 * C₁ ^ 2 := by
    have : 0 < C₁ := by linarith
    positivity
  refine ⟨32 * C₁ ^ 2, hC0, ?_⟩
  intro l _ kk d q δ hd hu hC hδ0 hδ hq
  refine ⟨listDrift_brF hd hu hC q.1 (listDrift_clip hd hδ hq).1,
    (listDrift_brH hd hu hC hδ0 hq).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    (listDrift_F_nonneg hd _)
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-! ### The rates -/

/-- The drifts in (20.2) [eq:W24]: with `ε = J/K`,
`𝔇F ≤ −F + 2K⟨p, Pp⟩_c + C(√ε + ‖𝒱‖)√(kF) + Ckε` and `𝔇H ≤ C(F + k‖𝒱‖)` between the cuts. -/
theorem listDrift_rates (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (d : RespData l) (q : Src l kk) (δ : ℝ), 1 ≤ kk → SrcRoot d →
    IsUnit (1 - analyticQ d.G d.β).det → OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ →
    0 < δ → δ ≤ 1 → ListClip d δ q →
    let ε := d.J 0 / d.m
    let F := listF d q.1
    d.m * driftI d q.1 ≤ -F +
        2 * (d.m * ∑ x, d.mass x * srcPhi d q.1 x * (pKer d *ᵥ srcPhi d q.1) x) +
        C * (Real.sqrt ε + opNorm d.Vc) * Real.sqrt (kk * F) + C * kk * ε ∧
      driftH d q ≤ C * (F + kk * opNorm d.Vc) := by
  obtain ⟨C, hC0, h⟩ := src_drift C₁ hC₁
  refine ⟨C, hC0, ?_⟩
  intro l _ kk d q δ hk hd hu hC hδ0 hδ hq ε F
  have hm := hd.1
  have h3 := h l kk d q hk hd hu hC hq.1 hq.2.1 (listDrift_clip hd hδ hq).2.2
  dsimp only at h3
  obtain ⟨h1, h2⟩ := h3
  have hF : F = d.m * srcI d q.1 := rfl
  have hroot : d.m * Real.sqrt (kk / d.m * srcI d q.1) = Real.sqrt (kk * F) := by
    have e : (kk : ℝ) * F = d.m ^ 2 * (kk / d.m * srcI d q.1) := by
      rw [hF]; field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
  constructor
  · refine (mul_le_mul_of_nonneg_left h1 hm.le).trans_eq ?_
    have e : d.m * (C * (d.J 0 / d.m) * (kk / d.m)) = C * kk * (d.J 0 / d.m) := by
      field_simp
    rw [← hroot, hF]
    simp only [ε]
    linear_combination e
  · refine h2.trans ?_
    have h4 : C * d.m * srcI d q.1 = C * F := by rw [hF]; ring
    rw [h4, mul_add, ← mul_assoc]
    exact add_le_add le_rfl (min_le_left _ _)

/-! ### The smoothing line -/

/-- The `L²(c)` norm as a square root. -/
private theorem listDrift_norm_two (c f : Site l → ℝ) :
    fieldNorm 2 c f = Real.sqrt (∑ x, c x * f x ^ 2) := by
  rw [fieldNorm, Real.sqrt_eq_rpow]
  exact congrArg (· ^ (1 / 2 : ℝ))
    (Finset.sum_congr rfl fun x _ => by rw [Real.rpow_two, sq_abs])

/-- Cauchy–Schwarz in `L²(c)`. -/
private theorem listDrift_cs {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) (f g : Site l → ℝ) :
    ∑ x, c x * f x * g x ≤
      Real.sqrt (∑ x, c x * f x ^ 2) * Real.sqrt (∑ x, c x * g x ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => Real.sqrt (c x) * f x)
    (fun x => Real.sqrt (c x) * g x)
  have e1 : ∀ x, (Real.sqrt (c x) * f x) * (Real.sqrt (c x) * g x) = c x * f x * g x := fun x => by
    have := Real.mul_self_sqrt (hc x)
    linear_combination (f x * g x) * this
  have e2 : ∀ (k : Site l → ℝ) x, (Real.sqrt (c x) * k x) ^ 2 = c x * k x ^ 2 := fun k x => by
    rw [mul_pow, Real.sq_sqrt (hc x)]
  simpa only [e1, e2] using h

/-- `‖Pp‖²_{2,c} ≤ J‖p‖²_{1,c}` for `p ≥ 0`. -/
private theorem listDrift_P2 {d : RespData l} (hd : SrcRoot d) {p : Site l → ℝ}
    (hp : ∀ x, 0 ≤ p x) :
    ∑ z, d.mass z * ((pKer d *ᵥ p) z) ^ 2 ≤ d.J 0 * (∑ x, d.mass x * p x) ^ 2 := by
  have hc := listDrift_mass_nonneg hd
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hd.1.le (hc a)) (hc b))
  have hDs : ∀ a b, d.D a b = d.D b a := fun a b => by
    rw [RespData.D, RespData.D, listDrift_symm hd a b]
    ring
  have hJ : ∀ b, ∑ z, d.mass z * d.D b z ^ 2 ≤ d.J 0 := fun b => by
    have h := le_ciSup (f := fun a => ∑ y, d.mass y * d.rho a y ^ (2 * 0) * d.D a y ^ 2)
      (Set.finite_range _).bddAbove b
    refine (le_of_eq ?_).trans h
    exact Finset.sum_congr rfl fun z _ => by rw [mul_zero, pow_zero, mul_one]
  set N := ∑ x, d.mass x * p x with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (hp x)
  have h1 : ∀ z, ((pKer d *ᵥ p) z) ^ 2 ≤ N * ∑ b, d.mass b * p b * d.D z b ^ 2 := fun z => by
    have e : (pKer d *ᵥ p) z = ∑ b, d.mass b * p b * d.D z b := by
      rw [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => by rw [pKer, of_apply, RespData.P]; ring
    rw [e, hN]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun b _ => mul_nonneg (hc b) (hp b))
      (fun b _ => mul_nonneg (mul_nonneg (hc b) (hp b)) (sq_nonneg _)) fun b _ => ?_
    exact le_of_eq (by ring)
  calc ∑ z, d.mass z * ((pKer d *ᵥ p) z) ^ 2
      ≤ ∑ z, d.mass z * (N * ∑ b, d.mass b * p b * d.D z b ^ 2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h1 z) (hc z)
    _ = N * ∑ b, d.mass b * p b * ∑ z, d.mass z * d.D b z ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
        rw [hDs z b]
        ring
    _ ≤ N * ∑ b, d.mass b * p b * d.J 0 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hN0
        exact mul_le_mul_of_nonneg_left (hJ b) (mul_nonneg (hc b) (hp b))
    _ = d.J 0 * N ^ 2 := by rw [← Finset.sum_mul, ← hN]; ring

/-- The self-interaction of the charge under either line of `ListState` (§20.2 [sub:closure-4]):
`K⟨p, Pp⟩_c ≤ 2(C₁ + 𝔟^{.00165})k√(F/K) + 𝔟^{−dExp/10000}F`. On the first piece this uses
`‖Pp‖_{2,c} ≤ √J‖p‖_{1,c}`. -/
theorem listDrift_smooth {d : RespData l} {C₁ 𝔟 : ℝ} (hC₁ : 1 ≤ C₁) (h𝔟 : 1 ≤ 𝔟)
    (hd : ListState d C₁ 𝔟) {q : Src l kk} {δ : ℝ} (hδ : δ ≤ 1) (hq : ListClip d δ q) :
    d.m * ∑ x, d.mass x * srcPhi d q.1 x * (pKer d *ᵥ srcPhi d q.1) x ≤
      2 * (C₁ + 𝔟 ^ (0.00165 : ℝ)) * kk * Real.sqrt (listF d q.1 / d.m) +
        𝔟 ^ (-(dExp / 10000)) * listF d q.1 := by
  obtain ⟨hroot, -, -, -, -, hline⟩ := hd
  have hm := hroot.1
  obtain ⟨-, hmφ, -⟩ := listDrift_clip hroot hδ hq
  have hφ0 := listDrift_phi_nonneg hroot q.1
  have hc := listDrift_mass_nonneg hroot
  have hF0 := listDrift_F_nonneg hroot q.1
  have hF : listF d q.1 = d.m * ∑ x, d.mass x * srcPhi d q.1 x ^ 2 := rfl
  set φ := srcPhi d q.1 with hφ
  set I := ∑ x, d.mass x * φ x ^ 2 with hI
  set N1 := ∑ x, d.mass x * φ x with hN1
  have hI0 : 0 ≤ I := Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (sq_nonneg _)
  have hN10 : 0 ≤ N1 := Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (hφ0 x)
  have hsq : listF d q.1 / d.m = I := by rw [hF]; field_simp
  have hmN : d.m * N1 ≤ 2 * kk := by
    rw [le_div_iff₀ hm] at hmφ
    linarith [mul_comm N1 d.m]
  have hn1 : fieldNorm 1 d.mass φ = N1 := by
    rw [fieldNorm, div_one, Real.rpow_one]
    exact Finset.sum_congr rfl fun x _ => by rw [Real.rpow_one, abs_of_nonneg (hφ0 x)]
  have hn2 : fieldNorm 2 d.mass φ = Real.sqrt I := listDrift_norm_two _ _
  have hCS : ∑ x, d.mass x * φ x * (pKer d *ᵥ φ) x ≤
      Real.sqrt I * fieldNorm 2 d.mass (pKer d *ᵥ φ) := by
    rw [listDrift_norm_two]
    exact listDrift_cs hc _ _
  have hx0 : 0 ≤ 𝔟 ^ (0.00165 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hlam0 : 0 ≤ 𝔟 ^ (-(dExp / 10000)) := Real.rpow_nonneg (by linarith) _
  have hsI := Real.sqrt_nonneg I
  have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  rw [hsq]
  have key : ∀ B : ℝ, 0 ≤ B → fieldNorm 2 d.mass (pKer d *ᵥ φ) ≤ B →
      d.m * ∑ x, d.mass x * φ x * (pKer d *ᵥ φ) x ≤ d.m * (Real.sqrt I * B) := fun B _ hB =>
    mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_left hB hsI)) hm.le
  rcases hline with hJ | hP
  · have h1 : fieldNorm 2 d.mass (pKer d *ᵥ φ) ≤ 𝔟 ^ (0.00165 : ℝ) * N1 := by
      rw [listDrift_norm_two]
      have h2 := listDrift_P2 hroot hφ0
      have h3 : d.J 0 ≤ (𝔟 ^ (0.00165 : ℝ)) ^ 2 := by
        refine hJ.trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      refine (Real.sqrt_le_sqrt
        (h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)))).trans_eq ?_
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hx0 hN10)]
    refine (key _ (mul_nonneg hx0 hN10) h1).trans ?_
    have h4 : d.m * (Real.sqrt I * (𝔟 ^ (0.00165 : ℝ) * N1)) ≤
        𝔟 ^ (0.00165 : ℝ) * Real.sqrt I * (2 * kk) := by
      have := mul_le_mul_of_nonneg_left hmN (mul_nonneg hx0 hsI)
      linarith
    have h5 : 0 ≤ C₁ * kk * Real.sqrt I :=
      mul_nonneg (mul_nonneg (by linarith) hk0) hsI
    have h6 := mul_nonneg hlam0 hF0
    linarith
  · have h1 := hP φ
    rw [hn1, hn2] at h1
    have h0 : 0 ≤ C₁ * N1 + 𝔟 ^ (-(dExp / 10000)) * Real.sqrt I :=
      add_nonneg (mul_nonneg (by linarith) hN10) (mul_nonneg hlam0 hsI)
    refine (key _ h0 h1).trans ?_
    have h2 : d.m * (Real.sqrt I * (C₁ * N1 + 𝔟 ^ (-(dExp / 10000)) * Real.sqrt I)) =
        C₁ * Real.sqrt I * (d.m * N1) + 𝔟 ^ (-(dExp / 10000)) * listF d q.1 := by
      rw [hF]
      have := Real.mul_self_sqrt hI0
      linear_combination (d.m * 𝔟 ^ (-(dExp / 10000))) * this
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hmN (mul_nonneg (by linarith : (0 : ℝ) ≤ C₁) hsI)
    have h4 : 0 ≤ 𝔟 ^ (0.00165 : ℝ) * kk * Real.sqrt I := mul_nonneg (mul_nonneg hx0 hk0) hsI
    linarith

/-! ### The cap -/

/-- The rates below the cap (§20.2 [sub:closure-4]): for `k ≤ C_Lu𝔟^{−.04}` and `F ≤ F_cap`, the
drift of `F` is at most `−F + 𝔟^{−dExp/20000}F_cap`, its bracket at most `𝔟^{−dExp/20000}F_cap`, the
drift of `H` at most `CF_cap` and its bracket at most `C(log u)^{−8}F_cap`. -/
theorem listDrift_cap (C₁ CL Ab : ℝ) (hC₁ : 1 ≤ C₁) (hCL : 0 < CL) (hAb : 1 ≤ Ab) :
    ∃ C u₀ : ℝ, 0 < C ∧ ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (d : RespData l) (q : Src l kk), 1 ≤ kk →
    (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) → u ≤ d.m → ListState d C₁ 𝔟 →
    ListClip d (Real.log u ^ (-4 : ℤ)) q → listF d q.1 ≤ listCap kk 𝔟 →
    d.m * driftI d q.1 ≤ -listF d q.1 + 𝔟 ^ (-(dExp / 20000)) * listCap kk 𝔟 ∧
      listBrF d q.1 ≤ 𝔟 ^ (-(dExp / 20000)) * listCap kk 𝔟 ∧
      driftH d q ≤ C * listCap kk 𝔟 ∧
      listBrH d q ≤ C * Real.log u ^ (-8 : ℤ) * listCap kk 𝔟 := by
  obtain ⟨Cr, hCr0, hr⟩ := listDrift_rates C₁ hC₁
  obtain ⟨Cb, hCb0, hb⟩ := listDrift_brackets C₁ hC₁
  have hC₁0 : 0 < C₁ := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = dExp / 10000 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; norm_num [dExp]
  obtain ⟨a1, ha1⟩ : ∃ a : ℝ, a = 0.01835 - 5 * lam / 8 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a : ℝ, a = lam / 2 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a : ℝ, a = dExp / 26 - 5 * lam / 8 := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ a : ℝ, a = dExp / 13 - 3 * lam / 4 := ⟨_, rfl⟩
  have h1a : 0 < a1 := by rw [ha1, hlam]; norm_num [dExp]
  have h2a : 0 < a2 := by rw [ha2]; linarith
  have h3a : 0 < a3 := by rw [ha3, hlam]; norm_num [dExp]
  have h4a : 0 < a4 := by rw [ha4, hlam]; norm_num [dExp]
  have hev : ∀ᶠ 𝔟 : ℝ in Filter.atTop, 1 ≤ 𝔟 ∧
      8 * C₁ * Real.sqrt CL * 𝔟 ^ (-a1) + 2 * 𝔟 ^ (-a2) + 2 * Cr * 𝔟 ^ (-a3) +
        Cr * 𝔟 ^ (-a4) ≤ 1 ∧
      Cb * (4 * C₁ * Real.sqrt CL * 𝔟 ^ (-a1) + 𝔟 ^ (-a2)) ≤ 1 := by
    have t1 := tendsto_rpow_neg_atTop h1a
    have t2 := tendsto_rpow_neg_atTop h2a
    have t3 := tendsto_rpow_neg_atTop h3a
    have t4 := tendsto_rpow_neg_atTop h4a
    have s1 := (((t1.const_mul (8 * C₁ * Real.sqrt CL)).add (t2.const_mul 2)).add
      (t3.const_mul (2 * Cr))).add (t4.const_mul Cr)
    have s2 := ((t1.const_mul (4 * C₁ * Real.sqrt CL)).add t2).const_mul Cb
    simp only [mul_zero, add_zero] at s1 s2
    exact (Filter.eventually_ge_atTop 1).and ((s1.eventually (eventually_le_nhds one_pos)).and
      (s2.eventually (eventually_le_nhds one_pos)))
  obtain ⟨𝔟₀, h𝔟₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (2 * Cr) Cb, max (Real.exp 1) (max 𝔟₀ 1 ^ Ab),
    lt_max_of_lt_right hCb0, ?_⟩
  intro u 𝔟 hu h𝔟0 _ hub l _ kk d q hk hkk hm hst hclip hF
  have hue : Real.exp 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hue
  have h𝔟𝔟 : 𝔟₀ ≤ 𝔟 := by
    have h : max 𝔟₀ 1 ^ Ab ≤ 𝔟 ^ Ab := ((le_max_right _ _).trans hu).trans hub
    exact (le_max_left _ _).trans ((Real.rpow_le_rpow_iff
      (zero_le_one.trans (le_max_right _ _)) h𝔟0.le (by linarith)).1 h)
  obtain ⟨h𝔟1, c1, c2⟩ := h𝔟₀ 𝔟 h𝔟𝔟
  have hlog : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hue
  set δ := Real.log u ^ (-4 : ℤ) with hδ
  have hδ0 : 0 < δ := zpow_pos (by linarith) _
  have hδ1 : δ ≤ 1 := zpow_le_one_of_nonpos₀ hlog (by norm_num)
  have hroot : SrcRoot d := hst.1
  have hdm : 0 < d.m := hroot.1
  have hF0 := listDrift_F_nonneg hroot q.1
  have hS := listDrift_smooth hC₁ h𝔟1 hst hδ1 hclip
  have hR := hr l kk d q δ hk hroot hst.2.2.1 hst.2.2.2.1 hδ0 hδ1 hclip
  have hB := hb l kk d q δ hroot hst.2.2.1 hst.2.2.2.1 hδ0 hδ1 hclip
  dsimp only at hR
  obtain ⟨Fc, hFc⟩ : ∃ Fc : ℝ, Fc = listCap kk 𝔟 := ⟨_, rfl⟩
  rw [← hFc] at hF ⊢
  set F := listF d q.1 with hFd
  set W := d.m * ∑ x, d.mass x * srcPhi d q.1 x * (pKer d *ᵥ srcPhi d q.1) x with hW
  have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  have hFc0 : 0 ≤ Fc := hF0.trans hF
  have hpow : ∀ x y : ℝ, 𝔟 ^ x * 𝔟 ^ y = 𝔟 ^ (x + y) := fun x y => (Real.rpow_add h𝔟0 x y).symm
  have hnn : ∀ x : ℝ, 0 ≤ 𝔟 ^ x := fun x => Real.rpow_nonneg h𝔟0.le x
  have hmono : ∀ x y : ℝ, x ≤ y → 𝔟 ^ x ≤ 𝔟 ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le h𝔟1 h
  have hkFc : (kk : ℝ) = Fc * 𝔟 ^ (lam / 4) := by
    have e : dExp / 40000 = lam / 4 := by rw [hlam]; ring
    rw [hFc, listCap, e, mul_assoc, hpow, neg_add_cancel, Real.rpow_zero, mul_one]
  have hlamB : 𝔟 ^ (-(dExp / 20000)) = 𝔟 ^ (-(lam / 2)) :=
    congrArg (fun t => 𝔟 ^ (-t)) (by rw [hlam]; ring)
  have hlamS : 𝔟 ^ (-(dExp / 10000)) = 𝔟 ^ (-lam) := by rw [hlam]
  rw [hlamS] at hS
  rw [hlamB]
  -- the self-interaction
  have hsFm : Real.sqrt (F / d.m) ≤ Real.sqrt CL * 𝔟 ^ (-(0.02 : ℝ) - lam / 8) := by
    have h1 : F / d.m ≤ Fc / u := div_le_div₀ hFc0 hF hu0 hm
    have h2 : Fc / u ≤ CL * 𝔟 ^ (-(0.04 : ℝ) - lam / 4) := by
      rw [div_le_iff₀ hu0]
      have e : Fc = (kk : ℝ) * 𝔟 ^ (-(lam / 4)) := by
        rw [hkFc, mul_assoc, hpow, add_neg_cancel, Real.rpow_zero, mul_one]
      have h3 := mul_le_mul_of_nonneg_right hkk (hnn (-(lam / 4)))
      rw [← e, mul_assoc (CL * u), hpow, ← sub_eq_add_neg] at h3
      linarith
    have h3 : (𝔟 ^ (-(0.02 : ℝ) - lam / 8)) ^ 2 = 𝔟 ^ (-(0.04 : ℝ) - lam / 4) := by
      rw [sq, hpow]; exact congrArg (fun t => 𝔟 ^ t) (by ring)
    refine (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq ?_
    rw [← h3, Real.sqrt_mul hCL.le, Real.sqrt_sq (hnn _)]
  have hx1 : (1 : ℝ) ≤ 𝔟 ^ (0.00165 : ℝ) := Real.one_le_rpow h𝔟1 (by norm_num)
  have hC₁x : C₁ + 𝔟 ^ (0.00165 : ℝ) ≤ 2 * C₁ * 𝔟 ^ (0.00165 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 (by linarith : (0 : ℝ) ≤ C₁),
      mul_le_mul_of_nonneg_right hC₁ (hnn 0.00165)]
  have hWle : W ≤ 𝔟 ^ (-(lam / 2)) * ((4 * C₁ * Real.sqrt CL * 𝔟 ^ (-a1) + 𝔟 ^ (-a2)) * Fc) := by
    have h1 : 2 * (C₁ + 𝔟 ^ (0.00165 : ℝ)) * kk * Real.sqrt (F / d.m) ≤
        2 * (2 * C₁ * 𝔟 ^ (0.00165 : ℝ)) * kk *
          (Real.sqrt CL * 𝔟 ^ (-(0.02 : ℝ) - lam / 8)) := by
      gcongr
    have h2 : 𝔟 ^ (-lam) * F ≤ 𝔟 ^ (-lam) * Fc := mul_le_mul_of_nonneg_left hF (hnn _)
    refine hS.trans ((add_le_add h1 h2).trans_eq ?_)
    have e1 : 𝔟 ^ (0.00165 : ℝ) * 𝔟 ^ (lam / 4) * 𝔟 ^ (-(0.02 : ℝ) - lam / 8) =
        𝔟 ^ (-(lam / 2)) * 𝔟 ^ (-a1) := by
      rw [hpow, hpow, hpow]
      exact congrArg (fun t => 𝔟 ^ t) (by rw [ha1]; ring)
    have e2 : 𝔟 ^ (-lam) = 𝔟 ^ (-(lam / 2)) * 𝔟 ^ (-a2) := by
      rw [hpow]; exact congrArg (fun t => 𝔟 ^ t) (by rw [ha2]; ring)
    rw [hkFc, e2]
    linear_combination (4 * C₁ * Real.sqrt CL * Fc) * e1
  -- the state
  have hε0 : 0 ≤ d.J 0 / d.m := by
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hdm.le
    exact mul_nonneg (mul_nonneg (listDrift_mass_nonneg hroot b) (by simp)) (sq_nonneg _)
  have hV0 : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun _ h => h.1
  have hεV := hst.2.2.2.2.1
  have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 13)) :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hεV
  have hV2 : opNorm d.Vc ^ 2 ≤ 𝔟 ^ (-(dExp / 13)) := (le_add_of_nonneg_left hε0).trans hεV
  have h26 : (𝔟 ^ (-(dExp / 26))) ^ 2 = 𝔟 ^ (-(dExp / 13)) := by
    rw [sq, hpow]; exact congrArg (fun t => 𝔟 ^ t) (by ring)
  have hV : opNorm d.Vc ≤ 𝔟 ^ (-(dExp / 26)) := by
    rw [← h26] at hV2
    exact (pow_le_pow_iff_left₀ hV0 (hnn _) two_ne_zero).1 hV2
  have hsε : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 26)) := by
    rw [← h26] at hε
    exact (Real.sqrt_le_sqrt hε).trans_eq (Real.sqrt_sq (hnn _))
  have hkF : Real.sqrt (kk * F) ≤ Fc * 𝔟 ^ (lam / 8) := by
    have h1 : (kk : ℝ) * F ≤ (Fc * 𝔟 ^ (lam / 8)) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hF hk0).trans_eq ?_
      have e : (𝔟 ^ (lam / 8)) ^ 2 = 𝔟 ^ (lam / 4) := by
        rw [sq, hpow]; exact congrArg (fun t => 𝔟 ^ t) (by ring)
      rw [hkFc, mul_pow, e]; ring
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (mul_nonneg hFc0 (hnn _)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hR.1.trans ?_
    have h1 : Cr * (Real.sqrt (d.J 0 / d.m) + opNorm d.Vc) * Real.sqrt (kk * F) ≤
        Cr * (𝔟 ^ (-(dExp / 26)) + 𝔟 ^ (-(dExp / 26))) * (Fc * 𝔟 ^ (lam / 8)) := by
      gcongr
    have h2 : Cr * kk * (d.J 0 / d.m) ≤ Cr * kk * 𝔟 ^ (-(dExp / 13)) :=
      mul_le_mul_of_nonneg_left hε (mul_nonneg hCr0.le hk0)
    have e3 : Cr * (𝔟 ^ (-(dExp / 26)) + 𝔟 ^ (-(dExp / 26))) * (Fc * 𝔟 ^ (lam / 8)) =
        𝔟 ^ (-(lam / 2)) * ((2 * Cr * 𝔟 ^ (-a3)) * Fc) := by
      have e : 𝔟 ^ (-(dExp / 26)) * 𝔟 ^ (lam / 8) = 𝔟 ^ (-(lam / 2)) * 𝔟 ^ (-a3) := by
        rw [hpow, hpow]; exact congrArg (fun t => 𝔟 ^ t) (by rw [ha3]; ring)
      linear_combination (2 * Cr * Fc) * e
    have e4 : Cr * kk * 𝔟 ^ (-(dExp / 13)) = 𝔟 ^ (-(lam / 2)) * ((Cr * 𝔟 ^ (-a4)) * Fc) := by
      have e : 𝔟 ^ (lam / 4) * 𝔟 ^ (-(dExp / 13)) = 𝔟 ^ (-(lam / 2)) * 𝔟 ^ (-a4) := by
        rw [hpow, hpow]; exact congrArg (fun t => 𝔟 ^ t) (by rw [ha4]; ring)
      rw [hkFc]
      linear_combination (Cr * Fc) * e
    have h5 : 𝔟 ^ (-(lam / 2)) * ((8 * C₁ * Real.sqrt CL * 𝔟 ^ (-a1) + 2 * 𝔟 ^ (-a2) +
        2 * Cr * 𝔟 ^ (-a3) + Cr * 𝔟 ^ (-a4)) * Fc) ≤ 𝔟 ^ (-(lam / 2)) * Fc :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hFc0 c1) (hnn _)
    linarith
  · refine hB.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hWle hCb0.le
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hFc0 c2) (hnn (-(lam / 2)))
    refine le_trans (le_of_eq ?_) h2
    ring
  · refine hR.2.trans ?_
    have h1 : (kk : ℝ) * opNorm d.Vc ≤ Fc := by
      have h2 := mul_le_mul_of_nonneg_left hV hk0
      refine h2.trans ?_
      rw [hkFc, mul_assoc, hpow]
      refine mul_le_of_le_one_right hFc0 ?_
      refine (hmono _ 0 ?_).trans_eq (Real.rpow_zero _)
      rw [hlam]; norm_num [dExp]
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hF h1) hCr0.le
    have h4 := mul_le_mul_of_nonneg_right (le_max_left (2 * Cr) Cb) hFc0
    linarith
  · have e : δ ^ 2 = Real.log u ^ (-8 : ℤ) := by
      rw [hδ, ← zpow_natCast, ← _root_.zpow_mul]; norm_num
    refine hB.2.trans ?_
    rw [e]
    have h8 : 0 ≤ Real.log u ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) h8) hF hF0
      (mul_nonneg (hCb0.le.trans (le_max_right _ _)) h8)

/-! ### The state of the warm chain -/

/-- `1 − Q` is invertible with inverse at most two when `‖Q‖ ≤ 1/2`. -/
private theorem listDrift_inv {Q : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q (1 / 2)) :
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ 2 := by
  have key : ∀ y : Site l → ℂ, ∑ a, ‖y a‖ ^ 2 ≤ 4 * ∑ a, ‖((1 - Q) *ᵥ y) a‖ ^ 2 := fun y => by
    have h1 := hQ y
    have h2 : ∑ a, ‖y a‖ ^ 2 ≤
        2 * (∑ a, ‖((1 - Q) *ᵥ y) a‖ ^ 2) + 2 * ∑ a, ‖(Q *ᵥ y) a‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have h3 : y a = ((1 - Q) *ᵥ y) a + (Q *ᵥ y) a := by
        rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_add_cancel]
      have h4 := norm_add_le (((1 - Q) *ᵥ y) a) ((Q *ᵥ y) a)
      rw [← h3] at h4
      nlinarith [norm_nonneg (y a), sq_nonneg (‖((1 - Q) *ᵥ y) a‖ - ‖(Q *ᵥ y) a‖)]
    linarith
  have hu : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (funext fun a => ?_)
    have h := key v
    rw [hv0] at h
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖v a‖).1
      (le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)) a (Finset.mem_univ _)
    simpa using this
  refine ⟨hu, fun x => ?_⟩
  have h := key ((1 - Q)⁻¹ *ᵥ x)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec] at h
  linarith

/-- A positive solution with its pencil is a positive solution in the sense of the sources. -/
private theorem listDrift_root {d : RespData l} (hd : RootState d) : SrcRoot d := by
  obtain ⟨hL, hC⟩ := conjPassiveCol_lap d hd
  obtain ⟨hβ, hm, H, E, -, hν, hG⟩ := hd
  refine ⟨hm, hβ, fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]; exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- The bounds of Proposition 19 [pr:warm] at one state give the hypotheses of
§19.1 [inw:13.1]. -/
theorem listDrift_state (Ab CP c₀ : ℝ) (hAb : 1 ≤ Ab) (hCP : 0 < CP) (hc₀ : 0 < c₀) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C ϑ : ℝ, 0 < ϑ → ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u →
    u ≤ 𝔟 ^ Ab → ∀ (l : ℕ) [NeZero l] (d d₀ : RespData l) (m : ℂ) (s Bs aS bS : ℝ)
      (Fam : Set (Site l → ℝ)) (Mo : ℕ) (Cm : ℕ → ℝ), c₀ ≤ m.im → RootState d →
    TwGood d d₀ m s u 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm → ListState d C₁ 𝔟 := by
  refine ⟨max 2 CP, le_max_of_le_left (by norm_num), fun C ϑ hϑ => ?_⟩
  have hAb0 : 0 < Ab := by linarith
  -- powers of `𝔟` against constants and logarithms
  have hsmall : ∀ e : ℝ, 0 < e → ∀ t : ℝ, 0 < t →
      ∀ᶠ u : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → u ≤ 𝔟 ^ Ab → 𝔟 ^ (-e) ≤ t := fun e he t ht => by
    filter_upwards [(tendsto_rpow_neg_atTop (show 0 < e / Ab by positivity)).eventually
      (eventually_le_nhds ht), Filter.eventually_gt_atTop 0] with u h1 h2 𝔟 h3 h4
    refine le_trans ?_ h1
    have := Real.rpow_le_rpow_of_nonpos h2 h4 (show -(e / Ab) ≤ 0 by
      have : 0 < e / Ab := by positivity
      linarith)
    refine le_trans (le_of_eq ?_) this
    rw [← Real.rpow_mul h3.le]
    exact congrArg (fun t => 𝔟 ^ t) (by field_simp)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = dExp / 12 - dExp / 13 := ⟨_, rfl⟩
  have hd0 : 0 < dExp := by norm_num [dExp]
  have hδ0 : 0 < δ := by rw [hδ]; norm_num [dExp]
  have hlog : ∀ᶠ u : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → u ≤ 𝔟 ^ Ab →
      (1 + C ^ 2 * (1 + Real.log u) ^ 2) * 𝔟 ^ (-δ) ≤ 1 := by
    have h1 := (isLittleO_log_rpow_atTop (show 0 < δ / Ab / 4 by positivity)).def (c := 1) one_pos
    filter_upwards [h1, (tendsto_rpow_neg_atTop (show 0 < δ / Ab / 2 by positivity)).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / (1 + 4 * C ^ 2) by positivity)),
      Filter.eventually_ge_atTop (Real.exp 1)] with u h1 h2 hu 𝔟 h3 h4
    have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
    have hL : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
    have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans hu
    rw [one_mul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
      at h1
    have h5 : Real.log u ^ 2 ≤ u ^ (δ / Ab / 2) := by
      refine (pow_le_pow_left₀ (by linarith) h1 2).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      exact congrArg (fun t => u ^ t) (by push_cast; ring)
    have h6 : 𝔟 ^ (-δ) ≤ u ^ (-(δ / Ab)) := by
      have := Real.rpow_le_rpow_of_nonpos hu0 h4 (show -(δ / Ab) ≤ 0 by
        have : 0 < δ / Ab := by positivity
        linarith)
      refine le_trans (le_of_eq ?_) this
      rw [← Real.rpow_mul h3.le]
      exact congrArg (fun t => 𝔟 ^ t) (by field_simp)
    have h7 : u ^ (-(δ / Ab)) = u ^ (-(δ / Ab / 2)) * u ^ (-(δ / Ab / 2)) := by
      rw [← Real.rpow_add hu0]
      exact congrArg (fun t => u ^ t) (by ring)
    have h8 : u ^ (δ / Ab / 2) * u ^ (-(δ / Ab / 2)) = 1 := by
      rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
    have h9 : 0 < u ^ (-(δ / Ab / 2)) := Real.rpow_pos_of_pos hu0 _
    have h10 : 1 ≤ u ^ (δ / Ab / 2) := Real.one_le_rpow hu1 (by positivity)
    have h11 : 1 + C ^ 2 * (1 + Real.log u) ^ 2 ≤ (1 + 4 * C ^ 2) * u ^ (δ / Ab / 2) := by
      have : (1 + Real.log u) ^ 2 ≤ 4 * Real.log u ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left h5
        (by norm_num : (0 : ℝ) ≤ 4))) (sq_nonneg C)]
    calc _ ≤ (1 + 4 * C ^ 2) * u ^ (δ / Ab / 2) * (u ^ (-(δ / Ab / 2)) * u ^ (-(δ / Ab / 2))) := by
          rw [← h7]; gcongr
      _ = (1 + 4 * C ^ 2) * u ^ (-(δ / Ab / 2)) := by
          rw [← mul_assoc, mul_assoc (1 + 4 * C ^ 2), h8, mul_one]
      _ ≤ (1 + 4 * C ^ 2) * (1 / (1 + 4 * C ^ 2)) := by gcongr
      _ = 1 := by field_simp
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 (((hsmall ϑ hϑ (1 / 2) (by norm_num)).and
    (hsmall (dExp / 10000) (by positivity) (1 / 2) (by norm_num))).and hlog)
  refine ⟨u₀, ?_⟩
  intro u 𝔟 hu h𝔟 _ hub l _ d d₀ m s Bs aS bS Fam Mo Cm _ hd hG
  obtain ⟨⟨g1, g2⟩, g3⟩ := hu₀ u hu
  have g1 := g1 𝔟 h𝔟 hub
  have g2 := g2 𝔟 h𝔟 hub
  have g3 := g3 𝔟 h𝔟 hub
  have hy := hG.2.1.1
  obtain ⟨-, -, -, hQ, -, hJ, hB, hV, -, -, -, hP⟩ := hG.1
  have hroot := listDrift_root hd
  have hK : 0 < d.m := hroot.1
  have hc := listDrift_mass_nonneg hroot
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b) (by simp)) (sq_nonneg _)
  have hQ' : OpNormLe (analyticQ d.G d.β) (1 / 2) := fun x => (hQ x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg h𝔟.le _) g2 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨q1, q2⟩ := listDrift_inv hQ'
  refine ⟨hroot, fun x => ?_, q1, fun x => ?_, ?_, Or.inr fun f => ?_⟩
  · have := abs_le.1 ((hy x).trans g1)
    constructor <;> linarith
  · exact (q2 x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hε0 : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hK.le
    have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
      rw [div_le_iff₀ hK, mul_comm]; exact hJ.trans hB
    have h3 : opNorm d.Vc ≤ |C * (1 + Real.log u) * Real.sqrt (d.J 0 / d.m)| :=
      csInf_le ⟨0, fun _ h => h.1⟩ ⟨abs_nonneg _, fun f => by rw [sq_abs]; exact hV f⟩
    have h4 : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun _ h => h.1
    have h5 : opNorm d.Vc ^ 2 ≤ C ^ 2 * (1 + Real.log u) ^ 2 * (d.J 0 / d.m) := by
      refine (pow_le_pow_left₀ h4 h3 2).trans_eq ?_
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hε0]
    calc _ ≤ (1 + C ^ 2 * (1 + Real.log u) ^ 2) * (d.J 0 / d.m) := by linarith
      _ ≤ (1 + C ^ 2 * (1 + Real.log u) ^ 2) * 𝔟 ^ (-(dExp / 12)) := by gcongr
      _ = (1 + C ^ 2 * (1 + Real.log u) ^ 2) * 𝔟 ^ (-δ) * 𝔟 ^ (-(dExp / 13)) := by
          rw [mul_assoc, ← Real.rpow_add h𝔟,
            show -δ + -(dExp / 13) = -(dExp / 12) by rw [hδ]; ring]
      _ ≤ 1 * 𝔟 ^ (-(dExp / 13)) := by
          have := Real.rpow_nonneg h𝔟.le (-(dExp / 13))
          gcongr
      _ = _ := one_mul _
  · refine (hP f).trans ?_
    have : 0 ≤ fieldNorm 1 d.mass f := Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hc x) (Real.rpow_nonneg (abs_nonneg _) _)) _
    have := mul_le_mul_of_nonneg_right (le_max_right 2 CP) this
    linarith

end AndersonEdge
