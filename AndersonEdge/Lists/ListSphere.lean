module

public import AndersonEdge.Lists.ListJoin
public import Anderson2D.Native.FubiniMax
public import Anderson2D.WarmEnd.AbsCut
public import Anderson2D.WarmEnd.Join

/-!
# The passage to the uniform sphere and the late joins (§20.2 [sub:closure-4])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.CommonJump
open Anderson2D.Return Anderson2D.Stage Anderson2D.PathWarm Anderson2D.RLists

noncomputable section

namespace AndersonEdge

/-- The bounds (20.3) [eq:L2] of a state of the terminal interval in §20.2 [sub:closure-4], with
the exponent `P` of the inverse of `C` as a parameter. -/
def EdgeEndState {l : ℕ} [NeZero l] (d : RespData l) (Cst P u 𝔟 : ℝ) : Prop :=
  SrcRoot d ∧ (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧ OpNormLe (analyticQ d.G d.β) (1 / 2) ∧
    d.J 0 ≤ Cst ∧ MixLe d.mass d.C Cst ∧
    OpNormLe d.Vc (Real.log u ^ 2 / Real.sqrt d.m) ∧
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ Cst) ∧
    (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (Cst * 𝔟 ^ (3 * aExp))) ∧
    IsUnit d.C.det ∧ OpNormLe d.C⁻¹ (u ^ P)


/-! ### Vectors and matrices diagonal in one basis -/

section Copied

open Filter Anderson2D.Free Anderson2D.Warm Anderson2D.Lists Anderson2D.Regrade

variable {l : ℕ} [NeZero l] {kk : ℕ}

section Vectors

variable {ι : Type*} [Fintype ι]

/-- `u^*u` is the sum of the squared moduli. -/
private theorem listSphere_sq (z : ι → ℂ) : star z ⬝ᵥ z = ((∑ a, ‖z a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun a _ => Complex.conj_mul' _

/-- The sesquilinear form of a real matrix at a real vector. -/
private theorem listSphere_real (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    star (fun a => (x a : ℂ)) ⬝ᵥ (M.map Complex.ofReal *ᵥ fun a => (x a : ℂ)) =
      ((x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- The Cauchy–Schwarz inequality. -/
private theorem listSphere_inner (a b : ι → ℂ) :
    ‖star a ⬝ᵥ b‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h : ‖star a ⬝ᵥ b‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
      rw [norm_mul, Pi.star_apply, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The quadratic form of `MᵀGM`. -/
private theorem listSphere_gramForm {κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (G : Matrix ι ι ℝ)
    (v : κ → ℝ) : v ⬝ᵥ ((Mᵀ * G * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (G *ᵥ (M *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [Fintype ι] in
/-- The rank is subadditive. -/
private theorem listSphere_rank [Finite ι] (X Y : Matrix ι ι ℝ) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  have := Fintype.ofFinite ι
  have h : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self X.mulVecLin v)
      (LinearMap.mem_range_self Y.mulVecLin v)
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

end Vectors

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real symmetric matrix and every function of it in one orthonormal eigenbasis. -/
private theorem listSphere_spec {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (lam : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ∀ f : ℝ → ℝ, cfc f L = U * diagonal (fun i => f (lam i)) * Uᵀ := by
  have hA : L.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hU := hA.eigenvectorUnitary.property
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, fun f => ?_⟩
  · have h := Unitary.star_mul_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := Unitary.mul_star_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl

/-- The product of two matrices diagonal in the same basis. -/
private theorem listSphere_prod {R : Type*} [CommSemiring R] {V W : Matrix ι ι R} (hV : W * V = 1)
    (g h : ι → R) :
    V * diagonal g * W * (V * diagonal h * W) = V * diagonal (fun i => g i * h i) * W := by
  rw [← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W V, hV, Matrix.one_mul]

/-- The sesquilinear form of `V diag(g) V^*` in the coordinates `V^* z`. -/
private theorem listSphere_form (V : Matrix ι ι ℂ) (g z y : ι → ℂ) :
    star z ⬝ᵥ ((V * diagonal g * Vᴴ) *ᵥ y) =
      ∑ i, star ((Vᴴ *ᵥ z) i) * (g i * (Vᴴ *ᵥ y) i) := by
  have h : star z ᵥ* V = star (Vᴴ *ᵥ z) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]

/-- The quadratic form of a real function of a matrix as a sum of squares. -/
private theorem listSphere_quad (V : Matrix ι ι ℂ) (g : ι → ℝ) (z : ι → ℂ) :
    (star z ⬝ᵥ ((V * diagonal (fun i => (g i : ℂ)) * Vᴴ) *ᵥ z)).re =
      ∑ i, g i * ‖(Vᴴ *ᵥ z) i‖ ^ 2 := by
  rw [listSphere_form, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Cauchy–Schwarz for multipliers dominated in modulus by `f`. -/
private theorem listSphere_cs (V : Matrix ι ι ℂ) (g : ι → ℂ) (f : ι → ℝ) (hg : ∀ i, ‖g i‖ ≤ f i)
    (z y : ι → ℂ) :
    ‖star z ⬝ᵥ ((V * diagonal g * Vᴴ) *ᵥ y)‖ ≤
      Real.sqrt (∑ i, f i * ‖(Vᴴ *ᵥ z) i‖ ^ 2) * Real.sqrt (∑ i, f i * ‖(Vᴴ *ᵥ y) i‖ ^ 2) := by
  have hf : ∀ i, 0 ≤ f i := fun i => (norm_nonneg _).trans (hg i)
  have hsq : ∀ (i : ι) (r : ℝ), (Real.sqrt (f i) * r) ^ 2 = f i * r ^ 2 := fun i r => by
    rw [mul_pow, Real.sq_sqrt (hf i)]
  rw [listSphere_form]
  refine (norm_sum_le _ _).trans ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => Real.sqrt (f i) * ‖(Vᴴ *ᵥ z) i‖) (fun i => Real.sqrt (f i) * ‖(Vᴴ *ᵥ y) i‖)
  simp only [hsq] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  rw [norm_mul, norm_mul, norm_star]
  calc _ ≤ ‖(Vᴴ *ᵥ z) i‖ * (f i * ‖(Vᴴ *ᵥ y) i‖) := by gcongr; exact hg i
    _ = _ := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hf i)]
      ring

/-- The powers `(1 + L²)^{−p/2}` of a real symmetric matrix are positive semidefinite. -/
private theorem listSphere_psd {p : ℝ} {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    (dpow p L).PosSemidef := by
  obtain ⟨U, lam, -, -, hcfc⟩ := listSphere_spec hL
  have h : (diagonal fun i => (1 + lam i ^ 2) ^ (-p / 2)).PosSemidef :=
    PosSemidef.diagonal fun i => Real.rpow_nonneg (by positivity) _
  have h' := h.mul_mul_conjTranspose_same U
  rw [conjTranspose_eq_transpose_of_trivial] at h'
  rw [dpow, hcfc]
  exact h'

omit [DecidableEq ι] in
/-- A real orthogonal projection is a contraction. -/
private theorem listSphere_contract {P : Matrix ι ι ℝ} (hs : Pᵀ = P) (hP : P * P = P) (v : ι → ℝ) :
    ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h1 : ∑ j, (P *ᵥ v) j ^ 2 = v ⬝ᵥ (P *ᵥ v) := by
    have h : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hs, mulVec_mulVec, hP, dotProduct_comm]
    simpa only [dotProduct, sq] using h
  have h2 : 0 ≤ ∑ j, (v j - (P *ᵥ v) j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 : ∑ j, (v j - (P *ᵥ v) j) ^ 2 =
      (∑ j, v j ^ 2) - 2 * (v ⬝ᵥ (P *ᵥ v)) + ∑ j, (P *ᵥ v) j ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- A matrix with orthonormal columns is an isometry. -/
private theorem listSphere_isom {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (y : ι → ℂ) :
    ∑ a, ‖(V *ᵥ y) a‖ ^ 2 = ∑ a, ‖y a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← listSphere_sq, ← listSphere_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV,
    one_mulVec]

/-- `h = |C|^{.51}` is Hermitian, `h² = |C|^{1.02} ⪯ |C|` and `‖h‖ ≤ 1`. -/
private theorem listSphere_half {L : Matrix ι ι ℝ} (hL : L.IsSymm) (g : ι → ℂ) :
    ((dpow 0.51 L).map Complex.ofReal)ᴴ = (dpow 0.51 L).map Complex.ofReal ∧
    ((∑ a, ‖((dpow 0.51 L).map Complex.ofReal *ᵥ g) a‖ ^ 2 : ℝ) : ℂ) =
        star g ⬝ᵥ ((dpow 1.02 L).map Complex.ofReal *ᵥ g) ∧
      ∑ a, ‖((dpow 0.51 L).map Complex.ofReal *ᵥ g) a‖ ^ 2 ≤
        (star g ⬝ᵥ ((dpow 1 L).map Complex.ofReal *ᵥ g)).re ∧
      ∑ a, ‖((dpow 0.51 L).map Complex.ofReal *ᵥ g) a‖ ^ 2 ≤ ∑ a, ‖g a‖ ^ 2 := by
  obtain ⟨U, lam, hU1, hU2, hcfc⟩ := listSphere_spec hL
  obtain ⟨V, hV⟩ : ∃ V : Matrix ι ι ℂ, V = U.map Complex.ofReal := ⟨_, rfl⟩
  have hVH : Vᴴ = Uᵀ.map Complex.ofReal := by
    ext a b
    simp [hV, conjTranspose_apply]
  have hmap : ∀ X Y : Matrix ι ι ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
    fun X Y => Matrix.map_mul (f := Complex.ofRealHom)
  have hone : (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have hV1 : Vᴴ * V = 1 := by rw [hVH, hV, ← hmap, hU1, hone]
  have hV2 : V * Vᴴ = 1 := by rw [hVH, hV, ← hmap, hU2, hone]
  have hf : ∀ p : ℝ, (dpow p L).map Complex.ofReal =
      V * diagonal (fun i => (((1 + lam i ^ 2) ^ (-p / 2) : ℝ) : ℂ)) * Vᴴ := fun p => by
    rw [dpow, hcfc, hmap, hmap, diagonal_map Complex.ofReal_zero, hVH, hV]
  obtain ⟨w, hw⟩ : ∃ w : ι → ℂ, w = Vᴴ *ᵥ g := ⟨_, rfl⟩
  have hmul : ∀ p : ℝ, (dpow p L).map Complex.ofReal *ᵥ g =
      V *ᵥ fun i => (((1 + lam i ^ 2) ^ (-p / 2) : ℝ) : ℂ) * w i := fun p => by
    rw [hf, ← mulVec_mulVec, ← mulVec_mulVec, ← hw]
    congr 1
    funext i
    rw [mulVec_diagonal]
  have hnorm : ∑ a, ‖((dpow 0.51 L).map Complex.ofReal *ᵥ g) a‖ ^ 2 =
      ∑ i, (1 + lam i ^ 2) ^ (-(1.02 : ℝ) / 2) * ‖w i‖ ^ 2 := by
    rw [hmul, listSphere_isom hV1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : (0 : ℝ) ≤ 1 + lam i ^ 2 := by positivity
    have e : ((1 + lam i ^ 2) ^ (-(0.51 : ℝ) / 2)) ^ 2 = (1 + lam i ^ 2) ^ (-(1.02 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h0 _), mul_pow, e]
  have hform : ∀ p : ℝ, star g ⬝ᵥ ((dpow p L).map Complex.ofReal *ᵥ g) =
      ((∑ i, (1 + lam i ^ 2) ^ (-p / 2) * ‖w i‖ ^ 2 : ℝ) : ℂ) := fun p => by
    have e : star g ᵥ* V = star w := by rw [hw, star_mulVec, conjTranspose_conjTranspose]
    rw [hmul, dotProduct_mulVec, e, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_mul,
      Complex.ofReal_pow]
  refine ⟨?_, by rw [hnorm, hform], ?_, ?_⟩
  · rw [hf, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, ← Matrix.mul_assoc]
    congr 3
    funext i
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  · rw [hnorm, hform, Complex.ofReal_re]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
  · have h : ∑ i, ‖w i‖ ^ 2 = ∑ a, ‖g a‖ ^ 2 := by
      rw [hw]
      exact listSphere_isom (by rw [conjTranspose_conjTranspose, hV2]) g
    rw [hnorm, ← h]
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)

end Spectral

/-! ### The weighted norms `4/3` and `4` -/

/-- The weighted norm is nonnegative. -/
private theorem listSphere_wnn {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p : ℝ) (x : Site l → ℂ) :
    0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The fourth power of the weighted `4`-norm. -/
private theorem listSphere_four {c : Site l → ℝ} (y : Site l → ℂ) :
    wNorm 4 c y = fourthC c y ^ (1 / 4 : ℝ) := by
  unfold wNorm fourthC
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_inv_mul]

/-- Hölder in the weights `c^{1/3}` and `c^{−1}`. -/
private theorem listSphere_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x y : Site l → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ wNorm (4 / 3) c x * wNorm 4 c y := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (p := 4 / 3) (q := 4)
    (f := fun a => c a ^ (1 / 4 : ℝ) * ‖x a‖) (g := fun a => c a ^ (-(1 / 4) : ℝ) * ‖y a‖)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have h1 : ∀ a, c a ^ (1 / 4 : ℝ) * ‖x a‖ * (c a ^ (-(1 / 4) : ℝ) * ‖y a‖) =
      ‖x a‖ * ‖y a‖ := fun a => by
    rw [mul_mul_mul_comm, ← Real.rpow_add (hc a), add_neg_cancel, Real.rpow_zero, one_mul]
  have h2 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖x a‖) ^ (4 / 3 : ℝ) =
      c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  have h3 : ∀ a, (c a ^ (-(1 / 4) : ℝ) * ‖y a‖) ^ (4 : ℝ) =
      c a ^ (1 - (4 : ℝ) / 2) * ‖y a‖ ^ (4 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  simp only [h1, h2, h3] at h
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h)
  rw [norm_mul, Pi.star_apply, norm_star]

/-- Duality of the weighted `4/3` and `4` norms. -/
private theorem listSphere_dual {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (y : Site l → ℂ) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ z : Site l → ℂ, ‖star z ⬝ᵥ y‖ ≤ K * wNorm (4 / 3) c z) :
    wNorm 4 c y ≤ K := by
  have hF : 0 ≤ fourthC c y :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  rcases hF.eq_or_lt with h0 | h0
  · rw [listSphere_four, ← h0, Real.zero_rpow (by norm_num)]
    exact hK
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℂ, z = fun a => ((‖y a‖ ^ 2 / c a : ℝ) : ℂ) * y a := ⟨_, rfl⟩
  have h1 : star z ⬝ᵥ y = (fourthC c y : ℂ) := by
    rw [fourthC, Complex.ofReal_sum, hz]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (starRingEnd ℂ) (((‖y a‖ ^ 2 / c a : ℝ) : ℂ) * y a) * y a =
      ((‖y a‖ ^ 4 / c a : ℝ) : ℂ)
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
    push_cast
    ring
  have h2 : wNorm (4 / 3) c z = fourthC c y ^ (3 / 4 : ℝ) := by
    unfold wNorm fourthC
    rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hn : ‖z a‖ = ‖y a‖ ^ 3 / c a := by
      rw [hz]
      change ‖((‖y a‖ ^ 2 / c a : ℝ) : ℂ) * y a‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hc a).le)]
      ring
    have h3 : (‖y a‖ ^ 3) ^ (4 / 3 : ℝ) = ‖y a‖ ^ 4 := by
      rw [← Real.rpow_natCast ‖y a‖ 3, ← Real.rpow_mul (norm_nonneg _),
        show ((3 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4 : c a ^ (1 - (4 / 3 : ℝ) / 2) = c a ^ (4 / 3 : ℝ) / c a := by
      rw [← Real.rpow_sub_one (hc a).ne']
      norm_num
    rw [hn, Real.div_rpow (by positivity) (hc a).le, h3, h4]
    have h5 : c a ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hc a) _).ne'
    field_simp
  have h3 := h z
  rw [h1, h2, Complex.norm_real, Real.norm_of_nonneg hF] at h3
  rw [listSphere_four]
  have h4 : fourthC c y ^ (1 / 4 : ℝ) * fourthC c y ^ (3 / 4 : ℝ) = fourthC c y := by
    rw [← Real.rpow_add h0]
    norm_num
  exact le_of_mul_le_mul_right (h4.le.trans h3) (Real.rpow_pos_of_pos h0 _)

/-! ### The spectrum of a state -/

/-- `L = Re C⁻¹`, `C = (L − i)⁻¹` and `N_ω = ω(L² + ω²)⁻¹` in one eigenbasis of `L`. -/
private theorem listSphere_state (d : RespData l) (hroot : SrcRoot d) (hunit : IsUnit d.C.det) :
    ∃ (V : Matrix (Site l) (Site l) ℂ) (lam : Site l → ℝ), Vᴴ * V = 1 ∧
      (∀ f : ℝ → ℝ, (cfc f (realL d)).map Complex.ofReal =
        V * diagonal (fun i => (f (lam i) : ℂ)) * Vᴴ) ∧
      d.C⁻¹ = V * diagonal (fun i => (lam i : ℂ) - Complex.I) * Vᴴ ∧
      d.C = V * diagonal (fun i => ((lam i : ℂ) - Complex.I)⁻¹) * Vᴴ ∧
      ∀ w : ℝ, 0 < w → passiveN d.C w =
        V * diagonal (fun i => ((w / (lam i ^ 2 + w ^ 2) : ℝ) : ℂ)) * Vᴴ := by
  obtain ⟨-, -, -, -, hL, hCi⟩ := hroot
  obtain ⟨U, lam, hU1, hU2, hcfc⟩ := listSphere_spec hL
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Site l) (Site l) ℂ, V = U.map Complex.ofReal := ⟨_, rfl⟩
  have hVH : Vᴴ = Uᵀ.map Complex.ofReal := by
    ext a b
    simp [hV, conjTranspose_apply]
  have hmap : ∀ X Y : Matrix (Site l) (Site l) ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
    fun X Y => Matrix.map_mul (f := Complex.ofRealHom)
  have hone : (1 : Matrix (Site l) (Site l) ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have hV1 : Vᴴ * V = 1 := by rw [hVH, hV, ← hmap, hU1, hone]
  have hV2 : V * Vᴴ = 1 := by rw [hVH, hV, ← hmap, hU2, hone]
  have hf : ∀ f : ℝ → ℝ, (cfc f (realL d)).map Complex.ofReal =
      V * diagonal (fun i => (f (lam i) : ℂ)) * Vᴴ := fun f => by
    rw [hcfc, hmap, hmap, diagonal_map Complex.ofReal_zero, hVH, hV]
  have hsc : ∀ z : ℂ, z • (1 : Matrix (Site l) (Site l) ℂ) = V * diagonal (fun _ => z) * Vᴴ := by
    intro z
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV2]
  have hsub : ∀ g h : Site l → ℂ, V * diagonal g * Vᴴ - V * diagonal h * Vᴴ =
      V * diagonal (fun i => g i - h i) * Vᴴ := fun g h => by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  have hLc : (realL d).map Complex.ofReal = V * diagonal (fun i => (lam i : ℂ)) * Vᴴ := by
    have hH : IsSelfAdjoint (realL d) := by
      rw [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      exact hL
    have h := hf (fun t => t)
    rwa [cfc_id' ℝ (realL d) hH] at h
  have hCinv : d.C⁻¹ = V * diagonal (fun i => (lam i : ℂ) - Complex.I) * Vᴴ := by
    rw [hCi, hLc, hsc, hsub]
  have hinv : ∀ g : Site l → ℂ, (∀ i, g i ≠ 0) →
      (V * diagonal g * Vᴴ)⁻¹ = V * diagonal (fun i => (g i)⁻¹) * Vᴴ := fun g hg => by
    refine Matrix.inv_eq_right_inv ?_
    rw [listSphere_prod hV1, show (fun i => g i * (g i)⁻¹) = fun _ => 1 from
      funext fun i => mul_inv_cancel₀ (hg i), diagonal_one, Matrix.mul_one, hV2]
  have hne : ∀ x w : ℝ, 0 < w → (x : ℂ) - Complex.I * w ≠ 0 := fun x w hw h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hC : d.C = V * diagonal (fun i => ((lam i : ℂ) - Complex.I)⁻¹) * Vᴴ := by
    rw [← Matrix.nonsing_inv_nonsing_inv d.C hunit, hCinv]
    exact hinv _ fun i => by simpa using hne (lam i) 1 one_pos
  refine ⟨V, lam, hV1, hf, hCinv, hC, fun w hw => ?_⟩
  have hB : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      V * diagonal (fun i => (lam i : ℂ) - Complex.I * w) * Vᴴ := by
    rw [hCinv, hsc, hsub]
    refine congrArg (fun g => V * diagonal g * Vᴴ) (funext fun i => ?_)
    push_cast
    ring
  have hP : passiveC d.C w = V * diagonal (fun i => ((lam i : ℂ) - Complex.I * w)⁻¹) * Vᴴ := by
    rw [passiveC, hB]
    exact hinv _ fun i => hne _ _ hw
  rw [passiveN, hP, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, ← Matrix.mul_assoc, hsub, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← diagonal_smul]
  refine congrArg (fun g => V * diagonal g * Vᴴ) (funext fun i => ?_)
  have h1 := hne (lam i) w hw
  have h2 : (lam i : ℂ) + Complex.I * w ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have h3 : star ((lam i : ℂ) - Complex.I * w)⁻¹ = ((lam i : ℂ) + Complex.I * w)⁻¹ := by
    rw [star_inv₀, Complex.star_def]
    simp
  have h4 : ((lam i : ℂ)) ^ 2 + (w : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show lam i ^ 2 + w ^ 2 ≠ 0 by positivity)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply, h3]
  push_cast
  field_simp
  ring_nf
  linear_combination (2 * (w : ℂ) ^ 3 * Complex.I) * Complex.I_sq

/-- `‖C⁻¹‖ ≤ T` bounds every eigenvalue of `L`. -/
private theorem listSphere_eig {V : Matrix (Site l) (Site l) ℂ} {lam : Site l → ℝ} (hV : Vᴴ * V = 1)
    {M : Matrix (Site l) (Site l) ℂ}
    (hM : M = V * diagonal (fun i => (lam i : ℂ) - Complex.I) * Vᴴ) {T : ℝ} (hT : 0 ≤ T)
    (hop : OpNormLe M T) (i : Site l) : |lam i| ≤ T := by
  obtain ⟨x, hx⟩ : ∃ x : Site l → ℂ, x = V *ᵥ Pi.single i 1 := ⟨_, rfl⟩
  have h1 : Vᴴ *ᵥ x = Pi.single i 1 := by rw [hx, mulVec_mulVec, hV, one_mulVec]
  have h2 : M *ᵥ x = ((lam i : ℂ) - Complex.I) • x := by
    rw [hM, ← mulVec_mulVec, h1, ← mulVec_mulVec, diagonal_mulVec_single, hx, ← mulVec_smul,
      ← Pi.single_smul, smul_eq_mul]
  have h3 : 0 < ∑ a, ‖x a‖ ^ 2 := by
    have h0 : x ≠ 0 := fun h0 => by
      rw [h0, mulVec_zero] at h1
      have := congrFun h1 i
      simp at this
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h0
    exact Finset.sum_pos' (fun a _ => sq_nonneg _)
      ⟨a, Finset.mem_univ a, pow_pos (norm_pos_iff.mpr ha) 2⟩
  have h4 := hop x
  rw [h2] at h4
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum] at h4
  have h5 := le_of_mul_le_mul_right h4 h3
  have h6 : ‖(lam i : ℂ) - Complex.I‖ ^ 2 = lam i ^ 2 + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [h6] at h5
  exact abs_le_of_sq_le_sq (by linarith) hT

/-- The dyadic bound of `(1 + x²)^{−1/2}` by the passive weights of widths `2^j`, `j ≤ J`. -/
private theorem listSphere_dyad (x : ℝ) (J : ℕ) (hx : |x| ≤ 2 ^ J) :
    (1 + x ^ 2) ^ (-(1 : ℝ) / 2) ≤
      5 * ∑ j ∈ Finset.range (J + 1), 2 ^ j / (x ^ 2 + (2 ^ j) ^ 2) := by
  have hs : (1 + x ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + x ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have hpos : ∀ j : ℕ, 0 ≤ (2 : ℝ) ^ j / (x ^ 2 + (2 ^ j) ^ 2) := fun j => by positivity
  obtain ⟨j, hj, hbound⟩ : ∃ j ∈ Finset.range (J + 1),
      (Real.sqrt (1 + x ^ 2))⁻¹ ≤ 5 * (2 ^ j / (x ^ 2 + (2 ^ j) ^ 2)) := by
    have hr0 : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hr2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    rcases le_or_gt |x| 1 with h1 | h1
    · refine ⟨0, Finset.mem_range.2 (by omega), ?_⟩
      have hx2 : x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg x) h1
      have hr5 : Real.sqrt (1 + x ^ 2) ≤ 5 :=
        (Real.sqrt_le_left (by norm_num)).2 (by linarith)
      rw [pow_zero, one_pow, mul_one_div, inv_eq_one_div, div_le_div_iff₀ hr0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hr5 hr0.le]
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1.le (one_lt_two (α := ℝ))
      have hjJ : j ≤ J := (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (hj1.trans hx)
      refine ⟨j, Finset.mem_range.2 (by omega), ?_⟩
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      have hr : (2 : ℝ) ^ j ≤ Real.sqrt (1 + x ^ 2) := by
        exact hj1.trans (Real.abs_le_sqrt (by linarith))
      have hx2 : x ^ 2 ≤ (2 ^ j * 2) ^ 2 := by
        rw [← sq_abs, ← pow_succ]
        exact pow_le_pow_left₀ (abs_nonneg x) hj2.le 2
      calc (Real.sqrt (1 + x ^ 2))⁻¹ ≤ (2 ^ j)⁻¹ := inv_anti₀ h2j hr
        _ ≤ 5 * (2 ^ j / (x ^ 2 + (2 ^ j) ^ 2)) := by
          rw [← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ h2j (by positivity)]
          nlinarith
  rw [hs]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => hpos i) hj) (by norm_num))

/-! ### The two states of a join -/

/-- `C = RGR` entrywise, `R = diag √(βy)`. -/
private theorem listSphere_entry (d : RespData l) (hβ : 0 < d.β) (a b : Site l) :
    d.C a b = ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.G a b *
      ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) := by
  have h : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  rw [RespData.C, of_apply, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  push_cast
  linear_combination
    (-(((Real.sqrt (d.y a) : ℝ) : ℂ) * d.G a b * ((Real.sqrt (d.y b) : ℝ) : ℂ))) * h

/-- `RG = CR⁻¹`. -/
private theorem listSphere_RG (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) :
    Rmat d * d.G = d.C * diagonal (fun x => (jumpRinv d x : ℂ)) := by
  ext a b
  have hb : ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy b))).ne'
  rw [mul_diagonal, Rmat, diagonal_mul, listSphere_entry d hβ, jumpRinv, Complex.ofReal_inv,
    mul_inv_cancel_right₀ hb]

/-- At a positive solution `Im G` is symmetric and `wᵀ(Im G)w = ‖RGw‖²` for real `w`. -/
private theorem listSphere_ward (d : RespData l) (hd : SrcRoot d) :
    (d.G.map Complex.im).IsSymm ∧
      ∀ w : Site l → ℝ, w ⬝ᵥ (d.G.map Complex.im *ᵥ w) = Rq d (fun a => (w a : ℂ)) := by
  obtain ⟨-, hβ, hy, -, hL, hCi⟩ := hd
  have hunit : IsUnit d.C.det := by
    by_contra h
    have h0 : (realL d).map Complex.ofReal - Complex.I • 1 = (0 : Matrix (Site l) (Site l) ℂ) :=
      hCi.symm.trans (nonsing_inv_apply_not_isUnit _ h)
    have h1 := congrArg Complex.im (congrFun (congrFun h0 0) 0)
    simp at h1
  have hr : ∀ a, ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy a))).ne'
  have hCs : d.Cᵀ = d.C := by
    have h : (d.C⁻¹)ᵀ = d.C⁻¹ := by
      rw [hCi, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
    rw [transpose_nonsing_inv] at h
    have h' := congrArg (fun M : Matrix (Site l) (Site l) ℂ => M⁻¹) h
    rwa [nonsing_inv_nonsing_inv _ (by rwa [det_transpose]),
      nonsing_inv_nonsing_inv _ hunit] at h'
  have hGs : ∀ a b, d.G b a = d.G a b := fun a b => by
    have h := congrFun (congrFun hCs a) b
    rw [transpose_apply, listSphere_entry d hβ, listSphere_entry d hβ] at h
    exact mul_left_cancel₀ (mul_ne_zero (hr a) (hr b)) (by linear_combination h)
  have hH : ((realL d).map Complex.ofReal)ᴴ = (realL d).map Complex.ofReal := by
    ext a b
    simp [conjTranspose_apply, hL.apply a b]
  have hMH : (d.C⁻¹)ᴴ = (realL d).map Complex.ofReal + Complex.I • 1 := by
    rw [hCi, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH, Complex.star_def,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
  have h1 : d.Cᴴ * (d.C⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul _ hunit, conjTranspose_one]
  have h3 : (2 * Complex.I) • (d.Cᴴ * d.C) = d.C - d.Cᴴ := by
    have e : (d.C⁻¹)ᴴ - d.C⁻¹ = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hMH, hCi, two_mul, add_smul]
      abel
    calc (2 * Complex.I) • (d.Cᴴ * d.C) = d.Cᴴ * ((d.C⁻¹)ᴴ - d.C⁻¹) * d.C := by
          rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = d.C - d.Cᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc,
            nonsing_inv_mul _ hunit, Matrix.mul_one]
  have h4 : d.Cᴴ * d.C = (d.C.map Complex.im).map Complex.ofReal := by
    ext a b
    have h := congrFun (congrFun h3 a) b
    rw [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
      show d.C b a = d.C a b from congrFun (congrFun hCs a) b, Complex.star_def,
      Complex.sub_conj] at h
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (h.trans ?_)
    simp only [map_apply]
    push_cast
    ring
  refine ⟨?_, fun w => ?_⟩
  · ext a b
    rw [transpose_apply, map_apply, map_apply, hGs]
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℝ, z = fun a => jumpRinv d a * w a := ⟨_, rfl⟩
  have hvec : (Rmat d * d.G) *ᵥ (fun a => (w a : ℂ)) = d.C *ᵥ (fun a => (z a : ℂ)) := by
    rw [listSphere_RG d hβ hy, ← mulVec_mulVec]
    congr 1
    funext a
    rw [mulVec_diagonal, hz, Complex.ofReal_mul]
  have hq : w ⬝ᵥ (d.G.map Complex.im *ᵥ w) = z ⬝ᵥ (d.C.map Complex.im *ᵥ z) := by
    simp only [dotProduct, mulVec, map_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hC : (d.C a b).im =
        Real.sqrt (d.β * d.y a) * (d.G a b).im * Real.sqrt (d.β * d.y b) := by
      rw [listSphere_entry d hβ, Complex.im_mul_ofReal, Complex.im_ofReal_mul]
    have ha : Real.sqrt (d.β * d.y a) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy a))).ne'
    have hb : Real.sqrt (d.β * d.y b) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy b))).ne'
    rw [hC, hz]
    simp only [jumpRinv]
    field_simp
  rw [hq, Rq, hvec, l2sq]
  apply Complex.ofReal_injective
  rw [← listSphere_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h4, listSphere_real]

/-- The output `R'G'w` after the change (20.1) [eq:W23] of `C`, and the weights after it. -/
private theorem listSphere_out {d d' : RespData l} {ε ζ : ℝ} (hd : SrcRoot d) (hd' : SrcRoot d')
    (hj : JumpSand d d' ε ζ) : ∃ (F : Matrix (Site l) (Site l) ℂ) (r : Site l → ℝ),
    (∀ x, 0 < r x) ∧ (∀ x, |r x - 1| ≤ ζ) ∧
    (∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ ε ^ 2 * ∑ x, ‖f x‖ ^ 2) ∧
    (∀ a, d'.mass a = d.mass a * r a ^ 4) ∧
    ∀ w : Site l → ℝ, (Rmat d' * d'.G) *ᵥ (fun a => (w a : ℂ)) = fun a => (r a : ℂ) *
      (((Rmat d * d.G) *ᵥ (fun a => (w a : ℂ))) a +
        ((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ (F *ᵥ ((dpow 0.51 (realL d)).map
          Complex.ofReal *ᵥ fun a => ((jumpRinv d a * w a : ℝ) : ℂ)))) a) := by
  obtain ⟨u, F, h⟩ := hj
  dsimp only at h
  obtain ⟨hm, hβ', hr, hrζ, hF, hν, hC⟩ := h
  obtain ⟨r, hrdef⟩ : ∃ r : Site l → ℝ, r = fun x => Real.sqrt (1 + (u x).im) := ⟨_, rfl⟩
  have hr' : ∀ x, 0 < r x := fun x => by rw [hrdef]; exact hr x
  have hy' : ∀ a, d'.y a = d.y a * r a ^ 2 := fun a => by
    have h1 : 0 < 1 + (u a).im := Real.sqrt_pos.1 (hr a)
    have h2 : d'.y a = d.y a + d.y a * (u a).im := by
      rw [RespData.y, hν]
      simp only [Complex.add_im, Complex.im_ofReal_mul]
      rfl
    rw [h2, hrdef]
    simp only [Real.sq_sqrt h1.le]
    ring
  have hβ : 0 < d.β := hd.2.1
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  refine ⟨F, r, hr', fun x => by rw [hrdef]; exact hrζ x, hF, fun a => ?_, fun w => ?_⟩
  · rw [RespData.mass, RespData.mass, RespData.h, RespData.h, hm, hβ', hy']
    ring
  have hRinv : ∀ x, r x * jumpRinv d' x = jumpRinv d x := fun x => by
    have h1 : Real.sqrt (d'.β * d'.y x) = Real.sqrt (d.β * d.y x) * r x := by
      rw [hβ', hy', ← mul_assoc, Real.sqrt_mul (mul_pos hβ (hy x)).le, Real.sqrt_sq (hr' x).le]
    have h2 := (hr' x).ne'
    have h3 : Real.sqrt (d.β * d.y x) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
    rw [jumpRinv, jumpRinv, h1]
    field_simp
  have hD : diagonal (fun x => (r x : ℂ)) * diagonal (fun x => (jumpRinv d' x : ℂ)) =
      diagonal fun x => (jumpRinv d x : ℂ) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, hRinv]
  have hRG : Rmat d' * d'.G = diagonal (fun x => (r x : ℂ)) *
      (d.C + (dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d)).map Complex.ofReal) * diagonal (fun x => (jumpRinv d x : ℂ)) := by
    rw [listSphere_RG d' hd'.2.1 hd'.2.2.1, hC, ← hD, hrdef]
    simp only [Matrix.mul_assoc]
  have hz : diagonal (fun x => (jumpRinv d x : ℂ)) *ᵥ (fun a => (w a : ℂ)) =
      fun a => ((jumpRinv d a * w a : ℝ) : ℂ) := by
    funext a
    rw [mulVec_diagonal, Complex.ofReal_mul]
  funext a
  rw [hRG, listSphere_RG d hβ hy, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hz,
    mulVec_diagonal, add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The fourth norm of `|C|^{.51}g` from the mixed norm of `|C|`. -/
private theorem listSphere_kernel (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hL : (realL d).IsSymm)
    {T : ℝ} (hmix : MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal) T)
    (g : Site l → ℂ) :
    fourthC d.mass ((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ g) ≤
      T ^ 2 * (∑ a, ‖g a‖ ^ 2) ^ 2 := by
  obtain ⟨H, hH⟩ : ∃ H, H = (dpow 0.51 (realL d)).map Complex.ofReal := ⟨_, rfl⟩
  have hHH : Hᴴ = H := by rw [hH]; exact (listSphere_half hL g).1
  obtain ⟨y, hy⟩ : ∃ y, y = H *ᵥ g := ⟨_, rfl⟩
  rw [← hH, ← hy]
  obtain ⟨F, hF⟩ : ∃ F, F = fourthC d.mass y := ⟨_, rfl⟩
  rw [← hF]
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hS : 0 ≤ ∑ a, ‖g a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℂ, z = fun a => ((‖y a‖ ^ 2 / d.mass a : ℝ) : ℂ) * y a :=
    ⟨_, rfl⟩
  have h1 : star z ⬝ᵥ y = (F : ℂ) := by
    rw [hF, fourthC, Complex.ofReal_sum, hz]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (starRingEnd ℂ) (((‖y a‖ ^ 2 / d.mass a : ℝ) : ℂ) * y a) * y a =
      ((‖y a‖ ^ 4 / d.mass a : ℝ) : ℂ)
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
    push_cast
    ring
  have h2 : ∑ a, d.mass a ^ (1 / 3 : ℝ) * ‖z a‖ ^ (4 / 3 : ℝ) = F := by
    rw [hF, fourthC]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hn : ‖z a‖ = ‖y a‖ ^ 3 / d.mass a := by
      rw [hz]
      change ‖((‖y a‖ ^ 2 / d.mass a : ℝ) : ℂ) * y a‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hc a).le)]
      ring
    have h3 : (‖y a‖ ^ 3) ^ (4 / 3 : ℝ) = ‖y a‖ ^ 4 := by
      rw [← Real.rpow_natCast ‖y a‖ 3, ← Real.rpow_mul (norm_nonneg _),
        show ((3 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4 : d.mass a ^ (4 / 3 : ℝ) = d.mass a ^ (1 / 3 : ℝ) * d.mass a := by
      rw [← Real.rpow_add_one (hc a).ne']
      norm_num
    have h5 : d.mass a ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hc a) _).ne'
    have h6 := (hc a).ne'
    rw [hn, Real.div_rpow (by positivity) (hc a).le, h3, h4]
    field_simp
  have h3 : wNorm (4 / 3) d.mass z ^ 4 = F ^ 3 := by
    rw [Anderson2D.Unif.dynGenF_wNorm43_pow _ hc, h2]
  have h4 : ∑ a, ‖(H *ᵥ z) a‖ ^ 2 ≤ T * wNorm (4 / 3) d.mass z ^ 2 := by
    rw [hH]
    refine (listSphere_half hL z).2.2.1.trans
      ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    simp only [norm_mul, Pi.star_apply, norm_star]
    refine (Anderson2D.Unif.dynGenF_holder _ hc z _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmix z)
      (Anderson2D.Unif.dynGenF_wNorm43_nonneg _ hc _)).trans_eq ?_
    ring
  have h5 : F ^ 2 ≤ T * wNorm (4 / 3) d.mass z ^ 2 * ∑ a, ‖g a‖ ^ 2 := by
    have e : star z ⬝ᵥ y = star (H *ᵥ z) ⬝ᵥ g := by
      rw [star_mulVec, ← dotProduct_mulVec, hHH, ← hy]
    have h := listSphere_inner (H *ᵥ z) g
    rw [← e, h1, Complex.norm_real, Real.norm_of_nonneg hF0] at h
    exact h.trans (mul_le_mul_of_nonneg_right h4 hS)
  rcases hF0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h6 := pow_le_pow_left₀ (sq_nonneg F) h5 2
  have e : (T * wNorm (4 / 3) d.mass z ^ 2 * ∑ a, ‖g a‖ ^ 2) ^ 2 =
      T ^ 2 * wNorm (4 / 3) d.mass z ^ 4 * (∑ a, ‖g a‖ ^ 2) ^ 2 := by ring
  rw [e, h3] at h6
  refine le_of_mul_le_mul_right ?_ (pow_pos h0 3)
  calc F * F ^ 3 = (F ^ 2) ^ 2 := by ring
    _ ≤ T ^ 2 * F ^ 3 * (∑ a, ‖g a‖ ^ 2) ^ 2 := h6
    _ = T ^ 2 * (∑ a, ‖g a‖ ^ 2) ^ 2 * F ^ 3 := by ring

/-- `‖x + e‖² ≥ (1 − a)‖x‖² − ‖e‖²/a`. -/
private theorem listSphere_young (x e : ℂ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (1 - a) * ‖x‖ ^ 2 - ‖e‖ ^ 2 / a ≤ ‖x + e‖ ^ 2 := by
  have h : ‖x‖ - ‖e‖ ≤ ‖x + e‖ := by
    have := norm_sub_norm_le x (-e)
    rwa [norm_neg, sub_neg_eq_add] at this
  rcases le_total ‖e‖ ‖x‖ with hle | hle
  · have h2 := pow_le_pow_left₀ (sub_nonneg.2 hle) h 2
    have h3 : 0 ≤ (a * ‖x‖ - ‖e‖) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
    have e1 : (a * ‖x‖ - ‖e‖) ^ 2 / a = a * ‖x‖ ^ 2 - 2 * ‖x‖ * ‖e‖ + ‖e‖ ^ 2 / a := by
      field_simp
      ring
    nlinarith [sq_nonneg ‖e‖]
  · have h2 : ‖x‖ ^ 2 ≤ ‖e‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h3 : ‖e‖ ^ 2 ≤ ‖e‖ ^ 2 / a := by
      rw [le_div_iff₀ ha]
      nlinarith [sq_nonneg ‖e‖]
    nlinarith [sq_nonneg ‖x + e‖, sq_nonneg ‖x‖]

/-- `(x + u)⁴ ≤ 1.05x⁴ + Cu⁴`, at `C = 62³`. -/
private theorem listSphere_pow4 (x e : ℂ) :
    ‖x + e‖ ^ 4 ≤ 1.05 * ‖x‖ ^ 4 + 238328 * ‖e‖ ^ 4 := by
  have h2 : (‖x‖ + ‖e‖) ^ 4 ≤ (62 / 61) ^ 3 * ‖x‖ ^ 4 + 62 ^ 3 * ‖e‖ ^ 4 := by
    have hx : 62 / 61 * ‖x‖ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have he : 62 * ‖e‖ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have h := (convexOn_pow (𝕜 := ℝ) 4).2 hx he (show (0 : ℝ) ≤ 61 / 62 by norm_num)
      (show (0 : ℝ) ≤ 1 / 62 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    have e1 : (61 : ℝ) / 62 * (62 / 61 * ‖x‖) + 1 / 62 * (62 * ‖e‖) = ‖x‖ + ‖e‖ := by ring
    have e2 : (61 : ℝ) / 62 * (62 / 61 * ‖x‖) ^ 4 + 1 / 62 * (62 * ‖e‖) ^ 4 =
        (62 / 61) ^ 3 * ‖x‖ ^ 4 + 62 ^ 3 * ‖e‖ ^ 4 := by ring
    rwa [e1, e2] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x e) 4).trans (h2.trans ?_)
  refine add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (le_of_eq (by norm_num))

/-! ### The restriction of a source -/

/-- The restriction `q.2·1_{[0,τ]}(HᵀFH)`, `H = R⁻¹S`: an orthogonal projection below that of the
source, at most `M/τ` directions lost when `tr HᵀFH ≤ M`, and `⟨Hw, FHw⟩ ≤ τ‖w‖²` on its range
(§20.2 [sub:closure-4]). -/
private theorem listSphere_restrict {l kk : ℕ} [NeZero l] (d : RespData l)
    {F : Matrix (Site l) (Site l) ℝ} (hF : F.PosSemidef) {τ M : ℝ} (hτ : 0 < τ) (q : Src l kk)
    (hP : IsOrthProj q.2) (hSP : q.1 * q.2 = q.1)
    (htr : ((diagonal (jumpRinv d) * q.1)ᵀ * F * (diagonal (jumpRinv d) * q.1)).trace ≤ M)
    {P : Matrix (Fin kk) (Fin kk) ℝ}
    (hPdef : P = q.2 * lowProj τ ((diagonal (jumpRinv d) * q.1)ᵀ * F *
      (diagonal (jumpRinv d) * q.1))) :
    IsOrthProj P ∧ q.2 * P = P ∧ (q.2.rank : ℝ) - M / τ ≤ P.rank ∧
      ∀ w : Fin kk → ℝ, P *ᵥ w = w →
        ((diagonal (jumpRinv d) * q.1) *ᵥ w) ⬝ᵥ (F *ᵥ ((diagonal (jumpRinv d) * q.1) *ᵥ w)) ≤
          τ * ∑ j, w j ^ 2 := by
  obtain ⟨H, hH⟩ : ∃ H, H = diagonal (jumpRinv d) * q.1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Hᵀ * F * H := ⟨_, rfl⟩
  rw [← hH] at htr hPdef ⊢
  rw [← hA] at htr hPdef
  have hApsd : A.PosSemidef := by
    have h := hF.conjTranspose_mul_mul_same H
    rwa [conjTranspose_eq_transpose_of_trivial, ← hA] at h
  have hAs : Aᵀ = A := by
    have h := hApsd.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨E, hE⟩ : ∃ E, E = lowProj τ A := ⟨_, rfl⟩
  rw [← hE] at hPdef
  obtain ⟨hEs, hEE, hErank, hEquad⟩ := lowProj_spec hApsd hτ
  rw [← hE] at hEs hEE hErank hEquad
  have hAP : A * q.2 = A := by
    have h : H * q.2 = H := by rw [hH, Matrix.mul_assoc, hSP]
    rw [hA, Matrix.mul_assoc _ H, h]
  have hPA : q.2 * A = A := by
    have h := congrArg Matrix.transpose hAP
    rwa [transpose_mul, hAs, hP.1.eq] at h
  have hcomm : E * q.2 = q.2 * E := by
    have h : Commute A q.2 := hAP.trans hPA.symm
    rw [hE]
    exact (h.cfc_real _).eq
  have hEP : E * (q.2 * E) = q.2 * E := by
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hEE]
  have h0P : q.2 * (q.2 * E) = q.2 * E := by rw [← Matrix.mul_assoc, hP.2]
  rw [hPdef]
  refine ⟨⟨?_, ?_⟩, h0P, ?_, fun w hw => ?_⟩
  · rw [IsSymm, transpose_mul, hEs.eq, hP.1.eq, hcomm]
  · rw [Matrix.mul_assoc, hEP, h0P]
  · have h1 : q.2 = q.2 * E + q.2 * (1 - E) := by
      rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have h2 : q.2.rank ≤ (q.2 * E).rank + (1 - E).rank := by
      have h := listSphere_rank (q.2 * E) (q.2 * (1 - E))
      rw [← h1] at h
      exact h.trans (Nat.add_le_add_left (rank_mul_le_right _ _) _)
    have h3 : ((1 - E).rank : ℝ) ≤ M / τ := by
      rw [le_div_iff₀ hτ, mul_comm]
      exact hErank.trans htr
    have h4 : (q.2.rank : ℝ) ≤ (q.2 * E).rank + (1 - E).rank := by exact_mod_cast h2
    linarith
  · have hEw : E *ᵥ w = w := by
      calc E *ᵥ w = E *ᵥ ((q.2 * E) *ᵥ w) := by rw [hw]
        _ = (q.2 * E) *ᵥ w := by rw [mulVec_mulVec, hEP]
        _ = w := hw
    have e1 : (H *ᵥ w) ⬝ᵥ (F *ᵥ (H *ᵥ w)) = w ⬝ᵥ (A *ᵥ w) := by
      rw [hA, listSphere_gramForm]
    have e2 : w ⬝ᵥ ((E * A * E) *ᵥ w) = w ⬝ᵥ (A *ᵥ w) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hEw, dotProduct_mulVec, ← mulVec_transpose,
        hEs.eq, hEw]
    rw [e1, ← e2]
    exact hEquad w

/-- The fourth bound of (20.3) [eq:L2] on the whole sphere of a restricted source: if `|C|` has the
mixed norm `t` and `⟨Hw, |C|Hw⟩ ≤ τ‖w‖²` on the range of `P`, the fourth constant is `(tτ)²`. -/
private theorem listSphere_fourth {l kk : ℕ} [NeZero l] (d : RespData l) (hroot : SrcRoot d)
    (hunit : IsUnit d.C.det) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hmix : MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal) t) (q : Src l kk)
    (P : Matrix (Fin kk) (Fin kk) ℝ) (hPP : P * P = P)
    (hquad : ∀ w : Fin kk → ℝ, P *ᵥ w = w →
      ((diagonal (jumpRinv d) * q.1) *ᵥ w) ⬝ᵥ
          (dpow 1 (realL d) *ᵥ ((diagonal (jumpRinv d) * q.1) *ᵥ w)) ≤ τ * ∑ j, w j ^ 2) :
    DirFourth d ((t * τ) ^ 2) (q.1 * P, P) := by
  intro v
  have hm : 0 < d.m := hroot.1
  have hβ : 0 < d.β := hroot.2.1
  have hy0 : ∀ x, 0 < d.y x := hroot.2.2.1
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos (div_pos hβ hm) (pow_pos (hy0 a) 2)
  obtain ⟨F, hF⟩ : ∃ F, F = dpow 1 (realL d) := ⟨_, rfl⟩
  rw [← hF] at hmix hquad
  obtain ⟨V, lam, -, hfun, -, hC, -⟩ := listSphere_state d hroot hunit
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun i => (1 + lam i ^ 2) ^ (-(1 : ℝ) / 2) := ⟨_, rfl⟩
  have hFc : F.map Complex.ofReal = V * diagonal (fun i => (f i : ℂ)) * Vᴴ := by
    rw [hF, hf]
    exact hfun _
  have hμ : ∀ i, ‖((lam i : ℂ) - Complex.I)⁻¹‖ ≤ f i := fun i => le_of_eq (by
    have h1 : ‖(lam i : ℂ) - Complex.I‖ = Real.sqrt (1 + lam i ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp
      ring
    rw [norm_inv, h1, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), hf]
    norm_num)
  obtain ⟨w, hw⟩ : ∃ w : Fin kk → ℝ, w = P *ᵥ v := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = diagonal (jumpRinv d) * q.1 := ⟨_, rfl⟩
  rw [← hH] at hquad
  obtain ⟨h, hh⟩ : ∃ h : Site l → ℝ, h = H *ᵥ w := ⟨_, rfl⟩
  change Fq d (colVec (q.1 * P) v) ≤ (t * τ) ^ 2 * (∑ j, (P *ᵥ v) j ^ 2) ^ 2
  rw [← hw]
  have hvec : (Rmat d * d.G) *ᵥ colVec (q.1 * P) v = d.C *ᵥ (fun a => (h a : ℂ)) := by
    have hCR : d.C * diagonal (fun x => (jumpRinv d x : ℂ)) = Rmat d * d.G :=
      (listSphere_RG d hβ hy0).symm
    rw [← hCR, ← mulVec_mulVec]
    congr 1
    funext a
    rw [mulVec_diagonal, colVec, ← Complex.ofReal_mul]
    congr 1
    rw [← mulVec_mulVec v q.1 P, ← hw, hh, hH,
      ← mulVec_mulVec w (diagonal (jumpRinv d)) q.1, mulVec_diagonal]
  have hPw : P *ᵥ w = w := by rw [hw, mulVec_mulVec, hPP]
  have hwAw : h ⬝ᵥ (F *ᵥ h) ≤ τ * ∑ j, w j ^ 2 := by
    rw [hh]
    exact hquad w hPw
  have hqh : ∑ i, f i * ‖(Vᴴ *ᵥ fun a => (h a : ℂ)) i‖ ^ 2 = h ⬝ᵥ (F *ᵥ h) := by
    have e : star (fun a => (h a : ℂ)) ⬝ᵥ (F.map Complex.ofReal *ᵥ fun a => (h a : ℂ)) =
        ((h ⬝ᵥ (F *ᵥ h) : ℝ) : ℂ) := listSphere_real F h
    rw [← listSphere_quad, ← hFc, e, Complex.ofReal_re]
  have hqu : ∀ u : Site l → ℂ, ∑ i, f i * ‖(Vᴴ *ᵥ u) i‖ ^ 2 ≤
      t * wNorm (4 / 3) d.mass u ^ 2 := by
    intro u
    rw [← listSphere_quad, ← hFc]
    refine (Complex.re_le_norm _).trans ((listSphere_holder hc u _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (hmix u) (listSphere_wnn hc _ _)).trans_eq ?_
    ring
  have hS : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hK : wNorm 4 d.mass (d.C *ᵥ fun a => (h a : ℂ)) ≤
      Real.sqrt (t * (τ * ∑ j, w j ^ 2)) := by
    refine listSphere_dual hc _ (Real.sqrt_nonneg _) fun u => ?_
    rw [hC]
    refine (listSphere_cs V _ f hμ u _).trans ?_
    rw [hqh]
    refine (mul_le_mul (Real.sqrt_le_sqrt (hqu u)) (Real.sqrt_le_sqrt hwAw)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul ht, Real.sqrt_sq (listSphere_wnn hc _ _), Real.sqrt_mul ht]
    ring
  have hF0 : 0 ≤ fourthC d.mass (d.C *ᵥ fun a => (h a : ℂ)) :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have e4 : fourthC d.mass (d.C *ᵥ fun a => (h a : ℂ)) =
      wNorm 4 d.mass (d.C *ᵥ fun a => (h a : ℂ)) ^ 4 := by
    rw [listSphere_four, ← Real.rpow_natCast, ← Real.rpow_mul hF0]
    norm_num
  rw [Fq, hvec, e4]
  refine (pow_le_pow_left₀ (listSphere_wnn hc _ _) hK 4).trans_eq ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (mul_nonneg ht (mul_nonneg hτ hS))]
  ring


/-! ### The two bounds of `|C|` -/

/-- The diagonal and mixed bounds of `|C|` from the two passive bounds of (20.3) [eq:L2] and
`‖C⁻¹‖ ≤ T ≤ 2^J`: the dyadic sum over the widths `2^j`, `j ≤ J`. -/
private theorem listSphere_bounds {l : ℕ} [NeZero l] (d : RespData l) {Cst T 𝔟 K : ℝ} {J : ℕ}
    (hC : 0 ≤ Cst) (h𝔟 : 0 ≤ 𝔟) (hroot : SrcRoot d) (hunit : IsUnit d.C.det)
    (hop : OpNormLe d.C⁻¹ T) (hT : 0 ≤ T) (hJ : T ≤ 2 ^ J) (hcount : 5 * ((J : ℝ) + 1) ≤ K)
    (hdiag : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ Cst)
    (hmix : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (Cst * 𝔟 ^ (3 * aExp))) :
    (∀ x, dpow 1 (realL d) x x ≤ K * Cst * jumpW d x) ∧
      MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal) (K * Cst * 𝔟 ^ (3 * aExp)) := by
  have hm : 0 < d.m := hroot.1
  have hc : ∀ a, 0 < d.mass a := fun a =>
    mul_pos (div_pos hroot.2.1 hm) (pow_pos (hroot.2.2.1 a) 2)
  have hw : ∀ x, d.m * d.mass x = jumpW d x := fun x => by
    rw [RespData.mass, RespData.h, jumpW]
    field_simp
  obtain ⟨V, lam, hV1, hfun, hCinv, -, hN⟩ := listSphere_state d hroot hunit
  have hK0 : 0 ≤ K := le_trans (by positivity) hcount
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun i => (1 + lam i ^ 2) ^ (-(1 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Site l → ℝ, g = fun j i => 2 ^ j / (lam i ^ 2 + (2 ^ j) ^ 2) :=
    ⟨_, rfl⟩
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    rw [hf]
    exact Real.rpow_nonneg (by positivity) _
  have hF : (dpow 1 (realL d)).map Complex.ofReal =
      V * diagonal (fun i => (f i : ℂ)) * Vᴴ := by
    rw [hf]
    exact hfun _
  have hfg : ∀ i, f i ≤ 5 * ∑ j ∈ Finset.range (J + 1), g j i := fun i => by
    rw [hf, hg]
    exact listSphere_dyad _ _ ((listSphere_eig hV1 hCinv hT hop i).trans hJ)
  have hquad : ∀ z : Site l → ℂ, ∑ i, f i * ‖(Vᴴ *ᵥ z) i‖ ^ 2 ≤
      5 * ∑ j ∈ Finset.range (J + 1), (star z ⬝ᵥ (passiveN d.C (2 ^ j) *ᵥ z)).re := by
    intro z
    have e : ∀ j : ℕ, (star z ⬝ᵥ (passiveN d.C (2 ^ j) *ᵥ z)).re =
        ∑ i, g j i * ‖(Vᴴ *ᵥ z) i‖ ^ 2 := fun j => by
      rw [hN _ (by positivity), hg]
      exact listSphere_quad V (fun i => 2 ^ j / (lam i ^ 2 + (2 ^ j) ^ 2)) z
    simp only [e]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfg i) (sq_nonneg _)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have hW : 0 ≤ jumpW d x := by
      rw [← hw x]
      exact (mul_pos hm (hc x)).le
    have e1 : ∀ M : Matrix (Site l) (Site l) ℂ,
        star (Pi.single x (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single x 1) = M x x := fun M => by
      simp [dotProduct, mulVec, Pi.single_apply]
    have e2 : ∑ i, f i * ‖(Vᴴ *ᵥ Pi.single x 1) i‖ ^ 2 = dpow 1 (realL d) x x := by
      rw [← listSphere_quad, ← hF, e1, map_apply, Complex.ofReal_re]
    have h2 : ∀ j ∈ Finset.range (J + 1),
        (star (Pi.single x (1 : ℂ)) ⬝ᵥ (passiveN d.C (2 ^ j) *ᵥ Pi.single x 1)).re ≤
          Cst * jumpW d x := by
      intro j _
      rw [e1, ← hw x]
      have h := hdiag (2 ^ j) (one_le_pow₀ one_le_two) x
      rwa [div_le_iff₀ (mul_pos hm (hc x))] at h
    have h1 := hquad (Pi.single x 1)
    rw [e2] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by norm_num)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcount (mul_nonneg hC hW)]
  · have hs0 : 0 ≤ Cst * 𝔟 ^ (3 * aExp) := mul_nonneg hC (Real.rpow_nonneg h𝔟 _)
    have hT0 : 0 ≤ K * Cst * 𝔟 ^ (3 * aExp) :=
      mul_nonneg (mul_nonneg hK0 hC) (Real.rpow_nonneg h𝔟 _)
    have hq : ∀ z : Site l → ℂ, ∑ i, f i * ‖(Vᴴ *ᵥ z) i‖ ^ 2 ≤
        K * Cst * 𝔟 ^ (3 * aExp) * wNorm (4 / 3) d.mass z ^ 2 := by
      intro z
      have h2 : ∀ j ∈ Finset.range (J + 1), (star z ⬝ᵥ (passiveN d.C (2 ^ j) *ᵥ z)).re ≤
          Cst * 𝔟 ^ (3 * aExp) * wNorm (4 / 3) d.mass z ^ 2 := by
        intro j _
        refine (Complex.re_le_norm _).trans ((listSphere_holder hc z _).trans ?_)
        refine (mul_le_mul_of_nonneg_left (hmix _ (one_le_pow₀ one_le_two) z)
          (listSphere_wnn hc _ _)).trans_eq ?_
        ring
      refine (hquad z).trans
        ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by norm_num)).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hcount
        (mul_nonneg hs0 (sq_nonneg (wNorm (4 / 3) d.mass z)))]
    refine listSphere_dual hc _ (mul_nonneg hT0 (listSphere_wnn hc _ _)) fun z => ?_
    rw [hF]
    refine (listSphere_cs V _ f (fun i => ?_) z x).trans ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (hf0 i)]
    refine (mul_le_mul (Real.sqrt_le_sqrt (hq z)) (Real.sqrt_le_sqrt (hq x))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hT0, Real.sqrt_mul hT0, Real.sqrt_sq (listSphere_wnn hc _ _),
      Real.sqrt_sq (listSphere_wnn hc _ _), mul_mul_mul_comm, Real.mul_self_sqrt hT0]
    ring


/-! ### The correction and the normalization -/

/-- A late join of §20.2 [sub:closure-4] from the restriction `srcCut`, the sandwich form (20.1)
[eq:W23], the mixed norm `T` of `|C|` and the numerical conditions on the errors `a`, `ζ`, `ε`
and the cut `τ`: the Gram, the norm of the source and the fourth constant after the join. -/
private theorem listSphere_core {l kk : ℕ} [NeZero l] (d d' : RespData l) {T τ ε ζ a b f : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (ha' : a ≤ 1 / 400) (hζ : ζ ≤ a ^ 2)
    (hετ : ε ^ 2 * τ ≤ ζ ^ 2) (hη : T * ζ ^ 2 ≤ 1 / 625)
    (hd : SrcRoot d) (hd' : SrcRoot d') (hj : JumpSand d d' ε ζ)
    (hmix : MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal) T)
    (S₀ : Matrix (Site l) (Fin kk) ℝ) (q : Src l kk) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hq : ListSrc S₀ b q)
    (hgram : ∀ v : Fin kk → ℝ, |Rq d (colVec q.1 v) - ∑ j, (q.2 *ᵥ v) j ^ 2| ≤
      3 * a * ∑ j, (q.2 *ᵥ v) j ^ 2)
    (hfour : DirFourth d f q)
    (hPo : IsOrthProj (srcCut τ d q)) (h0P : q.2 * srcCut τ d q = srcCut τ d q)
    (hcut : ∀ w : Fin kk → ℝ, srcCut τ d q *ᵥ w = w →
      ∑ s, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ
          fun a => ((jumpRinv d a * (q.1 *ᵥ w) a : ℝ) : ℂ)) s‖ ^ 2 ≤ τ * ∑ j, w j ^ 2) :
    ListSrc S₀ (b * (1 + 8 * a)) (srcJoin τ d d' q) ∧
      srcGram d' (srcJoin τ d d' q).1 = (srcJoin τ d d' q).2 ∧
      (srcJoin τ d d' q).2 = srcCut τ d q ∧
      DirFourth d' (1.1 * f + 1) (srcJoin τ d d' q) := by
  obtain ⟨F, r, hr, hrζ, hF, hmass, hout⟩ := listSphere_out hd hd' hj
  obtain ⟨-, B, hqB, hBP0, hBnorm⟩ := hq
  obtain ⟨P, hPdef⟩ : ∃ P, P = srcCut τ d q := ⟨_, rfl⟩
  rw [← hPdef] at hPo h0P hcut
  have hζ0 : 0 ≤ ζ := (abs_nonneg _).trans (hrζ 0)
  have ha2 : a ^ 2 ≤ 1 / 160000 := by
    have := pow_le_pow_left₀ ha.le ha' 2
    norm_num at this ⊢
    exact this
  have hζ1 : ζ ≤ 1 := hζ.trans (ha2.trans (by norm_num))
  have hm := hd.1
  have hβ := hd.2.1
  have hy0 := hd.2.2.1
  have hL := hd.2.2.2.2.1
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy0 x) 2)
  obtain ⟨H, hH⟩ : ∃ H, H = (dpow 0.51 (realL d)).map Complex.ofReal := ⟨_, rfl⟩
  -- the state after the correction on a direction that is kept
  have key : ∀ w : Fin kk → ℝ, P *ᵥ w = w → ∃ e : Site l → ℂ,
      Fq d' (colVec q.1 w) = fourthC d.mass ((Rmat d * d.G) *ᵥ colVec q.1 w + e) ∧
      (1 - ζ) ^ 2 * ∑ s, ‖((Rmat d * d.G) *ᵥ colVec q.1 w) s + e s‖ ^ 2 ≤
        Rq d' (colVec q.1 w) ∧
      ∑ s, ‖e s‖ ^ 2 ≤ ζ ^ 2 * ∑ j, w j ^ 2 ∧
      fourthC d.mass e ≤ (T * ζ ^ 2) ^ 2 * (∑ j, w j ^ 2) ^ 2 := by
    intro w hw
    obtain ⟨zc, hzc⟩ : ∃ zc : Site l → ℂ,
        zc = fun a => ((jumpRinv d a * (q.1 *ᵥ w) a : ℝ) : ℂ) := ⟨_, rfl⟩
    have hO : (Rmat d' * d'.G) *ᵥ colVec q.1 w = fun s => (r s : ℂ) *
        (((Rmat d * d.G) *ᵥ colVec q.1 w) s + (H *ᵥ (F *ᵥ (H *ᵥ zc))) s) := by
      rw [hzc, hH]
      exact hout (q.1 *ᵥ w)
    have hS : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hhz : ∑ s, ‖(H *ᵥ zc) s‖ ^ 2 ≤ τ * ∑ j, w j ^ 2 := by
      rw [hzc, hH]
      exact hcut w hw
    have hFg : ∑ s, ‖(F *ᵥ (H *ᵥ zc)) s‖ ^ 2 ≤ ζ ^ 2 * ∑ j, w j ^ 2 := by
      refine (hF _).trans ((mul_le_mul_of_nonneg_left hhz (sq_nonneg ε)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hετ hS
    refine ⟨H *ᵥ (F *ᵥ (H *ᵥ zc)), ?_, ?_, ?_, ?_⟩
    · rw [Fq, hO, fourthC, fourthC]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hmass, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr s).le, mul_pow,
        Pi.add_apply, mul_comm (d.mass s), mul_div_mul_left _ _ (pow_ne_zero 4 (hr s).ne')]
    · rw [Rq, hO, l2sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr s).le, mul_pow]
      have h1 : 1 - ζ ≤ r s := by
        have := (abs_le.1 (hrζ s)).1
        linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 hζ1) h1 2) (sq_nonneg _)
    · refine le_trans ?_ hFg
      rw [hH]
      exact (listSphere_half hL _).2.2.2
    · have h := listSphere_kernel d hc hL hmix (F *ᵥ (H *ᵥ zc))
      rw [← hH] at h
      refine h.trans ?_
      have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun s _ => sq_nonneg _) hFg 2
      refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg T)).trans_eq ?_
      ring
  -- the Gram after the correction
  obtain ⟨hGs, hward⟩ := listSphere_ward d' hd'
  obtain ⟨A, hA⟩ : ∃ A, A = srcGram d' (q.1 * P) := ⟨_, rfl⟩
  have hA' : A = P * srcGram d' q.1 * P := by
    rw [hA]
    simp only [srcGram, transpose_mul, hPo.1.eq, Matrix.mul_assoc]
  have hGrs : (srcGram d' q.1).IsSymm := by
    rw [IsSymm, srcGram, transpose_mul, transpose_mul, transpose_transpose, hGs.eq,
      Matrix.mul_assoc]
  have hAs : A.IsSymm := by
    rw [IsSymm, hA', transpose_mul, transpose_mul, hPo.1.eq, hGrs.eq, Matrix.mul_assoc]
  have hPA : P * A = A := by rw [hA', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPo.2]
  have hc8 : (0 : ℝ) < (1 + 8 * a)⁻¹ := by positivity
  have hlow : ∀ v : Fin kk → ℝ, (1 + 8 * a)⁻¹ * ∑ j, (P *ᵥ v) j ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u, u = P *ᵥ v := ⟨_, rfl⟩
    have hPu : P *ᵥ u = u := by rw [hu, mulVec_mulVec, hPo.2]
    have hqu : q.2 *ᵥ u = u := by rw [hu, mulVec_mulVec, h0P]
    have hform : v ⬝ᵥ (A *ᵥ v) = Rq d' (colVec q.1 u) := by
      have e : (q.1 * P) *ᵥ v = q.1 *ᵥ u := by rw [hu, mulVec_mulVec]
      rw [hA, srcGram, listSphere_gramForm, e, hward]
      rfl
    rw [hform, ← hu]
    obtain ⟨e, -, h2, h3, -⟩ := key u hPu
    have hS : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hx : (1 - 3 * a) * ∑ j, u j ^ 2 ≤
        ∑ s, ‖((Rmat d * d.G) *ᵥ colVec q.1 u) s‖ ^ 2 := by
      have h := (abs_le.1 (hgram u)).1
      rw [hqu, Rq, l2sq] at h
      linarith
    have ha1 : a ≤ 1 := ha'.trans (by norm_num)
    have hsum : (1 - a) * (∑ s, ‖((Rmat d * d.G) *ᵥ colVec q.1 u) s‖ ^ 2) -
        (∑ s, ‖e s‖ ^ 2) / a ≤
        ∑ s, ‖((Rmat d * d.G) *ᵥ colVec q.1 u) s + e s‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun s _ => listSphere_young _ _ ha ha1
    have he : (∑ s, ‖e s‖ ^ 2) / a ≤ a ^ 3 * ∑ j, u j ^ 2 := by
      rw [div_le_iff₀ ha]
      have h4 : ζ ^ 2 ≤ (a ^ 2) ^ 2 := pow_le_pow_left₀ hζ0 hζ 2
      exact h3.trans ((mul_le_mul_of_nonneg_right h4 hS).trans_eq (by ring))
    have hmid : (1 - 4 * a) * ∑ j, u j ^ 2 ≤
        ∑ s, ‖((Rmat d * d.G) *ᵥ colVec q.1 u) s + e s‖ ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ha1)
      have h6 : 0 ≤ (3 * a ^ 2 - a ^ 3) * ∑ j, u j ^ 2 := by
        refine mul_nonneg ?_ hS
        have := mul_nonneg (sq_nonneg a) (show (0 : ℝ) ≤ 3 - a by linarith)
        nlinarith
      nlinarith
    have hζ2 : 1 - 2 * a ^ 2 ≤ (1 - ζ) ^ 2 := by nlinarith [sq_nonneg ζ]
    have hnum : (1 + 8 * a)⁻¹ ≤ (1 - 2 * a ^ 2) * (1 - 4 * a) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h7 : a * (34 * a) ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith) ha.le
      have h8 : a ^ 3 ≤ a * (1 / 160000) := by
        have := mul_le_mul_of_nonneg_left ha2 ha.le
        nlinarith
      nlinarith [pow_nonneg ha.le 4]
    have h14 : 0 ≤ 1 - 4 * a := by linarith
    calc (1 + 8 * a)⁻¹ * ∑ j, u j ^ 2
        ≤ (1 - 2 * a ^ 2) * (1 - 4 * a) * ∑ j, u j ^ 2 := mul_le_mul_of_nonneg_right hnum hS
      _ ≤ (1 - ζ) ^ 2 * ((1 - 4 * a) * ∑ j, u j ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hζ2 (mul_nonneg h14 hS)
      _ ≤ (1 - ζ) ^ 2 * ∑ s, ‖((Rmat d * d.G) *ᵥ colVec q.1 u) s + e s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hmid (sq_nonneg _)
      _ ≤ Rq d' (colVec q.1 u) := h2
  -- the normalization
  obtain ⟨N, hN⟩ : ∃ N, N = srcNorm A P := ⟨_, rfl⟩
  have hspec := srcNorm_spec hAs hPo hPA hc8 hlow
  rw [← hN] at hspec
  obtain ⟨hNs, hPN, hNAN, hNn⟩ := hspec
  have hNP : N * P = N := by
    have h := congrArg Matrix.transpose hPN
    rwa [transpose_mul, hNs.eq, hPo.1.eq] at h
  have hq' : srcJoin τ d d' q = (q.1 * P * N, P) := by
    rw [hN, hA, hPdef]
    rfl
  have hNle : ∀ v : Fin kk → ℝ, ∑ j, (N *ᵥ v) j ^ 2 ≤ (1 + 8 * a) * ∑ j, (P *ᵥ v) j ^ 2 :=
    fun v => by
      have h := hNn (P *ᵥ v)
      rwa [mulVec_mulVec, hNP, one_div, inv_inv] at h
  have hPNv : ∀ v : Fin kk → ℝ, P *ᵥ (N *ᵥ v) = N *ᵥ v := fun v => by rw [mulVec_mulVec, hPN]
  have hcol : ∀ v : Fin kk → ℝ, (q.1 * P * N) *ᵥ v = q.1 *ᵥ (N *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hPNv]
  rw [hq']
  have hsrc : ListSrc S₀ (b * (1 + 8 * a)) (q.1 * P * N, P) := by
    refine ⟨hPo, B * P * N, ?_, ?_, fun v => ?_⟩
    · change q.1 * P * N = S₀ * (B * P * N)
      rw [hqB]
      simp only [Matrix.mul_assoc]
    · change B * P * N * P = B * P * N
      rw [Matrix.mul_assoc (B * P) N P, hNP]
    · have e : (B * P * N) *ᵥ v = B *ᵥ (N *ᵥ v) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hPNv]
      rw [e, mul_assoc]
      refine (hBnorm _).trans (mul_le_mul_of_nonneg_left ?_ hb)
      exact (hNle v).trans
        (mul_le_mul_of_nonneg_left (listSphere_contract hPo.1 hPo.2 v) (by positivity))
  refine ⟨hsrc, ?_, hPdef, fun v => ?_⟩
  · change srcGram d' (q.1 * P * N) = P
    have h : srcGram d' (q.1 * P * N) = N * A * N := by
      rw [hA]
      simp only [srcGram, transpose_mul, hNs.eq, Matrix.mul_assoc]
    rw [h, hNAN]
  · change Fq d' (colVec (q.1 * P * N) v) ≤ (1.1 * f + 1) * (∑ j, (P *ᵥ v) j ^ 2) ^ 2
    have e : colVec (q.1 * P * N) v = colVec q.1 (N *ᵥ v) := by
      unfold colVec
      rw [hcol]
    rw [e]
    obtain ⟨e', h1, -, -, h4⟩ := key (N *ᵥ v) (hPNv v)
    have hqw : q.2 *ᵥ (N *ᵥ v) = N *ᵥ v := by
      conv_lhs => rw [← hPNv v]
      rw [mulVec_mulVec, h0P, hPNv]
    have hx4 : fourthC d.mass ((Rmat d * d.G) *ᵥ colVec q.1 (N *ᵥ v)) ≤
        f * (∑ j, (N *ᵥ v) j ^ 2) ^ 2 := by
      have h := hfour (N *ᵥ v)
      rw [hqw] at h
      exact h
    have hsum : fourthC d.mass ((Rmat d * d.G) *ᵥ colVec q.1 (N *ᵥ v) + e') ≤
        1.05 * fourthC d.mass ((Rmat d * d.G) *ᵥ colVec q.1 (N *ᵥ v)) +
          238328 * fourthC d.mass e' := by
      unfold fourthC
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Pi.add_apply, mul_div_assoc', mul_div_assoc', ← add_div]
      exact div_le_div_of_nonneg_right (listSphere_pow4 _ _) (hc s).le
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, (N *ᵥ v) j ^ 2 := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ j, (P *ᵥ v) j ^ 2 := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
    have hQ0 : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
    have hSQ : S ≤ 1.02 * Q := by
      rw [hS, hQ]
      refine (hNle v).trans (mul_le_mul_of_nonneg_right ?_ (hQ ▸ hQ0))
      norm_num
      linarith
    rw [← hS] at h4 hx4
    rw [← hQ, h1]
    have hη4 : 238328 * (T * ζ ^ 2) ^ 2 ≤ 0.62 := by
      have h := pow_le_pow_left₀ (mul_nonneg hT (sq_nonneg ζ)) hη 2
      refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
      norm_num
    have h105 : 0 ≤ 1.05 * f + 0.62 := by
      have : (0 : ℝ) ≤ 1.05 * f := mul_nonneg (by norm_num) hf
      linarith [show (0 : ℝ) ≤ 0.62 by norm_num]
    calc fourthC d.mass ((Rmat d * d.G) *ᵥ colVec q.1 (N *ᵥ v) + e')
        ≤ 1.05 * (f * S ^ 2) + 238328 * ((T * ζ ^ 2) ^ 2 * S ^ 2) :=
          hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hx4 (by norm_num))
            (mul_le_mul_of_nonneg_left h4 (by norm_num)))
      _ = (1.05 * f + 238328 * (T * ζ ^ 2) ^ 2) * S ^ 2 := by ring
      _ ≤ (1.05 * f + 0.62) * (1.02 * Q) ^ 2 :=
          mul_le_mul (add_le_add le_rfl hη4) (pow_le_pow_left₀ hS0 hSQ 2) (sq_nonneg _) h105
      _ ≤ (1.1 * f + 1) * Q ^ 2 := by
          have h9 : (1.05 * f + 0.62) * 1.02 ^ 2 ≤ 1.1 * f + 1 := by
            norm_num
            linarith
          refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h9 (sq_nonneg Q))


/-! ### The state at the end of the terminal interval -/

/-- A positive solution has the form used for the joins. -/
private theorem listSphere_root {d : RespData l} (hd : RootState d) : SrcRoot d := by
  obtain ⟨hL, hC⟩ := conjPassiveCol_lap d hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  refine ⟨hm, hβ, fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]; exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- `C⁻¹ = R⁻¹G⁻¹R⁻¹`: at `1/2 ≤ y` a bound `‖G⁻¹‖ ≤ t` gives `‖C⁻¹‖ ≤ 2t/β`. -/
private theorem listSphere_inv {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 1 / 2 ≤ d.y x)
    (hdet : IsUnit d.G.det) {t : ℝ} (h : OpNormLe d.G⁻¹ t) :
    IsUnit d.C.det ∧ OpNormLe d.C⁻¹ (2 * t / d.β) := by
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [hy x]
  obtain ⟨r, hr⟩ : ∃ r : Site l → ℝ, ∀ x, r x = Real.sqrt (d.y x) := ⟨_, fun _ => rfl⟩
  have hr0 : ∀ x, 0 < r x := fun x => by rw [hr]; exact Real.sqrt_pos.2 (hy0 x)
  have hr2 : ∀ x, r x ^ 2 = d.y x := fun x => by rw [hr, Real.sq_sqrt (hy0 x).le]
  have hC : d.C = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) * d.G *
      diagonal (fun a => ((r a : ℝ) : ℂ)) := by
    ext a b
    simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply, hr]
    push_cast
    ring
  have hu1 : ∀ x, ((d.β * r x : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (mul_pos hβ (hr0 x)).ne'
  have hu2 : ∀ x, ((r x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hr0 x).ne'
  have hCdet : IsUnit d.C.det := by
    rw [hC, det_mul, det_mul, det_diagonal, det_diagonal]
    exact ((IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hu1 a)).mul hdet).mul
      (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hu2 a))
  have hCi : d.C⁻¹ = diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹) * d.G⁻¹ *
      diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have e1 : diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hu2 x))
    have e2 : diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) *
        diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hu1 x))
    rw [hC]
    calc _ = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) * (d.G *
          (diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹)) * d.G⁻¹) *
          diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e1, Matrix.mul_one, mul_nonsing_inv _ hdet, Matrix.mul_one, e2]
  refine ⟨hCdet, fun v => ?_⟩
  have hinv : ∀ x, (r x ^ 2)⁻¹ ≤ 2 := fun x => by
    rw [hr2]
    exact inv_le_of_inv_le₀ two_pos (by linarith [hy x])
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℂ, w = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) *ᵥ v :=
    ⟨_, rfl⟩
  have h1 : ∑ x, ‖w x‖ ^ 2 ≤ 2 / d.β ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hw, mulVec_diagonal, norm_mul, mul_pow, norm_inv,
      Complex.norm_of_nonneg (mul_pos hβ (hr0 x)).le]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [inv_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hinv x) (by positivity)
  have h2 : ∑ x, ‖(d.C⁻¹ *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ x, ‖(d.G⁻¹ *ᵥ w) x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hCi, ← mulVec_mulVec, ← hw, ← mulVec_mulVec, mulVec_diagonal, norm_mul, mul_pow, norm_inv,
      Complex.norm_of_nonneg (hr0 x).le, inv_pow]
    exact mul_le_mul_of_nonneg_right (hinv x) (sq_nonneg _)
  calc ∑ x, ‖(d.C⁻¹ *ᵥ v) x‖ ^ 2 ≤ 2 * (t ^ 2 * (2 / d.β ^ 2 * ∑ x, ‖v x‖ ^ 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left ((h w).trans
          (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) two_pos.le)
    _ = (2 * t / d.β) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

end Copied

/-! ### The increments of the potential on a stage -/

/-- The diagonal potential at a node as a sum of the steps before it. -/
private theorem listSphere_gridX {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) {t : ℕ} (ht : t ≤ n)
    (ω : GridSpace (Site l) n Ωs) (x : Site l) :
    gridX g γ t ω x =
      ∑ m ∈ Finset.range t, Real.sqrt (g.stepVarN γ m) * drawAt ω m x := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun m =>
      if m < t then Real.sqrt (g.stepVarN γ m) * drawAt ω m x else 0 := ⟨_, rfl⟩
  have h1 : gridX g γ t ω x = ∑ j : Fin n, F j := by
    unfold gridX
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hF, GridNodes.stepVarN, drawAt, dite_eq_left j.isLt, Fin.eta]
  rw [h1, Fin.sum_univ_eq_sum_range F n, ← Finset.sum_range_add_sum_Ico F ht,
    Finset.sum_eq_zero (s := Finset.Ico t n) fun m hm => ?_, add_zero]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [hF]
    exact ite_eq_left (Finset.mem_range.1 hm)
  · rw [hF]
    exact ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hm).1)

/-- The grid whose steps on `[a, b)` are those of `g` in the reverse order: it has the same
remaining variances at `a` and `b` and outside the window. -/
private theorem listSphere_reverse {n : ℕ} (g : GridNodes n) {a b : ℕ} (hab : a ≤ b)
    (hbn : b ≤ n) : ∃ g' : GridNodes n, ∀ γ : ℝ,
      (∀ m, a ≤ m → m < b → g'.stepVarN γ m = g.stepVarN γ (a + b - 1 - m)) ∧
      ∑ m ∈ Finset.Ico a n, g'.stepVarN γ m =
        remVar γ (gridTime g a) - remVar γ (gridTime g n) := by
  have hs : ∀ i j : ℕ, i < j → j ≤ n → gridTime g i < gridTime g j := fun i j hij hj => by
    unfold gridTime
    refine g.strictMono (Fin.mk_lt_mk.2 ?_)
    omega
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun m => Real.exp (-gridTime g m) := ⟨_, rfl⟩
  have hepos : ∀ m, 0 < e m := fun m => by rw [he]; exact Real.exp_pos _
  have heanti : ∀ i j : ℕ, i < j → j ≤ n → e j < e i := fun i j hij hj => by
    rw [he]
    exact Real.exp_lt_exp.2 (neg_lt_neg (hs i j hij hj))
  have hele : ∀ i j : ℕ, i ≤ j → j ≤ n → e j ≤ e i := fun i j hij hj => by
    rcases hij.lt_or_eq with h | h
    · exact (heanti i j h hj).le
    · rw [h]
  have helog : ∀ m, -Real.log (e m) = gridTime g m := fun m => by
    rw [he]
    simp [Real.log_exp]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, τ = fun m =>
      if a ≤ m ∧ m ≤ b then -Real.log (e a + e b - e (a + b - m)) else gridTime g m := ⟨_, rfl⟩
  have hpos : ∀ m, a ≤ m → m ≤ b → 0 < e a + e b - e (a + b - m) := fun m h1 h2 => by
    have := hele a (a + b - m) (by omega) (by omega)
    linarith [hepos b]
  have hend : ∀ m, m ≤ a ∨ b ≤ m → τ m = gridTime g m := fun m hm => by
    by_cases h : a ≤ m ∧ m ≤ b
    · have h' : m = a ∨ m = b := by omega
      simp only [hτ, ite_eq_left h]
      rcases h' with rfl | rfl
      · rw [show m + b - m = b by omega, add_sub_cancel_right, helog]
      · rw [show a + m - m = a by omega, add_sub_cancel_left, helog]
    · simp only [hτ, ite_eq_right h]
  have hin : ∀ m, a ≤ m → m ≤ b → τ m = -Real.log (e a + e b - e (a + b - m)) :=
    fun m h1 h2 => by simp only [hτ, ite_eq_left (And.intro h1 h2)]
  have hmono : ∀ i : Fin n, τ (i : ℕ) < τ ((i : ℕ) + 1) := fun i => by
    have hi := i.isLt
    by_cases h : a ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ b
    · rw [hin _ h.1 (by omega), hin _ (by omega) h.2, neg_lt_neg_iff]
      refine Real.log_lt_log (hpos _ (by omega) h.2) ?_
      have := heanti (a + b - ((i : ℕ) + 1)) (a + b - (i : ℕ)) (by omega) (by omega)
      linarith
    · rw [hend _ (by omega), hend _ (by omega)]
      exact hs _ _ (Nat.lt_succ_self _) hi
  have h0 : τ 0 = 0 := by
    rw [hend 0 (Or.inl (Nat.zero_le _)), ← g.time_zero]
    unfold gridTime
    exact congrArg g.time (Fin.ext (Nat.zero_min _))
  obtain ⟨g', hg'⟩ : ∃ g' : GridNodes n, ∀ i : Fin (n + 1), g'.time i = τ (i : ℕ) :=
    ⟨⟨fun i => τ (i : ℕ), h0, Fin.strictMono_iff_lt_succ.2 fun i => hmono i⟩, fun _ => rfl⟩
  refine ⟨g', fun γ => ?_⟩
  have hstep : ∀ m, m < n → g'.stepVarN γ m = remVar γ (τ m) - remVar γ (τ (m + 1)) :=
    fun m hm => by
      simp only [GridNodes.stepVarN, dite_eq_left hm, GridNodes.stepVar, hg', Fin.val_castSucc,
        Fin.val_succ]
  have hrem : ∀ m, a ≤ m → m ≤ b → remVar γ (τ m) = γ * (e a + e b - e (a + b - m)) :=
    fun m h1 h2 => by
      rw [remVar, hin m h1 h2, neg_neg, Real.exp_log (hpos m h1 h2)]
  have hrem' : ∀ m, remVar γ (gridTime g m) = γ * e m := fun m => by rw [remVar, he]
  refine ⟨fun m h1 h2 => ?_, ?_⟩
  · have hm : m < n := by omega
    have hm' : a + b - 1 - m < n := by omega
    have e1 : g.stepVarN γ (a + b - 1 - m) =
        remVar γ (gridTime g (a + b - 1 - m)) - remVar γ (gridTime g (a + b - 1 - m + 1)) := by
      simp only [GridNodes.stepVarN, dite_eq_left hm', GridNodes.stepVar, gridTime]
      congr 2
      · exact congrArg g.time (Fin.ext (by simp only [Fin.val_castSucc]; omega))
      · exact congrArg g.time (Fin.ext (by simp only [Fin.val_succ]; omega))
    rw [hstep m hm, hrem m h1 h2.le, hrem (m + 1) (by omega) h2, e1, hrem', hrem',
      show a + b - 1 - m + 1 = a + b - m by omega,
      show a + b - (m + 1) = a + b - 1 - m by omega]
    ring
  · have han : a ≤ n := by omega
    have htel : ∀ f : ℕ → ℝ, ∑ m ∈ Finset.Ico a n, (f m - f (m + 1)) = f a - f n := by
      intro f
      rw [Finset.sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub' (fun i => f (a + i)) (n - a)
      simp only [add_zero, Nat.add_sub_cancel' han] at h
      exact h
    rw [Finset.sum_congr rfl fun m hm => hstep m (Finset.mem_Ico.1 hm).2,
      htel fun m => remVar γ (τ m), hend a (Or.inl le_rfl), hend n (Or.inr hbn)]

/-- The increments `|X_b − X_i| ≤ 1`, `a ≤ i ≤ b`, form an event of the past at `b`. -/
private theorem listSphere_potMeas {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (a b : ℕ) :
    MeasurableSet[gridPast b] {ω : GridSpace (Site l) n Ωs | ∀ i, a ≤ i → i ≤ b → ∀ x,
      |gridX g γ b ω x - gridX g γ i ω x| ≤ 1} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast b
  have hX : ∀ i, i ≤ b → ∀ x : Site l,
      Measurable fun ω : GridSpace (Site l) n Ωs => gridX g γ i ω x := by
    intro i hi x
    unfold gridX
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs with h
    · have hj : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 j) :=
        Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le j (lt_of_lt_of_le h hi) le_rfl))
      exact measurable_const.mul ((measurable_pi_apply x).comp hj)
    · exact measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hi =>
    MeasurableSet.iInter fun x =>
      measurableSet_le (continuous_abs.measurable.comp ((hX b le_rfl x).sub (hX i hi x)))
        measurable_const

/-- Given the past at `a`, an increment `|X_b − X_i| > 1`, `a ≤ i ≤ b`, has probability at most
`2l²e^{−1/(2γ)}`: the maximal inequality for the steps of `[a, b)` in the reverse order
(§18.2 [inw:12.2]). -/
private theorem listSphere_potFail {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {a b : ℕ} (hab : a < b) (hbn : b ≤ n) :
    JointFailureBound (gridMeasure P) (gridPast a)
      {ω : GridSpace (Site l) n Ωs | ∀ i, a ≤ i → i ≤ b → ∀ x,
        |gridX g γ b ω x - gridX g γ i ω x| ≤ 1}ᶜ
      (2 * (l : ℝ) ^ 2 * Real.exp (-(1 / (2 * γ)))) := by
  intro E hE
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  obtain ⟨g', hg'⟩ := listSphere_reverse g hab.le hbn
  obtain ⟨hstep, hsum⟩ := hg' γ
  -- the reflection of the draws of the window
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : Equiv.Perm (Fin n),
      (∀ m : Fin n, a ≤ (m : ℕ) → (m : ℕ) < b → (σ m : ℕ) = a + b - 1 - (m : ℕ)) ∧
      (∀ m : Fin n, (m : ℕ) < a → σ m = m) := by
    have hinv : Function.Involutive fun m : Fin n =>
        if h : a ≤ (m : ℕ) ∧ (m : ℕ) < b then (⟨a + b - 1 - (m : ℕ), by omega⟩ : Fin n)
        else m := by
      intro m
      by_cases h : a ≤ (m : ℕ) ∧ (m : ℕ) < b
      · have h' : a ≤ a + b - 1 - (m : ℕ) ∧ a + b - 1 - (m : ℕ) < b := by omega
        simp only [dite_eq_left h, dite_eq_left h']
        exact Fin.ext (by change a + b - 1 - (a + b - 1 - (m : ℕ)) = (m : ℕ); omega)
      · simp only [dite_eq_right h]
    refine ⟨hinv.toPerm _, fun m h1 h2 => ?_, fun m h => ?_⟩
    · rw [Function.Involutive.coe_toPerm]
      simp only [dite_eq_left (And.intro h1 h2)]
    · rw [Function.Involutive.coe_toPerm]
      exact dite_eq_right (by omega)
  obtain ⟨T, hT⟩ : ∃ T : GridSpace (Site l) n Ωs → GridSpace (Site l) n Ωs,
      T = fun ω => (ω.1, fun m => ω.2.1 (σ m), ω.2.2) := ⟨_, rfl⟩
  have hperm : MeasurePreserving (fun h : Fin n → Site l → ℝ => fun m => h (σ m))
      (Measure.pi fun _ : Fin n => stdGauss (Site l))
      (Measure.pi fun _ : Fin n => stdGauss (Site l)) := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin n => stdGauss (Site l)) σ.symm
    have e : (fun h : Fin n → Site l → ℝ => fun m => h (σ m)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => Site l → ℝ) σ.symm) := by
      funext h m
      have h2 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => Site l → ℝ)
        σ.symm h (σ m)
      rw [Equiv.symm_apply_apply] at h2
      exact h2.symm
    rw [e]
    exact h
  have hTmp : MeasurePreserving T (gridMeasure P) (gridMeasure P) := by
    have h := (MeasurePreserving.id (Measure.pi P)).prod
      (hperm.prod (MeasurePreserving.id (stdGauss (Site l))))
    rw [hT]
    exact h
  -- the past at `a` is not moved
  have hfix : T ⁻¹' E = E := by
    let inv : MeasurableSpace (GridSpace (Site l) n Ωs) :=
      { MeasurableSet' := fun S => T ⁻¹' S = S
        measurableSet_empty := Set.preimage_empty
        measurableSet_compl := fun S h => by rw [Set.preimage_compl, h]
        measurableSet_iUnion := fun S h => by
          rw [Set.preimage_iUnion]
          exact Set.iUnion_congr h }
    have hle : gridPast a ≤ inv := by
      refine sup_le (iSup₂_le fun j _ => ?_) (iSup₂_le fun j hj => ?_)
      · rintro S ⟨t, -, rfl⟩
        change T ⁻¹' _ = _
        ext ω
        simp only [hT, Set.mem_preimage]
      · rintro S ⟨t, -, rfl⟩
        change T ⁻¹' _ = _
        ext ω
        simp only [hT, Set.mem_preimage, hσ' j hj]
    exact hle E hE
  -- the failure lies in the reflected maximal event
  obtain ⟨M, hM⟩ : ∃ M : Set (GridSpace (Site l) n Ωs), M = {ω | ∃ t, a ≤ t ∧ t ≤ n ∧ ∃ x,
      (1 : ℝ) ≤ |∑ m ∈ Finset.Ico a t, Real.sqrt (g'.stepVarN γ m) * drawAt ω m x|} := ⟨_, rfl⟩
  have hsub : {ω : GridSpace (Site l) n Ωs | ∀ i, a ≤ i → i ≤ b → ∀ x,
      |gridX g γ b ω x - gridX g γ i ω x| ≤ 1}ᶜ ⊆ T ⁻¹' M := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hω
    obtain ⟨i, hai, hib, x, hx⟩ := hω
    rw [Set.mem_preimage, hM]
    refine ⟨a + b - i, by omega, by omega, x, hx.le.trans (le_of_eq (congrArg _ ?_))⟩
    have hdraw : ∀ m, a ≤ m → m < b → drawAt (T ω) m = drawAt ω (a + b - 1 - m) := by
      intro m h1 h2
      have hm : m < n := by omega
      have hm' : a + b - 1 - m < n := by omega
      have e : σ ⟨m, hm⟩ = ⟨a + b - 1 - m, hm'⟩ := Fin.ext (hσ ⟨m, hm⟩ h1 h2)
      simp only [drawAt, dite_eq_left hm, dite_eq_left hm', hT, e]
    have hX : gridX g γ b ω x - gridX g γ i ω x =
        ∑ m ∈ Finset.Ico i b, Real.sqrt (g.stepVarN γ m) * drawAt ω m x := by
      rw [listSphere_gridX g γ hbn, listSphere_gridX g γ (hib.trans hbn),
        Finset.sum_Ico_eq_sub _ hib]
    rw [hX]
    refine Finset.sum_nbij' (fun m => a + b - 1 - m) (fun m => a + b - 1 - m)
      (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
    · simp only [Finset.mem_Ico] at hm ⊢
      omega
    · simp only [Finset.mem_Ico] at hm ⊢
      omega
    · simp only [Finset.mem_Ico] at hm
      omega
    · simp only [Finset.mem_Ico] at hm
      omega
    · rw [Finset.mem_Ico] at hm
      have h1 : a ≤ a + b - 1 - m := by omega
      have h2 : a + b - 1 - m < b := by omega
      have e1 : a + b - 1 - (a + b - 1 - m) = m := by omega
      rw [hstep _ h1 h2, hdraw _ h1 h2, e1]
  -- the maximal inequality in the reversed grid
  have hV : 0 < ∑ m ∈ Finset.Ico a n, g'.stepVarN γ m ∧
      ∑ m ∈ Finset.Ico a n, g'.stepVarN γ m ≤ γ := by
    have h1 : gridTime g a < gridTime g n := by
      unfold gridTime
      refine g.strictMono (Fin.mk_lt_mk.2 ?_)
      omega
    have h0 : (0 : ℝ) ≤ gridTime g a := by
      unfold gridTime
      rw [← g.time_zero]
      exact g.strictMono.monotone (Fin.zero_le _)
    rw [hsum, remVar, remVar]
    refine ⟨sub_pos.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg h1)) hγ), ?_⟩
    have h2 : γ * Real.exp (-gridTime g a) ≤ γ * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) hγ.le
    have h3 := mul_pos hγ (Real.exp_pos (-gridTime g n))
    linarith
  have hmax := Anderson2D.Native.grid_maximal P g' γ hγ a E hE 1 one_pos
  rw [← hM] at hmax
  have h1 : gridMeasure P (E ∩ {ω : GridSpace (Site l) n Ωs | ∀ i, a ≤ i → i ≤ b → ∀ x,
      |gridX g γ b ω x - gridX g γ i ω x| ≤ 1}ᶜ) ≤ gridMeasure P (E ∩ M) := by
    refine (measure_mono ((Set.inter_subset_inter_right E hsub).trans_eq
      (show E ∩ T ⁻¹' M = T ⁻¹' (E ∩ M) by rw [Set.preimage_inter, hfix]))).trans ?_
    refine (Measure.le_map_apply hTmp.measurable.aemeasurable _).trans_eq ?_
    rw [hTmp.map_eq]
  refine h1.trans (hmax.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h2 : 1 / (2 * γ) ≤ 1 / (2 * ∑ m ∈ Finset.Ico a n, g'.stepVarN γ m) :=
    one_div_le_one_div_of_le (by linarith [hV.1]) (by linarith [hV.2])
  rw [one_pow, neg_div]
  exact neg_le_neg h2

/-! ### The inverse on a stage -/

/-- The sum of two operator bounds. -/
private theorem listSphere_opAdd {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ}
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hA : OpNormLe A s) (hB : OpNormLe B t) :
    OpNormLe (A + B) (s + t) := by
  intro x
  have h : ∀ p q : ℂ, ‖p + q‖ ^ 2 ≤ (1 + t / s) * ‖p‖ ^ 2 + (1 + s / t) * ‖q‖ ^ 2 := by
    intro p q
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2
    have h2 : (1 + t / s) * ‖p‖ ^ 2 + (1 + s / t) * ‖q‖ ^ 2 - (‖p‖ + ‖q‖) ^ 2 =
        (t * ‖p‖ - s * ‖q‖) ^ 2 / (s * t) := by
      field_simp
      ring
    have h3 : 0 ≤ (t * ‖p‖ - s * ‖q‖) ^ 2 / (s * t) :=
      div_nonneg (sq_nonneg _) (mul_pos hs ht).le
    linarith
  calc ∑ a, ‖((A + B) *ᵥ x) a‖ ^ 2
      ≤ ∑ a, ((1 + t / s) * ‖(A *ᵥ x) a‖ ^ 2 + (1 + s / t) * ‖(B *ᵥ x) a‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [add_mulVec, Pi.add_apply]
        exact h _ _
    _ = (1 + t / s) * (∑ a, ‖(A *ᵥ x) a‖ ^ 2) + (1 + s / t) * (∑ a, ‖(B *ᵥ x) a‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 + t / s) * (s ^ 2 * ∑ a, ‖x a‖ ^ 2) + (1 + s / t) * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hA x) (by positivity))
          (mul_le_mul_of_nonneg_left (hB x) (by positivity))
    _ = (s + t) ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
        field_simp
        ring

/-- Two states of one base matrix whose potentials differ by at most one: the inverse of the
resolvent at the second bounds that at the first (§18.2 [inw:12.2]). -/
private theorem listSphere_step {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    {E u γ 𝔟 Y s s' : ℝ} (Z Z' : Site l → ℝ) (ν₀ ν₁ : Site l → ℂ) (hu : 3 ≤ u) (hγ : 0 < γ)
    (hγu : γ * u ≤ 1) (h𝔟 : 0 < 𝔟) (h𝔟u : 𝔟 ≤ 2 * u) (hY : 0 < Y) (hY1 : Y ≤ 1) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (hZ : ∀ x, |Z' x - Z x| ≤ 1)
    {d d' : RespData l} (hd : d = baseData H0 E u γ Y (Z, s) ν₀)
    (hd' : d' = baseData H0 E u γ Y (Z', s') ν₁) (hroot : RootState d) (hdet : IsUnit d'.G.det)
    (hop : OpNormLe d'.G⁻¹ (𝔟 ^ dExp)) (hν : ∀ x, ‖d.ν x‖ ≤ u) (hν' : ∀ x, ‖d'.ν x‖ ≤ u) :
    IsUnit d.G.det ∧ OpNormLe d.G⁻¹ (2 * u) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hGdet : IsUnit d.G.det := by
    obtain ⟨-, -, H, E', -, hpos, hG⟩ := hroot
    rw [hG]
    exact isUnit_nonsing_inv_det _ hpos.1
  -- the inverse of a resolvent of the base matrix
  have hinv : ∀ (W : Site l → ℝ) (r : ℝ) (ν : Site l → ℂ) (e : RespData l),
      e = baseData H0 E u γ Y (W, r) ν → IsUnit e.G.det →
      e.G⁻¹ = (Y : ℂ) • fieldPencil (respHam' H0 W) E (remVar γ r) ν := by
    intro W r ν e he hu'
    obtain ⟨M, hM⟩ : ∃ M, M = fieldPencil (respHam' H0 W) E (remVar γ r) ν := ⟨_, rfl⟩
    have hG : e.G = (((Y⁻¹ : ℝ)) : ℂ) • M⁻¹ := by
      rw [he, hM]
      rfl
    have hMdet : IsUnit M.det := by
      rw [hG, det_smul] at hu'
      exact (isUnit_nonsing_inv_det_iff).1 (isUnit_of_mul_isUnit_right hu')
    rw [← hM]
    refine inv_eq_right_inv ?_
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hMdet,
      Complex.ofReal_inv, inv_mul_cancel₀ hYc, one_smul]
  have h1 := hinv Z s ν₀ d hd hGdet
  have h2 := hinv Z' s' ν₁ d' hd' hdet
  refine ⟨hGdet, ?_⟩
  -- the difference of the two inverses is diagonal
  have hβ : ∀ (W : Site l → ℝ) (r : ℝ) (ν : Site l → ℂ) (e : RespData l),
      e = baseData H0 E u γ Y (W, r) ν → 0 ≤ r → (∀ x, ‖e.ν x‖ ≤ u) → ∀ x,
      ‖((e.β : ℝ) : ℂ) * e.ν x‖ ≤ 1 ∧
        ((e.β : ℝ) : ℂ) * e.ν x = (Y : ℂ) * ((remVar γ r : ℝ) : ℂ) * ν x := by
    intro W r ν e he hr hν x
    have heβ : e.β = Y ^ 2 * remVar γ r := by
      rw [he]
      rfl
    have heν : e.ν x = ν x / (Y : ℂ) := by
      rw [he]
      rfl
    have hr0 : 0 ≤ remVar γ r := mul_nonneg hγ.le (Real.exp_pos _).le
    have hr1 : remVar γ r ≤ γ := by
      have := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2 hr)) hγ.le
      rwa [mul_one] at this
    have hb0 : 0 ≤ e.β := heβ ▸ mul_nonneg (sq_nonneg _) hr0
    have hbγ : e.β ≤ γ := by
      rw [heβ]
      have h := mul_le_mul (pow_le_one₀ (n := 2) hY.le hY1) hr1 hr0 zero_le_one
      rwa [one_mul] at h
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0]
      exact (mul_le_mul hbγ (hν x) (norm_nonneg _) hγ.le).trans hγu
    · rw [heβ, heν]
      push_cast
      field_simp
  obtain ⟨δ, hδ⟩ : ∃ δ : Site l → ℂ, δ = fun x => (Y : ℂ) * ((Z x : ℂ) - (Z' x : ℂ)) -
      (((d.β : ℝ) : ℂ) * d.ν x - ((d'.β : ℝ) : ℂ) * d'.ν x) := ⟨_, rfl⟩
  have hsum : d.G⁻¹ = d'.G⁻¹ + diagonal δ := by
    rw [h1, h2]
    have e : fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀ =
        fieldPencil (respHam' H0 Z') E (remVar γ s') ν₁ +
          diagonal (fun x => ((Z x : ℂ) - (Z' x : ℂ)) -
            (((remVar γ s : ℝ) : ℂ) * ν₀ x - ((remVar γ s' : ℝ) : ℂ) * ν₁ x)) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          diagonal_apply_eq, smul_eq_mul]
        ring
      · simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          diagonal_apply_ne _ hab, smul_eq_mul, mul_zero, add_zero, sub_zero]
    rw [e, smul_add, ← diagonal_smul]
    refine congrArg (fun w : Site l → ℂ =>
      (Y : ℂ) • fieldPencil (respHam' H0 Z') E (remVar γ s') ν₁ + diagonal w) (funext fun x => ?_)
    rw [hδ, Pi.smul_apply, smul_eq_mul]
    simp only [(hβ Z s ν₀ d hd hs hν x).2, (hβ Z' s' ν₁ d' hd' hs' hν' x).2]
    ring
  have hδ3 : ∀ x, ‖δ x‖ ≤ 3 := by
    intro x
    have hz : ‖(Y : ℂ) * ((Z x : ℂ) - (Z' x : ℂ))‖ ≤ 1 := by
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hY.le, Real.norm_eq_abs, abs_sub_comm]
      exact (mul_le_mul hY1 (hZ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have ha := (hβ Z s ν₀ d hd hs hν x).1
    have hb := (hβ Z' s' ν₁ d' hd' hs' hν' x).1
    rw [hδ]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (((d.β : ℝ) : ℂ) * d.ν x) (((d'.β : ℝ) : ℂ) * d'.ν x)
    linarith
  have hD : OpNormLe (diagonal δ) 3 := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hδ3 a) 2) (sq_nonneg _)
  have hpow : 𝔟 ^ dExp ≤ u := by
    have h1 : 𝔟 ^ dExp ≤ (2 * u) ^ dExp :=
      Real.rpow_le_rpow h𝔟.le h𝔟u (by norm_num [dExp])
    have h2 : (2 * u) ^ dExp ≤ (2 * u) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [dExp])
    have h3 : (2 * u) ^ ((1 : ℝ) / 2) ≤ u := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]
      nlinarith
    exact h1.trans (h2.trans h3)
  have h4 := listSphere_opAdd (Real.rpow_pos_of_pos h𝔟 dExp) three_pos hop hD
  rw [← hsum] at h4
  intro x
  refine (h4 x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg h𝔟.le _) (by norm_num)) ?_ 2
  linarith

/-- The last join of a node of stage `j` is `j`. -/
private theorem listSphere_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)


/-! ### The passage to the sphere and the late joins -/

/-- The bounds of Proposition 19 [pr:warm] at a time from `51 log u` on, the bounded active mixed
norm of (18.3) [eq:W12] and a bound `‖G⁻¹‖ ≤ 2u` give (20.3) [eq:L2] with `P = 2B₀ + 1`. The
constant `C_st` is fixed before `A_b`. -/
theorem listSphere_end (Bs CP Cx c₀ : ℝ) (hBs : 0 < Bs) (hCP : 0 < CP) (hc₀ : 0 < c₀) :
    ∃ Cst : ℝ, 1 ≤ Cst ∧ ∀ Ab B₀ C ϑ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < ϑ → ∃ u₀ : ℝ,
    ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), BasePt Ab B₀ u γ 𝔟 l E m →
    c₀ ≤ m.im → m.im ≤ 1 → ∀ (d d₀ : RespData l) (s aS bS : ℝ) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
      (Cm : ℕ → ℝ), RootState d → d.m = u / m.im → d.β = m.im ^ 2 * remVar γ s →
    51 * Real.log u ≤ s → s ≤ 60 * Real.log u →
    TwGood d d₀ m s u 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm → MixLe d.mass d.C Cx →
    IsUnit d.G.det → OpNormLe d.G⁻¹ (2 * u) → EdgeEndState d Cst (2 * B₀ + 1) u 𝔟 := by
  refine ⟨max 1 (max (Bs + 1) (max Cx (5 * CP))), le_max_left _ _,
    fun Ab B₀ C ϑ hAb hB₀ hϑ => ?_⟩
  have hBsC : Bs + 1 ≤ max 1 (max (Bs + 1) (max Cx (5 * CP))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hCxC : Cx ≤ max 1 (max (Bs + 1) (max Cx (5 * CP))) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCPC : 5 * CP ≤ max 1 (max (Bs + 1) (max Cx (5 * CP))) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨Cst, hCst⟩ : ∃ Cst, Cst = max 1 (max (Bs + 1) (max Cx (5 * CP))) := ⟨_, rfl⟩
  rw [← hCst] at hBsC hCxC hCPC ⊢
  -- the thresholds in `𝔟`
  have hev : ∀ᶠ 𝔟 : ℝ in Filter.atTop, 1 ≤ 𝔟 ∧ 𝔟 ^ (-ϑ) ≤ 1 / 2 ∧ 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 2 ∧
      𝔟 ^ (-(bjExp - 4 * aExp)) ≤ 1 / 16 := by
    have h1 := (tendsto_rpow_neg_atTop hϑ).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    have h2 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < dExp / 10000 by norm_num [dExp])).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    have h3 := (tendsto_rpow_neg_atTop
      (show (0 : ℝ) < bjExp - 4 * aExp by norm_num [bjExp, aExp])).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h1, h2, h3] with 𝔟 e0 e1 e2 e3
    exact ⟨e0, e1, e2, e3⟩
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max (max b₀ 1 ^ Ab) (Real.exp (max 1 (4 * C ^ 2 * (Bs + 1))))) (4 / c₀ ^ 2),
    fun u γ 𝔟 hu l _ E m hbase hmlo hmhi d d₀ s aS bS Fam Mo Cm hroot hdm hdβ hs hs' hTw hmixC
      hdet hop => ?_⟩
  obtain ⟨hγ, -, h𝔟0, h𝔟u, hu𝔟, -, h63, hl, -⟩ := hbase
  have hub : max b₀ 1 ^ Ab ≤ u :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huK : Real.exp (max 1 (4 * C ^ 2 * (Bs + 1))) ≤ u :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have huc : 4 / c₀ ^ 2 ≤ u := le_trans (le_max_right _ _) hu
  have hu2 : 2 ≤ u := by
    refine le_trans ?_ huK
    refine le_trans ?_ (Real.exp_le_exp.2 (le_max_left 1 (4 * C ^ 2 * (Bs + 1))))
    exact le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hu0 : 0 < u := by linarith
  have h𝔟b : max b₀ 1 ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (le_trans zero_le_one (le_max_right _ _)) h𝔟0.le
      (lt_of_lt_of_le one_pos hAb)).1 (hub.trans hu𝔟)
  obtain ⟨h𝔟1, h𝔟ϑ, h𝔟Q, h𝔟j⟩ := hb₀ 𝔟 (le_trans (le_max_left _ _) h𝔟b)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log u := ⟨_, rfl⟩
  have hΛK : max 1 (4 * C ^ 2 * (Bs + 1)) ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le hu0]
    exact huK
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_left _ _) hΛK
  have hΛC : 4 * C ^ 2 * (Bs + 1) ≤ Λ := le_trans (le_max_right _ _) hΛK
  unfold TwGood at hTw
  obtain ⟨hO, hTB, -, -⟩ := hTw
  obtain ⟨-, -, -, hQ, -, hJ, -, hVc, -, hPd, hPm, -⟩ := hO
  rw [← hΛ] at hVc
  have h𝔟a : (1 : ℝ) ≤ 𝔟 ^ aExp := Real.one_le_rpow h𝔟1 (by norm_num [aExp])
  -- the cap `A(s) ≤ 2𝔟^a`
  have hA : twA u 𝔟 (dExp * Real.log 𝔟) s ≤ 2 * 𝔟 ^ aExp := by
    have hlog : Real.log 𝔟 ≤ 2 * Λ := by
      have h1 := Real.log_le_log h𝔟0 h𝔟u
      rw [Real.log_mul two_ne_zero hu0.ne', ← hΛ] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      linarith
    have h1 : u ^ (0.23 : ℝ) * Real.exp (-(s - dExp * Real.log 𝔟) / 100) ≤ 1 := by
      rw [Real.rpow_def_of_pos hu0, ← hΛ, ← Real.exp_add, Real.exp_le_one_iff]
      have h2 : dExp * Real.log 𝔟 ≤ Λ := by
        have h3 := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ dExp by norm_num [dExp])
        have h4 : dExp * (2 * Λ) ≤ 1 * Λ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num [dExp]) (by linarith)
        linarith
      rw [← hΛ] at hs
      linarith
    unfold twA
    linarith
  have hA0 : 0 ≤ twA u 𝔟 (dExp * Real.log 𝔟) s :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
      (Real.rpow_nonneg h𝔟0.le _)
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := fun x => by
    have h := abs_le.1 ((hTB.1 x).trans h𝔟ϑ)
    constructor <;> linarith [h.1, h.2]
  have hsrc : SrcRoot d := listSphere_root hroot
  have hm : 0 < d.m := hsrc.1
  have hβ : 0 < d.β := hsrc.2.1
  have hc : ∀ x, 0 ≤ d.mass x := fun x =>
    mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)
  have hmono : ∀ {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}, t ^ 2 ≤ t' ^ 2 →
      OpNormLe M t → OpNormLe M t' := fun {M t t'} h hM x =>
    (hM x).trans (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hmix : ∀ {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}, t ≤ t' →
      MixLe d.mass M t → MixLe d.mass M t' := fun {M t t'} h hM x =>
    (hM x).trans (mul_le_mul_of_nonneg_right h (by
      unfold wNorm
      exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _))
  obtain ⟨hCdet, hCop⟩ := listSphere_inv hβ (fun x => (hy x).1) hdet hop
  refine ⟨hsrc, hy, ?_, ?_, hmix hCxC hmixC, ?_, ?_, ?_, hCdet, ?_⟩
  · exact hmono (pow_le_pow_left₀ (Real.rpow_nonneg h𝔟0.le _) h𝔟Q 2) hQ
  · -- the scalar `J₀`
    refine hJ.trans (le_trans ?_ hBsC)
    unfold twBflat
    have h4 := pow_le_pow_left₀ hA0 hA 4
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h𝔟0.le (-bjExp))
    have h6 : 𝔟 ^ (-bjExp) * (2 * 𝔟 ^ aExp) ^ 4 = 16 * 𝔟 ^ (-(bjExp - 4 * aExp)) := by
      rw [mul_pow, ← Real.rpow_natCast (𝔟 ^ aExp), ← Real.rpow_mul h𝔟0.le,
        show -(bjExp - 4 * aExp) = -bjExp + aExp * ((4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add h𝔟0]
      ring
    linarith
  · -- the field `𝒱`
    refine hmono ?_ hVc
    have hJm : Real.sqrt (d.J 0 / d.m) ≤ Real.sqrt ((Bs + 1) / d.m) := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hJ.trans ?_) hm.le)
      unfold twBflat
      have h4 := pow_le_pow_left₀ hA0 hA 4
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h𝔟0.le (-bjExp))
      have h6 : 𝔟 ^ (-bjExp) * (2 * 𝔟 ^ aExp) ^ 4 = 16 * 𝔟 ^ (-(bjExp - 4 * aExp)) := by
        rw [mul_pow, ← Real.rpow_natCast (𝔟 ^ aExp), ← Real.rpow_mul h𝔟0.le,
          show -(bjExp - 4 * aExp) = -bjExp + aExp * ((4 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add h𝔟0]
        ring
      linarith
    have hsq : Real.sqrt (d.J 0 / d.m) ^ 2 ≤ (Bs + 1) / d.m := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJm 2
      rwa [Real.sq_sqrt (show (0 : ℝ) ≤ (Bs + 1) / d.m from div_nonneg (by linarith) hm.le)] at h
    have h1 : (C * (1 + Λ)) ^ 2 ≤ 4 * C ^ 2 * Λ ^ 2 := by
      have h2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + Λ)
        (show 1 + Λ ≤ 2 * Λ by linarith) 2
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
      rw [mul_pow]
      linarith
    have h4 : 4 * C ^ 2 * Λ ^ 2 * (Bs + 1) ≤ (Λ ^ 2) ^ 2 := by
      have h5 : 4 * C ^ 2 * (Bs + 1) ≤ Λ ^ 2 := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg Λ)
      linarith
    rw [← hΛ, mul_pow, div_pow, Real.sq_sqrt hm.le]
    refine (mul_le_mul h1 hsq (sq_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h4 hm.le
  · exact fun w hw x => (hPd w hw x).trans (by linarith)
  · intro w hw
    refine hmix ?_ (hPm w hw)
    have h2 := pow_le_pow_left₀ hA0 hA 2
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg hCP.le (Real.rpow_nonneg h𝔟0.le aExp))
    have h4 : CP * 𝔟 ^ aExp * (2 * 𝔟 ^ aExp) ^ 2 = 4 * CP * 𝔟 ^ (3 * aExp) := by
      rw [show 3 * aExp = aExp + aExp + aExp by ring, Real.rpow_add h𝔟0, Real.rpow_add h𝔟0]
      ring
    have h5 := mul_le_mul_of_nonneg_right (show 4 * CP ≤ Cst by linarith)
      (Real.rpow_nonneg h𝔟0.le (3 * aExp))
    linarith
  · -- the inverse of `C`
    have hmono' : 2 * (2 * u) / d.β ≤ u ^ (2 * B₀ + 1) := by
      rw [div_le_iff₀ hβ]
      have hX : 0 < u ^ (2 * B₀ + 1) := Real.rpow_pos_of_pos hu0 _
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      have h1 : u ^ (63 : ℝ) ≤ γ * u ^ (2 * B₀ + 2) := by
        have h2 := pow_le_pow_left₀ hl0 hl 2
        have h3 : (u ^ (B₀ + 1)) ^ 2 = u ^ (2 * B₀ + 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
          congr 1
          push_cast
          ring
        rw [show (63 : ℝ) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h63.trans (mul_le_mul_of_nonneg_left (h2.trans_eq h3) hγ.le)
      have h4 : u ^ (62 : ℝ) ≤ γ * u ^ (2 * B₀ + 1) := by
        have e1 : u ^ (63 : ℝ) = u ^ (62 : ℝ) * u := by
          rw [← Real.rpow_add_one hu0.ne']
          norm_num
        have e2 : u ^ (2 * B₀ + 2) = u ^ (2 * B₀ + 1) * u := by
          rw [← Real.rpow_add_one hu0.ne']
          congr 1
          ring
        rw [e1, e2, ← mul_assoc] at h1
        exact le_of_mul_le_mul_right h1 hu0
      have h5 : u ^ (-(60 : ℝ)) ≤ Real.exp (-s) := by
        rw [Real.rpow_def_of_pos hu0, Real.exp_le_exp]
        linarith
      have h6 : u ^ 2 ≤ γ * u ^ (2 * B₀ + 1) * Real.exp (-s) := by
        have e : u ^ (62 : ℝ) * u ^ (-(60 : ℝ)) = u ^ 2 := by
          rw [← Real.rpow_add hu0, ← Real.rpow_natCast u 2]
          norm_num
        rw [← e]
        exact mul_le_mul h4 h5 (Real.rpow_nonneg hu0.le _) (mul_nonneg hγ.le hX.le)
      have h7 : 4 ≤ c₀ ^ 2 * u := by
        rw [mul_comm]
        exact (div_le_iff₀ (pow_pos hc₀ 2)).1 huc
      have h8 : c₀ ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ hc₀.le hmlo 2
      have h9 : c₀ ^ 2 * u ^ 2 ≤ m.im ^ 2 * (γ * u ^ (2 * B₀ + 1) * Real.exp (-s)) :=
        mul_le_mul h8 h6 (sq_nonneg _) (sq_nonneg _)
      have h10 : 4 * u ≤ c₀ ^ 2 * u ^ 2 := by
        have := mul_le_mul_of_nonneg_right h7 hu0.le
        linarith
      rw [hdβ, remVar]
      linarith
    exact hmono (pow_le_pow_left₀ (div_nonneg (by linarith) hβ.le) hmono' 2) hCop

/-- The event of a stage on which the increments of the potential are at most one, and the inverse
of the resolvent at its nodes from that at its last state (§18.2 [inw:12.2], start of the join
estimate). The event is Borel for the past at the end of the stage, and its complement has
conditional probability at most `e^{−u/4}`. -/
theorem listSphere_inverse (Ab B₀ : ℝ) (hAb : 1 ≤ Ab) (hB₀ : 40 < B₀) : ∃ u₀ : ℝ,
    ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), BasePt Ab B₀ u γ 𝔟 l E m →
    |E| ≤ 4 → 1 / 8 ≤ m.im → m.im ≤ 1 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k : ℕ → ℕ),
    StrictMono k → ∀ j : ℕ, k (j + 1) ≤ n →
    let Pot : Set (GridSpace (Site l) n Ωs) := {ω | ∀ i, k j ≤ i → i ≤ k (j + 1) → ∀ x,
      |gridX g γ (k (j + 1)) ω x - gridX g γ i ω x| ≤ 1}
    MeasurableSet[gridPast (k (j + 1))] Pot ∧
      JointFailureBound (gridMeasure P) (gridPast (k j)) Potᶜ (Real.exp (-(u / 4))) ∧
      ∀ (ρ : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ),
      (∀ j ω, (ℰ j ω).IsSymm) → ∀ ω ∈ Pot,
      let d' := stagePreE E u γ 𝔟 ρ m g ℰ k ω (j + 1)
      IsUnit d'.G.det → OpNormLe d'.G⁻¹ (𝔟 ^ dExp) → (∀ x, ‖d'.ν x‖ ≤ u) →
      ∀ i, k j ≤ i → i < k (j + 1) →
        let d := stageDataE E u γ 𝔟 ρ m g ℰ k ω i
        RootState d → (∀ x, ‖d.ν x‖ ≤ u) → IsUnit d.G.det ∧ OpNormLe d.G⁻¹ (2 * u) := by
  have hev : ∀ᶠ u : ℝ in Filter.atTop, 3 ≤ u ∧ 2 * u ^ (2 * B₀ + 2) ≤ Real.exp (u / 4) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * B₀ + 2) (1 / 4)
      (by norm_num)).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h, Filter.eventually_ge_atTop (3 : ℝ)] with u hu hu3
    refine ⟨hu3, ?_⟩
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hu
    rw [show u / 4 = 1 / 4 * u by ring]
    linarith
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨u₀, fun u γ 𝔟 hu l _ E m hbase _ hmlo hmhi n Ωs _ P _ g k hk j hj => ?_⟩
  obtain ⟨hu3, hexp⟩ := hu₀ u hu
  obtain ⟨hγ, hγu, h𝔟, h𝔟u, -, -, -, hl, -⟩ := hbase
  intro Pot
  have hab : k j < k (j + 1) := hk (Nat.lt_succ_self j)
  refine ⟨listSphere_potMeas g γ (k j) (k (j + 1)), ?_, ?_⟩
  · have hr : 2 * (l : ℝ) ^ 2 * Real.exp (-(1 / (2 * γ))) ≤ Real.exp (-(u / 4)) := by
      have hu0 : 0 < u := by linarith
      have h1 : Real.exp (-(1 / (2 * γ))) ≤ Real.exp (-(u / 2)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [le_div_iff₀ (mul_pos two_pos hγ)]
        linarith
      have h2 : (l : ℝ) ^ 2 ≤ u ^ (2 * B₀ + 2) := by
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        congr 1
        push_cast
        ring
      have h3 : 2 * (l : ℝ) ^ 2 ≤ Real.exp (u / 4) := by linarith
      refine (mul_le_mul h3 h1 (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring
    intro S hS
    exact (listSphere_potFail P g hγ hab hj S hS).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _)
  · intro ρ ℰ _ ω hω d' hdet hop hν' i hi hi' d hroot hν
    have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
    have hlast : lastJoin k i = j := listSphere_lastJoin hk hi hi'
    obtain ⟨ν₀, hd⟩ : ∃ ν₀, d = baseData (stageBaseE m.im ℰ ω (j + 1)) E u γ m.im
        (gridX g γ i ω, gridTime g i) ν₀ := by
      refine ⟨(stageRootE E u γ 𝔟 ρ m g ℰ k ω i).getD 0, ?_⟩
      change stageDataE E u γ 𝔟 ρ m g ℰ k ω i = _
      unfold stageDataE
      rw [ite_eq_right hk0, hlast]
    obtain ⟨ν₁, hd'⟩ : ∃ ν₁, d' = baseData (stageBaseE m.im ℰ ω (j + 1)) E u γ m.im
        (gridX g γ (k (j + 1)) ω, gridTime g (k (j + 1))) ν₁ := by
      refine ⟨(stagePreRootE E u γ 𝔟 ρ m g ℰ k ω (j + 1)).getD 0, ?_⟩
      change stagePreE E u γ 𝔟 ρ m g ℰ k ω (j + 1) = _
      unfold stagePreE stagePreOfE
      rfl
    have htime : ∀ t : ℕ, 0 ≤ gridTime g t := fun t => by
      unfold gridTime
      rw [← g.time_zero]
      exact g.strictMono.monotone (Fin.zero_le _)
    exact listSphere_step _ _ _ ν₀ ν₁ hu3 hγ hγu h𝔟 h𝔟u (by linarith) hmhi (htime _) (htime _)
      (fun x => hω i hi hi'.le x) hd hd' hroot hdet hop hν hν'

/-- The diagonal and the mixed norm of `|C|` at a state of the terminal interval
(§20.2 [sub:closure-4]): the dyadic sum over the widths up to `u^P` costs one logarithm. -/
theorem listSphere_abs (Cst P : ℝ) (hC : 1 ≤ Cst) (hP : 0 < P) : ∃ C u₀ : ℝ, 1 ≤ C ∧
    ∀ u 𝔟 : ℝ, u₀ ≤ u → 1 ≤ 𝔟 → ∀ (l : ℕ) [NeZero l] (d : RespData l),
    EdgeEndState d Cst P u 𝔟 →
    (∀ x, dpow 1 (realL d) x x ≤ C * Real.log u * jumpW d x) ∧
      MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal)
        (C * Real.log u * 𝔟 ^ (3 * aExp)) := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hK : 2 ≤ P / Real.log 2 + 2 := by
    have := div_pos hP h2
    linarith
  refine ⟨5 * Cst * (P / Real.log 2 + 2), 3, ?_, fun u 𝔟 hu h𝔟 l _ d hd => ?_⟩
  · have := mul_le_mul (show 5 ≤ 5 * Cst by linarith) hK zero_le_two (by linarith)
    linarith
  obtain ⟨hroot, -, -, -, -, -, hdiagN, hmixN, hunit, hop⟩ := hd
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hu
  obtain ⟨J, hJdef⟩ : ∃ J, J = ⌈P * Real.log u / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hJ : u ^ P ≤ 2 ^ J := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hu0 _) (by positivity), Real.log_rpow hu0,
      Real.log_pow, hJdef]
    exact (div_le_iff₀ h2).1 (Nat.le_ceil _)
  have hcount : 5 * ((J : ℝ) + 1) ≤ 5 * (P / Real.log 2 + 2) * Real.log u := by
    have h3 := Nat.ceil_lt_add_one
      (show 0 ≤ P * Real.log u / Real.log 2 from
        div_nonneg (mul_nonneg hP.le (by linarith)) h2.le)
    rw [← hJdef] at h3
    have h4 : P * Real.log u / Real.log 2 = P / Real.log 2 * Real.log u := by ring
    linarith
  have h := listSphere_bounds d (by linarith) (by linarith : (0 : ℝ) ≤ 𝔟) hroot hunit hop
    (Real.rpow_nonneg hu0.le _) hJ hcount hdiagN hmixN
  have e : 5 * (P / Real.log 2 + 2) * Real.log u * Cst =
      5 * Cst * (P / Real.log 2 + 2) * Real.log u := by ring
  rw [e] at h
  exact h

/-- The passage to the uniform sphere at `i_*` (§20.2 [sub:closure-4]) for a source of probability
columns: the restriction of `|C|` at `(log u)⁴` keeps the Gram, loses at most `Cbk/(log u)³`
directions and has the fourth constant `C(log u)^{10}𝔟^{6a}`. -/
theorem listSphere_cut (Cst P : ℝ) (hC : 1 ≤ Cst) (hP : 0 < P) : ∃ C u₀ : ℝ, 1 ≤ C ∧
    ∀ u 𝔟 : ℝ, u₀ ≤ u → 1 ≤ 𝔟 → ∀ (l : ℕ) [NeZero l] (d : RespData l),
    EdgeEndState d Cst P u 𝔟 →
    ∀ (kk : ℕ) (S₀ : Matrix (Site l) (Fin kk) ℝ) (b : ℝ) (q : Src l kk), 0 ≤ b →
    (∀ x i, 0 ≤ S₀ x i) → (∀ i, ∑ x, S₀ x i = 1) → ListSrc S₀ b q → srcGram d q.1 = q.2 →
    let P' := absCut (Real.log u ^ 4) d q
    ListSrc S₀ b (q.1 * P', P') ∧ srcGram d (q.1 * P') = P' ∧
      (q.2.rank : ℝ) - C * b * kk / Real.log u ^ 3 ≤ P'.rank ∧
      DirFourth d (C * Real.log u ^ 10 * 𝔟 ^ (6 * aExp)) (q.1 * P', P') := by
  obtain ⟨C₁, u₁, hC₁, habs⟩ := listSphere_abs Cst P hC hP
  refine ⟨2 * C₁ ^ 2, max u₁ 3, by nlinarith,
    fun u 𝔟 hu h𝔟 l _ d hd kk S₀ b q hb h0 h1 hq hg => ?_⟩
  obtain ⟨hdiag, hmix⟩ := habs u 𝔟 ((le_max_left _ _).trans hu) h𝔟 l d hd
  obtain ⟨hroot, hy, -, -, -, -, -, -, hunit, -⟩ := hd
  have hu3 : 3 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hu3
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = Real.log u := ⟨_, rfl⟩
  rw [← hΛdef] at hΛ hdiag hmix ⊢
  intro P'
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨hPq, B, hqB, hBP0, hBnorm⟩ := hq
  have hSP : q.1 * q.2 = q.1 := by rw [hqB, Matrix.mul_assoc, hBP0]
  have hF := listSphere_psd (p := 1) hroot.2.2.2.2.1
  have htr := listJoin_trace hroot (fun x => (hy x).2) hF hdiag h0 h1 hb
    (show ListSrc S₀ b q from ⟨hPq, B, hqB, hBP0, hBnorm⟩)
  have hPdef : P' = q.2 * lowProj (Λ ^ 4) ((diagonal (jumpRinv d) * q.1)ᵀ *
      dpow 1 (realL d) * (diagonal (jumpRinv d) * q.1)) := by
    change absCut (Λ ^ 4) d q = _
    unfold absCut
    rfl
  obtain ⟨hPo, h0P, hrank, hquad⟩ :=
    listSphere_restrict d hF (pow_pos hΛ0 4) q hPq hSP htr hPdef
  have hC₁0 : (0 : ℝ) ≤ C₁ := by linarith
  refine ⟨⟨hPo, B * P', ?_, ?_, fun v => ?_⟩, ?_, ?_, fun v => ?_⟩
  · change q.1 * P' = S₀ * (B * P')
    rw [hqB, Matrix.mul_assoc]
  · change B * P' * P' = B * P'
    rw [Matrix.mul_assoc, hPo.2]
  · rw [← mulVec_mulVec]
    exact (hBnorm _).trans
      (mul_le_mul_of_nonneg_left (listSphere_contract hPo.1 hPo.2 v) hb)
  · have h : srcGram d (q.1 * P') = P' * srcGram d q.1 * P' := by
      simp only [srcGram, transpose_mul, hPo.1.eq, Matrix.mul_assoc]
    rw [h, hg, Matrix.mul_assoc, h0P, hPo.2]
  · refine le_trans ?_ hrank
    refine sub_le_sub_left ?_ _
    have e : 2 * (C₁ * Λ) * b * kk / Λ ^ 4 = 2 * C₁ * b * kk / Λ ^ 3 := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (pow_pos hΛ0 3).le
    have h2 : 2 * C₁ ≤ 2 * C₁ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hb) (Nat.cast_nonneg _)
  · have h𝔟0 : 0 < 𝔟 := by linarith
    have ht : 0 ≤ C₁ * Λ * 𝔟 ^ (3 * aExp) :=
      mul_nonneg (mul_nonneg hC₁0 hΛ0.le) (Real.rpow_nonneg h𝔟0.le _)
    have h4 := listSphere_fourth d hroot hunit ht (pow_pos hΛ0 4).le hmix q P' hPo.2 hquad v
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have e6 : 𝔟 ^ (6 * aExp) = (𝔟 ^ (3 * aExp)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
      congr 1
      push_cast
      ring
    have e : (C₁ * Λ * 𝔟 ^ (3 * aExp) * Λ ^ 4) ^ 2 = C₁ ^ 2 * Λ ^ 10 * 𝔟 ^ (6 * aExp) := by
      rw [e6]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_pos hΛ0 10).le)
      (Real.rpow_nonneg h𝔟0.le _)
    nlinarith

/-- A join after `i_*` (§20.2 [sub:closure-4]) for a source of probability columns: the real trace
cut at `𝔟^{b_s/2}`, the change (20.1) [eq:W23] and the normalization restore the Gram, multiply
`‖B‖²` by at most `1 + 8𝔟^{−α}`, lose at most `4C₁bk𝔟^{−b_s/2}` directions and change the uniform
fourth constant `f` to at most `1.1f + 1`. -/
theorem listSphere_join (Cst P C₁ Ab : ℝ) (hC : 1 ≤ Cst) (hP : 0 < P) (hC₁ : 1 ≤ C₁)
    (hAb : 1 ≤ Ab) : ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d d' : RespData l), EdgeEndState d Cst P u 𝔟 → SrcJoinOK d d' 𝔟 C₁ →
    ∀ (kk : ℕ) (S₀ : Matrix (Site l) (Fin kk) ℝ) (b f : ℝ) (q : Src l kk), 0 ≤ b → 0 ≤ f →
    (∀ x i, 0 ≤ S₀ x i) → (∀ i, ∑ x, S₀ x i = 1) → ListSrc S₀ b q →
    (∀ v : Fin kk → ℝ, |Rq d (colVec q.1 v) - ∑ j, (q.2 *ᵥ v) j ^ 2| ≤
      3 * 𝔟 ^ (-alExp) * ∑ j, (q.2 *ᵥ v) j ^ 2) →
    DirFourth d f q →
    let q' := srcJoin (𝔟 ^ (bsExp / 2)) d d' q
    ListSrc S₀ (b * (1 + 8 * 𝔟 ^ (-alExp))) q' ∧ srcGram d' q'.1 = q'.2 ∧
      (q.2.rank : ℝ) - 4 * C₁ * b * kk * 𝔟 ^ (-(bsExp / 2)) ≤ q'.2.rank ∧
      DirFourth d' (1.1 * f + 1) q' := by
  obtain ⟨Ca, u₁, hCa, habs⟩ := listSphere_abs Cst P hC hP
  have hexp : (0 : ℝ) < 3 * bsExp / 2 - 3 * aExp := by norm_num [bsExp, aExp]
  have hCA : (0 : ℝ) < Ca * Ab := mul_pos (by linarith) (by linarith)
  have hev : ∀ᶠ 𝔟 : ℝ in Filter.atTop, 1 ≤ 𝔟 ∧ 𝔟 ^ (-alExp) ≤ 1 / 400 ∧
      Ca * Ab * Real.log 𝔟 * 𝔟 ^ (-(3 * bsExp / 2 - 3 * aExp)) ≤ 1 / 625 := by
    have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < alExp by norm_num [alExp])).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 400 by norm_num))
    have h2 := (isLittleO_log_rpow_atTop hexp).bound
      (show (0 : ℝ) < 1 / (625 * (Ca * Ab)) from div_pos one_pos (mul_pos (by norm_num) hCA))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h1, h2] with 𝔟 e0 e1 e2
    refine ⟨e0, e1, ?_⟩
    have h𝔟0 : 0 < 𝔟 := by linarith
    have hX : 0 < 𝔟 ^ (3 * bsExp / 2 - 3 * aExp) := Real.rpow_pos_of_pos h𝔟0 _
    rw [Real.norm_of_nonneg (Real.log_nonneg e0), Real.norm_of_nonneg hX.le] at e2
    rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, div_le_iff₀ hX]
    have h3 := mul_le_mul_of_nonneg_left e2 hCA.le
    have h4 : Ca * Ab * (1 / (625 * (Ca * Ab)) * 𝔟 ^ (3 * bsExp / 2 - 3 * aExp)) =
        1 / 625 * 𝔟 ^ (3 * bsExp / 2 - 3 * aExp) := by
      have hCa0 : Ca ≠ 0 := by positivity
      have hAb0 : Ab ≠ 0 := by positivity
      field_simp
    linarith
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max (max b₀ 1 ^ Ab) u₁) 3,
    fun u 𝔟 hu h𝔟0 h𝔟u hu𝔟 l _ d d' hd hj kk S₀ b f q hb hf h0 h1 hq hg hfour => ?_⟩
  have hub : max b₀ 1 ^ Ab ≤ u :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu1 : u₁ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu3 : 3 ≤ u := le_trans (le_max_right _ _) hu
  have hu0 : 0 < u := by linarith
  have h𝔟b : max b₀ 1 ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (le_trans zero_le_one (le_max_right _ _)) h𝔟0.le
      (lt_of_lt_of_le one_pos hAb)).1 (hub.trans hu𝔟)
  obtain ⟨h𝔟1, h𝔟a, h𝔟T⟩ := hb₀ 𝔟 (le_trans (le_max_left _ _) h𝔟b)
  obtain ⟨-, hmix⟩ := habs u 𝔟 hu1 h𝔟1 l d hd
  obtain ⟨-, hd', -, h𝔥, hsand⟩ := hj
  obtain ⟨hroot, hy, -⟩ := hd
  have hΛ0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hΛA : Real.log u ≤ Ab * Real.log 𝔟 := by
    have h := Real.log_le_log hu0 hu𝔟
    rwa [Real.log_rpow h𝔟0] at h
  have hT : 0 ≤ Ca * Real.log u * 𝔟 ^ (3 * aExp) :=
    mul_nonneg (mul_nonneg (by linarith) hΛ0) (Real.rpow_nonneg h𝔟0.le _)
  have ha : 0 < 𝔟 ^ (-alExp) := Real.rpow_pos_of_pos h𝔟0 _
  have hsq : ∀ x : ℝ, (𝔟 ^ x) ^ 2 = 𝔟 ^ (x * 2) := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
    norm_num
  have hζ : 𝔟 ^ (-(3 * bsExp / 4)) ≤ (𝔟 ^ (-alExp)) ^ 2 := by
    rw [hsq]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bsExp, alExp])
  have hετ : (𝔟 ^ (-bsExp)) ^ 2 * 𝔟 ^ (bsExp / 2) ≤ (𝔟 ^ (-(3 * bsExp / 4))) ^ 2 := by
    rw [hsq, hsq, ← Real.rpow_add h𝔟0]
    exact le_of_eq (congrArg (fun x : ℝ => 𝔟 ^ x) (by ring))
  have hη : Ca * Real.log u * 𝔟 ^ (3 * aExp) * (𝔟 ^ (-(3 * bsExp / 4))) ^ 2 ≤ 1 / 625 := by
    have e : 𝔟 ^ (3 * aExp) * (𝔟 ^ (-(3 * bsExp / 4))) ^ 2 =
        𝔟 ^ (-(3 * bsExp / 2 - 3 * aExp)) := by
      rw [hsq, ← Real.rpow_add h𝔟0]
      exact congrArg (fun x : ℝ => 𝔟 ^ x) (by ring)
    rw [mul_assoc, e]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔟0.le _)) h𝔟T
    have := mul_le_mul_of_nonneg_left hΛA (show (0 : ℝ) ≤ Ca by linarith)
    linarith
  obtain ⟨hPq, B, hqB, hBP0, hBnorm⟩ := hq
  have hq' : ListSrc S₀ b q := ⟨hPq, B, hqB, hBP0, hBnorm⟩
  have hSP : q.1 * q.2 = q.1 := by rw [hqB, Matrix.mul_assoc, hBP0]
  have hL := hroot.2.2.2.2.1
  have hF := listSphere_psd (p := 1.02) hL
  have htr := listJoin_trace hroot (fun x => (hy x).2) hF h𝔥 h0 h1 hb hq'
  have hτ : 0 < 𝔟 ^ (bsExp / 2) := Real.rpow_pos_of_pos h𝔟0 _
  have hPdef : srcCut (𝔟 ^ (bsExp / 2)) d q = q.2 * lowProj (𝔟 ^ (bsExp / 2))
      ((diagonal (jumpRinv d) * q.1)ᵀ * dpow 1.02 (realL d) *
        (diagonal (jumpRinv d) * q.1)) := by
    unfold srcCut
    rfl
  obtain ⟨hPo, h0P, hrank, hquad⟩ := listSphere_restrict d hF hτ q hPq hSP htr hPdef
  have hcut : ∀ w : Fin kk → ℝ, srcCut (𝔟 ^ (bsExp / 2)) d q *ᵥ w = w →
      ∑ s, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ
          fun a => ((jumpRinv d a * (q.1 *ᵥ w) a : ℝ) : ℂ)) s‖ ^ 2 ≤
        𝔟 ^ (bsExp / 2) * ∑ j, w j ^ 2 := by
    intro w hw
    have e0 : (fun a => ((jumpRinv d a * (q.1 *ᵥ w) a : ℝ) : ℂ)) =
        fun a => ((((diagonal (jumpRinv d) * q.1) *ᵥ w) a : ℝ) : ℂ) := by
      funext a
      rw [← mulVec_mulVec, mulVec_diagonal]
    have e1 : ∑ s, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ
        fun a => ((((diagonal (jumpRinv d) * q.1) *ᵥ w) a : ℝ) : ℂ)) s‖ ^ 2 =
        ((diagonal (jumpRinv d) * q.1) *ᵥ w) ⬝ᵥ
          (dpow 1.02 (realL d) *ᵥ ((diagonal (jumpRinv d) * q.1) *ᵥ w)) := by
      apply Complex.ofReal_injective
      rw [(listSphere_half hL _).2.1, listSphere_real]
    rw [e0, e1]
    exact hquad w hw
  obtain ⟨hsrc, hgram, hsnd, hfour'⟩ := listSphere_core d d' hT ha h𝔟a hζ hετ hη hroot hd'
    hsand hmix S₀ q hb hf hq' hg hfour hPo h0P hcut
  intro q'
  refine ⟨hsrc, hgram, ?_, hfour'⟩
  have e2 : q'.2 = srcCut (𝔟 ^ (bsExp / 2)) d q := hsnd
  rw [e2]
  refine le_trans ?_ hrank
  refine sub_le_sub_left ?_ _
  rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ hτ.le
  have h : (0 : ℝ) ≤ C₁ * b * kk :=
    mul_nonneg (mul_nonneg (by linarith) hb) (Nat.cast_nonneg _)
  linarith

end AndersonEdge
