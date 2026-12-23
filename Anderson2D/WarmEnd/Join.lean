module

public import Anderson2D.WarmEnd.AbsCut
public import Anderson2D.Source.PairOps

/-!
# The direction bounds across a join

(26.9) [low:B:9] and (26.10) [low:B:10].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists Anderson2D.Return
open Anderson2D.Stage Anderson2D.Regrade
open Filter

noncomputable section

namespace Anderson2D.RLists

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### Vectors -/

section Vectors

variable {ι : Type*} [Fintype ι]

/-- `u^*u` is the sum of the squared moduli. -/
private theorem join_sq (z : ι → ℂ) : star z ⬝ᵥ z = ((∑ a, ‖z a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun a _ => Complex.conj_mul' _

/-- The sesquilinear form of a real matrix at a real vector. -/
private theorem join_real (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    star (fun a => (x a : ℂ)) ⬝ᵥ (M.map Complex.ofReal *ᵥ fun a => (x a : ℂ)) =
      ((x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- The Cauchy–Schwarz inequality. -/
private theorem join_cs (a b : ι → ℂ) :
    ‖star a ⬝ᵥ b‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h : ‖star a ⬝ᵥ b‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
      rw [norm_mul, Pi.star_apply, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The quadratic form of `MᵀGM`. -/
private theorem join_form {κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (G : Matrix ι ι ℝ)
    (v : κ → ℝ) : v ⬝ᵥ ((Mᵀ * G * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (G *ᵥ (M *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [Fintype ι] in
/-- The rank is subadditive. -/
private theorem join_rank [Finite ι] (X Y : Matrix ι ι ℝ) :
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

/-- A real orthogonal projection is a contraction. -/
private theorem join_contract {P : Matrix ι ι ℝ} (hs : P.IsSymm) (hP : P * P = P) (v : ι → ℝ) :
    ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h1 : ∑ j, (P *ᵥ v) j ^ 2 = v ⬝ᵥ (P *ᵥ v) := by
    have h : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, mulVec_mulVec, hP, dotProduct_comm]
    simpa only [dotProduct, sq] using h
  have h2 : 0 ≤ ∑ j, (v j - (P *ᵥ v) j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 : ∑ j, (v j - (P *ᵥ v) j) ^ 2 =
      (∑ j, v j ^ 2) - 2 * (v ⬝ᵥ (P *ᵥ v)) + ∑ j, (P *ᵥ v) j ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

end Vectors

/-! ### The half power `|C|^{.51}` -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real symmetric matrix and every function of it in one orthonormal eigenbasis. -/
private theorem join_spec {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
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

/-- A matrix with orthonormal columns is an isometry. -/
private theorem join_isom {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (y : ι → ℂ) :
    ∑ a, ‖(V *ᵥ y) a‖ ^ 2 = ∑ a, ‖y a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← join_sq, ← join_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec]

/-- `h = |C|^{.51}`: it is Hermitian, `h² = |C|^{1.02} ⪯ |C|` and `‖h‖ ≤ 1`. -/
private theorem join_half {L : Matrix ι ι ℝ} (hL : L.IsSymm) (g : ι → ℂ) :
    ((dpow 0.51 L).map Complex.ofReal)ᴴ = (dpow 0.51 L).map Complex.ofReal ∧
    ((∑ a, ‖((dpow 0.51 L).map Complex.ofReal *ᵥ g) a‖ ^ 2 : ℝ) : ℂ) =
        star g ⬝ᵥ ((dpow 1.02 L).map Complex.ofReal *ᵥ g) ∧
      ∑ a, ‖((dpow 0.51 L).map Complex.ofReal *ᵥ g) a‖ ^ 2 ≤
        (star g ⬝ᵥ ((dpow 1 L).map Complex.ofReal *ᵥ g)).re ∧
      ∑ a, ‖((dpow 0.51 L).map Complex.ofReal *ᵥ g) a‖ ^ 2 ≤ ∑ a, ‖g a‖ ^ 2 := by
  obtain ⟨U, lam, hU1, hU2, hcfc⟩ := join_spec hL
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
    rw [hmul, join_isom hV1]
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
      exact join_isom (by rw [conjTranspose_conjTranspose, hV2]) g
    rw [hnorm, ← h]
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)

end Spectral

/-! ### The two states of a join -/

/-- `C = RGR` entrywise, `R = diag √(βy)`. -/
private theorem join_C (d : RespData l) (hβ : 0 < d.β) (a b : Site l) :
    d.C a b = ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.G a b *
      ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) := by
  have h : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  rw [RespData.C, of_apply, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  push_cast
  linear_combination
    (-(((Real.sqrt (d.y a) : ℝ) : ℂ) * d.G a b * ((Real.sqrt (d.y b) : ℝ) : ℂ))) * h

/-- `RG = CR⁻¹`. -/
private theorem join_RG (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) :
    Rmat d * d.G = d.C * diagonal (fun x => (jumpRinv d x : ℂ)) := by
  ext a b
  have hb : ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy b))).ne'
  rw [mul_diagonal, Rmat, diagonal_mul, join_C d hβ, jumpRinv, Complex.ofReal_inv,
    mul_inv_cancel_right₀ hb]

/-- At a positive solution `Im G` is symmetric and `wᵀ(Im G)w = ‖RGw‖²` for real `w`. -/
private theorem join_ward (d : RespData l) (hd : SrcRoot d) :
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
    rw [transpose_apply, join_C d hβ, join_C d hβ] at h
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
    rw [join_RG d hβ hy, ← mulVec_mulVec]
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
      rw [join_C d hβ, Complex.im_mul_ofReal, Complex.im_ofReal_mul]
    have ha : Real.sqrt (d.β * d.y a) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy a))).ne'
    have hb : Real.sqrt (d.β * d.y b) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hβ (hy b))).ne'
    rw [hC, hz]
    simp only [jumpRinv]
    field_simp
  rw [hq, Rq, hvec, l2sq]
  apply Complex.ofReal_injective
  rw [← join_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h4, join_real]

/-- (26.9) [low:B:9] before the normalization: `R⁺G⁺ = r(RG + E)` on real vectors with `E =
|C|^{.51}F|C|^{.51}R⁻¹`, and `c⁺ = r⁴c`. -/
private theorem join_out {d d' : RespData l} {ε ζ : ℝ} (hd : SrcRoot d) (hd' : SrcRoot d')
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
    rw [join_RG d' hd'.2.1 hd'.2.2.1, hC, ← hD, hrdef]
    simp only [Matrix.mul_assoc]
  have hz : diagonal (fun x => (jumpRinv d x : ℂ)) *ᵥ (fun a => (w a : ℂ)) =
      fun a => ((jumpRinv d a * w a : ℝ) : ℂ) := by
    funext a
    rw [mulVec_diagonal, Complex.ofReal_mul]
  funext a
  rw [hRG, join_RG d hβ hy, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hz,
    mulVec_diagonal, add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The second line of (26.9) [low:B:9]: `‖|C|^{.51}g‖_{4,c} ≤ T^{1/2}‖g‖₂` when the mixed norm of
`|C|` is at most `T`. -/
private theorem join_quad (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hL : (realL d).IsSymm)
    {T : ℝ} (hmix : MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal) T)
    (g : Site l → ℂ) :
    fourthC d.mass ((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ g) ≤
      T ^ 2 * (∑ a, ‖g a‖ ^ 2) ^ 2 := by
  obtain ⟨H, hH⟩ : ∃ H, H = (dpow 0.51 (realL d)).map Complex.ofReal := ⟨_, rfl⟩
  have hHH : Hᴴ = H := by rw [hH]; exact (join_half hL g).1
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
    refine (join_half hL z).2.2.1.trans ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    simp only [norm_mul, Pi.star_apply, norm_star]
    refine (Anderson2D.Unif.dynGenF_holder _ hc z _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmix z)
      (Anderson2D.Unif.dynGenF_wNorm43_nonneg _ hc _)).trans_eq ?_
    ring
  have h5 : F ^ 2 ≤ T * wNorm (4 / 3) d.mass z ^ 2 * ∑ a, ‖g a‖ ^ 2 := by
    have e : star z ⬝ᵥ y = star (H *ᵥ z) ⬝ᵥ g := by
      rw [star_mulVec, ← dotProduct_mulVec, hHH, ← hy]
    have h := join_cs (H *ᵥ z) g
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

/-! ### The restriction before the correction -/

/-- The restriction `srcCut` of §26.4: an orthogonal projection below that of the source, at most
`2C₁Bkk/τ` directions lost, and `‖|C|^{.51}R⁻¹Sw‖² ≤ τ‖w‖²` on its range. -/
private theorem join_cut (d : RespData l) (hroot : SrcRoot d) (hy : ∀ x, d.y x ≤ 2)
    {C₁ τ B : ℝ} (hC₁ : 0 ≤ C₁) (hτ : 0 < τ) (hB : 0 ≤ B)
    (h𝔥 : ∀ x, dpow 1.02 (realL d) x x ≤ C₁ * jumpW d x)
    (p : Fin kk → Site l) (q : Src l kk) (hsupp : ∀ x, (∀ i, p i ≠ x) → ∀ j, q.1 x j = 0)
    (hP : IsOrthProj q.2) (hSP : q.1 * q.2 = q.1)
    (hnorm : ∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) :
    IsOrthProj (srcCut τ d q) ∧ q.2 * srcCut τ d q = srcCut τ d q ∧
      (q.2.rank : ℝ) - 2 * C₁ * B * kk / τ ≤ (srcCut τ d q).rank ∧
      ∀ w : Fin kk → ℝ, srcCut τ d q *ᵥ w = w →
        ∑ a, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ
            fun a => ((jumpRinv d a * (q.1 *ᵥ w) a : ℝ) : ℂ)) a‖ ^ 2 ≤ τ * ∑ j, w j ^ 2 := by
  obtain ⟨-, hβ, hy0, -, hL, -⟩ := hroot
  obtain ⟨F, hF⟩ : ∃ F, F = dpow 1.02 (realL d) := ⟨_, rfl⟩
  have hFsq : ∀ x : Site l → ℝ, ∑ a, ‖((dpow 0.51 (realL d)).map Complex.ofReal *ᵥ
      fun a => (x a : ℂ)) a‖ ^ 2 = x ⬝ᵥ (F *ᵥ x) := fun x => by
    apply Complex.ofReal_injective
    rw [(join_half hL _).2.1, ← hF, join_real]
  have hFpsd : F.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [hF]
      exact cfc_predicate _ _
    · rw [star_trivial, ← hFsq]
      exact Finset.sum_nonneg fun a _ => sq_nonneg _
  obtain ⟨H, hH⟩ : ∃ H, H = diagonal (jumpRinv d) * q.1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Hᵀ * F * H := ⟨_, rfl⟩
  have hApsd : A.PosSemidef := by
    have h := hFpsd.conjTranspose_mul_mul_same H
    rwa [conjTranspose_eq_transpose_of_trivial, ← hA] at h
  have hAs : Aᵀ = A := by
    have h := hApsd.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨E, hE⟩ : ∃ E, E = lowProj τ A := ⟨_, rfl⟩
  have hcut : srcCut τ d q = q.2 * E := by
    rw [hE, hA, hH, hF]
    rfl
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
  have htr : A.trace ≤ B * (kk * (2 * C₁)) := by
    obtain ⟨G, hG⟩ : ∃ G, G = diagonal (jumpRinv d) * F * diagonal (jumpRinv d) := ⟨_, rfl⟩
    have hGpsd : G.PosSemidef := by
      have h := hFpsd.conjTranspose_mul_mul_same (diagonal (jumpRinv d))
      rwa [diagonal_conjTranspose, star_trivial, ← hG] at h
    have e : A = q.1ᵀ * G * q.1 := by
      rw [hA, hH, hG]
      simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    have hs : ∀ x ∉ Finset.univ.image p, ∀ j, q.1 x j = 0 := fun x hx =>
      hsupp x fun i hi => hx (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    have h1 := trace_support_le (s := Real.sqrt B) hGpsd q.1 (Finset.univ.image p) hs
      (fun u => by rw [Real.sq_sqrt hB]; exact hnorm u)
    rw [← e, Real.sq_sqrt hB] at h1
    have h2 : ∀ x, G x x ≤ 2 * C₁ := fun x => by
      have hby : 0 < d.β * d.y x := mul_pos hβ (hy0 x)
      have hr : jumpRinv d x * jumpRinv d x = (d.β * d.y x)⁻¹ := by
        simp only [jumpRinv]
        rw [← mul_inv, Real.mul_self_sqrt hby.le]
      have e1 : G x x = (d.β * d.y x)⁻¹ * F x x := by
        rw [hG, mul_diagonal, diagonal_mul, ← hr]
        ring
      rw [e1, inv_mul_le_iff₀ hby, hF]
      refine (h𝔥 x).trans ?_
      have := mul_le_mul_of_nonneg_left (hy x) (mul_nonneg hC₁ hby.le)
      unfold jumpW
      nlinarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB)
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => h2 x).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg zero_le_two hC₁)
    exact_mod_cast Finset.card_image_le.trans (by simp)
  rw [hcut]
  refine ⟨⟨?_, ?_⟩, h0P, ?_, fun w hw => ?_⟩
  · rw [IsSymm, transpose_mul, hEs.eq, hP.1.eq, hcomm]
  · rw [Matrix.mul_assoc, hEP, h0P]
  · have h1 : q.2 = q.2 * E + q.2 * (1 - E) := by
      rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have h2 : q.2.rank ≤ (q.2 * E).rank + (1 - E).rank := by
      have h := join_rank (q.2 * E) (q.2 * (1 - E))
      rw [← h1] at h
      exact h.trans (Nat.add_le_add_left (rank_mul_le_right _ _) _)
    have h3 : ((1 - E).rank : ℝ) ≤ 2 * C₁ * B * kk / τ := by
      rw [le_div_iff₀ hτ, mul_comm]
      exact hErank.trans (htr.trans_eq (by ring))
    have h4 : (q.2.rank : ℝ) ≤ (q.2 * E).rank + (1 - E).rank := by exact_mod_cast h2
    linarith
  · have hEw : E *ᵥ w = w := by
      calc E *ᵥ w = E *ᵥ ((q.2 * E) *ᵥ w) := by rw [hw]
        _ = (q.2 * E) *ᵥ w := by rw [mulVec_mulVec, hEP]
        _ = w := hw
    have e0 : (fun a => ((jumpRinv d a * (q.1 *ᵥ w) a : ℝ) : ℂ)) =
        fun a => (((H *ᵥ w) a : ℝ) : ℂ) := by
      funext a
      rw [hH, ← mulVec_mulVec, mulVec_diagonal]
    rw [e0, hFsq]
    have e1 : (H *ᵥ w) ⬝ᵥ (F *ᵥ (H *ᵥ w)) = w ⬝ᵥ (A *ᵥ w) := by
      rw [hA, join_form]
    have e2 : w ⬝ᵥ ((E * A * E) *ᵥ w) = w ⬝ᵥ (A *ᵥ w) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hEw, dotProduct_mulVec, ← mulVec_transpose,
        hEs.eq, hEw]
    rw [e1, ← e2]
    exact hEquad w

/-! ### The restriction, the correction and the normalization -/

/-- `‖x + e‖² ≥ (1 − a)‖x‖² − ‖e‖²/a`. -/
private theorem join_young (x e : ℂ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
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
private theorem join_pow4 (x e : ℂ) :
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

/-- (26.9) [low:B:9] and the join half of (26.10) [low:B:10] from the lines that they use: the
diagonal bound of `|C|^{1.02}`, the sandwich form, the mixed norm `T` of `|C|`, and the numerical
conditions on the errors `a`, `ζ`, `ε` and the cut `τ`. -/
private theorem join_core (d d' : RespData l) {C₁ T τ ε ζ a B f dim : ℝ} (hC₁ : 0 ≤ C₁)
    (hT : 0 ≤ T) (hτ : 0 < τ) (ha : 0 < a) (ha' : a ≤ 1 / 400) (hζ : ζ ≤ a ^ 2)
    (hετ : ε ^ 2 * τ ≤ ζ ^ 2) (hη : T * ζ ^ 2 ≤ 1 / 625)
    (hd : SrcRoot d) (hd' : SrcRoot d') (hy : ∀ x, d.y x ≤ 2)
    (h𝔥 : ∀ x, dpow 1.02 (realL d) x x ≤ C₁ * jumpW d x) (hj : JumpSand d d' ε ζ)
    (hmix : MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal) T)
    (p : Fin kk → Site l) (q : Src l kk) (hB : 0 ≤ B) (hf : 0 ≤ f)
    (hsupp : ∀ x, (∀ i, p i ≠ x) → ∀ j, q.1 x j = 0) (hP : IsOrthProj q.2)
    (hSP : q.1 * q.2 = q.1)
    (hnorm : ∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2)
    (hdim : dim ≤ (q.2.rank : ℝ))
    (hgram : ∀ v : Fin kk → ℝ, |Rq d (colVec q.1 v) - ∑ j, (q.2 *ᵥ v) j ^ 2| ≤
      3 * a * ∑ j, (q.2 *ᵥ v) j ^ 2)
    (hfour : DirFourth d f q) :
    SrcIn d' p (B * (1 + 8 * a)) (dim - 2 * C₁ * B * kk / τ) (srcJoin τ d d' q) ∧
      DirFourth d' (1.1 * f + 1) (srcJoin τ d d' q) := by
  obtain ⟨F, r, hr, hrζ, hF, hmass, hout⟩ := join_out hd hd' hj
  obtain ⟨hPo, h0P, hrank, hcut⟩ := join_cut d hd hy hC₁ hτ hB h𝔥 p q hsupp hP hSP hnorm
  obtain ⟨P, hPdef⟩ : ∃ P, P = srcCut τ d q := ⟨_, rfl⟩
  rw [← hPdef] at hPo h0P hrank hcut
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
      exact (join_half hL _).2.2.2
    · have h := join_quad d hc hL hmix (F *ᵥ (H *ᵥ zc))
      rw [← hH] at h
      refine h.trans ?_
      have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun s _ => sq_nonneg _) hFg 2
      refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg T)).trans_eq ?_
      ring
  -- the Gram after the correction
  obtain ⟨hGs, hward⟩ := join_ward d' hd'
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
      rw [hA, srcGram, join_form, e, hward]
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
      exact Finset.sum_le_sum fun s _ => join_young _ _ ha ha1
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
  refine ⟨⟨fun x hx j => ?_, hPo, ?_, ?_, fun v => ?_, ?_⟩, fun v => ?_⟩
  · change (q.1 * P * N) x j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun m _ => by rw [hsupp x hx m, zero_mul], zero_mul]
  · change q.1 * P * N * P = q.1 * P * N
    rw [Matrix.mul_assoc _ N, hNP]
  · change srcGram d' (q.1 * P * N) = P
    have h : srcGram d' (q.1 * P * N) = N * A * N := by
      rw [hA]
      simp only [srcGram, transpose_mul, hNs.eq, Matrix.mul_assoc]
    rw [h, hNAN]
  · change (∑ x, ((q.1 * P * N) *ᵥ v) x ^ 2) ≤ B * (1 + 8 * a) * (∑ j, v j ^ 2)
    rw [hcol, mul_assoc]
    refine (hnorm _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact (hNle v).trans
      (mul_le_mul_of_nonneg_left (join_contract hPo.1 hPo.2 v) (by positivity))
  · change dim - 2 * C₁ * B * kk / τ ≤ (P.rank : ℝ)
    linarith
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
      exact div_le_div_of_nonneg_right (join_pow4 _ _) (hc s).le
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

/-! ### (26.9) and (26.10) -/

/-- (26.9) [low:B:9] with the join half of (26.10) [low:B:10]: the restriction, the correction and
the normalization of Lemma 10 [co:source] on the whole sphere. -/
theorem dir_join (Cst CY C₁ : ℝ) (hC : 1 ≤ Cst) (hCY : 1 ≤ CY) (hC₁ : 1 ≤ C₁) : ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔟 → 𝔟 ≤ 2 * 𝔪 → Real.log 𝔪 ≤ 𝔟 ^ (1e-8 : ℝ) →
    ∀ (l : ℕ) [NeZero l] (d d' : RespData l), 𝔪 / (CY * Real.log 𝔪) ≤ d.m → d.m ≤ CY * 𝔪 →
    EndState d Cst 𝔪 𝔟 → SrcJoinOK d d' 𝔟 C₁ →
    ∀ (kk : ℕ) (p : Fin kk → Site l) (B f dim : ℝ) (q : Src l kk), 0 ≤ B → 0 ≤ f →
    (∀ x, (∀ i, p i ≠ x) → ∀ j, q.1 x j = 0) → IsOrthProj q.2 → q.1 * q.2 = q.1 →
    (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) → dim ≤ (q.2.rank : ℝ) →
    (∀ v : Fin kk → ℝ, |Rq d (colVec q.1 v) - ∑ j, (q.2 *ᵥ v) j ^ 2| ≤
      3 * 𝔟 ^ (-alExp) * ∑ j, (q.2 *ᵥ v) j ^ 2) →
    DirFourth d f q →
    let q' := srcJoin (𝔟 ^ (bsExp / 2)) d d' q
    SrcIn d' p (B * (1 + 8 * 𝔟 ^ (-alExp))) (dim - 2 * C₁ * B * kk * 𝔟 ^ (-(bsExp / 2))) q' ∧
      DirFourth d' (1.1 * f + 1) q' := by
  obtain ⟨Cr, 𝔪₁, hCr, hrow⟩ := abs_row Cst CY hC hCY
  have h1 : ∀ᶠ b : ℝ in atTop, b ^ (-alExp) ≤ 1 / 400 :=
    (tendsto_rpow_neg_atTop (by norm_num [alExp])).eventually (ge_mem_nhds (by norm_num))
  have h2 : ∀ᶠ b : ℝ in atTop, Cr * b ^ (-(4e-6 : ℝ)) ≤ 1 / 625 := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4e-6 by norm_num)).const_mul Cr
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨𝔪₀, h𝔪₀⟩ :=
    eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop (max 6 (2 * 𝔪₁)))))
  refine ⟨𝔪₀, fun 𝔪 𝔟 h𝔟 h𝔟2 hlog l _ d d' hm1 hm2 hE hJ kk p B f dim q hB hf hsupp hP hSP
    hnorm hdim hgram hfour => ?_⟩
  obtain ⟨ha, hη, hbig⟩ := h𝔪₀ 𝔟 h𝔟
  have h6 : 6 ≤ 𝔟 := (le_max_left _ _).trans hbig
  have h𝔪1 : 𝔪₁ ≤ 𝔪 := by
    have := (le_max_right _ _).trans hbig
    linarith
  have h𝔪3 : 3 ≤ 𝔪 := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  obtain ⟨-, hmix⟩ := hrow 𝔪 𝔟 h𝔪1 h𝔟1 h𝔟2 l d hm1 hm2 hE
  obtain ⟨hroot, hroot', hy, h𝔥, hjs⟩ := hJ
  have hΛ0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hζ : 𝔟 ^ (-(3 * bsExp / 4)) ≤ (𝔟 ^ (-alExp)) ^ 2 := by
    rw [← Real.rpow_natCast (𝔟 ^ (-alExp)), ← Real.rpow_mul h𝔟0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bsExp, alExp])
  have hετ : (𝔟 ^ (-bsExp)) ^ 2 * 𝔟 ^ (bsExp / 2) ≤ (𝔟 ^ (-(3 * bsExp / 4))) ^ 2 := by
    refine le_of_eq ?_
    rw [← Real.rpow_natCast (𝔟 ^ (-bsExp)), ← Real.rpow_natCast (𝔟 ^ (-(3 * bsExp / 4))),
      ← Real.rpow_mul h𝔟0.le, ← Real.rpow_mul h𝔟0.le, ← Real.rpow_add h𝔟0]
    congr 1
    push_cast
    ring
  have hTζ : Cr * Real.log 𝔪 * 𝔟 ^ (3 * aExp) * (𝔟 ^ (-(3 * bsExp / 4))) ^ 2 ≤ 1 / 625 := by
    have e : 𝔟 ^ (1e-8 : ℝ) * 𝔟 ^ (3 * aExp) * (𝔟 ^ (-(3 * bsExp / 4))) ^ 2 =
        𝔟 ^ (1e-8 + 3 * aExp - 3 * bsExp / 2) := by
      rw [← Real.rpow_natCast (𝔟 ^ (-(3 * bsExp / 4))), ← Real.rpow_mul h𝔟0.le,
        ← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0]
      congr 1
      push_cast
      ring
    have h3 : 𝔟 ^ (1e-8 + 3 * aExp - 3 * bsExp / 2) ≤ 𝔟 ^ (-(4e-6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [aExp, bsExp])
    calc Cr * Real.log 𝔪 * 𝔟 ^ (3 * aExp) * (𝔟 ^ (-(3 * bsExp / 4))) ^ 2
        ≤ Cr * 𝔟 ^ (1e-8 : ℝ) * 𝔟 ^ (3 * aExp) * (𝔟 ^ (-(3 * bsExp / 4))) ^ 2 := by gcongr
      _ = Cr * 𝔟 ^ (1e-8 + 3 * aExp - 3 * bsExp / 2) := by
          rw [← e]
          ring
      _ ≤ Cr * 𝔟 ^ (-(4e-6 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ 1 / 625 := hη
  have h := join_core d d' (C₁ := C₁) (T := Cr * Real.log 𝔪 * 𝔟 ^ (3 * aExp))
    (τ := 𝔟 ^ (bsExp / 2)) (ε := 𝔟 ^ (-bsExp)) (ζ := 𝔟 ^ (-(3 * bsExp / 4)))
    (a := 𝔟 ^ (-alExp)) (B := B) (f := f) (dim := dim) (by linarith)
    (mul_nonneg (mul_nonneg (by linarith) hΛ0) (Real.rpow_nonneg h𝔟0.le _))
    (Real.rpow_pos_of_pos h𝔟0 _) (Real.rpow_pos_of_pos h𝔟0 _) ha hζ hετ hTζ hroot hroot'
    (fun x => (hy x).2) h𝔥 hjs hmix p q hB hf hsupp hP hSP hnorm hdim hgram hfour
  intro q'
  rw [Real.rpow_neg h𝔟0.le (bsExp / 2), ← div_eq_mul_inv]
  exact h

/-- The numerical step of (26.10) [low:B:10] for stages of length at least one. -/
theorem join_rate {g : ℝ} (hg : 1 ≤ g) : 1.1 * Real.exp (-(g / 2)) ≤ Real.exp (-(g / 3)) := by
  have h : (1.1 : ℝ) ≤ Real.exp (g / 6) := by
    refine le_trans ?_ (Real.add_one_le_exp (g / 6))
    norm_num
    linarith
  have e : Real.exp (-(g / 3)) = Real.exp (g / 6) * Real.exp (-(g / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The recurrence (26.10) [low:B:10] over the stages: from `F₀ ≤ B/2` with `B ≥ 8C₂` every `F_j ≤
B`, and at the end the contribution of `F₀` is `e^{−(s_N − s_0)/3}F₀`. -/
theorem join_rec {N : ℕ} {F g : ℕ → ℝ} {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hg : ∀ j < N, 1 ≤ g j)
    (h : ∀ j < N, F (j + 1) ≤ Real.exp (-(g j / 3)) * F j + C₂) :
    ∀ j ≤ N, F j ≤ Real.exp (-((∑ i ∈ Finset.range j, g i) / 3)) * F 0 + 4 * C₂ := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, zero_div, neg_zero, Real.exp_zero, one_mul]
    linarith
  | succ n ih =>
    intro hn
    have hn' : n < N := hn
    have hr : Real.exp (-(g n / 3)) ≤ 3 / 4 := by
      have h1 := Real.add_one_le_exp (g n / 3)
      have h2 := hg n hn'
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      linarith
    calc F (n + 1) ≤ Real.exp (-(g n / 3)) * F n + C₂ := h n hn'
      _ ≤ Real.exp (-(g n / 3)) *
          (Real.exp (-((∑ i ∈ Finset.range n, g i) / 3)) * F 0 + 4 * C₂) + C₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hn'.le) (Real.exp_pos _).le) le_rfl
      _ = Real.exp (-((∑ i ∈ Finset.range (n + 1), g i) / 3)) * F 0 +
          (4 * Real.exp (-(g n / 3)) + 1) * C₂ := by
          rw [Finset.sum_range_succ, add_div, neg_add, Real.exp_add]
          ring
      _ ≤ Real.exp (-((∑ i ∈ Finset.range (n + 1), g i) / 3)) * F 0 + 4 * C₂ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hC₂)

end Anderson2D.RLists
