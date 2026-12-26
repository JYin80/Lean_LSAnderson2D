module

public import AndersonEdge.Witness.Augment

/-!
# The finite-dimensional contradiction

§41.3 [inw:35.3]: the vector `η = f − [d + x]P₊ᵀw̄`, the two applications of `G^a` to (41.3)
[eq:D18], the contraction `‖R_βGR_β‖ ≤ 1`, and the conclusion that the shifts of the point lie in
the event of (40.2) [eq:D13].
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.TwoGauss AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### The shifts on the augmented index set -/

/-- The zero extension of the shifts is additive, §40 [sec:det]. -/
private theorem algebra_pad_add {n : ℕ} (r₀ : ℕ) (x y : Fin n → ℝ) :
    padVec r₀ (x + y) = padVec r₀ x + padVec r₀ y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [padVec]

/-- Real diagonal matrices add, §40 [sec:det]. -/
private theorem algebra_rdiag_add {n : Type*} [DecidableEq n] (x y : n → ℝ) :
    rdiag (x + y) = rdiag x + rdiag y := by
  simp [rdiag, diagonal_add]

/-- The zero extension of shifts at most `W` has the operator bound `max(W, 0)`,
§41.3 [inw:35.3]. -/
private theorem algebra_shift_le {n r₀ : ℕ} {W : ℝ} {q : Fin n → ℝ} (hq : ∀ i, |q i| ≤ W)
    (v : EuclideanSpace ℂ (Fin (n + r₀))) :
    ‖toEuclideanLin (rdiag (padVec r₀ q)) v‖ ≤ max W 0 * ‖v‖ := by
  have h1 : ‖rdiag (padVec r₀ q)‖ ≤ max W 0 := by
    rw [rdiag, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [padVec, Fin.append_left]
      exact (hq i).trans (le_max_left _ _)
    · rw [padVec, Fin.append_right, abs_zero]
      exact le_max_right _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
  rw [toLpLin_apply]
  exact l2_opNorm_mulVec _ v

/-- For `η = f − Dv` the shift equation has the error `(1 + DC₊)η − f = D(C₊η − v)`,
§41.3 [inw:35.3]. -/
private theorem algebra_shift_eq {N : ℕ} (D C : Matrix (Fin N) (Fin N) ℂ)
    {f η v : EuclideanSpace ℂ (Fin N)} (hη : η = f - toEuclideanLin D v) :
    toEuclideanLin (1 + D * C) η - f = toEuclideanLin D (toEuclideanLin C η - v) := by
  have h1 : toEuclideanLin (1 + D * C) η = η + toEuclideanLin D (toEuclideanLin C η) := by
    simp only [toLpLin_apply, add_mulVec, one_mulVec, mulVec_mulVec, WithLp.toLp_add]
  have h2 : η - f = -toEuclideanLin D v := by
    nth_rewrite 1 [hη]
    abel
  rw [h1, map_sub, add_sub_right_comm, h2]
  abel

/-- The coordinate row of (40.2) [eq:D13]: `e^{−R} + e^{−900R} ≤ e^{−R/5}` for `R ≥ 1`. -/
private theorem algebra_row {R : ℝ} (hR : 1 ≤ R) :
    Real.exp (-R) + Real.exp (-(900 * R)) ≤ Real.exp (-(R / 5)) := by
  have h1 : Real.exp (-(900 * R)) ≤ Real.exp (-R) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(R / 5)) = Real.exp (-R) * Real.exp (4 / 5 * R) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : 2 ≤ Real.exp (4 / 5 * R) := by
    have h4 := Real.quadratic_le_exp_of_nonneg (x := 4 / 5 * R) (by linarith)
    nlinarith
  rw [h2]
  nlinarith [Real.exp_pos (-R)]

/-! ### The event and the two applications -/

/-- **The forbidden event**, §41.3 [inw:35.3]: if `η = f − [d + p₁ + p₂]v` with `f` on the
appended coordinates, `‖η‖ + ‖f‖ ≤ e^{R/100}`, `‖B₊η‖ ≤ e^{−90R}/2`, `‖v − C₊η‖ ≤ e^{−900R}`, the
shifts at most `W` with `We^{−900R} ≤ e^{−90R}/2`, and `|v_j| ≥ e^{−R/5}` on one list, then the
shifts lie in the event of (40.2) [eq:D13]. -/
theorem witness_of_eq {n r₀ m : ℕ} {R W : ℝ} {Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ}
    {Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ} {𝒟 : Finset (Finset (Fin n))} {d : Fin n → ℝ}
    {p : (Fin n → ℝ) × (Fin n → ℝ)} (f η v : EuclideanSpace ℂ (Fin (n + r₀))) (hR : 1 ≤ R)
    (hf : f ∈ addedSpace n r₀)
    (hη : η = f - toEuclideanLin (rdiag (padVec r₀ (d + p.1 + p.2))) v)
    (hsize : ‖η‖ + ‖f‖ ≤ Real.exp (R / 100))
    (hB : ‖toEuclideanLin Bp η‖ ≤ Real.exp (-(90 * R)) / 2)
    (hC : ‖v - toEuclideanLin Cp η‖ ≤ Real.exp (-(900 * R)))
    (hW : ∀ i, |d i + p.1 i + p.2 i| ≤ W)
    (hW' : W * Real.exp (-(900 * R)) ≤ Real.exp (-(90 * R)) / 2)
    (hD : ∃ D ∈ 𝒟, ∀ i ∈ D, Real.exp (-(R / 5)) ≤ ‖v (Fin.castAdd r₀ i)‖) :
    p ∈ centeredWitness R Cp Bp 𝒟 d := by
  have hq : padVec r₀ (d + p.1 + p.2) = padVec r₀ d + padVec r₀ p.1 + padVec r₀ p.2 := by
    rw [algebra_pad_add, algebra_pad_add]
  have hM : 1 + rdiag (padVec r₀ d + padVec r₀ p.1) * Cp + rdiag (padVec r₀ p.2) * Cp =
      1 + rdiag (padVec r₀ (d + p.1 + p.2)) * Cp := by
    rw [hq, algebra_rdiag_add _ (padVec r₀ p.2), Matrix.add_mul, add_assoc]
  have hC' : ‖toEuclideanLin Cp η - v‖ ≤ Real.exp (-(900 * R)) := by
    rwa [norm_sub_rev]
  have hS : ‖toEuclideanLin (1 + rdiag (padVec r₀ (d + p.1 + p.2)) * Cp) η - f‖ ≤
      Real.exp (-(90 * R)) / 2 := by
    rw [algebra_shift_eq _ Cp hη]
    refine (algebra_shift_le hW _).trans
      ((mul_le_mul_of_nonneg_left hC' (le_max_right _ _)).trans ?_)
    rcases le_total W 0 with h | h
    · rw [max_eq_right h, zero_mul]
      positivity
    · rwa [max_eq_left h]
  obtain ⟨D, hD, hv⟩ := hD
  refine ⟨η, f, hf, D.map (Fin.castAddEmb r₀), Finset.mem_image_of_mem _ hD, hsize, ?_, ?_⟩
  · dsimp only
    rw [hM]
    linarith
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    have h1 := (PiLp.norm_apply_le (v - toEuclideanLin Cp η) (Fin.castAdd r₀ j)).trans hC
    rw [PiLp.sub_apply] at h1
    have h2 := norm_sub_norm_le (v (Fin.castAdd r₀ j)) (toEuclideanLin Cp η (Fin.castAdd r₀ j))
    rw [Fin.castAddEmb_apply]
    linarith [hv j hj, algebra_row hR]

/-- The two applications of `G^a`, §41.3 [inw:35.3]: if `w̄ = G^a(Pη + e)`, then
`B₊η = R^aw̄ − R^aG^ae` and `Pᵀw̄ − C₊η = PᵀG^ae` for `B₊ = R^aG^aP`, `C₊ = PᵀG^aP`. -/
theorem witness_split {V : Type*} [Fintype V] [DecidableEq V] {r m : ℕ} (Ga : Matrix V V ℂ)
    (P : Matrix V (Fin r) ℂ) (Ra : Matrix (Fin m) V ℂ) (wb e : V → ℂ) (η : Fin r → ℂ)
    (hw : wb = Ga *ᵥ (P *ᵥ η + e)) :
    (Ra * Ga * P) *ᵥ η = Ra *ᵥ wb - (Ra * Ga) *ᵥ e ∧
      Pᵀ *ᵥ wb - (Pᵀ * Ga * P) *ᵥ η = (Pᵀ * Ga) *ᵥ e := by
  subst hw
  simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  exact ⟨(add_sub_cancel_right _ _).symm, add_sub_cancel_left _ _⟩

/-! ### The contraction -/

/-- The Ward identity `K*K = (2i)⁻¹(K − K*)` for `K = R_βGR_β`, §41.3 [inw:35.3]. -/
private theorem algebra_ward {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian) {E : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (Rmat d * d.G * Rmat d)ᴴ * (Rmat d * d.G * Rmat d) =
      (2 * Complex.I)⁻¹ • (Rmat d * d.G * Rmat d - (Rmat d * d.G * Rmat d)ᴴ) := by
  have hA : (H - diagonal fun z => (E : ℂ) + (d.β : ℂ) * d.ν z) * d.G = 1 := by
    rw [← root_pencil_eq, hG]
    exact Matrix.mul_nonsing_inv _ hdet
  have hRh : (Rmat d)ᴴ = Rmat d := by
    rw [Rmat, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun z => ?_)
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hR : Rmat d * Rmat d = diagonal fun z => (((E : ℂ) + (d.β : ℂ) * d.ν z).im : ℂ) := by
    rw [Rmat, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun z => ?_)
    have e : ((E : ℂ) + (d.β : ℂ) * d.ν z).im = d.β * d.y z := by simp [RespData.y]
    rw [e, ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ.le (hy z).le)]
  have hI : (imaginaryPart d.G : Matrix (Site l) (Site l) ℂ) =
      (2 * Complex.I)⁻¹ • (d.G - d.Gᴴ) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose]
    ext a b
    simp
    ring
  have hW := Anderson2D.Ward.imaginaryPart_sub_diagonal hH hA
  rw [← hR, hI] at hW
  have e1 : (Rmat d * d.G * Rmat d)ᴴ * (Rmat d * d.G * Rmat d) =
      Rmat d * (d.Gᴴ * (Rmat d * Rmat d) * d.G) * Rmat d := by
    simp only [conjTranspose_mul, hRh, Matrix.mul_assoc]
  have e2 : (Rmat d * d.G * Rmat d)ᴴ = Rmat d * d.Gᴴ * Rmat d := by
    simp only [conjTranspose_mul, hRh, Matrix.mul_assoc]
  rw [e1, e2, ← hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- `v*v = ‖v‖²` on the sites. -/
private theorem algebra_dot_self {l : ℕ} [NeZero l] (v : Site l → ℂ) :
    star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
  rw [dotProduct, l2sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Cauchy–Schwarz `|v*w|² ≤ ‖v‖²‖w‖²` on the sites. -/
private theorem algebra_cs {l : ℕ} [NeZero l] (v w : Site l → ℂ) :
    ‖star v ⬝ᵥ w‖ ^ 2 ≤ l2sq v * l2sq w := by
  have h1 : ‖star v ⬝ᵥ w‖ ≤ ∑ a, ‖v a‖ * ‖w a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `K*K = (2i)⁻¹(K − K*)` gives `‖Kv‖² = Im(v*Kv)`, §41.3 [inw:35.3]. -/
private theorem algebra_form {l : ℕ} [NeZero l] {K : Matrix (Site l) (Site l) ℂ}
    (hK : Kᴴ * K = (2 * Complex.I)⁻¹ • (K - Kᴴ)) (v : Site l → ℂ) :
    l2sq (K *ᵥ v) = (star v ⬝ᵥ (K *ᵥ v)).im := by
  have h1 : star (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = star v ⬝ᵥ ((Kᴴ * K) *ᵥ v) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have h2 : star v ⬝ᵥ (Kᴴ *ᵥ v) = star (star v ⬝ᵥ (K *ᵥ v)) := by
    rw [dotProduct_mulVec, ← star_mulVec, ← star_dotProduct_star, star_star]
  rw [algebra_dot_self, hK, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, h2] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h3
  rw [h3]
  simp
  ring

/-- The contraction `‖R_βGR_β‖ ≤ 1` at the resolvent of a Hermitian pencil with a positive field,
§41.3 [inw:35.3]: `K = R_βGR_β` has `Im K = K*K`. -/
theorem ward_contract {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E : ℝ} {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (v : Site l → ℂ) : l2sq ((Rmat d * d.G * Rmat d) *ᵥ v) ≤ l2sq v := by
  have h1 := algebra_form (algebra_ward hH hβ hy hdet hG) v
  set w := (Rmat d * d.G * Rmat d) *ᵥ v
  have h0 : 0 ≤ l2sq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : l2sq w ≤ ‖star v ⬝ᵥ w‖ := h1.le.trans (Complex.im_le_norm _)
  have h3 : l2sq w ^ 2 ≤ l2sq v * l2sq w := (pow_le_pow_left₀ h0 h2 2).trans (algebra_cs v w)
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [pow_two] at h3
    exact le_of_mul_le_mul_right h3 h

end AndersonEdge
