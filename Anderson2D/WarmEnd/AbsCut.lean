module

public import Anderson2D.WarmEnd.Defs

/-!
# The absolute value and the restriction

(25.5) [low:A:5], (26.4) [low:B:4] and (26.5) [low:B:5] at one state.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists Anderson2D.Return
open Anderson2D.Stage Anderson2D.Regrade

noncomputable section

namespace Anderson2D.RLists

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### Matrices diagonal in one basis -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real symmetric matrix and every function of it in one orthonormal eigenbasis. -/
private theorem absC_spec {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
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
private theorem absC_prod {R : Type*} [CommSemiring R] {V W : Matrix ι ι R} (hV : W * V = 1)
    (g h : ι → R) :
    V * diagonal g * W * (V * diagonal h * W) = V * diagonal (fun i => g i * h i) * W := by
  rw [← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W V, hV, Matrix.one_mul]

/-- The sesquilinear form of `V diag(g) V^*` in the coordinates `V^* z`. -/
private theorem absC_form (V : Matrix ι ι ℂ) (g z y : ι → ℂ) :
    star z ⬝ᵥ ((V * diagonal g * Vᴴ) *ᵥ y) =
      ∑ i, star ((Vᴴ *ᵥ z) i) * (g i * (Vᴴ *ᵥ y) i) := by
  have h : star z ᵥ* V = star (Vᴴ *ᵥ z) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]

/-- The quadratic form of a real function of a matrix as a sum of squares. -/
private theorem absC_quad (V : Matrix ι ι ℂ) (g : ι → ℝ) (z : ι → ℂ) :
    (star z ⬝ᵥ ((V * diagonal (fun i => (g i : ℂ)) * Vᴴ) *ᵥ z)).re =
      ∑ i, g i * ‖(Vᴴ *ᵥ z) i‖ ^ 2 := by
  rw [absC_form, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Cauchy–Schwarz for multipliers dominated in modulus by `f`: this is the unitary phase between
the two half powers. -/
private theorem absC_cs (V : Matrix ι ι ℂ) (g : ι → ℂ) (f : ι → ℝ) (hg : ∀ i, ‖g i‖ ≤ f i)
    (z y : ι → ℂ) :
    ‖star z ⬝ᵥ ((V * diagonal g * Vᴴ) *ᵥ y)‖ ≤
      Real.sqrt (∑ i, f i * ‖(Vᴴ *ᵥ z) i‖ ^ 2) * Real.sqrt (∑ i, f i * ‖(Vᴴ *ᵥ y) i‖ ^ 2) := by
  have hf : ∀ i, 0 ≤ f i := fun i => (norm_nonneg _).trans (hg i)
  have hsq : ∀ (i : ι) (r : ℝ), (Real.sqrt (f i) * r) ^ 2 = f i * r ^ 2 := fun i r => by
    rw [mul_pow, Real.sq_sqrt (hf i)]
  rw [absC_form]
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

/-- `|C| = (1 + L²)^{-1/2}` is positive semidefinite. -/
private theorem absC_psd {L : Matrix ι ι ℝ} (hL : L.IsSymm) : (dpow 1 L).PosSemidef := by
  obtain ⟨U, lam, -, -, hcfc⟩ := absC_spec hL
  have h : (diagonal fun i => (1 + lam i ^ 2) ^ (-(1 : ℝ) / 2)).PosSemidef :=
    PosSemidef.diagonal fun i => Real.rpow_nonneg (by positivity) _
  have h' := h.mul_mul_conjTranspose_same U
  rw [conjTranspose_eq_transpose_of_trivial] at h'
  rw [dpow, hcfc]
  exact h'

omit [DecidableEq ι] in
/-- A real orthogonal projection is a contraction. -/
private theorem absC_contract {P : Matrix ι ι ℝ} (hs : Pᵀ = P) (hP : P * P = P) (v : ι → ℝ) :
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

end Spectral

/-- The rank is subadditive. -/
private theorem absC_rank {ι : Type*} [Finite ι] (X Y : Matrix ι ι ℝ) :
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

/-! ### The weighted norms `4/3` and `4` -/

private theorem absC_wnn {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p : ℝ) (x : Site l → ℂ) :
    0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖y‖_{4,c}` is the fourth root of the fourth weighted sum. -/
private theorem absC_four {c : Site l → ℝ} (y : Site l → ℂ) :
    wNorm 4 c y = fourthC c y ^ (1 / 4 : ℝ) := by
  unfold wNorm fourthC
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_inv_mul]

/-- Hölder's inequality between the weighted norms `4/3` and `4`. -/
private theorem absC_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x y : Site l → ℂ) :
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

/-- Duality of the weighted norms `4/3` and `4`. -/
private theorem absC_dual {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (y : Site l → ℂ) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ z : Site l → ℂ, ‖star z ⬝ᵥ y‖ ≤ K * wNorm (4 / 3) c z) :
    wNorm 4 c y ≤ K := by
  have hF : 0 ≤ fourthC c y :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  rcases hF.eq_or_lt with h0 | h0
  · rw [absC_four, ← h0, Real.zero_rpow (by norm_num)]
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
  rw [absC_four]
  have h4 : fourthC c y ^ (1 / 4 : ℝ) * fourthC c y ^ (3 / 4 : ℝ) = fourthC c y := by
    rw [← Real.rpow_add h0]
    norm_num
  exact le_of_mul_le_mul_right (h4.le.trans h3) (Real.rpow_pos_of_pos h0 _)

/-! ### The spectrum of a state -/

/-- `L = Re C⁻¹`, `C = (L − i)⁻¹` and `N_ω = ω(L² + ω²)⁻¹` in one eigenbasis of `L`. -/
private theorem absC_state (d : RespData l) (hroot : SrcRoot d) (hunit : IsUnit d.C.det) :
    ∃ (V : Matrix (Site l) (Site l) ℂ) (lam : Site l → ℝ), Vᴴ * V = 1 ∧
      (∀ f : ℝ → ℝ, (cfc f (realL d)).map Complex.ofReal =
        V * diagonal (fun i => (f (lam i) : ℂ)) * Vᴴ) ∧
      d.C⁻¹ = V * diagonal (fun i => (lam i : ℂ) - Complex.I) * Vᴴ ∧
      d.C = V * diagonal (fun i => ((lam i : ℂ) - Complex.I)⁻¹) * Vᴴ ∧
      ∀ w : ℝ, 0 < w → passiveN d.C w =
        V * diagonal (fun i => ((w / (lam i ^ 2 + w ^ 2) : ℝ) : ℂ)) * Vᴴ := by
  obtain ⟨-, -, -, -, hL, hCi⟩ := hroot
  obtain ⟨U, lam, hU1, hU2, hcfc⟩ := absC_spec hL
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
    rw [absC_prod hV1, show (fun i => g i * (g i)⁻¹) = fun _ => 1 from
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
private theorem absC_eig {V : Matrix (Site l) (Site l) ℂ} {lam : Site l → ℝ} (hV : Vᴴ * V = 1)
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

/-! ### The dyadic bound -/

/-- At one eigenvalue `x` of `L` the single width `2^j ≍ (1 + x²)^{1/2}` of the dyadic sum of §26.2
suffices. -/
private theorem absC_dyad (x : ℝ) (J : ℕ) (hx : |x| ≤ 2 ^ J) :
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

/-- `log 𝔪 ≥ 1` for `𝔪 ≥ 3`. -/
private theorem absC_log {𝔪 : ℝ} (h𝔪 : 3 ≤ 𝔪) : 1 ≤ Real.log 𝔪 := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num) h𝔪)

/-- The dyadic widths up to `𝔪^{62}` are at most `92 log 𝔪` in number. -/
private theorem absC_terms {𝔪 : ℝ} (h𝔪 : 3 ≤ 𝔪) :
    ∃ J : ℕ, 𝔪 ^ 62 ≤ 2 ^ J ∧ (J : ℝ) + 1 ≤ 92 * Real.log 𝔪 := by
  have hΛ := absC_log h𝔪
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h𝔪0 : (0 : ℝ) < 𝔪 := by linarith
  refine ⟨⌈62 * Real.log 𝔪 / Real.log 2⌉₊, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact_mod_cast (div_le_iff₀ h2).1 (Nat.le_ceil _)
  · have h3 := Nat.ceil_lt_add_one
      (show 0 ≤ 62 * Real.log 𝔪 / Real.log 2 from div_nonneg (by linarith) h2.le)
    have h4 : 62 * Real.log 𝔪 / Real.log 2 ≤ 90 * Real.log 𝔪 := by
      rw [div_le_iff₀ h2]
      nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
        (show 0 ≤ Real.log 𝔪 by linarith)]
    linarith

/-! ### The two bounds of `|C|` and the restriction -/

/-- (26.4) [low:B:4] from the two lines of (26.3) [low:B:3] and `‖C⁻¹‖ ≤ 𝔪^{62}`, with the
constant `460 C_*`. -/
private theorem absC_bounds (d : RespData l) {Cst 𝔪 𝔟 : ℝ} (hC : 0 ≤ Cst) (h𝔪 : 3 ≤ 𝔪)
    (h𝔟 : 0 ≤ 𝔟) (hroot : SrcRoot d) (hunit : IsUnit d.C.det)
    (hop : OpNormLe d.C⁻¹ (𝔪 ^ (62 : ℝ)))
    (hdiag : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ Cst)
    (hmix : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (Cst * 𝔟 ^ (3 * aExp))) :
    (∀ x, dpow 1 (realL d) x x ≤ 460 * Cst * Real.log 𝔪 * jumpW d x) ∧
      MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal)
        (460 * Cst * Real.log 𝔪 * 𝔟 ^ (3 * aExp)) := by
  have hm : 0 < d.m := hroot.1
  have hc : ∀ a, 0 < d.mass a := fun a =>
    mul_pos (div_pos hroot.2.1 hm) (pow_pos (hroot.2.2.1 a) 2)
  have hw : ∀ x, d.m * d.mass x = jumpW d x := fun x => by
    rw [RespData.mass, RespData.h, jumpW]
    field_simp
  obtain ⟨V, lam, hV1, hfun, hCinv, -, hN⟩ := absC_state d hroot hunit
  obtain ⟨J, hJ, hJn⟩ := absC_terms h𝔪
  have hΛ := absC_log h𝔪
  have hcount : 5 * ((J : ℝ) + 1) ≤ 460 * Real.log 𝔪 := by linarith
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
    refine absC_dyad _ _ ((absC_eig hV1 hCinv (by positivity) hop i).trans ?_)
    rw [show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hJ
  have hquad : ∀ z : Site l → ℂ, ∑ i, f i * ‖(Vᴴ *ᵥ z) i‖ ^ 2 ≤
      5 * ∑ j ∈ Finset.range (J + 1), (star z ⬝ᵥ (passiveN d.C (2 ^ j) *ᵥ z)).re := by
    intro z
    have e : ∀ j : ℕ, (star z ⬝ᵥ (passiveN d.C (2 ^ j) *ᵥ z)).re =
        ∑ i, g j i * ‖(Vᴴ *ᵥ z) i‖ ^ 2 := fun j => by
      rw [hN _ (by positivity), hg]
      exact absC_quad V (fun i => 2 ^ j / (lam i ^ 2 + (2 ^ j) ^ 2)) z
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
      rw [← absC_quad, ← hF, e1, map_apply, Complex.ofReal_re]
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
    have hT0 : 0 ≤ 460 * Cst * Real.log 𝔪 * 𝔟 ^ (3 * aExp) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg h𝔟 _)
    have hq : ∀ z : Site l → ℂ, ∑ i, f i * ‖(Vᴴ *ᵥ z) i‖ ^ 2 ≤
        460 * Cst * Real.log 𝔪 * 𝔟 ^ (3 * aExp) * wNorm (4 / 3) d.mass z ^ 2 := by
      intro z
      have h2 : ∀ j ∈ Finset.range (J + 1), (star z ⬝ᵥ (passiveN d.C (2 ^ j) *ᵥ z)).re ≤
          Cst * 𝔟 ^ (3 * aExp) * wNorm (4 / 3) d.mass z ^ 2 := by
        intro j _
        refine (Complex.re_le_norm _).trans ((absC_holder hc z _).trans ?_)
        refine (mul_le_mul_of_nonneg_left (hmix _ (one_le_pow₀ one_le_two) z)
          (absC_wnn hc _ _)).trans_eq ?_
        ring
      refine (hquad z).trans
        ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by norm_num)).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hcount
        (mul_nonneg hs0 (sq_nonneg (wNorm (4 / 3) d.mass z)))]
    refine absC_dual hc _ (mul_nonneg hT0 (absC_wnn hc _ _)) fun z => ?_
    rw [hF]
    refine (absC_cs V _ f (fun i => ?_) z x).trans ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (hf0 i)]
    refine (mul_le_mul (Real.sqrt_le_sqrt (hq z)) (Real.sqrt_le_sqrt (hq x))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hT0, Real.sqrt_mul hT0, Real.sqrt_sq (absC_wnn hc _ _),
      Real.sqrt_sq (absC_wnn hc _ _), mul_mul_mul_comm, Real.mul_self_sqrt hT0]
    ring

/-- The restriction at `Λ⁴` and (26.5) [low:B:5], from the two bounds of (26.4) [low:B:4]: the
diagonal one with constant `C₁Λ` and the mixed one with constant `t`. -/
private theorem absC_restrict (d : RespData l) {C₁ Λ t : ℝ} (hC₁ : 0 ≤ C₁) (hΛ : 1 ≤ Λ)
    (hroot : SrcRoot d) (hunit : IsUnit d.C.det) (hy : ∀ x, d.y x ≤ 2)
    (hdiag : ∀ x, dpow 1 (realL d) x x ≤ C₁ * Λ * jumpW d x) (ht : 0 ≤ t)
    (hmix : MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal) t)
    (p : Fin kk → Site l) {B dim : ℝ} (q : Src l kk) (hB : 0 ≤ B) (hq : SrcIn d p B dim q) :
    SrcIn d p B (dim - 2 * C₁ * B * kk / Λ ^ 3)
        (q.1 * absCut (Λ ^ 4) d q, absCut (Λ ^ 4) d q) ∧
      DirFourth d ((t * Λ ^ 4) ^ 2) (q.1 * absCut (Λ ^ 4) d q, absCut (Λ ^ 4) d q) := by
  obtain ⟨hsupp, ⟨hP0s, hP0P⟩, hSP, hgram, hnorm, hdim⟩ := hq
  have hm : 0 < d.m := hroot.1
  have hβ : 0 < d.β := hroot.2.1
  have hy0 : ∀ x, 0 < d.y x := hroot.2.2.1
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos (div_pos hβ hm) (pow_pos (hy0 a) 2)
  have hLs : (realL d).IsSymm := hroot.2.2.2.2.1
  have hΛ0 : 0 < Λ := by linarith
  have hτ0 : 0 < Λ ^ 4 := by positivity
  obtain ⟨F, hF⟩ : ∃ F, F = dpow 1 (realL d) := ⟨_, rfl⟩
  have hFpsd : F.PosSemidef := hF ▸ absC_psd hLs
  obtain ⟨H, hH⟩ : ∃ H, H = diagonal (jumpRinv d) * q.1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Hᵀ * F * H := ⟨_, rfl⟩
  have hApsd : A.PosSemidef := by
    have h := hFpsd.conjTranspose_mul_mul_same H
    rwa [conjTranspose_eq_transpose_of_trivial, ← hA] at h
  have hAs : Aᵀ = A := by
    have h := hApsd.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨E, hE⟩ : ∃ E, E = lowProj (Λ ^ 4) A := ⟨_, rfl⟩
  have hcut : absCut (Λ ^ 4) d q = q.2 * E := by rw [hE, hA, hH, hF]; rfl
  obtain ⟨hEs, hEE, hErank, hEquad⟩ := lowProj_spec hApsd hτ0
  rw [← hE] at hEs hEE hErank hEquad
  -- `P₀` is the identity on the range of `1 − E`, hence commutes with `E`
  have hAP : A * q.2 = A := by
    have h : H * q.2 = H := by rw [hH, Matrix.mul_assoc, hSP]
    rw [hA, Matrix.mul_assoc _ H, h]
  have hPA : q.2 * A = A := by
    have h := congrArg Matrix.transpose hAP
    rwa [transpose_mul, hAs, hP0s.eq] at h
  have h1E : ∃ K, 1 - E = A * K := by
    obtain ⟨W, μ, hW1, hW2, hcfc⟩ := absC_spec (show A.IsSymm from hAs)
    refine ⟨W * diagonal (fun i => if μ i ≤ Λ ^ 4 then 0 else (μ i)⁻¹) * Wᵀ, ?_⟩
    have hAW : A = W * diagonal μ * Wᵀ := by
      have h := hcfc (fun t => t)
      rwa [cfc_id' ℝ A (show IsSelfAdjoint A from hApsd.isHermitian)] at h
    have hEW : E = W * diagonal (fun i => if μ i ≤ Λ ^ 4 then (1 : ℝ) else 0) * Wᵀ := by
      rw [hE]
      exact hcfc _
    have hprod := absC_prod hW1 μ (fun i => if μ i ≤ Λ ^ 4 then 0 else (μ i)⁻¹)
    rw [← hAW] at hprod
    have h1 : (1 : Matrix (Fin kk) (Fin kk) ℝ) = W * diagonal (fun _ => 1) * Wᵀ := by
      rw [diagonal_one, Matrix.mul_one, hW2]
    rw [hprod, hEW, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    refine congrArg (fun g => W * diagonal g * Wᵀ) (funext fun i => ?_)
    by_cases h : μ i ≤ Λ ^ 4
    · simp [h]
    · have : μ i ≠ 0 := ne_of_gt (hτ0.trans (not_le.mp h))
      simp [h, this]
  have hQ : q.2 * (1 - E) = 1 - E := by
    obtain ⟨K, hK⟩ := h1E
    rw [hK, ← Matrix.mul_assoc, hPA]
  have hQ' : (1 - E) * q.2 = 1 - E := by
    have h := congrArg Matrix.transpose hQ
    rwa [transpose_mul, transpose_sub, transpose_one, hEs.eq, hP0s.eq] at h
  have hP1 : q.2 * E = q.2 - (1 - E) := by
    rw [Matrix.mul_sub, Matrix.mul_one] at hQ
    rw [← hQ, sub_sub_cancel]
  have hcomm : E * q.2 = q.2 * E := by
    rw [hP1]
    rw [Matrix.sub_mul, Matrix.one_mul] at hQ'
    rw [← hQ', sub_sub_cancel]
  obtain ⟨P, hP⟩ : ∃ P, P = q.2 * E := ⟨_, rfl⟩
  rw [hcut, ← hP]
  have hPs : Pᵀ = P := by rw [hP, transpose_mul, hEs.eq, hP0s.eq, hcomm]
  have h0P : q.2 * P = P := by rw [hP, ← Matrix.mul_assoc, hP0P]
  have hEP : E * P = P := by rw [hP, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hEE]
  have hPP : P * P = P := by
    have h : P * P = q.2 * (E * P) := by rw [← Matrix.mul_assoc, ← hP]
    rw [h, hEP, h0P]
  -- the trace of `A`
  have htr : A.trace ≤ B * (kk * (2 * C₁ * Λ)) := by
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
    have h2 : ∀ x, G x x ≤ 2 * C₁ * Λ := fun x => by
      have hby : 0 < d.β * d.y x := mul_pos hβ (hy0 x)
      have hr : jumpRinv d x * jumpRinv d x = (d.β * d.y x)⁻¹ := by
        simp only [jumpRinv]
        rw [← mul_inv, Real.mul_self_sqrt hby.le]
      have e1 : G x x = (d.β * d.y x)⁻¹ * F x x := by
        rw [hG, mul_diagonal, diagonal_mul, ← hr]
        ring
      rw [e1, inv_mul_le_iff₀ hby, hF]
      refine (hdiag x).trans ?_
      have := mul_le_mul_of_nonneg_left (hy x)
        (mul_nonneg (mul_nonneg hC₁ hΛ0.le) hby.le)
      unfold jumpW
      nlinarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB)
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => h2 x).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg zero_le_two hC₁) hΛ0.le)
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have hrank : dim - 2 * C₁ * B * kk / Λ ^ 3 ≤ (P.rank : ℝ) := by
    have h1 : q.2 = P + (1 - E) := by rw [hP, hP1, sub_add_cancel]
    have h2 : q.2.rank ≤ P.rank + (1 - E).rank := by
      have h := absC_rank P (1 - E)
      rwa [← h1] at h
    have h3 : ((1 - E).rank : ℝ) ≤ 2 * C₁ * B * kk / Λ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hΛ0
      calc ((1 - E).rank : ℝ) * Λ ^ 3 * Λ = Λ ^ 4 * ((1 - E).rank : ℝ) := by ring
        _ ≤ B * (kk * (2 * C₁ * Λ)) := hErank.trans htr
        _ = 2 * C₁ * B * kk * Λ := by ring
    have h4 : (q.2.rank : ℝ) ≤ P.rank + (1 - E).rank := by exact_mod_cast h2
    linarith
  have hnorm' : ∀ v : Fin kk → ℝ, ∑ x, ((q.1 * P) *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2 := fun v => by
    rw [← mulVec_mulVec]
    exact (hnorm _).trans (mul_le_mul_of_nonneg_left (absC_contract hPs hPP v) hB)
  refine ⟨⟨fun x hx j => ?_, ⟨hPs, hPP⟩, ?_, ?_, hnorm', hrank⟩, fun v => ?_⟩
  · change (q.1 * P) x j = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hsupp x hx k, zero_mul]
  · change q.1 * P * P = q.1 * P
    rw [Matrix.mul_assoc, hPP]
  · change srcGram d (q.1 * P) = P
    have h : srcGram d (q.1 * P) = P * srcGram d q.1 * P := by
      simp only [srcGram, transpose_mul, hPs, Matrix.mul_assoc]
    rw [h, hgram, Matrix.mul_assoc, h0P, hPP]
  -- the fourth bound on the whole sphere
  · obtain ⟨V, lam, -, hfun, -, hC, -⟩ := absC_state d hroot hunit
    obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun i => (1 + lam i ^ 2) ^ (-(1 : ℝ) / 2) :=
      ⟨_, rfl⟩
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
    obtain ⟨h, hh⟩ : ∃ h : Site l → ℝ, h = H *ᵥ w := ⟨_, rfl⟩
    change Fq d (colVec (q.1 * P) v) ≤ (t * Λ ^ 4) ^ 2 * (∑ j, (P *ᵥ v) j ^ 2) ^ 2
    rw [← hw]
    have hvec : (Rmat d * d.G) *ᵥ colVec (q.1 * P) v = d.C *ᵥ (fun a => (h a : ℂ)) := by
      have hCR : d.C * diagonal (fun x => (jumpRinv d x : ℂ)) = Rmat d * d.G := by
        ext a b
        have hsb : (Real.sqrt (d.y b) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy0 b)).ne'
        have hsβ : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
        have h3 : (d.β : ℂ) = (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
        rw [mul_diagonal, Rmat, diagonal_mul]
        simp only [RespData.C, of_apply, jumpRinv, Real.sqrt_mul hβ.le]
        push_cast
        rw [h3]
        field_simp
      rw [← hCR, ← mulVec_mulVec]
      congr 1
      funext a
      rw [mulVec_diagonal, colVec, ← Complex.ofReal_mul]
      congr 1
      rw [← mulVec_mulVec v q.1 P, ← hw, hh, hH,
        ← mulVec_mulVec w (diagonal (jumpRinv d)) q.1, mulVec_diagonal]
    have hEw : E *ᵥ w = w := by rw [hw, mulVec_mulVec, hEP]
    have hwAw : h ⬝ᵥ (F *ᵥ h) ≤ Λ ^ 4 * ∑ j, w j ^ 2 := by
      have e1 : h ⬝ᵥ (F *ᵥ h) = w ⬝ᵥ (A *ᵥ w) := by
        rw [hh, hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
      have e2 : w ⬝ᵥ ((E * A * E) *ᵥ w) = w ⬝ᵥ (A *ᵥ w) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hEw, dotProduct_mulVec, ← mulVec_transpose,
          hEs.eq, hEw]
      rw [e1, ← e2]
      exact hEquad w
    have hqh : ∑ i, f i * ‖(Vᴴ *ᵥ fun a => (h a : ℂ)) i‖ ^ 2 = h ⬝ᵥ (F *ᵥ h) := by
      have e : star (fun a => (h a : ℂ)) ⬝ᵥ (F.map Complex.ofReal *ᵥ fun a => (h a : ℂ)) =
          ((h ⬝ᵥ (F *ᵥ h) : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Complex.star_def,
          Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [← absC_quad, ← hFc, e, Complex.ofReal_re]
    have hqu : ∀ u : Site l → ℂ, ∑ i, f i * ‖(Vᴴ *ᵥ u) i‖ ^ 2 ≤
        t * wNorm (4 / 3) d.mass u ^ 2 := by
      intro u
      rw [← absC_quad, ← hFc]
      refine (Complex.re_le_norm _).trans ((absC_holder hc u _).trans ?_)
      rw [hF]
      refine (mul_le_mul_of_nonneg_left (hmix u) (absC_wnn hc _ _)).trans_eq ?_
      ring
    have hS : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hK : wNorm 4 d.mass (d.C *ᵥ fun a => (h a : ℂ)) ≤
        Real.sqrt (t * (Λ ^ 4 * ∑ j, w j ^ 2)) := by
      refine absC_dual hc _ (Real.sqrt_nonneg _) fun u => ?_
      rw [hC]
      refine (absC_cs V _ f hμ u _).trans ?_
      rw [hqh]
      refine (mul_le_mul (Real.sqrt_le_sqrt (hqu u)) (Real.sqrt_le_sqrt hwAw)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_mul ht, Real.sqrt_sq (absC_wnn hc _ _), Real.sqrt_mul ht]
      ring
    have hF0 : 0 ≤ fourthC d.mass (d.C *ᵥ fun a => (h a : ℂ)) :=
      Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
    have e4 : fourthC d.mass (d.C *ᵥ fun a => (h a : ℂ)) =
        wNorm 4 d.mass (d.C *ᵥ fun a => (h a : ℂ)) ^ 4 := by
      rw [absC_four, ← Real.rpow_natCast, ← Real.rpow_mul hF0]
      norm_num
    rw [Fq, hvec, e4]
    refine (pow_le_pow_left₀ (absC_wnn hc _ _) hK 4).trans_eq ?_
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (mul_nonneg ht (mul_nonneg hτ0.le hS))]
    ring

/-! ### (26.4) and (26.5) -/

/-- (26.4) [low:B:4]: the diagonal and the mixed norm of `|C|`. -/
theorem abs_row (Cst CY : ℝ) (hC : 1 ≤ Cst) (hCY : 1 ≤ CY) : ∃ C 𝔪₀ : ℝ, 1 ≤ C ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 1 ≤ 𝔟 → 𝔟 ≤ 2 * 𝔪 → ∀ (l : ℕ) [NeZero l] (d : RespData l),
    𝔪 / (CY * Real.log 𝔪) ≤ d.m → d.m ≤ CY * 𝔪 → EndState d Cst 𝔪 𝔟 →
    (∀ x, dpow 1 (realL d) x x ≤ C * Real.log 𝔪 * jumpW d x) ∧
      MixLe d.mass ((dpow 1 (realL d)).map Complex.ofReal)
        (C * Real.log 𝔪 * 𝔟 ^ (3 * aExp)) := by
  refine ⟨460 * Cst, 3, by linarith, fun 𝔪 𝔟 h𝔪 h𝔟 _ l _ d _ _ hE => ?_⟩
  obtain ⟨hroot, -, -, -, -, -, hdiag, hmix, hunit, hop⟩ := hE
  exact absC_bounds d (by linarith) h𝔪 (by linarith) hroot hunit hop hdiag hmix

/-- (26.5) [low:B:5]: the restriction at `Λ⁴` keeps the Gram, loses `O(BYk/Λ³)` directions and has
fourth constant `CΛ^{10}𝔟^{6a₀}`. -/
theorem abs_cut (Cst CY : ℝ) (hC : 1 ≤ Cst) (hCY : 1 ≤ CY) : ∃ C 𝔪₀ : ℝ, 1 ≤ C ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 1 ≤ 𝔟 → 𝔟 ≤ 2 * 𝔪 → ∀ (l : ℕ) [NeZero l] (d : RespData l),
    𝔪 / (CY * Real.log 𝔪) ≤ d.m → d.m ≤ CY * 𝔪 → EndState d Cst 𝔪 𝔟 →
    ∀ (kk : ℕ) (p : Fin kk → Site l) (B dim : ℝ) (q : Src l kk), 0 ≤ B → SrcIn d p B dim q →
    let Λ := Real.log 𝔪
    let P := absCut (Λ ^ 4) d q
    SrcIn d p B (dim - C * B * kk / Λ ^ 3) (q.1 * P, P) ∧
      DirFourth d (C * Λ ^ 10 * 𝔟 ^ (6 * aExp)) (q.1 * P, P) := by
  obtain ⟨C₁, 𝔪₁, hC₁, hrow⟩ := abs_row Cst CY hC hCY
  have h2C : 2 * C₁ ≤ 2 * C₁ ^ 2 := by nlinarith
  refine ⟨2 * C₁ ^ 2, max 𝔪₁ 3, by nlinarith,
    fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 l _ d hm1 hm2 hE kk p B dim q hB hq => ?_⟩
  intro Λ P
  obtain ⟨hdiag, hmix⟩ := hrow 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 l d hm1 hm2 hE
  obtain ⟨hroot, hy, -, -, -, -, -, -, hunit, -⟩ := hE
  have hΛ : 1 ≤ Λ := absC_log ((le_max_right _ _).trans h𝔪)
  have hb : 0 ≤ 𝔟 := by linarith
  have ht : 0 ≤ C₁ * Λ * 𝔟 ^ (3 * aExp) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hb _)
  obtain ⟨hS, hD⟩ := absC_restrict d (by linarith : 0 ≤ C₁) hΛ hroot hunit (fun x => (hy x).2)
    hdiag ht hmix p q hB hq
  refine ⟨?_, fun v => (hD v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
    refine ⟨h1, h2, h3, h4, h5, le_trans (sub_le_sub_left ?_ dim) h6⟩
    gcongr
  · have e : (C₁ * Λ * 𝔟 ^ (3 * aExp) * Λ ^ 4) ^ 2 = C₁ ^ 2 * Λ ^ 10 * 𝔟 ^ (6 * aExp) := by
      have h : (𝔟 ^ (3 * aExp)) ^ 2 = 𝔟 ^ (6 * aExp) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
        congr 1
        push_cast
        ring
      rw [← h]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (Real.rpow_nonneg hb _)
    nlinarith

end Anderson2D.RLists
