module

public import Anderson2D.Assign.Defs
public import Anderson2D.WarmEnd.Defs
public import Anderson2D.Source.PairOps

/-!
# A source on the host from a source on the auxiliary square

(27.13) [low:C:13] and the whitening of §27.6.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {l : ℕ} [NeZero l]

/-! ### The real kernel -/

/-- On the range of the real projection `P` there is a projection `Q` onto real vectors `v` with
`ΔWv = 0` that loses at most `2 rank Δ` dimensions: real and imaginary parts (§27.6). -/
private theorem pair_kernel {n ι : Type*} [Fintype n] [Fintype ι]
    (Δ : Matrix ι ι ℂ) (W : Matrix ι n ℂ) {P : Matrix n n ℝ} (hPP : P * P = P) :
    ∃ Q : Matrix n n ℝ, Q.IsSymm ∧ Q * Q = Q ∧ P * Q = Q ∧
      (∀ v : n → ℝ, Δ *ᵥ (W *ᵥ fun j => (((Q *ᵥ v) j : ℝ) : ℂ)) = 0) ∧
      P.rank ≤ Q.rank + 2 * Δ.rank := by
  classical
  let T : (n → ℝ) →ₗ[ℝ] (ι → ℂ) :=
    ((Δ * W).mulVecLin.restrictScalars ℝ).comp (Complex.ofRealCLM.toLinearMap.compLeft n)
  have hT : ∀ v : n → ℝ, T v = Δ *ᵥ (W *ᵥ fun j => ((v j : ℝ) : ℂ)) := fun v => by
    rw [mulVec_mulVec]
    rfl
  let U : Submodule ℝ (n → ℝ) := LinearMap.range P.mulVecLin
  let V : Submodule ℝ (n → ℝ) := U ⊓ LinearMap.ker T
  have hdim : P.rank ≤ Module.finrank ℝ V + 2 * Δ.rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (T.domRestrict U)
    have h2 : Module.finrank ℝ (LinearMap.ker (T.domRestrict U)) = Module.finrank ℝ V := by
      rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
        Submodule.map_comap_subtype]
    have h3 : Module.finrank ℝ (LinearMap.range (T.domRestrict U)) ≤ 2 * Δ.rank := by
      have hle : LinearMap.range (T.domRestrict U) ≤
          (LinearMap.range Δ.mulVecLin).restrictScalars ℝ := by
        rintro z ⟨x, rfl⟩
        exact ⟨_, (hT _).symm⟩
      refine (Submodule.finrank_mono hle).trans (le_of_eq ?_)
      rw [← finrank_range_mulVecLin Δ]
      exact finrank_real_of_complex (LinearMap.range Δ.mulVecLin)
    have h4 : Module.finrank ℝ U = P.rank := finrank_range_mulVecLin P
    omega
  let V' : Submodule ℝ (EuclideanSpace ℝ n) :=
    V.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix n n ℝ,
      Q = (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n)).symm V'.starProjection := ⟨_, rfl⟩
  have hQv : ∀ v, Q *ᵥ v = WithLp.ofLp (V'.starProjection (WithLp.toLp 2 v)) := fun v => by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) Q = V'.starProjection := by
      rw [hQ]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n)).apply_symm_apply _
    have h := Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) Q (WithLp.toLp 2 v)
    rw [h1] at h
    exact h.symm
  have hmem : ∀ v, Q *ᵥ v ∈ V := fun v => by
    have h : V'.starProjection (WithLp.toLp 2 v) ∈ V' := V'.starProjection_apply_mem _
    obtain ⟨u, hu, hue⟩ := h
    rw [hQv, ← hue]
    exact hu
  have hfix : ∀ v ∈ V, Q *ᵥ v = v := fun v hv => by
    have h : WithLp.toLp 2 v ∈ V' := ⟨v, hv, rfl⟩
    rw [hQv, V'.starProjection_eq_self_iff.2 h]
  have hstar : IsStarProjection Q := by
    rw [hQ]
    exact isStarProjection_starProjection.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n)).symm
  have hQs : Q.IsSymm := by
    have h := hstar.isSelfAdjoint.star_eq
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hPQ : P * Q = Q := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨w, hw⟩ := (hmem (Pi.single i 1)).1
    rw [mulVecLin_apply] at hw
    rw [← mulVec_mulVec, ← hw, mulVec_mulVec, hPP]
  have hrank : Q.rank = Module.finrank ℝ V := by
    have h : LinearMap.range Q.mulVecLin = V := by
      refine le_antisymm ?_ fun v hv => ⟨v, ?_⟩
      · rintro _ ⟨v, rfl⟩
        exact hmem v
      · rw [mulVecLin_apply, hfix v hv]
    rw [← finrank_range_mulVecLin, h]
  refine ⟨Q, hQs, hstar.isIdempotentElem, hPQ, fun v => ?_, by omega⟩
  rw [← hT]
  exact (hmem v).2

/-! ### The response matrix at a positive root -/

/-- `C = RGR` with `R = diag √(βy)`, entrywise (5.9). -/
private theorem pair_C_apply (K : ℝ) {β : ℝ} (hβ : 0 ≤ β) (H : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) (a b : Site l) :
    (Host.resp K β H ν).C a b = (Real.sqrt (β * (ν a).im) : ℂ) * Host.green H β ν a b *
      (Real.sqrt (β * (ν b).im) : ℂ) := by
  have hsq : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ]
  change (β : ℂ) * (Real.sqrt (ν a).im : ℂ) * Host.green H β ν a b *
    (Real.sqrt (ν b).im : ℂ) = _
  push_cast
  linear_combination -(Real.sqrt (ν a).im : ℂ) * Host.green H β ν a b *
    (Real.sqrt (ν b).im : ℂ) * hsq

omit [NeZero l] in
/-- The pencil at `E = 0` as a diagonal shift. -/
private theorem pair_pencil (H : Matrix (Site l) (Site l) ℂ) (β : ℝ) (ν : Site l → ℂ) :
    fieldPencil H 0 β ν = H - diagonal (fun z => (β : ℂ) * ν z) := by
  rw [fieldPencil, ← diagonal_smul, Complex.ofReal_zero, zero_smul, sub_zero]
  rfl

open scoped ComplexStarModule in
/-- At a positive root `passiveN C 1 = C C*` and `C − C* = 2i C* C` for the response matrix `C`
(§27.6). -/
private theorem pair_ward {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) (K : ℝ) {β : ℝ}
    (hβ : 0 < β) {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) :
    passiveN (Host.resp K β H ν).C 1 =
        (Host.resp K β H ν).C * (Host.resp K β H ν).Cᴴ ∧
      (Host.resp K β H ν).C - (Host.resp K β H ν).Cᴴ =
        (2 * Complex.I) • ((Host.resp K β H ν).Cᴴ * (Host.resp K β H ν).C) := by
  have hG : (H - diagonal (fun z => (β : ℂ) * ν z)) * Host.green H β ν = 1 := by
    rw [← pair_pencil]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((β : ℂ) * ν z).im = β * (ν z).im := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hH.1 hG fun z => by
    rw [him]
    exact (mul_pos hβ (hν.2.2 z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((β : ℂ) * ν z).im : ℂ)) * Host.green H β ν *
      (diagonal fun z => (Real.sqrt ((β : ℂ) * ν z).im : ℂ)) = (Host.resp K β H ν).C := by
    ext a b
    rw [mul_diagonal, diagonal_mul, him, him, pair_C_apply K hβ.le]
  simp only [hCR] at hW
  have hdet : IsUnit (Host.resp K β H ν).C.det := by
    have hr : IsUnit (diagonal fun z => (Real.sqrt ((β : ℂ) * ν z).im : ℂ)).det := by
      rw [det_diagonal, isUnit_iff_ne_zero]
      refine Finset.prod_ne_zero_iff.2 fun z _ => ?_
      rw [Complex.ofReal_ne_zero, him]
      exact (Real.sqrt_pos.2 (mul_pos hβ (hν.2.2 z))).ne'
    have hg : IsUnit (Host.green H β ν).det := isUnit_nonsing_inv_det _ hν.1
    rw [← hCR, det_mul, det_mul]
    exact (hr.mul hg).mul hr
  generalize (Host.resp K β H ν).C = C at hW hdet ⊢
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : Cᴴ * C = C * Cᴴ := hnormal.star_comm_self.eq
  have hskew : C - Cᴴ = (2 * Complex.I) • (Cᴴ * C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨?_, hskew⟩
  have hC1 : passiveC C 1 = C := by
    simp [passiveC, nonsing_inv_nonsing_inv _ hdet]
  rw [passiveN, hC1, hskew, hcomm, smul_smul, inv_mul_cancel₀, one_smul]
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero

/-- The squared `ℓ²` norm of `v` is the pairing of `v̄` with `v`. -/
private theorem pair_star_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- A matrix with `M − M* = 2i M* M` is a contraction of `ℓ²`. -/
private theorem pair_contract {M : Matrix (Site l) (Site l) ℂ}
    (h : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M)) (x : Site l → ℂ) :
    ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2 := by
  set S := ∑ a, ‖(M *ᵥ x) a‖ ^ 2 with hS
  set T := ∑ a, ‖x a‖ ^ 2 with hT
  set z := star x ⬝ᵥ (M *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    rw [hS, ← pair_star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hadj : star x ⬝ᵥ (Mᴴ *ᵥ x) = star z := by
    rw [hz, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have him : S = z.im := by
    have e : (2 * Complex.I) * (S : ℂ) = z - star z := by
      rw [hSz, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← h, sub_mulVec,
        dotProduct_sub, hadj]
    have e' := congrArg Complex.im e
    simp [Complex.mul_im] at e'
    linarith
  have hzle : z.im ≤ ∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖ := by
    refine (Complex.im_le_norm z).trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]
  have hCS : (∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖) ^ 2 ≤ T * S :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hSS : S * S ≤ T * S := by
    rw [← sq]
    exact (pow_le_pow_left₀ hS0 (him.le.trans hzle) 2).trans hCS
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hT0
  · exact le_of_mul_le_mul_right hSS h0

/-- The second term of (27.13) [low:C:13] in the fourth norm: if the mixed norm of `M M*` is at
most `t`, then `‖Mg‖⁴_{4,c} ≤ t² ‖g‖₂⁴`. -/
private theorem pair_two_four {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hmix : MixLe c (M * Mᴴ) t)
    (g : Site l → ℂ) : fourthC c (M *ᵥ g) ≤ t ^ 2 * (∑ a, ‖g a‖ ^ 2) ^ 2 := by
  obtain ⟨h, hh⟩ : ∃ h, h = M *ᵥ g := ⟨_, rfl⟩
  rw [← hh]
  obtain ⟨F, hF⟩ : ∃ F, F = fourthC c h := ⟨_, rfl⟩
  rw [← hF]
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hS0 : 0 ≤ ∑ a, ‖g a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  rcases hF0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ, f = fun a => ((‖h a‖ ^ 2 / c a : ℝ) : ℂ) * h a :=
    ⟨_, rfl⟩
  have hpair : star f ⬝ᵥ h = (F : ℂ) := by
    rw [hF, fourthC, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, hf]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [mul_assoc, Complex.conj_mul']
    push_cast
    ring
  obtain ⟨k, hk⟩ : ∃ k, k = Mᴴ *ᵥ f := ⟨_, rfl⟩
  have h1 : F ≤ ∑ a, ‖k a‖ * ‖g a‖ := by
    have e : (F : ℂ) = star k ⬝ᵥ g := by
      rw [← hpair, hh, hk, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
    calc F = ‖(F : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hF0]
      _ = ‖∑ a, star k a * g a‖ := by
        rw [e]
        rfl
      _ ≤ ∑ a, ‖star k a * g a‖ := norm_sum_le _ _
      _ = ∑ a, ‖k a‖ * ‖g a‖ := Finset.sum_congr rfl fun a _ => by
        rw [norm_mul, Pi.star_apply, norm_star]
  have h2 : F ^ 2 ≤ (∑ a, ‖k a‖ ^ 2) * ∑ a, ‖g a‖ ^ 2 :=
    (pow_le_pow_left₀ hF0 h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hW : wNorm (4 / 3) c f = F ^ ((3 : ℝ) / 4) := by
    have e : ∀ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖f a‖ ^ (4 / 3 : ℝ) = ‖h a‖ ^ 4 / c a := by
      intro a
      have hn : ‖f a‖ = ‖h a‖ ^ 3 / c a := by
        rw [hf]
        simp only []
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hc a).le)]
        ring
      have h3 : (‖h a‖ ^ 3) ^ (4 / 3 : ℝ) = ‖h a‖ ^ 4 := by
        rw [← Real.rpow_natCast ‖h a‖ 3, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      have h4 : c a ^ (4 / 3 : ℝ) = c a ^ (1 / 3 : ℝ) * c a := by
        rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add (hc a), Real.rpow_one]
      have h5 : c a ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hc a) _).ne'
      rw [hn, show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num,
        Real.div_rpow (pow_nonneg (norm_nonneg _) 3) (hc a).le, h3, h4]
      field_simp
    have e' : ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖f a‖ ^ (4 / 3 : ℝ) = F := by
      rw [hF, fourthC]
      exact Finset.sum_congr rfl fun a _ => e a
    rw [wNorm, e']
    norm_num
  have h3 : ∑ a, ‖k a‖ ^ 2 ≤ wNorm (4 / 3) c f * wNorm 4 c ((M * Mᴴ) *ᵥ f) := by
    have e : ((∑ a, ‖k a‖ ^ 2 : ℝ) : ℂ) = star f ⬝ᵥ ((M * Mᴴ) *ᵥ f) := by
      rw [← pair_star_dot, hk, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
        mulVec_mulVec]
    have h4 : ∑ a, ‖k a‖ ^ 2 ≤ ∑ a, ‖f a‖ * ‖((M * Mᴴ) *ᵥ f) a‖ := by
      have h0' : 0 ≤ ∑ a, ‖k a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      calc ∑ a, ‖k a‖ ^ 2 = ‖((∑ a, ‖k a‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg h0']
        _ = ‖∑ a, star f a * ((M * Mᴴ) *ᵥ f) a‖ := by
          rw [e]
          rfl
        _ ≤ ∑ a, ‖star f a * ((M * Mᴴ) *ᵥ f) a‖ := norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]
    have hpq : Real.HolderConjugate (4 / 3) 4 :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have h5 := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
      (f := fun a => c a ^ (1 / 4 : ℝ) * ‖f a‖)
      (g := fun a => c a ^ (-(1 / 4) : ℝ) * ‖((M * Mᴴ) *ᵥ f) a‖)
      (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
      (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    have e1 : ∀ a, c a ^ (1 / 4 : ℝ) * ‖f a‖ *
        (c a ^ (-(1 / 4) : ℝ) * ‖((M * Mᴴ) *ᵥ f) a‖) = ‖f a‖ * ‖((M * Mᴴ) *ᵥ f) a‖ := by
      intro a
      rw [mul_mul_mul_comm, ← Real.rpow_add (hc a), add_neg_cancel, Real.rpow_zero, one_mul]
    have e2 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖f a‖) ^ (4 / 3 : ℝ) =
        c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖f a‖ ^ (4 / 3 : ℝ) := by
      intro a
      rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
        ← Real.rpow_mul (hc a).le]
      norm_num
    have e3 : ∀ a, (c a ^ (-(1 / 4) : ℝ) * ‖((M * Mᴴ) *ᵥ f) a‖) ^ (4 : ℝ) =
        c a ^ (1 - (4 : ℝ) / 2) * ‖((M * Mᴴ) *ᵥ f) a‖ ^ (4 : ℝ) := by
      intro a
      rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
        ← Real.rpow_mul (hc a).le]
      norm_num
    simp only [e1, e2, e3] at h5
    exact h4.trans h5
  have h6 : ∑ a, ‖k a‖ ^ 2 ≤ t * (F ^ ((3 : ℝ) / 4)) ^ 2 := by
    refine h3.trans ?_
    have h7 := mul_le_mul_of_nonneg_left (hmix f) (hW ▸ Real.rpow_nonneg hF0 _ :
      0 ≤ wNorm (4 / 3) c f)
    rw [hW] at h7 ⊢
    exact h7.trans_eq (by ring)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt F := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 h0
  have hFs : F = s ^ 2 := by rw [hs, Real.sq_sqrt hF0]
  have h8 : (F ^ ((3 : ℝ) / 4)) ^ 2 = s ^ 3 := by
    rw [hFs, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hs0.le]
    norm_num
  rw [h8] at h6
  have h9 : s * s ^ 3 ≤ t * (∑ a, ‖g a‖ ^ 2) * s ^ 3 := by
    calc s * s ^ 3 = F ^ 2 := by rw [hFs]; ring
      _ ≤ (t * s ^ 3) * ∑ a, ‖g a‖ ^ 2 := h2.trans (mul_le_mul_of_nonneg_right h6 hS0)
      _ = _ := by ring
  have h10 : s ≤ t * ∑ a, ‖g a‖ ^ 2 := le_of_mul_le_mul_right h9 (pow_pos hs0 3)
  rw [hFs, ← mul_pow]
  exact pow_le_pow_left₀ hs0.le h10 2

/-! ### The Gram matrix and the resolvent identity -/

/-- Ward's identity on a real source: `uᵀ(Sᵀ(Im G)S)u = ‖RGSu‖₂²` (§27.6). -/
private theorem pair_gram {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) (K : ℝ) {β : ℝ}
    (hβ : 0 < β) {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) {kk : ℕ}
    (S : Matrix (Site l) (Fin kk) ℝ) (u : Fin kk → ℝ) :
    u ⬝ᵥ (srcGram (Host.resp K β H ν) S *ᵥ u) =
      l2sq ((Rmat (Host.resp K β H ν) * (Host.resp K β H ν).G) *ᵥ colVec S u) := by
  obtain ⟨v, hv⟩ : ∃ v, v = S *ᵥ u := ⟨_, rfl⟩
  have hξ : colVec S u = fun x => ((v x : ℝ) : ℂ) := by
    rw [hv]
    rfl
  obtain ⟨g, hg⟩ : ∃ g, g = (Host.resp K β H ν).G *ᵥ colVec S u := ⟨_, rfl⟩
  have hAg : fieldPencil H 0 β ν *ᵥ g = colVec S u := by
    have h : fieldPencil H 0 β ν * (Host.resp K β H ν).G = 1 := mul_nonsing_inv _ hν.1
    rw [hg, mulVec_mulVec, h, one_mulVec]
  have h1 : u ⬝ᵥ (srcGram (Host.resp K β H ν) S *ᵥ u) = (star (colVec S u) ⬝ᵥ g).im := by
    rw [srcGram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← hv]
    change _ = (∑ x, star (colVec S u) x * g x).im
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : (g x).im = ((Host.resp K β H ν).G.map Complex.im *ᵥ v) x := by
      rw [hg, hξ]
      change (∑ y, (Host.resp K β H ν).G x y * ((v y : ℝ) : ℂ)).im = _
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun y _ => Complex.im_mul_ofReal _ _
    have e2 : star (colVec S u) x = ((v x : ℝ) : ℂ) := by
      rw [hξ]
      exact Complex.conj_ofReal _
    rw [e2, Complex.im_ofReal_mul, e1]
  have h2 : (star (colVec S u) ⬝ᵥ g).im = ∑ x, β * (ν x).im * ‖g x‖ ^ 2 := by
    have h3 : star (colVec S u) ⬝ᵥ g = star g ⬝ᵥ ((fieldPencil H 0 β ν)ᴴ *ᵥ g) := by
      rw [← hAg, star_mulVec, ← dotProduct_mulVec]
    have h4 : (star g ⬝ᵥ (H *ᵥ g)).im = 0 := hH.1.im_star_dotProduct_mulVec_self g
    rw [h3, pair_pencil, conjTranspose_sub, hH.1.eq, diagonal_conjTranspose, sub_mulVec,
      dotProduct_sub, Complex.sub_im, h4, zero_sub, dotProduct, Complex.im_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Pi.star_apply, mul_left_comm, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_mul_ofReal, Complex.conj_im,
      Complex.im_ofReal_mul]
    ring
  rw [h1, h2, l2sq]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ((Rmat (Host.resp K β H ν) * (Host.resp K β H ν).G) *ᵥ colVec S u) x =
      (Real.sqrt (β * (ν x).im) : ℂ) * g x := by
    rw [← mulVec_mulVec, ← hg]
    exact mulVec_diagonal _ _ _
  rw [e, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (mul_nonneg hβ.le (hν.2.2 x).le)]

/-- The resolvent identity on a vector `ξ` with `(H' − H)Gξ = 0`:
`G'ξ = Gξ + βG'[ν' − ν]Gξ`, the source of (27.13) [low:C:13]. -/
private theorem pair_resolvent {H H' : Matrix (Site l) (Site l) ℂ} {β : ℝ} {ν ν' : Site l → ℂ}
    (h : IsUnit (fieldPencil H 0 β ν).det) (h' : IsUnit (fieldPencil H' 0 β ν').det)
    {ξ : Site l → ℂ} (hΔ : (H' - H) *ᵥ (Host.green H β ν *ᵥ ξ) = 0) :
    Host.green H' β ν' *ᵥ ξ = Host.green H β ν *ᵥ ξ +
      (β : ℂ) • (Host.green H' β ν' *ᵥ fun x => (ν' x - ν x) * (Host.green H β ν *ᵥ ξ) x) := by
  obtain ⟨g, hg⟩ : ∃ g, g = Host.green H β ν *ᵥ ξ := ⟨_, rfl⟩
  rw [← hg] at hΔ ⊢
  have hAg : fieldPencil H 0 β ν *ᵥ g = ξ := by
    rw [hg, Host.green, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  have hA' : fieldPencil H' 0 β ν' *ᵥ g = ξ - (β : ℂ) • fun x => (ν' x - ν x) * g x := by
    have e : fieldPencil H' 0 β ν' = fieldPencil H 0 β ν + (H' - H) -
        (β : ℂ) • diagonal (fun x => ν' x - ν x) := by
      rw [fieldPencil, fieldPencil, ← diagonal_sub, smul_sub]
      abel
    have e' : (diagonal fun x => ν' x - ν x) *ᵥ g = fun x => (ν' x - ν x) * g x :=
      funext fun x => mulVec_diagonal _ _ _
    rw [e, sub_mulVec, add_mulVec, hAg, hΔ, add_zero, smul_mulVec, e']
  have h2 : Host.green H' β ν' *ᵥ (fieldPencil H' 0 β ν' *ᵥ g) = g := by
    rw [mulVec_mulVec, Host.green, nonsing_inv_mul _ h', one_mulVec]
  rw [hA', mulVec_sub, mulVec_smul] at h2
  exact sub_eq_iff_eq_add.1 h2

/-! ### The transfer of the source -/

/-- (27.13) [low:C:13], the restriction to the real kernel and the whitening on one square: a
source passes from `H` to `H'` with a loss of at most `2 rank(H' − H)` directions. -/
theorem source_transfer (Cw Cx Cν : ℝ) (hCw : 1 ≤ Cw) (hCx : 1 ≤ Cx) (hCν : 1 ≤ Cν) :
    ∃ C' δ₀ : ℝ, 1 ≤ C' ∧ 0 < δ₀ ∧
    ∀ (l : ℕ) [NeZero l] (K β Y dim : ℝ) (w : ℂ) (H H' : Matrix (Site l) (Site l) ℂ)
      (ν ν' : Site l → ℂ) (kk : ℕ) (p : Fin kk → Site l) (q : Src l kk),
    0 < K → 0 < β → 0 < Y → w.im = 1 → ‖w‖ ≤ Cν → RealSym H → RealSym H' →
    IsPositiveRoot H 0 β ν → IsPositiveRoot H' 0 β ν' → (∀ x, ‖ν x - w‖ ≤ δ₀) →
    (∀ x, ‖ν' x - w‖ ≤ δ₀) →
    MixLe (Host.resp K β H' ν').mass (passiveN (Host.resp K β H' ν').C 1) Cx →
    WarmEnd (Host.resp K β H ν) p Cw Y dim q →
    ∃ q' : Src l kk, WarmEnd (Host.resp K β H' ν') p C' Y (dim - 2 * ((H' - H).rank : ℝ)) q' := by
  have hδ0 : (0 : ℝ) < 1 / (64 * Cx) := by positivity
  refine ⟨64 * Cw, 1 / (64 * Cx), by linarith, hδ0, ?_⟩
  intro l _ K β Y dim w H H' ν ν' kk p q hK hβ hY hw _ hH hH' hν hν' hνw hν'w hmix hwarm
  obtain ⟨⟨hsupp, ⟨hPs, hPP⟩, -, hgram, hnorm, hdim⟩, hfour⟩ := hwarm
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (64 * Cx) := ⟨_, rfl⟩
  rw [← hδ] at hνw hν'w hδ0
  have hδ64 : δ ≤ 1 / 64 := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hyw : ∀ u : Site l → ℂ, (∀ x, ‖u x - w‖ ≤ δ) → ∀ x,
      63 / 64 ≤ (u x).im ∧ |(u x).im - 1| ≤ δ := fun u hu x => by
    have h1 : |(u x).im - 1| ≤ δ := by
      have h := (Complex.abs_im_le_norm (u x - w)).trans (hu x)
      rwa [Complex.sub_im, hw] at h
    exact ⟨by linarith [(abs_le.1 h1).1], h1⟩
  have hh : 0 < β / K := div_pos hβ hK
  have hmass' : ∀ a, 0 < (Host.resp K β H' ν').mass a := fun a =>
    mul_pos hh (pow_pos (hν'.2.2 a) 2)
  obtain ⟨hN, hskew⟩ := pair_ward hH' K hβ hν'
  rw [hN] at hmix
  obtain ⟨Q, hQs, hQQ, hPQ, hker, hrank⟩ :=
    pair_kernel (H' - H) ((Host.resp K β H ν).G * q.1.map Complex.ofReal) hPP
  have hQP : Q * q.2 = Q := by
    have h := congrArg transpose hPQ
    rwa [transpose_mul, hQs.eq, hPs.eq] at h
  have hkey : ∀ u : Fin kk → ℝ, Q *ᵥ u = u →
      9 / 16 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ (srcGram (Host.resp K β H' ν') q.1 *ᵥ u) ∧
      Fq (Host.resp K β H' ν') (colVec q.1 u) ≤ 16 * Cw * (∑ j, u j ^ 2) ^ 2 := by
    intro u hu
    have hPu : q.2 *ᵥ u = u := by rw [← hu, mulVec_mulVec, hPQ]
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = colVec q.1 u := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = Host.green H β ν *ᵥ ξ := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = (Rmat (Host.resp K β H ν) * (Host.resp K β H ν).G) *ᵥ ξ :=
      ⟨_, rfl⟩
    obtain ⟨z', hz'⟩ : ∃ z', z' =
        (Rmat (Host.resp K β H' ν') * (Host.resp K β H' ν').G) *ᵥ ξ := ⟨_, rfl⟩
    have hz2 : l2sq z = ∑ j, u j ^ 2 := by
      rw [hz, hξ, ← pair_gram hH K hβ hν q.1 u, hgram, hPu]
      simp [dotProduct, sq]
    have hΔ : (H' - H) *ᵥ (Host.green H β ν *ᵥ ξ) = 0 := by
      have h := hker u
      rw [hu, ← mulVec_mulVec] at h
      have e : q.1.map Complex.ofReal *ᵥ (fun j => ((u j : ℝ) : ℂ)) = ξ := funext fun x => by
        simp [hξ, colVec, mulVec, dotProduct]
      rwa [e] at h
    have hres := pair_resolvent hν.1 hν'.1 hΔ
    rw [← hg] at hres
    have hr : ∀ x, (Real.sqrt (β * (ν x).im) : ℂ) ≠ 0 := fun x =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hν.2.2 x))).ne'
    have hr' : ∀ x, (Real.sqrt (β * (ν' x).im) : ℂ) ≠ 0 := fun x =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hν'.2.2 x))).ne'
    have hzx : ∀ x, z x = (Real.sqrt (β * (ν x).im) : ℂ) * g x := fun x => by
      rw [hz, ← mulVec_mulVec, hg]
      exact mulVec_diagonal _ _ _
    have hz'x : ∀ x, z' x =
        (Real.sqrt (β * (ν' x).im) : ℂ) * (Host.green H' β ν' *ᵥ ξ) x := fun x => by
      rw [hz', ← mulVec_mulVec]
      exact mulVec_diagonal _ _ _
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Site l → ℝ, ρ = fun x =>
        Real.sqrt (β * (ν' x).im) / Real.sqrt (β * (ν x).im) := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : Site l → ℂ, e = fun x => (β : ℂ) * (ν' x - ν x) /
        ((Real.sqrt (β * (ν' x).im) : ℂ) * (Real.sqrt (β * (ν x).im) : ℂ)) := ⟨_, rfl⟩
    have hCf : ∀ x, ((Host.resp K β H' ν').C *ᵥ fun w => e w * z w) x =
        (Real.sqrt (β * (ν' x).im) : ℂ) *
          ((β : ℂ) * (Host.green H' β ν' *ᵥ fun w => (ν' w - ν w) * g w) x) := fun x => by
      change ∑ b, (Host.resp K β H' ν').C x b * (e b * z b) =
        (Real.sqrt (β * (ν' x).im) : ℂ) *
          ((β : ℂ) * ∑ b, Host.green H' β ν' x b * ((ν' b - ν b) * g b))
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 := hr b
      have h2 := hr' b
      rw [pair_C_apply K hβ.le, hzx, he]
      simp only []
      field_simp
    have hsplit : ∀ x, z' x = (ρ x : ℂ) * z x +
        ((Host.resp K β H' ν').C *ᵥ fun w => e w * z w) x := fun x => by
      have h1 := hr x
      rw [hCf, hz'x, hzx, congrFun hres x, hρ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div]
      field_simp
    have hρ1 : ∀ x, |ρ x - 1| ≤ 4 * δ := fun x => by
      have h1 := hyw ν hνw x
      have h2 := hyw ν' hν'w x
      have hy : 0 < (ν x).im := hν.2.2 x
      have hρ0 : 0 ≤ ρ x := by
        rw [hρ]
        exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hρ2 : ρ x ^ 2 = (ν' x).im / (ν x).im := by
        rw [hρ]
        simp only []
        rw [div_pow, Real.sq_sqrt (mul_nonneg hβ.le (hν'.2.2 x).le),
          Real.sq_sqrt (mul_nonneg hβ.le hy.le), mul_div_mul_left _ _ hβ.ne']
      have h3 : |ρ x ^ 2 - 1| ≤ 4 * δ := by
        rw [hρ2, div_sub_one hy.ne', abs_div, abs_of_pos hy, div_le_iff₀ hy]
        have h4 : |(ν' x).im - (ν x).im| ≤ 2 * δ := by
          have h := abs_sub_le (ν' x).im 1 (ν x).im
          rw [abs_sub_comm 1] at h
          linarith [h1.2, h2.2]
        nlinarith [h1.1]
      refine le_trans ?_ h3
      rw [show ρ x ^ 2 - 1 = (ρ x - 1) * (ρ x + 1) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ ρ x + 1)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have he1 : ∀ x, ‖e x‖ ≤ 4 * δ := fun x => by
      have h1 := hyw ν hνw x
      have h2 := hyw ν' hν'w x
      have h3 : ‖ν' x - ν x‖ ≤ 2 * δ := by
        have h := norm_sub_le_norm_sub_add_norm_sub (ν' x) w (ν x)
        rw [norm_sub_rev w] at h
        linarith [hνw x, hν'w x]
      have h4 : β * (63 / 64) ≤
          Real.sqrt (β * (ν' x).im) * Real.sqrt (β * (ν x).im) := by
        have h5 : ∀ t : ℝ, 63 / 64 ≤ t → Real.sqrt (β * (63 / 64)) ≤ Real.sqrt (β * t) :=
          fun t ht => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hβ.le)
        calc β * (63 / 64) = Real.sqrt (β * (63 / 64)) * Real.sqrt (β * (63 / 64)) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ _ := mul_le_mul (h5 _ h2.1) (h5 _ h1.1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h6 : 0 < Real.sqrt (β * (ν' x).im) * Real.sqrt (β * (ν x).im) :=
        lt_of_lt_of_le (by positivity) h4
      rw [he]
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg hβ.le]
      rw [div_le_iff₀ h6]
      calc β * ‖ν' x - ν x‖ ≤ β * (2 * δ) := mul_le_mul_of_nonneg_left h3 hβ.le
        _ ≤ 4 * δ * (β * (63 / 64)) := by nlinarith [mul_pos hβ hδ0]
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
    have hsmall : ∀ (f : Site l → ℂ), (∀ x, ‖f x‖ ≤ 4 * δ) →
        ∑ x, ‖f x * z x‖ ^ 2 ≤ (4 * δ) ^ 2 * ∑ x, ‖z x‖ ^ 2 := fun f hf => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf x) 2) (sq_nonneg _)
    obtain ⟨b, hb⟩ : ∃ b, b = (Host.resp K β H' ν').C *ᵥ fun w => e w * z w := ⟨_, rfl⟩
    have hbz : ∑ x, ‖b x‖ ^ 2 ≤ (4 * δ) ^ 2 * ∑ x, ‖z x‖ ^ 2 := by
      rw [hb]
      exact (pair_contract hskew _).trans (hsmall e he1)
    have hρz : ∀ x, ‖((ρ x : ℂ) - 1)‖ ≤ 4 * δ := fun x => by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hρ1 x
    constructor
    · have hn : ∀ v : Site l → ℂ, ‖WithLp.toLp 2 v‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := fun v => by
        rw [EuclideanSpace.norm_sq_eq]
      have hle : ∀ v : Site l → ℂ, ∑ x, ‖v x‖ ^ 2 ≤ (4 * δ) ^ 2 * ∑ x, ‖z x‖ ^ 2 →
          ‖WithLp.toLp 2 v‖ ≤ 4 * δ * ‖WithLp.toLp 2 z‖ := fun v h => by
        rw [← hn, ← hn, ← mul_pow] at h
        exact (pow_le_pow_iff_left₀ (norm_nonneg _)
          (mul_nonneg (by linarith) (norm_nonneg _)) two_ne_zero).1 h
      have hdec : WithLp.toLp 2 z = WithLp.toLp 2 z' -
          WithLp.toLp 2 (fun x => ((ρ x : ℂ) - 1) * z x) - WithLp.toLp 2 b := by
        rw [← WithLp.toLp_sub, ← WithLp.toLp_sub]
        congr 1
        funext x
        change z x = z' x - ((ρ x : ℂ) - 1) * z x - b x
        rw [hsplit x, hb]
        ring
      have h1 : ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 z'‖ +
          ‖WithLp.toLp 2 (fun x => ((ρ x : ℂ) - 1) * z x)‖ + ‖WithLp.toLp 2 b‖ := by
        conv_lhs => rw [hdec]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have h2 := hle _ (hsmall (fun x => (ρ x : ℂ) - 1) hρz)
      have h3 := hle _ hbz
      have h4 : 3 / 4 * ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 z'‖ := by
        have h5 := mul_le_mul_of_nonneg_right hδ64 (norm_nonneg (WithLp.toLp 2 z))
        linarith [norm_nonneg (WithLp.toLp 2 z)]
      have h6 := pow_le_pow_left₀ (by positivity) h4 2
      rw [mul_pow, hn, hn] at h6
      rw [pair_gram hH' K hβ hν' q.1 u, ← hξ, ← hz', ← hz2]
      unfold l2sq
      norm_num at h6 ⊢
      exact h6
    · have hFz : fourthC (Host.resp K β H ν).mass z ≤ Cw * (∑ j, u j ^ 2) ^ 2 := by
        have h := hfour u
        rw [hPu, ← hξ] at h
        rw [hz]
        exact h
      have hρfour : fourthC (Host.resp K β H' ν').mass (fun x => (ρ x : ℂ) * z x) =
          fourthC (Host.resp K β H ν).mass z := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hy : (ν x).im ≠ 0 := (hν.2.2 x).ne'
        have hy' : (ν' x).im ≠ 0 := (hν'.2.2 x).ne'
        have h4 : ρ x ^ 4 = ((ν' x).im / (ν x).im) ^ 2 := by
          rw [show ρ x ^ 4 = (ρ x ^ 2) ^ 2 by ring, hρ]
          simp only []
          rw [div_pow, Real.sq_sqrt (mul_nonneg hβ.le (hν'.2.2 x).le),
            Real.sq_sqrt (mul_nonneg hβ.le (hν.2.2 x).le), mul_div_mul_left _ _ hβ.ne']
        have hn : ‖((ρ x : ℝ) : ℂ) * z x‖ ^ 4 = ρ x ^ 4 * ‖z x‖ ^ 4 := by
          rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩]
        change ‖((ρ x : ℝ) : ℂ) * z x‖ ^ 4 / (β / K * (ν' x).im ^ 2) =
          ‖z x‖ ^ 4 / (β / K * (ν x).im ^ 2)
        rw [hn, h4]
        have hK' := hK.ne'
        have hβ' := hβ.ne'
        field_simp
      have hbfour : fourthC (Host.resp K β H' ν').mass b ≤ (∑ j, u j ^ 2) ^ 2 := by
        have h1 := pair_two_four hmass' hmix (fun w => e w * z w)
        rw [← hb] at h1
        have h2 : ∑ x, ‖e x * z x‖ ^ 2 ≤ (4 * δ) ^ 2 * ∑ j, u j ^ 2 := by
          rw [← hz2]
          exact hsmall e he1
        have h3 : Cx * (4 * δ) ^ 2 ≤ 1 := by
          have e1 : Cx * (4 * δ) ^ 2 = 1 / (256 * Cx) := by
            rw [hδ]
            field_simp
            ring
          rw [e1, div_le_one (by positivity)]
          linarith
        refine h1.trans ?_
        calc Cx ^ 2 * (∑ x, ‖e x * z x‖ ^ 2) ^ 2
            ≤ Cx ^ 2 * ((4 * δ) ^ 2 * ∑ j, u j ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2 2) (sq_nonneg _)
          _ = (Cx * (4 * δ) ^ 2) ^ 2 * (∑ j, u j ^ 2) ^ 2 := by ring
          _ ≤ 1 * (∑ j, u j ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_one₀
                (mul_nonneg (by linarith) (sq_nonneg _)) h3) (sq_nonneg _)
          _ = _ := one_mul _
      have hsum : fourthC (Host.resp K β H' ν').mass z' ≤
          8 * (fourthC (Host.resp K β H' ν').mass (fun x => (ρ x : ℂ) * z x) +
            fourthC (Host.resp K β H' ν').mass b) := by
        simp only [fourthC]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← add_div, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (hmass' x).le
        rw [hsplit x, ← hb]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans ?_
        exact (add_pow_le (norm_nonneg _) (norm_nonneg _) 4).trans_eq (by norm_num)
      change fourthC (Host.resp K β H' ν').mass
        ((Rmat (Host.resp K β H' ν') * (Host.resp K β H' ν').G) *ᵥ colVec q.1 u) ≤ _
      rw [← hξ, ← hz']
      rw [hρfour] at hsum
      have h1 : (∑ j, u j ^ 2) ^ 2 ≤ Cw * (∑ j, u j ^ 2) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hCw
      linarith
  obtain ⟨A, hA⟩ : ∃ A, A = Q * srcGram (Host.resp K β H' ν') q.1 * Q := ⟨_, rfl⟩
  have hGs : ((Host.resp K β H' ν').G.map Complex.im)ᵀ =
      (Host.resp K β H' ν').G.map Complex.im := by
    ext a b
    exact congrArg Complex.im (root_resolvent_symm hH'.1 hH'.2 hν'.1 a b)
  have hBs : (srcGram (Host.resp K β H' ν') q.1)ᵀ = srcGram (Host.resp K β H' ν') q.1 := by
    rw [srcGram, transpose_mul, transpose_mul, transpose_transpose, hGs, Matrix.mul_assoc]
  have hAs : A.IsSymm := by
    rw [IsSymm, hA, transpose_mul, transpose_mul, hQs.eq, hBs, Matrix.mul_assoc]
  have hQA : Q * A = A := by rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
  have hlow : ∀ v : Fin kk → ℝ, 9 / 16 * ∑ j, (Q *ᵥ v) j ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) := fun v => by
    have hQv : Q *ᵥ (Q *ᵥ v) = Q *ᵥ v := by rw [mulVec_mulVec, hQQ]
    refine (hkey _ hQv).1.trans_eq ?_
    rw [hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Q, ← mulVec_transpose, hQs.eq]
  obtain ⟨hNs, hQN, hNAN, hNn⟩ :=
    srcNorm_spec hAs ⟨hQs, hQQ⟩ hQA (by norm_num : (0 : ℝ) < 9 / 16) hlow
  obtain ⟨N, hNdef⟩ : ∃ N, N = srcNorm A Q := ⟨_, rfl⟩
  rw [← hNdef] at hNs hQN hNAN hNn
  have hNQ : N * Q = N := by
    have h := congrArg transpose hQN
    rwa [transpose_mul, hQs.eq, hNs.eq] at h
  have hNv : ∀ v : Fin kk → ℝ, ∑ j, (N *ᵥ v) j ^ 2 ≤ 16 / 9 * ∑ j, (Q *ᵥ v) j ^ 2 := fun v => by
    have h := hNn (Q *ᵥ v)
    rw [mulVec_mulVec, hNQ] at h
    exact h.trans_eq (by norm_num)
  refine ⟨(q.1 * N, Q), ⟨?_, ⟨hQs, hQQ⟩, ?_, ?_, ?_, ?_⟩, fun v => ?_⟩
  · intro x hx j
    change (q.1 * N) x j = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hsupp x hx k, zero_mul]
  · change q.1 * N * Q = q.1 * N
    rw [Matrix.mul_assoc, hNQ]
  · change srcGram (Host.resp K β H' ν') (q.1 * N) = Q
    have h1 : srcGram (Host.resp K β H' ν') (q.1 * N) =
        N * srcGram (Host.resp K β H' ν') q.1 * N := by
      simp only [srcGram, transpose_mul, hNs.eq, Matrix.mul_assoc]
    calc srcGram (Host.resp K β H' ν') (q.1 * N)
        = (N * Q) * srcGram (Host.resp K β H' ν') q.1 * (Q * N) := by rw [h1, hNQ, hQN]
      _ = N * A * N := by simp only [hA, Matrix.mul_assoc]
      _ = Q := hNAN
  · intro v
    change ∑ x, ((q.1 * N) *ᵥ v) x ^ 2 ≤ (64 * Cw) ^ 2 * Y * ∑ j, v j ^ 2
    rw [← mulVec_mulVec]
    refine (hnorm _).trans ?_
    have h1 : ∑ j, (N *ᵥ v) j ^ 2 ≤ 16 / 9 * ∑ j, v j ^ 2 :=
      (hNn v).trans_eq (by norm_num)
    have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : 0 ≤ Cw ^ 2 * Y := mul_nonneg (sq_nonneg _) hY.le
    refine (mul_le_mul_of_nonneg_left h1 h3).trans ?_
    nlinarith [mul_nonneg h3 h2]
  · change dim - 2 * ((H' - H).rank : ℝ) ≤ (Q.rank : ℝ)
    have h : (q.2.rank : ℝ) ≤ Q.rank + 2 * (H' - H).rank := by exact_mod_cast hrank
    linarith
  · have hu : Q *ᵥ (N *ᵥ v) = N *ᵥ v := by rw [mulVec_mulVec, hQN]
    have h1 := (hkey _ hu).2
    have e : colVec (q.1 * N) v = colVec q.1 (N *ᵥ v) := by
      funext a
      simp only [colVec, mulVec_mulVec]
    change Fq (Host.resp K β H' ν') (colVec (q.1 * N) v) ≤
      64 * Cw * (∑ j, (Q *ᵥ v) j ^ 2) ^ 2
    rw [e]
    refine h1.trans ?_
    have h2 : (∑ j, (N *ᵥ v) j ^ 2) ^ 2 ≤ (16 / 9 * ∑ j, (Q *ᵥ v) j ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hNv v) 2
    have h3 : 0 ≤ Cw * (∑ j, (Q *ᵥ v) j ^ 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 16 * Cw)).trans ?_
    nlinarith

end Anderson2D.Assign
