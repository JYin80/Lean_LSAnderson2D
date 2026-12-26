module

public import AndersonEdge.Lists.DirStage
public import AndersonEdge.Lists.ListStage
public import AndersonEdge.Sets.SetsWarm

/-!
# The final lists (§20.2 [sub:closure-4])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open Anderson2D.RLists

noncomputable section

namespace AndersonEdge

/-- (20.5) [eq:L6] for one list `S₀` of length `k` at one state: a real `B` with at least
`c_wk/log(2 + k)` columns, `‖B‖² ≤ C_w`, `(RGS₀B)*RGS₀B = I` and `‖RGS₀B‖⁴_{2→4,c} ≤ C_w` on complex
vectors. -/
def ListOut {l : ℕ} [NeZero l] {kk : ℕ} (d : RespData l) (S₀ : Matrix (Site l) (Fin kk) ℝ)
    (cw Cw : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Matrix (Fin kk) (Fin r) ℝ), cw * (kk / Real.log (2 + kk)) ≤ r ∧
    (∀ v : Fin r → ℝ, ∑ j, (B *ᵥ v) j ^ 2 ≤ Cw * ∑ j, v j ^ 2) ∧
    (srcU d (S₀ * B))ᴴ * srcU d (S₀ * B) = 1 ∧ srcGram d (S₀ * B) = 1 ∧
    ∀ v : Fin r → ℂ, ∑ x, ‖(srcU d (S₀ * B) *ᵥ v) x‖ ^ 4 / d.mass x ≤
      Cw * (∑ j, ‖v j‖ ^ 2) ^ 2

section Out

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- At a positive solution `G` is symmetric and `G*R²G = Im G`, from `C⁻¹ = L − i`. -/
private theorem edgeLists_ward {d : RespData l} (hd : SrcRoot d) :
    d.Gᵀ = d.G ∧
      d.Gᴴ * (diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) *
          diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ))) * d.G =
        (d.G.map Complex.im).map Complex.ofReal := by
  obtain ⟨-, hβ, hy, -, hL, hC⟩ := hd
  set r : Site l → ℂ := fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) with hr
  have hr0 : ∀ x, r x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  set R : Matrix (Site l) (Site l) ℂ := diagonal r with hR
  have hRu : IsUnit R := by
    rw [hR, isUnit_diagonal, Pi.isUnit_iff]
    exact fun x => isUnit_iff_ne_zero.2 (hr0 x)
  have hRH : Rᴴ = R := by
    rw [hR, diagonal_conjTranspose]
    congr 1
    funext x
    simp [hr, Complex.conj_ofReal]
  have hCR : d.C = R * d.G * R := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [hR, mul_diagonal, diagonal_mul]
    simp only [hr, RespData.C, of_apply, Real.sqrt_mul hβ.le]
    push_cast
    linear_combination -(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  set A : Matrix (Site l) (Site l) ℂ :=
    (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) with hA
  have hdet : IsUnit d.C.det := by
    by_contra h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp [hA] at this
  have hAC : A * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hdet
  have hAT : Aᵀ = A := by
    rw [hA, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hAH : Aᴴ - A = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    have hs : realL d b a = realL d a b := hL.apply a b
    by_cases h : a = b
    · subst h
      simp [hA]
      ring
    · simp [hA, h, hs]
  have hsym : d.Cᵀ = d.C := by
    have h1 : d.Cᵀ * A = 1 := by
      rw [← transpose_one, ← hAC, transpose_mul, hAT]
    calc d.Cᵀ = d.Cᵀ * (A * d.C) := by rw [hAC, Matrix.mul_one]
      _ = d.C := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    have h1 : d.Cᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, hAC, conjTranspose_one]
    have h2 : d.Cᴴ * (Aᴴ - A) * d.C = d.C - d.Cᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, hAC,
        Matrix.mul_one]
    rw [← h2, hAH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hGs : d.Gᵀ = d.G := by
    ext a b
    have h1 := congrFun (congrFun hsym a) b
    rw [transpose_apply, hCR, hR, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul] at h1
    have h2 : (r a * r b) * d.G b a = (r a * r b) * d.G a b := by linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero (hr0 a) (hr0 b)) h2
  refine ⟨hGs, ?_⟩
  have hdiff : d.G - d.Gᴴ = (2 * Complex.I) • (d.Gᴴ * (R * R) * d.G) := by
    have h1 : R * (d.G - d.Gᴴ) * R = R * ((2 * Complex.I) • (d.Gᴴ * (R * R) * d.G)) * R := by
      have h2 := hskew
      rw [hCR, conjTranspose_mul, conjTranspose_mul, hRH] at h2
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc] at h2 ⊢
      exact h2
    exact hRu.mul_left_cancel (hRu.mul_right_cancel h1)
  ext a b
  have h := congrFun (congrFun hdiff a) b
  have hGab : d.G b a = d.G a b := congrFun (congrFun hGs a) b
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, hGab, Complex.star_def,
    Complex.sub_conj, smul_eq_mul] at h
  rw [map_apply, map_apply]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (h.symm.trans ?_)
  push_cast
  ring

/-- The Gram of `U = RGS` is `Sᵀ(Im G)S`. -/
private theorem edgeLists_UU {d : RespData l} (hd : SrcRoot d) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcU d S)ᴴ * srcU d S = (srcGram d S).map Complex.ofReal := by
  have hW := (edgeLists_ward hd).2
  set R : Matrix (Site l) (Site l) ℂ :=
    diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) with hR
  have hRH : Rᴴ = R := by
    rw [hR, diagonal_conjTranspose]
    congr 1
    funext x
    simp [Complex.conj_ofReal]
  have hSH : (S.map Complex.ofReal)ᴴ = Sᵀ.map Complex.ofReal := by
    ext i x
    simp [Complex.conj_ofReal]
  have hU : srcU d S = R * d.G * S.map Complex.ofReal := rfl
  have hg : (srcGram d S).map Complex.ofReal =
      Sᵀ.map Complex.ofReal * (d.G.map Complex.im).map Complex.ofReal * S.map Complex.ofReal := by
    change (Sᵀ * d.G.map Complex.im * S).map Complex.ofRealHom = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [hg, ← hW, hU, conjTranspose_mul, conjTranspose_mul, hRH, hSH]
  simp only [Matrix.mul_assoc]

end Out

/-- An orthonormal basis of the range of an orthogonal projection, as the columns of a matrix. -/
private theorem edgeLists_basis {kk : ℕ} {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) :
    ∃ O : Matrix (Fin kk) (Fin P.rank) ℝ, Oᵀ * O = 1 ∧ P * O = O := by
  have hA : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hP.1
  have hc : Fintype.card {k // hA.eigenvalues k ≠ 0} = P.rank := hA.rank_eq_card_non_zero_eigs.symm
  let e : Fin P.rank ≃ {k // hA.eigenvalues k ≠ 0} := (Fintype.equivFinOfCardEq hc).symm
  have hv : ∀ k, P *ᵥ ⇑(hA.eigenvectorBasis k) =
      hA.eigenvalues k • ⇑(hA.eigenvectorBasis k) := fun k => hA.mulVec_eigenvectorBasis k
  have hone : ∀ k, hA.eigenvalues k ≠ 0 → hA.eigenvalues k = 1 := fun k hk => by
    have h1 : P *ᵥ (P *ᵥ ⇑(hA.eigenvectorBasis k)) = P *ᵥ ⇑(hA.eigenvectorBasis k) := by
      rw [mulVec_mulVec, hP.2]
    rw [hv, mulVec_smul, hv, smul_smul] at h1
    have h2 : (hA.eigenvalues k * hA.eigenvalues k - hA.eigenvalues k) •
        (⇑(hA.eigenvectorBasis k) : Fin kk → ℝ) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · have h4 : hA.eigenvalues k * (hA.eigenvalues k - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 hk
      · linarith
    · exfalso
      have h4 := hA.eigenvectorBasis.orthonormal.1 k
      have h5 : hA.eigenvectorBasis k = 0 := by
        ext i; exact congrFun h3 i
      rw [h5, norm_zero] at h4
      exact zero_ne_one h4
  refine ⟨of fun i j => hA.eigenvectorBasis (e j) i, ?_, ?_⟩
  · ext i j
    have h1 := (orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal) (e i) (e j)
    rw [Matrix.mul_apply]
    simp only [transpose_apply, of_apply]
    rw [PiLp.inner_apply] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    have h2 : ((e i : Fin kk) = e j) ↔ i = j :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => by rw [h]⟩
    rw [Matrix.one_apply, ← if_congr h2 rfl rfl, ← h1]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  · ext i j
    have h1 := congrFun (hv (e j)) i
    rw [hone _ (e j).property, one_smul] at h1
    rw [Matrix.mul_apply]
    exact h1

/-- A source of `S₀` with Gram the identity and the fourth bound on real vectors gives (20.5)
[eq:L6]: an orthonormal basis of the kept range, and the factor four of complex vectors. -/
theorem listOut_source {l : ℕ} [NeZero l] {kk : ℕ} {d : RespData l} (hd : SrcRoot d)
    {S₀ : Matrix (Site l) (Fin kk) ℝ} {b f cw : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f) {q : Src l kk}
    (hq : ListSrc S₀ b q) (hA : srcGram d q.1 = q.2) (hF : DirFourth d f q)
    (hr : cw * (kk / Real.log (2 + kk)) ≤ (q.2.rank : ℝ)) : ListOut d S₀ cw (max b (4 * f)) := by
  have _ := hb
  obtain ⟨hP, B, hB, hBP, hBb⟩ := hq
  obtain ⟨O, hO, hPO⟩ := edgeLists_basis hP
  have hS : S₀ * (B * O) = q.1 * O := by rw [hB, Matrix.mul_assoc]
  have hOn : ∀ v : Fin q.2.rank → ℝ, ∑ j, (O *ᵥ v) j ^ 2 = ∑ j, v j ^ 2 := fun v => by
    have h1 : (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]
    simpa only [dotProduct, ← sq] using h1
  have hG : srcGram d (S₀ * (B * O)) = 1 := by
    have h1 : srcGram d (q.1 * O) = Oᵀ * (srcGram d q.1 * O) := by
      simp only [srcGram, transpose_mul, Matrix.mul_assoc]
    rw [hS, h1, hA, hPO, hO]
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    have := hd.1; have := hd.2.1; have := hd.2.2.1 x
    simp only [RespData.mass, RespData.h]; positivity
  refine ⟨q.2.rank, B * O, hr, fun v => ?_, ?_, hG, fun v => ?_⟩
  · rw [← mulVec_mulVec]
    refine (hBb _).trans ?_
    rw [hOn]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [edgeLists_UU hd, hG]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  -- the fourth bound on complex vectors
  have hreal : ∀ a : Fin q.2.rank → ℝ,
      ∑ x, ‖(srcU d (S₀ * (B * O)) *ᵥ fun j => (a j : ℂ)) x‖ ^ 4 / d.mass x ≤
        f * (∑ j, a j ^ 2) ^ 2 := fun a => by
    have h1 := hF (O *ᵥ a)
    rw [mulVec_mulVec, hPO, hOn] at h1
    refine le_of_eq_of_le ?_ h1
    have h2 : (srcU d (S₀ * (B * O)) *ᵥ fun j => (a j : ℂ)) =
        (Return.Rmat d * d.G) *ᵥ Return.colVec q.1 (O *ᵥ a) := by
      rw [hS, srcU, ← mulVec_mulVec]
      congr 1
      funext x
      rw [Return.colVec, mulVec_mulVec]
      simp [mulVec, dotProduct]
    rw [h2]
    rfl
  obtain ⟨a, ha⟩ : ∃ a : Fin q.2.rank → ℝ, a = fun j => (v j).re := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin q.2.rank → ℝ, a' = fun j => (v j).im := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Site l → ℝ,
    X = fun x => ‖(srcU d (S₀ * (B * O)) *ᵥ fun j => (a j : ℂ)) x‖ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Site l → ℝ,
    Z = fun x => ‖(srcU d (S₀ * (B * O)) *ᵥ fun j => (a' j : ℂ)) x‖ := ⟨_, rfl⟩
  have hX4 : ∑ x, X x ^ 4 / d.mass x ≤ f * (∑ j, a j ^ 2) ^ 2 := by rw [hX]; exact hreal a
  have hZ4 : ∑ x, Z x ^ 4 / d.mass x ≤ f * (∑ j, a' j ^ 2) ^ 2 := by rw [hZ]; exact hreal a'
  have hv : v = (fun j => (a j : ℂ)) + Complex.I • fun j => (a' j : ℂ) := by
    funext j
    simp only [ha, ha', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]; exact (Complex.re_add_im _).symm
  have hle : ∀ x, ‖(srcU d (S₀ * (B * O)) *ᵥ v) x‖ ≤ X x + Z x := fun x => by
    rw [hv, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, hX, hZ]
  have hnv : ∑ j, ‖v j‖ ^ 2 = (∑ j, a j ^ 2) + ∑ j, a' j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, ha, ha', sq, sq]
  obtain ⟨α, hα⟩ : ∃ α, α = ∑ j, a j ^ 2 := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α', α' = ∑ j, a' j ^ 2 := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hα0' : 0 ≤ α' := hα' ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hα] at hX4
  rw [← hα'] at hZ4
  rw [hnv, ← hα, ← hα']
  have hX0 : ∀ x, 0 ≤ X x := fun x => by rw [hX]; exact norm_nonneg _
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => by rw [hZ]; exact norm_nonneg _
  have hcross : ∑ x, X x ^ 2 * Z x ^ 2 / d.mass x ≤ f * (α * α') := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x => X x ^ 2 / Real.sqrt (d.mass x)) (fun x => Z x ^ 2 / Real.sqrt (d.mass x))
    have h2 : ∀ x, X x ^ 2 / Real.sqrt (d.mass x) * (Z x ^ 2 / Real.sqrt (d.mass x)) =
        X x ^ 2 * Z x ^ 2 / d.mass x := fun x => by
      rw [div_mul_div_comm, Real.mul_self_sqrt (hmass x).le]
    have h3 : ∀ (Y : Site l → ℝ) x, (Y x ^ 2 / Real.sqrt (d.mass x)) ^ 2 = Y x ^ 4 / d.mass x :=
      fun Y x => by rw [div_pow, Real.sq_sqrt (hmass x).le, ← pow_mul]
    simp only [h2, h3] at h1
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine h1.trans ?_
    calc _ ≤ (f * α ^ 2) * (f * α' ^ 2) := by
          refine mul_le_mul hX4 hZ4 (Finset.sum_nonneg fun x _ => ?_) (by positivity)
          have := hmass x; have := hZ0 x; positivity
      _ = _ := by ring
  have hpt : ∀ x, ‖(srcU d (S₀ * (B * O)) *ᵥ v) x‖ ^ 4 / d.mass x ≤
      4 * (X x ^ 4 / d.mass x) + 8 * (X x ^ 2 * Z x ^ 2 / d.mass x) +
        4 * (Z x ^ 4 / d.mass x) := fun x => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle x) 4
    have h2 : (X x + Z x) ^ 4 ≤ 4 * X x ^ 4 + 8 * (X x ^ 2 * Z x ^ 2) + 4 * Z x ^ 4 := by
      have h3 : (X x + Z x) ^ 2 ≤ 2 * (X x ^ 2 + Z x ^ 2) := by nlinarith [sq_nonneg (X x - Z x)]
      have h4 := pow_le_pow_left₀ (sq_nonneg _) h3 2
      calc (X x + Z x) ^ 4 = ((X x + Z x) ^ 2) ^ 2 := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    have h3 := div_le_div_of_nonneg_right (h1.trans h2) (hmass x).le
    refine h3.trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  calc _ ≤ 4 * f * (α + α') ^ 2 := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- (17.3) [eq:W3] from (20.5) [eq:L6] by min–max: at least `c_wk/log(2 + k)` eigenvalues of
`S₀ᵗ(Im G)S₀` are at least `1/C_w`. -/
theorem listOut_count {l : ℕ} [NeZero l] {kk : ℕ} {d : RespData l}
    {S₀ : Matrix (Site l) (Fin kk) ℝ} {cw Cw : ℝ} (hCw : 0 < Cw) (h : ListOut d S₀ cw Cw)
    (hA : (srcGram d S₀).IsHermitian) :
    cw * (kk / Real.log (2 + kk)) ≤ (Fintype.card {k // 1 / Cw ≤ hA.eigenvalues k} : ℝ) := by
  obtain ⟨r, B, hr, hB, -, hG, -⟩ := h
  refine hr.trans (Nat.cast_le.2 ?_)
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin kk) (Fin kk) ℝ,
    U = (hA.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) := ⟨_, rfl⟩
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by
    rw [← hstar, hU]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hAU : srcGram d S₀ = U * diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← hU, hstar]
    rfl
  have hnorm : ∀ w : Fin kk → ℝ, ∑ j, (Uᵀ *ᵥ w) j ^ 2 = ∑ j, w j ^ 2 := fun w => by
    have h1 : (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) = w ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hUU,
        one_mulVec]
    simpa only [dotProduct, ← sq] using h1
  have hform : ∀ v : Fin r → ℝ,
      ∑ k, hA.eigenvalues k * (Uᵀ *ᵥ (B *ᵥ v)) k ^ 2 = ∑ j, v j ^ 2 := fun v => by
    have h1 : v ⬝ᵥ (srcGram d (S₀ * B) *ᵥ v) =
        (B *ᵥ v) ⬝ᵥ (srcGram d S₀ *ᵥ (B *ᵥ v)) := by
      have h2 : srcGram d (S₀ * B) = Bᵀ * (srcGram d S₀ * B) := by
        simp only [srcGram, transpose_mul, Matrix.mul_assoc]
      rw [h2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h3 : (B *ᵥ v) ⬝ᵥ (srcGram d S₀ *ᵥ (B *ᵥ v)) =
        (Uᵀ *ᵥ (B *ᵥ v)) ⬝ᵥ (diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ (B *ᵥ v))) := by
      have h4 : ∀ w : Fin kk → ℝ, srcGram d S₀ *ᵥ w =
          U *ᵥ (diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ w)) := fun w => by
        rw [mulVec_mulVec, mulVec_mulVec, ← hAU]
      rw [h4, dotProduct_mulVec, ← mulVec_transpose]
    rw [hG, one_mulVec, h3] at h1
    have h4 : ∑ j, v j ^ 2 = v ⬝ᵥ v := by simp only [dotProduct, ← sq]
    rw [h4, h1]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ => by ring
  let T : (Fin r → ℝ) →ₗ[ℝ] ({k // 1 / Cw ≤ hA.eigenvalues k} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ Subtype.val).comp (Matrix.mulVecLin (Uᵀ * B))
  have hT : ∀ v k, T v k = (Uᵀ *ᵥ (B *ᵥ v)) k.val := fun v k => by
    rw [mulVec_mulVec]; rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : ∀ k, 1 / Cw ≤ hA.eigenvalues k → (Uᵀ *ᵥ (B *ᵥ v)) k = 0 := fun k hk => by
      rw [← hT v ⟨k, hk⟩, hv]; rfl
    have h1 : 1 / Cw * ∑ k, (Uᵀ *ᵥ (B *ᵥ v)) k ^ 2 ≤
        ∑ k, hA.eigenvalues k * (Uᵀ *ᵥ (B *ᵥ v)) k ^ 2 := by
      rw [hnorm, hform]
      have := hB v
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCw]; linarith
    have h2 : ∀ k ∈ Finset.univ, 0 ≤ (1 / Cw - hA.eigenvalues k) * (Uᵀ *ᵥ (B *ᵥ v)) k ^ 2 :=
      fun k _ => by
        by_cases hk : 1 / Cw ≤ hA.eigenvalues k
        · rw [h0 k hk]; simp
        · exact mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : ∑ k, (1 / Cw - hA.eigenvalues k) * (Uᵀ *ᵥ (B *ᵥ v)) k ^ 2 = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg h2)
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h3
    have h5 : ∀ k, (Uᵀ *ᵥ (B *ᵥ v)) k = 0 := fun k => by
      by_cases hk : 1 / Cw ≤ hA.eigenvalues k
      · exact h0 k hk
      · rcases mul_eq_zero.1 (h4 k (Finset.mem_univ _)) with h6 | h6
        · linarith
        · exact pow_eq_zero_iff two_ne_zero |>.1 h6
    have h6 := hform v
    simp only [h5, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero] at h6
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).1 h6.symm
    funext j
    exact pow_eq_zero_iff two_ne_zero |>.1 (h7 j (Finset.mem_univ _))
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at this

/-- The fourth bound over the terminal stages (§20.2 [sub:closure-4]): with one stage of length at
least three and one join per step, `F*_{j+1} ≤ 1.1(e^{−g_j/2}F*_j + C) + 1`, the transient decays as
`e^{−∑g/3}` and the limit depends on `C` only; the row costs of the joins multiply to a bounded
factor. -/
theorem lists_recurrence {f b g : ℕ → ℝ} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hf0 : ∀ j, 0 ≤ f j) (hg : ∀ j, 3 ≤ g j)
    (hf : ∀ j, f (j + 1) ≤ 1.1 * (Real.exp (-(g j / 2)) * f j + C) + 1)
    (hb : ∀ j, 0 ≤ b j ∧ b (j + 1) ≤ b j * (1 + ε)) (j : ℕ) :
    f j ≤ Real.exp (-((∑ i ∈ Finset.range j, g i) / 3)) * f 0 + (2 * C + 2) ∧
      b j ≤ Real.exp (ε * j) * b 0 := by
  have he : ∀ i, 1.1 * Real.exp (-(g i / 2)) ≤ Real.exp (-(g i / 3)) := fun i => by
    have h1 : Real.exp (-(g i / 3)) = Real.exp (-(g i / 2)) * Real.exp (g i / 6) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : 1.1 ≤ Real.exp (g i / 6) := by
      have := Real.add_one_le_exp (g i / 6)
      have := hg i
      linarith
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have he2 : ∀ i, Real.exp (-(g i / 2)) ≤ 1 / 4 := fun i => by
    have h1 : Real.exp (-(g i / 2)) ≤ Real.exp (-(3 / 2)) :=
      Real.exp_le_exp.2 (by linarith [hg i])
    have h2 : (4 : ℝ) ≤ Real.exp (3 / 2) := by
      have h3 : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have h4 := Real.add_one_le_exp (1 / 2 : ℝ)
      have h5 := Real.exp_one_gt_d9
      rw [h3]; nlinarith
    refine h1.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  induction j with
  | zero => simpa using by positivity
  | succ j ih =>
    refine ⟨?_, ?_⟩
    · obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-((∑ i ∈ Finset.range j, g i) / 3)) * f 0 := ⟨_, rfl⟩
      have hX0 : 0 ≤ X := hX ▸ mul_nonneg (Real.exp_pos _).le (hf0 0)
      have h1 : Real.exp (-((∑ i ∈ Finset.range (j + 1), g i) / 3)) * f 0 =
          Real.exp (-(g j / 3)) * X := by
        rw [hX, Finset.sum_range_succ, ← mul_assoc, ← Real.exp_add]; congr 2; ring
      have h2 := ih.1
      rw [← hX] at h2
      rw [h1]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(g j / 2))).le
      have h4 := mul_le_mul_of_nonneg_right (he j) hX0
      have h5 := mul_le_mul_of_nonneg_right (he2 j) (by linarith : 0 ≤ 2 * C + 2)
      have h6 := hf j
      nlinarith
    · have h1 : Real.exp (ε * (j + 1 : ℕ)) = Real.exp (ε * j) * Real.exp ε := by
        rw [← Real.exp_add]; push_cast; ring_nf
      have h2 : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
      calc b (j + 1) ≤ b j * (1 + ε) := (hb j).2
        _ ≤ Real.exp (ε * j) * b 0 * (1 + ε) :=
          mul_le_mul_of_nonneg_right ih.2 (by linarith)
        _ ≤ Real.exp (ε * j) * b 0 * Real.exp ε :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos _).le (hb 0).1)
        _ = _ := by rw [h1]; ring

/-- A logarithm times a constant is below every positive power, for large arguments. -/
private theorem edgeLists_log_le (a A B : ℝ) (ha : 0 < a) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → A * Real.log u + B ≤ u ^ a := by
  have h1 := (isLittleO_log_rpow_atTop ha).bound (c := 1 / (2 * (|A| + 1))) (by positivity)
  have h2 := (tendsto_rpow_atTop ha).eventually_ge_atTop (2 * |B|)
  obtain ⟨u₀, h⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨h3, h4⟩ := h u ((le_max_left _ _).trans hu)
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hl := Real.log_nonneg hu1
  have hp : 0 ≤ u ^ a := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at h3
  have h5 : A * Real.log u ≤ u ^ a / 2 := by
    calc A * Real.log u ≤ (|A| + 1) * Real.log u :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hl
      _ ≤ (|A| + 1) * (1 / (2 * (|A| + 1)) * u ^ a) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = u ^ a / 2 := by field_simp
  linarith [le_abs_self B]

/-- The powers of `𝔟` are above every logarithm of `u` when `u ≤ 𝔟^{A_b}`. -/
private theorem edgeLists_log_b (a A B Ab : ℝ) (ha : 0 < a) (hAb : 1 ≤ Ab) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → u ≤ 𝔟 ^ Ab →
      A * Real.log u + B ≤ 𝔟 ^ a := by
  have hA0 : 0 < Ab := by linarith
  obtain ⟨u₀, h0, h⟩ := edgeLists_log_le (a / Ab) A B (by positivity)
  refine ⟨u₀, h0, fun u 𝔟 hu h𝔟 hub => (h u hu).trans ?_⟩
  have h1 := Real.rpow_le_rpow (by linarith) hub (by positivity : 0 ≤ a / Ab)
  rwa [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hA0.ne'] at h1

/-- A sum over a family that depends on the length only, by the number of members of each length. -/
private theorem edgeLists_fibers {ι : Type} [Fintype ι] (kk : ι → ℕ) (K : ℕ)
    (h : ∀ i, 1 ≤ kk i ∧ kk i ≤ K) (w f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hw : ∀ k, (Nat.card {i // kk i = k} : ℝ) ≤ w k) :
    ∑ i, f (kk i) ≤ ∑ k ∈ Finset.range K, w (k + 1) * f (k + 1) := by
  classical
  have h1 : ∑ k ∈ Finset.range K, w (k + 1) * f (k + 1) = ∑ k ∈ Finset.Icc 1 K, w k * f k := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => w k * f k) 0 K 1]
    rfl
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 K) (g := kk)
    (fun i _ => Finset.mem_Icc.2 (h i))]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf k)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact hw k

/-- A geometric sum with ratio at most one half. -/
private theorem edgeLists_geom {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) (K : ℕ) :
    ∑ k ∈ Finset.range K, q ^ (k + 1) ≤ 2 * q := by
  have h : (∑ k ∈ Finset.range K, q ^ (k + 1)) + 2 * q ^ (K + 1) ≤ 2 * q := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : 0 ≤ q ^ (K + 1) := pow_nonneg hq _
      have h2 : q ^ (K + 1 + 1) = q ^ (K + 1) * q := pow_succ _ _
      rw [h2]
      nlinarith
  have := pow_nonneg hq (K + 1)
  linarith

/-- The union over the lists (§19 [sec:primary] and §20.2 [sub:closure-4]): a family with at most
`exp(C_ℓk log u)` lists of each length `k ≤ C_Lu𝔟^{−.04}` costs a rejection below every power of
`u`, for the failure `exp(−k𝔟^{dExp/80000})` of one list before `i_*` and for the failure in (20.4)
[eq:L5] after it. -/
theorem lists_union (Cl CL Ab c C₀ D : ℝ) (hCl : 0 ≤ Cl) (hCL : 0 < CL) (hAb : 1 ≤ Ab) (hc : 0 < c)
    (hC₀ : 0 < C₀) : ∃ u₀ : ℝ, ∀ u 𝔟 Y : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab → 0 < Y →
    Y ≤ C₀ → ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ),
    (∀ i, 1 ≤ kk i ∧ (kk i : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ))) →
    (∀ k : ℕ, (Nat.card {i // kk i = k} : ℝ) ≤ Real.exp (Cl * k * Real.log u)) →
    ∑ i, (Real.exp (-(kk i * 𝔟 ^ (dExp / 80000))) +
      Real.exp (-(c * (u / Y) * 𝔟 ^ (-(4 * alExp))))) ≤ u ^ (-D) := by
  have he1 : 0 < dExp / 80000 := by norm_num [dExp]
  obtain ⟨u₁, h11, h1⟩ := edgeLists_log_b (dExp / 80000) (2 * (Cl + |D|)) 4 Ab he1 hAb
  obtain ⟨u₂, h12, h2⟩ := edgeLists_log_b (0.04 - 4 * alExp) (C₀ / c * (Cl * CL + |D|))
    (C₀ / c * (CL + 1)) Ab (by norm_num [alExp]) hAb
  refine ⟨max (max u₁ u₂) 2, fun u 𝔟 Y hu h𝔟 h𝔟u hub hY hYC ι _ kk hk hcard => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
  have hu0 : 0 < u := by linarith
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  replace h1 := h1 u 𝔟 hu1 h𝔟 hub
  replace h2 := h2 u 𝔟 hu2 h𝔟 hub
  obtain ⟨X, hX⟩ : ∃ X, X = 𝔟 ^ (dExp / 80000) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 𝔟 ^ (0.04 - 4 * alExp) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = u * 𝔟 ^ (-(0.04 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log u := ⟨_, rfl⟩
  rw [← hX, ← hΛ] at h1
  rw [← hQ, ← hΛ] at h2
  rw [← hΛ] at hL
  have hD : Real.exp (-(|D| * Λ)) ≤ u ^ (-D) := by
    rw [Real.rpow_def_of_pos hu0, ← hΛ]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (le_abs_self D) hL
    linarith
  have hw1 : 1 ≤ w := by
    have h3 : 𝔟 ^ (0.04 : ℝ) ≤ u := by
      calc 𝔟 ^ (0.04 : ℝ) ≤ (u ^ (2 : ℝ)) ^ (0.04 : ℝ) := by
            refine Real.rpow_le_rpow h𝔟.le ?_ (by norm_num)
            rw [Real.rpow_two]; nlinarith
        _ = u ^ (0.08 : ℝ) := by rw [← Real.rpow_mul hu0.le]; norm_num
        _ ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = u := Real.rpow_one u
    rw [hw, Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h𝔟 _)]
    linarith
  have hQw : u * 𝔟 ^ (-(4 * alExp)) = Q * w := by
    have : 𝔟 ^ (-(4 * alExp)) = 𝔟 ^ (0.04 - 4 * alExp) * 𝔟 ^ (-(0.04 : ℝ)) := by
      rw [← Real.rpow_add h𝔟]; congr 1; ring
    rw [hQ, hw, this]; ring
  obtain ⟨K, hK⟩ : ∃ K, K = ⌊CL * w⌋₊ := ⟨_, rfl⟩
  have hKw : (K : ℝ) ≤ CL * w := hK ▸ Nat.floor_le (by positivity)
  have hkK : ∀ i, 1 ≤ kk i ∧ kk i ≤ K := fun i => ⟨(hk i).1, by
    rw [hK]; refine Nat.le_floor ((hk i).2.trans (le_of_eq ?_)); rw [hw]; ring⟩
  simp only [← hΛ] at hcard
  rw [← hX, Finset.sum_add_distrib]
  -- the first sum
  have hA := edgeLists_fibers kk K hkK (fun k => Real.exp (Cl * k * Λ))
    (fun k => Real.exp (-(k * X))) (fun k => (Real.exp_pos _).le) hcard
  have hA' : ∑ k ∈ Finset.range K, Real.exp (Cl * (k + 1 : ℕ) * Λ) *
      Real.exp (-((k + 1 : ℕ) * X)) ≤ 2 * Real.exp (Cl * Λ - X) := by
    have h3 : ∀ k : ℕ, Real.exp (Cl * (k + 1 : ℕ) * Λ) * Real.exp (-((k + 1 : ℕ) * X)) =
        Real.exp (Cl * Λ - X) ^ (k + 1) := fun k => by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [h3]
    refine edgeLists_geom (Real.exp_pos _).le ?_ K
    have h4 : Real.exp (Cl * Λ - X) ≤ Real.exp (-1) := by
      refine Real.exp_le_exp.2 ?_
      have h5 : 0 ≤ Cl * Λ := mul_nonneg hCl hL
      have h6 : 0 ≤ |D| * Λ := mul_nonneg (abs_nonneg _) hL
      nlinarith
    refine h4.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have he4 : Real.exp (-2) ≤ 1 / 4 := by
    have h3 : (4 : ℝ) ≤ Real.exp 2 := by
      have h4 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [h4]; nlinarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hA2 : Real.exp (Cl * Λ - X) ≤ 1 / 4 * u ^ (-D) := by
    calc Real.exp (Cl * Λ - X) ≤ Real.exp (-2 + -(|D| * Λ)) := by
          refine Real.exp_le_exp.2 ?_
          have h5 : 0 ≤ Cl * Λ := mul_nonneg hCl hL
          have h6 : 0 ≤ |D| * Λ := mul_nonneg (abs_nonneg _) hL
          nlinarith
      _ = Real.exp (-2) * Real.exp (-(|D| * Λ)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul he4 hD (Real.exp_pos _).le (by norm_num)
  -- the second sum
  have hN : ∑ _i : ι, (1 : ℝ) ≤ CL * w * Real.exp (Cl * (CL * w) * Λ) := by
    refine (edgeLists_fibers kk K hkK (fun k => Real.exp (Cl * k * Λ))
      (fun _ => 1) (fun k => zero_le_one) hcard).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (Cl * (CL * w) * Λ)) fun k hk' => ?_).trans ?_
    · rw [mul_one]
      refine Real.exp_le_exp.2 ?_
      have h3 : ((k + 1 : ℕ) : ℝ) ≤ CL * w :=
        le_trans (Nat.cast_le.2 (Finset.mem_range.1 hk')) hKw
      gcongr
    · rw [Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hKw (Real.exp_pos _).le
  have hB : ∑ _i : ι, Real.exp (-(c * (u / Y) * 𝔟 ^ (-(4 * alExp)))) ≤ 1 / 2 * u ^ (-D) := by
    have h3 : ∑ _i : ι, Real.exp (-(c * (u / Y) * 𝔟 ^ (-(4 * alExp)))) =
        (∑ _i : ι, (1 : ℝ)) * Real.exp (-(c * (u / Y) * 𝔟 ^ (-(4 * alExp)))) := by
      rw [Finset.sum_mul]; simp only [one_mul]
    have h4 : c / C₀ * (Q * w) ≤ c * (u / Y) * 𝔟 ^ (-(4 * alExp)) := by
      rw [← hQw]
      have h5 : c * (u / Y) * 𝔟 ^ (-(4 * alExp)) = c / Y * (u * 𝔟 ^ (-(4 * alExp))) := by ring
      rw [h5]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le hY hYC)
        (mul_nonneg hu0.le (Real.rpow_nonneg h𝔟.le _))
    have h5 : (Cl * CL + |D|) * Λ + (CL + 1) ≤ c / C₀ * Q := by
      have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c / C₀)
      refine le_trans (le_of_eq ?_) h6
      field_simp
    have h6 : CL * w ≤ Real.exp (CL * w) := by linarith [Real.add_one_le_exp (CL * w)]
    rw [h3]
    calc _ ≤ CL * w * Real.exp (Cl * (CL * w) * Λ) * Real.exp (-(c / C₀ * (Q * w))) := by
          gcongr
      _ ≤ Real.exp (CL * w) * Real.exp (Cl * (CL * w) * Λ) * Real.exp (-(c / C₀ * (Q * w))) := by
          gcongr
      _ = Real.exp (CL * w + Cl * (CL * w) * Λ + -(c / C₀ * (Q * w))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-1 + -(|D| * Λ)) := by
          refine Real.exp_le_exp.2 ?_
          have h7 := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ w)
          have h8 : 0 ≤ (|D| * Λ + 1) * (w - 1) :=
            mul_nonneg (by positivity) (by linarith)
          nlinarith
      _ = Real.exp (-1) * Real.exp (-(|D| * Λ)) := Real.exp_add _ _
      _ ≤ _ := by
          refine mul_le_mul ?_ hD (Real.exp_pos _).le (by norm_num)
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  linarith

/-! ### Borel functions of the states and the sources -/

section Meas

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The functional calculus of a Hermitian matrix through its eigenvalues. -/
private theorem edgeLists_cfc_eq {B : Matrix (Fin kk) (Fin kk) ℝ} (hB : B.IsHermitian)
    (g : ℝ → ℝ) : cfc g B = (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) *
      diagonal (fun i => g (hB.eigenvalues i)) *
        star (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) := by
  rw [hB.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- The spectral projection of a real matrix on `(-∞, 1)` is Borel. -/
private theorem edgeLists_meas_below {f : ℝ → ℝ} (h1 : ∀ t < (1 : ℝ), f t = 1)
    (h0 : ∀ t : ℝ, ¬ t < 1 → f t = 0) :
    Measurable fun B : Matrix (Fin kk) (Fin kk) ℝ => cfc f B := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin kk) (Fin kk) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin kk → Fin kk → ℝ))
  refine measurable_of_tendsto_metrizable (f := fun n B => lowProj (1 - 1 / ((n : ℝ) + 1)) B)
    (fun n => (srcOps_measurable 0 0 (1 - 1 / ((n : ℝ) + 1))).2.2) (tendsto_pi_nhds.2 fun B => ?_)
  unfold lowProj
  by_cases hB : B.IsHermitian
  · simp only [edgeLists_cfc_eq hB]
    have hc : Continuous fun D : Fin kk → ℝ =>
        (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) * diagonal D *
          star (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) :=
      (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul continuous_const
    refine (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    by_cases h : hB.eigenvalues i < 1
    · rw [h1 _ h]
      refine tendsto_const_nhds.congr' ?_
      have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [h2.eventually (gt_mem_nhds (sub_pos.2 h))] with n hn
      exact (ite_eq_left (by linarith)).symm
    · rw [h0 _ h]
      refine tendsto_const_nhds.congr fun n => ?_
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (ite_eq_right (by linarith [not_lt.1 h])).symm
  · have h2 : ∀ g : ℝ → ℝ, cfc g B = 0 := fun g => cfc_apply_of_not_predicate B hB
    simp only [h2]
    exact tendsto_const_nhds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A product of measurable real matrices is measurable. -/
private theorem edgeLists_meas_mul {α β γ : Type*} [Fintype β] {A : Ω → Matrix α β ℝ}
    {B : Ω → Matrix β γ ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => A ω * B ω := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ => (hA.eval_matrix).mul hB.eval_matrix

/-- The source quantities of a state with measurable data and a measurable source are
measurable. -/
private theorem edgeLists_meas_src {D : Ω → RespData l} (hm : Measurable fun ω => (D ω).m)
    (hβ : Measurable fun ω => (D ω).β) (hG : Measurable fun ω => (D ω).G)
    (hν : Measurable fun ω => (D ω).ν) {S : Ω → Matrix (Site l) (Fin kk) ℝ} (hS : Measurable S) :
    (Measurable fun ω => listF (D ω) (S ω)) ∧ (Measurable fun ω => listPhi (D ω) (S ω)) ∧
      Measurable fun ω => srcGram (D ω) (S ω) := by
  have hy : ∀ x, Measurable fun ω => (D ω).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hU : ∀ x j, Measurable fun ω => srcU (D ω) (S ω) x j := fun x j => by
    have e : (fun ω => srcU (D ω) (S ω) x j) = fun ω =>
        ((Real.sqrt ((D ω).β * (D ω).y x) : ℝ) : ℂ) *
          ∑ z, (D ω).G x z * ((S ω z j : ℝ) : ℂ) := by
      funext ω
      rw [srcU, Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply]
      simp only [map_apply]
    rw [e]
    refine (Complex.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp (hβ.mul (hy x)))).mul ?_
    exact Finset.measurable_sum _ fun z _ =>
      (hG.eval_matrix).mul (Complex.measurable_ofReal.comp hS.eval_matrix)
  have hw : ∀ x, Measurable fun ω => jumpW (D ω) x := fun x => by
    simp only [jumpW]
    exact hβ.mul ((hy x).pow_const 2)
  have hmass : ∀ x, Measurable fun ω => (D ω).mass x := fun x => by
    simp only [RespData.mass, RespData.h]
    exact (hβ.div hm).mul ((hy x).pow_const 2)
  have hphi : ∀ x, Measurable fun ω => srcPhi (D ω) (S ω) x := fun x => by
    simp only [srcPhi]
    exact (Finset.measurable_sum _ fun j _ => (hU x j).norm.pow_const 2).div (hw x)
  refine ⟨?_, ?_, ?_⟩
  · simp only [listF, srcI]
    exact hm.mul (Finset.measurable_sum _ fun x _ => (hmass x).mul ((hphi x).pow_const 2))
  · refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [listPhi, of_apply]
    exact Finset.measurable_sum _ fun x _ => (hphi x).mul
      (Complex.measurable_re.comp ((continuous_star.measurable.comp (hU x i)).mul (hU x j)))
  · have hT : Measurable fun ω => (S ω)ᵀ :=
      Measurable.of_eval_matrix _ fun x z => hS.eval_matrix
    have hI : Measurable fun ω => (D ω).G.map Complex.im :=
      Measurable.of_eval_matrix _ fun x z => Complex.measurable_im.comp hG.eval_matrix
    exact edgeLists_meas_mul (edgeLists_meas_mul hT hI) hS

/-- The two cuts at a state with measurable data are measurable. -/
private theorem edgeLists_meas_del {D : Ω → RespData l} (hm : Measurable fun ω => (D ω).m)
    (hβ : Measurable fun ω => (D ω).β) (hG : Measurable fun ω => (D ω).G)
    (hν : Measurable fun ω => (D ω).ν) {S : Ω → Matrix (Site l) (Fin kk) ℝ} (hS : Measurable S)
    (δ : ℝ) {P : Ω → Matrix (Fin kk) (Fin kk) ℝ} (hP : Measurable P) :
    Measurable fun ω => listDel δ (D ω) (S ω) (P ω) := by
  have hP1 : Measurable fun ω =>
      srcDel (1 - δ) (1 + δ) (srcGram (D ω) (S ω * P ω)) (P ω) :=
    (srcOps_measurable (1 - δ) (1 + δ) 0).1.comp
      ((edgeLists_meas_src hm hβ hG hν (edgeLists_meas_mul hS hP)).2.2.prodMk hP)
  unfold listDel
  exact edgeLists_meas_mul hP1
    ((edgeLists_meas_below (fun _ ht => ite_eq_left ht) (fun _ ht => ite_eq_right ht)).comp
      (edgeLists_meas_src hm hβ hG hν (edgeLists_meas_mul hS hP1)).2.1)

/-- Measurability of the Gram. -/
private theorem edgeLists_gram_meas {D : Ω → RespData l} {S : Ω → Matrix (Site l) (Fin kk) ℝ}
    (hG : Measurable fun ω => (D ω).G) (hS : Measurable S) :
    Measurable fun ω => srcGram (D ω) (S ω) := by
  have hT : Measurable fun ω => (S ω)ᵀ := Measurable.of_eval_matrix _ fun x z => hS.eval_matrix
  have hI : Measurable fun ω => (D ω).G.map Complex.im :=
    Measurable.of_eval_matrix _ fun x z => Complex.measurable_im.comp hG.eval_matrix
  exact edgeLists_meas_mul (edgeLists_meas_mul hT hI) hS

omit [NeZero l] in
/-- The functional calculus of a continuous function on real matrices is Borel. -/
private theorem edgeLists_cfc_meas {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℝ → ℝ}
    (hf : Continuous f) : Measurable fun V : Matrix ι ι ℝ => cfc f V := by
  obtain ⟨p, hp⟩ := tsEventMeas_poly_approx hf
  have hH : MeasurableSet {V : Matrix ι ι ℝ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → ι → ℝ))
  refine measurable_of_tendsto_metrizable (f := fun k V => cfc (fun t => (p k).eval t) V)
    (fun k => ?_) (tendsto_pi_nhds.2 fun V => ?_)
  · have h : (fun V : Matrix ι ι ℝ => cfc (fun t => (p k).eval t) V) =
        fun V => if V.IsHermitian then Polynomial.aeval V (p k) else 0 := by
      funext V
      split_ifs with hV
      · exact cfc_polynomial (p k) V hV
      · exact cfc_apply_of_not_predicate V hV
    rw [h]
    exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const
  · by_cases hV : V.IsHermitian
    · have e : ∀ g : ℝ → ℝ, cfc g V = (hV.eigenvectorUnitary : Matrix ι ι ℝ) *
          diagonal (fun i => g (hV.eigenvalues i)) * star (hV.eigenvectorUnitary : Matrix ι ι ℝ) :=
        fun g => by
          rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
          rfl
      simp only [e]
      have hc : Continuous fun D : ι → ℝ =>
          (hV.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal D * star (hV.eigenvectorUnitary :
            Matrix ι ι ℝ) :=
        (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul
          continuous_const
      exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hp _)
    · have h0 : ∀ g : ℝ → ℝ, cfc g V = 0 := fun g => cfc_apply_of_not_predicate V hV
      simp only [h0]
      exact tendsto_const_nhds

variable {D : Ω → RespData l} {m₀ β₀ : ℝ} {q : Ω → Src l kk}

/-- The restrictions `absCut` and `srcCut` are Borel functions of the state and the source. -/
private theorem edgeLists_cut_meas (τ : ℝ) (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) :
    (Measurable fun ω => absCut τ (D ω) (q ω)) ∧ Measurable fun ω => srcCut τ (D ω) (q ω) := by
  have hy := tsEvent_y hD
  have hC : Measurable fun ω => (D ω).C := Measurable.of_eval_matrix _ (tsEvent_C hD)
  have hL : Measurable fun ω => realL (D ω) := Measurable.of_eval_matrix _ fun x z => by
    simp only [realL, of_apply]
    exact Complex.measurable_re.comp (tsEvent_inv_meas hC).eval_matrix
  have hpw : ∀ p : ℝ, Measurable fun ω => dpow p (realL (D ω)) := fun p => by
    refine (edgeLists_cfc_meas ?_).comp hL
    exact Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)
  have hR : Measurable fun ω => (diagonal (jumpRinv (D ω)) * (q ω).1 :
      Matrix (Site l) (Fin kk) ℝ) := Measurable.of_eval_matrix _ fun x z => by
    simp only [diagonal_mul, jumpRinv, hD.β]
    exact (((hy x).const_mul β₀).sqrt.inv).mul hq.fst.eval_matrix
  have hRT : Measurable fun ω => (diagonal (jumpRinv (D ω)) * (q ω).1 :
      Matrix (Site l) (Fin kk) ℝ)ᵀ := Measurable.of_eval_matrix _ fun x z => hR.eval_matrix
  exact ⟨edgeLists_meas_mul hq.snd ((srcOps_measurable (kk := kk) 0 0 τ).2.2.comp
      (edgeLists_meas_mul (edgeLists_meas_mul hRT (hpw 1)) hR)),
    edgeLists_meas_mul hq.snd ((srcOps_measurable (kk := kk) 0 0 τ).2.2.comp
      (edgeLists_meas_mul (edgeLists_meas_mul hRT (hpw 1.02)) hR))⟩

/-- The source after a join is a Borel function of the two states and the source before it. -/
private theorem edgeLists_join_meas (τ : ℝ) {D' : Ω → RespData l} (hD : TsEvent_DatOK D m₀ β₀)
    (hG' : Measurable fun ω => (D' ω).G) (hq : Measurable q) :
    Measurable fun ω => srcJoin τ (D ω) (D' ω) (q ω) := by
  have hP := (edgeLists_cut_meas τ hD hq).2
  have hSP := edgeLists_meas_mul hq.fst hP
  exact (edgeLists_meas_mul hSP ((srcOps_measurable (kk := kk) 0 0 0).2.1.comp
    ((edgeLists_gram_meas hG' hSP).prodMk hP))).prodMk hP

omit [NeZero l] in
/-- An inequality between functions continuous in the direction holds for all directions on a
measurable set of histories. -/
private theorem edgeLists_forall_meas {A B : Ω → (Fin kk → ℝ) → ℝ} (hA : ∀ ω, Continuous (A ω))
    (hB : ∀ ω, Continuous (B ω)) (hA' : ∀ v, Measurable fun ω => A ω v)
    (hB' : ∀ v, Measurable fun ω => B ω v) : MeasurableSet {ω | ∀ v, A ω v ≤ B ω v} := by
  obtain ⟨R, hRc, hRd⟩ := TopologicalSpace.exists_countable_dense (Fin kk → ℝ)
  have e : {ω | ∀ v, A ω v ≤ B ω v} = ⋂ v ∈ R, {ω | A ω v ≤ B ω v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h v _ => h v, fun h v => ?_⟩
    have h1 : closure R ⊆ {v | A ω v ≤ B ω v} :=
      closure_minimal h (isClosed_le (hA ω) (hB ω))
    exact h1 (hRd v)
  rw [e]
  exact MeasurableSet.biInter hRc fun v _ => measurableSet_le (hA' v) (hB' v)

/-- A coordinate of `RGSv` is measurable in the history. -/
private theorem edgeLists_vec_meas (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) (v : Fin kk → ℝ)
    (x : Site l) :
    Measurable fun ω => ((Return.Rmat (D ω) * (D ω).G) *ᵥ Return.colVec (q ω).1 v) x := by
  have hy := tsEvent_y hD
  simp only [mulVec, dotProduct, Return.Rmat, diagonal_mul, Return.colVec, hD.β]
  refine Finset.measurable_sum _ fun a _ => Measurable.mul (Measurable.mul ?_ hD.G.eval_matrix) ?_
  · exact Complex.measurable_ofReal.comp (((hy x).const_mul β₀).sqrt)
  · exact Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ fun j _ => (hq.fst.eval_matrix).mul_const _)

/-- A coordinate of `RGSv` is continuous in the direction. -/
private theorem edgeLists_vec_cont (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (x : Site l) :
    Continuous fun v : Fin kk → ℝ => ((Return.Rmat d * d.G) *ᵥ Return.colVec S v) x := by
  simp only [mulVec, dotProduct, Return.colVec]
  fun_prop

omit [NeZero l] in
/-- The square norm of the projection of a direction is measurable in the history. -/
private theorem edgeLists_proj_meas {P : Ω → Matrix (Fin kk) (Fin kk) ℝ} (hP : Measurable P)
    (v : Fin kk → ℝ) : Measurable fun ω => ∑ j, (P ω *ᵥ v) j ^ 2 := by
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    (Finset.measurable_sum _ fun i _ => (hP.eval_matrix).mul_const _).pow_const 2

omit [NeZero l] in
/-- The square norm of the image of a direction is continuous. -/
private theorem edgeLists_proj_cont {ι : Type*} [Fintype ι] (P : Matrix ι (Fin kk) ℝ) :
    Continuous fun v : Fin kk → ℝ => ∑ j, (P *ᵥ v) j ^ 2 := by
  simp only [mulVec, dotProduct]
  fun_prop

/-- The uniform fourth bound is an event of the past. -/
private theorem edgeLists_fourth_meas (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) (f : ℝ) :
    MeasurableSet {ω | DirFourth (D ω) f (q ω)} := by
  refine edgeLists_forall_meas (A := fun ω v => Return.Fq (D ω) (Return.colVec (q ω).1 v))
    (B := fun ω v => f * (∑ j, ((q ω).2 *ᵥ v) j ^ 2) ^ 2) (fun ω => ?_) (fun ω => ?_)
    (fun v => ?_) fun v => ?_
  · unfold Return.Fq Return.fourthC
    exact _root_.continuous_finsetSum _ fun x _ =>
      ((edgeLists_vec_cont (D ω) (q ω).1 x).norm.pow 4).div_const _
  · exact ((edgeLists_proj_cont (q ω).2).pow 2).const_mul f
  · unfold Return.Fq Return.fourthC
    exact Finset.measurable_sum _ fun x _ =>
      ((edgeLists_vec_meas hD hq v x).norm.pow_const 4).div (tsEvent_mass hD x)
  · exact ((edgeLists_proj_meas hq.snd v).pow_const 2).const_mul f

/-- The Gram bound of (20.4) [eq:L5] is an event of the past. -/
private theorem edgeLists_dev_meas (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) (t : ℝ) :
    MeasurableSet {ω | ∀ v : Fin kk → ℝ, |Return.Rq (D ω) (Return.colVec (q ω).1 v) -
      ∑ j, ((q ω).2 *ᵥ v) j ^ 2| ≤ t * ∑ j, ((q ω).2 *ᵥ v) j ^ 2} := by
  refine edgeLists_forall_meas (A := fun ω v => |Return.Rq (D ω) (Return.colVec (q ω).1 v) -
    ∑ j, ((q ω).2 *ᵥ v) j ^ 2|) (B := fun ω v => t * ∑ j, ((q ω).2 *ᵥ v) j ^ 2)
    (fun ω => ?_) (fun ω => ?_) (fun v => ?_) fun v => ?_
  · unfold Return.Rq Return.l2sq
    exact ((_root_.continuous_finsetSum _ fun x _ =>
      (edgeLists_vec_cont (D ω) (q ω).1 x).norm.pow 2).sub
      (edgeLists_proj_cont (q ω).2)).abs
  · exact (edgeLists_proj_cont (q ω).2).const_mul t
  · unfold Return.Rq Return.l2sq
    exact continuous_abs.measurable.comp ((Finset.measurable_sum _ fun x _ =>
      (edgeLists_vec_meas hD hq v x).norm.pow_const 2).sub (edgeLists_proj_meas hq.snd v))
  · exact (edgeLists_proj_meas hq.snd v).const_mul t

/-- The conditions on the source at the start of a stage. -/
def edgeLists_ok (u f : ℝ) (d : RespData l) (q : Src l kk) : Prop :=
  IsOrthProj q.2 ∧ q.1 * q.2 = q.1 ∧ srcGram d q.1 = q.2 ∧ DirFourth d f q ∧
    ∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ u * ∑ i, v i ^ 2

omit [NeZero l] in
/-- Equality of two measurable real matrices is an event. -/
private theorem edgeLists_eq_meas {α β : Type*} [Countable α] [Countable β] {A B : Ω → Matrix α β ℝ}
    (hA : Measurable A) (hB : Measurable B) : MeasurableSet {ω | A ω = B ω} := by
  have e : {ω | A ω = B ω} = ⋂ x, ⋂ z, {ω | A ω x z = B ω x z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h x z => by rw [h], fun h => Matrix.ext h⟩
  rw [e]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun z =>
    measurableSet_eq_fun hA.eval_matrix hB.eval_matrix

/-- The conditions at the start of a stage are an event of the past. -/
private theorem edgeLists_ok_meas (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) (u f : ℝ) :
    MeasurableSet {ω | edgeLists_ok u f (D ω) (q ω)} := by
  have hT : Measurable fun ω => ((q ω).2)ᵀ :=
    Measurable.of_eval_matrix _ fun x z => hq.snd.eval_matrix
  have hN : MeasurableSet {ω | ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤
      u * ∑ i, v i ^ 2} := by
    refine edgeLists_forall_meas (A := fun ω v => ∑ x, ((q ω).1 *ᵥ v) x ^ 2)
      (B := fun _ v => u * ∑ i, v i ^ 2) (fun ω => edgeLists_proj_cont (q ω).1)
      (fun ω => by fun_prop) (fun v => ?_) fun v => measurable_const
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun i _ => (hq.fst.eval_matrix).mul_const _).pow_const 2
  have e : {ω | edgeLists_ok u f (D ω) (q ω)} =
      ({ω | ((q ω).2)ᵀ = (q ω).2} ∩ {ω | (q ω).2 * (q ω).2 = (q ω).2}) ∩
      ({ω | (q ω).1 * (q ω).2 = (q ω).1} ∩ ({ω | srcGram (D ω) (q ω).1 = (q ω).2} ∩
        ({ω | DirFourth (D ω) f (q ω)} ∩
          {ω | ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ u * ∑ i, v i ^ 2}))) := rfl
  rw [e]
  exact ((edgeLists_eq_meas hT hq.snd).inter
    (edgeLists_eq_meas (edgeLists_meas_mul hq.snd hq.snd) hq.snd)).inter
    ((edgeLists_eq_meas (edgeLists_meas_mul hq.fst hq.snd) hq.fst).inter
      ((edgeLists_eq_meas (edgeLists_gram_meas hD.G hq.fst) hq.snd).inter
        ((edgeLists_fourth_meas hD hq f).inter hN)))

/-- The bounds of (20.4) [eq:L5] are an event of the past at the end of the stage. -/
private theorem edgeLists_test_meas {ds : Ω → ℕ → RespData l} {r : ℕ}
    (hD : ∀ i ≤ r, ∃ m₀ β₀ : ℝ, TsEvent_DatOK (fun ω => ds ω i) m₀ β₀) (hq : Measurable q)
    (𝔟 Cdir f : ℝ) (t : ℕ → ℝ) : MeasurableSet {ω | dirTest 𝔟 Cdir f (ds ω) t (q ω) r} := by
  have e : {ω | dirTest 𝔟 Cdir f (ds ω) t (q ω) r} = ⋂ i, ⋂ (_ : i ≤ r),
      ({ω | ∀ v : Fin kk → ℝ, |Return.Rq (ds ω i) (Return.colVec (q ω).1 v) -
        ∑ j, ((q ω).2 *ᵥ v) j ^ 2| ≤ 3 * 𝔟 ^ (-alExp) * ∑ j, ((q ω).2 *ᵥ v) j ^ 2} ∩
      {ω | DirFourth (ds ω i) (Real.exp (-(t i / 2)) * f + Cdir) (q ω)}) := by
    ext ω
    simp only [dirTest, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  obtain ⟨m₀, β₀, h⟩ := hD i hi
  exact (edgeLists_dev_meas h hq _).inter (edgeLists_fourth_meas h hq _)

end Meas

/-! ### The states of the process -/

section States

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The last join at or before a node before `k_{J+1}` is at most `J`. -/
private theorem edgeLists_lastJoin_le {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ}
    (hi : i < k (J + 1)) : lastJoin k i ≤ J := by
  unfold lastJoin
  by_contra h
  have h1 : 0 < Nat.findGreatest (fun j => k j ≤ i) i := by omega
  have h2 := Nat.findGreatest_of_ne_zero (P := fun j => k j ≤ i) rfl h1.ne'
  have h3 := hk.monotone (show J + 1 ≤ Nat.findGreatest (fun j => k j ≤ i) i by omega)
  omega

variable (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base before join `j` reads the corrections at the joins `< j`. -/
private theorem edgeLists_base_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω j = stageBaseE m.im ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => h j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after join `j` reads the corrections at the joins `≤ j`. -/
private theorem edgeLists_post_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω)
    (ν : Option (Site l → ℂ)) :
    stagePostE E u γ 𝔟 m g ℰ k ω j ν = stagePostE E u γ 𝔟 m g ℰ' k ω j ν := by
  have hP : stagePreOfE E u γ m g ℰ k ω j ν = stagePreOfE E u γ m g ℰ' k ω j ν := by
    simp only [stagePreOfE, edgeLists_base_congr m fun j' hj' => h j' hj'.le]
  unfold stagePostE
  rw [hP, h j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at the joins `< j`. -/
private theorem edgeLists_preRoot_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} : ∀ j, (∀ j' < j, ℰ j' ω = ℰ' j' ω) →
      stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j = stagePreRootE E u γ 𝔟 ρ m g ℰ' k ω j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [stagePreRootE]
    rw [edgeLists_base_congr m h, edgeLists_preRoot_congr k j fun j' hj' => h j' (by omega),
      edgeLists_post_congr E u γ 𝔟 m g k fun j' hj' => h j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state before join `j` reads the corrections at the joins `< j`. -/
private theorem edgeLists_preE_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreE E u γ 𝔟 ρ m g ℰ k ω j = stagePreE E u γ 𝔟 ρ m g ℰ' k ω j := by
  simp only [stagePreE, stagePreOfE, edgeLists_base_congr m h,
    edgeLists_preRoot_congr E u γ 𝔟 ρ m g k j h]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at a node before `k_{J+1}` reads the corrections at the joins `≤ J`. -/
private theorem edgeLists_dataE_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {k : ℕ → ℕ} (hk : StrictMono k) {ω : GridSpace (Site l) n Ωs} {J i : ℕ}
    (hi : i < k (J + 1)) (h : ∀ j' ≤ J, ℰ j' ω = ℰ' j' ω) :
    stageDataE E u γ 𝔟 ρ m g ℰ k ω i = stageDataE E u γ 𝔟 ρ m g ℰ' k ω i := by
  by_cases h0 : i < k 0
  · simp only [stageDataE, h0, ↓reduceIte]
  · have hle := edgeLists_lastJoin_le hk hi
    have hR : stageRootE E u γ 𝔟 ρ m g ℰ k ω i = stageRootE E u γ 𝔟 ρ m g ℰ' k ω i := by
      simp only [stageRootE, h0, ↓reduceIte]
      rw [edgeLists_base_congr m fun j' hj' => h j' (by omega),
        edgeLists_preRoot_congr E u γ 𝔟 ρ m g k _ fun j' hj' => h j' (by omega),
        edgeLists_post_congr E u γ 𝔟 m g k fun j' hj' => h j' (by omega)]
    simp only [stageDataE, h0, ↓reduceIte, hR]
    rw [edgeLists_base_congr m fun j' hj' => h j' (by omega)]

variable (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (j : ℕ)

/-- The state `i` of a stage, up to the incoming state of the next join, is the state of the run
of the stage at the node `k_j + i`. -/
private theorem edgeLists_edge_run (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hi : i ≤ k (j + 1) - k j) :
    edgeDs E u γ 𝔟 ρ m g ℰ k ω j i = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) := by
  have h1 : k j ≤ k (j + 1) := (hk (Nat.lt_succ_self j)).le
  rw [edgeDs]
  split_ifs with h
  · rw [stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω j (k j + i) (Nat.le_add_right _ _)
      (by omega)]
  · have e : k j + i = k (j + 1) := by omega
    rw [e, stageRunDataE_eq_pre]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The run of a stage depends on the join nodes only up to its own join. -/
private theorem edgeLists_run_nodes {k' : ℕ → ℕ} (hkk : ∀ j' ≤ j, k' j' = k j')
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageRunE E u γ 𝔟 ρ m g ℰ k' ω j i = stageRunE E u γ 𝔟 ρ m g ℰ k ω j i := by
  have hof : ∀ j' ≤ j, ∀ ν, stagePreOfE E u γ m g ℰ k' ω j' ν =
      stagePreOfE E u γ m g ℰ k ω j' ν := fun j' h ν => by
    simp only [stagePreOfE]
    rw [hkk j' h]
  have hpost : ∀ j' ≤ j, ∀ ν, stagePostE E u γ 𝔟 m g ℰ k' ω j' ν =
      stagePostE E u γ 𝔟 m g ℰ k ω j' ν := fun j' h ν => by
    unfold stagePostE
    rw [hof j' h ν]
  have hpre : ∀ j' ≤ j, stagePreRootE E u γ 𝔟 ρ m g ℰ k' ω j' =
      stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j' := by
    intro j'
    induction j' with
    | zero =>
      intro h
      simp only [stagePreRootE]
      rw [hkk 0 h]
    | succ j' ih =>
      intro h
      have h' : j' ≤ j := by omega
      simp only [stagePreRootE]
      rw [hpost j' h', ih h', hkk j' h', hkk (j' + 1) h]
  simp only [stageRunE]
  rw [hpost j le_rfl, hpre j le_rfl, hkk j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of the run of a stage depend on the join nodes only up to its own join. -/
private theorem edgeLists_run_data_nodes {k' : ℕ → ℕ} (hkk : ∀ j' ≤ j, k' j' = k j')
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageRunDataE E u γ 𝔟 ρ m g ℰ k' ω j i = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i := by
  unfold stageRunDataE
  rw [edgeLists_run_nodes E u γ 𝔟 ρ m g ℰ k j hkk ω i]

/-- The root and the fields `G`, `ν` of the state of a stage at a node are measurable for the past
at that node. -/
private theorem edgeLists_meas (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) {i : ℕ} (hi : i ≤ k (j + 1) - k j) :
    Measurable[gridPast (k j + i)]
        (fun ω => (stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)).isSome) ∧
      Measurable[gridPast (k j + i)]
        (fun ω => (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)).G) ∧
      Measurable[gridPast (k j + i)]
        (fun ω => (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)).ν) := by
  obtain ⟨k', hk'def⟩ : ∃ k' : ℕ → ℕ, k' = fun j' => if j' ≤ j then k j' else k j' + 1 :=
    ⟨_, rfl⟩
  have hkk : ∀ j' ≤ j, k' j' = k j' := fun j' h => by simp only [hk'def, ite_eq_left h]
  have hge : ∀ j', k j' ≤ k' j' := fun j' => by
    simp only [hk'def]
    split_ifs <;> omega
  have hk' : StrictMono k' := fun a b hab => by
    have h := hk hab
    simp only [hk'def]
    split_ifs <;> omega
  have hnext : k' (j + 1) = k (j + 1) + 1 := by
    simp only [hk'def, ite_eq_right (Nat.not_succ_le_self j)]
  have hΦ : ∀ j' i', Measurable[gridPast (k' j')] fun ω : GridSpace (Site l) n Ωs =>
      (oneCell ℰ).Φ j' ω i' := fun j' _ =>
    (hm j').mono (gridPast_mono (hge j')) le_rfl
  have hV : ∀ j' i', Measurable[gridPast (k' j')] fun ω : GridSpace (Site l) n Ωs =>
      (oneCell ℰ).V j' ω i' := fun _ _ => measurable_const
  obtain ⟨h1, h2, h3⟩ := stageData_measurable E u γ 𝔟 ρ m g (oneCell ℰ) k' hk'.monotone hΦ hV
    (k j + i)
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hl : k' j ≤ k j + i := by rw [hkk j le_rfl]; exact Nat.le_add_right _ _
  have hjk : k j < k (j + 1) := hk (Nat.lt_succ_self j)
  have hu : k j + i < k' (j + 1) := by rw [hnext]; omega
  have hdata : ∀ ω, stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) =
      stageData E u γ 𝔟 ρ m g (oneCell ℰ) k' ω (k j + i) := fun ω => by
    rw [← edgeLists_run_data_nodes E u γ 𝔟 ρ m g ℰ k j hkk ω,
      stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k' hk' ω j (k j + i) hl hu,
      stageDataE_oneCell E u γ 𝔟 ρ m g ℰ k' hs]
  have hrun : ∀ ω, stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) =
      stageRoot E u γ 𝔟 ρ m g (oneCell ℰ) k' ω (k j + i) := fun ω => by
    rw [← edgeLists_run_nodes E u γ 𝔟 ρ m g ℰ k j hkk ω,
      stageRunE_eq_root E u γ 𝔟 ρ m g ℰ k' hk' ω j (k j + i) hl hu, stageRoot_eq_E, hE]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hrun]
    exact h1
  · simp only [hdata]
    exact h2
  · simp only [hdata]
    exact h3

/-- The first state of a stage is the state after its join. -/
private theorem edgeLists_ds_zero (hk : StrictMono k)
    (ω : GridSpace (Site l) n Ωs) :
    edgeDs E u γ 𝔟 ρ m g ℰ k ω j 0 = stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j) := by
  have h : 0 < k (j + 1) - k j := by
    have := hk (Nat.lt_add_one j)
    omega
  simp only [edgeDs, h, ↓reduceIte, Nat.add_zero]

/-- The last state of a stage is the incoming state of the next join. -/
private theorem edgeLists_ds_end (ω : GridSpace (Site l) n Ωs) :
    edgeDs E u γ 𝔟 ρ m g ℰ k ω j (k (j + 1) - k j) = stagePreE E u γ 𝔟 ρ m g ℰ k ω (j + 1) := by
  simp only [edgeDs, lt_irrefl, ↓reduceIte]

/-- The states of a stage read the corrections at the joins up to its own. -/
private theorem edgeLists_ds_congr (hk : StrictMono k)
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    edgeDs E u γ 𝔟 ρ m g ℰ k ω j = edgeDs E u γ 𝔟 ρ m g ℰ' k ω j := by
  funext i
  unfold edgeDs
  split_ifs with hi
  · exact edgeLists_dataE_congr E u γ 𝔟 ρ m g hk (by omega) h
  · exact edgeLists_preE_congr E u γ 𝔟 ρ m g k fun j' hj' => h j' (by omega)

/-- The states of a stage are Borel for the past at their nodes. -/
private theorem edgeLists_ds_ok (hk : StrictMono k) (hE : CorrAdapted k ℰ) {i : ℕ}
    (hi : i ≤ k (j + 1) - k j) : ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast (k j + i))
      (fun ω => edgeDs E u γ 𝔟 ρ m g ℰ k ω j i) m₀ β₀ := by
  obtain ⟨-, h2, h3⟩ := edgeLists_meas E u γ 𝔟 ρ m g ℰ k j hk hE.1 hE.2 hi
  simp only [edgeLists_edge_run E u γ 𝔟 ρ m g ℰ k j hk _ i hi]
  exact ⟨u / m.im, m.im ^ 2 * remVar γ (gridTime g (k j + i)),
    @TsEvent_DatOK.mk l _ _ (gridPast (k j + i)) _ _ _
      (fun ω => by simp only [stageRunDataE, baseData])
      (fun ω => by simp only [stageRunDataE, baseData]) h2 h3⟩

/-- The states of the clean run are Borel for the past at their nodes. -/
private theorem edgeLists_clean_ok (i : ℕ) :
    ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast i)
      (fun ω : GridSpace (Site l) n Ωs => edgeDk E u γ ρ m g ω i) m₀ β₀ := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  have hν : Measurable fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω i).getD 0 :=
    (rootPath_measurable E γ ρ m g i).2
  have hZ : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g γ i ω :=
    PathWarm.tsEvent_gridX_measurable g γ le_rfl
  have hP : Measurable fun ω : GridSpace (Site l) n Ωs =>
      fieldPencil (respHam (gridX g γ i ω)) E (remVar γ (gridTime g i))
        ((rootPath E γ ρ m g ω i).getD 0) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply, smul_eq_mul]
    refine ((measurable_const.add ?_).sub measurable_const).sub (measurable_const.mul ?_)
    · by_cases hab : a = b
      · simp only [hab, ite_true]
        exact Complex.measurable_ofReal.comp ((measurable_pi_apply b).comp hZ)
      · simp only [hab, ite_false]
        exact measurable_const
    · by_cases hab : a = b
      · simp only [hab, ite_true]
        exact (measurable_pi_apply b).comp hν
      · simp only [hab, ite_false]
        exact measurable_const
  refine ⟨u / m.im, m.im ^ 2 * remVar γ (gridTime g i), fun ω => ?_, fun ω => ?_, ?_, ?_⟩
  · simp only [edgeDk, clData]
  · simp only [edgeDk, clData]
  · refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [edgeDk, clData, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.mul (PathWarm.tsEvent_inv_meas hP).eval_matrix
  · simp only [edgeDk, clData]
    exact measurable_pi_iff.mpr fun x => ((measurable_pi_apply x).comp hν).div_const _

/-- States that are Borel for a past are Borel for every later one. -/
private theorem edgeLists_ok_mono {D : GridSpace (Site l) n Ωs → RespData l} {a b : ℕ}
    (hab : a ≤ b) (hD : ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast a) D m₀ β₀) :
    ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast b) D m₀ β₀ := by
  obtain ⟨m₀, β₀, h1, h2, h3, h4⟩ := hD
  exact ⟨m₀, β₀, @TsEvent_DatOK.mk l _ _ (gridPast b) _ _ _ h1 h2
    (h3.mono (gridPast_mono hab) le_rfl) (h4.mono (gridPast_mono hab) le_rfl)⟩

end States

/-! ### The sources of one list and its tests -/

section Run

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The source after the cuts of (19.2) [eq:G11] at the states `0, …, r`. -/
def edgeLists_restr (u : ℝ) (ds : ℕ → RespData l) (q : Src l kk) (r : ℕ) : Src l kk :=
  (q.1 * listRun (Real.log u ^ (-4 : ℤ)) ds q.1 q.2 r,
    listRun (Real.log u ^ (-4 : ℤ)) ds q.1 q.2 r)

/-- The source after the passage to the uniform sphere (§20.2 [sub:closure-4]). -/
def edgeLists_abs (u : ℝ) (d : RespData l) (q : Src l kk) : Src l kk :=
  (q.1 * absCut (Real.log u ^ 4) d q, absCut (Real.log u ^ 4) d q)

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The source of one list after the join `j` (§19 [sec:primary], §20.2 [sub:closure-4]): the cuts
of (19.2) [eq:G11] along the stages before the join `i_*`, the restriction and normalization at
every join, and the passage to the uniform sphere at the join `i_*`. -/
def edgeLists_src (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) (js : ℕ) (q₀ : Src l kk)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ → Src l kk
  | 0 => srcJoin (𝔟 ^ (bsExp / 2)) (stagePreE E u γ 𝔟 ρ m g ℰ k ω 0)
      (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k 0))
      (edgeLists_restr u (fun i => edgeDk E u γ ρ m g ω i) q₀ (k 0))
  | j + 1 =>
    let q := edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ ω j
    let q' := srcJoin (𝔟 ^ (bsExp / 2)) (stagePreE E u γ 𝔟 ρ m g ℰ k ω (j + 1))
      (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k (j + 1)))
      (if j < js then edgeLists_restr u (edgeDs E u γ 𝔟 ρ m g ℰ k ω j) q (k (j + 1) - k j) else q)
    if j + 1 = js then edgeLists_abs u (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k (j + 1))) q' else q'

/-- The test of one list on the stage `j`: `listTest` before the join `i_*`, the bounds of (20.4)
[eq:L5] from it on, and no condition after the last stage. -/
def edgeLists_test (E u γ 𝔟 ρ Cs Cdir : ℝ) (f : ℕ → ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (js N : ℕ) (q₀ : Src l kk) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | j < N → (j < js → listTest Cs u 𝔟 (edgeDs E u γ 𝔟 ρ m g ℰ k ω j)
      (edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ ω j) (k (j + 1) - k j)) ∧
    (js ≤ j → dirTest 𝔟 Cdir (f (j - js)) (edgeDs E u γ 𝔟 ρ m g ℰ k ω j)
      (fun i => gridTime g (k j + i) - gridTime g (k j))
      (edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ ω j) (k (j + 1) - k j))}

variable (E u γ 𝔟 ρ Cs Cdir : ℝ) (f : ℕ → ℝ) (m : ℂ) (g : GridNodes n) {k : ℕ → ℕ} (js : ℕ)
  (q₀ : Src l kk)

/-- The source after the join `j` reads the corrections at the joins up to `j`. -/
private theorem edgeLists_src_congr (hk : StrictMono k)
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} (j : ℕ) (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ ω j = edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ' ω j := by
  induction j with
  | zero =>
    have h1 := edgeLists_preE_congr E u γ 𝔟 ρ m g k (j := 0) (fun j' hj' => h j' hj'.le)
    have h2 := edgeLists_dataE_congr E u γ 𝔟 ρ m g hk (hk (Nat.lt_add_one 0)) h
    simp only [edgeLists_src, h1, h2]
  | succ j ih =>
    have h1 := edgeLists_preE_congr E u γ 𝔟 ρ m g k (j := j + 1) (fun j' hj' => h j' hj'.le)
    have h2 := edgeLists_dataE_congr E u γ 𝔟 ρ m g hk (hk (Nat.lt_add_one (j + 1))) h
    have h3 := edgeLists_ds_congr E u γ 𝔟 ρ m g k j hk (fun j' hj' => h j' (by omega))
    simp only [edgeLists_src, h1, h2, h3, ih fun j' hj' => h j' (by omega)]

/-- The test of the stage `j` reads the corrections at the joins up to `j`. -/
private theorem edgeLists_test_causal (hk : StrictMono k) (N : ℕ) :
    TestCausalE (edgeLists_test (Ωs := Ωs) E u γ 𝔟 ρ Cs Cdir f m g k js N q₀) := by
  intro ℰ ℰ' j ω h
  have h1 := edgeLists_src_congr E u γ 𝔟 ρ m g js q₀ hk j h
  have h2 := edgeLists_ds_congr E u γ 𝔟 ρ m g k j hk h
  simp only [edgeLists_test, Set.mem_ofPred_eq, h1, h2]

/-- The cuts along Borel states are Borel. -/
private theorem edgeLists_run_meas {Ω : Type*} [MeasurableSpace Ω] {ds : Ω → ℕ → RespData l}
    {q : Ω → Src l kk} (hq : Measurable q) (r : ℕ)
    (hD : ∀ i ≤ r, ∃ m₀ β₀ : ℝ, TsEvent_DatOK (fun ω => ds ω i) m₀ β₀) :
    Measurable fun ω => edgeLists_restr u (ds ω) (q ω) r := by
  have hrun : ∀ i ≤ r, Measurable fun ω =>
      listRun (Real.log u ^ (-4 : ℤ)) (ds ω) (q ω).1 (q ω).2 i := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨m₀, β₀, h⟩ := hD 0 hi
      simp only [listRun]
      exact edgeLists_meas_del (by simp only [h.m]; exact measurable_const)
        (by simp only [h.β]; exact measurable_const) h.G h.ν hq.fst _ hq.snd
    | succ i ih =>
      intro hi
      obtain ⟨m₀, β₀, h⟩ := hD (i + 1) hi
      simp only [listRun]
      exact edgeLists_meas_del (by simp only [h.m]; exact measurable_const)
        (by simp only [h.β]; exact measurable_const) h.G h.ν hq.fst _ (ih (by omega))
  exact (edgeLists_meas_mul hq.fst (hrun r le_rfl)).prodMk (hrun r le_rfl)

/-- The source after the join `j` is Borel for the past at the join. -/
private theorem edgeLists_src_meas (hk : StrictMono k)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (hE : CorrAdapted k ℰ)
    (j : ℕ) : Measurable[gridPast (k j)] fun ω => edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ ω j := by
  have hpost : ∀ j, ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast (k j))
      (fun ω => stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j)) m₀ β₀ := fun j => by
    have h := edgeLists_ds_ok E u γ 𝔟 ρ m g ℰ k j hk hE (Nat.zero_le _)
    simpa only [edgeLists_ds_zero E u γ 𝔟 ρ m g ℰ k j hk, Nat.add_zero] using h
  induction j with
  | zero =>
    obtain ⟨m₁, β₁, h1⟩ := edgeLists_clean_ok (l := l) (Ωs := Ωs) E u γ ρ m g (k 0)
    obtain ⟨m₂, β₂, h2⟩ := hpost 0
    simp only [← (edgeStart_pre E u γ 𝔟 ρ m g ℰ k _).1] at h1
    have h3 : ∀ i ≤ k 0, ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast (k 0))
        (fun ω : GridSpace (Site l) n Ωs => edgeDk E u γ ρ m g ω i) m₀ β₀ := fun i hi =>
      edgeLists_ok_mono hi (edgeLists_clean_ok (l := l) (Ωs := Ωs) E u γ ρ m g i)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k 0)
    simp only [edgeLists_src]
    have h4 := edgeLists_run_meas u (q := fun _ : GridSpace (Site l) n Ωs => q₀)
      measurable_const (k 0) h3
    exact edgeLists_join_meas _ h1 h2.G h4
  | succ j ih =>
    have hle : k j ≤ k (j + 1) := hk.monotone (Nat.le_succ j)
    have h1 := edgeLists_ok_mono (Nat.add_sub_cancel' hle).le
      (edgeLists_ds_ok E u γ 𝔟 ρ m g ℰ k j hk hE le_rfl)
    simp only [edgeLists_ds_end] at h1
    obtain ⟨m₁, β₁, h1⟩ := h1
    obtain ⟨m₂, β₂, h2⟩ := hpost (j + 1)
    have h3 : ∀ i ≤ k (j + 1) - k j, ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast (k (j + 1)))
        (fun ω : GridSpace (Site l) n Ωs => edgeDs E u γ 𝔟 ρ m g ℰ k ω j i) m₀ β₀ := fun i hi =>
      edgeLists_ok_mono (by omega) (edgeLists_ds_ok E u γ 𝔟 ρ m g ℰ k j hk hE hi)
    replace ih := ih.mono (gridPast_mono hle) le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
    have h4 : Measurable fun ω : GridSpace (Site l) n Ωs =>
        srcJoin (𝔟 ^ (bsExp / 2)) (stagePreE E u γ 𝔟 ρ m g ℰ k ω (j + 1))
          (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k (j + 1)))
          (if j < js then edgeLists_restr u (edgeDs E u γ 𝔟 ρ m g ℰ k ω j)
            (edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ ω j) (k (j + 1) - k j)
          else edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ ω j) := by
      refine edgeLists_join_meas _ h1 h2.G ?_
      split_ifs
      · exact edgeLists_run_meas u ih _ h3
      · exact ih
    by_cases h : j + 1 = js
    · simp only [edgeLists_src, ite_eq_left h]
      have hP := (edgeLists_cut_meas (Real.log u ^ 4) h2 h4).1
      exact (edgeLists_meas_mul h4.fst hP).prodMk hP
    · simp only [edgeLists_src, ite_eq_right h]
      exact h4

/-- The part of (20.4) [eq:L5] of the test of a stage is an event of the past at its end. -/
private theorem edgeLists_dir_meas (hk : StrictMono k)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (hE : CorrAdapted k ℰ)
    (f₁ : ℝ) (j : ℕ) : MeasurableSet[gridPast (k (j + 1))]
      {ω | dirTest 𝔟 Cdir f₁ (edgeDs E u γ 𝔟 ρ m g ℰ k ω j)
        (fun i => gridTime g (k j + i) - gridTime g (k j))
        (edgeLists_src E u γ 𝔟 ρ m g k js q₀ ℰ ω j) (k (j + 1) - k j)} := by
  have hle : k j ≤ k (j + 1) := hk.monotone (Nat.le_succ j)
  have h3 : ∀ i ≤ k (j + 1) - k j, ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast (k (j + 1)))
      (fun ω : GridSpace (Site l) n Ωs => edgeDs E u γ 𝔟 ρ m g ℰ k ω j i) m₀ β₀ := fun i hi =>
    edgeLists_ok_mono (by omega) (edgeLists_ds_ok E u γ 𝔟 ρ m g ℰ k j hk hE hi)
  have h4 := (edgeLists_src_meas E u γ 𝔟 ρ m g js q₀ hk hE j).mono (gridPast_mono hle) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
  exact edgeLists_test_meas h3 h4 _ _ _ _

end Run

/-! ### The source of one list along the joins -/

section Steps

variable {l : ℕ} [NeZero l] {kk : ℕ}

omit [NeZero l] in
/-- The square norm bound of a source is monotone. -/
private theorem edgeLists_listSrc_mono {S₀ : Matrix (Site l) (Fin kk) ℝ} {b b' : ℝ} (h : b ≤ b')
    {q : Src l kk} (hq : ListSrc S₀ b q) : ListSrc S₀ b' q := by
  obtain ⟨h1, B, h2, h3, h4⟩ := hq
  exact ⟨h1, B, h2, h3, fun v => (h4 v).trans
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

/-- An orthogonal projection does not increase the square norm. -/
private theorem edgeLists_contract {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h1 : ∑ j, (P *ᵥ v) j ^ 2 = v ⬝ᵥ (P *ᵥ v) := by
    have h : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
    simpa only [dotProduct, sq] using h
  have h2 : 0 ≤ ∑ j, (v j - (P *ᵥ v) j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 : ∑ j, (v j - (P *ᵥ v) j) ^ 2 =
      (∑ j, v j ^ 2) - 2 * (v ⬝ᵥ (P *ᵥ v)) + ∑ j, (P *ᵥ v) j ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

omit [NeZero l] in
/-- The restriction of a source to a smaller range. -/
private theorem edgeLists_listSrc_restr {S₀ : Matrix (Site l) (Fin kk) ℝ} {b : ℝ} (hb : 0 ≤ b)
    {q : Src l kk} (hq : ListSrc S₀ b q) {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) :
    ListSrc S₀ b (q.1 * P, P) := by
  obtain ⟨-, B, h2, -, h4⟩ := hq
  refine ⟨hP, B * P, by rw [h2, Matrix.mul_assoc], by rw [Matrix.mul_assoc, hP.2], fun v => ?_⟩
  rw [← mulVec_mulVec]
  exact (h4 _).trans (mul_le_mul_of_nonneg_left (edgeLists_contract hP v) hb)

/-- The cuts of (19.2) [eq:G11] along states that are positive solutions: the kept ranges decrease
and the Gram is close to the identity on the last one. -/
private theorem edgeLists_run {ds : ℕ → RespData l} {r : ℕ} (hds : ∀ i ≤ r, SrcRoot (ds i))
    (S : Matrix (Site l) (Fin kk) ℝ) {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) : ∀ i ≤ r, IsOrthProj (listRun δ ds S P i) ∧
      ∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram (ds i) (S * listRun δ ds S P i) - listRun δ ds S P i) *ᵥ v)|
        ≤ δ * ∑ j, (listRun δ ds S P i *ᵥ v) j ^ 2 := by
  intro i
  induction i with
  | zero =>
    intro hi
    obtain ⟨h1, -, h3, -⟩ := listCharge_del (hds 0 hi) S hP hδ hδ1
    exact ⟨h1, h3⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, -, h3, -⟩ := listCharge_del (hds (i + 1) hi) S (ih (by omega)).1 hδ hδ1
    exact ⟨h1, h3⟩

/-- One source of `S₀` through one stage before the join `i_*` and the next join: the cuts of (19.2)
[eq:G11], the restriction and the normalization. -/
private theorem edgeLists_stepA {S₀ : Matrix (Site l) (Fin kk) ℝ} {u 𝔟 C₁ CJ Cs b b₁ : ℝ}
    (hδ : 0 < Real.log u ^ (-4 : ℤ)) (hδ1 : Real.log u ^ (-4 : ℤ) ≤ 1 / 2)
    (hJ : ∀ (d d' : RespData l) (q : Src l kk) (b : ℝ), SrcJoinOK d d' 𝔟 C₁ → 0 ≤ b → b ≤ b₁ →
      ListSrc S₀ b q → (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤
        Real.log u ^ (-4 : ℤ) * ∑ j, (q.2 *ᵥ v) j ^ 2) → listF d q.1 ≤ listCap kk 𝔟 / 8 →
      ListSrc S₀ (b * (1 + CJ * Real.log u ^ (-4 : ℤ))) (srcJoin (𝔟 ^ (bsExp / 2)) d d' q) ∧
        srcGram d' (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).1 = (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).2 ∧
        listF d' (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).1 ≤ listCap kk 𝔟 / 4 ∧
        (q.2.rank : ℝ) - CJ * kk * 𝔟 ^ (-(bsExp / 2)) ≤ (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).2.rank)
    {ds : ℕ → RespData l} {r : ℕ} (hds : ∀ i ≤ r, SrcRoot (ds i)) {d' : RespData l}
    (hOK : SrcJoinOK (ds r) d' 𝔟 C₁) {q : Src l kk} (hb : 0 ≤ b) (hb1 : b ≤ b₁)
    (hq : ListSrc S₀ b q) (hT : listTest Cs u 𝔟 ds q r) :
    let q' := srcJoin (𝔟 ^ (bsExp / 2)) (ds r) d' (edgeLists_restr u ds q r)
    ListSrc S₀ (b * (1 + CJ * Real.log u ^ (-4 : ℤ))) q' ∧ srcGram d' q'.1 = q'.2 ∧
      listF d' q'.1 ≤ listCap kk 𝔟 / 4 ∧
      (q.2.rank : ℝ) - (Cs * Real.log u ^ (-4 : ℤ) + CJ * 𝔟 ^ (-(bsExp / 2))) * kk ≤ q'.2.rank := by
  obtain ⟨hP, hG⟩ := edgeLists_run hds q.1 hq.1 hδ hδ1 r le_rfl
  obtain ⟨-, h2, h3⟩ := hT
  obtain ⟨a1, a2, a3, a4⟩ := hJ (ds r) d' (edgeLists_restr u ds q r) b hOK hb hb1
    (edgeLists_listSrc_restr hb hq hP) hG h2
  refine ⟨a1, a2, a3, le_trans ?_ a4⟩
  have h4 : ((edgeLists_restr u ds q r).2.rank : ℝ) =
      (listRun (Real.log u ^ (-4 : ℤ)) ds q.1 q.2 r).rank := rfl
  rw [h4]
  linarith

/-- The source of one list after every join (§20.2 [sub:closure-4]): the square norm grows by the
factor `1 + ε`, the rank drops by `wk` at every join and by `w'k` at the passage to the sphere, the
charge stays below the cap before `i_*`, and the fourth bound follows its recursion after it. -/
private theorem edgeLists_steps {S₀ : Matrix (Site l) (Fin kk) ℝ}
    {u 𝔟 C₁ CJ Cst P Cc Cs Cdir b₀ b₁ ε w w' R : ℝ}
    (hδ : 0 < Real.log u ^ (-4 : ℤ)) (hδ1 : Real.log u ^ (-4 : ℤ) ≤ 1 / 2) (hCdir : 0 ≤ Cdir)
    (hb₀ : 0 ≤ b₀) (hε : 0 ≤ ε) (h𝔟 : 0 < 𝔟) (hC₁ : 0 ≤ C₁) (hCc : 0 ≤ Cc) (hΛ : 0 ≤ Real.log u)
    (hJ : ∀ (d d' : RespData l) (q : Src l kk) (b : ℝ), SrcJoinOK d d' 𝔟 C₁ → 0 ≤ b → b ≤ b₁ →
      ListSrc S₀ b q → (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤
        Real.log u ^ (-4 : ℤ) * ∑ j, (q.2 *ᵥ v) j ^ 2) → listF d q.1 ≤ listCap kk 𝔟 / 8 →
      ListSrc S₀ (b * (1 + CJ * Real.log u ^ (-4 : ℤ))) (srcJoin (𝔟 ^ (bsExp / 2)) d d' q) ∧
        srcGram d' (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).1 = (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).2 ∧
        listF d' (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).1 ≤ listCap kk 𝔟 / 4 ∧
        (q.2.rank : ℝ) - CJ * kk * 𝔟 ^ (-(bsExp / 2)) ≤ (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).2.rank)
    (hK : ∀ (d : RespData l) (q : Src l kk) (b : ℝ), EdgeEndState d Cst P u 𝔟 → 0 ≤ b →
      ListSrc S₀ b q → srcGram d q.1 = q.2 →
      ListSrc S₀ b (edgeLists_abs u d q) ∧
        srcGram d (edgeLists_abs u d q).1 = (edgeLists_abs u d q).2 ∧
        (q.2.rank : ℝ) - Cc * b * kk / Real.log u ^ 3 ≤ (edgeLists_abs u d q).2.rank ∧
        DirFourth d (Cc * Real.log u ^ 10 * 𝔟 ^ (6 * aExp)) (edgeLists_abs u d q))
    (hS : ∀ (d d' : RespData l) (q : Src l kk) (b f : ℝ), EdgeEndState d Cst P u 𝔟 →
      SrcJoinOK d d' 𝔟 C₁ → 0 ≤ b → 0 ≤ f → ListSrc S₀ b q →
      (∀ v : Fin kk → ℝ, |Return.Rq d (Return.colVec q.1 v) - ∑ j, (q.2 *ᵥ v) j ^ 2| ≤
        3 * 𝔟 ^ (-alExp) * ∑ j, (q.2 *ᵥ v) j ^ 2) → DirFourth d f q →
      ListSrc S₀ (b * (1 + 8 * 𝔟 ^ (-alExp))) (srcJoin (𝔟 ^ (bsExp / 2)) d d' q) ∧
        srcGram d' (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).1 = (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).2 ∧
        (q.2.rank : ℝ) - 4 * C₁ * b * kk * 𝔟 ^ (-(bsExp / 2)) ≤
          (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).2.rank ∧
        DirFourth d' (1.1 * f + 1) (srcJoin (𝔟 ^ (bsExp / 2)) d d' q))
    (e1 : CJ * Real.log u ^ (-4 : ℤ) ≤ ε) (e2 : 8 * 𝔟 ^ (-alExp) ≤ ε)
    (w1 : Cs * Real.log u ^ (-4 : ℤ) + CJ * 𝔟 ^ (-(bsExp / 2)) ≤ w)
    (w2 : 4 * C₁ * b₁ * 𝔟 ^ (-(bsExp / 2)) ≤ w) (w3 : Cc * b₁ / Real.log u ^ 3 ≤ w')
    {Pre Post : ℕ → RespData l} {ds : ℕ → ℕ → RespData l} {r : ℕ → ℕ} {t : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    {src : ℕ → Src l kk} {js : ℕ} (hjs : 1 ≤ js) {J : ℕ}
    (hB : ∀ j ≤ J, b₀ * (1 + ε) ^ (j + 1) ≤ b₁)
    (h0 : ListSrc S₀ (b₀ * (1 + ε)) (src 0) ∧ srcGram (Post 0) (src 0).1 = (src 0).2 ∧
      listF (Post 0) (src 0).1 ≤ listCap kk 𝔟 / 4 ∧ R - w * kk ≤ ((src 0).2.rank : ℝ))
    (hsrc : ∀ j, src (j + 1) = if j + 1 = js then edgeLists_abs u (Post (j + 1))
        (srcJoin (𝔟 ^ (bsExp / 2)) (Pre (j + 1)) (Post (j + 1))
          (if j < js then edgeLists_restr u (ds j) (src j) (r j) else src j))
      else srcJoin (𝔟 ^ (bsExp / 2)) (Pre (j + 1)) (Post (j + 1))
          (if j < js then edgeLists_restr u (ds j) (src j) (r j) else src j))
    (hOK : ∀ j ≤ J, SrcJoinOK (Pre j) (Post j) 𝔟 C₁)
    (hend0 : js ≤ J → EdgeEndState (Post js) Cst P u 𝔟)
    (hend : ∀ j, js < j → j ≤ J → EdgeEndState (Pre j) Cst P u 𝔟)
    (hroot : ∀ j < J, j < js → ∀ i ≤ r j, SrcRoot (ds j i))
    (hdr : ∀ j, ds j (r j) = Pre (j + 1))
    (hT1 : ∀ j < J, j < js → listTest Cs u 𝔟 (ds j) (src j) (r j))
    (hT2 : ∀ j < J, js ≤ j → dirTest 𝔟 Cdir (f (j - js)) (ds j) (t j) (src j) (r j))
    (hf00 : ∀ i, 0 ≤ f i) (hf0 : f 0 = Cc * Real.log u ^ 10 * 𝔟 ^ (6 * aExp))
    (hf : ∀ i, js + i < J →
      f (i + 1) = 1.1 * (Real.exp (-(t (js + i) (r (js + i)) / 2)) * f i + Cdir) + 1) :
    ∀ j ≤ J, ListSrc S₀ (b₀ * (1 + ε) ^ (j + 1)) (src j) ∧
      srcGram (Post j) (src j).1 = (src j).2 ∧
      R - (j + 1 : ℕ) * (w * kk) - (if js ≤ j then w' * kk else 0) ≤ ((src j).2.rank : ℝ) ∧
      (j < js → listF (Post j) (src j).1 ≤ listCap kk 𝔟 / 4) ∧
      (js ≤ j → DirFourth (Post j) (f (j - js)) (src j)) := by
  have hkk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  have hz : 0 < 𝔟 ^ (-(bsExp / 2)) := Real.rpow_pos_of_pos h𝔟 _
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨a1, a2, a3, a4⟩ := h0
    refine ⟨by simpa using a1, a2, ?_, fun _ => a3, fun h => absurd h (by omega)⟩
    rw [ite_eq_right (by omega)]
    push_cast
    linarith
  | succ j ih =>
    intro hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
    have hbj : 0 ≤ b₀ * (1 + ε) ^ (j + 1) := by positivity
    have hbj1 := hB j (by omega)
    have hpow : b₀ * (1 + ε) ^ (j + 1) * (1 + ε) = b₀ * (1 + ε) ^ (j + 1 + 1) := by
      rw [pow_succ _ (j + 1)]; ring
    have hup : ∀ x ≤ ε, b₀ * (1 + ε) ^ (j + 1) * (1 + x) ≤ b₀ * (1 + ε) ^ (j + 1 + 1) :=
      fun x hx => by
        rw [← hpow]; exact mul_le_mul_of_nonneg_left (by linarith) hbj
    by_cases hjj : j < js
    · -- a stage before the join `i_*`
      have hOK' := hOK (j + 1) hj
      rw [← hdr j] at hOK'
      have h1 := edgeLists_stepA hδ hδ1 hJ (hroot j (by omega) hjj) hOK' hbj hbj1 i1
        (hT1 j (by omega) hjj)
      rw [hdr j] at h1
      obtain ⟨a1, a2, a3, a4⟩ := h1
      have a5 := mul_le_mul_of_nonneg_right w1 hkk0
      rw [ite_eq_right (by omega)] at i3
      by_cases hjs' : j + 1 = js
      · have e := hsrc j
        rw [ite_eq_left hjs', ite_eq_left hjj] at e
        have hE : EdgeEndState (Post (j + 1)) Cst P u 𝔟 := hjs' ▸ hend0 (by omega)
        obtain ⟨c1, c2, c3, c4⟩ := hK (Post (j + 1)) _ _ hE (by positivity)
          (edgeLists_listSrc_mono (hup _ e1) a1) a2
        rw [← e] at c1 c2 c3 c4
        refine ⟨c1, c2, ?_, fun h => absurd h (by omega), fun _ => ?_⟩
        · rw [ite_eq_left hjs'.ge]
          have c5 : Cc * (b₀ * (1 + ε) ^ (j + 1 + 1)) * kk / Real.log u ^ 3 ≤ w' * kk := by
            have c6 : Cc * (b₀ * (1 + ε) ^ (j + 1 + 1)) / Real.log u ^ 3 ≤
                Cc * b₁ / Real.log u ^ 3 := by
              have := hB (j + 1) hj
              gcongr
            calc _ = Cc * (b₀ * (1 + ε) ^ (j + 1 + 1)) / Real.log u ^ 3 * kk := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (c6.trans w3) hkk0
          push_cast at i3 ⊢
          linarith
        · rw [hjs', Nat.sub_self, hf0, ← hjs']
          exact c4
      · have e := hsrc j
        rw [ite_eq_right hjs', ite_eq_left hjj] at e
        rw [← e] at a1 a2 a3 a4
        refine ⟨edgeLists_listSrc_mono (hup _ e1) a1, a2, ?_, fun _ => a3,
          fun h => absurd h (by omega)⟩
        rw [ite_eq_right (by omega)]
        push_cast at i3 ⊢
        linarith
    · -- a stage from the join `i_*` on
      have e := hsrc j
      rw [ite_eq_right (by omega), ite_eq_right hjj] at e
      have hle : js ≤ j := not_lt.1 hjj
      obtain ⟨t1, t2⟩ := hT2 j (by omega) hle (r j) le_rfl
      rw [hdr j] at t1 t2
      obtain ⟨a1, a2, a4, a3⟩ := hS (Pre (j + 1)) (Post (j + 1)) (src j) _ _
        (hend (j + 1) (by omega) hj) (hOK (j + 1) hj) hbj
        (add_nonneg (mul_nonneg (Real.exp_pos _).le (hf00 _)) hCdir) i1 t1 t2
      rw [← e] at a1 a2 a3 a4
      refine ⟨edgeLists_listSrc_mono (hup _ e2) a1, a2, ?_, fun h => absurd h (by omega),
        fun _ => ?_⟩
      · rw [ite_eq_left hle] at i3
        rw [ite_eq_left (by omega)]
        have a5 : 4 * C₁ * (b₀ * (1 + ε) ^ (j + 1)) * kk * 𝔟 ^ (-(bsExp / 2)) ≤ w * kk := by
          calc _ ≤ 4 * C₁ * b₁ * kk * 𝔟 ^ (-(bsExp / 2)) := by gcongr
            _ = 4 * C₁ * b₁ * 𝔟 ^ (-(bsExp / 2)) * kk := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right w2 hkk0
        push_cast at i3 ⊢
        linarith
      · have h1 : j + 1 - js = (j - js) + 1 := by omega
        have h2 : js + (j - js) = j := by omega
        rw [h1, hf _ (by omega), h2]
        exact a3

end Steps

/-! ### The states on a reached history -/

section Path

variable {l : ℕ} [NeZero l]

/-- A positive solution of the field equation is a state of the sources. -/
private theorem edgeLists_root (d : RespData l) (hd : RootState d) : SrcRoot d := by
  obtain ⟨hL, hC⟩ := conjPassiveCol_lap d hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  refine ⟨hm, hβ, fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]; exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- The constant of a cell partition is positive. -/
private theorem edgeLists_geom_pos {κ : Type*} {d : RespData l} {cell : Site l → κ} {Cc : ℝ}
    (h : CellGeom d cell Cc) : 0 < Cc := by
  classical
  have h1 := h.2 0 0 le_rfl
  have h2 : 1 ≤ ((Finset.univ.filter fun z : Site l =>
      (torusDist (0 : Site l) z : ℝ) ≤ 0 / Real.sqrt d.h).image cell).card := by
    refine Finset.card_pos.2 (Finset.Nonempty.image ⟨0, ?_⟩ _)
    simp [torusDist_self]
  have h3 : (1 : ℝ) ≤ (((Finset.univ.filter fun z : Site l =>
      (torusDist (0 : Site l) z : ℝ) ≤ 0 / Real.sqrt d.h).image cell).card : ℝ) := by
    exact_mod_cast h2
  have h4 : (1 : ℝ) ≤ Cc * (1 + 0) ^ 2 := h3.trans (by convert h1 using 3)
  norm_num at h4
  linarith

/-- The bounds of Proposition 19 [pr:warm] at one state give a positive field, for `𝔟 > 1`. -/
private theorem edgeLists_y_pos {d d₀ : RespData l} {m : ℂ}
    {s u 𝔟 Bs CP C ϑ aS bS : ℝ} {Fam : Set (Site l → ℝ)} {Mo : ℕ} {Cm : ℕ → ℝ} (h𝔟 : 1 < 𝔟)
    (hϑ : 0 < ϑ) (h : TwGood d d₀ m s u 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm) (x : Site l) :
    0 < d.y x := by
  have h1 := (abs_le.1 (h.2.1.1 x)).1
  have h2 : 𝔟 ^ (-ϑ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h𝔟 (by linarith)
  linarith

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A state before a join with positive field has a root and is a positive solution. -/
private theorem edgeLists_preRoot (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (hu : 0 < u) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hy : ∀ x, 0 < (stagePreE E u γ 𝔟 ρ m g ℰ k ω j).y x) :
    (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j).isSome ∧
      RootState (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) := by
  rcases warmRun_pre_state E u γ 𝔟 ρ m g hs hk hγ hu hY h𝔟 ω j with h | h
  · exact ⟨h.1, h.2.1⟩
  · have h1 := hy 0
    simp only [RespData.y, h.2, Pi.zero_apply, Complex.zero_im, lt_irrefl] at h1

/-- A state at a node from the first join on with positive field is a positive solution. -/
private theorem edgeLists_dataRoot (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (hu : 0 < u) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i)
    (hy : ∀ x, 0 < (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).y x) :
    RootState (stageDataE E u γ 𝔟 ρ m g ℰ k ω i) := by
  rcases warmRun_data_state E u γ 𝔟 ρ m g hs hk hγ hu hY h𝔟 ω hi with h | h
  · exact h.2
  · have h1 := hy 0
    simp only [RespData.y, h.2, Pi.zero_apply, Complex.zero_im, lt_irrefl] at h1

/-- At a join with solvable correction equation the state of the process is the continued state of
the jump. -/
private theorem edgeLists_join (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (hu : 0 < u) (hY : 0 < m.im)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hroot : (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j).isSome)
    (hok : JumpOk (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟)) :
    stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j) =
      jumpState (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟) := by
  have hcor : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have h1 := stageData_join E u γ 𝔟 ρ m g (oneCell ℰ) k hk hγ hu hY ω j
    (by rwa [stagePreRoot_eq_E, hcor])
    (by rwa [← stagePreE_oneCell E u γ 𝔟 ρ m g ℰ k hs, hcor])
  rwa [← stageDataE_oneCell E u γ 𝔟 ρ m g ℰ k hs, ← stagePreE_oneCell E u γ 𝔟 ρ m g ℰ k hs,
    hcor] at h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The width `β = Y²γe^{−s}` before a join. -/
private theorem edgeLists_pre_beta (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (stagePreE E u γ 𝔟 ρ m g ℰ k ω j).β = m.im ^ 2 * remVar γ (gridTime g (k j)) := by
  simp only [stagePreE, stagePreOfE, baseData]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The width `β = Y²γe^{−s}` at a node from the first join on. -/
private theorem edgeLists_data_beta (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) {k : ℕ → ℕ}
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) :
    (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  simp only [stageDataE, not_lt.2 hi, ite_false, baseData]

/-- A positive field after a join means that the correction equation of the join is solvable. -/
private theorem edgeLists_jumpOk (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (hu : 0 < u) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hy : ∀ x, 0 < (stageDataE E u γ 𝔟 ρ m g ℰ k ω (k j)).y x) :
    JumpOk (stagePreE E u γ 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟) := by
  have h1 : (stageRootE E u γ 𝔟 ρ m g ℰ k ω (k j)).isSome := by
    rcases warmRun_data_state E u γ 𝔟 ρ m g hs hk hγ hu hY h𝔟 ω (hk.monotone (Nat.zero_le j))
      with h | h
    · exact h.1
    · have h1 := hy 0
      simp only [RespData.y, h.2, Pi.zero_apply, Complex.zero_im, lt_irrefl] at h1
  rw [← stageRunE_eq_root E u γ 𝔟 ρ m g ℰ k hk ω j (k j) le_rfl (hk (Nat.lt_succ_self j)),
    stageRunE, Nat.sub_self, baseRun, stagePostE] at h1
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨a, -, ha⟩ := Option.bind_eq_some_iff.1 hν
  by_contra h
  rw [stagePreE] at h
  rw [ite_eq_right h] at ha
  exact absurd ha (by simp)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scale `K` of the state before a join is `u/Y`. -/
private theorem edgeLists_pre_m (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (stagePreE E u γ 𝔟 ρ m g ℰ k ω j).m = u / m.im := by
  simp only [stagePreE, stagePreOfE, baseData]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scale `K` of the state at a node is `u/Y`. -/
private theorem edgeLists_data_m (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).m = u / m.im := by
  unfold stageDataE
  split_ifs
  · simp only [clData]
  · simp only [baseData]

/-- The normalized free root `m/Im m` is at most `u − 1` in absolute value, for large `u`. -/
private theorem edgeLists_free_norm (C₀ : ℝ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ m : ℂ,
    1 / 8 ≤ m.im → m.im ≤ 1 / 2 → |m.re| ≤ C₀ * (2 + Real.log u) →
    ‖m / (m.im : ℂ)‖ ≤ u - 1 := by
  obtain ⟨u₀, h1, h⟩ := edgeLists_log_le 1 (8 * C₀) (16 * C₀ + 5) one_pos
  refine ⟨u₀, fun u hu m hm hm' hr => ?_⟩
  have h2 := h u hu
  rw [Real.rpow_one] at h2
  have hY : 0 < m.im := by linarith
  have h3 : ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
  rw [abs_of_pos hY] at h3
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
  have h4 : 0 ≤ u - 1 := by
    have h5 : 0 ≤ C₀ * (2 + Real.log u) := (abs_nonneg _).trans hr
    linarith
  nlinarith

/-- The states of a reached history (§20.2 [sub:closure-4]): the joins satisfy the hypotheses of the
sandwich, the states before `i_*` are states of the charge test, and the states of a stage from
`51 log u` on satisfy the terminal bounds when the potential moves by at most one over the stage. -/
private theorem edgeLists_path (Bs CP Cx : ℝ) (hBs : 0 < Bs) (hCP : 0 < CP) :
    ∃ Cst : ℝ, 1 ≤ Cst ∧ ∀ Ab B₀ c₀ C₀ cf : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < c₀ → 0 < C₀ → 0 < cf →
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ C aS bS Cc ϑ : ℝ, 0 < aS → 0 < bS → bS < 1 → 0 < ϑ → ∃ u₀ : ℝ,
    ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (E Cf : ℝ) (m : ℂ), |E| ≤ 4 →
    BasePt Ab B₀ u γ 𝔟 l E m → 1 / 8 ≤ m.im → m.im ≤ 1 / 2 → RootPt c₀ C₀ u m →
    FrameSymbol l u γ E m cf Cf →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), StrictMono k → k N ≤ n →
    gridTime g (k 0) = dExp * Real.log 𝔟 → gridTime g (k N) = 60 * Real.log u →
    ∀ (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (κc : Type) (ρ : ℝ)
      (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
      (Cm : ℕ → ℝ),
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E u γ 𝔟 ρ m g c k ω j)) →
    (∀ j ω, j ≤ N → CellGeom (stagePre' E u γ 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
    ∀ J ≤ N, ∀ ω, TwPrefix' E u γ 𝔟 ρ Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k Fam Mo Cm J ω →
    LateMixed E u γ 𝔟 ρ Cx m g c k J ω →
      (∀ j ≤ J, SrcJoinOK (stagePreE E u γ 𝔟 ρ m g (stageCorrE' c) k ω j)
        (stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω (k j)) 𝔟 C₂) ∧
      (∀ j < J, ∀ i ≤ k (j + 1) - k j,
        ListState (edgeDs E u γ 𝔟 ρ m g (stageCorrE' c) k ω j i) C₂ 𝔟) ∧
      (∀ j < J, 51 * Real.log u ≤ gridTime g (k j) →
        (∀ i, k j ≤ i → i ≤ k (j + 1) → ∀ x,
          |gridX g γ (k (j + 1)) ω x - gridX g γ i ω x| ≤ 1) →
        ∀ i ≤ k (j + 1) - k j, EdgeEndState (edgeDs E u γ 𝔟 ρ m g (stageCorrE' c) k ω j i)
          Cst (2 * B₀ + 1) u 𝔟) ∧
      RootState (stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω (k J)) := by
  obtain ⟨Cst, hCst, hEnd⟩ := listSphere_end Bs CP Cx (1 / 8) hBs hCP (by norm_num)
  refine ⟨Cst, hCst, fun Ab B₀ c₀ C₀ cf hAb hB₀ hc₀ hC₀ hcf => ?_⟩
  obtain ⟨Cd, hCd, hDr⟩ := listDrift_state Ab CP (1 / 8) hAb hCP (by norm_num)
  obtain ⟨Cg, hCg, hPo⟩ := localPoinc_stage c₀ C₀ cf hc₀ hC₀ hcf
  obtain ⟨u₁, hPo⟩ := hPo Ab hAb
  obtain ⟨CQ, hCQ⟩ : ∃ CQ, CQ = (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP :=
    ⟨_, rfl⟩
  refine ⟨max Cd (max CQ 1), hCd.trans (le_max_left _ _), ?_⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = max Cd (max CQ 1) := ⟨_, rfl⟩
  rw [← hC₂]
  intro C aS bS Cc ϑ haS hbS hb1 hϑ
  obtain ⟨u₂, hEnd⟩ := hEnd Ab B₀ C ϑ hAb hB₀ hϑ
  obtain ⟨u₃, hDr⟩ := hDr C ϑ hϑ
  obtain ⟨C', hC'0, hC'⟩ : ∃ C' : ℝ, 0 < C' ∧ (0 < C → C = C') := by
    by_cases h : 0 < C
    · exact ⟨C, h, fun _ => rfl⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  obtain ⟨Cc', hCc'0, hCc'⟩ : ∃ Cc' : ℝ, 0 < Cc' ∧ (0 < Cc → Cc = Cc') := by
    by_cases h : 0 < Cc
    · exact ⟨Cc, h, fun _ => rfl⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  have hAb' : Ab ≤ Ab * (B₀ + 1) / 30 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  obtain ⟨u₄, hSa⟩ := listJoin_sand C' aS bS (B₀ + 1) (Ab * (B₀ + 1) / 30) Cc' Cg CP ϑ hC'0 haS
    hbS hb1 (hAb.trans hAb') hCc'0 hCg hCP hϑ
  obtain ⟨u₅, hIn⟩ := listSphere_inverse Ab B₀ hAb hB₀
  obtain ⟨u₆, hFr⟩ := edgeLists_free_norm C₀
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) 2), ?_⟩
  intro u γ 𝔟 hu l _ E Cf m hE hbp hY8 hY2 hRP hFS n Ωs _ g N k hk hkN hs0 hsN P _ κc ρ c Fam Mo Cm
    hA hG J hJN ω hTP hLM
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7⟩ := hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨hγ, hγu, h𝔟, h𝔟2, hub, hle, hl63, hlB, hm⟩ := id hbp
  have hY : 0 < m.im := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hn) (by linarith : 0 ≤ Ab)
    linarith
  have hs := stageCorrE'_isSymm c
  obtain ⟨-, hD, hP⟩ := hTP
  obtain ⟨hL1, hL2⟩ := hLM
  simp only [stageData', stagePre'] at hD hP hL1 hL2 hA hG
  have htm : ∀ a b, a ≤ b → gridTime g a ≤ gridTime g b := fun a b h => stb_time_mono g h
  -- the positive solutions
  have hdR : ∀ i, k 0 ≤ i → i ≤ k J →
      RootState (stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω i) := fun i hi hi' =>
    edgeLists_dataRoot E u γ 𝔟 ρ m g hs hk hγ hu0 hY h𝔟1 ω hi
      (edgeLists_y_pos h𝔟1 hϑ (hD i hi hi'))
  have hpR : ∀ j ≤ J, (stagePreRootE E u γ 𝔟 ρ m g (stageCorrE' c) k ω j).isSome ∧
      RootState (stagePreE E u γ 𝔟 ρ m g (stageCorrE' c) k ω j) := fun j hj =>
    edgeLists_preRoot E u γ 𝔟 ρ m g hs hk hγ hu0 hY h𝔟1 ω j
      (edgeLists_y_pos h𝔟1 hϑ (hP j hj).1)
  have hΔ : 𝔟 ^ (-ϑ) ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg h𝔟1 (by linarith)).le
  -- the field is at most `u`
  have hν : ∀ (d d₀ : RespData l) (s : ℝ), TwGood d d₀ m s u 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm →
      ∀ x, ‖d.ν x‖ ≤ u := fun d d₀ s h x => by
    have h1 := h.1.1 x
    have h2 := hFr u g6 m hY8 hY2 hRP.2.2
    have h3 := norm_add_le (d.ν x - m / (m.im : ℂ)) (m / (m.im : ℂ))
    rw [sub_add_cancel] at h3
    linarith
  -- the inverse of the resolvent before a join
  have hdexp : 𝔟 ^ dExp ≤ 2 * u := by
    calc 𝔟 ^ dExp ≤ 𝔟 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
      _ = 𝔟 := Real.rpow_one _
      _ ≤ _ := h𝔟2
  have hop : ∀ (A : Matrix (Site l) (Site l) ℂ) (a b : ℝ), 0 ≤ a → a ≤ b → OpNormLe A a →
      OpNormLe A b := fun A a b ha hab h => by
    intro x
    refine (h x).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨fun j hj => ?_, fun j hj i hi => ?_, fun j hj hsj hpot i hi => ?_, hdR (k J)
    (hk.monotone (Nat.zero_le _)) le_rfl⟩
  · -- the joins
    have hcj : j ≤ N := hj.trans hJN
    obtain ⟨hT, hJH⟩ := hP j hj
    have hsj : dExp * Real.log 𝔟 ≤ gridTime g (k j) :=
      hs0 ▸ htm _ _ (hk.monotone (Nat.zero_le _))
    have hR2 : capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j)) ≤ 𝔟 ^ dExp := by
      refine max_le (Real.one_le_rpow h𝔟1.le (by norm_num [dExp])) ?_
      exact mul_le_of_le_one_right (Real.rpow_nonneg h𝔟.le _)
        (Real.exp_le_one_iff.2 (by linarith))
    have hA0 : 0 < twA u 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j)) := by
      unfold twA; positivity
    have hEeq : stageCorrE' c j ω = cellEtot (c.cell j) (c.V j ω) (c.Φ j ω) :=
      stageCorrE'_eq_cellEtot c j ω fun i => ((hA j ω hcj) i).1.1
    have hCpos : 0 < C := by
      obtain ⟨-, -, h3⟩ := hJH.1 0
      have := edgeLists_y_pos h𝔟1 hϑ hT 0
      linarith
    obtain rfl := hC' hCpos
    obtain rfl := hCc' (edgeLists_geom_pos (hG j ω hcj))
    have h30 : 30 * (Ab * (B₀ + 1) / 30) = Ab * (B₀ + 1) := by ring
    have hlb : (l : ℝ) ≤ 𝔟 ^ (30 * (Ab * (B₀ + 1) / 30)) := by
      rw [h30, Real.rpow_mul h𝔟.le]
      exact hlB.trans (Real.rpow_le_rpow hu0.le hub (by linarith))
    have hLP : LocalPoinc (stagePreE E u γ 𝔟 ρ m g (stageCorrE' c) k ω j) Cg :=
      hPo B₀ u γ 𝔟 g1 l E Cf m hbp hRP hFS _ (gridTime g (k j)) hsj
        (edgeLists_pre_m E u γ 𝔟 ρ m g _ k ω j) (edgeLists_pre_beta E u γ 𝔟 ρ m g _ k ω j)
        hJH.2.2.1
    have hsand := hSa u 𝔟 g4 h𝔟 h𝔟2 (hub.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le hAb')) l
      hle hlB hlb _ (le_max_left _ _) hR2 _ _ _ _ _ _ C₂ (hpR j hj).2 hT.2.1.1
      hT.1.2.2.2.2.2.2.2.2.2.1
      (by rw [← hCQ, hC₂]; exact (le_max_left _ _).trans (le_max_right _ _))
      hJH hA0 hLP κc (c.cell j) (c.V j ω) (c.Φ j ω) (hG j ω hcj) (hA j ω hcj)
    rw [← hEeq] at hsand
    have hok := edgeLists_jumpOk E u γ 𝔟 ρ m g hs hk hγ hu0 hY h𝔟1 ω j
      (edgeLists_y_pos h𝔟1 hϑ (hD (k j) (hk.monotone (Nat.zero_le _)) (hk.monotone hj)))
    rw [edgeLists_join E u γ 𝔟 ρ m g hs hk hγ hu0 hY ω j (hpR j hj).1 hok]
    exact hsand
  · -- the states of the charge test
    have hmono : ∀ d : RespData l, ListState d Cd 𝔟 → ListState d C₂ 𝔟 := fun d h => by
      have hle' : Cd ≤ C₂ := hC₂ ▸ le_max_left _ _
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
      refine ⟨a1, a2, a3, hop _ _ _ (by linarith) hle' a4, a5, a6.imp_right fun h f => ?_⟩
      refine (h f).trans ?_
      have h1 : 0 ≤ fieldNorm 1 d.mass f := by
        unfold fieldNorm
        exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg
          (by have := a1.1; have := a1.2.1; have := a1.2.2.1 x
              simp only [RespData.mass, RespData.h]; positivity)
          (Real.rpow_nonneg (abs_nonneg _) _)) _
      have := mul_le_mul_of_nonneg_right hle' h1
      linarith
    refine hmono _ ?_
    have hle1 : k (j + 1) ≤ k J := hk.monotone hj
    have hk01 : k 0 ≤ k j := hk.monotone (Nat.zero_le _)
    unfold edgeDs
    split_ifs with h
    · exact hDr u 𝔟 g3 h𝔟 h𝔟2 hub l _ _ m _ _ _ _ _ _ _ hY8
        (hdR (k j + i) (by omega) (by omega)) (hD (k j + i) (by omega) (by omega))
    · exact hDr u 𝔟 g3 h𝔟 h𝔟2 hub l _ _ m _ _ _ _ _ _ _ hY8 (hpR (j + 1) hj).2 (hP (j + 1) hj).1
  · -- the terminal bounds
    have hlt : k j < k (j + 1) := hk (Nat.lt_succ_self j)
    have hle1 : k (j + 1) ≤ k J := hk.monotone hj
    have hk01 : k 0 ≤ k j := hk.monotone (Nat.zero_le _)
    have htop : ∀ i, i ≤ k J → gridTime g i ≤ 60 * Real.log u := fun i hi =>
      hsN ▸ htm _ _ (hi.trans (hk.monotone hJN))
    obtain ⟨hT, hJH⟩ := hP (j + 1) hj
    have hdet := hJH.2.2.2.2.2.2.2.2.2.1
    have hinv := hJH.2.2.2.2.2.2.2.2.2.2.1
    unfold edgeDs
    split_ifs with h
    · have h1 : k 0 ≤ k j + i := by omega
      have h2 : k j + i ≤ k J := by omega
      have hGd := hD (k j + i) h1 h2
      have hsi : 51 * Real.log u ≤ gridTime g (k j + i) :=
        hsj.trans (htm _ _ (Nat.le_add_right _ _))
      obtain ⟨a1, a2⟩ := (hIn u γ 𝔟 g5 l E m hbp hE hY8 (by linarith) n Ωs P g k hk j
        ((hk.monotone (Nat.succ_le_of_lt (hj.trans_le hJN))).trans hkN)).2.2 ρ (stageCorrE' c) hs ω
        hpot hdet hinv (hν _ _ _ hT) (k j + i) (Nat.le_add_right _ _) (by omega) (hdR _ h1 h2)
        (hν _ _ _ hGd)
      exact hEnd u γ 𝔟 g2 l E m hbp hY8 (by linarith) _ _ (gridTime g (k j + i)) _ _ _ _ _
        (hdR _ h1 h2) (edgeLists_data_m E u γ 𝔟 ρ m g _ k ω _)
        (edgeLists_data_beta E u γ 𝔟 ρ m g _ ω h1) hsi (htop _ h2) hGd (hL1 _ h1 h2 hsi) a1 a2
    · have hsi : 51 * Real.log u ≤ gridTime g (k (j + 1)) := hsj.trans (htm _ _ hlt.le)
      exact hEnd u γ 𝔟 g2 l E m hbp hY8 (by linarith) _ _ (gridTime g (k (j + 1))) _ _ _ _ _
        (hpR (j + 1) hj).2 (edgeLists_pre_m E u γ 𝔟 ρ m g _ k ω _)
        (edgeLists_pre_beta E u γ 𝔟 ρ m g _ k ω _) hsi (htop _ hle1) hT
        (hL2 (j + 1) hj hsi) hdet (hop _ _ _ (Real.rpow_nonneg h𝔟.le _) hdexp hinv)

end Path

/-! ### The numerical rows -/

section Rows

/-- A constant is below every positive power of `𝔟`, as `edgeLists_log_b` without the logarithm. -/
private theorem edgeLists_const_b (a K Ab : ℝ) (ha : 0 < a) (hAb : 1 ≤ Ab) :
    ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → u ≤ 𝔟 ^ Ab → K * 𝔟 ^ (-a) ≤ 1 := by
  obtain ⟨u₀, -, h⟩ := edgeLists_log_b a 0 K Ab ha hAb
  refine ⟨u₀, fun u 𝔟 hu h𝔟 hub => ?_⟩
  have h1 := h u 𝔟 hu h𝔟 hub
  rw [zero_mul, zero_add] at h1
  rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟 _)]
  exact h1

set_option maxHeartbeats 400000 in
-- the numerical rows share one context of many real inequalities
/-- The exponents and constants of the assembly (§20.2 [sub:closure-4]). With `Λ = log u`: the
growth of the square norm over the joins, the losses of the rank, the charge at time zero, the
fourth constants after `i_*`, and the lengths of the lists. -/
private theorem edgeLists_params (CJ Cs Cc C₂ b cS CF CL Ab Cdir L₀ : ℝ) (hCJ : 0 ≤ CJ)
    (hCs : 0 ≤ Cs) (hCc : 0 ≤ Cc) (hC₂ : 0 ≤ C₂) (hb : 0 < b) (hcS : 0 < cS) (hCF : 0 ≤ CF)
    (hCL : 0 < CL) (hAb : 1 ≤ Ab) :
    ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
      2 ≤ u ∧ 2 ≤ Real.log u ∧ 2 * L₀ ≤ Real.log u ∧
      (0 < Real.log u ^ (-4 : ℤ) ∧ Real.log u ^ (-4 : ℤ) ≤ 1 / 2) ∧
      (∀ j : ℕ, (j : ℝ) ≤ 20 * Real.log u + 1 →
        b * (1 + (CJ * Real.log u ^ (-4 : ℤ) + 8 * 𝔟 ^ (-alExp))) ^ (j + 1) ≤ 2 * b) ∧
      (∀ j kk : ℕ, (j : ℝ) ≤ 20 * Real.log u + 1 → (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) →
        (j + 1 : ℕ) * ((Cs * Real.log u ^ (-4 : ℤ) + (CJ + 4 * C₂ * (2 * b)) * 𝔟 ^ (-(bsExp / 2))) *
          kk) + Cc * (2 * b) / Real.log u ^ 3 * kk ≤ cS / 2 * (kk / Real.log (2 + kk))) ∧
      (∀ kk : ℕ, (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) →
        CF * kk ^ 2 * (1 + Real.log u) ^ 5 / u ≤ listCap kk 𝔟 / 4 ∧
        2 * b * kk ≤ u ∧ (kk : ℝ) ≤ u * 𝔟 ^ (-(9e-6 : ℝ))) ∧
      Cc * Real.log u ^ 10 * 𝔟 ^ (6 * aExp) + (2 * Cdir + 2) ≤ 𝔟 ^ alExp / 2 ∧
      Real.exp (-(2 * Real.log u)) * (Cc * Real.log u ^ 10 * 𝔟 ^ (6 * aExp)) ≤ 1 ∧
      dExp * Real.log 𝔟 < 51 * Real.log u := by
  obtain ⟨u₁, h11, h1⟩ := edgeLists_log_b 1e-8 1 0 Ab (by norm_num) hAb
  obtain ⟨u₂, h2⟩ := edgeLists_const_b 9e-7 704 Ab (by norm_num) hAb
  obtain ⟨u₃, h3⟩ := edgeLists_const_b 1e-6 (352 * (CJ + 4 * C₂ * (2 * b)) / cS) Ab
    (by norm_num) hAb
  obtain ⟨u₄, h4⟩ := edgeLists_const_b 0.03 (4 * CF * CL * 32) Ab (by norm_num) hAb
  obtain ⟨u₅, h5⟩ := edgeLists_const_b 0.03 (2 * b * CL + CL) Ab (by norm_num) hAb
  obtain ⟨u₆, h6⟩ := edgeLists_const_b 8e-7 (4 * Cc) Ab (by norm_num) hAb
  obtain ⟨u₇, h7⟩ := edgeLists_const_b alExp (4 * (2 * Cdir + 2)) Ab (by norm_num [alExp]) hAb
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀, Λ₀ = 2 + 2 * |L₀| + 88 * CJ + 352 * Cs / cS + 16 * b * Cc / cS :=
    ⟨_, rfl⟩
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) (max (max u₇ (CL + 2)) (Real.exp Λ₀))),
    fun u 𝔟 hu h𝔟 h𝔟u hub => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, ⟨g7, g8⟩, g9⟩ := hu
  have hu2 : 2 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟.le (not_le.1 hn).le (by linarith : 0 ≤ Ab)
    linarith
  replace h1 := h1 u 𝔟 g1 h𝔟 hub
  replace h2 := h2 u 𝔟 g2 h𝔟 hub
  replace h3 := h3 u 𝔟 g3 h𝔟 hub
  replace h4 := h4 u 𝔟 g4 h𝔟 hub
  replace h5 := h5 u 𝔟 g5 h𝔟 hub
  replace h6 := h6 u 𝔟 g6 h𝔟 hub
  replace h7 := h7 u 𝔟 g7 h𝔟 hub
  have hΛ₁ : Λ₀ ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 g9
  have hexp2 : Real.exp (-(2 * Real.log u)) = (u ^ 2)⁻¹ := by
    rw [Real.exp_neg, show 2 * Real.log u = Real.log (u ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  have hlog𝔟 : Real.log 𝔟 ≤ 2 * Real.log u := by
    rw [show 2 * Real.log u = Real.log (u ^ 2) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log h𝔟 (by nlinarith)
  have hkl : ∀ kk : ℕ, (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) → 0 < Real.log (2 + kk) ∧
      Real.log (2 + kk) ≤ 2 * Real.log u := fun kk hk => by
    have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    refine ⟨Real.log_pos (by linarith), ?_⟩
    rw [show 2 * Real.log u = Real.log (u ^ 2) by rw [Real.log_pow]; push_cast; ring]
    refine Real.log_le_log (by linarith) ?_
    have a1 : 𝔟 ^ (-(0.04 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num)
    have a2 : CL * u * 𝔟 ^ (-(0.04 : ℝ)) ≤ CL * u := mul_le_of_le_one_right (by positivity) a1
    nlinarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log u := ⟨_, rfl⟩
  rw [← hΛ] at h1 hΛ₁ hexp2 hlog𝔟 hkl
  rw [← hΛ]
  rw [one_mul, add_zero] at h1
  have hq1 : 0 ≤ 352 * Cs / cS := by positivity
  have hq2 : 0 ≤ 16 * b * Cc / cS := by positivity
  have hq3 := abs_nonneg L₀
  have hq4 : L₀ ≤ |L₀| := le_abs_self L₀
  have hΛ2 : 2 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hz4 : Λ ^ (-4 : ℤ) = (Λ ^ 4)⁻¹ := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]
  rw [hz4]
  have hpp : ∀ s : ℝ, 0 < 𝔟 ^ s := fun s => Real.rpow_pos_of_pos h𝔟 s
  have hpow : ∀ p : ℕ, ∀ s : ℝ, p * 1e-8 ≤ s → Λ ^ p ≤ 𝔟 ^ s := fun p s hs => by
    refine (pow_le_pow_left₀ hΛ0.le h1 p).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by linarith)
  -- a power of the logarithm against a negative power of `𝔟`
  have habs : ∀ (p : ℕ) (s s' : ℝ), p * 1e-8 ≤ s - s' → Λ ^ p * 𝔟 ^ (-s) ≤ 𝔟 ^ (-s') :=
    fun p s s' hs => by
      refine (mul_le_mul_of_nonneg_right (hpow p (s - s') hs) (hpp _).le).trans ?_
      rw [← Real.rpow_add h𝔟]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by linarith)
  refine ⟨hu2, hΛ2, by linarith, ⟨by positivity, ?_⟩, fun j hj => ?_, fun j kk hj hk => ?_,
    fun kk hk => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine inv_le_of_inv_le₀ (by norm_num) ?_
    have : (2 : ℝ) ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ (by norm_num) hΛ2 4
    norm_num at this ⊢
    linarith
  · -- the square norm
    obtain ⟨ε, hε⟩ : ∃ ε, ε = CJ * (Λ ^ 4)⁻¹ + 8 * 𝔟 ^ (-alExp) := ⟨_, rfl⟩
    rw [← hε]
    have hε0 : 0 ≤ ε := by rw [hε]; have := hpp (-alExp); positivity
    have a1 : 22 * Λ * (CJ * (Λ ^ 4)⁻¹) ≤ 1 / 4 := by
      have e : 22 * Λ * (CJ * (Λ ^ 4)⁻¹) = 22 * CJ / Λ ^ 3 := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have : Λ ≤ Λ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have a2 : 22 * Λ * (8 * 𝔟 ^ (-alExp)) ≤ 1 / 4 := by
      have := habs 1 alExp 9e-7 (by norm_num [alExp])
      rw [pow_one] at this
      linarith
    have a3 : ((j + 1 : ℕ) : ℝ) * ε ≤ 1 / 2 := by
      have a4 : ((j + 1 : ℕ) : ℝ) ≤ 22 * Λ := by push_cast; linarith
      calc _ ≤ 22 * Λ * ε := mul_le_mul_of_nonneg_right a4 hε0
        _ = 22 * Λ * (CJ * (Λ ^ 4)⁻¹) + 22 * Λ * (8 * 𝔟 ^ (-alExp)) := by rw [hε]; ring
        _ ≤ _ := by linarith
    have a5 : (1 + ε) ^ (j + 1) ≤ 2 := by
      calc (1 + ε) ^ (j + 1) ≤ Real.exp ε ^ (j + 1) :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) _
        _ = Real.exp ((j + 1 : ℕ) * ε) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 a3
        _ ≤ 2 := by
            have b1 := Real.add_one_le_exp (-(1 / 2) : ℝ)
            rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at b1
            exact b1.trans (by norm_num)
    nlinarith
  · -- the losses of the rank
    obtain ⟨hl0, hl2⟩ := hkl kk hk
    have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    obtain ⟨K, hK⟩ : ∃ K, K = CJ + 4 * C₂ * (2 * b) := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    rw [← hK] at h3 ⊢
    obtain ⟨z, hz⟩ : ∃ z, z = 𝔟 ^ (-(bsExp / 2)) := ⟨_, rfl⟩
    have hz0 : 0 < z := hz ▸ hpp _
    rw [← hz]
    have a4 : ((j + 1 : ℕ) : ℝ) ≤ 22 * Λ := by push_cast; linarith
    have a1 : 22 * Λ ^ 2 * (Cs * (Λ ^ 4)⁻¹) ≤ cS / 16 := by
      have e : 22 * Λ ^ 2 * (Cs * (Λ ^ 4)⁻¹) = 22 * Cs / Λ ^ 2 := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have b1 : 352 * Cs / cS ≤ Λ := by linarith
      rw [div_le_iff₀ hcS] at b1
      have b2 : Λ ≤ Λ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      have b3 := mul_le_mul_of_nonneg_left b2 hcS.le
      linarith
    have a2 : 22 * Λ ^ 2 * (K * z) ≤ cS / 16 := by
      have b1 : Λ ^ 2 * z ≤ 𝔟 ^ (-(1e-6 : ℝ)) := by
        rw [hz]; exact habs 2 _ _ (by norm_num [bsExp])
      have b2 : 352 * K * 𝔟 ^ (-(1e-6 : ℝ)) ≤ cS := by
        have e : 352 * K / cS * 𝔟 ^ (-(1e-6 : ℝ)) = 352 * K * 𝔟 ^ (-(1e-6 : ℝ)) / cS := by ring
        rw [e, div_le_one hcS] at h3
        exact h3
      have b3 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 22 * K)
      linarith
    have a3 : Λ * (Cc * (2 * b) / Λ ^ 3) ≤ cS / 8 := by
      have e : Λ * (Cc * (2 * b) / Λ ^ 3) = 2 * b * Cc / Λ ^ 2 := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have b1 : 16 * b * Cc / cS ≤ Λ := by linarith
      rw [div_le_iff₀ hcS] at b1
      have b2 : Λ ≤ Λ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      have b3 := mul_le_mul_of_nonneg_left b2 hcS.le
      linarith
    have a5 : Λ * (((j + 1 : ℕ) : ℝ) * (Cs * (Λ ^ 4)⁻¹ + K * z) + Cc * (2 * b) / Λ ^ 3) ≤
        cS / 4 := by
      have b1 : 0 ≤ Cs * (Λ ^ 4)⁻¹ + K * z := by positivity
      have b2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a4 b1) hΛ0.le
      linarith
    have a6 : ((j + 1 : ℕ) : ℝ) * (Cs * (Λ ^ 4)⁻¹ + K * z) + Cc * (2 * b) / Λ ^ 3 ≤
        cS / 2 / Real.log (2 + kk) := by
      rw [le_div_iff₀ hl0]
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = ((j + 1 : ℕ) : ℝ) * (Cs * (Λ ^ 4)⁻¹ + K * z) +
        Cc * (2 * b) / Λ ^ 3 := ⟨_, rfl⟩
      have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
      rw [← hQ] at a5 ⊢
      have := mul_le_mul_of_nonneg_left hl2 hQ0
      linarith
    have a7 := mul_le_mul_of_nonneg_right a6 hk0
    calc _ = (((j + 1 : ℕ) : ℝ) * (Cs * (Λ ^ 4)⁻¹ + K * z) + Cc * (2 * b) / Λ ^ 3) * kk := by ring
      _ ≤ _ := a7
      _ = _ := by ring
  · -- the charge at time zero
    have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    have a1 : (1 + Λ) ^ 5 ≤ 32 * Λ ^ 5 := by
      calc (1 + Λ) ^ 5 ≤ (2 * Λ) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        _ = _ := by ring
    have a2 : Λ ^ 5 * 𝔟 ^ (-(0.04 : ℝ)) ≤ 𝔟 ^ (-(0.03 + dExp / 40000)) :=
      habs 5 _ _ (by norm_num [dExp])
    have a3 : 𝔟 ^ (-(0.03 + dExp / 40000)) =
        𝔟 ^ (-(0.03 : ℝ)) * 𝔟 ^ (-(dExp / 40000)) := by
      rw [← Real.rpow_add h𝔟]; congr 1; ring
    have a4 : CF * kk * (1 + Λ) ^ 5 / u ≤ 𝔟 ^ (-(dExp / 40000)) / 4 := by
      rw [div_le_iff₀ hu0]
      calc CF * kk * (1 + Λ) ^ 5 ≤ CF * (CL * u * 𝔟 ^ (-(0.04 : ℝ))) * (32 * Λ ^ 5) := by
            have := hpp (-(0.04 : ℝ))
            gcongr
        _ = CF * CL * 32 * u * (Λ ^ 5 * 𝔟 ^ (-(0.04 : ℝ))) := by ring
        _ ≤ CF * CL * 32 * u * 𝔟 ^ (-(0.03 + dExp / 40000)) :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = (4 * CF * CL * 32 * 𝔟 ^ (-(0.03 : ℝ))) * (𝔟 ^ (-(dExp / 40000)) / 4 * u) := by
            rw [a3]; ring
        _ ≤ 1 * (𝔟 ^ (-(dExp / 40000)) / 4 * u) := by
            have := hpp (-(dExp / 40000))
            exact mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := one_mul _
    have a5 := mul_le_mul_of_nonneg_left a4 hk0
    unfold listCap
    calc _ = kk * (CF * kk * (1 + Λ) ^ 5 / u) := by ring
      _ ≤ _ := a5
      _ = _ := by ring
  · -- the square norm of the source
    have a1 : 𝔟 ^ (-(0.04 : ℝ)) ≤ 𝔟 ^ (-(0.03 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)
    calc 2 * b * kk ≤ 2 * b * (CL * u * 𝔟 ^ (-(0.03 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hk.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = (2 * b * CL * 𝔟 ^ (-(0.03 : ℝ))) * u := by ring
      _ ≤ 1 * u := by
          refine mul_le_mul_of_nonneg_right ?_ hu0.le
          have := mul_pos hCL (hpp (-(0.03 : ℝ)))
          linarith
      _ = u := one_mul u
  · have a1 : 𝔟 ^ (-(0.04 : ℝ)) ≤ 𝔟 ^ (-(0.03 : ℝ)) * 𝔟 ^ (-(9e-6 : ℝ)) := by
      rw [← Real.rpow_add h𝔟]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)
    have a2 : CL * 𝔟 ^ (-(0.03 : ℝ)) ≤ 1 := by
      have := mul_pos (mul_pos hb hCL) (hpp (-(0.03 : ℝ)))
      linarith
    calc (kk : ℝ) ≤ CL * u * (𝔟 ^ (-(0.03 : ℝ)) * 𝔟 ^ (-(9e-6 : ℝ))) :=
          hk.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
      _ = (CL * 𝔟 ^ (-(0.03 : ℝ))) * (u * 𝔟 ^ (-(9e-6 : ℝ))) := by ring
      _ ≤ 1 * (u * 𝔟 ^ (-(9e-6 : ℝ))) :=
          mul_le_mul_of_nonneg_right a2 (mul_nonneg hu0.le (hpp _).le)
      _ = _ := one_mul _
  all_goals
    have hf : Cc * Λ ^ 10 * 𝔟 ^ (6 * aExp) ≤ 𝔟 ^ alExp / 4 := by
      have a1 : Λ ^ 10 * 𝔟 ^ (6 * aExp) ≤ 𝔟 ^ (-(8e-7 : ℝ)) * 𝔟 ^ alExp := by
        refine (mul_le_mul_of_nonneg_right (hpow 10 1e-7 (by norm_num)) (hpp _).le).trans ?_
        rw [← Real.rpow_add h𝔟, ← Real.rpow_add h𝔟]
        exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [aExp, alExp])
      have a2 := mul_le_mul_of_nonneg_left a1 hCc
      have a3 := mul_le_mul_of_nonneg_right h6 (hpp alExp).le
      linarith
  · have a1 : 4 * (2 * Cdir + 2) ≤ 𝔟 ^ alExp := by
      rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, div_le_one (hpp _)] at h7
      exact h7
    linarith
  · have a1 : 𝔟 ^ alExp ≤ 𝔟 := by
      conv_rhs => rw [← Real.rpow_one 𝔟]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [alExp])
    rw [hexp2, inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith
  · have a1 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
    have a2 : dExp * Real.log 𝔟 ≤ 1 * Real.log 𝔟 :=
      mul_le_mul_of_nonneg_right (by norm_num [dExp]) a1
    linarith

end Rows

/-! ### Unions, norms and the recursion of the fourth constants -/

section Aux

/-- The failure bounds of finitely many events add up. -/
private theorem edgeLists_jfb_iUnion {Ω ι : Type} [Fintype ι] {F : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {A : ι → Set Ω} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, Return.JointFailureBound P F (A i) (r i)) :
    Return.JointFailureBound P F (⋃ i, A i) (∑ i, r i) := by
  intro E hE
  rw [Set.inter_iUnion, ENNReal.ofReal_sum_of_nonneg fun i _ => hr i, Finset.sum_mul]
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => h i E hE)

variable {l : ℕ} [NeZero l] {kk : ℕ}

omit [NeZero l] in
/-- Columns of probability densities have square norm at most their number. -/
private theorem edgeLists_col_norm {S₀ : Matrix (Site l) (Fin kk) ℝ} (hS0 : ∀ x i, 0 ≤ S₀ x i)
    [NeZero l] (hS1 : ∀ i, ∑ x, S₀ x i = 1) (w : Fin kk → ℝ) :
    ∑ x, (S₀ *ᵥ w) x ^ 2 ≤ kk * ∑ i, w i ^ 2 := by
  have hle : ∀ x i, S₀ x i ≤ 1 := fun x i => by
    rw [← hS1 i]
    exact Finset.single_le_sum (f := fun x => S₀ x i) (fun x _ => hS0 x i) (Finset.mem_univ x)
  have h1 : ∀ x, (S₀ *ᵥ w) x ^ 2 ≤ kk * ∑ i, S₀ x i * w i ^ 2 := fun x => by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (S₀ x i))
      (fun i => Real.sqrt (S₀ x i) * w i)
    have h3 : ∀ i, Real.sqrt (S₀ x i) * (Real.sqrt (S₀ x i) * w i) = S₀ x i * w i := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (hS0 x i)]
    have h4 : ∀ i, (Real.sqrt (S₀ x i) * w i) ^ 2 = S₀ x i * w i ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (hS0 x i)]
    simp only [h3, h4, Real.sq_sqrt (hS0 x _)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun i _ => mul_nonneg (hS0 x i) (sq_nonneg _)))
    calc ∑ i, S₀ x i ≤ ∑ _i : Fin kk, (1 : ℝ) := Finset.sum_le_sum fun i _ => hle x i
      _ = kk := by simp
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, hS1, one_mul]

omit [NeZero l] in
/-- The square norm of a source of a list of probability densities. -/
private theorem edgeLists_src_norm [NeZero l] {S₀ : Matrix (Site l) (Fin kk) ℝ}
    (hS0 : ∀ x i, 0 ≤ S₀ x i) (hS1 : ∀ i, ∑ x, S₀ x i = 1) {b u : ℝ} (hbu : b * kk ≤ u)
    {q : Src l kk} (hq : ListSrc S₀ b q) (v : Fin kk → ℝ) :
    ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ u * ∑ i, v i ^ 2 := by
  obtain ⟨-, B, h1, -, h2⟩ := hq
  rw [h1, ← mulVec_mulVec]
  have h3 := mul_le_mul_of_nonneg_left (h2 v) (Nat.cast_nonneg (α := ℝ) kk)
  have h4 := mul_le_mul_of_nonneg_right hbu
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i))
  have h5 := edgeLists_col_norm hS0 hS1 (B *ᵥ v)
  linarith

/-- The fourth constants after the join `i_*` (§20.2 [sub:closure-4]): the bound (20.4) [eq:L5] at
the end of a stage of length `g_i`, then the factor `1.1` and the term `1` of the join. -/
def edgeLists_f (Cdir f₀ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => f₀
  | i + 1 => 1.1 * (Real.exp (-(g i / 2)) * edgeLists_f Cdir f₀ g i + Cdir) + 1

/-- The fourth constants are nonnegative and follow `lists_recurrence`. -/
private theorem edgeLists_f_le {Cdir f₀ : ℝ} {g : ℕ → ℝ} (hC : 0 ≤ Cdir) (hf : 0 ≤ f₀)
    (hg : ∀ i, 3 ≤ g i) (i : ℕ) : 0 ≤ edgeLists_f Cdir f₀ g i ∧ edgeLists_f Cdir f₀ g i ≤
      Real.exp (-((∑ i' ∈ Finset.range i, g i') / 3)) * f₀ + (2 * Cdir + 2) := by
  have h0 : ∀ i, 0 ≤ edgeLists_f Cdir f₀ g i := fun i => by
    induction i with
    | zero => exact hf
    | succ i ih => unfold edgeLists_f; positivity
  exact ⟨h0 i, (lists_recurrence (f := edgeLists_f Cdir f₀ g) (b := fun _ => 0) (ε := 0) hC le_rfl
    h0 hg (fun j => by rw [edgeLists_f]) (fun _ => by simp) i).1⟩

end Aux

/-! ### One list along the warm stage -/

section One

/-- The first join from the time `51 log u` on, and the number of stages (§20.2
[sub:closure-4]). -/
private theorem edgeLists_first {n N : ℕ} {g : GridNodes n} {k : ℕ → ℕ} {L₀ u 𝔟 : ℝ} (hL₀ : 3 ≤ L₀)
    (hL : 2 * L₀ ≤ Real.log u)
    (hb : dExp * Real.log 𝔟 < 51 * Real.log u) (hb0 : 0 ≤ dExp * Real.log 𝔟)
    (hdiv : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k) :
    ∃ js : ℕ, 1 ≤ js ∧ js < N ∧ 51 * Real.log u ≤ gridTime g (k js) ∧
      gridTime g (k js) ≤ 52 * Real.log u ∧ ∀ j ≤ N, (j : ℝ) ≤ 20 * Real.log u := by
  classical
  obtain ⟨hk, -, h0, hN, hlen⟩ := hdiv
  have hex : ∃ j, 51 * Real.log u ≤ gridTime g (k j) := ⟨N, by rw [hN]; linarith⟩
  obtain ⟨js, hjs⟩ : ∃ js, js = Nat.find hex := ⟨_, rfl⟩
  have h1 : 51 * Real.log u ≤ gridTime g (k js) := hjs ▸ Nat.find_spec hex
  have h2 : ∀ j < js, gridTime g (k j) < 51 * Real.log u := fun j hj =>
    not_le.1 (Nat.find_min hex (hjs ▸ hj))
  have h3 : js ≤ N := hjs ▸ Nat.find_min' hex (by rw [hN]; linarith)
  have h4 : 1 ≤ js := by
    rcases Nat.eq_zero_or_pos js with h | h
    · rw [h, h0] at h1; linarith
    · exact h
  have h5 : gridTime g (k js) ≤ 52 * Real.log u := by
    have h6 := (hlen (js - 1) (by omega)).2
    have h7 := h2 (js - 1) (by omega)
    rw [Nat.sub_add_cancel h4] at h6
    linarith
  refine ⟨js, h4, lt_of_le_of_ne h3 fun h => ?_, h1, h5, fun j hj => ?_⟩
  · rw [h, hN] at h5; linarith
  · have h6 : ∀ j ≤ N, 3 * (j : ℝ) ≤ gridTime g (k j) := fun j => by
      induction j with
      | zero => intro _; rw [h0]; simpa using hb0
      | succ j ih =>
        intro hj
        have a1 := ih (by omega)
        have a2 := (hlen j (by omega)).1
        push_cast
        linarith
    have h7 := h6 j hj
    have h8 : gridTime g (k j) ≤ gridTime g (k N) := stb_time_mono g (hk.monotone hj)
    rw [hN] at h8
    linarith

/-- The statement for one list (§19 [sec:primary], §20.2 [sub:closure-4]): a failure set of the
first piece, tests that read the corrections causally, the failure bound of every stage on the
histories with the bounds of Proposition 19 [pr:warm], and the output (20.5) [eq:L6]. -/
private theorem edgeLists_one (hd : EdgeDirStmt) (Bs CP Cx B₀ c₀ C₀ cf Ca Ab aρ CL b cS L₀ : ℝ)
    (hBs : 0 < Bs) (hCP : 0 < CP) (hB₀ : 40 < B₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hcf : 0 < cf)
    (hCa : 0 < Ca) (hAb : 1 ≤ Ab) (haρ : 19 ≤ aρ) (hCL : 0 < CL) (hb : 0 < b) (hcS : 0 < cS)
    (hL₀ : 3 ≤ L₀) : ∀ C aS bS Cc ϑ : ℝ, 0 < aS → 0 < bS → bS < 1 → 0 < ϑ →
    ∃ cd Cw Ag u₀ : ℝ, 0 < cd ∧ 0 < Cw ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (l : ℕ) [NeZero l] (E Cf : ℝ) (m : ℂ), |E| ≤ 4 →
    BasePt Ab B₀ u γ 𝔟 l E m → 1 / 8 ≤ m.im → m.im ≤ 1 / 2 → RootPt c₀ C₀ u m →
    FrameSymbol l u γ E m cf Cf →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), g.MeshCond ((l : ℝ) ^ 2) Ag →
    IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k →
    ∀ (kk : ℕ) (S₀ : Matrix (Site l) (Fin kk) ℝ) (q₀ : Src l kk), 1 ≤ kk →
    (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) → (∀ x i, 0 ≤ S₀ x i) → (∀ i, ∑ x, S₀ x i = 1) →
    ListSrc S₀ b q₀ →
    srcGram (clData (l := l) E u γ m.im (0, 0) (fun _ => m)) q₀.1 = q₀.2 →
    listF (clData (l := l) E u γ m.im (0, 0) (fun _ => m)) q₀.1 ≤
      b * kk ^ 2 * (1 + Real.log u) ^ 5 / u →
    cS * (kk / Real.log (2 + kk)) ≤ (q₀.2.rank : ℝ) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Clean : Set (GridSpace (Site l) n Ωs) :=
      {ω | ∀ i ≤ k 0, EdgeCleanAt E u γ 𝔟 ρ Ca m g ω i}
    let Pot : ℕ → Set (GridSpace (Site l) n Ωs) := fun j =>
      {ω | ∀ i, k j ≤ i → i ≤ k (j + 1) → ∀ x, |gridX g γ (k (j + 1)) ω x - gridX g γ i ω x| ≤ 1}
    ∃ (Fail : Set (GridSpace (Site l) n Ωs))
      (T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs)), MeasurableSet[gridPast (k 0)] Fail ∧
      (gridMeasure P).real (Clean ∩ Fail) ≤ Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) ∧
      TestCausalE T ∧
    ∀ (κc : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
      (Cm : ℕ → ℝ),
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E u γ 𝔟 ρ m g c k ω j)) →
    (∀ j ω, j ≤ N → CellGeom (stagePre' E u γ 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
    let Sets : ℕ → Set (GridSpace (Site l) n Ωs) := fun J =>
      {ω | TwPrefix' E u γ 𝔟 ρ Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k Fam Mo Cm J ω ∧
        LateMixed E u γ 𝔟 ρ Cx m g c k J ω}
    (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T (stageCorrE' c) j)) ∧
    (∀ j < N, ∀ H : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast (k j)] H →
      (∀ ω ∈ H, ω ∈ Clean ∧ ω ∉ Fail ∧ ω ∈ Sets j ∧ (∀ j' < j, ω ∈ Pot j') ∧
        ∀ j' < j, ω ∈ T (stageCorrE' c) j') →
      Return.JointFailureBound (gridMeasure P) (gridPast (k j))
        (H ∩ {ω | ω ∈ Sets (j + 1) ∧ ω ∈ Pot j ∧ ω ∉ T (stageCorrE' c) j})
        (Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) +
          Real.exp (-(cd * (u / m.im) * 𝔟 ^ (-(4 * alExp)))))) ∧
    ∀ ω, ω ∈ Clean → ω ∉ Fail → ω ∈ Sets N → (∀ j < N, ω ∈ Pot j) →
      (∀ j < N, ω ∈ T (stageCorrE' c) j) →
      RootState (stageData' E u γ 𝔟 ρ m g c k ω (k N)) ∧
        ListOut (stageData' E u γ 𝔟 ρ m g c k ω (k N)) S₀ (cS / 2) Cw := by
  intro C aS bS Cc ϑ haS hbS hb1 hϑ
  obtain ⟨Cst, hCst, hpath⟩ := edgeLists_path Bs CP Cx hBs hCP
  obtain ⟨C₂, hC₂, hpath⟩ := hpath Ab B₀ c₀ C₀ cf hAb hB₀ hc₀ hC₀ hcf
  obtain ⟨u₁, hpath⟩ := hpath C aS bS Cc ϑ haS hbS hb1 hϑ
  obtain ⟨Cdir, hCdir, hd⟩ := hd Cst hCst
  obtain ⟨cd, Ag₁, u₂, hcd, hd⟩ := hd c₀ C₀ Ab B₀ aρ L₀ hc₀ hC₀ hAb (by linarith) haρ (by linarith)
  obtain ⟨Cs₁, Ag₂, u₃, hCs₁, hfirst⟩ := listStage_first Ca CL (1 / 8) Ab B₀ aρ b hCa hCL
    (by norm_num) hAb (by linarith) haρ hb
  obtain ⟨Cs₂, Ag₃, u₄, hCs₂, hstage⟩ := listStage_test C₂ CL (1 / 8) Ab B₀ aρ L₀ (2 * b) hC₂ hCL
    (by norm_num) hAb (by linarith) haρ hL₀ (by linarith)
  obtain ⟨Cq, u₅, -, hclean⟩ := listStage_cleanState Ab Ca (1 / 8) hAb hCa (by norm_num)
  obtain ⟨CJ, u₆, hCJ, hjoin⟩ := listJoin_stage C₂ Ab (2 * b) hC₂ hAb (by linarith)
  obtain ⟨Ck, u₇, hCk, hcut⟩ := listSphere_cut Cst (2 * B₀ + 1) hCst (by linarith)
  obtain ⟨u₈, hsj⟩ := listSphere_join Cst (2 * B₀ + 1) C₂ Ab hCst (by linarith) hC₂ hAb
  obtain ⟨u₉, hpar⟩ := edgeLists_params CJ (max Cs₁ Cs₂) Ck C₂ b cS b CL Ab Cdir L₀ hCJ.le
    (hCs₁.le.trans (le_max_left _ _)) (by linarith) (by linarith) hb hcS hb.le hCL hAb
  refine ⟨cd, max (2 * b) (4 * (2 * Cdir + 3)), max (max Ag₁ Ag₂) Ag₃,
    max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) (max (max u₇ u₈) u₉)), hcd,
    lt_max_of_lt_left (by linarith), ?_⟩
  intro u γ 𝔟 hu l _ E Cf m hE hbp hY8 hY2 hRP hFS n Ωs _ P _ g N k hg hdiv kk S₀ q₀ hkk hkkL hS0
    hS1 hq₀ hq₀G hq₀F hq₀r ρ Clean Pot
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, ⟨g7, g8⟩, g9⟩ := hu
  obtain ⟨hγ, hγu, h𝔟, h𝔟2, hub, hle, hl63, hlB, hm⟩ := id hbp
  obtain ⟨hu2, hΛ2, hΛL, ⟨hδ, hδ1⟩, hBj, hloss, hlen0, hfcap, hflast, hs051⟩ :=
    hpar u 𝔟 g9 h𝔟 h𝔟2 hub
  obtain ⟨hF0, hku, hkd⟩ := hlen0 kk hkkL
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hn) (by linarith : 0 ≤ Ab)
    linarith
  -- the mesh
  have hl1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l))
  have hmesh : ∀ A' : ℝ, A' ≤ max (max Ag₁ Ag₂) Ag₃ → g.MeshCond ((l : ℝ) ^ 2) A' := fun A' hA' =>
    le_trans hg (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith))
  have hg1 := hmesh Ag₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hg2 := hmesh Ag₂ ((le_max_right _ _).trans (le_max_left _ _))
  have hg3 := hmesh Ag₃ (le_max_right _ _)
  have hs00 : 0 ≤ dExp * Real.log 𝔟 := mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟1.le)
  obtain ⟨js, hjs1, hjsN, hjst, hjst', hcount⟩ := edgeLists_first hL₀ hΛL hs051 hs00 hdiv
  obtain ⟨hk, hkN, hs0, hsN, hlen⟩ := id hdiv
  have hkj : ∀ j ≤ N, k j ≤ n := fun j hj => (hk.monotone hj).trans hkN
  -- the fourth constants
  obtain ⟨f₀, hf₀⟩ : ∃ f₀, f₀ = Ck * Real.log u ^ 10 * 𝔟 ^ (6 * aExp) := ⟨_, rfl⟩
  have hf₀0 : 0 ≤ f₀ := by
    rw [hf₀]
    have := Real.rpow_nonneg h𝔟.le (6 * aExp)
    positivity
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun i => if js + i < N then
      gridTime g (k (js + i + 1)) - gridTime g (k (js + i)) else 3 := ⟨_, rfl⟩
  have hG3 : ∀ i, 3 ≤ G i := fun i => by
    rw [hG]
    by_cases h : js + i < N
    · simp only [h, ite_true]; exact hL₀.trans (hlen _ h).1
    · simp only [h, ite_false]; exact le_rfl
  have hGsum : ∀ i, js + i ≤ N → ∑ i' ∈ Finset.range i, G i' =
      gridTime g (k (js + i)) - gridTime g (k js) := fun i hi => by
    have h0 := Finset.sum_range_sub (fun i => gridTime g (k (js + i))) i
    simp only [Nat.add_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i' hi' => ?_
    have h : js + i' < N := by have := Finset.mem_range.1 hi'; omega
    rw [hG]
    simp only [h, ite_true]
    rfl
  obtain ⟨f, hf⟩ : ∃ f, f = edgeLists_f Cdir f₀ G := ⟨_, rfl⟩
  have hfle := fun i => edgeLists_f_le (Cdir := Cdir) (f₀ := f₀) (by linarith) hf₀0 hG3 i
  rw [← hf] at hfle
  have hfcap' : ∀ i, f i ≤ 𝔟 ^ alExp / 2 := fun i => by
    refine (hfle i).2.trans (le_trans ?_ hfcap)
    have h1 : 0 ≤ ∑ i' ∈ Finset.range i, G i' :=
      Finset.sum_nonneg fun i' _ => by linarith [hG3 i']
    have h2 : Real.exp (-((∑ i' ∈ Finset.range i, G i') / 3)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have := mul_le_mul_of_nonneg_right h2 hf₀0
    rw [← hf₀]
    linarith
  have hfN : f (N - js) ≤ 2 * Cdir + 3 := by
    refine (hfle _).2.trans ?_
    have h1 : js + (N - js) = N := by omega
    have h2 : Real.exp (-((∑ i' ∈ Finset.range (N - js), G i') / 3)) ≤
        Real.exp (-(2 * Real.log u)) := by
      rw [hGsum _ h1.le, h1, hsN]
      exact Real.exp_le_exp.2 (by linarith)
    have := mul_le_mul_of_nonneg_right h2 hf₀0
    rw [← hf₀] at hflast
    linarith
  -- the first piece
  have hfst := hfirst u γ 𝔟 g3 l E m hE hbp hY8 (by linarith) n Ωs P g (k 0) hg2
    (hkj 0 (Nat.zero_le _)) hs0 kk S₀ q₀ hkk hkkL hS0 hS1 hq₀ hq₀G (hq₀F.trans hF0)
  refine ⟨_, edgeLists_test (Ωs := Ωs) E u γ 𝔟 ρ Cs₂ Cdir f m g k js N q₀, hfst.1, hfst.2,
    edgeLists_test_causal E u γ 𝔟 ρ Cs₂ Cdir f m g js q₀ hk N, ?_⟩
  intro κc c Fam Mo Cm hΦ hV hA hGm Sets
  have hs := stageCorrE'_isSymm c
  have hE' : CorrAdapted k (stageCorrE' c) := ⟨hs, fun j => stageCorrE'_measurable k c hΦ hV j⟩
  have hp := hpath u γ 𝔟 g1 l E Cf m hE hbp hY8 hY2 hRP hFS n Ωs g N k hk hkN hs0 hsN P κc ρ c Fam
    Mo Cm hA hGm
  have hOKdef : ∀ j < N, ∀ H : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast (k j)] H →
      MeasurableSet[gridPast (k j)] (H ∩ {ω |
        edgeLists_ok u (f (j - js)) (edgeDs E u γ 𝔟 ρ m g (stageCorrE' c) k ω j 0)
          (edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j)}) := fun j _ H hH => by
    obtain ⟨m₀, β₀, h⟩ := edgeLists_ds_ok E u γ 𝔟 ρ m g (stageCorrE' c) k j hk hE' (Nat.zero_le _)
    have h1 := edgeLists_src_meas E u γ 𝔟 ρ m g js q₀ hk hE' j
    rw [Nat.add_zero] at h
    refine hH.inter ?_
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
    exact edgeLists_ok_meas h h1 u _
  -- the sources along the joins
  have hinv : ∀ J ≤ N, ∀ ω, ω ∈ Clean → ω ∉ {ω | ¬ listTest Cs₁ u 𝔟
        (fun i => edgeDk E u γ ρ m g ω i) q₀ (k 0)} → ω ∈ Sets J →
      (js ≤ J → EdgeEndState (stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω (k js)) Cst (2 * B₀ + 1)
        u 𝔟) → (∀ j' < J, ω ∈ Pot j') →
      (∀ j' < J, ω ∈ edgeLists_test E u γ 𝔟 ρ Cs₂ Cdir f m g k js N q₀ (stageCorrE' c) j') →
      ∀ j ≤ J, ListSrc S₀ (2 * b) (edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j) ∧
        srcGram (stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω (k j))
          (edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j).1 =
          (edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j).2 ∧
        cS / 2 * (kk / Real.log (2 + kk)) ≤
          ((edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j).2.rank : ℝ) ∧
        (j < js → listF (stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω (k j))
          (edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j).1 ≤ listCap kk 𝔟 / 4) ∧
        (js ≤ j → DirFourth (stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω (k j)) (f (j - js))
          (edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j)) := by
    intro J hJN ω hωC hωF hωS hωE hωP hωT
    obtain ⟨F1, F2, F3, -⟩ := hp J hJN ω hωS.1 hωS.2
    have hz : 0 < 𝔟 ^ (-(bsExp / 2)) := Real.rpow_pos_of_pos h𝔟 _
    have hz1 : 0 < 𝔟 ^ (-alExp) := Real.rpow_pos_of_pos h𝔟 _
    have hΛ3 : 0 < Real.log u ^ 3 := by positivity
    have hC₂0 : 0 < C₂ := by linarith
    have hCk0 : 0 < Ck := by linarith
    have hpre0 := (edgeStart_pre E u γ 𝔟 ρ m g (stageCorrE' c) k ω).1
    have hJ' : ∀ (d d' : RespData l) (q : Src l kk) (b' : ℝ), SrcJoinOK d d' 𝔟 C₂ → 0 ≤ b' →
        b' ≤ 2 * b → ListSrc S₀ b' q → (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤
          Real.log u ^ (-4 : ℤ) * ∑ j, (q.2 *ᵥ v) j ^ 2) → listF d q.1 ≤ listCap kk 𝔟 / 8 →
        ListSrc S₀ (b' * (1 + CJ * Real.log u ^ (-4 : ℤ))) (srcJoin (𝔟 ^ (bsExp / 2)) d d' q) ∧
          srcGram d' (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).1 =
            (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).2 ∧
          listF d' (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).1 ≤ listCap kk 𝔟 / 4 ∧
          (q.2.rank : ℝ) - CJ * kk * 𝔟 ^ (-(bsExp / 2)) ≤
            (srcJoin (𝔟 ^ (bsExp / 2)) d d' q).2.rank :=
      fun d d' q b' h1 h2 h3 h4 h5 h6 =>
        hjoin u 𝔟 g6 h𝔟 hub l kk d d' S₀ q b' hkk h1 hS0 hS1 h2 h3 h4 h5 h6
    -- the first piece and the join at `s₀`
    have hfT : listTest Cs₁ u 𝔟 (fun i => edgeDk E u γ ρ m g ω i) q₀ (k 0) := by
      by_contra h
      exact hωF h
    have h0A := edgeLists_stepA hδ hδ1 hJ' (ds := fun i => edgeDk E u γ ρ m g ω i) (r := k 0)
      (d' := stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω (k 0)) (Cs := Cs₁) (b := b)
      (fun i hi => (hclean u γ 𝔟 g5 hγ h𝔟 h𝔟2 hub l E ρ m hY8 n Ωs g ω i
        (hs0 ▸ stb_time_mono g hi) (hωC i hi)).1)
      (hpre0 ▸ F1 0 (Nat.zero_le _)) hb.le (by linarith) hq₀ hfT
    obtain ⟨w, hw⟩ : ∃ w, w = max Cs₁ Cs₂ * Real.log u ^ (-4 : ℤ) +
      (CJ + 4 * C₂ * (2 * b)) * 𝔟 ^ (-(bsExp / 2)) := ⟨_, rfl⟩
    have hw0 : 0 ≤ 4 * C₂ * (2 * b) * 𝔟 ^ (-(bsExp / 2)) := by positivity
    have hw1 : max Cs₁ Cs₂ * Real.log u ^ (-4 : ℤ) + CJ * 𝔟 ^ (-(bsExp / 2)) ≤ w := by
      rw [hw]; linarith
    have hw2 : 4 * C₂ * (2 * b) * 𝔟 ^ (-(bsExp / 2)) ≤ w := by
      have h1 : 0 ≤ max Cs₁ Cs₂ * Real.log u ^ (-4 : ℤ) :=
        mul_nonneg (hCs₁.le.trans (le_max_left _ _)) hδ.le
      have h2 : 0 ≤ CJ * 𝔟 ^ (-(bsExp / 2)) := by positivity
      rw [hw]; linarith
    have hkk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    have hw3 : (Cs₁ * Real.log u ^ (-4 : ℤ) + CJ * 𝔟 ^ (-(bsExp / 2))) * kk ≤ w * kk := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hw1) hkk0
      have := mul_le_mul_of_nonneg_right (le_max_left Cs₁ Cs₂) hδ.le
      linarith
    obtain ⟨ε, hε⟩ : ∃ ε, ε = CJ * Real.log u ^ (-4 : ℤ) + 8 * 𝔟 ^ (-alExp) := ⟨_, rfl⟩
    have hε1 : CJ * Real.log u ^ (-4 : ℤ) ≤ ε := by rw [hε]; linarith
    have hε2 : 8 * 𝔟 ^ (-alExp) ≤ ε := by
      have : 0 ≤ CJ * Real.log u ^ (-4 : ℤ) := mul_nonneg hCJ.le hδ.le
      rw [hε]; linarith
    have hstep := edgeLists_steps (S₀ := S₀) (u := u) (𝔟 := 𝔟) (C₁ := C₂) (CJ := CJ) (Cst := Cst)
      (P := 2 * B₀ + 1) (Cc := Ck) (Cs := max Cs₁ Cs₂) (Cdir := Cdir) (b₀ := b) (b₁ := 2 * b)
      (ε := ε) (w := w) (w' := Ck * (2 * b) / Real.log u ^ 3) (R := q₀.2.rank) hδ hδ1
      (by linarith) hb.le (by linarith) h𝔟 hC₂0.le hCk0.le (by linarith) hJ'
      (fun d q b' h1 h2 h3 h4 => hcut u 𝔟 g7 h𝔟1.le l d h1 kk S₀ b' q h2 hS0 hS1 h3 h4)
      (fun d d' q b' f' h1 h2 h3 h4 h5 h6 h7 =>
        hsj u 𝔟 g8 h𝔟 h𝔟2 hub l d d' h1 h2 kk S₀ b' f' q h3 h4 hS0 hS1 h5 h6 h7)
      hε1 hε2 hw1 hw2 le_rfl
      (Pre := stagePreE E u γ 𝔟 ρ m g (stageCorrE' c) k ω)
      (Post := fun j => stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω (k j))
      (ds := edgeDs E u γ 𝔟 ρ m g (stageCorrE' c) k ω) (r := fun j => k (j + 1) - k j)
      (t := fun j i => gridTime g (k j + i) - gridTime g (k j)) (f := f)
      (src := edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω) (js := js) hjs1 (J := J)
      (fun j hj => by
        rw [hε]; exact hBj j ((hcount j (hj.trans hJN)).trans (by linarith)))
      (by
        obtain ⟨a1, a2, a3, a4⟩ := h0A
        rw [← hpre0] at a1 a2 a3 a4
        refine ⟨edgeLists_listSrc_mono ?_ a1, a2, a3, le_trans (by linarith) a4⟩
        exact mul_le_mul_of_nonneg_left (by linarith) hb.le)
      (fun j => rfl) F1 hωE
      (fun j hj hj' => by
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h1 := F3 j (by omega)
          (hjst.trans (stb_time_mono g (hk.monotone (by omega : js ≤ j)))) (hωP j (by omega)) _
          le_rfl
        rwa [edgeLists_ds_end] at h1)
      (fun j hj _ i hi => (F2 j hj i hi).1)
      (fun j => edgeLists_ds_end E u γ 𝔟 ρ m g (stageCorrE' c) k j ω)
      (fun j hj hj' => by
        obtain ⟨a1, a2, a3⟩ := (hωT j hj (by omega)).1 hj'
        refine ⟨a1, a2, a3.trans ?_⟩
        have h1 := mul_le_mul_of_nonneg_right (le_max_right Cs₁ Cs₂)
          (mul_nonneg hkk0 hδ.le)
        linarith)
      (fun j hj hj' => (hωT j hj (by omega)).2 hj')
      (fun i => (hfle i).1) (by rw [hf, edgeLists_f, hf₀])
      (fun i hi => by
        have h1 : k (js + i) + (k (js + i + 1) - k (js + i)) = k (js + i + 1) :=
          Nat.add_sub_cancel' (hk.monotone (Nat.le_succ _))
        have h2 : js + i < N := by omega
        simp only [h1]
        rw [hf, edgeLists_f, hG]
        simp only [h2, ite_true])
    intro j hj
    obtain ⟨b1, b2, b3, b4, b5⟩ := hstep j hj
    have hjc : (j : ℝ) ≤ 20 * Real.log u + 1 := (hcount j (hj.trans hJN)).trans (by linarith)
    refine ⟨edgeLists_listSrc_mono (by rw [hε]; exact hBj j hjc) b1, b2, le_trans ?_ b3, b4, b5⟩
    have h1 := hloss j kk hjc hkkL
    rw [← hw] at h1
    have h2 : (if js ≤ j then Ck * (2 * b) / Real.log u ^ 3 * (kk : ℝ) else 0) ≤
        Ck * (2 * b) / Real.log u ^ 3 * kk := by
      split_ifs
      · exact le_rfl
      · positivity
    linarith
  -- the measurability of the tests
  have hLT := fun (j : ℕ) (hj : j < N) (H : Set (GridSpace (Site l) n Ωs))
      (hH : MeasurableSet[gridPast (k j)] H) =>
    hstage u γ 𝔟 g4 l E m hE hbp hY8 (by linarith) n Ωs P g N k hg3 hdiv (stageCorrE' c) hE' kk j S₀
      (fun ω => edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j) H hkk hkkL hS0 hS1 hj
      (edgeLists_src_meas E u γ 𝔟 ρ m g js q₀ hk hE' j) hH
  refine ⟨fun j hj => ?_, fun j hj H hH hHs => ?_, fun ω hωC hωF hωS hωP hωT => ?_⟩
  · by_cases h : j < js
    · have h1 := (hLT j hj ∅ (@MeasurableSet.empty _ (gridPast (k j)))
        fun ω h => absurd h (Set.notMem_empty ω)).1
      have h2 : ¬ js ≤ j := not_le.2 h
      simpa only [edgeLists_test, hj, h, h2, true_imp_iff, false_imp_iff, and_true] using h1
    · have h1 := edgeLists_dir_meas E u γ 𝔟 ρ Cdir m g js q₀ hk hE' (f (j - js)) j
      have h2 : js ≤ j := not_lt.1 h
      simpa only [edgeLists_test, hj, h, h2, true_imp_iff, false_imp_iff, true_and] using h1
  · -- the rejection
    have he1 := (Real.exp_pos (-(kk * 𝔟 ^ (dExp / 80000)))).le
    have he2 := (Real.exp_pos (-(cd * (u / m.im) * 𝔟 ^ (-(4 * alExp))))).le
    by_cases h : j < js
    · have h1 := (hLT j hj H hH fun ω hω => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hHs ω hω
        obtain ⟨b1, b2, -, b4, -⟩ := hinv j hj.le ω a1 a2 a3 (fun h' => absurd h' (by omega)) a4 a5
          j le_rfl
        have b6 := b4 h
        rw [← edgeLists_ds_zero E u γ 𝔟 ρ m g (stageCorrE' c) k j hk] at b2 b6
        exact ⟨b1, b2, b6⟩).2
      refine stb_jfb_le (by linarith) (stb_jfb_mono ?_ h1)
      rintro ω ⟨hω, h2, h3, h4⟩
      refine ⟨hω, (hp (j + 1) hj ω h2.1 h2.2).2.1 j (Nat.lt_succ_self j), fun h5 => h4 fun _ => ?_⟩
      exact ⟨fun _ => h5, fun h' => absurd h' (by omega)⟩
    · have h2 : js ≤ j := not_lt.1 h
      have h1 := hd u γ 𝔟 g2 l E m n Ωs P g N k hE hbp hRP hg1 hdiv κc c hΦ hV kk j
        (fun ω => edgeLists_src E u γ 𝔟 ρ m g k js q₀ (stageCorrE' c) ω j) (f (j - js)) _ hkk hkd hj
        (edgeLists_src_meas E u γ 𝔟 ρ m g js q₀ hk hE' j) (hfle _).1 (hfcap' _)
        (hOKdef j hj H hH) (fun ω hω => hω.2)
      refine stb_jfb_le (by linarith) (stb_jfb_mono ?_ h1)
      rintro ω ⟨hω, h3, h4, h5⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := hHs ω hω
      have hE3 : ∀ j' < j + 1, js ≤ j' → ∀ i ≤ k (j' + 1) - k j',
          EdgeEndState (edgeDs E u γ 𝔟 ρ m g (stageCorrE' c) k ω j' i) Cst (2 * B₀ + 1) u 𝔟 :=
        fun j' hj' h6 => (hp (j + 1) hj ω h3.1 h3.2).2.2.1 j' hj'
          (hjst.trans (stb_time_mono g (hk.monotone h6)))
          (by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h7 | h7
            · exact a4 j' h7
            · exact h7 ▸ h4)
      refine ⟨⟨hω, ?_⟩, hE3 j (Nat.lt_succ_self j) h2, fun h6 => h5 fun _ => ?_⟩
      · obtain ⟨b1, b2, -, -, b5⟩ := hinv j hj.le ω a1 a2 a3 (fun _ => by
          have := hE3 js (by omega) le_rfl 0 (Nat.zero_le _)
          rwa [edgeLists_ds_zero E u γ 𝔟 ρ m g (stageCorrE' c) k js hk] at this) a4 a5 j le_rfl
        obtain ⟨c1, B, c2, c3, c4⟩ := id b1
        have b6 := b5 h2
        rw [← edgeLists_ds_zero E u γ 𝔟 ρ m g (stageCorrE' c) k j hk] at b2 b6
        refine ⟨c1, ?_, b2, b6, edgeLists_src_norm hS0 hS1 hku b1⟩
        rw [c2, Matrix.mul_assoc, c3]
      · exact ⟨fun h' => absurd h' h, fun _ => h6⟩
  · -- the output at `s_w`
    obtain ⟨-, -, F3, F4⟩ := hp N le_rfl ω hωS.1 hωS.2
    have hE3 := F3 js hjsN hjst (hωP js hjsN) 0 (Nat.zero_le _)
    rw [edgeLists_ds_zero E u γ 𝔟 ρ m g (stageCorrE' c) k js hk] at hE3
    obtain ⟨b1, b2, b3, -, b5⟩ := hinv N le_rfl ω hωC hωF hωS (fun _ => hE3) hωP hωT N le_rfl
    refine ⟨F4, listOut_source (edgeLists_root _ F4) (by linarith) (by linarith) b1 b2 (fun v => ?_)
      b3⟩
    exact (b5 hjsN.le v).trans (mul_le_mul_of_nonneg_right hfN (sq_nonneg _))

end One

/-- The rates of the start and of one stage (§20.2 [sub:closure-4]). -/
private theorem edgeLists_rate (D : ℝ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    3 ≤ u ∧ u ^ (-(D + 1)) + u ^ (-(D + 1)) + u ^ (-(D + 1)) ≤ u ^ (-D) ∧
      Real.exp (-(u / 4)) ≤ u ^ (-(D + 1)) := by
  obtain ⟨u₀, -, h⟩ := edgeLists_log_le 1 (4 * (D + 1)) 0 one_pos
  refine ⟨max u₀ 3, fun u hu => ?_⟩
  have h1 := h u ((le_max_left _ _).trans hu)
  have h3 : 3 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  rw [Real.rpow_one] at h1
  refine ⟨h3, ?_, ?_⟩
  · have e : u ^ (-D) = u ^ (-(D + 1)) * u := by
      conv_rhs => rw [← Real.rpow_add_one hu0.ne']
      congr 1; ring
    have h4 : 0 ≤ u ^ (-(D + 1)) := Real.rpow_nonneg hu0.le _
    rw [e]
    nlinarith
  · rw [Real.rpow_def_of_pos hu0]
    exact Real.exp_le_exp.2 (by linarith)

/-! ### The statement with the lists -/

/-- Proposition 19 [pr:warm] at the edge with the lists of §19 [sec:primary]: for every finite
family of lists with the geometry of (17.3) [eq:W3], lengths up to `C_Lu𝔟^{−.04}` and at most
`exp(C_ℓk log u)` lists of each length, given before the run, the conclusions of `EdgeSetsStmt` hold
and at `s_w = 60 log u` every list has the outputs (20.5) [eq:L6]. The start event may depend on the
family, the tests on the family and causally on the corrections. -/
def EdgeListsStmt : Prop :=
  ∀ B B₀ Cc : ℝ, 0 < B → 40 < B₀ → ∃ d₀ Bs CP : ℝ, 0 < d₀ ∧ 0 < Bs ∧ 0 < CP ∧
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ Mo : ℕ, ∃ (Cx : ℝ) (Cm Cv : ℕ → ℝ), 0 < Cx ∧
    ∀ DS aρ CF cs Cs CL Cl : ℝ, 0 < DS → 19 ≤ aρ → 0 < CF → 0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl →
    ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
    ∃ ϑ C C₁ cw Cw Ag u₀ : ℝ, 0 < ϑ ∧ 0 < C₁ ∧ 0 < cw ∧ 0 < Cw ∧
    ∀ u 𝔟 M T d : ℝ, u₀ ≤ u → EdgeParams B d₀ u M T d →
    ∀ (l : ℕ) [NeZero l] (m : ℂ), BasePt Ab B₀ u (edgeVar M T) 𝔟 l (4 - d) m →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
    (∀ i, 1 ≤ kk i ∧ (kk i : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) ∧
      PrimaryList (Real.sqrt (u / M)) u cs Cs (S₀ i)) →
    (∀ k : ℕ, (Nat.card {i // kk i = k} : ℝ) ≤ Real.exp (Cl * k * Real.log u)) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), (∀ F ∈ Fam, LipOne F) →
    distFam (l := l) ⊆ (Fam : Set (Site l → ℝ)) → (Fam.card : ℝ) ≤ (l : ℝ) ^ CF →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k →
    let γ := edgeVar M T
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∃ Start : Set (GridSpace (Site l) n Ωs), ∀ κc : Type,
    ∃ Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ → Set (GridSpace (Site l) n Ωs),
    TestCausal' Tests ∧ ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j)) →
    (∀ j ω, j ≤ N → CellGeom (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
    WarmConcl P k N Start (Tests c) (u ^ (-DS)) (u ^ (-DS))
      (fun j ω => TwPrefix' (4 - d) u γ 𝔟 ρ Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k
          (Fam : Set (Site l → ℝ)) Mo Cm j ω ∧ LateMixed (4 - d) u γ 𝔟 ρ Cx m g c k j ω ∧
        (∀ i, k 0 ≤ i → i ≤ k j → SetsAt (stageData' (4 - d) u γ 𝔟 ρ m g c k ω i) u 𝔟 C₁) ∧
        ∀ j' ≤ j, SetsAt (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j') u 𝔟 C₁)
      (fun ω => RootState (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) ∧
        SpatialEnd (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) aS bS 1 C ∧
        (∀ v' : ℕ, v' ≤ Mo → TerminalEnd (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) v' (Cv v')) ∧
        ∀ i, ListOut (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) (S₀ i) cw Cw)

/-- The lists of §19 [sec:primary] along the warm stage, from the statement with the restricted
squares and the direction test: the first piece and the charge test before `i_*`, the passage to the
uniform sphere at `i_*`, the direction test after it, and the cuts at every join. -/
theorem edgeLists_of_sets (hs : EdgeSetsStmt) (hd : EdgeDirStmt) : EdgeListsStmt := by
  classical
  intro B B₀ Cc hB hB₀
  obtain ⟨d₁, Bs, CP, hd₁, hBs, hCP, hs⟩ := hs B B₀ Cc hB hB₀
  obtain ⟨d₂, hd₂, hsrc⟩ := listStart_source B B₀ hB hB₀
  obtain ⟨d₃, cg, Cg, Ca, ϑ₁, CspF, hd₃, -, -, hCa, -, hst⟩ := warmStart_prob B B₀ hB hB₀
  obtain ⟨d₄, c₀, C₀, cf, Cf, hd₄, hc₀, hC₀, hcf, -, hfree⟩ := edgeFree_symbol B B₀ hB hB₀
  refine ⟨min (min d₁ d₂) (min (min d₃ d₄) 1), Bs, CP,
    lt_min (lt_min hd₁ hd₂) (lt_min (lt_min hd₃ hd₄) one_pos), hBs, hCP, fun Ab hAb Mo => ?_⟩
  obtain ⟨Cx, Cm, Cv, hCx, hs⟩ := hs Ab hAb Mo
  refine ⟨Cx, Cm, Cv, hCx, fun DS aρ CF cs Cs CL Cl hDS haρ hCF hcs hCs hCL hCl => ?_⟩
  obtain ⟨aS, bS, L₀s, haS, hbS, hb1, hL₀s, hs⟩ := hs (DS + 1) aρ CF (by linarith) haρ hCF
  refine ⟨aS, bS, max L₀s 3, haS, hbS, hb1, lt_max_of_lt_left hL₀s, fun L₀ hL₀ => ?_⟩
  have hL3 : 3 ≤ L₀ := (le_max_right _ _).trans hL₀
  obtain ⟨ϑ, C, C₁, Ag₁, u₁, hϑ, hC₁, hs⟩ := hs L₀ ((le_max_left _ _).trans hL₀)
  obtain ⟨cS, b, hcS, hb, hsrc⟩ := hsrc cs Cs hcs hCs
  obtain ⟨u₂, hsrc⟩ := Filter.eventually_atTop.1 hsrc
  obtain ⟨-, Ag₂, hst⟩ := hst Ab (DS + 1) aρ aS bS CF hAb (by linarith) haρ haS hbS hb1.le hCF 0
  obtain ⟨u₃, hst⟩ := Filter.eventually_atTop.1 hst
  obtain ⟨u₄, hfree⟩ := Filter.eventually_atTop.1 hfree
  obtain ⟨cd, Cw, Ag₃, u₅, hcd, hCw, hone⟩ := edgeLists_one hd Bs CP Cx B₀ c₀ C₀ cf Ca Ab aρ CL b
    cS L₀ hBs hCP hB₀ hc₀ hC₀ hcf hCa hAb haρ hCL hb hcS hL3 C aS bS Cc ϑ haS hbS hb1 hϑ
  obtain ⟨u₆, hun⟩ := lists_union Cl CL Ab cd 1 (DS + 1) hCl hCL hAb hcd one_pos
  obtain ⟨u₇, hrate⟩ := edgeLists_rate DS
  obtain ⟨u₈, hinv⟩ := listSphere_inverse Ab B₀ hAb hB₀
  refine ⟨ϑ, C, C₁, cS / 2, Cw, max (max Ag₁ Ag₂) Ag₃,
    max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) (max u₇ u₈)), hϑ, hC₁, by linarith, hCw, ?_⟩
  intro u 𝔟 M T d hu hpar l _ m hbp ι _ kk S₀ hlist hcard n Ωs _ P _ g hg Fam hF hdF hcF N k hdiv
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7, g8⟩ := hu
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := id hpar
  simp only [le_min_iff] at p3
  obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩, q5⟩ := p3
  obtain ⟨hu3, hr3, hre⟩ := hrate u g7
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨hγ, hγu, h𝔟, h𝔟2, hub, hle, hl63, hlB, hm⟩ := id hbp
  have hE : |4 - d| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  -- the free root
  obtain ⟨m', hm', hY8, hY2, hRP, hFS⟩ := hfree u g4 M T d ⟨p1, p2, q4, p4, p5, p6⟩ l hle hl63 hlB
  obtain rfl : m' = m := freeRoot_unique l (4 - d) (edgeVar M T) hγ hm' hm
  obtain ⟨m₁, -, -, hcl, hst⟩ := hst u g3 M T d ⟨p1, p2, q3, p4, p5, p6⟩ l hle hl63 hlB 𝔟 h𝔟 h𝔟2 hub
  obtain rfl : m₁ = m' :=
    freeRoot_unique l (4 - d) (edgeVar M T) hγ hcl.base.2.2.2.2.2.2.2.2 hm'
  have hY : 0 < m₁.im := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hn) (by linarith : 0 ≤ Ab)
    linarith
  -- the mesh
  have hl1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l))
  have hmesh : ∀ A' : ℝ, A' ≤ max (max Ag₁ Ag₂) Ag₃ → g.MeshCond ((l : ℝ) ^ 2) A' := fun A' hA' =>
    le_trans hg (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith))
  obtain ⟨hk, hkN, hk0, hkNt, -⟩ := id hdiv
  have hkn : ∀ j ≤ N, k j ≤ n := fun j hj => (hk.monotone hj).trans hkN
  intro γ ρ
  -- the sources at time zero, and the events and tests of the lists
  have hq := fun i => hsrc u g2 M T d ⟨p1, p2, q2, p4, p5, p6⟩ l hle hl63 hlB m₁ hm (kk i) (S₀ i)
    (hlist i).2.2
  choose q₀ hq1 hq2 hq3 hq4 using hq
  have hone := fun i => hone u γ 𝔟 g5 l (4 - d) Cf m₁ hE hbp hY8 hY2 hRP hFS n Ωs P g N k
    (hmesh Ag₃ (le_max_right _ _)) hdiv (kk i) (S₀ i) (q₀ i) (hlist i).1 (hlist i).2.1
    (hlist i).2.2.1 (hlist i).2.2.2.1 (hq1 i) (hq2 i) (hq3 i) (hq4 i)
  choose Fail Tl hF1 hF2 hT1 hT2 using hone
  -- the start event
  obtain ⟨Start, hs⟩ := hs u 𝔟 M T d g1 ⟨p1, p2, q1, p4, p5, p6⟩ l m₁ hbp n Ωs P g
    (hmesh Ag₁ ((le_max_left _ _).trans (le_max_left _ _))) Fam hF hdF hcF N k hdiv
  obtain ⟨hB1, hB2, -⟩ := hst n Ωs P g (k 0) (hkn 0 (Nat.zero_le _)) hk0
    (hmesh Ag₂ ((le_max_right _ _).trans (le_max_left _ _))) Fam ⟨hF, hdF, hcF⟩
  obtain ⟨St, hSt⟩ : ∃ St, St = edgeStart (Ωs := Ωs) (4 - d) u (edgeVar M T) 𝔟 cg
      (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS (CspF Ab B₀ (DS + 1) aρ aS bS CF 0) 0 m₁ g (k 0)
      (Fam : Set (Site l → ℝ)) ∩ startPot u (edgeVar M T) g (k 0) := ⟨_, rfl⟩
  rw [← hSt] at hB1 hB2
  have hclean : ∀ ω ∈ St, ∀ i ≤ k 0, EdgeCleanAt (4 - d) u γ 𝔟 ρ Ca m₁ g ω i := fun ω hω => by
    rw [hSt] at hω
    exact (edgeStart_node (hkn 0 (Nat.zero_le _)) hω.1).1
  have hsum := hun u 𝔟 m₁.im g6 h𝔟 h𝔟2 hub hY (by linarith) ι kk
    (fun i => ⟨(hlist i).1, (hlist i).2.1⟩) hcard
  have hp0 : 0 ≤ u ^ (-(DS + 1)) := Real.rpow_nonneg hu0.le _
  refine ⟨Start ∩ (St ∩ ⋂ i, (Fail i)ᶜ), fun κc => ?_⟩
  obtain ⟨Tests, hTc, hTw⟩ := hs κc
  obtain ⟨Pot, hPot⟩ : ∃ Pot : ℕ → Set (GridSpace (Site l) n Ωs), Pot = fun j =>
    {ω | ∀ i, k j ≤ i → i ≤ k (j + 1) → ∀ x,
      |gridX g γ (k (j + 1)) ω x - gridX g γ i ω x| ≤ 1} := ⟨_, rfl⟩
  have hinv := fun (j : ℕ) (hj : j < N) =>
    hinv u γ 𝔟 g8 l (4 - d) m₁ hbp hE hY8 (by linarith) n Ωs P g k hk j (hkn (j + 1) hj)
  refine ⟨fun c j => Tests c j ∩
    if j < N then Pot j ∩ ⋂ i, Tl i (stageCorrE' c) j else Set.univ, ?_, ?_⟩
  · intro c c' j ω h
    have h1 := hTc c c' j ω h
    have h2 := fun i => testCausal'_of_E (κ := κc) (hT1 i) c c' j ω h
    by_cases hj : j < N
    · simp only [hj, ite_true, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr h1 (and_congr Iff.rfl (forall_congr' h2))
    · simp only [hj, ite_false]
      exact and_congr h1 Iff.rfl
  intro c hΦ hV hA hG
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hTw c hΦ hV hA hG
  have hT2 := fun i => hT2 i κc c (Fam : Set (Site l → ℝ)) Mo Cm hΦ hV hA hG
  -- the measurability of the start and of the tests
  have hSm : MeasurableSet[gridPast (k 0)] (Start ∩ (St ∩ ⋂ i, (Fail i)ᶜ)) :=
    w2.inter (hB1.inter (MeasurableSet.iInter fun i => (hF1 i).compl))
  have hPm : ∀ j, MeasurableSet[gridPast (k (j + 1))] (Tests c j ∩
      if j < N then Pot j ∩ ⋂ i, Tl i (stageCorrE' c) j else Set.univ) := fun j => by
    refine (w3 j).inter ?_
    split_ifs with hj
    · refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => (hT2 i).1 j hj)
      rw [hPot]
      exact (hinv j hj).1
    · exact MeasurableSet.univ
  -- the reached histories
  have hre1 : ∀ j ≤ N, ∀ ω ∈ stageReached (Start ∩ (St ∩ ⋂ i, (Fail i)ᶜ)) (fun j => Tests c j ∩
      if j < N then Pot j ∩ ⋂ i, Tl i (stageCorrE' c) j else Set.univ) j,
      ω ∈ stageReached Start (Tests c) j ∧ ω ∈ St ∧ (∀ i, ω ∉ Fail i) ∧
        (∀ j' < j, ω ∈ Pot j') ∧ ∀ i, ∀ j' < j, ω ∈ Tl i (stageCorrE' c) j' := fun j hj ω hω => by
    obtain ⟨h1, h2⟩ := setsWarm_reached _ _ _ _ _ hω
    have h3 : ∀ j, ω ∈ stageReached (Start ∩ (St ∩ ⋂ i, (Fail i)ᶜ)) (Tests c) j →
        ω ∈ stageReached Start (Tests c) j ∧ ω ∈ St ∩ ⋂ i, (Fail i)ᶜ := fun j => by
      induction j with
      | zero => exact id
      | succ j ih => exact fun h => ⟨⟨(ih h.1).1, h.2⟩, (ih h.1).2⟩
    obtain ⟨h4, h5, h6⟩ := h3 j h1
    have h7 : ∀ j' < j, ω ∈ Pot j' ∩ ⋂ i, Tl i (stageCorrE' c) j' := fun j' hj' => by
      have hjN : j' < N := by omega
      simpa only [hjN, ite_true] using h2 j' hj'
    exact ⟨h4, h5, fun i => Set.mem_iInter.1 h6 i, fun j' hj' => (h7 j' hj').1,
      fun i j' hj' => Set.mem_iInter.1 (h7 j' hj').2 i⟩
  refine ⟨?_, hSm, hPm, fun j hj => ?_, fun j hj ω hω => w5 j hj ω (hre1 j hj ω hω).1,
    fun ω hω => ?_⟩
  · -- the probability of the start
    have hgauss : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
      unfold gridMeasure; infer_instance
    have hle0 := gridPast_le (ι := Site l) (n := n) (Ωs := Ωs) (k 0)
    have hc : ∀ A : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast (k 0)] A →
        (gridMeasure P).real Aᶜ = 1 - (gridMeasure P).real A := fun A hA =>
      probReal_compl_eq_one_sub (hle0 _ hA)
    have h1 : (Start ∩ (St ∩ ⋂ i, (Fail i)ᶜ))ᶜ ⊆ Startᶜ ∪ (Stᶜ ∪ ⋃ i,
        {ω | ∀ i ≤ k 0, EdgeCleanAt (4 - d) u γ 𝔟 ρ Ca m₁ g ω i} ∩ Fail i) := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, not_or, not_not, not_exists] at h
      exact hω ⟨h.1, h.2.1, Set.mem_iInter.2 fun i h' => h.2.2 i ⟨hclean ω h.2.1, h'⟩⟩
    have h2 := (measureReal_mono (μ := gridMeasure P) h1).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
    have h3 : (gridMeasure P).real (⋃ i,
        {ω | ∀ i ≤ k 0, EdgeCleanAt (4 - d) u γ 𝔟 ρ Ca m₁ g ω i} ∩ Fail i) ≤ u ^ (-(DS + 1)) := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => ?_).trans hsum)
      exact (hF2 i).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    rw [hc _ hSm, hc _ w2, hc _ hB1] at h2
    linarith
  · -- the rejection
    have hH := stageReached_measurable k hk.monotone hSm hPm j
    have hu1 := edgeLists_jfb_iUnion (P := gridMeasure P) (fun i => by positivity) fun i =>
      (hT2 i).2.1 j hj _ hH fun ω hω => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hre1 j hj.le ω hω
        rw [hPot] at a4
        exact ⟨hclean ω a2, a3 i, ⟨(w5 j hj.le ω a1).1, (w5 j hj.le ω a1).2.1⟩, a4, a5 i⟩
    have hu2 := stb_jfb_union hp0 (add_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun i _ => by positivity)) (w4 j hj)
      (stb_jfb_union (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => by positivity)
        (hinv j hj).2.1 hu1)
    refine stb_jfb_le (by linarith) (stb_jfb_mono ?_ hu2)
    rintro ω ⟨h1, h2⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hre1 j hj.le ω h1
    by_cases h3 : ω ∈ Tests c j
    · refine Or.inr ?_
      by_cases h4 : ω ∈ Pot j
      · refine Or.inr ?_
        have h5 : ∃ i, ω ∉ Tl i (stageCorrE' c) j := by
          by_contra h5
          push Not at h5
          refine h2 ⟨h3, ?_⟩
          simp only [hj, ite_true]
          exact ⟨h4, Set.mem_iInter.2 h5⟩
        obtain ⟨i, h5⟩ := h5
        have h6 := w5 (j + 1) hj ω ⟨a1, h3⟩
        rw [hPot] at h4
        exact Set.mem_iUnion.2 ⟨i, h1, ⟨h6.1, h6.2.1⟩, h4, h5⟩
      · rw [hPot] at h4
        exact Or.inl h4
    · exact Or.inl ⟨a1, h3⟩
  · -- the outputs at `s_w`
    obtain ⟨a1, a2, a3, a4, a5⟩ := hre1 N le_rfl ω hω
    obtain ⟨h1, h2⟩ := w6 ω a1
    obtain ⟨h3, h4, -⟩ := w5 N le_rfl ω a1
    rw [hPot] at a4
    refine ⟨?_, h1, h2, fun i => ((hT2 i).2.2 ω (hclean ω a2) (a3 i) ⟨h3, h4⟩ a4 (a5 i)).2⟩
    have hD := h3.2.1 (k N) (hk.monotone (Nat.zero_le _)) le_rfl
    simp only [stageData'] at hD ⊢
    exact edgeLists_dataRoot (4 - d) u γ 𝔟 ρ m₁ g (stageCorrE'_isSymm c) hk hγ hu0 hY h𝔟1 ω
      (hk.monotone (Nat.zero_le _)) (edgeLists_y_pos h𝔟1 hϑ hD)

end AndersonEdge
