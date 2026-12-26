module

public import AndersonEdge.Response.GaussMoment

/-!
# The least singular value of a Gaussian frame, and the spectral projection

§34.2 [sub:response-2], the last step of the proof of Lemma 25 [lem:rank]: the least singular square
of `RGXZ` against the tail of the singular values of `RGX`, and the projection on the large
eigenvalues of the real Gram matrix.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The covariance trace -/

/-- Weights in `[0, 1]` of total mass at most `k` collect at most the first `k` terms of a
decreasing nonnegative family. -/
private theorem least_weights {n k : ℕ} (a w : Fin n → ℝ) (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hw : ∑ i, w i ≤ k) :
    ∑ i, a i * w i ≤ ∑ i : Fin n, if (i : ℕ) < k then a i else 0 := by
  by_cases hk : k < n
  · set s := a ⟨k, hk⟩ with hs
    have h1 : ∀ i : Fin n, a i * w i - (if (i : ℕ) < k then a i else 0) ≤
        s * w i - (if (i : ℕ) < k then s else 0) := by
      intro i
      split_ifs with hi
      · have h2 : s ≤ a i := ha (Fin.le_def.2 hi.le)
        nlinarith [hw1 i]
      · have h2 : a i ≤ s := ha (Fin.le_def.2 (not_lt.1 hi))
        simpa using mul_le_mul_of_nonneg_right h2 (hw0 i)
    have h3 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
    have h4 : ∑ i : Fin n, (if (i : ℕ) < k then s else 0) = k * s := by
      rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hk.le,
        nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h4, ← Finset.mul_sum] at h3
    have h5 : s * ∑ i, w i ≤ s * k := mul_le_mul_of_nonneg_left hw (ha0 _)
    linarith
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [ite_eq_left (i.isLt.trans_le (not_lt.1 hk))]
    exact mul_le_of_le_one_right (ha0 i) (hw1 i)

/-- The squared norms of the projections of an orthonormal family on a subspace add up to at most
its dimension. -/
private theorem least_bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (K : Submodule ℂ E) {ι : Type*} [Fintype ι] (u : ι → E)
    (hu : Orthonormal ℂ u) : ∑ i, ‖K.starProjection (u i)‖ ^ 2 ≤ Module.finrank ℂ K := by
  set e := stdOrthonormalBasis ℂ K
  have h1 : ∀ x : E, ‖K.starProjection x‖ ^ 2 = ∑ j, ‖inner ℂ x (e j : E)‖ ^ 2 := by
    intro x
    have h2 := e.sum_sq_norm_inner_right (K.orthogonalProjectionOnto x)
    rw [← Submodule.norm_coe] at h2
    rw [Submodule.starProjection_apply, ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm]
  rw [Finset.sum_congr rfl fun i _ => h1 (u i), Finset.sum_comm]
  have h3 : ∀ j, ∑ i, ‖inner ℂ (u i) (e j : E)‖ ^ 2 ≤ 1 := fun j => by
    refine (hu.sum_inner_products_le (e j : E)).trans_eq ?_
    rw [Submodule.norm_coe, e.orthonormal.1 j, one_pow]
  refine (Finset.sum_le_sum fun j _ => h3 j).trans_eq ?_
  simp

/-- The squared Hilbert–Schmidt norm in an orthonormal basis of the domain. -/
private theorem least_hsSq {ι κ m : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype m]
    (B : Matrix ι κ ℂ) (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ κ)) :
    ∑ i, ‖Matrix.toEuclideanLin B (b i)‖ ^ 2 = hsSq B := by
  have h : ∀ x : ι, ∑ i, ‖(Matrix.toEuclideanLin B (b i)) x‖ ^ 2 = ∑ j, ‖B x j‖ ^ 2 := by
    intro x
    set r : EuclideanSpace ℂ κ := WithLp.toLp 2 fun j => star (B x j) with hr
    have h1 : ∀ i, (Matrix.toEuclideanLin B (b i)) x = inner ℂ r (b i) := by
      intro i
      rw [PiLp.inner_apply]
      simp [Matrix.toLpLin_apply, mulVec, dotProduct, hr, mul_comm]
    simp only [h1]
    rw [b.sum_sq_norm_inner_left, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by simp [hr]
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm, hsSq]
  exact Finset.sum_congr rfl fun x _ => h x

/-- The covariance trace orthogonal to `k` directions of the output is at least the tail of the
squared singular values after the first `k`. -/
theorem svTail_proj {n k : ℕ} (A : Matrix (Site l) (Fin n) ℂ) (P : Matrix (Site l) (Site l) ℂ)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hk : P.rank ≤ k) :
    svTail A k ≤ hsSq ((1 - P) * A) := by
  set T := Matrix.toEuclideanLin A with hT
  set Q := Matrix.toEuclideanLin P with hQ
  set K := LinearMap.range Q with hK
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hn with hb
  set a : Fin n → ℝ := fun i => T.singularValues i ^ 2 with ha
  have hgram : ∀ i j, inner ℂ (T (b i)) (T (b j)) = if i = j then (a j : ℂ) else 0 := by
    intro i j
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hb, hS.apply_eigenvectorBasis,
      inner_smul_right, orthonormal_iff_ite.1 (hS.eigenvectorBasis hn).orthonormal i j, ha]
    simp only [T.sq_singularValues_fin hn j]
    split_ifs <;> simp
  have hnorm : ∀ i, ‖T (b i)‖ ^ 2 = a i := fun i => by
    have h := hgram i i
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  -- `Q` is the orthogonal projection on its range
  have hQs : Q.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hP
  have hQQ : ∀ y, Q (Q y) = Q y := fun y => by
    have h : Q ∘ₗ Q = Q := by rw [hQ, ← Matrix.toLpLin_mul_same, hP2]
    exact LinearMap.congr_fun h y
  have hQK : ∀ y, K.starProjection y = Q y := by
    intro y
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self Q y) ?_
    rintro _ ⟨z, rfl⟩
    rw [← hQs, map_sub, hQQ, sub_self, inner_zero_left]
  set w : Fin n → ℝ := fun i => ‖K.starProjection (T (b i))‖ ^ 2 / a i with hw
  have haw : ∀ i, a i * w i = ‖K.starProjection (T (b i))‖ ^ 2 := by
    intro i
    by_cases h : a i = 0
    · have h0 : T (b i) = 0 := by
        rw [← norm_eq_zero]
        exact pow_eq_zero_iff two_ne_zero |>.1 ((hnorm i).trans h)
      rw [h, zero_mul, h0, map_zero, norm_zero, zero_pow two_ne_zero]
    · simp only [hw]
      field_simp
  have ha0 : ∀ i, 0 ≤ a i := fun i => sq_nonneg _
  have hw0 : ∀ i, 0 ≤ w i := fun i => div_nonneg (sq_nonneg _) (ha0 i)
  have hw1 : ∀ i, w i ≤ 1 := fun i => by
    refine div_le_one_of_le₀ ?_ (ha0 i)
    rw [← hnorm i]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le _) 2
  have hrank : Module.finrank ℂ K ≤ k := by
    refine le_trans (le_of_eq ?_) hk
    rw [P.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Site l) ℂ).toBasis
      (EuclideanSpace.basisFun (Site l) ℂ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hwsum : ∑ i, w i ≤ k := by
    set u : {i : Fin n // a i ≠ 0} → EuclideanSpace ℂ (Site l) :=
      fun i => (((√(a i.val))⁻¹ : ℝ) : ℂ) • T (b i.val) with hu
    have hu1 : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [hu, inner_smul_left, inner_smul_right, hgram, Complex.conj_ofReal]
      by_cases h : i = j
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have h1 : (√(a i.val))⁻¹ * ((√(a i.val))⁻¹ * a i.val) = 1 := by
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (ha0 _), inv_mul_cancel₀ i.property]
        exact_mod_cast h1
      · rw [ite_eq_right (fun h' => h (Subtype.ext h')), ite_eq_right h, mul_zero, mul_zero]
    have hu2 : ∀ i, ‖K.starProjection (u i)‖ ^ 2 = w i.val := fun i => by
      simp only [hu, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        inv_pow, Real.sq_sqrt (ha0 _), hw]
      rw [inv_mul_eq_div]
    have h1 : ∑ i, w i = ∑ i : {i : Fin n // a i ≠ 0}, w i.val := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun i => a i ≠ 0) (by simp) w,
        Finset.sum_filter_of_ne]
      intro i _ hi h
      exact hi (by simp only [hw, h, div_zero])
    rw [h1, ← Finset.sum_congr rfl fun i _ => hu2 i]
    exact (least_bessel K u hu1).trans (by exact_mod_cast hrank)
  have hmain := least_weights a w (fun i j h => by
      exact pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone h) 2)
    ha0 hw0 hw1 hwsum
  have hB : ∀ i, ‖Matrix.toEuclideanLin ((1 - P) * A) (b i)‖ ^ 2 = a i - a i * w i := by
    intro i
    have h1 : Matrix.toEuclideanLin ((1 - P) * A) (b i) = Kᗮ.starProjection (T (b i)) := by
      rw [Submodule.starProjection_orthogonal_val, hQK, Matrix.toLpLin_mul_same, map_sub,
        Matrix.toLpLin_one]
      rfl
    have h2 := Submodule.norm_sq_eq_add_norm_sq_starProjection (T (b i)) K
    rw [h1, haw, ← hnorm]
    linarith
  have htail : svTail A k = ∑ i : Fin n, (a i - if (i : ℕ) < k then a i else 0) := by
    have h1 : ∀ i : Fin n, (a i - if (i : ℕ) < k then a i else 0) =
        if k ≤ (i : ℕ) then T.singularValues i ^ 2 else 0 := fun i => by
      by_cases h : (i : ℕ) < k
      · rw [ite_eq_left h, ite_eq_right (not_le.2 h), sub_self]
      · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), sub_zero]
    rw [Finset.sum_congr rfl fun i _ => h1 i,
      Fin.sum_univ_eq_sum_range (fun i => if k ≤ i then T.singularValues i ^ 2 else 0),
      ← Finset.sum_filter, svTail, ← hT]
    refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    simp [and_comm]
  rw [← least_hsSq ((1 - P) * A) b, Finset.sum_congr rfl fun i _ => hB i, htail,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-! ### The least singular square -/

/-- The orthogonal projection on a subspace of the output space, as a matrix. -/
private theorem least_proj (K : Submodule ℂ (EuclideanSpace ℂ (Site l))) :
    ∃ P : Matrix (Site l) (Site l) ℂ, P.IsHermitian ∧ P * P = P ∧
      P.rank = Module.finrank ℂ K ∧
      ∀ y, Matrix.toEuclideanLin P y = K.starProjection y := by
  set P := Matrix.toEuclideanLin.symm
    (K.starProjection : EuclideanSpace ℂ (Site l) →ₗ[ℂ] EuclideanSpace ℂ (Site l)) with hPdef
  have hP : Matrix.toEuclideanLin P = K.starProjection := LinearEquiv.apply_symm_apply _ _
  refine ⟨P, ?_, ?_, ?_, fun y => by rw [hP]; rfl⟩
  · rw [← Matrix.isSymmetric_toEuclideanLin_iff, hP]
    exact K.starProjection_isSymmetric
  · refine Matrix.toEuclideanLin.injective ?_
    rw [Matrix.toLpLin_mul_same, hP]
    refine LinearMap.ext fun y => ?_
    exact K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem y)
  · rw [P.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Site l) ℂ).toBasis
      (EuclideanSpace.basisFun (Site l) ℂ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      hP, K.range_starProjection]

/-- The event that the column `j` of `AZ` is within `b` of the real span of the other columns:
its measure is at most the lower tail of one Gaussian vector. -/
private theorem least_column {n d₁ : ℕ} (A : Matrix (Site l) (Fin n) ℂ)
    (hM : 0 < svTail A (d₁ - 1)) {ε : ℝ} (hε : 0 < ε) (j : Fin d₁) :
    stdGauss (Fin n × Fin d₁) (⋂ m : ℕ, ⋃ q : {i : Fin d₁ // i ≠ j} → ℚ,
        {Z | l2sq (A *ᵥ reVec (fun r => Z (r, j)) -
            ∑ i : {i : Fin d₁ // i ≠ j}, ((q i : ℝ) : ℂ) • (A *ᵥ reVec fun r => Z (r, i.val))) <
          ε * svTail A (d₁ - 1) + 1 / ((m : ℝ) + 1)}) ≤
      ENNReal.ofReal (Real.exp 1 * (1 + 2 / ε) ^ (-(1 / 2) : ℝ)) := by
  set M := svTail A (d₁ - 1) with hMdef
  set F := ⋂ m : ℕ, ⋃ q : {i : Fin d₁ // i ≠ j} → ℚ,
    {Z : Fin n × Fin d₁ → ℝ | l2sq (A *ᵥ reVec (fun r => Z (r, j)) -
        ∑ i : {i : Fin d₁ // i ≠ j}, ((q i : ℝ) : ℂ) • (A *ᵥ reVec fun r => Z (r, i.val))) <
      ε * M + 1 / ((m : ℝ) + 1)} with hF
  have hFm : MeasurableSet F := by
    refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
    refine (isOpen_lt ?_ continuous_const).measurableSet
    unfold l2sq
    refine continuous_finsetSum _ fun x _ => ?_
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, mulVec, dotProduct, reVec]
    fun_prop
  -- the column `j` and the other columns are independent
  let e : Fin n ⊕ (Fin n × {i : Fin d₁ // i ≠ j}) ≃ Fin n × Fin d₁ :=
    { toFun := Sum.elim (fun r => (r, j)) (fun p => (p.1, p.2.val))
      invFun := fun p => if h : p.2 = j then Sum.inl p.1 else Sum.inr (p.1, ⟨p.2, h⟩)
      left_inv := by
        rintro (r | ⟨r, i, hi⟩)
        · simp
        · simp [hi]
      right_inv := by
        rintro ⟨r, i⟩
        by_cases h : i = j
        · simp [h]
        · simp [h] }
  set ψ := fun p : (Fin n → ℝ) × (Fin n × {i : Fin d₁ // i ≠ j} → ℝ) =>
    MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d₁ => ℝ) e
      ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm p) with hψ
  have hψm : MeasurePreserving ψ ((stdGauss (Fin n)).prod
      (stdGauss (Fin n × {i : Fin d₁ // i ≠ j}))) (stdGauss (Fin n × Fin d₁)) :=
    (measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) e).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ => gaussianReal 0 1)
  have hψ1 : ∀ g W r, ψ (g, W) (r, j) = g r := fun g W r =>
    MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) _ (Sum.inl r)
  have hψ2 : ∀ g W r (i : {i : Fin d₁ // i ≠ j}), ψ (g, W) (r, i.val) = W (r, i) :=
      fun g W r i =>
    MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) _ (Sum.inr (r, i))
  have hprob : ∀ (ι : Type) [Fintype ι], IsProbabilityMeasure (stdGauss ι) := fun ι _ => by
    unfold stdGauss; infer_instance
  have := hprob (Fin n)
  have := hprob (Fin n × {i : Fin d₁ // i ≠ j})
  rw [← hψm.measure_preimage hFm.nullMeasurableSet,
    Measure.prod_apply_symm (hψm.measurable hFm)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal
    (Real.exp 1 * (1 + 2 / ε) ^ (-(1 / 2) : ℝ))) fun W => ?_).trans (by simp)
  -- for fixed other columns
  set y : {i : Fin d₁ // i ≠ j} → EuclideanSpace ℂ (Site l) :=
    fun i => WithLp.toLp 2 (A *ᵥ reVec fun r => W (r, i)) with hy
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := least_proj (Submodule.span ℂ (Set.range y))
  have hrank : P.rank ≤ d₁ - 1 := by
    rw [hP3]
    refine (finrank_range_le_card y).trans_eq ?_
    simp [Fintype.card_subtype_compl]
  have htr : M ≤ hsSq ((1 - P) * A) := svTail_proj A P hP1 hP2 hrank
  refine le_trans (measure_mono fun g hg => ?_) (gauss_lower ((1 - P) * A) hM htr hε)
  rw [Set.mem_preimage, Set.mem_preimage, hF, Set.mem_iInter] at hg
  rw [Set.mem_ofPred_eq]
  have key : ∀ m : ℕ, ∑ x, ‖(((1 - P) * A) *ᵥ reVec g) x‖ ^ 2 < ε * M + 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 (hg m)
    rw [Set.mem_ofPred_eq] at hq
    simp only [hψ1, hψ2] at hq
    refine lt_of_le_of_lt ?_ hq
    set K := Submodule.span ℂ (Set.range y)
    set x : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 (A *ᵥ reVec g) with hx
    set s := ∑ i, ((q i : ℝ) : ℂ) • y i with hs
    have hsK : s ∈ K := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have h1 : WithLp.toLp 2 (((1 - P) * A) *ᵥ reVec g) = Kᗮ.starProjection (x - s) := by
      have h2 : WithLp.toLp 2 (((1 - P) * A) *ᵥ reVec g) = x - Matrix.toEuclideanLin P x := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hx, Matrix.toLpLin_apply, WithLp.toLp_sub]
      rw [h2, hP4, Submodule.starProjection_orthogonal_val, map_sub,
        K.starProjection_eq_self_iff.2 hsK]
      abel
    have h3 : ‖WithLp.toLp 2 (((1 - P) * A) *ᵥ reVec g)‖ ≤ ‖x - s‖ := by
      rw [h1]
      exact Kᗮ.norm_starProjection_apply_le _
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 : x - s = WithLp.toLp 2 (A *ᵥ reVec g -
        ∑ i : {i : Fin d₁ // i ≠ j}, ((q i : ℝ) : ℂ) • (A *ᵥ reVec fun r => W (r, i))) := by
      rw [WithLp.toLp_sub, WithLp.toLp_sum]
      simp only [hx, hs, hy, WithLp.toLp_smul]
    rw [h5, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h4
    exact h4
  by_contra hcon
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hcon))
  linarith [key m]

/-- The least singular square of `AZ` for a matrix `A` with a real Gram matrix and `d₁` Gaussian
columns `Z`: it is at most `cM/d₁³`, `M` the tail after `d₁ − 1` singular values, with probability
at most `e√(c/2)`. -/
theorem least_tail {n d₁ : ℕ} (hd : 1 ≤ d₁) (A : Matrix (Site l) (Fin n) ℂ)
    (hA : ∀ i j, ((Aᴴ * A) i j).im = 0) (hM : 0 < svTail A (d₁ - 1)) {c : ℝ} (hc : 0 < c) :
    stdGauss (Fin n × Fin d₁) {Z | ∃ v : Fin d₁ → ℝ, ∑ i, v i ^ 2 = 1 ∧
        l2sq ((A * toC (gaussMat Z)) *ᵥ reVec v) ≤ c * svTail A (d₁ - 1) / (d₁ : ℝ) ^ 3} ≤
      ENNReal.ofReal (Real.exp 1 * √(c / 2)) := by
  set M := svTail A (d₁ - 1) with hMdef
  have hd0 : (0 : ℝ) < d₁ := by exact_mod_cast hd
  set ε := c / (d₁ : ℝ) ^ 2 with hεdef
  have hε : 0 < ε := div_pos hc (pow_pos hd0 2)
  set F : Fin d₁ → Set (Fin n × Fin d₁ → ℝ) := fun j =>
    ⋂ m : ℕ, ⋃ q : {i : Fin d₁ // i ≠ j} → ℚ,
      {Z | l2sq (A *ᵥ reVec (fun r => Z (r, j)) -
          ∑ i : {i : Fin d₁ // i ≠ j}, ((q i : ℝ) : ℂ) • (A *ᵥ reVec fun r => Z (r, i.val))) <
        ε * M + 1 / ((m : ℝ) + 1)} with hF
  have hsub : {Z : Fin n × Fin d₁ → ℝ | ∃ v : Fin d₁ → ℝ, ∑ i, v i ^ 2 = 1 ∧
      l2sq ((A * toC (gaussMat Z)) *ᵥ reVec v) ≤ c * M / (d₁ : ℝ) ^ 3} ⊆ ⋃ j, F j := by
    rintro Z ⟨v, hv, hsmall⟩
    set y : Fin d₁ → Site l → ℂ := fun i => A *ᵥ reVec fun r => Z (r, i) with hy
    have hsum : (A * toC (gaussMat Z)) *ᵥ reVec v = ∑ i, ((v i : ℝ) : ℂ) • y i := by
      have h1 : toC (gaussMat Z) *ᵥ reVec v =
          ∑ i, ((v i : ℝ) : ℂ) • reVec fun r => Z (r, i) := by
        funext r
        simp only [mulVec, dotProduct, toC, gaussMat, reVec, map_apply, of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [← mulVec_mulVec, h1, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => mulVec_smul _ _ _
    obtain ⟨j, hj⟩ : ∃ j, 1 / (d₁ : ℝ) ≤ v j ^ 2 := by
      by_contra h
      push Not at h
      have h1 : ∑ i, v i ^ 2 < ∑ _i : Fin d₁, 1 / (d₁ : ℝ) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i _ => h i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hd0.ne', hv] at h1
      exact lt_irrefl _ h1
    have hvj : v j ≠ 0 := by
      intro h
      rw [h, zero_pow two_ne_zero] at hj
      exact absurd hj (not_le.2 (one_div_pos.2 hd0))
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iInter.2 fun m => Set.mem_iUnion.2 ?_⟩
    set f : ({i : Fin d₁ // i ≠ j} → ℝ) → ℝ := fun a =>
      l2sq (y j - ∑ i : {i : Fin d₁ // i ≠ j}, ((a i : ℝ) : ℂ) • y i.val) with hf
    have hfc : Continuous f := by
      simp only [hf]
      unfold l2sq
      refine continuous_finsetSum _ fun x _ => ?_
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      fun_prop
    have hstar : f (fun i => -(v i.val / v j)) ≤ ε * M := by
      have h1 : y j - ∑ i : {i : Fin d₁ // i ≠ j}, (((-(v i.val / v j) : ℝ)) : ℂ) • y i.val =
          (((v j)⁻¹ : ℝ) : ℂ) • ∑ i, ((v i : ℝ) : ℂ) • y i := by
        rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => ((v i : ℝ) : ℂ) • y i) j, smul_add,
          smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hvj, Complex.ofReal_one, one_smul,
          Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [smul_smul, ← neg_smul, ← Complex.ofReal_mul, Complex.ofReal_neg, neg_neg,
          div_eq_inv_mul]
      have h2 : ∀ (t : ℝ) (z : Site l → ℂ), l2sq ((t : ℂ) • z) = t ^ 2 * l2sq z := fun t z => by
        unfold l2sq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [hf]
      rw [h1, h2, ← hsum]
      have h3 : (v j)⁻¹ ^ 2 ≤ d₁ := by
        rw [inv_pow]
        refine inv_le_of_inv_le₀ hd0 ?_
        rwa [← one_div]
      refine (mul_le_mul h3 hsmall (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd0.le).trans_eq ?_
      rw [hεdef]
      field_simp
    have hdense : DenseRange
        (Pi.map fun _ : {i : Fin d₁ // i ≠ j} => (Rat.cast : ℚ → ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨q, hq⟩ := hdense.exists_mem_open
      (isOpen_lt hfc (continuous_const (y := ε * M + 1 / ((m : ℝ) + 1))))
      ⟨fun i => -(v i.val / v j), by
        rw [Set.mem_ofPred_eq]
        linarith⟩
    exact ⟨q, hq⟩
  have hbound : ∀ j, stdGauss (Fin n × Fin d₁) (F j) ≤
      ENNReal.ofReal (Real.exp 1 * √(c / 2) / d₁) := fun j => by
    refine (least_column A hM hε j).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
    have h1 : 0 < 1 + 2 / ε := by
      have := div_pos (two_pos (α := ℝ)) hε
      linarith
    have h2 : (1 + 2 / ε)⁻¹ ≤ c / 2 / (d₁ : ℝ) ^ 2 := by
      have h3 : c / 2 / (d₁ : ℝ) ^ 2 = (2 / ε)⁻¹ := by
        rw [hεdef]
        field_simp
      rw [h3]
      exact inv_anti₀ (div_pos two_pos hε) (by linarith)
    rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hd0.le]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ F).trans ?_)
  refine (Finset.sum_le_sum fun j _ => hbound j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd0.le, mul_div_cancel₀ _ hd0.ne']

/-! ### A small direction -/

/-- A small logarithmic determinant gives a small direction: if `log det B ≤ −g d₁`, then some unit
vector has `‖R G U v‖² ≤ e^{−g}`. -/
theorem least_frame {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} (hd : StatePt H E d)
    {κ₀ lam g : ℝ} (hκ : 0 < κ₀) {d₁ : ℕ} (hd₁ : 1 ≤ d₁) (U : Matrix (Site l) (Fin d₁) ℝ)
    (h : frameLog κ₀ lam U d ≤ -(g * d₁)) :
    ∃ v : Fin d₁ → ℝ, ∑ i, v i ^ 2 = 1 ∧ l2sq (outMat d U *ᵥ reVec v) ≤ Real.exp (-g) := by
  have h' : frameLog κ₀ lam U d ≤ -(2 * (g / 2) * d₁) := by
    rw [mul_div_cancel₀ g two_ne_zero]
    exact h
  obtain ⟨v, hv, hsmall⟩ := frame_small_of_log hd hκ hd₁ U h'
  have h1 : toC U *ᵥ reVec v = realVec (U *ᵥ v) := by
    funext x
    simp [toC, reVec, realVec, mulVec, dotProduct]
  have h2 : Real.exp (-(g / 2)) ^ 2 = Real.exp (-g) := by
    rw [sq, ← Real.exp_add]
    exact congrArg _ (by ring)
  refine ⟨v, hv, ?_⟩
  rw [outMat, ← mulVec_mulVec, h1, ← h2]
  exact hsmall

/-! ### The spectral projection -/

/-- Polynomials that converge at every real point to the indicator of `(t, ∞)`. -/
private theorem least_poly (t : ℝ) :
    ∃ p : ℕ → Polynomial ℝ, ∀ x : ℝ,
      Filter.Tendsto (fun k => (p k).eval x) Filter.atTop (nhds (if t < x then 1 else 0)) := by
  have hφ : ∀ k : ℕ, Continuous fun x : ℝ => min 1 (max 0 ((k : ℝ) * (x - t))) :=
    fun k => by fun_prop
  have h := fun k : ℕ => exists_polynomial_near_of_continuousOn (-(k : ℝ)) k
    (fun x => min 1 (max 0 ((k : ℝ) * (x - t)))) (hφ k).continuousOn (1 / ((k : ℝ) + 1))
    (by positivity)
  choose p hp using h
  refine ⟨p, fun x => ?_⟩
  have h1 : Filter.Tendsto (fun k : ℕ => min 1 (max 0 ((k : ℝ) * (x - t)))) Filter.atTop
      (nhds (if t < x then 1 else 0)) := by
    split_ifs with hx
    · refine tendsto_const_nhds.congr' ?_
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.2 hx)
      filter_upwards [this.eventually_ge_atTop 1] with k hk
      rw [max_eq_right (zero_le_one.trans hk), min_eq_left hk]
    · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => ?_)
      have : (k : ℝ) * (x - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      simp only [max_eq_left this, min_eq_right (zero_le_one' ℝ)]
  have h2 : Filter.Tendsto (fun k : ℕ => (p k).eval x - min 1 (max 0 ((k : ℝ) * (x - t))))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |x|] with k hk
    rw [Real.norm_eq_abs]
    exact (hp k x ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hk⟩).le
  simpa using h2.add h1

/-- A measurable spectral projection of a real matrix on the eigenvalues above `θ`: for a symmetric
matrix it is `U diag(χ) Uᵗ` in an orthonormal eigenbasis. -/
private theorem least_spectral (n : ℕ) (θ : ℝ) :
    ∃ Pr : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ, Measurable Pr ∧
      (∀ Γ, (Pr Γ)ᵀ = Pr Γ ∧ Pr Γ * Pr Γ = Pr Γ) ∧
      ∀ Γ, Γᵀ = Γ → ∃ (U : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ), Uᵀ * U = 1 ∧
        U * Uᵀ = 1 ∧ Γ = U * diagonal ev * Uᵀ ∧
        Pr Γ = U * diagonal (fun i => if θ < ev i then 1 else 0) * Uᵀ := by
  obtain ⟨p, hp⟩ := least_poly θ
  set S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun Γ => (1 / 2 : ℝ) • (Γ + Γᵀ) with hS
  have hH : ∀ Γ, (S Γ).IsHermitian := fun Γ => by
    refine Matrix.IsHermitian.ext fun a b => ?_
    simp only [hS, star_trivial, Matrix.smul_apply, Matrix.add_apply, transpose_apply]
    rw [add_comm]
  set U : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun Γ =>
    ((hH Γ).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  set ev : Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ := fun Γ => (hH Γ).eigenvalues with hevdef
  set χ : Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ := fun Γ i =>
    if θ < ev Γ i then 1 else 0 with hχdef
  set Pr : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun Γ =>
    U Γ * diagonal (χ Γ) * (U Γ)ᵀ with hPrdef
  have hstar : ∀ Γ, star (U Γ) = (U Γ)ᵀ := fun Γ => by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : ∀ Γ, (U Γ)ᵀ * U Γ = 1 := fun Γ => by
    rw [← hstar]
    exact Matrix.mem_unitaryGroup_iff'.1 (hH Γ).eigenvectorUnitary.property
  have hUU' : ∀ Γ, U Γ * (U Γ)ᵀ = 1 := fun Γ => by
    rw [← hstar]
    exact Matrix.mem_unitaryGroup_iff.1 (hH Γ).eigenvectorUnitary.property
  have hconj : ∀ Γ (D : Matrix (Fin n) (Fin n) ℝ),
      Unitary.conjStarAlgAut ℝ _ (hH Γ).eigenvectorUnitary D = U Γ * D * (U Γ)ᵀ := fun Γ D => by
    rw [Unitary.conjStarAlgAut_apply, ← hstar]
  have hspec : ∀ Γ, S Γ = U Γ * diagonal (ev Γ) * (U Γ)ᵀ := fun Γ => by
    conv_lhs => rw [(hH Γ).spectral_theorem]
    rw [hconj]
    rfl
  have haev : ∀ Γ (q : Polynomial ℝ), Polynomial.aeval (S Γ) q =
      U Γ * diagonal (fun i => q.eval (ev Γ i)) * (U Γ)ᵀ := by
    intro Γ q
    have h1 : S Γ = Unitary.conjStarAlgAut ℝ _ (hH Γ).eigenvectorUnitary
        (diagonalAlgHom ℝ (ev Γ)) := by
      rw [hconj]
      exact hspec Γ
    have h2 : Polynomial.aeval (ev Γ) q = fun i => q.eval (ev Γ i) := by
      funext i
      simp
    rw [h1, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, h2, hconj]
    rfl
  have hentry : ∀ Γ (D : Fin n → ℝ) a b,
      (U Γ * diagonal D * (U Γ)ᵀ) a b = ∑ i, U Γ a i * D i * U Γ b i := fun Γ D a b => by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, transpose_apply]
  have hSc : Continuous S := by
    have h : Continuous fun Γ : Matrix (Fin n) (Fin n) ℝ => Γ := continuous_id
    exact (h.add h.matrix_transpose).const_smul (1 / 2 : ℝ)
  have hPrm : Measurable Pr := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    refine measurable_of_tendsto_metrizable (f := fun k Γ => (Polynomial.aeval (S Γ) (p k)) a b)
      (fun k => (((Polynomial.continuous_aeval (p k)).comp hSc).matrix_elem a b).measurable) ?_
    refine tendsto_pi_nhds.2 fun Γ => ?_
    have e1 : ∀ k, (Polynomial.aeval (S Γ) (p k)) a b =
        ∑ i, U Γ a i * (p k).eval (ev Γ i) * U Γ b i := fun k => by rw [haev, hentry]
    have e2 : Pr Γ a b = ∑ i, U Γ a i * χ Γ i * U Γ b i := hentry Γ (χ Γ) a b
    simp only [e1, e2]
    exact tendsto_finsetSum _ fun i _ => ((hp (ev Γ i)).const_mul _).mul_const _
  refine ⟨Pr, hPrm, fun Γ => ⟨?_, ?_⟩, fun Γ hΓ => ?_⟩
  · simp only [hPrdef, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · have h1 : Pr Γ * Pr Γ = U Γ * diagonal (fun i => χ Γ i * χ Γ i) * (U Γ)ᵀ := by
      simp only [hPrdef]
      rw [← diagonal_mul_diagonal]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U Γ)ᵀ (U Γ), hUU, Matrix.one_mul]
    have h2 : (fun i => χ Γ i * χ Γ i) = χ Γ := funext fun i => by
      simp only [hχdef]
      split_ifs <;> simp
    rw [h1, h2]
  · have hSΓ : S Γ = Γ := by
      simp only [hS, hΓ]
      rw [← two_smul ℝ Γ, smul_smul]
      norm_num
    refine ⟨U Γ, ev Γ, hUU Γ, hUU' Γ, ?_, rfl⟩
    rw [← hspec, hSΓ]

/-- A sum over the eigenvalues of the real Gram matrix is the same sum over the squared singular
values. -/
private theorem least_eigen_sum {n : ℕ} (A : Matrix (Site l) (Fin n) ℂ)
    (Γ U : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ) (hG : Aᴴ * A = toC Γ) (hU : Uᵀ * U = 1)
    (hΓ : Γ = U * diagonal ev * Uᵀ) (f : ℝ → ℝ) :
    ∑ i, f (ev i) = ∑ i : Fin n, f ((Matrix.toEuclideanLin A).singularValues i ^ 2) := by
  set T := Matrix.toEuclideanLin A with hT
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hS := T.isSymmetric_adjoint_comp_self
  have hmap : LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (toC Γ) := by
    rw [← hG, Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have h1 : (LinearMap.adjoint T ∘ₗ T).charpoly = (toC Γ).charpoly := by
    rw [hmap, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  have h2 : Γ.charpoly = (diagonal ev).charpoly := by
    rw [hΓ, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h3 : (toC Γ).charpoly = Γ.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map Γ Complex.ofRealHom
  have h4 : ∏ i : Fin n, (Polynomial.X - Polynomial.C ((T.singularValues i ^ 2 : ℝ) : ℂ)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C ((ev i : ℝ) : ℂ)) := by
    have h5 : ∏ i : Fin n, (Polynomial.X - Polynomial.C ((T.singularValues i ^ 2 : ℝ) : ℂ)) =
        (LinearMap.adjoint T ∘ₗ T).charpoly := by
      rw [hS.charpoly_eq hn]
      exact Finset.prod_congr rfl fun i _ => by rw [T.sq_singularValues_fin hn i]; rfl
    rw [h5, h1, h3, h2, charpoly_diagonal, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  have hroots : ∀ a : Fin n → ℝ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C ((a i : ℝ) : ℂ))).roots =
        (Finset.univ.val.map a).map Complex.ofReal := by
    intro a
    rw [Multiset.map_map, ← Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map (Complex.ofReal ∘ a)), Multiset.map_map]
    rfl
  have h6 := congrArg Polynomial.roots h4
  rw [hroots, hroots] at h6
  have h7 := Multiset.map_injective Complex.ofReal_injective h6
  have h8 := congrArg (fun s => (s.map f).sum) h7
  simp only [Multiset.map_map] at h8
  exact h8.symm

/-- The projection of Lemma 25 [lem:rank]: a measurable function of the real Gram matrix `Γ = AᵗA`,
the spectral projection on the eigenvalues above `θ`. If the tail after `k` singular values is at
most `θ`, the rank is at most `k` and the discarded sum of squares is at most the tail plus `kθ`. -/
theorem gram_proj (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ Pr : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ, Measurable Pr ∧
      (∀ Γ, (Pr Γ)ᵀ = Pr Γ ∧ Pr Γ * Pr Γ = Pr Γ) ∧
      ∀ (l : ℕ) [NeZero l] (A : Matrix (Site l) (Fin n) ℂ) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ),
        Aᴴ * A = toC Γ → svTail A k ≤ θ →
          (Pr Γ).rank ≤ k ∧ hsSq (A * toC (1 - Pr Γ)) ≤ svTail A k + k * θ := by
  obtain ⟨Pr, hm, hproj, hdiag⟩ := least_spectral n θ
  refine ⟨Pr, hm, hproj, fun l _ A Γ k hG htail => ?_⟩
  have hsymm : Γᵀ = Γ := by
    ext i j
    have h := (isHermitian_conjTranspose_mul_self A).apply i j
    rw [hG] at h
    simp only [toC, map_apply, Complex.star_def, Complex.conj_ofReal] at h
    exact Complex.ofReal_injective h
  obtain ⟨U, ev, hU, hU', hΓ, hPr⟩ := hdiag Γ hsymm
  set χ : Fin n → ℝ := fun i => if θ < ev i then 1 else 0 with hχ
  set σ : Fin n → ℝ := fun i => (Matrix.toEuclideanLin A).singularValues i ^ 2 with hσ
  have hsum : ∀ f : ℝ → ℝ, ∑ i, f (ev i) = ∑ i, f (σ i) :=
    least_eigen_sum A Γ U ev hG hU hΓ
  have hsmall : ∀ i : Fin n, k ≤ (i : ℕ) → σ i ≤ θ := by
    intro i hi
    have hk : k < n := hi.trans_lt i.isLt
    have h1 : σ i ≤ (Matrix.toEuclideanLin A).singularValues k ^ 2 :=
      pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
        (LinearMap.singularValues_antitone _ hi) 2
    have h2 : (Matrix.toEuclideanLin A).singularValues k ^ 2 ≤ svTail A k :=
      Finset.single_le_sum
        (f := fun j => (Matrix.toEuclideanLin A).singularValues j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_Ico.2 ⟨le_rfl, hk⟩)
    exact h1.trans (h2.trans htail)
  have hlt : ∑ i : Fin n, (if (i : ℕ) < k then θ else 0) ≤ k * θ := by
    rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right n k) hθ.le
  constructor
  · have hdet : IsUnit U.det := isUnit_det_of_left_inverse hU
    have hdet' : IsUnit Uᵀ.det := by rwa [det_transpose]
    have h1 : (Pr Γ).rank = Fintype.card {i // χ i ≠ 0} := by
      rw [hPr, rank_mul_eq_left_of_isUnit_det _ _ hdet', rank_mul_eq_right_of_isUnit_det _ _ hdet,
        rank_diagonal]
    have h2 : (Fintype.card {i // χ i ≠ 0} : ℝ) = ∑ i, χ i := by
      rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : θ < ev i <;> simp [hχ, h]
    have h3 : ∑ i, χ i ≤ ∑ i : Fin n, if (i : ℕ) < k then (1 : ℝ) else 0 := by
      rw [hχ, hsum fun x => if θ < x then 1 else 0]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : (i : ℕ) < k
      · rw [ite_eq_left h]
        split_ifs <;> norm_num
      · rw [ite_eq_right h, ite_eq_right (not_lt.2 (hsmall i (not_lt.1 h)))]
    have h4 : ∑ i : Fin n, (if (i : ℕ) < k then (1 : ℝ) else 0) ≤ k := by
      rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, nsmul_eq_mul, mul_one]
      exact_mod_cast min_le_right n k
    rw [h1]
    exact_mod_cast (h2.le.trans (h3.trans h4))
  · set Q : Matrix (Fin n) (Fin n) ℝ := 1 - Pr Γ with hQ
    have hQt : Qᵀ = Q := by rw [hQ, transpose_sub, transpose_one, (hproj Γ).1]
    have hQQ : Q * Q = Q := by
      rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (hproj Γ).2,
        sub_self, sub_zero]
    have hQU : Q = U * diagonal (fun i => 1 - χ i) * Uᵀ := by
      rw [hQ, hPr, ← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        hU']
    have htr : (Γ * Q).trace = ∑ i, ev i * (1 - χ i) := by
      have h1 : Γ * Q = U * (diagonal ev * diagonal fun i => 1 - χ i) * Uᵀ := by
        rw [hΓ, hQU]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
      rw [h1, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, diagonal_mul_diagonal,
        trace_diagonal]
    have hhs : ∀ B : Matrix (Site l) (Fin n) ℂ, (Bᴴ * B).trace = (hsSq B : ℂ) := by
      intro B
      unfold hsSq trace
      rw [Finset.sum_comm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hmat : (A * toC Q)ᴴ * (A * toC Q) = toC (Q * Γ * Q) := by
      have h1 : (toC Q)ᴴ = toC Q := by
        ext i j
        have h2 : Q j i = Q i j := by
          rw [← transpose_apply Q i j, hQt]
        simp [toC, h2]
      have h3 : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, toC (X * Y) = toC X * toC Y := fun X Y =>
        Matrix.map_mul (f := Complex.ofRealHom)
      rw [conjTranspose_mul, h1, h3, h3, ← hG]
      simp only [Matrix.mul_assoc]
    have hB : hsSq (A * toC Q) = (Q * Γ * Q).trace := by
      have h1 : (toC (Q * Γ * Q)).trace = (((Q * Γ * Q).trace : ℝ) : ℂ) := by
        unfold trace
        rw [Complex.ofReal_sum]
        rfl
      exact Complex.ofReal_injective (by rw [← hhs, hmat, h1])
    have hval : hsSq (A * toC Q) = ∑ i, (if θ < σ i then 0 else σ i) := by
      rw [hB, trace_mul_comm, ← Matrix.mul_assoc, hQQ, trace_mul_comm, htr,
        ← hsum fun x => if θ < x then 0 else x]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : θ < ev i <;> simp [hχ, h]
    have hpt : ∀ i : Fin n, (if θ < σ i then 0 else σ i) ≤
        (if (i : ℕ) < k then θ else 0) + (if k ≤ (i : ℕ) then σ i else 0) := by
      intro i
      have h0 : 0 ≤ σ i := sq_nonneg _
      by_cases h : (i : ℕ) < k
      · rw [ite_eq_left h, ite_eq_right (not_le.2 h), add_zero]
        split_ifs with h1
        · exact hθ.le
        · exact not_lt.1 h1
      · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), zero_add]
        split_ifs
        · exact h0
        · exact le_rfl
    have hge : ∑ i : Fin n, (if k ≤ (i : ℕ) then σ i else 0) = svTail A k := by
      rw [hσ, Fin.sum_univ_eq_sum_range
        (fun i => if k ≤ i then (Matrix.toEuclideanLin A).singularValues i ^ 2 else 0),
        ← Finset.sum_filter, svTail]
      refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp [and_comm]
    rw [hval]
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    rw [Finset.sum_add_distrib, hge, add_comm]
    exact add_le_add le_rfl hlt

end AndersonEdge
