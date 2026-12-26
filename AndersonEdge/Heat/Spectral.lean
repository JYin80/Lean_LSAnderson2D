module

public import AndersonEdge.Cuts.Operator

/-!
# Spectral tests through the inverse

A continuous test of compact support of an invertible self-adjoint matrix is a continuous function
of the inverse that vanishes at zero. Two matrices of different sizes with close inverses on a
common space have close traces of the test, §9.1 [ss:density:1].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {n n' ι : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
  [DecidableEq ι]

/-- A continuous function of compact support is a uniformly continuous function of the inverse of
the variable, with the value zero at zero, §9.1 [ss:density:1]. -/
theorem compact_test_inv {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      (∀ x y : ℝ, x ≠ 0 → y ≠ 0 → |x⁻¹ - y⁻¹| ≤ δ → |f x - f y| ≤ ε) ∧
      ∀ x : ℝ, x ≠ 0 → |x⁻¹| ≤ δ → |f x| ≤ ε := by
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hfar : ∀ x : ℝ, r < |x| → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have h1 := hr h
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
      exact h1.not_gt hx
  -- the function of the inverse, extended by zero
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun u => if u = 0 then 0 else f u⁻¹ := ⟨_, rfl⟩
  have hF0 : F 0 = 0 := by rw [hF]; exact ite_eq_left rfl
  have hFne : ∀ u : ℝ, u ≠ 0 → F u = f u⁻¹ := fun u hu => by rw [hF]; exact ite_eq_right hu
  have hnear : F =ᶠ[nhds 0] fun _ => 0 := by
    have hpos : (0 : ℝ) < (max r 0 + 1)⁻¹ := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with v hv
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hv
    by_cases h : v = 0
    · rw [h, hF0]
    · have h1 : max r 0 + 1 < |v⁻¹| := by
        rw [abs_inv]
        exact (lt_inv_comm₀ (by positivity) (abs_pos.2 h)).2 hv
      rw [hFne v h]
      exact hfar _ (by linarith [le_max_left r 0])
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    by_cases hu : u = 0
    · rw [hu]
      exact continuousAt_const.congr hnear.symm
    · refine (hf.continuousAt.comp (continuousAt_inv₀ hu)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hu] with v hv
      exact (hFne v hv).symm
  have hFt : Filter.Tendsto F (Filter.cocompact ℝ) (nhds (f 0)) := by
    have h1 : Filter.Tendsto (fun u : ℝ => f u⁻¹) (Filter.cocompact ℝ) (nhds (f 0)) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact (hf.tendsto 0).comp Filter.tendsto_inv₀_cobounded
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with u hu
    exact (hFne u hu).symm
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (hFc.uniformContinuous_of_tendsto_cocompact hFt) ε hε
  have hFinv : ∀ x : ℝ, x ≠ 0 → F x⁻¹ = f x := fun x hx => by
    rw [hFne _ (inv_ne_zero hx), inv_inv]
  refine ⟨δ / 2, by linarith, fun x y hx hy hxy => ?_, fun x hx hxδ => ?_⟩
  · have h1 := h (a := x⁻¹) (b := y⁻¹) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq, hFinv x hx, hFinv y hy] at h1
    exact h1.le
  · have h1 := h (a := x⁻¹) (b := 0) (by rw [Real.dist_0_eq_abs]; linarith)
    rw [Real.dist_eq, hFinv x hx, hF0, sub_zero] at h1
    exact h1.le

/-- An isometry adds only the eigenvalue zero. -/
theorem sum_eigen_isometry {J : Matrix ι n ℂ} (hJ : J.conjTranspose * J = 1) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hJM : (J * M * J.conjTranspose).IsHermitian) {G : ℝ → ℝ} (hG : G 0 = 0) :
    ∑ i, G (hJM.eigenvalues i) = ∑ i, G (hM.eigenvalues i) := by
  have hp : Polynomial.X ^ Fintype.card n * (J * M * J.conjTranspose).charpoly =
      Polynomial.X ^ Fintype.card ι * M.charpoly := by
    have h1 := Matrix.charpoly_mul_comm' J (M * J.conjTranspose)
    rwa [← Matrix.mul_assoc J, Matrix.mul_assoc M, hJ, Matrix.mul_one] at h1
  have hr := congrArg Polynomial.roots hp
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow, hJM.roots_charpoly_eq_eigenvalues,
    hM.roots_charpoly_eq_eigenvalues] at hr
  have hs := congrArg (fun s : Multiset ℂ => (s.map fun z => G z.re).sum) hr
  simpa [Multiset.map_nsmul, Multiset.sum_nsmul, Function.comp_def, hG] using hs

/-- The form of a self-adjoint matrix in its eigenbasis. -/
private theorem spectral_form {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ M.mulVec v).re =
      ∑ i, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v)‖ ^ 2 := by
  have h1 : star v ⬝ᵥ M.mulVec v =
      inner ℂ (WithLp.toLp 2 v) (Matrix.toEuclideanLin M (WithLp.toLp 2 v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  have h2 : ∀ i, inner ℂ (hM.eigenvectorBasis i) (Matrix.toEuclideanLin M (WithLp.toLp 2 v)) =
      (hM.eigenvalues i : ℂ) * inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v) := by
    intro i
    have h3 : Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
        (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2
      simpa using hM.mulVec_eigenvectorBasis i
    rw [← Matrix.isSymmetric_toEuclideanLin_iff.2 hM (hM.eigenvectorBasis i) (WithLp.toLp 2 v), h3,
      inner_smul_left, Complex.conj_ofReal]
  rw [h1, ← hM.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, ← inner_conj_symm (WithLp.toLp 2 v), mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Weyl's inequality**: the ordered eigenvalues are monotone in the form, with a shift. -/
private theorem spectral_weyl {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ v : ι → ℂ, (star v ⬝ᵥ A.mulVec v).re ≤ (star v ⬝ᵥ B.mulVec v).re + c * ∑ x, ‖v x‖ ^ 2)
    (i : ι) : hA.eigenvalues i ≤ hB.eigenvalues i + c := by
  -- the position of an index in the decreasing order of the eigenvalues
  let p : ι → Fin (Fintype.card ι) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) : _ ≃ ι).symm
  have ha : ∀ j k, p j ≤ p k → hA.eigenvalues k ≤ hA.eigenvalues j := fun j k hjk =>
    hA.eigenvalues₀_antitone hjk
  have hb : ∀ j k, p j ≤ p k → hB.eigenvalues k ≤ hB.eigenvalues j := fun j k hjk =>
    hB.eigenvalues₀_antitone hjk
  -- a vector orthogonal to the eigenvectors of `B` before `i` and of `A` after `i`
  let T : EuclideanSpace ℂ ι →ₗ[ℂ] ({j // j ≠ i} → ℂ) := LinearMap.pi fun j =>
    if p j < p i then (innerₛₗ ℂ (hB.eigenvectorBasis j)) else innerₛₗ ℂ (hA.eigenvectorBasis j)
  have hT : T.ker ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [finrank_euclideanSpace, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_subtype_lt (x := i) (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  have hker : ∀ j, j ≠ i → (if p j < p i then inner ℂ (hB.eigenvectorBasis j) v
      else inner ℂ (hA.eigenvectorBasis j) v) = 0 := fun j hj => by
    have h1 := congrFun (LinearMap.mem_ker.1 hv) ⟨j, hj⟩
    simp only [T, LinearMap.pi_apply, Pi.zero_apply] at h1
    split_ifs at h1 ⊢ <;> simpa using h1
  have hAv : ∀ j, p i < p j → inner ℂ (hA.eigenvectorBasis j) v = 0 := fun j hj => by
    have h1 := hker j fun e => by rw [e] at hj; exact lt_irrefl _ hj
    rwa [ite_eq_right hj.not_gt] at h1
  have hBv : ∀ j, p j < p i → inner ℂ (hB.eigenvectorBasis j) v = 0 := fun j hj => by
    have h1 := hker j fun e => by rw [e] at hj; exact lt_irrefl _ hj
    rwa [ite_eq_left hj] at h1
  have h1 : hA.eigenvalues i * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ A.mulVec v.ofLp).re := by
    rw [spectral_form hA, ← hA.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt (p j) (p i) with hj | hj
    · exact mul_le_mul_of_nonneg_right (ha _ _ hj) (sq_nonneg _)
    · simp [hAv j hj]
  have h2 : (star v.ofLp ⬝ᵥ B.mulVec v.ofLp).re ≤ hB.eigenvalues i * ‖v‖ ^ 2 := by
    rw [spectral_form hB, ← hB.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt (p i) (p j) with hj | hj
    · exact mul_le_mul_of_nonneg_right (hb _ _ hj) (sq_nonneg _)
    · simp [hBv j hj]
  have h3 := h v.ofLp
  rw [← EuclideanSpace.norm_sq_eq] at h3
  have h4 : 0 < ‖v‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  linarith

/-- The form of a matrix is at most its operator norm times the square norm. -/
private theorem spectral_form_le (G : Matrix ι ι ℂ) (v : ι → ℂ) :
    |(star v ⬝ᵥ G.mulVec v).re| ≤ opOn G Finset.univ Finset.univ * ∑ x, ‖v x‖ ^ 2 := by
  let w : EuclideanSpace ℂ (Finset.univ : Finset ι) := WithLp.toLp 2 fun x => v x
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (G.submatrix (fun x : (Finset.univ : Finset ι) => (x : ι))
      fun y : (Finset.univ : Finset ι) => (y : ι)))
  have h1 : inner ℂ w (T w) = star v ⬝ᵥ G.mulVec v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [dotProduct, Matrix.mulVec]
    refine (Finset.sum_coe_sort Finset.univ fun x => star (v x) * ∑ y, G x y * v y).symm ▸
      Finset.sum_congr rfl fun x _ => ?_
    exact congrArg (star (v x) * ·)
      (Finset.sum_coe_sort Finset.univ fun y => G (x : ι) y * v y)
  have h2 : ‖w‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_coe_sort Finset.univ fun x => ‖v x‖ ^ 2
  have h3 : opOn G Finset.univ Finset.univ = ‖T‖ := by simp only [opOn, T]
  rw [← h1, ← h2, h3]
  calc |(inner ℂ w (T w)).re| ≤ ‖inner ℂ w (T w)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖w‖ * ‖T w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖T‖ * ‖w‖) := mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg _)
    _ = ‖T‖ * ‖w‖ ^ 2 := by ring

/-- The ordered eigenvalues of two self-adjoint matrices at distance `δ` differ by at most `δ`. -/
private theorem spectral_dist {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ}
    (hAB : opOn (A - B) Finset.univ Finset.univ ≤ δ) (i : ι) :
    |hA.eigenvalues i - hB.eigenvalues i| ≤ δ := by
  have h : ∀ v : ι → ℂ, |(star v ⬝ᵥ A.mulVec v).re - (star v ⬝ᵥ B.mulVec v).re| ≤
      δ * ∑ x, ‖v x‖ ^ 2 := fun v => by
    rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec]
    exact (spectral_form_le _ v).trans
      (mul_le_mul_of_nonneg_right hAB (Finset.sum_nonneg fun x _ => sq_nonneg _))
  have h1 := spectral_weyl hA hB (c := δ) (fun v => by linarith [(abs_le.1 (h v)).2]) i
  have h2 := spectral_weyl hB hA (c := δ) (fun v => by linarith [(abs_le.1 (h v)).1]) i
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The ordered eigenvalues of two self-adjoint matrices at distance `δ` in operator norm differ by
at most `δ`; the pairs at which the test vanishes twice do not count, §9.1 [ss:density:1]. -/
theorem sum_eigen_close {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {δ ε : ℝ}
    (hAB : opOn (A - B) Finset.univ Finset.univ ≤ δ) {G : ℝ → ℝ}
    (hG : ∀ x y : ℝ, |x - y| ≤ δ → |G x - G y| ≤ ε) :
    |(∑ i, G (hA.eigenvalues i)) - ∑ i, G (hB.eigenvalues i)| ≤
      ε * ((Finset.univ.filter fun i => G (hA.eigenvalues i) ≠ 0).card +
        (Finset.univ.filter fun i => G (hB.eigenvalues i) ≠ 0).card) := by
  have hδ : 0 ≤ δ := le_trans (by unfold opOn; exact norm_nonneg _) hAB
  have hε : 0 ≤ ε := by simpa using hG 0 0 (by simpa using hδ)
  set sA := Finset.univ.filter fun i => G (hA.eigenvalues i) ≠ 0 with hsA
  set sB := Finset.univ.filter fun i => G (hB.eigenvalues i) ≠ 0 with hsB
  have h1 : ∀ i, |G (hA.eigenvalues i) - G (hB.eigenvalues i)| ≤
      if i ∈ sA ∪ sB then ε else 0 := by
    intro i
    split_ifs with hi
    · exact hG _ _ (spectral_dist hA hB hAB i)
    · simp only [hsA, hsB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_not] at hi
      simp [hi.1, hi.2]
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (G (hA.eigenvalues i) - G (hB.eigenvalues i))|
      ≤ ∑ i, |G (hA.eigenvalues i) - G (hB.eigenvalues i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if i ∈ sA ∪ sB then ε else 0 := Finset.sum_le_sum fun i _ => h1 i
    _ = ε * (sA ∪ sB).card := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ε * (sA.card + sB.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_union_le sA sB) hε

/-- The eigenvalues of the inverse are the inverses of the eigenvalues, which do not vanish. -/
private theorem spectral_sum_inv {K : Matrix n n ℂ} (hK : K.IsHermitian) (hu : IsUnit K.det)
    (hKi : K⁻¹.IsHermitian) (F : ℝ → ℝ) :
    (∀ i, hK.eigenvalues i ≠ 0) ∧
      ∑ i, F (hKi.eigenvalues i) = ∑ i, F (hK.eigenvalues i)⁻¹ := by
  have h0 : ∀ i, (hK.eigenvalues i : ℂ) ≠ 0 := by
    intro i
    have h1 := hu.ne_zero
    rw [hK.det_eq_prod_eigenvalues] at h1
    exact Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
  refine ⟨fun i h => h0 i (by rw [h, Complex.ofReal_zero]), ?_⟩
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hK.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have h1 : star U * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := by rw [hU]; exact Unitary.coe_mul_star_self _
  have hs : K = U * Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) * star U := by
    rw [hU]; exact hK.spectral_theorem
  have hDE : Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) *
      Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun j => mul_inv_cancel₀ (h0 j))
  have hinv : K⁻¹ = U * Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc K * (U * Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)⁻¹) * star U)
        = U * Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) * (star U * U) *
            Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)⁻¹) * star U := by
          conv_lhs => lhs; rw [hs]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, Matrix.mul_assoc U, hDE, Matrix.mul_one, h2]
  have hc : (K⁻¹).charpoly = (Matrix.diagonal fun j => (hK.eigenvalues j : ℂ)⁻¹).charpoly := by
    rw [hinv, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hr : (K⁻¹).charpoly.roots =
      Finset.univ.val.map fun j => (hK.eigenvalues j : ℂ)⁻¹ := by
    rw [hc, Matrix.charpoly_diagonal, ← Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun j => (hK.eigenvalues j : ℂ)⁻¹), Multiset.map_map,
      Finset.prod_eq_multiset_prod]
    simp only [Function.comp_def]
  rw [hKi.roots_charpoly_eq_eigenvalues] at hr
  have h3 := congrArg (fun s : Multiset ℂ => (s.map fun z => F z.re).sum) hr
  simpa [Function.comp_def, ← Complex.ofReal_inv] using h3

/-- The sum of a test over `J K⁻¹ J*` is its sum over the inverses of the eigenvalues of `K`, and
the number of indices with a nonzero value is at most the count of `K` at `S`. -/
private theorem spectral_side {K : Matrix n n ℂ} (hK : K.IsHermitian) (hu : IsUnit K.det)
    {J : Matrix ι n ℂ} (hJ : J.conjTranspose * J = 1)
    (hA : (J * K⁻¹ * J.conjTranspose).IsHermitian) {f G : ℝ → ℝ} {S : ℝ}
    (hS : ∀ x : ℝ, S ≤ |x| → f x = 0) (hG0 : G 0 = 0) (hG : ∀ x : ℝ, x ≠ 0 → G x⁻¹ = f x) :
    ∑ i, G (hA.eigenvalues i) = ∑ i, f (hK.eigenvalues i) ∧
      (Finset.univ.filter fun i => G (hA.eigenvalues i) ≠ 0).card ≤ specCount hK S := by
  have hsum : ∀ F : ℝ → ℝ, F 0 = 0 →
      ∑ i, F (hA.eigenvalues i) = ∑ i, F (hK.eigenvalues i)⁻¹ := fun F hF =>
    (sum_eigen_isometry hJ hK.inv hA hF).trans (spectral_sum_inv hK hu hK.inv F).2
  have h0 := (spectral_sum_inv hK hu hK.inv G).1
  refine ⟨(hsum G hG0).trans (Finset.sum_congr rfl fun i _ => hG _ (h0 i)), ?_⟩
  have h1 := hsum (fun x => if G x ≠ 0 then (1 : ℝ) else 0) (ite_eq_right (not_not.2 hG0))
  rw [Finset.sum_boole, Finset.sum_boole] at h1
  rw [Nat.cast_inj.1 h1]
  refine Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => ?_)
  rw [hG _ (h0 i)] at hi
  exact ((le_abs_self _).trans_lt (not_le.1 (mt (hS _) hi))).le

/-- Two invertible self-adjoint matrices with close inverses on a common space have close sums of a
test that vanishes for `|x| ≥ S`, §9.1 [ss:density:1]. -/
theorem sum_inv_close {K : Matrix n n ℂ} {K' : Matrix n' n' ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (hu : IsUnit K.det) (hu' : IsUnit K'.det) {J : Matrix ι n ℂ}
    {J' : Matrix ι n' ℂ} (hJ : J.conjTranspose * J = 1) (hJ' : J'.conjTranspose * J' = 1)
    {δ ε S : ℝ} (hop : opOn (J * K⁻¹ * J.conjTranspose - J' * K'⁻¹ * J'.conjTranspose)
      Finset.univ Finset.univ ≤ δ) {f : ℝ → ℝ} (hS : ∀ x : ℝ, S ≤ |x| → f x = 0)
    (hf : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → |x⁻¹ - y⁻¹| ≤ δ → |f x - f y| ≤ ε)
    (hf0 : ∀ x : ℝ, x ≠ 0 → |x⁻¹| ≤ δ → |f x| ≤ ε) (hε : 0 ≤ ε) :
    |(∑ i, f (hK.eigenvalues i)) - ∑ i, f (hK'.eigenvalues i)| ≤
      ε * (specCount hK S + specCount hK' S) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, G = fun x => if x = 0 then 0 else f x⁻¹ := ⟨_, rfl⟩
  have hG0 : G 0 = 0 := by rw [hGdef]; exact ite_eq_left rfl
  have hGne : ∀ x : ℝ, x ≠ 0 → G x = f x⁻¹ := fun x hx => by rw [hGdef]; exact ite_eq_right hx
  have hGinv : ∀ x : ℝ, x ≠ 0 → G x⁻¹ = f x := fun x hx => by
    rw [hGne _ (inv_ne_zero hx), inv_inv]
  have hA := Matrix.isHermitian_mul_mul_conjTranspose J hK.inv
  have hB := Matrix.isHermitian_mul_mul_conjTranspose J' hK'.inv
  have h := spectral_side hK hu hJ hA hS hG0 hGinv
  have h' := spectral_side hK' hu' hJ' hB hS hG0 hGinv
  have hGc : ∀ x y : ℝ, |x - y| ≤ δ → |G x - G y| ≤ ε := by
    intro x y hxy
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · rw [hx, hy, sub_self, abs_zero]
      exact hε
    · rw [hx, zero_sub, abs_neg] at hxy
      rw [hx, hG0, zero_sub, abs_neg, hGne y hy]
      exact hf0 _ (inv_ne_zero hy) (by rwa [inv_inv])
    · rw [hy, sub_zero] at hxy
      rw [hy, hG0, sub_zero, hGne x hx]
      exact hf0 _ (inv_ne_zero hx) (by rwa [inv_inv])
    · rw [hGne x hx, hGne y hy]
      exact hf _ _ (inv_ne_zero hx) (inv_ne_zero hy) (by rwa [inv_inv, inv_inv])
  rw [← h.1, ← h'.1]
  refine (sum_eigen_close hA hB hop hGc).trans (mul_le_mul_of_nonneg_left ?_ hε)
  exact_mod_cast add_le_add h.2 h'.2

end AndersonEdge
