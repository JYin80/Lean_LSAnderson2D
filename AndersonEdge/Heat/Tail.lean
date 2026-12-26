module

public import AndersonEdge.Cuts.Inputs
public import AndersonEdge.Cuts.Partition
public import AndersonEdge.Heat.Total

/-!
# The lower tail on tori

The first half of (9.3) [disp:density:3] on tori, for both signs of the energy: patches of side
`9⌈1/(h√s)⌉` for `s ≤ h⁻²`, the potential at one site beyond.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Weyl's inequality and the count -/

section Weyl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The coefficients of `M v` in the eigenbasis of `M`. -/
private theorem tail_coef {M : Matrix n n ℂ} (hM : M.IsHermitian) (v : n → ℂ) (i : n) :
    inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 (M.mulVec v)) =
      (hM.eigenvalues i : ℂ) * inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v) := by
  have h : Matrix.vecMul (star ⇑(hM.eigenvectorBasis i)) M =
      star (M.mulVec ⇑(hM.eigenvectorBasis i)) := by
    rw [Matrix.star_mulVec, hM.eq]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, Matrix.dotProduct_mulVec, h, hM.mulVec_eigenvectorBasis,
    star_smul, star_trivial, smul_dotProduct, Complex.real_smul, dotProduct_comm]

/-- The form of a self-adjoint matrix in its eigenbasis. -/
private theorem tail_form {M : Matrix n n ℂ} (hM : M.IsHermitian) (v : n → ℂ) :
    (star v ⬝ᵥ M.mulVec v).re =
      ∑ i, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v)‖ ^ 2 := by
  have h1 : star v ⬝ᵥ M.mulVec v = inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 (M.mulVec v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h1, ← hM.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tail_coef, ← inner_conj_symm (WithLp.toLp 2 v), mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Weyl's inequality: the ordered eigenvalues are monotone in the form, with a shift. -/
private theorem tail_weyl {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ v : n → ℂ, (star v ⬝ᵥ A.mulVec v).re ≤ (star v ⬝ᵥ B.mulVec v).re + c * ∑ x, ‖v x‖ ^ 2)
    (i : n) : hA.eigenvalues i ≤ hB.eigenvalues i + c := by
  let σ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) : _ ≃ n).symm
  have ha : ∀ j k, σ j ≤ σ k → hA.eigenvalues k ≤ hA.eigenvalues j := fun j k hjk =>
    hA.eigenvalues₀_antitone hjk
  have hb : ∀ j k, σ j ≤ σ k → hB.eigenvalues k ≤ hB.eigenvalues j := fun j k hjk =>
    hB.eigenvalues₀_antitone hjk
  -- A vector orthogonal to the upper vectors of `B` and to the lower vectors of `A`.
  let f : EuclideanSpace ℂ n →ₗ[ℂ] ({j // j ≠ i} → ℂ) := LinearMap.pi fun j =>
    if σ j < σ i then (innerₛₗ ℂ (hB.eigenvectorBasis j)) else innerₛₗ ℂ (hA.eigenvectorBasis j)
  have hf : f.ker ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [finrank_euclideanSpace, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_subtype_lt (x := i) (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have hv' : ∀ j, j ≠ i → (if σ j < σ i then inner ℂ (hB.eigenvectorBasis j) v
      else inner ℂ (hA.eigenvectorBasis j) v) = 0 := fun j hj => by
    have := congrFun (LinearMap.mem_ker.1 hv) ⟨j, hj⟩
    simp only [f, LinearMap.pi_apply, Pi.zero_apply] at this
    split_ifs at this ⊢ <;> simpa using this
  have hA1 : ∀ j, σ i < σ j → inner ℂ (hA.eigenvectorBasis j) v = 0 := fun j hj => by
    simpa [hj.not_gt] using hv' j fun e => by simp [e] at hj
  have hB1 : ∀ j, σ j < σ i → inner ℂ (hB.eigenvectorBasis j) v = 0 := fun j hj => by
    simpa [hj] using hv' j fun e => by simp [e] at hj
  have h1 : hA.eigenvalues i * ‖v‖ ^ 2 ≤ (star ⇑v ⬝ᵥ A.mulVec ⇑v).re := by
    rw [tail_form hA, ← hA.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt (σ j) (σ i) with hj | hj
    · exact mul_le_mul_of_nonneg_right (ha _ _ hj) (sq_nonneg _)
    · rw [hA1 j hj]
      simp
  have h2 : (star ⇑v ⬝ᵥ B.mulVec ⇑v).re ≤ hB.eigenvalues i * ‖v‖ ^ 2 := by
    rw [tail_form hB, ← hB.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt (σ i) (σ j) with hj | hj
    · exact mul_le_mul_of_nonneg_right (hb _ _ hj) (sq_nonneg _)
    · rw [hB1 j hj]
      simp
  have h3 := h ⇑v
  rw [← EuclideanSpace.norm_sq_eq] at h3
  have h4 : 0 < ‖v‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  linarith

omit [DecidableEq n] in
/-- Two forms differ by at most the sum of the norms of the entries of the difference. -/
private theorem tail_form_sub (A B : Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ A.mulVec v).re ≤ (star v ⬝ᵥ B.mulVec v).re +
      (∑ x, ∑ y, ‖A x y - B x y‖) * ∑ x, ‖v x‖ ^ 2 := by
  have hv : ∀ x, ‖v x‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := fun x =>
    Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have h1 : star v ⬝ᵥ A.mulVec v - star v ⬝ᵥ B.mulVec v =
      ∑ x, ∑ y, star (v x) * ((A x y - B x y) * v y) := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Pi.star_apply, Finset.mul_sum]
  have h2 : ‖star v ⬝ᵥ A.mulVec v - star v ⬝ᵥ B.mulVec v‖ ≤
      (∑ x, ∑ y, ‖A x y - B x y‖) * ∑ x, ‖v x‖ ^ 2 := by
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
    nlinarith [mul_le_mul_of_nonneg_left (hv x) (norm_nonneg (A x y - B x y)),
      mul_le_mul_of_nonneg_left (hv y) (norm_nonneg (A x y - B x y)),
      mul_nonneg (norm_nonneg (A x y - B x y)) (sq_nonneg (‖v x‖ - ‖v y‖))]
  have h3 := (Complex.re_le_norm _).trans h2
  rw [Complex.sub_re] at h3
  linarith

/-- The ordered eigenvalues depend continuously on the matrix. -/
private theorem tail_eigen_continuous {X : Type*} [TopologicalSpace X] {K : X → Matrix n n ℂ}
    (hK : ∀ x, (K x).IsHermitian) (hc : Continuous K) (i : n) :
    Continuous fun x => (hK x).eigenvalues i := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have h0 : Filter.Tendsto (fun x => ∑ a, ∑ b, ‖K x a b - K x₀ a b‖) (nhds x₀) (nhds 0) := by
    have hcont : Continuous fun x => ∑ a, ∑ b, ‖K x a b - K x₀ a b‖ :=
      continuous_finsetSum _ fun a _ => continuous_finsetSum _
        fun b _ => ((hc.matrix_elem a b).sub continuous_const).norm
    simpa using hcont.tendsto x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h0
  have h1 := tail_weyl (hK x) (hK x₀) (tail_form_sub (K x) (K x₀)) i
  have h2 := tail_weyl (hK x₀) (hK x) (tail_form_sub (K x₀) (K x)) i
  simp only [norm_sub_rev (K x₀ _ _)] at h2
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor <;> linarith

/-- The count is measurable in the parameters of the matrix. -/
private theorem tail_count_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {K : X → Matrix n n ℂ} (hK : ∀ x, (K x).IsHermitian)
    (hc : Continuous K) (T : ℝ) : Measurable fun x => (specCount (hK x) T : ℝ≥0∞) := by
  have h : ∀ x, (specCount (hK x) T : ℝ≥0∞) =
      ∑ i, (Set.Iic T).indicator (fun _ => (1 : ℝ≥0∞)) ((hK x).eigenvalues i) := fun x => by
    rw [specCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Set.indicator_apply, Set.mem_Iic, Nat.cast_one]
  simp only [h]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_const.indicator measurableSet_Iic).comp
    (tail_eigen_continuous hK hc i).measurable

/-- The count is read off the roots of the characteristic polynomial. -/
private theorem tail_count_roots {m : Type*} [Fintype m] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {d : m → ℝ}
    (h : K.charpoly = ∏ j, (Polynomial.X - Polynomial.C (d j : ℂ))) (T : ℝ) :
    specCount hK T = (Finset.univ.filter fun j => d j ≤ T).card := by
  have hr := hK.roots_charpoly_eq_eigenvalues
  rw [h, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.X_sub_C_ne_zero _)] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have hm := congrArg (Multiset.countP fun z : ℂ => z.re ≤ T) hr
  rw [Multiset.countP_map, Multiset.countP_map] at hm
  simpa [specCount, Finset.card, Finset.filter] using hm.symm

/-- The count of a diagonal matrix. -/
private theorem tail_count_diagonal {d : n → ℝ}
    (hd : (Matrix.diagonal fun x => (d x : ℂ)).IsHermitian) (T : ℝ) :
    specCount hd T = (Finset.univ.filter fun x => d x ≤ T).card :=
  tail_count_roots hd (Matrix.charpoly_diagonal _) T

/-- The compression to the whole index set has the same count. -/
private theorem tail_count_univ {K : Matrix n n ℂ} (hK : K.IsHermitian) (T : ℝ) :
    specCount (compress_isHermitian hK Finset.univ) T = specCount hK T := by
  let e : n ≃ (Finset.univ : Finset n) :=
    (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x).symm
  have h : compress K Finset.univ = Matrix.reindex e e K := by
    ext x y
    rfl
  exact tail_count_roots _ (by rw [h, Matrix.charpoly_reindex, hK.charpoly_eq]; rfl) T

/-- The count of a positive multiple. -/
private theorem tail_count_smul {K K' : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian)
    {s : ℝ} (hs : 0 < s) (h : K' = (s : ℂ) • K) (T : ℝ) :
    specCount hK' (s * T) = specCount hK T := by
  set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : K = U * Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) * star U :=
    hK.spectral_theorem
  have h3 : (s : ℂ) • Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) =
      Matrix.diagonal fun j => ((s * hK.eigenvalues j : ℝ) : ℂ) := by
    rw [← Matrix.diagonal_smul]
    refine congrArg Matrix.diagonal (funext fun j => ?_)
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have h5 : K' = U * ((Matrix.diagonal fun j => ((s * hK.eigenvalues j : ℝ) : ℂ)) * star U) := by
    rw [← h3, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, h]
    exact congrArg _ h2
  have h4 : K'.charpoly = ∏ j, (Polynomial.X -
      Polynomial.C ((s * hK.eigenvalues j : ℝ) : ℂ)) := by
    rw [h5, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  rw [tail_count_roots hK' h4, specCount]
  simp only [mul_le_mul_iff_right₀ hs]

end Weyl

/-! ### The matrix `K` on the torus -/

section Torus

variable {l : ℕ} [NeZero l]

/-- A site of the torus has four steps, counted with multiplicity. -/
private theorem tail_hop_row (x : Site l) : ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have h : ∀ y, ‖hopping l x y‖ ≤ (if y = x + (1, 0) then 1 else 0) +
      (if y = x - (1, 0) then 1 else 0) + (if y = x + (0, 1) then 1 else 0) +
      (if y = x - (0, 1) then (1 : ℝ) else 0) := by
    intro y
    have h1 : ∀ P : Prop, ∀ _ : Decidable P, ‖(if P then (1 : ℂ) else 0)‖ = if P then 1 else 0 := by
      intro P _
      split_ifs <;> simp
    simp only [hopping, Matrix.of_apply]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> exact (h1 _ _).le
  refine (Finset.sum_le_sum fun y _ => h y).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- The entries of `K` off the diagonal. -/
private theorem tail_offdiag {sg κ : ℝ} (hsg : IsEdgeSign sg) (hκ : 0 ≤ κ)
    (lam E : ℝ) (V : Site l → ℝ) {x y : Site l} (h : x ≠ y) :
    ‖torusK sg lam κ E V x y‖ = κ * ‖hopping l x y‖ := by
  have h1 : ‖(sg : ℂ)‖ = 1 := by
    rcases hsg with rfl | rfl <;> simp
  simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul, mul_zero, add_zero, zero_sub]
  rw [norm_mul, norm_neg, norm_mul, h1, one_mul, Complex.norm_real, Real.norm_of_nonneg hκ]

/-- `A ≤ 4` in absolute value, §9.1 [ss:density:1]. -/
private theorem tail_hop_form (v : Site l → ℂ) :
    ‖star v ⬝ᵥ (hopping l).mulVec v‖ ≤ 4 * ∑ x, ‖v x‖ ^ 2 := by
  have hH : (hopping l).IsHermitian := Anderson2D.hopping_isHermitian
  have hsym : ∀ x y, ‖hopping l x y‖ = ‖hopping l y x‖ := fun x y => by
    rw [← hH.apply x y, norm_star]
  have h1 : star v ⬝ᵥ (hopping l).mulVec v = ∑ x, ∑ y, star (v x) * (hopping l x y * v y) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  have h2 : ∑ x, ∑ y, ‖hopping l x y‖ * ‖v x‖ ^ 2 ≤ 4 * ∑ x, ‖v x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (tail_hop_row x) (sq_nonneg _)
  have h3 : ∑ x, ∑ y, ‖hopping l x y‖ * ‖v y‖ ^ 2 ≤ 4 * ∑ x, ‖v x‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) h2
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym]
  have h4 : ‖star v ⬝ᵥ (hopping l).mulVec v‖ ≤ ∑ x, ∑ y,
      (‖hopping l x y‖ * ‖v x‖ ^ 2 + ‖hopping l x y‖ * ‖v y‖ ^ 2) / 2 := by
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
    rw [norm_mul, norm_mul, norm_star]
    nlinarith [mul_nonneg (norm_nonneg (hopping l x y)) (sq_nonneg (‖v x‖ - ‖v y‖))]
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at h4
  linarith

/-- `K ≥ κ (E - 4 - λ V)` as forms, for both signs, §9.1 [ss:density:1]. -/
private theorem tail_diag_form {sg κ : ℝ} (hsg : IsEdgeSign sg) (hκ : 0 ≤ κ) (lam E : ℝ)
    (V : Site l → ℝ) (v : Site l → ℂ) :
    (star v ⬝ᵥ (Matrix.diagonal fun x => ((κ * (E - 4 - lam * V x) : ℝ) : ℂ)).mulVec v).re ≤
      (star v ⬝ᵥ (torusK sg lam κ E V).mulVec v).re + 0 * ∑ x, ‖v x‖ ^ 2 := by
  have h1 : torusK sg lam κ E V = (Matrix.diagonal fun x => ((κ * (E - 4 - lam * V x) : ℝ) : ℂ)) +
      ((4 * κ : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - ((κ * sg : ℝ) : ℂ) • hopping l := by
    ext x y
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have h2 : (star v ⬝ᵥ v) = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  have h3 : sg * (star v ⬝ᵥ (hopping l).mulVec v).re ≤ 4 * ∑ x, ‖v x‖ ^ 2 := by
    refine le_trans ?_ (tail_hop_form v)
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rcases hsg with rfl | rfl
    · rw [one_mul]
      exact le_abs_self _
    · rw [neg_one_mul]
      exact neg_le_abs _
  rw [h1, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, h2,
    smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  nlinarith [mul_le_mul_of_nonneg_left h3 hκ]

/-- `K` is continuous in the potential. -/
private theorem tail_continuous (sg lam κ E : ℝ) :
    Continuous fun V : Site l → ℝ => torusK sg lam κ E V := by
  unfold torusK torusH
  have h : Continuous fun V : Site l → ℝ =>
      (Matrix.diagonal fun x => ((lam * V x : ℝ) : ℂ) : Matrix (Site l) (Site l) ℂ) :=
    Continuous.matrix_diagonal (continuous_pi fun x => by fun_prop)
  exact (continuous_const.sub (continuous_const.add h)).const_smul (κ : ℂ)

/-- A compression of `K` is continuous in the potential. -/
private theorem tail_compress_continuous (sg lam κ E : ℝ) (D : Finset (Site l)) :
    Continuous fun V : Site l → ℝ => compress (torusK sg lam κ E V) D :=
  (tail_continuous sg lam κ E).matrix_submatrix _ _

/-- Raising the energy by `t` raises the eigenvalues of a compression by at most `κ t`. -/
private theorem tail_energy_shift (sg lam κ E t : ℝ) (V : Site l → ℝ) (D : Finset (Site l))
    (i : D) :
    (compress_isHermitian (torusK_isHermitian sg lam κ (E + t) V) D).eigenvalues i ≤
      (compress_isHermitian (torusK_isHermitian sg lam κ E V) D).eigenvalues i + κ * t := by
  refine tail_weyl _ _ (fun v => le_of_eq ?_) i
  have h1 : compress (torusK sg lam κ (E + t) V) D = compress (torusK sg lam κ E V) D +
      ((κ * t : ℝ) : ℂ) • (1 : Matrix D D ℂ) := by
    ext x y
    simp only [compress, torusK, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
    split_ifs <;> push_cast <;> ring
  have h2 : (star v ⬝ᵥ v) = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, h2, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]

end Torus

/-- `c_h ≥ 0`: the shifted edge is at least four for `h ≤ 1`, (2.1) [eq:shift]. -/
private theorem tail_edge_ge {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : 4 ≤ shiftedEdge h := by
  have h2 : 1 ≤ invDisorder h := by
    unfold invDisorder
    exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hh.le h1)
  have h3 : 0 ≤ edgeShift h := by
    unfold edgeShift
    exact mul_nonneg (by positivity) (Real.log_nonneg h2)
  unfold shiftedEdge
  nlinarith [mul_nonneg (sq_nonneg h) h3]

/-- The parameters of the patches: `K_h / s` has the kinetic coefficient `(h√s)⁻² ≤ L²`,
§9.1 [ss:density:1]. -/
private theorem tail_scale {h s : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hs : 1 ≤ s)
    (hhs : h * Real.sqrt s ≤ 1) : 0 < h * Real.sqrt s ∧ 1 ≤ scaleLen h s ∧
      1 ≤ (scaleLen h s : ℝ) * (h * Real.sqrt s) ∧
      (scaleLen h s : ℝ) * (h * Real.sqrt s) ≤ 2 ∧
      IsScale h s ((h * Real.sqrt s) ^ 2)⁻¹ := by
  have hσ : 0 < h * Real.sqrt s := mul_pos hh (Real.sqrt_pos.2 (by linarith))
  have h2 : 1 / (h * Real.sqrt s) ≤ scaleLen h s := Nat.le_ceil _
  have h3 : (scaleLen h s : ℝ) < 1 / (h * Real.sqrt s) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 := (div_le_iff₀ hσ).1 h2
  have h5 := mul_le_mul_of_nonneg_right h3.le hσ.le
  rw [add_mul, one_div, inv_mul_cancel₀ hσ.ne'] at h5
  refine ⟨hσ, Nat.one_le_ceil_iff.2 (by positivity), h4, by linarith, hh, h1, hs, hhs, ?_, ?_⟩
  · rw [inv_mul_cancel₀ (by positivity)]
  · rw [← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) h2 2

/-- The upper tail of a standard Gaussian variable. -/
private theorem tail_gauss {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.gaussianReal 0 1 {x | a ≤ x} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
  have h1 := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := ProbabilityTheory.gaussianReal 0 1) (X := id) a ha
    (ProbabilityTheory.integrable_exp_mul_gaussianReal a)
  have h2 : ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal 0 1) a =
      Real.exp (a ^ 2 / 2) := by
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp
  rw [h2, ← Real.exp_add, show -a * a + a ^ 2 / 2 = -(a ^ 2 / 2) by ring] at h1
  simp only [id] at h1
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h1

/-- Half of an exponential rate pays for one power. -/
private theorem tail_absorb {c : ℝ} (hc : 0 < c) (s : ℝ) :
    s * Real.exp (-(2 * c * s)) ≤ c⁻¹ * Real.exp (-(c * s)) := by
  have h1 : c * s ≤ Real.exp (c * s) := by linarith [Real.add_one_le_exp (c * s)]
  have h2 : Real.exp (-(2 * c * s)) = Real.exp (-(c * s)) * Real.exp (-(c * s)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (c * s) * Real.exp (-(c * s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c * s))).le
  rw [h3] at h4
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [← mul_le_mul_iff_right₀ hc, mul_inv_cancel₀ hc.ne']
  linarith

/-! ### One patch -/

/-- On a patch with a gap at the energy raised by `2/3` there is no level through `-3/4`; on every
patch the count is at most the weight, §9.1 [ss:density:1]. -/
private theorem tail_patch_count {l : ℕ} [NeZero l] {sg h κ E t : ℝ} (ht : κ * t = 2 / 3)
    (D : Finset (Site l)) (V : Site l → ℝ) :
    (HasGap sg h κ (E + t) (2 / 3 / 4) D V →
      specCount (compress_isHermitian (torusK_isHermitian sg h κ E V) D) (-(3 / 4)) = 0) ∧
    (specCount (compress_isHermitian (torusK_isHermitian sg h κ E V) D) (-(3 / 4)) : ℝ) ≤
      boxWeight sg h κ E D V := by
  constructor
  · intro hg
    rw [specCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have h1 := hg i
    have h2 := tail_energy_shift sg h κ E t V D i
    rw [ht] at h2
    linarith
  · have h1 := (opWeight_spec (compress_isHermitian (torusK_isHermitian sg h κ E V) D)).2.1 0 le_rfl
    rw [add_zero, mul_one] at h1
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card
      (Finset.monotone_filter_right _ fun i _ hi => ?_))) h1
    linarith

/-- The mean count through `-3/4` of `K_h / s` on one patch of radius `9L`, `L = ⌈1/(h√s)⌉`,
§9.1 [ss:density:1]. -/
theorem patchCount_tail : ∃ (b : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ sg h s : ℝ, IsEdgeSign sg →
    0 < h → h ≤ 1 → 1 ≤ s → h * Real.sqrt s ≤ 1 → ∀ (l : ℕ) [NeZero l], b * scaleLen h s ≤ l →
    ∀ x : Site l,
      ∫⁻ V, (specCount (compress_isHermitian (torusK_isHermitian sg h ((h * Real.sqrt s) ^ 2)⁻¹
          (shiftedEdge h) V) (tball x (9 * scaleLen h s))) (-(3 / 4)) : ℝ≥0∞) ∂noiseLaw l ≤
        ENNReal.ofReal (C * Real.exp (-(c * s))) := by
  obtain ⟨b₀, c, C₁, hc, hC₁, hgap⟩ := dirGap_prob (τ₀ := 2 / 3) (by norm_num)
  obtain ⟨C₂, hmom⟩ := dirWeight_moment
  refine ⟨max b₀ 2, c / 2, 81 ^ 2 * max (C₂ 2) 0 + 81 * C₁, by positivity, by positivity, ?_⟩
  intro sg h s hsg hh h1 hs hhs l _ hl x
  obtain ⟨hσ, hL, -, -, hS⟩ := tail_scale hh h1 hs hhs
  have hL0 : (0 : ℝ) < scaleLen h s := by exact_mod_cast hL
  have hratio : ((9 * scaleLen h s : ℕ) : ℝ) / scaleLen h s = 9 := by
    push_cast
    field_simp
  have hLρ : scaleLen h s ≤ 9 * scaleLen h s := by omega
  have hP := hgap sg h s _ (shiftedEdge h + 2 / 3 * (h * Real.sqrt s) ^ 2) hsg hS le_rfl l
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hl) x _ hLρ _ subset_rfl
  have hW := hmom sg h s _ (shiftedEdge h) 1 hsg hS le_rfl (by simp) l
    ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hl) x _ hLρ _ subset_rfl 2
  rw [hratio] at hP hW
  have hκ : ((h * Real.sqrt s) ^ 2)⁻¹ * (2 / 3 * (h * Real.sqrt s) ^ 2) = 2 / 3 := by
    field_simp
  set D := tball x (9 * scaleLen h s) with hD
  set κ := ((h * Real.sqrt s) ^ 2)⁻¹ with hκdef
  set G : Set (Site l → ℝ) :=
    {V | ¬HasGap sg h κ (shiftedEdge h + 2 / 3 * (h * Real.sqrt s) ^ 2) (2 / 3 / 4) D V} with hG
  set θ := Real.exp (-(c / 2 * s)) with hθ
  have hθ0 : 0 < θ := Real.exp_pos _
  -- The arithmetic mean replaces the Cauchy-Schwarz inequality.
  have hpt : ∀ V, (specCount (compress_isHermitian (torusK_isHermitian sg h κ
      (shiftedEdge h) V) D) (-(3 / 4)) : ℝ≥0∞) ≤
      ENNReal.ofReal θ * ENNReal.ofReal (boxWeight sg h κ (shiftedEdge h) D V ^ 2) +
        ENNReal.ofReal θ⁻¹ * G.indicator 1 V := by
    intro V
    obtain ⟨p1, p2⟩ := tail_patch_count (sg := sg) (h := h) (E := shiftedEdge h) hκ D V
    by_cases hV : V ∈ G
    · rw [Set.indicator_of_mem hV, Pi.one_apply, mul_one, ← ENNReal.ofReal_mul hθ0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal (p2.trans ?_)
      set W := boxWeight sg h κ (shiftedEdge h) D V
      have e1 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ0.ne'
      have e2 : 0 < θ⁻¹ := inv_pos.2 hθ0
      have e3 : 0 ≤ θ⁻¹ * (θ * W - 1) ^ 2 := by positivity
      have e4 : θ⁻¹ * (θ * W - 1) ^ 2 = θ * W ^ 2 - 2 * W + θ⁻¹ := by
        field_simp
        ring
      have e5 : 0 ≤ θ * W ^ 2 := by positivity
      linarith
    · rw [p1 (not_not.1 hV), Nat.cast_zero]
      exact zero_le
  have hmeas : Measurable fun V : Site l → ℝ =>
      ENNReal.ofReal θ * ENNReal.ofReal (boxWeight sg h κ (shiftedEdge h) D V ^ 2) :=
    (((opWeight_continuous (fun V => compress_isHermitian (torusK_isHermitian sg h κ
      (shiftedEdge h) V) D) (tail_compress_continuous sg h κ _ D)).pow 2).measurable.ennreal_ofReal
        ).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right hW _)
    (mul_le_mul_right ((lintegral_indicator_one_le G).trans hP) _)).trans ?_
  rw [← ENNReal.ofReal_mul hθ0.le, ← ENNReal.ofReal_mul (by positivity)]
  have hθ2 : Real.exp (-c * s) = θ * θ := by
    rw [hθ, ← Real.exp_add]
    ring_nf
  have e1 : θ⁻¹ * (C₁ * 9 ^ 2 * Real.exp (-c * s)) = 81 * C₁ * θ := by
    rw [hθ2]
    field_simp
    norm_num
  have e2 : θ * (C₂ 2 * (9 ^ 2 * 1) ^ 2) ≤ θ * (81 ^ 2 * max (C₂ 2) 0) := by
    refine mul_le_mul_of_nonneg_left ?_ hθ0.le
    linarith [le_max_left (C₂ 2) 0]
  rw [e1]
  refine (add_le_add (ENNReal.ofReal_le_ofReal e2) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-! ### The sum over the patches -/

/-- The count of the torus through `-s` is at most the sum over the patches of the counts through
`-3/4` of `K_h / s`: the localization error is at most `1/4`, §9.1 [ss:density:1]. -/
theorem torusCount_patch_le {sg h s : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (h1 : h ≤ 1)
    (hs : 1 ≤ s) (hhs : h * Real.sqrt s ≤ 1) {l : ℕ} [NeZero l] (hl : 18 * scaleLen h s ≤ l)
    (V : Site l → ℝ) :
    specCount (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V) (-s) ≤
      ∑ c ∈ hatNodes l (9 * scaleLen h s),
        specCount (compress_isHermitian (torusK_isHermitian sg h ((h * Real.sqrt s) ^ 2)⁻¹
          (shiftedEdge h) V) (tball c (9 * scaleLen h s))) (-(3 / 4)) := by
  obtain ⟨hσ, hL, -, -, hS⟩ := tail_scale hh h1 hs hhs
  have hs0 : 0 < s := by linarith
  have hL0 : (0 : ℝ) < scaleLen h s := by exact_mod_cast hL
  have hκL := hS.kappa_le
  set κ := ((h * Real.sqrt s) ^ 2)⁻¹ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hscale : torusK sg h (h ^ 2)⁻¹ (shiftedEdge h) V =
      (s : ℂ) • torusK sg h κ (shiftedEdge h) V := by
    have e : (h ^ 2)⁻¹ = s * κ := by
      rw [hκ, mul_pow, Real.sq_sqrt hs0.le]
      field_simp
    rw [e, torusK, torusK, smul_smul, Complex.ofReal_mul]
  have h2 := tail_count_smul (torusK_isHermitian sg h κ (shiftedEdge h) V)
    (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V) hs0 hscale (-1)
  rw [mul_neg_one] at h2
  rw [h2, ← tail_count_univ]
  obtain ⟨w, -, hsupp, hsq, hgrad⟩ := torusHats (l := l) (a := 9 * scaleLen h s) (by omega)
    (by omega)
  have hcost : ∀ x ∈ (Finset.univ : Finset (Site l)), ∑ y ∈ (Finset.univ : Finset (Site l)),
      (∑ c ∈ hatNodes l (9 * scaleLen h s), (w c x - w c y) ^ 2) *
        ‖torusK sg h κ (shiftedEdge h) V x y‖ ≤ 2 * (1 / 4) := by
    intro x _
    have key : ∀ y, (∑ c ∈ hatNodes l (9 * scaleLen h s), (w c x - w c y) ^ 2) *
        ‖torusK sg h κ (shiftedEdge h) V x y‖ ≤
          (Real.pi / (9 * scaleLen h s : ℕ)) ^ 2 * κ * ‖hopping l x y‖ := by
      intro y
      by_cases hxy : x = y
      · subst hxy
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, zero_mul]
        positivity
      rw [tail_offdiag hsg hκ0 h _ V hxy, mul_assoc]
      by_cases h0 : hopping l x y = 0
      · rw [h0, norm_zero, mul_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hgrad x y h0).1 (by positivity)
    refine (Finset.sum_le_sum fun y _ => key y).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (tail_hop_row x) (by positivity)).trans ?_
    have hπ : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have e1 : (Real.pi / (9 * scaleLen h s : ℕ)) ^ 2 * κ ≤ Real.pi ^ 2 / 81 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hκL (sq_nonneg Real.pi)]
    linarith
  have h3 := specCount_partition (torusK_isHermitian sg h κ (shiftedEdge h) V)
    (fun x _ => hsq x) hcost (X := fun c => tball c (9 * scaleLen h s))
    (fun c _ x _ hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsupp c x hx).le⟩) (-1)
  rwa [show (-1 + 1 / 4 : ℝ) = -(3 / 4) by norm_num] at h3

/-! ### The potential at one site -/

/-- For `s ≥ h⁻²` the mean count through `-s` is bounded by the potential at one site, with
`A ≤ 4`, §9.1 [ss:density:1]. -/
theorem torusCount_high {sg h s : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (h1 : h ≤ 1) (hs : 1 ≤ s)
    (hhs : 1 ≤ h ^ 2 * s) (l : ℕ) [NeZero l] :
    ∫⁻ V, (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) (-s) : ℝ≥0∞)
        ∂noiseLaw l ≤ ENNReal.ofReal (s * Real.exp (-(s / 2)) * (l * h) ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hκ : 0 < (h ^ 2)⁻¹ := by positivity
  -- A level through `-s` needs a site with `V ≥ h s`.
  have hpt : ∀ V : Site l → ℝ,
      (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) (-s) : ℝ≥0∞) ≤
        ∑ x, (Function.eval x ⁻¹' {a : ℝ | h * s ≤ a}).indicator 1 V := by
    intro V
    have hd : (Matrix.diagonal fun x : Site l =>
        (((h ^ 2)⁻¹ * (shiftedEdge h - 4 - h * V x) : ℝ) : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal _)
    have h2 : specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) (-s) ≤
        (Finset.univ.filter fun x : Site l => h * s ≤ V x).card := by
      refine le_trans (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => ?_))
        ((tail_count_diagonal hd (-s)).le.trans (Finset.card_le_card
          (Finset.monotone_filter_right _ fun x _ hx => ?_)))
      · have := tail_weyl hd (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V)
          (tail_diag_form hsg hκ.le h (shiftedEdge h) V) i
        linarith
      · rw [inv_mul_le_iff₀ (by positivity)] at hx
        have h3 := tail_edge_ge hh h1
        refine le_of_mul_le_mul_left ?_ hh
        nlinarith
    refine (Nat.cast_le.2 h2).trans (le_of_eq ?_)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : h * s ≤ V x
    · rw [ite_eq_left hx, Set.indicator_of_mem
        (show V ∈ Function.eval x ⁻¹' {a : ℝ | h * s ≤ a} from hx),
        Nat.cast_one, Pi.one_apply]
    · rw [ite_eq_right hx, Set.indicator_of_notMem
        (show V ∉ Function.eval x ⁻¹' {a : ℝ | h * s ≤ a} from hx)]
  have hmeas : MeasurableSet {a : ℝ | h * s ≤ a} := measurableSet_Ici
  have hsite : ∀ x : Site l, noiseLaw l (Function.eval x ⁻¹' {a : ℝ | h * s ≤ a}) ≤
      ENNReal.ofReal (Real.exp (-(s / 2))) := by
    intro x
    have h2 := measurePreserving_eval (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) x
    rw [noiseLaw, h2.measure_preimage hmeas.nullMeasurableSet]
    refine (tail_gauss (by positivity)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith [mul_le_mul_of_nonneg_right hhs hs0.le]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun x _ =>
    measurable_one.indicator (measurable_pi_apply x hmeas)]
  refine (Finset.sum_le_sum fun x _ => (lintegral_indicator_one_le _).trans (hsite x)).trans ?_
  have hcard : Fintype.card (Site l) = l ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h3 : (l : ℝ) ^ 2 * 1 ≤ (l : ℝ) ^ 2 * (h ^ 2 * s) :=
    mul_le_mul_of_nonneg_left hhs (sq_nonneg _)
  calc (l : ℝ) ^ 2 * Real.exp (-(s / 2)) ≤ (l : ℝ) ^ 2 * (h ^ 2 * s) * Real.exp (-(s / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by ring

/-! ### Both ranges -/

/-- The number of patches of side `9L` per scaled area is at most `s / 36`,
§9.1 [ss:density:1]. -/
private theorem tail_nodes_card {h s : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hs : 1 ≤ s)
    (hhs : h * Real.sqrt s ≤ 1) {l : ℕ} [NeZero l] (hl : 18 * scaleLen h s ≤ l) :
    ((hatNodes l (9 * scaleLen h s)).card : ℝ) ≤ s * (l * h) ^ 2 / 36 := by
  obtain ⟨hσ, hL, hLσ, -, -⟩ := tail_scale hh h1 hs hhs
  have hL0 : (0 : ℝ) < scaleLen h s := by exact_mod_cast hL
  have hl' : 18 * (scaleLen h s : ℝ) ≤ l := by exact_mod_cast hl
  have h2 : ((hatNodes l (9 * scaleLen h s)).card : ℝ) ≤
      (hatNum l (9 * scaleLen h s) : ℝ) ^ 2 := by
    have : (hatNodes l (9 * scaleLen h s)).card ≤ hatNum l (9 * scaleLen h s) ^ 2 := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_product, Finset.card_range, sq]
    exact_mod_cast this
  have h3 : (hatNum l (9 * scaleLen h s) : ℝ) * (6 * scaleLen h s) ≤ l := by
    have h4 : hatNum l (9 * scaleLen h s) * (9 * scaleLen h s) ≤ l + 9 * scaleLen h s :=
      (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have h5 : (hatNum l (9 * scaleLen h s) : ℝ) * (9 * scaleLen h s) ≤ l + 9 * scaleLen h s := by
      exact_mod_cast h4
    linarith
  have h6 : (hatNum l (9 * scaleLen h s) : ℝ) * 6 ≤ l * (h * Real.sqrt s) := by
    calc (hatNum l (9 * scaleLen h s) : ℝ) * 6 ≤
          (hatNum l (9 * scaleLen h s) : ℝ) * 6 * (scaleLen h s * (h * Real.sqrt s)) :=
          le_mul_of_one_le_right (by positivity) hLσ
      _ = (hatNum l (9 * scaleLen h s) : ℝ) * (6 * scaleLen h s) * (h * Real.sqrt s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hσ.le
  have h7 := pow_le_pow_left₀ (by positivity) h6 2
  have h8 : (l * (h * Real.sqrt s)) ^ 2 = s * (l * h) ^ 2 := by
    rw [← mul_assoc, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [h8] at h7
  linarith

/-- The first half of (9.3) [disp:density:3] on tori, for the count with multiplicity. -/
theorem torusCount_tail : ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ sg h : ℝ, IsEdgeSign sg → 0 < h →
    h ≤ 1 → ∀ (l : ℕ) [NeZero l], r₀ ≤ l * h → ∀ s : ℝ, 1 ≤ s →
      ∫⁻ V, (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) (-s) : ℝ≥0∞)
        ∂noiseLaw l ≤ ENNReal.ofReal (C * Real.exp (-(c * s)) * (l * h) ^ 2) := by
  obtain ⟨b, c, C, hc, hC, hpatch⟩ := patchCount_tail
  refine ⟨min (c / 2) (1 / 4), max (C * (c / 2)⁻¹) 4, 2 * max 18 (b : ℝ), by positivity,
    by positivity, ?_⟩
  intro sg h hsg hh h1 l _ hl s hs
  have hs0 : 0 < s := by linarith
  have hmono : ∀ {a A : ℝ}, min (c / 2) (1 / 4) ≤ a → A ≤ max (C * (c / 2)⁻¹) 4 →
      A * Real.exp (-(a * s)) ≤ max (C * (c / 2)⁻¹) 4 *
        Real.exp (-(min (c / 2) (1 / 4) * s)) := fun ha hA =>
    mul_le_mul hA (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ha hs0.le)))
      (Real.exp_pos _).le (by positivity)
  rcases le_or_gt (h * Real.sqrt s) 1 with hhs | hhs
  · obtain ⟨hσ, hL, -, hLσ, hS⟩ := tail_scale hh h1 hs hhs
    have hLh : (scaleLen h s : ℝ) * h ≤ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hLσ
      exact le_mul_of_one_le_right hh.le (Real.one_le_sqrt.2 hs)
    have hside : ∀ m : ℕ, (m : ℝ) ≤ max 18 (b : ℝ) → m * scaleLen h s ≤ l := by
      intro m hm
      have h2 : ((m * scaleLen h s : ℕ) : ℝ) * h ≤ l * h := by
        push_cast
        calc (m : ℝ) * scaleLen h s * h = m * (scaleLen h s * h) := by ring
          _ ≤ max 18 (b : ℝ) * 2 := mul_le_mul hm hLh (by positivity) (by positivity)
          _ ≤ l * h := by linarith
      exact_mod_cast le_of_mul_le_mul_right h2 hh
    have hl18 : 18 * scaleLen h s ≤ l := hside 18 (by exact_mod_cast le_max_left (18 : ℝ) b)
    have hlb : b * scaleLen h s ≤ l := hside b (le_max_right _ _)
    have h2 : ∀ V : Site l → ℝ, (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹
        (shiftedEdge h) V) (-s) : ℝ≥0∞) ≤ ∑ x ∈ hatNodes l (9 * scaleLen h s),
          (specCount (compress_isHermitian (torusK_isHermitian sg h ((h * Real.sqrt s) ^ 2)⁻¹
            (shiftedEdge h) V) (tball x (9 * scaleLen h s))) (-(3 / 4)) : ℝ≥0∞) := fun V => by
      exact_mod_cast torusCount_patch_le hsg hh h1 hs hhs hl18 V
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_finsetSum _ fun x _ => tail_count_measurable (fun V => compress_isHermitian
      (torusK_isHermitian sg h _ (shiftedEdge h) V) (tball x (9 * scaleLen h s)))
        (tail_compress_continuous sg h _ _ _) _]
    refine (Finset.sum_le_sum fun x _ => hpatch sg h s hsg hh h1 hs hhs l hlb x).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := tail_nodes_card hh h1 hs hhs hl18
    have h4 := tail_absorb (half_pos hc) s
    rw [mul_div_cancel₀ c two_ne_zero] at h4
    calc _ ≤ s * (l * h) ^ 2 * (C * Real.exp (-(c * s))) :=
          mul_le_mul_of_nonneg_right (h3.trans (by
            have : 0 ≤ s * (l * h) ^ 2 := by positivity
            linarith)) (by positivity)
      _ = C * (s * Real.exp (-(c * s))) * (l * h) ^ 2 := by ring
      _ ≤ C * ((c / 2)⁻¹ * Real.exp (-(c / 2 * s))) * (l * h) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC.le) (sq_nonneg _)
      _ = C * (c / 2)⁻¹ * Real.exp (-(c / 2 * s)) * (l * h) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmono (min_le_left _ _) (le_max_left _ _))
          (sq_nonneg _)
  · have h2 : 1 ≤ h ^ 2 * s := by
      have := one_lt_pow₀ hhs two_ne_zero
      rw [mul_pow, Real.sq_sqrt hs0.le] at this
      exact this.le
    refine (torusCount_high hsg hh h1 hs h2 l).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h4 := tail_absorb (show (0 : ℝ) < 1 / 4 by norm_num) s
    rw [show 2 * (1 / 4) * s = s / 2 by ring, show ((1 / 4 : ℝ))⁻¹ = 4 by norm_num] at h4
    exact h4.trans (hmono (min_le_right _ _) (le_max_right _ _))

/-- The functional of the indicator of a half line is the mean count per scaled area,
§9 [density]. -/
private theorem tail_total_count {l : ℕ} (hl : 0 < l) {sg h : ℝ} (hsg : IsEdgeSign sg)
    (hh : 0 < h) (w : ℝ) :
    haveI : NeZero l := ⟨hl.ne'⟩
    edgeTotal (Space.torus l hl) sg h ((Set.Iic w).indicator 1) =
      ENNReal.ofReal (((l * h) ^ 2)⁻¹) * ∫⁻ V, (specCount
        (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) w : ℝ≥0∞) ∂noiseLaw l := by
  have : NeZero l := ⟨hl.ne'⟩
  rw [edgeTotal_torus hl hsg hh (measurable_one.indicator measurableSet_Iic)]
  refine congrArg _ (lintegral_congr fun V => ?_)
  rw [specCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Set.indicator_apply, Set.mem_Iic, Nat.cast_one, Pi.one_apply]

/-- The scaled area cancels. -/
private theorem tail_area_cancel {a b : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a⁻¹ * ENNReal.ofReal (b * a) = ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm b, inv_mul_cancel_left₀ ha.ne']

/-- The first half of (9.3) [disp:density:3] on tori. -/
theorem edgeTotal_tail_le : ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ sg h : ℝ, IsEdgeSign sg → 0 < h →
    h ≤ 1 → ∀ (l : ℕ) (hl : 0 < l), r₀ ≤ l * h → ∀ s : ℝ, 1 ≤ s →
      edgeTotal (Space.torus l hl) sg h ((Set.Iic (-s)).indicator 1) ≤
        ENNReal.ofReal (C * Real.exp (-(c * s))) := by
  obtain ⟨c, C, r₀, hc, hC, h⟩ := torusCount_tail
  refine ⟨c, C, r₀, hc, hC, fun sg x hsg hx hx1 l hl hll s hs => ?_⟩
  have : NeZero l := ⟨hl.ne'⟩
  have hA : (0 : ℝ) < (l * x) ^ 2 := by positivity
  rw [tail_total_count hl hsg hx, ← tail_area_cancel (b := C * Real.exp (-(c * s))) hA]
  exact mul_le_mul_right (h sg x hsg hx hx1 l hll s hs) _

end AndersonEdge
