module

public import AndersonEdge.Cuts.Means
public import AndersonEdge.Period.Lift

/-!
# The periodic inner operator

The matrix `K_D` of §10.3 [ss:two-cuts:3] on the square `D`, periodic with ordinary hopping in the
alternating coordinates. It satisfies what (4.12) [fmm:recursion] asks from an inner operator, and
its inverse has the block norms of the inverse on the torus of side `m`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The periodic inner operator on the square `D`, for the original values of the potential on `D`,
§10.3 [ss:two-cuts:3] and the end of §10.5 [ss:two-cuts:5]. -/
def innerK (sg lam κ E : ℝ) {l : ℕ} (m : ℕ) [NeZero m] (x : Site l) (V : Site l → ℝ) :
    Matrix (liftSquare x m) (liftSquare x m) ℂ :=
  Matrix.of fun a b => liftSign sg x a * liftSign sg x b *
    torusK 1 lam κ E (fun z => V (liftSite x z)) (liftBack m x a) (liftBack m x b)

variable {l m : ℕ} [NeZero l] [NeZero m]

omit [NeZero l] in
/-- The alternating sign in the lift is `1` or `-1`. -/
private theorem inner_sign (sg : ℝ) (x y : Site l) :
    liftSign sg x y = 1 ∨ liftSign sg x y = -1 := by
  unfold liftSign stagger
  split_ifs <;> simp

/-- The inner operator is self-adjoint, §10.3 [ss:two-cuts:3]. -/
theorem innerK_isHermitian (sg lam κ E : ℝ) (x : Site l) (V : Site l → ℝ) :
    (innerK sg lam κ E m x V).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  have h := (torusK_isHermitian 1 lam κ E fun z : Site m => V (liftSite x z)).apply
    (liftBack m x a) (liftBack m x b)
  have hs : ∀ y : Site l, star (liftSign sg x y) = liftSign sg x y := fun y => by
    rcases inner_sign sg x y with e | e <;> simp [e]
  simp only [innerK, Matrix.of_apply, star_mul', hs, h]
  ring

/-- The entries of the inner operator are measurable. -/
theorem innerK_measurable (sg lam κ E : ℝ) (x : Site l) (a b : liftSquare x m) :
    Measurable fun V : Site l → ℝ => innerK sg lam κ E m x V a b := by
  have h : Measurable fun V : Site l → ℝ =>
      Matrix.diagonal (fun z : Site m => ((lam * V (liftSite x z) : ℝ) : ℂ))
        (liftBack m x a) (liftBack m x b) := by
    by_cases hab : liftBack m x (a : Site l) = liftBack m x (b : Site l)
    · simp only [hab, Matrix.diagonal_apply_eq]
      fun_prop
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact measurable_const
  simp only [innerK, torusK, torusH, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, smul_eq_mul]
  exact (((h.const_add _).const_sub _).const_mul _).const_mul _

/-- The inner operator uses only the values of the potential on `D`, §10.3 [ss:two-cuts:3]. -/
theorem innerK_congr (sg lam κ E : ℝ) (x : Site l) {V V' : Site l → ℝ}
    (h : ∀ z ∈ liftSquare x m, V z = V' z) :
    innerK sg lam κ E m x V = innerK sg lam κ E m x V' := by
  have e : (fun z : Site m => V (liftSite x z)) = fun z => V' (liftSite x z) :=
    funext fun z => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))
  simp only [innerK, e]

/-- The coordinates in the torus of side `m` are a bijection on the square `D`. -/
private theorem inner_bijective (hm : m ≤ l) (x : Site l) :
    Function.Bijective fun a : liftSquare x m => liftBack m x (a : Site l) := by
  refine ⟨fun a b h => ?_, fun z =>
    ⟨⟨liftSite x z, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩, (liftBack_liftSite hm 1 x z).1⟩⟩
  obtain ⟨z, -, hz⟩ := Finset.mem_image.1 a.property
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 b.property
  simp only [← hz, ← hw, (liftBack_liftSite hm 1 x _).1] at h
  exact Subtype.ext (by rw [← hz, ← hw, h])

omit [NeZero l] in
/-- The inner operator is the matrix on the torus of side `m`, read on `D` and conjugated by the
diagonal matrix of the alternating signs. -/
private theorem inner_eq (sg lam κ E : ℝ) (x : Site l) (V : Site l → ℝ) :
    innerK sg lam κ E m x V =
      Matrix.diagonal (fun a : liftSquare x m => liftSign sg x a) *
        (torusK 1 lam κ E fun z : Site m => V (liftSite x z)).submatrix
          (fun a : liftSquare x m => liftBack m x (a : Site l))
          (fun a : liftSquare x m => liftBack m x (a : Site l)) *
        Matrix.diagonal (fun a : liftSquare x m => liftSign sg x a) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [innerK, Matrix.of_apply, Matrix.submatrix_apply]
  ring

omit [NeZero l] in
/-- The diagonal matrix of the alternating signs is its own inverse. -/
private theorem inner_diag_sq (sg : ℝ) (x : Site l) (m : ℕ) [NeZero m] :
    Matrix.diagonal (fun a : liftSquare x m => liftSign sg x a) *
      Matrix.diagonal (fun a : liftSquare x m => liftSign sg x a) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg _ (funext fun a => ?_)
  rcases inner_sign sg x (a : Site l) with e | e <;> simp [e]

/-- At a fixed energy the inner operator is almost surely invertible, §10.2 [ss:two-cuts:2]. -/
theorem innerK_ae_isUnit (hm : m ≤ l) (sg E : ℝ) {lam κ : ℝ} (hlam : lam ≠ 0) (hκ : κ ≠ 0)
    (x : Site l) : ∀ᵐ V ∂noiseLaw l, IsUnit (innerK sg lam κ E m x V).det := by
  filter_upwards [(noiseLaw_liftSite hm x).quasiMeasurePreserving.ae
    (torusK_ae_isUnit (l := m) 1 E hlam hκ)] with V hV
  have hsub : ((torusK 1 lam κ E fun z : Site m => V (liftSite x z)).submatrix
      (fun a : liftSquare x m => liftBack m x (a : Site l))
      (fun a : liftSquare x m => liftBack m x (a : Site l))).det =
      (torusK 1 lam κ E fun z : Site m => V (liftSite x z)).det :=
    Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ (inner_bijective hm x)) _
  have e : (innerK sg lam κ E m x V).det =
      (torusK 1 lam κ E fun z : Site m => V (liftSite x z)).det := by
    rw [inner_eq, Matrix.det_mul, Matrix.det_mul, hsub, mul_comm, ← mul_assoc, ← Matrix.det_mul,
      inner_diag_sq, Matrix.det_one, one_mul]
  rw [e]
  exact hV.1

/-- A row of the inner operator away from the boundary of `D` is that of `K`. -/
private theorem inner_row {sg : ℝ} (hsg : IsEdgeSign sg) (hm : m ≤ l) (lam κ E : ℝ) (x : Site l)
    (V : Site l → ℝ) (a b : liftSquare x m) (h : 2 * torusDist (a : Site l) x + 3 ≤ m) :
    innerK sg lam κ E m x V a b = torusK sg lam κ E V a b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hb
  change 2 * torusDist (liftSite x α) x + 3 ≤ m at h
  rw [(torusDist_liftSite hm x α α).1] at h
  change liftSign sg x (liftSite x α) * liftSign sg x (liftSite x β) *
      torusK 1 lam κ E (fun z => V (liftSite x z)) (liftBack m x (liftSite x α))
        (liftBack m x (liftSite x β)) =
    torusK sg lam κ E V (liftSite x α) (liftSite x β)
  rw [torusK_liftSite hsg hm lam κ E V x α β h, (liftBack_liftSite hm sg x α).1,
    (liftBack_liftSite hm sg x α).2, (liftBack_liftSite hm sg x β).1,
    (liftBack_liftSite hm sg x β).2]

/-- The rows and columns of the inner operator away from the boundary of `D` are those of `K`,
before (10.7) [disp:two-cuts:7]. -/
theorem innerK_eq_torusK {sg : ℝ} (hsg : IsEdgeSign sg) (hm : m ≤ l) (lam κ E : ℝ) (x : Site l)
    (V : Site l → ℝ) (a b : liftSquare x m)
    (h : 2 * torusDist (a : Site l) x + 3 ≤ m ∨ 2 * torusDist (b : Site l) x + 3 ≤ m) :
    innerK sg lam κ E m x V a b = torusK sg lam κ E V a b := by
  rcases h with h | h
  · exact inner_row hsg hm lam κ E x V a b h
  · rw [← (innerK_isHermitian sg lam κ E x V).apply a b,
      ← (torusK_isHermitian sg lam κ E V).apply (a : Site l) (b : Site l),
      inner_row hsg hm lam κ E x V b a h]

/-- The entries of the inverse of the inner operator at the sites of `D`. -/
private theorem inner_inv_apply (hm : m ≤ l) (sg lam κ E : ℝ) (x : Site l) (V : Site l → ℝ)
    (a b : Site m) :
    extendOn (innerK sg lam κ E m x V)⁻¹ (liftSite x a) (liftSite x b) =
      liftSign sg x (liftSite x a) *
        (torusK 1 lam κ E fun z : Site m => V (liftSite x z))⁻¹ a b *
        liftSign sg x (liftSite x b) := by
  have ha : liftSite x a ∈ liftSquare x m := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hb : liftSite x b ∈ liftSquare x m := Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hsub : ((torusK 1 lam κ E fun z : Site m => V (liftSite x z)).submatrix
      (fun c : liftSquare x m => liftBack m x (c : Site l))
      (fun c : liftSquare x m => liftBack m x (c : Site l)))⁻¹ =
      (torusK 1 lam κ E fun z : Site m => V (liftSite x z))⁻¹.submatrix
        (fun c : liftSquare x m => liftBack m x (c : Site l))
        (fun c : liftSquare x m => liftBack m x (c : Site l)) :=
    Matrix.inv_submatrix_equiv _ (Equiv.ofBijective _ (inner_bijective hm x))
      (Equiv.ofBijective _ (inner_bijective hm x))
  have hD : (Matrix.diagonal fun a : liftSquare x m => liftSign sg x a)⁻¹ =
      Matrix.diagonal fun a : liftSquare x m => liftSign sg x a :=
    Matrix.inv_eq_left_inv (inner_diag_sq sg x m)
  rw [extendOn, Matrix.of_apply, dite_eq_left ⟨ha, hb⟩, inner_eq, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, hD, hsub, ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.submatrix_apply, (liftBack_liftSite hm 1 x a).1, (liftBack_liftSite hm 1 x b).1]

/-- A relabelling of rows and columns with factors of absolute value at most one does not increase
the operator norm. -/
private theorem inner_norm_le {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq δ] (M : Matrix α β ℂ) (N : Matrix γ δ ℂ) (f : γ ≃ α) (g : δ ≃ β)
    (s : γ → ℂ) (t : δ → ℂ) (hs : ∀ i, ‖s i‖ ≤ 1) (ht : ∀ j, ‖t j‖ ≤ 1)
    (h : ∀ i j, N i j = s i * M (f i) (g j) * t j) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin N)‖ ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  let w : EuclideanSpace ℂ β := WithLp.toLp 2 fun b => t (g.symm b) * v (g.symm b)
  have hw : ‖w‖ ≤ ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← g.sum_comp fun b => ‖w b‖ ^ 2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    have e : w (g j) = t j * v j := by simp [w]
    rw [e, norm_mul]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (ht j)
  have hv : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin N) v‖ ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) w‖ := by
    have e : ∀ i, Matrix.toEuclideanLin N v i = s i * Matrix.toEuclideanLin M w (f i) := by
      intro i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum, ← g.sum_comp fun b => s i * (M (f i) b * w b)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w, h, g.symm_apply_apply]
      ring
    simp only [LinearMap.coe_toContinuousLinearMap']
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      ← f.sum_comp fun a => ‖Matrix.toEuclideanLin M w a‖ ^ 2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [e, norm_mul]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (hs i)
  exact hv.trans ((ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))

/-- A relabelling of rows and columns with signs keeps the operator norm. -/
private theorem inner_norm_eq {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq δ] (M : Matrix α β ℂ) (N : Matrix γ δ ℂ) (f : γ ≃ α) (g : δ ≃ β)
    (s : γ → ℂ) (t : δ → ℂ) (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ j, t j = 1 ∨ t j = -1)
    (h : ∀ i j, N i j = s i * M (f i) (g j) * t j) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin N)‖ =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := by
  have hs1 : ∀ i, ‖s i‖ ≤ 1 := fun i => by rcases hs i with e | e <;> simp [e]
  have ht1 : ∀ j, ‖t j‖ ≤ 1 := fun j => by rcases ht j with e | e <;> simp [e]
  refine le_antisymm (inner_norm_le M N f g s t hs1 ht1 h)
    (inner_norm_le N M f.symm g.symm (fun i => s (f.symm i)) (fun j => t (g.symm j))
      (fun i => hs1 _) (fun j => ht1 _) fun i j => ?_)
  rw [h, f.apply_symm_apply, g.apply_symm_apply]
  rcases hs (f.symm i) with e | e <;> rcases ht (g.symm j) with e' | e' <;> simp [e, e']

/-- A finite set is in bijection with its image under an injective map. -/
private theorem inner_bijective_image {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (A : Finset α) :
    Function.Bijective fun a : A =>
      (⟨f a, Finset.mem_image_of_mem f a.property⟩ : A.image f) := by
  refine ⟨fun _ _ h => Subtype.ext (hf (Subtype.ext_iff.1 h)), fun y => ?_⟩
  obtain ⟨a, ha, h⟩ := Finset.mem_image.1 y.property
  exact ⟨⟨a, ha⟩, Subtype.ext h⟩

/-- The block norms of the inverse of the inner operator are those on the torus of side `m` at the
upper edge, §10.3 [ss:two-cuts:3]. -/
theorem innerK_opOn (hm : m ≤ l) (sg lam κ E : ℝ) (x : Site l) (V : Site l → ℝ)
    (A B : Finset (Site m)) :
    opOn (extendOn (innerK sg lam κ E m x V)⁻¹) (A.image (liftSite x)) (B.image (liftSite x)) =
      opOn (torusK 1 lam κ E fun z : Site m => V (liftSite x z))⁻¹ A B := by
  have hinj : Function.Injective (liftSite (m := m) x) := Function.LeftInverse.injective
    (g := liftBack m x) fun z => (liftBack_liftSite hm 1 x z).1
  let eA := Equiv.ofBijective _ (inner_bijective_image hinj A)
  let eB := Equiv.ofBijective _ (inner_bijective_image hinj B)
  unfold opOn
  refine inner_norm_eq _ _ eA.symm eB.symm (fun i => liftSign sg x i) (fun j => liftSign sg x j)
    (fun i => inner_sign sg x _) (fun j => inner_sign sg x _) fun i j => ?_
  obtain ⟨a, rfl⟩ := eA.surjective i
  obtain ⟨b, rfl⟩ := eB.surjective j
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact inner_inv_apply hm sg lam κ E x V a b

end AndersonEdge
