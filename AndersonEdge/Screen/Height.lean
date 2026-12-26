module

public import AndersonEdge.Screen.Basic

/-!
# From the chart maps to the literal shifts, and a small height

The perturbation of the inverse outside the chart interiors, (29.9) [eq:P34] for several squares at
once and on the torus, and a small height, §§51.2, 51.3 [sub:screen-2], [sub:screen-3].
-/

@[expose] public section

open Matrix Anderson2D.Transmission Anderson2D.Sampling

noncomputable section

namespace AndersonEdge.Screen

open Chart

variable {N : ℕ} [NeZero N]

/-! ### The Euclidean norm and the operator bound -/

private theorem height_vlen_eq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    vlen v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

private theorem height_vlen_nonneg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    0 ≤ vlen v :=
  Real.sqrt_nonneg _

private theorem height_vlen_add {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v w : ι → 𝕜) :
    vlen (v + w) ≤ vlen v + vlen w := by
  simp only [height_vlen_eq, WithLp.toLp_add]; exact norm_add_le _ _

private theorem height_vlen_sub {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v w : ι → 𝕜) :
    vlen (v - w) ≤ vlen v + vlen w := by
  simp only [height_vlen_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

private theorem height_vlen_neg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    vlen (-v) = vlen v := by
  simp only [height_vlen_eq, WithLp.toLp_neg, norm_neg]

private theorem height_eq_zero {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {v : ι → 𝕜} (h : vlen v = 0) :
    v = 0 := by
  rw [height_vlen_eq, norm_eq_zero] at h
  exact (WithLp.toLp_eq_zero 2).1 h

private theorem height_vlen_single {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] (j : ι) :
    vlen (Pi.single j (1 : 𝕜)) = 1 := by
  rw [height_vlen_eq, PiLp.toLp_single, PiLp.norm_single, norm_one]

private theorem height_apply_le {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) (i : ι) :
    ‖v i‖ ≤ vlen v := by
  rw [height_vlen_eq]; exact PiLp.norm_apply_le (WithLp.toLp 2 v) i

private theorem height_vlen_comp {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜] {f : κ → ι}
    (hf : Function.Injective f) (v : ι → 𝕜) : vlen (v ∘ f) ≤ vlen v := by
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖v i‖ ^ 2)
    (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)) fun _ _ _ => sq_nonneg _
  rwa [Finset.sum_map] at h

private theorem height_vlen_extend {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜] {g : κ → ι}
    (hg : Function.Injective g) (v : κ → 𝕜) : vlen (Function.extend g v 0) = vlen v := by
  unfold vlen
  congr 1
  refine (Fintype.sum_of_injective g hg (fun k => ‖v k‖ ^ 2)
    (fun i => ‖Function.extend g v 0 i‖ ^ 2) (fun i hi => ?_) fun k => ?_).symm
  · simp [Function.extend_apply' _ _ _ hi]
  · simp [hg.extend_apply]

private theorem height_nonneg {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [RCLike 𝕜]
    {A : Matrix ι κ 𝕜} {t : ℝ} (h : OpLe A t) : 0 ≤ t := by
  classical
  obtain ⟨j⟩ := ‹Nonempty κ›
  have h1 := h (Pi.single j 1)
  rw [height_vlen_single, mul_one] at h1
  exact (height_vlen_nonneg _).trans h1

private theorem height_entry_le {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
    {A : Matrix ι κ 𝕜} {t : ℝ} (h : OpLe A t) (i : ι) (j : κ) : ‖A i j‖ ≤ t := by
  classical
  have h1 := (height_apply_le (A *ᵥ Pi.single j 1) i).trans (h (Pi.single j 1))
  rwa [height_vlen_single, mul_one, mulVec_single_one] at h1

private theorem height_opLe_submatrix {ι κ ι' κ' 𝕜 : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] [RCLike 𝕜] {A : Matrix ι κ 𝕜} {t : ℝ} (h : OpLe A t) {f : ι' → ι} {g : κ' → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) : OpLe (A.submatrix f g) t := by
  intro v
  have h1 : A.submatrix f g *ᵥ v = (A *ᵥ Function.extend g v 0) ∘ f := by
    funext i
    refine Fintype.sum_of_injective g hg (fun k => A (f i) (g k) * v k)
      (fun j => A (f i) j * Function.extend g v 0 j) (fun j hj => ?_) fun k => ?_
    · simp [Function.extend_apply' _ _ _ hj]
    · simp [hg.extend_apply]
  rw [h1]
  refine (height_vlen_comp hf _).trans ((h _).trans_eq ?_)
  rw [height_vlen_extend hg]

private theorem height_opLe_add {κ κ₁ κ₂ : Type*} {_ : Fintype κ} {_ : Fintype κ₁}
    {_ : Fintype κ₂} {D₁ : Matrix κ₁ κ₁ ℝ} {D₂ : Matrix κ₂ κ₂ ℝ} {i₁ : κ → κ₁} {i₂ : κ → κ₂}
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) {ε₁ ε₂ : ℝ} (o₁ : OpLe D₁ ε₁)
    (o₂ : OpLe D₂ ε₂) {D : Matrix κ κ ℝ}
    (hD : D = D₁.submatrix i₁ i₁ + D₂.submatrix i₂ i₂) : OpLe D (ε₁ + ε₂) := by
  intro v
  rw [hD, add_mulVec, add_mul]
  exact (height_vlen_add _ _).trans
    (add_le_add (height_opLe_submatrix o₁ hi₁ hi₁ v) (height_opLe_submatrix o₂ hi₂ hi₂ v))

/-- A matrix which is `A` on the range of `g` and zero elsewhere has the bound of `A`. -/
private theorem height_opLe_extend {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → ι}
    (hg : Function.Injective g) {A : Matrix κ κ ℝ} {B : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : OpLe A t) (h1 : ∀ k l, B (g k) (g l) = A k l)
    (h2 : ∀ x y, x ∉ Set.range g ∨ y ∉ Set.range g → B x y = 0) : OpLe B t := by
  intro v
  have e : B *ᵥ v = Function.extend g (A *ᵥ (v ∘ g)) 0 := by
    funext x
    by_cases hx : x ∈ Set.range g
    · obtain ⟨k, rfl⟩ := hx
      rw [hg.extend_apply]
      refine (Fintype.sum_of_injective g hg (fun l => A k l * v (g l))
        (fun y => B (g k) y * v y) (fun y hy => ?_) fun l => ?_).symm
      · simp [h2 _ _ (Or.inr hy)]
      · simp [h1]
    · rw [Function.extend_apply' _ _ _ hx]
      exact Finset.sum_eq_zero fun y _ => by simp [h2 x y (Or.inl hx)]
  rw [e, height_vlen_extend hg]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (height_vlen_comp hg _) ht)

private theorem height_vlen_sq {n : Type*} [Fintype n] (z : n → ℂ) :
    vlen z ^ 2 = vlen (fun i => (z i).re) ^ 2 + vlen (fun i => (z i).im) ^ 2 := by
  unfold vlen
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq, sq]

/-- A bound of a real matrix holds for complex vectors. -/
private theorem height_opLe_map {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {t : ℝ}
    (h : OpLe A t) (ht : 0 ≤ t) : OpLe (A.map fun x => (x : ℂ)) t := by
  intro w
  have hre : (fun i => ((A.map fun x => (x : ℂ)) *ᵥ w) i |>.re) = A *ᵥ fun j => (w j).re := by
    funext i
    simp [mulVec, dotProduct, Complex.re_sum]
  have him : (fun i => ((A.map fun x => (x : ℂ)) *ᵥ w) i |>.im) = A *ᵥ fun j => (w j).im := by
    funext i
    simp [mulVec, dotProduct, Complex.im_sum]
  refine (sq_le_sq₀ (height_vlen_nonneg _) (mul_nonneg ht (height_vlen_nonneg _))).1 ?_
  rw [mul_pow, height_vlen_sq ((A.map fun x => (x : ℂ)) *ᵥ w), height_vlen_sq w, hre, him,
    mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (height_vlen_nonneg _) (h _) 2)
    (pow_le_pow_left₀ (height_vlen_nonneg _) (h _) 2)

/-! ### The second resolvent identity -/

private theorem height_neumann {ι : Type*} [Fintype ι] [DecidableEq ι] {C D : Matrix ι ι ℂ}
    {R ε : ℝ} (hu : IsUnit C.det) (hR : OpLe C⁻¹ R) (hD : OpLe D ε) (hR0 : 0 ≤ R) (hε : 0 ≤ ε)
    (h : R * ε ≤ 1 / 2) :
    IsUnit (C + D).det ∧ OpLe ((C + D)⁻¹ - C⁻¹) (2 * R ^ 2 * ε) := by
  have key : ∀ w u : ι → ℂ, (C + D) *ᵥ w = u → w = C⁻¹ *ᵥ u - C⁻¹ *ᵥ (D *ᵥ w) := by
    intro w u hw
    rw [add_mulVec] at hw
    rw [← mulVec_sub, ← hw, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ hu,
      one_mulVec]
  have small : ∀ w : ι → ℂ, vlen (C⁻¹ *ᵥ (D *ᵥ w)) ≤ R * ε * vlen w := fun w => by
    rw [mul_assoc]
    exact (hR _).trans (mul_le_mul_of_nonneg_left (hD w) hR0)
  have half : ∀ w : ι → ℂ, R * ε * vlen w ≤ 1 / 2 * vlen w := fun w =>
    mul_le_mul_of_nonneg_right h (height_vlen_nonneg w)
  have hunit : IsUnit (C + D).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h2 := key w 0 h1
    rw [mulVec_zero, zero_sub] at h2
    have h3 : vlen w = vlen (C⁻¹ *ᵥ (D *ᵥ w)) :=
      (congrArg vlen h2).trans (height_vlen_neg _)
    exact hw (height_eq_zero (by linarith [small w, half w, height_vlen_nonneg w]))
  refine ⟨hunit, fun u => ?_⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = (C + D)⁻¹ *ᵥ u := ⟨_, rfl⟩
  have hw : (C + D) *ᵥ w = u := by
    rw [hwdef, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  have h2 := key w u hw
  have h3 : vlen w ≤ 2 * R * vlen u := by
    have h4 : vlen w ≤ vlen (C⁻¹ *ᵥ u) + vlen (C⁻¹ *ᵥ (D *ᵥ w)) :=
      (congrArg vlen h2).le.trans (height_vlen_sub _ _)
    linarith [hR u, small w, half w]
  have h5 : ((C + D)⁻¹ - C⁻¹) *ᵥ u = -(C⁻¹ *ᵥ (D *ᵥ w)) := by
    rw [sub_mulVec, ← hwdef, sub_eq_iff_eq_add, neg_add_eq_sub]
    exact h2
  rw [h5, height_vlen_neg]
  refine (small w).trans ((mul_le_mul_of_nonneg_left h3 (mul_nonneg hR0 hε)).trans_eq ?_)
  ring

/-! ### The inverse of a block, extended by zero -/

private theorem height_sum_subtype {ι M : Type*} [Fintype ι] [AddCommMonoid M] (S : Set ι)
    [Fintype S] (F : ι → M) (hF : ∀ i ∉ S, F i = 0) : ∑ s : S, F s = ∑ i, F i :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective (fun s : S => F s) F
    (fun i hi => hF i (by simpa using hi)) fun _ => rfl

private theorem height_cert_of_block {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ι}
    [Fintype S] [DecidableEq S] {A : Matrix ι ι ℝ} (h : IsUnit (blockOf A S).det) :
    ∃ W : Matrix ι ι ℝ, (∀ x y, x ∉ S ∨ y ∉ S → W x y = 0) ∧
      ∀ x ∈ S, ∀ y ∈ S, (A * W) x y = (1 : Matrix ι ι ℝ) x y := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Matrix ι ι ℝ, W = Matrix.of fun x y =>
      if hxy : x ∈ S ∧ y ∈ S then (blockOf A S)⁻¹ ⟨x, hxy.1⟩ ⟨y, hxy.2⟩ else 0 := ⟨_, rfl⟩
  have h0 : ∀ x y, x ∉ S ∨ y ∉ S → W x y = 0 := by
    intro x y hxy
    rw [hW, Matrix.of_apply, dite_eq_right]
    exact fun h' => hxy.elim (fun h'' => h'' h'.1) fun h'' => h'' h'.2
  have h1 : ∀ s t : S, W s t = (blockOf A S)⁻¹ s t := fun s t => by
    rw [hW, Matrix.of_apply, dite_eq_left ⟨s.property, t.property⟩]
  refine ⟨W, h0, fun x hx y hy => ?_⟩
  have h2 := congrFun (congrFun (mul_nonsing_inv _ h) ⟨x, hx⟩) ⟨y, hy⟩
  rw [Matrix.mul_apply] at h2
  rw [Matrix.mul_apply, ← height_sum_subtype S (fun z => A x z * W z y) fun z hz => by
    simp [h0 z y (Or.inl hz)]]
  have h3 : ∑ s : S, A x s * W s y = ∑ s : S, blockOf A S ⟨x, hx⟩ s * (blockOf A S)⁻¹ s ⟨y, hy⟩ :=
    Finset.sum_congr rfl fun s _ => by
      rw [h1 s ⟨y, hy⟩]
      rfl
  rw [h3, h2]
  simp [Matrix.one_apply, Subtype.ext_iff]

private theorem height_block_of_cert {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ι}
    [Fintype S] [DecidableEq S] {A W : Matrix ι ι ℝ} (h0 : ∀ x y, x ∉ S ∨ y ∉ S → W x y = 0)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, (A * W) x y = (1 : Matrix ι ι ℝ) x y) :
    IsUnit (blockOf A S).det ∧ ∀ x y : ↥Sᶜ, blockSchur A S x y = (A * W * A) x y := by
  have hsum : ∀ (x : ι) (t : ι), ∑ s : S, A x s * W s t = (A * W) x t := fun x t => by
    rw [Matrix.mul_apply]
    exact height_sum_subtype S (fun z => A x z * W z t) fun z hz => by simp [h0 z t (Or.inl hz)]
  have hBC : blockOf A S * (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ) = 1 := by
    ext s t
    rw [Matrix.mul_apply]
    refine (hsum s t).trans ?_
    rw [h1 s s.property t t.property]
    simp [Matrix.one_apply, Subtype.ext_iff]
  have hu : IsUnit (blockOf A S).det := isUnit_det_of_right_inverse hBC
  refine ⟨hu, fun x y => ?_⟩
  have key : ∀ (I : Fintype S) (J : DecidableEq S),
      (A.submatrix Subtype.val (Subtype.val : S → ι) * (blockOf A S)⁻¹ *
        A.submatrix (Subtype.val : S → ι) Subtype.val :
          Matrix ↥Sᶜ ↥Sᶜ ℝ) x y = (A * W * A) x y := by
    intro I J
    have hi : (blockOf A S)⁻¹ = (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ) := by
      refine inv_eq_right_inv ?_
      convert hBC
    have h2 : ∀ t : S, (A.submatrix Subtype.val (Subtype.val : S → ι) *
        (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ) : Matrix ↥Sᶜ S ℝ) x t =
          (A * W) x t := fun t => by
      rw [Matrix.mul_apply, ← hsum]
      exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun _ _ => rfl
    rw [hi, Matrix.mul_apply, Matrix.mul_apply (M := A * W)]
    simp only [h2, submatrix_apply]
    refine height_sum_subtype S (fun t => (A * W) x t * A t y) fun t ht => ?_
    have h3 : (A * W) x t = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun s _ => by simp [h0 s t (Or.inr ht)]
    rw [h3, zero_mul]
  exact key _ _

/-! ### A block seen through an embedding -/

/-- The Schur term of the image of `R` is that of `R`, extended by zero. -/
private theorem height_schur_embed {κ ι : Type*} [Fintype κ] [Fintype ι] {f : κ → ι}
    (hf : Function.Injective f) {R : Set κ} [Fintype R]
    [DecidableEq R] [Fintype ↥(f '' R)] [DecidableEq ↥(f '' R)] {T : Matrix κ κ ℝ}
    {A : Matrix ι ι ℝ} (hT : IsUnit (blockOf T R).det)
    (h1 : ∀ i ∈ R, ∀ j, A (f i) (f j) = T i j ∧ A (f j) (f i) = T j i)
    (h2 : ∀ i ∈ R, ∀ z ∉ Set.range f, A (f i) z = 0 ∧ A z (f i) = 0) :
    IsUnit (blockOf A (f '' R)).det ∧
      (∀ (x y : ↥(f '' R)ᶜ) (k l : ↥Rᶜ), (x : ι) = f k → (y : ι) = f l →
        blockSchur A (f '' R) x y = blockSchur T R k l) ∧
      ∀ x y : ↥(f '' R)ᶜ, (x : ι) ∉ Set.range f ∨ (y : ι) ∉ Set.range f →
        blockSchur A (f '' R) x y = 0 := by
  classical
  obtain ⟨W, hW0, hW1⟩ := height_cert_of_block hT
  have hTf := (height_block_of_cert hW0 hW1).2
  obtain ⟨V, hV⟩ : ∃ V : Matrix ι ι ℝ, V = Matrix.of fun x y =>
      Function.extend f (fun k => Function.extend f (W k) 0 y) 0 x := ⟨_, rfl⟩
  have e1 : ∀ k l, V (f k) (f l) = W k l := fun k l => by
    rw [hV, Matrix.of_apply, hf.extend_apply, hf.extend_apply]
  have e0 : ∀ x y, x ∉ Set.range f ∨ y ∉ Set.range f → V x y = 0 := by
    intro x y hxy
    rw [hV, Matrix.of_apply]
    by_cases hx : x ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hx
      rw [hf.extend_apply, Function.extend_apply' _ _ _ (hxy.resolve_left (· ⟨k, rfl⟩))]
      rfl
    · rw [Function.extend_apply' _ _ _ hx]
      rfl
  have eAV : ∀ x l, (A * V) x (f l) = ∑ k, A x (f k) * W k l := fun x l => by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun k => ?_).symm
    · rw [e0 z _ (Or.inl hz), mul_zero]
    · rw [e1]
  have eAVA : ∀ x y, (A * V * A) x y = ∑ l, (∑ k, A x (f k) * W k l) * A (f l) y := by
    intro x y
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun l => ?_).symm
    · have h3 : (A * V) x z = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun w _ => by rw [e0 w z (Or.inr hz), mul_zero]
      rw [h3, zero_mul]
    · rw [eAV]
  have V0 : ∀ x y, x ∉ f '' R ∨ y ∉ f '' R → V x y = 0 := by
    intro x y hxy
    by_cases hx : x ∈ Set.range f
    · by_cases hy : y ∈ Set.range f
      · obtain ⟨k, rfl⟩ := hx
        obtain ⟨l, rfl⟩ := hy
        rw [e1]
        exact hW0 k l (by simpa only [hf.mem_set_image] using hxy)
      · exact e0 x y (Or.inr hy)
    · exact e0 x y (Or.inl hx)
  have V1 : ∀ x ∈ f '' R, ∀ y ∈ f '' R, (A * V) x y = (1 : Matrix ι ι ℝ) x y := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have h3 : ∑ k, A (f i) (f k) * W k j = (T * W) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [(h1 i hi k).1]
    rw [eAV, h3, hW1 i hi j hj]
    simp [Matrix.one_apply, hf.eq_iff]
  obtain ⟨hu, hF⟩ := height_block_of_cert V0 V1
  refine ⟨hu, fun x y k l hx hy => ?_, fun x y hxy => ?_⟩
  · rw [hF, hTf, eAVA, hx, hy, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ R
      · rw [(h1 i hi k).2, (h1 j hj l).1]
      · simp [hW0 i j (Or.inr hj)]
    · simp [hW0 i j (Or.inl hi)]
  · rw [hF, eAVA]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ R
      · rcases hxy with hx | hy
        · rw [(h2 i hi _ hx).2, zero_mul, zero_mul]
        · rw [(h2 j hj _ hy).1, mul_zero]
      · simp [hW0 i j (Or.inr hj)]
    · simp [hW0 i j (Or.inl hi)]

/-! ### The equation outside a block -/

/-- If `M` agrees with the real matrix `A` in the rows of `S` and in the columns of `S`, and
`M g` vanishes on `S`, then outside `S` it is the Schur complement applied to `g`. -/
private theorem height_schur_solve {ι : Type*} [Fintype ι] {S : Set ι}
    [Fintype S] [DecidableEq S] [Fintype ↥Sᶜ] {A : Matrix ι ι ℝ} {M : Matrix ι ι ℂ}
    (hB : IsUnit (blockOf A S).det) (hr : ∀ s ∈ S, ∀ z, M s z = A s z)
    (hc : ∀ x ∉ S, ∀ s ∈ S, M x s = A x s) (g : ι → ℂ) (hg : ∀ s ∈ S, (M *ᵥ g) s = 0) :
    (∀ x : ↥Sᶜ, (M *ᵥ g) x = ((M.submatrix Subtype.val Subtype.val -
        (blockSchur A S).map fun t => (t : ℂ)) *ᵥ (g ∘ Subtype.val)) x) ∧
      ((∀ x ∉ S, g x = 0) → g = 0) := by
  classical
  have split : ∀ F : ι → ℂ, ∑ i, F i = (∑ s : S, F s) + ∑ z : ↥Sᶜ, F z := fun F => by
    rw [← (Equiv.Set.sumCompl S).sum_comp F, Fintype.sum_sum_type]
    simp
  obtain ⟨W, hW0, hW1⟩ := height_cert_of_block hB
  have hF := (height_block_of_cert hW0 hW1).2
  have hsum : ∀ (x t : ι), ∑ s : S, A x s * W s t = (A * W) x t := fun x t => by
    rw [Matrix.mul_apply]
    exact height_sum_subtype S (fun z => A x z * W z t) fun z hz => by simp [hW0 z t (Or.inl hz)]
  have hBC : blockOf A S * (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ) = 1 := by
    ext s t
    rw [Matrix.mul_apply]
    refine (hsum s t).trans ?_
    rw [hW1 s s.property t t.property]
    simp [Matrix.one_apply, Subtype.ext_iff]
  have hCB : (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ) * blockOf A S = 1 :=
    mul_eq_one_comm.1 hBC
  let B : Matrix S S ℂ := (blockOf A S).map Complex.ofRealHom
  let C : Matrix S S ℂ :=
    (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ).map Complex.ofRealHom
  let P : Matrix S ↥Sᶜ ℂ :=
    (A.submatrix (Subtype.val : S → ι) Subtype.val).map Complex.ofRealHom
  let Q : Matrix ↥Sᶜ S ℂ :=
    (A.submatrix Subtype.val (Subtype.val : S → ι)).map Complex.ofRealHom
  have hCB' : C * B = 1 := by
    simp only [B, C, ← Matrix.map_mul, hCB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hrow : B *ᵥ (g ∘ Subtype.val) + P *ᵥ (g ∘ Subtype.val) = 0 := by
    funext s
    refine Eq.trans ?_ (hg s s.property)
    rw [Pi.add_apply]
    simp only [mulVec, dotProduct]
    rw [split fun i => M s i * g i]
    refine congrArg₂ _ (Finset.sum_congr rfl fun t _ => ?_) (Finset.sum_congr rfl fun t _ => ?_)
    · rw [hr s s.property]; rfl
    · rw [hr s s.property]; rfl
  have hgS : g ∘ (Subtype.val : S → ι) = -(C *ᵥ (P *ᵥ (g ∘ Subtype.val))) := by
    have h1 := congrArg (C *ᵥ ·) hrow
    simp only [mulVec_add, mulVec_mulVec _ C B, hCB', one_mulVec, mulVec_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hS : (blockSchur A S).map (fun t => (t : ℂ)) = Q * C * P := by
    have h1 : blockSchur A S = A.submatrix Subtype.val (Subtype.val : S → ι) *
        (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ) *
          A.submatrix (Subtype.val : S → ι) Subtype.val := by
      ext x y
      rw [hF, Matrix.mul_apply, Matrix.mul_apply]
      have h2 : ∀ t : S, (A.submatrix Subtype.val (Subtype.val : S → ι) *
          (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ) : Matrix ↥Sᶜ S ℝ) x t =
            (A * W) x t := fun t => by
        rw [Matrix.mul_apply, ← hsum]; rfl
      simp only [h2, submatrix_apply]
      refine (height_sum_subtype S (fun t => (A * W) x t * A t y) fun t ht => ?_).symm
      have h3 : (A * W) x t = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun s _ => by simp [hW0 s t (Or.inr ht)]
      rw [h3, zero_mul]
    have h4 : (blockSchur A S).map (fun t => (t : ℂ)) =
        (blockSchur A S).map Complex.ofRealHom := rfl
    rw [h4, h1, Matrix.map_mul, Matrix.map_mul]
  constructor
  · intro x
    have h1 : (M *ᵥ g) x = (Q *ᵥ (g ∘ Subtype.val)) x +
        (M.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι) *ᵥ (g ∘ Subtype.val)) x := by
      simp only [mulVec, dotProduct]
      rw [split fun i => M x i * g i]
      refine congrArg₂ _ (Finset.sum_congr rfl fun t _ => ?_) (Finset.sum_congr rfl fun _ _ => rfl)
      rw [hc x x.property t t.property]; rfl
    rw [h1, hS, sub_mulVec, Pi.sub_apply, hgS, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
      Pi.neg_apply, neg_add_eq_sub]
  · intro h0
    have h1 : g ∘ (Subtype.val : ↥Sᶜ → ι) = 0 := funext fun x => h0 x x.property
    rw [h1, mulVec_zero, mulVec_zero, neg_zero] at hgS
    funext x
    by_cases hx : x ∈ S
    · exact congrFun hgS ⟨x, hx⟩
    · exact h0 x hx

/-! ### Two sets of sites without a bond between them -/

/-- Two sets of sites without a bond between them. -/
theorem schur_union {S₁ S₂ : Set (Site N)} {ε₁ ε₂ : ℝ} {A A' : Matrix (Site N) (Site N) ℝ}
    (hA : ∀ x ∈ S₁, ∀ y ∈ S₂, x ≠ y ∧ A x y = 0 ∧ A y x = 0 ∧ A' x y = 0 ∧ A' y x = 0)
    (h₁ : SchurClose S₁ ε₁ A A') (h₂ : SchurClose S₂ ε₂ A A') :
    SchurClose (S₁ ∪ S₂) (ε₁ + ε₂) A A' := by
  classical
  have i₁ : Function.Injective (Set.inclusion
      (Set.compl_subset_compl.2 (Set.subset_union_left : S₁ ⊆ S₁ ∪ S₂))) :=
    Set.inclusion_injective _
  have i₂ : Function.Injective (Set.inclusion
      (Set.compl_subset_compl.2 (Set.subset_union_right : S₂ ⊆ S₁ ∪ S₂))) :=
    Set.inclusion_injective _
  have key : ∀ B : Matrix (Site N) (Site N) ℝ,
      (∀ x ∈ S₁, ∀ y ∈ S₂, x ≠ y ∧ B x y = 0 ∧ B y x = 0) →
      IsUnit (blockOf B S₁).det → IsUnit (blockOf B S₂).det →
      (∀ (_ : Fintype ↥(S₁ ∪ S₂)) (_ : DecidableEq ↥(S₁ ∪ S₂)),
        IsUnit (blockOf B (S₁ ∪ S₂)).det) ∧ blockSchur B (S₁ ∪ S₂) =
        (blockSchur B S₁).submatrix
          (Set.inclusion (Set.compl_subset_compl.2 Set.subset_union_left))
          (Set.inclusion (Set.compl_subset_compl.2 Set.subset_union_left)) +
        (blockSchur B S₂).submatrix
          (Set.inclusion (Set.compl_subset_compl.2 Set.subset_union_right))
          (Set.inclusion (Set.compl_subset_compl.2 Set.subset_union_right)) := by
    intro B hB u₁ u₂
    obtain ⟨W₁, a₁, b₁⟩ := height_cert_of_block u₁
    obtain ⟨W₂, a₂, b₂⟩ := height_cert_of_block u₂
    have F₁ := (height_block_of_cert a₁ b₁).2
    have F₂ := (height_block_of_cert a₂ b₂).2
    have h0 : ∀ x y, x ∉ S₁ ∪ S₂ ∨ y ∉ S₁ ∪ S₂ → (W₁ + W₂) x y = 0 := by
      intro x y hxy
      simp only [Set.mem_union, not_or] at hxy
      rw [Matrix.add_apply, a₁ x y (hxy.imp And.left And.left),
        a₂ x y (hxy.imp And.right And.right), add_zero]
    have h1 : ∀ x ∈ S₁ ∪ S₂, ∀ y ∈ S₁ ∪ S₂,
        (B * (W₁ + W₂)) x y = (1 : Matrix (Site N) (Site N) ℝ) x y := by
      intro x hx y hy
      have z₁ : y ∉ S₁ → (B * W₁) x y = 0 := fun h => by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun s _ => by rw [a₁ s y (Or.inr h), mul_zero]
      have z₂ : y ∉ S₂ → (B * W₂) x y = 0 := fun h => by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun s _ => by rw [a₂ s y (Or.inr h), mul_zero]
      have c₁ : x ∈ S₁ → y ∈ S₂ → (B * W₂) x y = 0 := fun hx' _ => by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : s ∈ S₂
        · rw [(hB x hx' s hs).2.1, zero_mul]
        · rw [a₂ s y (Or.inl hs), mul_zero]
      have c₂ : x ∈ S₂ → y ∈ S₁ → (B * W₁) x y = 0 := fun hx' _ => by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : s ∈ S₁
        · rw [(hB s hs x hx').2.2, zero_mul]
        · rw [a₁ s y (Or.inl hs), mul_zero]
      have d : ∀ s ∈ S₁, s ∉ S₂ := fun s hs hs' => (hB s hs s hs').1 rfl
      rw [mul_add, Matrix.add_apply]
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [b₁ x hx y hy, z₂ (d y hy), add_zero]
      · have hne : x ≠ y := (hB x hx y hy).1
        rw [z₁ (fun h => d y h hy), c₁ hx hy, add_zero, Matrix.one_apply_ne hne]
      · have hne : x ≠ y := (hB y hy x hx).1.symm
        rw [c₂ hx hy, z₂ (d y hy), add_zero, Matrix.one_apply_ne hne]
      · rw [z₁ (fun h => d y h hy), b₂ x hx y hy, zero_add]
    refine ⟨fun _ _ => (height_block_of_cert h0 h1).1, ?_⟩
    have hF := (height_block_of_cert h0 h1).2
    ext x y
    rw [Matrix.add_apply, submatrix_apply, submatrix_apply, hF, F₁, F₂, mul_add, add_mul,
      Matrix.add_apply]
  obtain ⟨u₁, u₁', o₁⟩ := h₁
  obtain ⟨u₂, u₂', o₂⟩ := h₂
  obtain ⟨u, f⟩ := key A (fun x hx y hy => ⟨(hA x hx y hy).1, (hA x hx y hy).2.1,
    (hA x hx y hy).2.2.1⟩) u₁ u₂
  obtain ⟨u', f'⟩ := key A' (fun x hx y hy => ⟨(hA x hx y hy).1, (hA x hx y hy).2.2.2⟩) u₁' u₂'
  refine ⟨u _ _, u' _ _, ?_⟩
  refine height_opLe_add i₁ i₂ o₁ o₂ ?_
  rw [f, f', add_sub_add_comm]
  rfl

/-! ### A tile on the torus -/

section Tile

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

omit [NeZero b] [NeZero q] in
private theorem height_coord_lt (c : ZMod m) (i : Fin (b * q)) :
    c.val * (b * q) + i.val < b * m * q := by
  have h1 : (c.val + 1) * (b * q) ≤ m * (b * q) := Nat.mul_le_mul_right _ (ZMod.val_lt c)
  have h2 : m * (b * q) = b * m * q := by ring
  have h3 := i.isLt
  rw [add_mul, one_mul] at h1
  omega

private theorem height_cast_inj {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (x : ZMod n) = y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at h1

omit [NeZero b] [NeZero q] in
private theorem height_siteOf_inj (c : Site m) : Function.Injective (siteOf b q m c) := by
  intro i j h
  have h1 := (height_cast_inj (height_coord_lt c.1 i.1) (height_coord_lt c.1 j.1)).1
    (congrArg Prod.fst h)
  have h2 := (height_cast_inj (height_coord_lt c.2 i.2) (height_coord_lt c.2 j.2)).1
    (congrArg Prod.snd h)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

omit [NeZero b] [NeZero q] in
private theorem height_coord_up (c : ZMod m) (i j : Fin (b * q)) (hi : i.val + 2 ≤ b * q) :
    ((c.val * (b * q) + j.val : ℕ) : ZMod (b * m * q)) = (c.val * (b * q) + i.val : ℕ) + 1 ↔
      j.val = i.val + 1 := by
  have h := height_coord_lt c (⟨i.val + 1, by omega⟩ : Fin (b * q))
  rw [← Nat.cast_add_one, height_cast_inj (height_coord_lt c j) (by simpa only [add_assoc] using h)]
  omega

omit [NeZero b] [NeZero q] in
private theorem height_coord_down (c : ZMod m) (i j : Fin (b * q)) (hi : 1 ≤ i.val) :
    ((c.val * (b * q) + j.val : ℕ) : ZMod (b * m * q)) = (c.val * (b * q) + i.val : ℕ) - 1 ↔
      j.val + 1 = i.val := by
  have h := height_coord_lt c i
  have h1 : 1 ≤ c.val * (b * q) + i.val := by omega
  rw [← Nat.cast_one (R := ZMod (b * m * q)), ← Nat.cast_sub h1,
    height_cast_inj (height_coord_lt c j) (by omega)]
  omega

omit [NeZero b] [NeZero q] in
private theorem height_coord_eq (c : ZMod m) (i j : Fin (b * q)) :
    ((c.val * (b * q) + j.val : ℕ) : ZMod (b * m * q)) = (c.val * (b * q) + i.val : ℕ) ↔
      j.val = i.val := by
  rw [height_cast_inj (height_coord_lt c j) (height_coord_lt c i)]
  omega

omit [NeZero b] [NeZero q] in
private theorem height_step (c : Site m) {i : Fin (b * q) × Fin (b * q)}
    (hi : (1 ≤ i.1.val ∧ i.1.val + 2 ≤ b * q) ∧ 1 ≤ i.2.val ∧ i.2.val + 2 ≤ b * q)
    (j : Fin (b * q) × Fin (b * q)) :
    (siteOf b q m c j = siteOf b q m c i + (1, 0) ↔ j.1.val = i.1.val + 1 ∧ j.2.val = i.2.val) ∧
    (siteOf b q m c j = siteOf b q m c i - (1, 0) ↔ j.1.val + 1 = i.1.val ∧ j.2.val = i.2.val) ∧
    (siteOf b q m c j = siteOf b q m c i + (0, 1) ↔ j.1.val = i.1.val ∧ j.2.val = i.2.val + 1) ∧
    (siteOf b q m c j = siteOf b q m c i - (0, 1) ↔ j.1.val = i.1.val ∧ j.2.val + 1 = i.2.val) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hi
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [siteOf, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      add_zero, sub_zero]
  · rw [height_coord_up c.1 _ _ a2, height_coord_eq]
  · rw [height_coord_down c.1 _ _ a1, height_coord_eq]
  · rw [height_coord_eq, height_coord_up c.2 _ _ a4]
  · rw [height_coord_eq, height_coord_down c.2 _ _ a3]

private theorem height_hop_in (c : Site m) {i : Fin (b * q) × Fin (b * q)}
    (hi : (1 ≤ i.1.val ∧ i.1.val + 2 ≤ b * q) ∧ 1 ≤ i.2.val ∧ i.2.val + 2 ≤ b * q)
    (j : Fin (b * q) × Fin (b * q)) :
    (Anderson2D.hopping (b * m * q) (siteOf b q m c i) (siteOf b q m c j)).re =
      tileHop (b * q) i j := by
  obtain ⟨s1, s2, s3, s4⟩ := height_step c hi j
  simp only [Anderson2D.hopping, tileHop, Matrix.of_apply, s1, s2, s3, s4, Complex.add_re,
    apply_ite Complex.re, Complex.one_re, Complex.zero_re, Int.abs_eq_natAbs]
  split_ifs <;> first | (exfalso; omega) | norm_num

private theorem height_hop_out (c : Site m) {i : Fin (b * q) × Fin (b * q)}
    (hi : (1 ≤ i.1.val ∧ i.1.val + 2 ≤ b * q) ∧ 1 ≤ i.2.val ∧ i.2.val + 2 ≤ b * q)
    {z : Site (b * m * q)} (hz : z ∉ Set.range (siteOf b q m c)) :
    Anderson2D.hopping (b * m * q) (siteOf b q m c i) z = 0 := by
  have hi' := hi
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hi'
  have ne : ∀ y ∈ Set.range (siteOf b q m c), z ≠ y := fun y hy h => hz (h ▸ hy)
  have m1 : siteOf b q m c i + (1, 0) ∈ Set.range (siteOf b q m c) :=
    ⟨(⟨i.1.val + 1, by omega⟩, i.2), (height_step c hi _).1.2 ⟨rfl, rfl⟩⟩
  have m2 : siteOf b q m c i - (1, 0) ∈ Set.range (siteOf b q m c) :=
    ⟨(⟨i.1.val - 1, by omega⟩, i.2),
      (height_step c hi _).2.1.2 ⟨show i.1.val - 1 + 1 = i.1.val by omega, rfl⟩⟩
  have m3 : siteOf b q m c i + (0, 1) ∈ Set.range (siteOf b q m c) :=
    ⟨(i.1, ⟨i.2.val + 1, by omega⟩), (height_step c hi _).2.2.1.2 ⟨rfl, rfl⟩⟩
  have m4 : siteOf b q m c i - (0, 1) ∈ Set.range (siteOf b q m c) :=
    ⟨(i.1, ⟨i.2.val - 1, by omega⟩),
      (height_step c hi _).2.2.2.2 ⟨rfl, show i.2.val - 1 + 1 = i.2.val by omega⟩⟩
  simp only [Anderson2D.hopping, Matrix.of_apply, ite_eq_right (ne _ m1), ite_eq_right (ne _ m2),
    ite_eq_right (ne _ m3), ite_eq_right (ne _ m4), add_zero]

private theorem height_torusHam_symm (v : Site N → ℝ) (x y : Site N) :
    torusHam N v x y = torusHam N v y x := by
  have h := congrArg Complex.re ((Anderson2D.hopping_isHermitian (l := N)).apply x y)
  rw [Complex.star_def, Complex.conj_re] at h
  have h1 : diagonal v x y = diagonal v y x := by
    by_cases hxy : x = y
    · rw [hxy]
    · rw [diagonal_apply_ne v hxy, diagonal_apply_ne v (Ne.symm hxy)]
  simp only [torusHam, Matrix.add_apply, Matrix.map_apply]
  rw [← h, h1]

private theorem height_fieldMat_symm (E : ℝ) (v : Site N → ℝ) (x y : Site N) :
    fieldMat E v x y = fieldMat E v y x := by
  have h1 : (1 : Matrix (Site N) (Site N) ℝ) x y = (1 : Matrix (Site N) (Site N) ℝ) y x := by
    simp only [Matrix.one_apply, eq_comm]
  simp only [fieldMat, Matrix.sub_apply, Matrix.smul_apply, height_torusHam_symm v x y, h1]

private theorem height_tileHop_symm (P : ℕ) (i j : Fin P × Fin P) :
    tileHop P i j = tileHop P j i := by
  simp only [tileHop, Matrix.of_apply, abs_sub_comm (i.1 : ℤ), abs_sub_comm (i.2 : ℤ)]

/-- The rows of the torus matrix at a position with its four neighbours in the tile are those of a
tile matrix with the same diagonal entry. -/
private theorem height_entries (c : Site m) {i : Fin (b * q) × Fin (b * q)}
    (hi : (1 ≤ i.1.val ∧ i.1.val + 2 ≤ b * q) ∧ 1 ≤ i.2.val ∧ i.2.val + 2 ≤ b * q)
    (E : ℝ) (v : Site (b * m * q) → ℝ)
    (T : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℝ)
    (hT : ∀ j, T i j = tileHop (b * q) i j + if i = j then v (siteOf b q m c i) - E else 0)
    (hs : ∀ j, T j i = T i j) :
    (∀ j, fieldMat E v (siteOf b q m c i) (siteOf b q m c j) = T i j ∧
        fieldMat E v (siteOf b q m c j) (siteOf b q m c i) = T j i) ∧
      ∀ z ∉ Set.range (siteOf b q m c), fieldMat E v (siteOf b q m c i) z = 0 ∧
        fieldMat E v z (siteOf b q m c i) = 0 := by
  have hf := height_siteOf_inj (b := b) (q := q) c
  have h1 : ∀ j, fieldMat E v (siteOf b q m c i) (siteOf b q m c j) = T i j := by
    intro j
    rw [hT]
    simp only [fieldMat, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply, diagonal_apply, hf.eq_iff, height_hop_in c hi,
      smul_eq_mul]
    split_ifs <;> ring
  refine ⟨fun j => ⟨h1 j, ?_⟩, fun z hz => ?_⟩
  · rw [height_fieldMat_symm, h1, hs]
  · have hne : siteOf b q m c i ≠ z := fun h => hz ⟨i, h⟩
    have h2 : fieldMat E v (siteOf b q m c i) z = 0 := by
      simp only [fieldMat, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
        Matrix.smul_apply, Matrix.one_apply_ne hne, diagonal_apply_ne v hne, height_hop_out c hi hz,
        Complex.zero_re, smul_zero, add_zero, sub_zero]
    exact ⟨h2, by rw [height_fieldMat_symm, h2]⟩

/-- The accuracy of the pins of a tile as a statement on the torus: only the fields in the chart
squares enter. -/
theorem pinsOK_torus {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {p : PinTile b q}
    {s : TileScale} {ε : ℝ} {t : p.J → ℝ} {w : p.Sk × TileField (b * q)}
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hreg : p.region ⊆ tileSquare b q s.rc) (h : p.PinsOK s ε t w) (c : Site m)
    {v v' : Site (b * m * q) → ℝ}
    (hv : ∀ i ∈ p.region, v (siteOf b q m c i) = p.pinMap t w i / Real.sqrt s.M)
    (hv' : ∀ i ∈ p.region, v' (siteOf b q m c i) = p.ideal s t w.2 i i + s.E) :
    SchurClose (siteOf b q m c '' p.region) ε (fieldMat s.E v) (fieldMat s.E v') := by
  classical
  have hf := height_siteOf_inj (b := b) (q := q) c
  have hin : ∀ i ∈ p.region,
      (1 ≤ i.1.val ∧ i.1.val + 2 ≤ b * q) ∧ 1 ≤ i.2.val ∧ i.2.val + 2 ≤ b * q := by
    intro i hi
    have h1 := hreg hi
    have e1 : ((tileCtr b q).1 : ℕ) = b / 2 * q := by
      simp only [tileCtr, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : ((tileCtr b q).2 : ℕ) = b / 2 * q := by
      simp only [tileCtr, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [tileSquare, Set.mem_ofPred_eq, e1, e2, abs_le] at h1
    omega
  obtain ⟨u, u', o⟩ := h
  have hT : ∀ i j, i ∈ p.region →
      siteMat s.M s.E (p.pinMap t w) i j =
        tileHop (b * q) i j + if i = j then v (siteOf b q m c i) - s.E else 0 := by
    intro i j hi
    rw [hv i hi]
    simp only [siteMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hTs : ∀ i j, siteMat s.M s.E (p.pinMap t w) j i = siteMat s.M s.E (p.pinMap t w) i j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · simp only [siteMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), diagonal_apply_ne _ hij,
        diagonal_apply_ne _ (Ne.symm hij), height_tileHop_symm _ j i]
  have hI : ∀ i j, i ≠ j → p.ideal s t w.2 i j = tileHop (b * q) i j := by
    intro i j hij
    simp only [PinTile.ideal, siteMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, diagonal_apply_ne _ hij, smul_zero, add_zero, sub_zero]
  have h0 : ∀ i : Fin (b * q) × Fin (b * q), tileHop (b * q) i i = 0 := fun i => by
    simp [tileHop]
  have hT' : ∀ i j, i ∈ p.region → p.ideal s t w.2 i j =
      tileHop (b * q) i j + if i = j then v' (siteOf b q m c i) - s.E else 0 := by
    intro i j hi
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, h0, zero_add, hv' i hi, add_sub_cancel_right]
    · rw [ite_eq_right hij, add_zero, hI i j hij]
  have hTs' : ∀ i j, p.ideal s t w.2 j i = p.ideal s t w.2 i j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · rw [hI i j hij, hI j i (Ne.symm hij), height_tileHop_symm]
  have E1 := fun i (hi : i ∈ p.region) =>
    height_entries c (hin i hi) s.E v _ (fun j => hT i j hi) (fun j => hTs i j)
  have E2 := fun i (hi : i ∈ p.region) =>
    height_entries c (hin i hi) s.E v' _ (fun j => hT' i j hi) (fun j => hTs' i j)
  obtain ⟨a1, a2, a3⟩ := height_schur_embed hf u (fun i hi => (E1 i hi).1) fun i hi => (E1 i hi).2
  obtain ⟨b1, b2, b3⟩ := height_schur_embed hf u' (fun i hi => (E2 i hi).1) fun i hi => (E2 i hi).2
  refine ⟨by convert a1, by convert b1, ?_⟩
  have h00 : 0 < b * q := by omega
  have : Nonempty ↥(p.regionᶜ) := ⟨⟨(⟨0, h00⟩, ⟨0, h00⟩), fun hm => by
    have h1 := (hin _ hm).1.1
    exact Nat.not_succ_le_zero 0 h1⟩⟩
  have hε : 0 ≤ ε := height_nonneg o
  let g : ↥(p.regionᶜ) → ↥(siteOf b q m c '' p.region)ᶜ := fun k =>
    ⟨siteOf b q m c k.val, fun hk => k.property (hf.mem_set_image.1 hk)⟩
  have hg : Function.Injective g := fun k l hkl =>
    Subtype.ext (hf (congrArg Subtype.val hkl))
  refine height_opLe_extend hg hε o (fun k l => ?_) fun x y hxy => ?_
  · rw [Matrix.sub_apply, Matrix.sub_apply, a2 (g k) (g l) k l rfl rfl,
      b2 (g k) (g l) k l rfl rfl]
  · have key : ∀ z : ↥(siteOf b q m c '' p.region)ᶜ, z ∉ Set.range g →
        (z : Site (b * m * q)) ∉ Set.range (siteOf b q m c) := by
      rintro z hz ⟨k, hk⟩
      have hkR : k ∉ p.region := fun hkR => z.property ⟨k, hkR, hk⟩
      exact hz ⟨⟨k, hkR⟩, Subtype.ext hk⟩
    rw [Matrix.sub_apply, a3 x y (hxy.imp (key x) (key y)), b3 x y (hxy.imp (key x) (key y)),
      sub_zero]

end Tile

/-! ### A change of the potential inside a set, and a small height -/

/-- The change of the inverse outside `S` when the potential changes on `S` only, there are no
absorbers in `S`, and `S` is seen from outside with error `ε`. -/
theorem schur_perturb {E R ε : ℝ} {v v' a : Site N → ℝ} {S : Set (Site N)}
    (hv : ∀ x ∉ S, v x = v' x) (ha : ∀ x ∈ S, a x = 0)
    (h : SchurClose S ε (fieldMat E v) (fieldMat E v')) (hR : HasCap E R v a)
    (hε : R * ε ≤ 1 / 2) :
    IsUnit (scatArg (torusHam N v') a E 0).det ∧ ∀ x ∉ S, ∀ y ∉ S,
      ‖scatResolvent (torusHam N v) a E 0 x y - scatResolvent (torusHam N v') a E 0 x y‖ ≤
        2 * R ^ 2 * ε := by
  classical
  obtain ⟨u, u', o⟩ := h
  obtain ⟨hM, hG⟩ := hR
  have entry : ∀ (w : Site N → ℝ) (x y : Site N),
      scatArg (torusHam N w) a E 0 x y =
        (fieldMat E w x y : ℂ) - if x = y then Complex.I * a x else 0 := by
    intro w x y
    simp only [scatArg, fieldMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Complex.ofReal_zero, mul_zero, zero_smul, Matrix.zero_apply, sub_zero, Matrix.one_apply,
      diagonal_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hr : ∀ w : Site N → ℝ, ∀ s ∈ S, ∀ z, scatArg (torusHam N w) a E 0 s z =
      (fieldMat E w s z : ℂ) := by
    intro w s hs z
    rw [entry, ha s hs]
    simp
  have hc : ∀ w : Site N → ℝ, ∀ x ∉ S, ∀ s ∈ S, scatArg (torusHam N w) a E 0 x s =
      (fieldMat E w x s : ℂ) := by
    intro w x hx s hs
    have hne : x ≠ s := fun h => hx (h ▸ hs)
    rw [entry, ite_eq_right hne, sub_zero]
  have schurUnit : IsUnit ((scatArg (torusHam N v') a E 0).submatrix
        (Subtype.val : ↥Sᶜ → Site N) (Subtype.val : ↥Sᶜ → Site N) -
        (blockSchur (fieldMat E v') S).map fun t => (t : ℂ)).det →
      IsUnit (scatArg (torusHam N v') a E 0).det := by
    intro hC
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨g, hg, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h2 := height_schur_solve u' (hr v') (hc v') g fun s _ => congrFun h1 s
    refine hg (h2.2 fun x hx => ?_)
    have h3 := eq_zero_of_mulVec_eq_zero hC.ne_zero
      (funext fun y : ↥Sᶜ => (h2.1 y).symm.trans (congrFun h1 y))
    exact congrFun h3 ⟨x, hx⟩
  have right : ∀ w : Site N → ℝ, IsUnit (blockOf (fieldMat E w) S).det →
      IsUnit (scatArg (torusHam N w) a E 0).det →
      ((scatArg (torusHam N w) a E 0).submatrix
          (Subtype.val : ↥Sᶜ → Site N) (Subtype.val : ↥Sᶜ → Site N) -
        (blockSchur (fieldMat E w) S).map fun t => (t : ℂ)) *
        ((scatArg (torusHam N w) a E 0)⁻¹.submatrix Subtype.val Subtype.val :
          Matrix ↥Sᶜ ↥Sᶜ ℂ) = 1 := by
    intro w hu hw
    have h1 := mul_nonsing_inv _ hw
    ext x y
    have h2 : ∀ z, (scatArg (torusHam N w) a E 0 *ᵥ
        fun k => (scatArg (torusHam N w) a E 0)⁻¹ k y) z =
          (1 : Matrix (Site N) (Site N) ℂ) z y := fun z => by
      rw [← h1]; rfl
    have h3 := height_schur_solve hu (hr w) (hc w)
      (fun k => (scatArg (torusHam N w) a E 0)⁻¹ k y) fun s hs => by
        rw [h2, Matrix.one_apply_ne (fun h : s = (y : Site N) => y.property (h ▸ hs))]
    refine ((h3.1 x).symm.trans (h2 x)).trans ?_
    simp [Matrix.one_apply, Subtype.ext_iff]
  rcases isEmpty_or_nonempty ↥(Sᶜ) with hS | hS
  · refine ⟨schurUnit ?_, fun x hx => (hS.false ⟨x, hx⟩).elim⟩
    rw [det_isEmpty]; exact isUnit_one
  have hε0 : 0 ≤ ε := height_nonneg o
  have hR0 : 0 ≤ R := height_nonneg hG
  have h1 := right v u hM
  have hCu := isUnit_det_of_right_inverse h1
  have hCi := inv_eq_right_inv h1
  have hC' : (scatArg (torusHam N v') a E 0).submatrix
        (Subtype.val : ↥Sᶜ → Site N) (Subtype.val : ↥Sᶜ → Site N) -
        (blockSchur (fieldMat E v') S).map (fun t => (t : ℂ)) =
      ((scatArg (torusHam N v) a E 0).submatrix
          (Subtype.val : ↥Sᶜ → Site N) (Subtype.val : ↥Sᶜ → Site N) -
        (blockSchur (fieldMat E v) S).map fun t => (t : ℂ)) +
      (blockSchur (fieldMat E v) S - blockSchur (fieldMat E v') S).map fun t => (t : ℂ) := by
    ext x y
    have h2 : scatArg (torusHam N v') a E 0 x y = scatArg (torusHam N v) a E 0 x y := by
      have h3 : fieldMat E v' x y = fieldMat E v x y := by
        simp only [fieldMat, torusHam, Matrix.sub_apply, Matrix.add_apply, diagonal_apply,
          hv x x.property]
      rw [entry, entry, h3]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, submatrix_apply, h2]
    push_cast
    ring
  have hcap : OpLe ((scatArg (torusHam N v) a E 0).submatrix
          (Subtype.val : ↥Sᶜ → Site N) (Subtype.val : ↥Sᶜ → Site N) -
        (blockSchur (fieldMat E v) S).map fun t => (t : ℂ))⁻¹ R := by
    rw [hCi]
    exact height_opLe_submatrix hG Subtype.val_injective Subtype.val_injective
  have h2 := height_neumann hCu hcap (height_opLe_map o hε0) hR0 hε0 hε
  rw [← hC'] at h2
  have hM' := schurUnit h2.1
  refine ⟨hM', fun x hx y hy => ?_⟩
  have h3 := inv_eq_right_inv (right v' u' hM')
  have h4 := height_entry_le h2.2 ⟨x, hx⟩ ⟨y, hy⟩
  rw [h3, hCi, Matrix.sub_apply, norm_sub_rev] at h4
  exact h4

/-- A small height. -/
theorem height_perturb {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} {R ε : ℝ}
    (hu : IsUnit A.det) (hR : OpLe A⁻¹ R) (hε : 0 ≤ ε) (h : ε * R ≤ 1 / 2) :
    IsUnit (A - ((ε : ℂ) * Complex.I) • 1).det ∧
      OpLe ((A - ((ε : ℂ) * Complex.I) • 1)⁻¹ - A⁻¹) (2 * ε * R ^ 2) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨by rw [det_isEmpty]; exact isUnit_one, fun w => ?_⟩
    have h0 : ∀ z : V → ℂ, vlen z = 0 := fun z => by simp [vlen]
    rw [h0, h0, mul_zero]
  have hD : OpLe (-(((ε : ℂ) * Complex.I) • (1 : Matrix V V ℂ))) ε := by
    intro w
    rw [neg_mulVec, smul_mulVec, one_mulVec, height_vlen_neg]
    simp only [height_vlen_eq, WithLp.toLp_smul, norm_smul, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg hε, le_refl]
  have h1 := height_neumann hu hR hD (height_nonneg hR) hε (by rwa [mul_comm])
  rw [sub_eq_add_neg A, show 2 * ε * R ^ 2 = 2 * R ^ 2 * ε by ring]
  exact h1

end AndersonEdge.Screen
