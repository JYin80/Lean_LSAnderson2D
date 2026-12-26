module

public import AndersonEdge.Removal.Masked

/-!
# Return to the Gaussian law

The completed law of the removal with `F_c` defined by the total shift of the same finite number `n`
of pieces, compared with the product Gaussian law (§59.2, §65.3), with all errors explicit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-! ### Operator norms of matrices -/

section Norms

variable {𝕜 α β γ ω : Type*} [RCLike 𝕜] [Fintype α] [Fintype β] [DecidableEq β]

/-- The operator norm bounds the sum of the squares of `M x`. -/
private theorem gr_sq_le (M : Matrix α β 𝕜) (x : β → 𝕜) :
    ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  have h := M.l2_opNorm_mulVec (WithLp.toLp 2 x)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- A bound of the sum of the squares of `M x` bounds the operator norm. -/
private theorem gr_norm_le (M : Matrix α β 𝕜) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : β → 𝕜, ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖x j‖ ^ 2) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h (WithLp.ofLp x)

/-- An entry is bounded by the operator norm. -/
private theorem gr_norm_entry (M : Matrix α β 𝕜) (i : α) (j : β) : ‖M i j‖ ≤ ‖M‖ := by
  have h := gr_sq_le M (Pi.single j 1)
  have h1 : ∑ k, ‖(Pi.single j (1 : 𝕜) : β → 𝕜) k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  have h2 : ‖(M *ᵥ Pi.single j 1) i‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    refine (Finset.single_le_sum (f := fun k => ‖(M *ᵥ Pi.single j 1) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
    simpa [h1] using h
  rw [Matrix.mulVec_single_one] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- A submatrix along injective maps does not increase the operator norm. -/
private theorem gr_norm_submatrix [Fintype γ] [Fintype ω] [DecidableEq ω] (M : Matrix α β 𝕜)
    {f : γ → α} {g : ω → β} (hf : f.Injective) (hg : g.Injective) :
    ‖M.submatrix f g‖ ≤ ‖M‖ := by
  classical
  refine gr_norm_le _ (norm_nonneg _) fun x => ?_
  set x' : β → 𝕜 := Function.extend g x 0 with hx'
  have h0 : ∀ d, x' (g d) = x d := fun d => by rw [hx', hg.extend_apply]
  have h1 : ∀ b ∉ Set.range g, x' b = 0 := fun b hb => by
    rw [hx', Function.extend_apply' _ _ _ (by simpa using hb)]
    rfl
  have h2 : ∀ i, (M.submatrix f g *ᵥ x) i = (M *ᵥ x') (f i) := fun i => by
    simp only [mulVec, dotProduct, submatrix_apply]
    refine Fintype.sum_of_injective g hg _ _ (fun b hb => ?_) (fun d => by rw [h0])
    rw [h1 b hb, mul_zero]
  have h3 : ∑ b, ‖x' b‖ ^ 2 = ∑ d, ‖x d‖ ^ 2 := by
    symm
    refine Fintype.sum_of_injective g hg _ _ (fun b hb => ?_) (fun d => by rw [h0])
    rw [h1 b hb]
    simp
  calc ∑ i, ‖(M.submatrix f g *ᵥ x) i‖ ^ 2 = ∑ i, ‖(M *ᵥ x') (f i)‖ ^ 2 := by simp only [h2]
    _ = ∑ a ∈ Finset.univ.image f, ‖(M *ᵥ x') a‖ ^ 2 := by
        rw [Finset.sum_image fun _ _ _ _ h => hf h]
    _ ≤ ∑ a, ‖(M *ᵥ x') a‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ ‖M‖ ^ 2 * ∑ b, ‖x' b‖ ^ 2 := gr_sq_le M x'
    _ = ‖M‖ ^ 2 * ∑ d, ‖x d‖ ^ 2 := by rw [h3]

/-- The identity has operator norm at most one. -/
private theorem gr_norm_one : ‖(1 : Matrix β β 𝕜)‖ ≤ 1 := by
  refine gr_norm_le _ zero_le_one fun x => ?_
  simp

/-- A block diagonal matrix has the operator norm of its largest block. -/
private theorem gr_norm_blockDiagonal [Fintype γ] [DecidableEq γ] (M : γ → Matrix α β 𝕜) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ k, ‖M k‖ ≤ c) : ‖Matrix.blockDiagonal M‖ ≤ c := by
  refine gr_norm_le _ hc fun x => ?_
  have h1 : ∀ a k, (Matrix.blockDiagonal M *ᵥ x) (a, k) = (M k *ᵥ fun j => x (j, k)) a := by
    intro a k
    simp only [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [h1]
  refine (gr_sq_le (M k) _).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h k) 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A real matrix read as a complex matrix does not have a larger operator norm. -/
private theorem gr_norm_ofReal (M : Matrix α β ℝ) : ‖M.map Complex.ofRealHom‖ ≤ ‖M‖ := by
  refine gr_norm_le _ (norm_nonneg _) fun x => ?_
  have hre : ∀ i, ((M.map Complex.ofRealHom *ᵥ x) i).re = (M *ᵥ fun j => (x j).re) i := fun i => by
    simp [mulVec, dotProduct, Complex.re_sum]
  have him : ∀ i, ((M.map Complex.ofRealHom *ᵥ x) i).im = (M *ᵥ fun j => (x j).im) i := fun i => by
    simp [mulVec, dotProduct, Complex.im_sum]
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  simp only [hn, hre, him, Finset.sum_add_distrib]
  rw [mul_add]
  exact add_le_add (gr_sq_le M _) (gr_sq_le M _)

end Norms

/-! ### A perturbation of the Schur complement -/

section Perturb

variable {f e : Type*} [Fintype f] [DecidableEq f] [Fintype e] [DecidableEq e]

/-- The lower right block of the inverse inverts the Schur complement. -/
private theorem gr_block_inv {P : Matrix f f ℂ} (B : Matrix f e ℂ) (C : Matrix e f ℂ)
    (D : Matrix e e ℂ) (hP : IsUnit P.det) (hA : IsUnit (fromBlocks P B C D).det) :
    (D - C * P⁻¹ * B) * ((fromBlocks P B C D)⁻¹).toBlocks₂₂ = 1 := by
  set Y := (fromBlocks P B C D)⁻¹ with hY
  have h : fromBlocks P B C D * Y = 1 := Matrix.mul_nonsing_inv _ hA
  rw [← fromBlocks_toBlocks Y, fromBlocks_multiply, ← fromBlocks_one] at h
  obtain ⟨-, h12, -, h22⟩ := fromBlocks_inj.1 h
  have h1 : Y.toBlocks₁₂ = -(P⁻¹ * (B * Y.toBlocks₂₂)) := by
    have h2 : P * Y.toBlocks₁₂ = -(B * Y.toBlocks₂₂) := eq_neg_of_add_eq_zero_left h12
    rw [← Matrix.mul_neg, ← h2, Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  rw [h1] at h22
  rw [← h22, Matrix.sub_mul, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]
  abel

/-- A change of the upper left block that changes the Schur complement by at most `δ` changes each
entry of the lower right block of the inverse by at most `2 L² δ`, if the first inverse has norm at
most `L` and `2 L δ ≤ 1`. -/
private theorem gr_perturb (P₁ P₂ : Matrix f f ℂ) (B : Matrix f e ℂ) (C : Matrix e f ℂ)
    (D : Matrix e e ℂ) (hP₁ : IsUnit P₁.det) (hP₂ : IsUnit P₂.det)
    (hA : IsUnit (fromBlocks P₁ B C D).det) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hN : ‖(fromBlocks P₁ B C D)⁻¹‖ ≤ L) (hΔ : ‖C * P₂⁻¹ * B - C * P₁⁻¹ * B‖ ≤ δ)
    (h2 : 2 * L * δ ≤ 1) (u v : e) :
    ‖(fromBlocks P₂ B C D)⁻¹ (Sum.inr u) (Sum.inr v) -
      (fromBlocks P₁ B C D)⁻¹ (Sum.inr u) (Sum.inr v)‖ ≤ 2 * L ^ 2 * δ := by
  set S₁ := D - C * P₁⁻¹ * B with hS₁
  set S₂ := D - C * P₂⁻¹ * B with hS₂
  set X₁ := ((fromBlocks P₁ B C D)⁻¹).toBlocks₂₂ with hX₁
  set Δ := C * P₂⁻¹ * B - C * P₁⁻¹ * B with hΔd
  have h11 : S₁ * X₁ = 1 := gr_block_inv B C D hP₁ hA
  have hX₁n : ‖X₁‖ ≤ L := by
    have h : X₁ = ((fromBlocks P₁ B C D)⁻¹).submatrix Sum.inr Sum.inr := rfl
    rw [h]
    exact (gr_norm_submatrix _ Sum.inr_injective Sum.inr_injective).trans hN
  have h12 : S₁ = S₂ + Δ := by
    rw [hS₁, hS₂, hΔd]
    abel
  have h13 : S₂ = S₁ * (1 - X₁ * Δ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h11, Matrix.one_mul, h12]
    abel
  have hsmall : ‖X₁ * Δ‖ ≤ L * δ :=
    (l2_opNorm_mul _ _).trans (mul_le_mul hX₁n hΔ (norm_nonneg _) hL)
  have hlt : ‖X₁ * Δ‖ < 1 := by linarith
  have hu : IsUnit (1 - X₁ * Δ) := isUnit_one_sub_of_norm_lt_one hlt
  have hS₁u : IsUnit S₁.det := Matrix.isUnit_det_of_right_inverse h11
  have hS₂u : IsUnit S₂.det := by
    rw [h13, det_mul]
    exact hS₁u.mul ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have hA₂ : IsUnit (fromBlocks P₂ B C D).det := by
    let := Matrix.invertibleOfIsUnitDet P₂ hP₂
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    exact hP₂.mul hS₂u
  set X₂ := ((fromBlocks P₂ B C D)⁻¹).toBlocks₂₂ with hX₂
  have h21 : S₂ * X₂ = 1 := gr_block_inv B C D hP₂ hA₂
  have h11' : X₁ * S₁ = 1 := mul_eq_one_comm.1 h11
  have h22 : X₂ = X₁ + X₁ * Δ * X₂ := by
    calc X₂ = X₁ * S₁ * X₂ := by rw [h11', Matrix.one_mul]
      _ = X₁ * (S₂ * X₂ + Δ * X₂) := by rw [Matrix.mul_assoc, h12, Matrix.add_mul]
      _ = X₁ + X₁ * Δ * X₂ := by rw [h21, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have h23 : ‖X₁ * Δ * X₂‖ ≤ L * δ * ‖X₂‖ :=
    (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hX₂n : ‖X₂‖ ≤ 2 * L := by
    have h3 : ‖X₂‖ ≤ ‖X₁‖ + ‖X₁ * Δ * X₂‖ := by
      conv_lhs => rw [h22]
      exact norm_add_le _ _
    have h4 : L * δ * ‖X₂‖ ≤ 1 / 2 * ‖X₂‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have h24 : ‖X₂ - X₁‖ ≤ 2 * L ^ 2 * δ := by
    have h3 : X₂ - X₁ = X₁ * Δ * X₂ := sub_eq_of_eq_add' h22
    rw [h3]
    refine h23.trans ?_
    have := mul_le_mul_of_nonneg_left hX₂n (mul_nonneg hL hδ)
    nlinarith
  exact (gr_norm_entry (X₂ - X₁) u v).trans h24

end Perturb

/-! ### The geometry of the central squares -/

section Geometry

variable {s : TileScale} {t : Tile b q}

/-- A position in a square inside the core is not on the boundary of the tile. -/
private theorem gr_interior (h : t.IsTileLaw s) {p : Fin (b * q) × Fin (b * q)}
    (hp : p ∈ tileSquare b q s.rc) :
    (1 ≤ p.1.val ∧ p.1.val + 1 < b * q) ∧ 1 ≤ p.2.val ∧ p.2.val + 1 < b * q := by
  have hr := h.room
  have hc : (Fin.ofNat (b * q) (b / 2 * q)).val = b / 2 * q := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 := abs_le.1 hp.1
  have h2 := abs_le.1 hp.2
  simp only [tileCtr, hc] at h1 h2
  omega

/-- Larger radii give larger squares. -/
private theorem gr_square_mono {r r' : ℕ} (h : r ≤ r') : tileSquare b q r ⊆ tileSquare b q r' := by
  intro p hp
  exact ⟨hp.1.trans (by exact_mod_cast h), hp.2.trans (by exact_mod_cast h)⟩

/-- The centre belongs to every square. -/
private theorem gr_ctr_mem (r : ℕ) : tileCtr b q ∈ tileSquare b q r := by
  constructor <;> simp

/-- The torus Hamiltonian is symmetric. -/
private theorem gr_ham_symm (L : ℕ) [NeZero L] (v : Site L → ℝ) :
    (torusHam L v)ᵀ = torusHam L v := by
  simpa [physHam] using physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)

/-- The hopping matrix is symmetric. -/
private theorem gr_hop_symm (L : ℕ) [NeZero L] (x y : Site L) :
    (Anderson2D.hopping L).map Complex.re x y = (Anderson2D.hopping L).map Complex.re y x := by
  have h := congrFun (congrFun (gr_ham_symm L 0) y) x
  simpa [torusHam] using h

/-- From a site inside its tile, hopping reaches exactly the four neighbours in the same tile. -/
private theorem gr_hop {c : Site m} {p : Fin (b * q) × Fin (b * q)} (h1 : 1 ≤ p.1.val)
    (h2 : p.1.val + 1 < b * q) (h3 : 1 ≤ p.2.val) (h4 : p.2.val + 1 < b * q)
    (u : Site (b * m * q)) :
    (Anderson2D.hopping (b * m * q)).map Complex.re (masked_Site b q m c p) u =
      if tileOf b q m u = c then tileHop (b * q) p (tilePos b q m u) else 0 := by
  have hsite : ∀ p' : Fin (b * q) × Fin (b * q), u = masked_Site b q m c p' ↔
      tileOf b q m u = c ∧ tilePos b q m u = p' := fun p' => by
    constructor
    · intro h
      rw [h, masked_tileOf_site, masked_tilePos_site]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h5, h6⟩
      rw [← h5, ← h6, masked_site_tile]
  have hsub : ∀ k a : ℕ, 1 ≤ a →
      ((k + (a - 1) : ℕ) : ZMod (b * m * q)) = ((k + a : ℕ) : ZMod (b * m * q)) - 1 := by
    intro k a ha
    rw [eq_sub_iff_add_eq, ← Nat.cast_add_one]
    congr 1
    omega
  have hadd : ∀ k a : ℕ,
      ((k + (a + 1) : ℕ) : ZMod (b * m * q)) = ((k + a : ℕ) : ZMod (b * m * q)) + 1 := by
    intro k a
    rw [← Nat.cast_add_one]
    rfl
  have e1 : masked_Site b q m c p + (1, 0) = masked_Site b q m c (⟨p.1.val + 1, h2⟩, p.2) := by
    refine Prod.ext ?_ ?_
    · exact (hadd _ _).symm
    · exact add_zero _
  have e2 : masked_Site b q m c p - (1, 0) =
      masked_Site b q m c (⟨p.1.val - 1, by omega⟩, p.2) := by
    refine Prod.ext ?_ ?_
    · exact (hsub _ _ h1).symm
    · exact sub_zero _
  have e3 : masked_Site b q m c p + (0, 1) = masked_Site b q m c (p.1, ⟨p.2.val + 1, h4⟩) := by
    refine Prod.ext ?_ ?_
    · exact add_zero _
    · exact (hadd _ _).symm
  have e4 : masked_Site b q m c p - (0, 1) =
      masked_Site b q m c (p.1, ⟨p.2.val - 1, by omega⟩) := by
    refine Prod.ext ?_ ?_
    · exact sub_zero _
    · exact (hsub _ _ h3).symm
  simp only [Matrix.map_apply, Anderson2D.hopping, Matrix.of_apply, e1, e2, e3, e4, Complex.add_re,
    apply_ite Complex.re, Complex.one_re, Complex.zero_re, hsite]
  by_cases hc : tileOf b q m u = c
  · simp only [hc, true_and, ite_true]
    set r := tilePos b q m u with hr
    have key : ∀ x y : ℤ, |x| + |y| = 1 ↔
        (x = -1 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) := by
      intro x y
      rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
        rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rw [hx, hy] <;> omega
    simp only [tileHop, Matrix.of_apply, key, Prod.ext_iff, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · simp [hc]

end Geometry

/-! ### The two Schur complements -/

section Schur

variable {s : TileScale} {t : Tile b q}

/-- The entries of the argument of the resolvent of the torus Hamiltonian. -/
private theorem gr_arg (L : ℕ) [NeZero L] (z a : Site L → ℝ) (E : ℝ) (x y : Site L) :
    scatArg (torusHam L z) a E 0 x y =
      (((Anderson2D.hopping L).map Complex.re x y : ℝ) : ℂ) +
        if x = y then (z x : ℂ) - E - Complex.I * a x else 0 := by
  by_cases h : x = y
  · subst h
    simp [scatArg, torusHam]
    ring
  · simp [scatArg, torusHam, h]

open Classical in
/-- §59.2, the exterior comparison: two potentials that differ only on the central squares of the
tiles in `K`, with invertible squares whose Schur terms differ by at most `δ`, have resolvent
entries off the cores that differ by at most `2 L² δ`, if the first resolvent has norm at most `L`
and `2 L δ ≤ 1`. -/
private theorem gr_schur (h : t.IsTileLaw s) {v w a : Site (b * m * q) → ℝ} {K : Finset (Site m)}
    {xv xw : Site m → TileField (b * q)} {yv yw : Site m → ℝ}
    (hvw : ∀ u, ¬ (tileOf b q m u ∈ K ∧ tilePos b q m u ∈ tileSquare b q (16 * s.chartN)) →
      w u = v u)
    (hv : ∀ c ∈ K, ∀ p ∈ tileSquare b q (16 * s.chartN), v (masked_Site b q m c p) =
      xv c p / Real.sqrt s.M + (if p = tileCtr b q then yv c else 0))
    (hw : ∀ c ∈ K, ∀ p ∈ tileSquare b q (16 * s.chartN), w (masked_Site b q m c p) =
      xw c p / Real.sqrt s.M + (if p = tileCtr b q then yw c else 0))
    (ha : ∀ u, tilePos b q m u ∈ tileSquare b q s.rc → a u = 0) {L δ : ℝ} (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (h2 : 2 * L * δ ≤ 1)
    (hext : ∀ c ∈ K, IsUnit (squarePencil b q s (xv c) (yv c)).det ∧
      IsUnit (squarePencil b q s (xw c) (yw c)).det ∧
      ‖squareSchur b q s (xv c) (yv c) - squareSchur b q s (xw c) (yw c)‖ ≤ δ)
    (hdet : IsUnit (scatArg (torusHam (b * m * q) v) a s.E 0).det)
    (hN : ‖scatResolvent (torusHam (b * m * q) v) a s.E 0‖ ≤ L) {i j : Site (b * m * q)}
    (hi : tilePos b q m i ∉ tileSquare b q s.rc) (hj : tilePos b q m j ∉ tileSquare b q s.rc) :
    ‖scatResolvent (torusHam (b * m * q) w) a s.E 0 i j -
      scatResolvent (torusHam (b * m * q) v) a s.E 0 i j‖ ≤ 2 * L ^ 2 * δ := by
  set S := tileSquare b q (16 * s.chartN) with hS
  have hSrc : S ⊆ tileSquare b q s.rc := gr_square_mono h.chart_core
  let E := {u : Site (b * m * q) // ¬ (tileOf b q m u ∈ K ∧ tilePos b q m u ∈ S)}
  let g : (↥S × ↥K) ⊕ E → Site (b * m * q) :=
    Sum.elim (fun p => masked_Site b q m p.2.val p.1.val) Subtype.val
  have hW : ∀ p : ↥S × ↥K, tileOf b q m (masked_Site b q m p.2.val p.1.val) ∈ K ∧
      tilePos b q m (masked_Site b q m p.2.val p.1.val) ∈ S := fun p => by
    rw [masked_tileOf_site, masked_tilePos_site]
    exact ⟨p.2.property, p.1.property⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (p | u) (p' | u') hpp
      · have h1 := congrArg (tileOf b q m) hpp
        have h3 := congrArg (tilePos b q m) hpp
        simp only [g, Sum.elim_inl, masked_tileOf_site, masked_tilePos_site] at h1 h3
        exact congrArg Sum.inl (Prod.ext (Subtype.ext h3) (Subtype.ext h1))
      · simp only [g, Sum.elim_inl, Sum.elim_inr] at hpp
        exact absurd (hpp ▸ hW p) u'.property
      · simp only [g, Sum.elim_inl, Sum.elim_inr] at hpp
        exact absurd (hpp ▸ hW p') u.property
      · exact congrArg Sum.inr (Subtype.ext hpp)
    · intro u
      by_cases hu : tileOf b q m u ∈ K ∧ tilePos b q m u ∈ S
      · exact ⟨Sum.inl (⟨_, hu.2⟩, ⟨_, hu.1⟩), masked_site_tile u⟩
      · exact ⟨Sum.inr ⟨u, hu⟩, rfl⟩
  let e := Equiv.ofBijective g hg
  have hel : ∀ p : ↥S × ↥K, e (Sum.inl p) = masked_Site b q m p.2.val p.1.val := fun _ => rfl
  have her : ∀ u : E, e (Sum.inr u) = u.val := fun _ => rfl
  set Tr : Matrix ↥S ↥(S)ᶜ ℝ := (tileHop (b * q)).submatrix Subtype.val Subtype.val with hTr
  set pv : Site m → Matrix ↥S ↥S ℝ := fun c => squarePencil b q s (xv c) (yv c) with hpv
  set pw : Site m → Matrix ↥S ↥S ℝ := fun c => squarePencil b q s (xw c) (yw c) with hpw
  set Mv : ↥K → Matrix ↥S ↥S ℂ := fun c => (-(pv c.val)).map Complex.ofRealHom with hMv
  set Mw : ↥K → Matrix ↥S ↥S ℂ := fun c => (-(pw c.val)).map Complex.ofRealHom with hMw
  set B : Matrix (↥S × ↥K) E ℂ := Matrix.of fun p u =>
    if tileOf b q m u.val = p.2.val then ((tileHop (b * q) p.1.val (tilePos b q m u.val) : ℝ) : ℂ)
    else 0 with hB
  set D : Matrix E E ℂ :=
    (scatArg (torusHam (b * m * q) v) a s.E 0).submatrix Subtype.val Subtype.val with hD
  have hint : ∀ p : ↥S, (1 ≤ p.val.1.val ∧ p.val.1.val + 1 < b * q) ∧
      1 ≤ p.val.2.val ∧ p.val.2.val + 1 < b * q := fun p => gr_interior h (hSrc p.property)
  -- The block form of the two arguments.
  have hblock : ∀ (z : Site (b * m * q) → ℝ) (x : Site m → TileField (b * q)) (y : Site m → ℝ),
      (∀ u : E, z u.val = v u.val) →
      (∀ c ∈ K, ∀ p ∈ S, z (masked_Site b q m c p) =
        x c p / Real.sqrt s.M + (if p = tileCtr b q then y c else 0)) →
      (scatArg (torusHam (b * m * q) z) a s.E 0).submatrix e e =
        fromBlocks (Matrix.blockDiagonal fun c : ↥K =>
          (-(squarePencil b q s (x c.val) (y c.val))).map Complex.ofRealHom) B Bᵀ D := by
    intro z x y hzv hz
    have hBentry : ∀ (p : ↥S × ↥K) (u : E),
        (((Anderson2D.hopping (b * m * q)).map Complex.re
            (masked_Site b q m p.2.val p.1.val) u.val : ℝ)
          : ℂ) = B p u := fun p u => by
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hint p.1
      rw [gr_hop h5 h6 h7 h8]
      simp only [hB, Matrix.of_apply]
      split_ifs <;> simp
    have hne : ∀ (p : ↥S × ↥K) (u : E), masked_Site b q m p.2.val p.1.val ≠ u.val := fun p u hpu =>
      u.property (hpu ▸ hW p)
    ext (p | u) (p' | u')
    · have h9 : masked_Site b q m p.2.val p.1.val = masked_Site b q m p'.2.val p'.1.val ↔
          p.2 = p'.2 ∧ p.1 = p'.1 := by
        constructor
        · intro h10
          have h11 := congrArg (tileOf b q m) h10
          have h12 := congrArg (tilePos b q m) h10
          simp only [masked_tileOf_site, masked_tilePos_site] at h11 h12
          exact ⟨Subtype.ext h11, Subtype.ext h12⟩
        · rintro ⟨h11, h12⟩
          rw [h11, h12]
      have ha0 : a (masked_Site b q m p.2.val p.1.val) = 0 :=
        ha _ (by rw [masked_tilePos_site]; exact hSrc p.1.property)
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hint p.1
      rw [Matrix.submatrix_apply, hel, hel, gr_arg, gr_hop h5 h6 h7 h8, masked_tileOf_site,
        masked_tilePos_site, fromBlocks_apply₁₁, blockDiagonal_apply,
        hz p.2.val p.2.property p.1.val p.1.property, ha0]
      simp only [h9]
      by_cases hc : p.2 = p'.2
      · have hc' : p'.2.val = p.2.val := by rw [hc]
        rw [ite_eq_left hc, ite_eq_left hc']
        simp only [hc, true_and, Matrix.map_apply, Matrix.neg_apply, squarePencil, Matrix.of_apply]
        by_cases hpp : p.1 = p'.1
        · rw [ite_eq_left hpp, ite_eq_left hpp]
          push_cast [Complex.ofRealHom_eq_coe]
          split_ifs <;> push_cast <;> ring
        · rw [ite_eq_right hpp, ite_eq_right hpp]
          push_cast [Complex.ofRealHom_eq_coe]
          ring
      · have hc' : p'.2.val ≠ p.2.val := fun h10 => hc (Subtype.ext h10.symm)
        rw [ite_eq_right hc, ite_eq_right hc', ite_eq_right fun h10 => hc h10.1]
        simp
    · rw [Matrix.submatrix_apply, hel, her, gr_arg, ite_eq_right (hne p u'), add_zero,
        fromBlocks_apply₁₂]
      exact hBentry p u'
    · rw [Matrix.submatrix_apply, her, hel, gr_arg, ite_eq_right (hne p' u).symm, add_zero,
        fromBlocks_apply₂₁, Matrix.transpose_apply, gr_hop_symm]
      exact hBentry p' u
    · rw [Matrix.submatrix_apply, her, her, fromBlocks_apply₂₂, hD, Matrix.submatrix_apply,
        gr_arg, gr_arg, hzv u]
  have hAv := hblock v xv yv (fun _ => rfl) hv
  have hAw := hblock w xw yw (fun u => hvw u.val u.property) hw
  -- The diagonal blocks are invertible.
  have hinv : ∀ (x : Site m → TileField (b * q)) (y : Site m → ℝ),
      (∀ c ∈ K, IsUnit (squarePencil b q s (x c) (y c)).det) →
      (Matrix.blockDiagonal fun c : ↥K =>
          (-(squarePencil b q s (x c.val) (y c.val))).map Complex.ofRealHom) *
        (Matrix.blockDiagonal fun c : ↥K =>
          (-(squarePencil b q s (x c.val) (y c.val))⁻¹).map Complex.ofRealHom) = 1 := by
    intro x y hu
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    congr 1
    funext c
    rw [Pi.one_apply, ← Matrix.map_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv _ (hu c.val c.property),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hIv := hinv xv yv fun c hc => (hext c hc).1
  have hIw := hinv xw yw fun c hc => (hext c hc).2.1
  -- The norm of the change of the Schur complement.
  set R : Matrix ((Fin (b * q) × Fin (b * q)) × ↥K) E ℂ :=
    (1 : Matrix ((Fin (b * q) × Fin (b * q)) × Site m) ((Fin (b * q) × Fin (b * q)) × Site m)
      ℂ).submatrix (Prod.map id Subtype.val)
      (fun u : E => (tilePos b q m u.val, tileOf b q m u.val)) with hR
  set E₀ : Matrix ↥(S)ᶜ (Fin (b * q) × Fin (b * q)) ℂ :=
    (1 : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ).submatrix
      Subtype.val id with hE₀
  set T : Matrix ↥S (Fin (b * q) × Fin (b * q)) ℂ := Tr.map Complex.ofRealHom * E₀ with hT
  have hTa : ∀ (p : ↥S) (r : Fin (b * q) × Fin (b * q)), r ∉ S →
      T p r = ((tileHop (b * q) p.val r : ℝ) : ℂ) := by
    intro p r hr
    rw [hT, Matrix.mul_apply, Finset.sum_eq_single (⟨r, hr⟩ : ↥(S)ᶜ)]
    · simp [hE₀, hTr, Matrix.one_apply]
    · intro o _ ho
      have : o.val ≠ r := fun h' => ho (Subtype.ext h')
      simp [hE₀, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  have hBT : B = Matrix.blockDiagonal (fun _ : ↥K => T) * R := by
    ext ⟨p, c⟩ u
    have h5 : (Matrix.blockDiagonal (fun _ : ↥K => T) * R) (p, c) u =
        T p (tilePos b q m u.val) * (if c.val = tileOf b q m u.val then 1 else 0) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single (tilePos b q m u.val)]
        · simp [hR, Matrix.one_apply, blockDiagonal_apply]
        · intro r _ hr
          simp [hR, hr]
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · intro c' _ hc'
        exact Finset.sum_eq_zero fun r _ => by
          rw [blockDiagonal_apply_ne _ _ _ hc'.symm, zero_mul]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    rw [h5]
    simp only [hB, Matrix.of_apply]
    by_cases hc : tileOf b q m u.val = c.val
    · have hr : tilePos b q m u.val ∉ S := fun hr => u.property ⟨hc ▸ c.property, hr⟩
      rw [ite_eq_left hc, ite_eq_left hc.symm, hTa p _ hr, mul_one]
    · rw [ite_eq_right hc, ite_eq_right (Ne.symm hc), mul_zero]
  have hCPB : ∀ Q : ↥K → Matrix ↥S ↥S ℂ, Bᵀ * Matrix.blockDiagonal Q * B =
      Rᵀ * Matrix.blockDiagonal (fun c => Tᵀ * Q c * T) * R := by
    intro Q
    have h5 : Matrix.blockDiagonal (fun c => Tᵀ * Q c * T) =
        Matrix.blockDiagonal (fun _ : ↥K => Tᵀ) * Matrix.blockDiagonal Q *
          Matrix.blockDiagonal (fun _ : ↥K => T) := by
      rw [blockDiagonal_mul (fun c => Tᵀ * Q c) (fun _ => T), blockDiagonal_mul (fun _ => Tᵀ) Q]
    rw [hBT, Matrix.transpose_mul, blockDiagonal_transpose, h5]
    simp only [Matrix.mul_assoc]
  have hRn : ‖R‖ ≤ 1 := by
    refine (gr_norm_submatrix _ (Function.injective_id.prodMap Subtype.val_injective) ?_).trans
      gr_norm_one
    intro u u' huu
    have h1 : tilePos b q m u.val = tilePos b q m u'.val ∧
        tileOf b q m u.val = tileOf b q m u'.val :=
      Prod.ext_iff.1 huu
    exact Subtype.ext (by
      rw [← masked_site_tile u.val, ← masked_site_tile u'.val, h1.1, h1.2])
  have hRTn : ‖Rᵀ‖ ≤ 1 := by
    rw [hR, Matrix.transpose_submatrix, Matrix.transpose_one]
    refine (gr_norm_submatrix _ ?_ (Function.injective_id.prodMap Subtype.val_injective)).trans
      gr_norm_one
    intro u u' huu
    have h1 : tilePos b q m u.val = tilePos b q m u'.val ∧
        tileOf b q m u.val = tileOf b q m u'.val :=
      Prod.ext_iff.1 huu
    exact Subtype.ext (by
      rw [← masked_site_tile u.val, ← masked_site_tile u'.val, h1.1, h1.2])
  have hE₀n : ‖E₀‖ ≤ 1 :=
    (gr_norm_submatrix _ Subtype.val_injective Function.injective_id).trans gr_norm_one
  have hE₀Tn : ‖E₀ᵀ‖ ≤ 1 := by
    rw [hE₀, Matrix.transpose_submatrix, Matrix.transpose_one]
    exact (gr_norm_submatrix _ Function.injective_id Subtype.val_injective).trans gr_norm_one
  have hss : ∀ (x : TileField (b * q)) (y : ℝ),
      squareSchur b q s x y = Trᵀ * (squarePencil b q s x y)⁻¹ * Tr := by
    intro x y
    unfold squareSchur
    rfl
  have hMn : ∀ c : ↥K, ‖Tᵀ * ((-(pw c.val)⁻¹).map Complex.ofRealHom -
      (-(pv c.val)⁻¹).map Complex.ofRealHom) * T‖ ≤ δ := by
    intro c
    have h5 : (-(pw c.val)⁻¹).map Complex.ofRealHom - (-(pv c.val)⁻¹).map Complex.ofRealHom =
        ((pv c.val)⁻¹ - (pw c.val)⁻¹).map Complex.ofRealHom := by
      ext
      simp
      ring
    have h6 : (Tr.map Complex.ofRealHom)ᵀ * ((pv c.val)⁻¹ - (pw c.val)⁻¹).map Complex.ofRealHom *
        Tr.map Complex.ofRealHom =
        (squareSchur b q s (xv c.val) (yv c.val) - squareSchur b q s (xw c.val) (yw c.val)).map
          Complex.ofRealHom := by
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hss, hss, Matrix.mul_sub,
        Matrix.sub_mul]
    have h7 : Tᵀ * ((-(pw c.val)⁻¹).map Complex.ofRealHom -
        (-(pv c.val)⁻¹).map Complex.ofRealHom) * T =
        E₀ᵀ * (squareSchur b q s (xv c.val) (yv c.val) -
            squareSchur b q s (xw c.val) (yw c.val)).map
          Complex.ofRealHom * E₀ := by
      rw [h5, ← h6, hT, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [h7]
    have h8 : ‖(squareSchur b q s (xv c.val) (yv c.val) -
        squareSchur b q s (xw c.val) (yw c.val)).map
        Complex.ofRealHom‖ ≤ δ := by
      refine (gr_norm_ofReal _).trans ?_
      convert (hext c.val c.property).2.2
    refine (l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
    refine (mul_le_mul (mul_le_mul hE₀Tn h8 (norm_nonneg _) zero_le_one) hE₀n (norm_nonneg _)
      (mul_nonneg zero_le_one hδ)).trans_eq ?_
    ring
  have hΔ : ‖Bᵀ * (Matrix.blockDiagonal Mw)⁻¹ * B - Bᵀ * (Matrix.blockDiagonal Mv)⁻¹ * B‖ ≤
      δ := by
    rw [Matrix.inv_eq_right_inv (show Matrix.blockDiagonal Mw * _ = 1 from hIw),
      Matrix.inv_eq_right_inv (show Matrix.blockDiagonal Mv * _ = 1 from hIv), hCPB, hCPB,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← blockDiagonal_sub]
    have h5 : ‖Matrix.blockDiagonal ((fun c : ↥K => Tᵀ *
        (-(squarePencil b q s (xw c.val) (yw c.val))⁻¹).map Complex.ofRealHom * T) -
        fun c : ↥K => Tᵀ * (-(squarePencil b q s (xv c.val) (yv c.val))⁻¹).map Complex.ofRealHom *
          T)‖ ≤ δ := by
      refine gr_norm_blockDiagonal _ hδ fun c => ?_
      rw [Pi.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact hMn c
    refine (l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
    refine (mul_le_mul (mul_le_mul hRTn h5 (norm_nonneg _) zero_le_one) hRn (norm_nonneg _)
      (mul_nonneg zero_le_one hδ)).trans_eq ?_
    ring
  -- Apply the perturbation bound.
  have hiE : ¬ (tileOf b q m i ∈ K ∧ tilePos b q m i ∈ S) := fun h' => hi (hSrc h'.2)
  have hjE : ¬ (tileOf b q m j ∈ K ∧ tilePos b q m j ∈ S) := fun h' => hj (hSrc h'.2)
  have hdet' : IsUnit (fromBlocks (Matrix.blockDiagonal Mv) B Bᵀ D).det := by
    rw [← hAv, Matrix.det_submatrix_equiv_self]
    exact hdet
  have hN' : ‖(fromBlocks (Matrix.blockDiagonal Mv) B Bᵀ D)⁻¹‖ ≤ L := by
    rw [← hAv, Matrix.inv_submatrix_equiv]
    exact (gr_norm_submatrix _ e.injective e.injective).trans hN
  have hmain := gr_perturb (Matrix.blockDiagonal Mv) (Matrix.blockDiagonal Mw) B Bᵀ D
    (Matrix.isUnit_det_of_right_inverse hIv) (Matrix.isUnit_det_of_right_inverse hIw) hdet' hL hδ
    hN' hΔ h2 ⟨i, hiE⟩ ⟨j, hjE⟩
  rw [← hAv, ← hAw, Matrix.inv_submatrix_equiv, Matrix.inv_submatrix_equiv] at hmain
  exact hmain

end Schur

/-! ### The central map on one tile and on the torus -/

/-- The completion of the marked alternative is measurable. -/
private theorem gr_meas_complete {s : TileScale} {t : Tile b q} (h : t.IsTileLaw s) :
    Measurable t.complete := by
  have hg : Measurable fun w : t.Sample => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine Measurable.ite ?_ ?_ ?_
  · exact (measurable_fst.comp measurable_fst) (measurableSet_singleton (1 : Fin 3))
  · exact measurable_const.prodMk (h.meas_chg.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  · exact hg.comp measurable_fst

/-- After the central change the field of one tile is Gaussian when `p' = 0`. -/
private theorem gr_tile_gauss {s : TileScale} {t : Tile b q} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hp : s.p' = 0) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    ((t.law s ν).prod ν).map (fun x => (t.complete x).2) = tileGauss (b * q) := by
  have := h.prior
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hm : Measurable fun w : t.Sample => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h1 : (fun x => (t.complete x).2) = Prod.snd ∘ t.complete := rfl
  rw [h1, ← Measure.map_map measurable_snd (gr_meas_complete h), Tile.complete_law h hν hR,
    Measure.map_map measurable_snd hm]
  have h2 : t.lateLaw s = (Measure.dirac 0).prod (t.prior.prod (tileGauss (b * q))) := by
    have h3 : (fun x => 1 - ENNReal.ofReal s.p' * t.lateOut x) =
        (1 : TileField (b * q) → ℝ≥0∞) := by
      funext x
      simp [hp]
    unfold Tile.lateLaw
    rw [h3, withDensity_one, hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, zero_add]
  have h4 : (Prod.snd ∘ fun w : t.Sample => (w.1, w.2.2)) = Prod.snd ∘ Prod.snd := rfl
  rw [h2, h4, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- The central map of §59.2 gives back the Gaussian law on the torus of sites: the marked tiles are
moved once with a shift of the law `ν`. -/
theorem complete_gauss {s : TileScale} {t : Tile b q} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hp : s.p' = 0) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    (Measure.pi fun _ : Site m => (t.law s ν).prod ν).map
        (fun w => gluePot b q m s.M fun c => (t.complete (w c)).2) =
      (noiseLaw (b * m * q)).map fun g x => g x / Real.sqrt s.M := by
  have hl : IsProbabilityMeasure (t.law s ν) := Tile.law_isProbability h hν hR
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hmc := gr_meas_complete h
  have h1 : MeasurePreserving (fun (w : Site m → t.Sample × ℝ) c => (t.complete (w c)).2)
      (Measure.pi fun _ : Site m => (t.law s ν).prod ν)
      (Measure.pi fun _ : Site m => tileGauss (b * q)) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_snd.comp hmc, gr_tile_gauss h hp hν hR⟩
  have h2 : MeasurePreserving
      (fun (z : Site m → TileField (b * q)) (x : Site (b * m * q)) =>
        z (tileOf b q m x) (tilePos b q m x))
      (Measure.pi fun _ : Site m => tileGauss (b * q)) (noiseLaw (b * m * q)) := by
    have hf : Function.Injective fun x : Site (b * m * q) => (tileOf b q m x, tilePos b q m x) := by
      intro x y hxy
      have h3 : tileOf b q m x = tileOf b q m y ∧ tilePos b q m x = tilePos b q m y :=
        Prod.ext_iff.1 hxy
      rw [← masked_site_tile x, ← masked_site_tile y, h3.1, h3.2]
    exact masked_field_proj (gaussianReal 0 1) _ hf
  have h3 := h2.comp h1
  have hd : Measurable fun (g : Site (b * m * q) → ℝ) x => g x / Real.sqrt s.M :=
    Measurable.of_eval fun x => (measurable_pi_apply x).div_const _
  have h4 : (fun w : Site m → t.Sample × ℝ => gluePot b q m s.M fun c => (t.complete (w c)).2) =
      (fun (g : Site (b * m * q) → ℝ) x => g x / Real.sqrt s.M) ∘
        (fun (z : Site m → TileField (b * q)) (x : Site (b * m * q)) =>
          z (tileOf b q m x) (tilePos b q m x)) ∘
        fun (w : Site m → t.Sample × ℝ) c => (t.complete (w c)).2 := by
    funext w x
    simp only [gluePot, Function.comp_apply]
  rw [← h3.map_eq, Measure.map_map hd h3.measurable, h4]

/-! ### The comparison of the two laws -/

/-- The half power of a scattering entry is at most that of the other plus that of a bound of the
difference. -/
private theorem gr_half {x y c : ℂ} {δ : ℝ} (h : ‖x - y‖ ≤ δ) (hc : c = x - y) :
    ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖y‖ ^ (1 / 2 : ℝ) + δ ^ (1 / 2 : ℝ) := by
  have h1 : ‖x‖ ≤ ‖y‖ + ‖c‖ := by
    have h2 := norm_add_le y c
    rwa [hc, add_sub_cancel, ← hc] at h2
  refine (Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)).trans ?_
  refine (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) (by norm_num)
    (by norm_num)).trans ?_
  have h3 : ‖c‖ ≤ δ := by rw [hc]; exact h
  have h4 := Real.rpow_le_rpow (norm_nonneg c) h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-- An off-diagonal scattering entry between two probes of strength `γ`. -/
private theorem gr_entry {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {i j : Site N} (hij : i ≠ j) (hi : a i = γ) (hj : a j = γ) :
    scatMatrix H a E 0 i j = 2 * Complex.I * (γ : ℂ) * scatResolvent H a E 0 i j := by
  have h1 : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
  simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, hi, hj]
  rw [← h1]
  ring

open Classical in
/-- The pointwise comparison of §59.2: at a tile sample whose central changes satisfy
(29.9) [eq:P34], with shifts in `[-R, R]` and with a bounded inverse at the moved field, the two
scattering entries between the probes differ by at most `4 γ L₁² e^{-a₀ v}`. -/
private theorem gr_point {s : TileScale} {t : Tile b q} (h : t.IsTileLaw s) {γ L₁ : ℝ}
    {i j : Site (b * m * q)} (hγ : 0 < γ)
    (hi : tilePos b q m i ∉ tileSquare b q s.rc) (hj : tilePos b q m j ∉ tileSquare b q s.rc)
    (hij : i ≠ j) (hL : 1 ≤ L₁) (hs : 2 * L₁ * Real.exp (-(s.a₀ * s.v)) ≤ 1)
    (z : Site m → t.Sample) (y : Site m → ℝ) (hy : ∀ c, |y c| ≤ s.R)
    (hOK : s.IsFine → ∀ c, (z c).1 = 1 → t.ExteriorOK s (z c).2.1 (z c).2.2)
    (v w : Site (b * m * q) → ℝ)
    (hv : v = gluePot b q m s.M fun c => (t.complete (z c, y c)).2)
    (hw : w = gluePot b q m s.M (fun c => (z c).2.2) +
      atCentres b q m fun c => if (z c).1 = 1 then y c else 0)
    (hdet : IsUnit (scatArg (torusHam (b * m * q) v) (probeStr γ {i, j}) s.E 0).det)
    (hN : ‖scatResolvent (torusHam (b * m * q) v) (probeStr γ {i, j}) s.E 0‖ ≤ L₁) :
    ‖scatMatrix (torusHam (b * m * q) v) (probeStr γ {i, j}) s.E 0 i j -
        scatMatrix (torusHam (b * m * q) w) (probeStr γ {i, j}) s.E 0 i j‖ ≤
      4 * γ * L₁ ^ 2 * Real.exp (-(s.a₀ * s.v)) := by
  have hδ : (0 : ℝ) ≤ Real.exp (-(s.a₀ * s.v)) := (Real.exp_pos _).le
  have hM : 0 < Real.sqrt s.M := Real.sqrt_pos.2 h.M_pos
  have hglue : ∀ (W : Site m → TileField (b * q)) (c : Site m) (p : Fin (b * q) × Fin (b * q)),
      gluePot b q m s.M W (masked_Site b q m c p) = W c p / Real.sqrt s.M := fun W c p => by
    unfold gluePot
    rw [masked_tileOf_site, masked_tilePos_site]
  have hcentre : ∀ (f : Site m → ℝ) (c : Site m) (p : Fin (b * q) × Fin (b * q)),
      atCentres b q m f (masked_Site b q m c p) = if p = tileCtr b q then f c else 0 :=
    fun f c p => by
      unfold atCentres
      rw [masked_tileOf_site, masked_tilePos_site]
  have hcomp : ∀ c, (t.complete (z c, y c)).2 =
      if (z c).1 = 1 then t.chg (z c).2.1 (y c) (z c).2.2 else (z c).2.2 := fun c => by
    unfold Tile.complete
    split_ifs <;> rfl
  have hzero : 0 ≤ 4 * γ * L₁ ^ 2 * Real.exp (-(s.a₀ * s.v)) :=
    mul_nonneg (by positivity) hδ
  by_cases hf : s.IsFine
  swap
  · have hvw : v = w := by
      funext u
      rw [hv, hw, Pi.add_apply]
      unfold gluePot atCentres
      dsimp only
      rw [hcomp]
      by_cases h1 : (z (tileOf b q m u)).1 = 1
      · rw [ite_eq_left h1, h.literal hf, Pi.add_apply, add_div, Pi.single_apply, ite_eq_left h1,
          add_right_inj]
        split_ifs
        · rw [mul_div_cancel_left₀ _ hM.ne']
        · rw [zero_div]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_self, add_zero]
    rw [← hvw, sub_self, norm_zero]
    exact hzero
  set K := Finset.univ.filter fun c : Site m => (z c).1 = 1 with hK
  have hmem : ∀ c, c ∈ K ↔ (z c).1 = 1 := fun c => by simp [hK]
  set a := probeStr γ ({i, j} : Finset (Site (b * m * q))) with ha
  have ha0 : ∀ u, tilePos b q m u ∈ tileSquare b q s.rc → a u = 0 := by
    intro u hu
    have h1 : u ∉ ({i, j} : Finset (Site (b * m * q))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h' => hi (h' ▸ hu), fun h' => hj (h' ▸ hu)⟩
    simp only [ha, probeStr, h1, ite_false]
  have hsq : ∀ {r r' : ℕ}, r ≤ r' → ∀ p, p ∉ tileSquare b q r' → p ∉ tileSquare b q r :=
    fun hr p hp h' => hp (gr_square_mono hr h')
  have hres := gr_schur h (v := v) (w := w) (a := a) (K := K)
    (xv := fun c => t.chg (z c).2.1 (y c) (z c).2.2) (yv := fun _ => 0)
    (xw := fun c => (z c).2.2) (yw := y) (L := L₁) (δ := Real.exp (-(s.a₀ * s.v)))
    (i := i) (j := j) (by
      intro u hu
      rw [hv, hw, Pi.add_apply]
      unfold gluePot atCentres
      dsimp only
      rw [hcomp]
      by_cases h1 : (z (tileOf b q m u)).1 = 1
      · have h2 : tilePos b q m u ∉ tileSquare b q (16 * s.chartN) :=
          fun h' => hu ⟨(hmem _).2 h1, h'⟩
        have h3 : tilePos b q m u ≠ tileCtr b q := fun h' => h2 (h' ▸ gr_ctr_mem _)
        rw [ite_eq_right h3, add_zero, ite_eq_left h1,
          (h.moves hf _ _ _ (hy _)).1 _ (hsq (by omega) _ h2)]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_self, add_zero]) (by
      intro c hc p _
      rw [hv, hglue, hcomp, ite_eq_left ((hmem c).1 hc), ite_self, add_zero]) (by
      intro c hc p _
      rw [hw, Pi.add_apply, hglue, hcentre, ite_eq_left ((hmem c).1 hc)])
    ha0 (by linarith) hδ hs (by
      intro c hc
      have h1 := hOK hf c ((hmem c).1 hc) (y c) (hy c)
      refine ⟨h1.1, h1.2.1, ?_⟩
      convert h1.2.2) hdet hN hi hj
  have hai : a i = γ := by simp [ha, probeStr]
  have haj : a j = γ := by simp [ha, probeStr]
  rw [gr_entry _ a _ hγ.le hij hai haj, gr_entry _ a _ hγ.le hij hai haj, ← mul_sub, norm_mul,
    norm_sub_rev]
  have h2 : ‖(2 : ℂ) * Complex.I * (γ : ℂ)‖ = 2 * γ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ.le, Complex.norm_two]
  rw [h2]
  refine (mul_le_mul_of_nonneg_left hres (by positivity)).trans_eq ?_
  ring

/-- §59.2 and the last paragraph of §65.3 for two probes `i`, `j` of strength `γ` off the cores, at
every number `n ≥ 1` of pieces. The errors are the mass of the total shift outside `[-R, R]`, the
exceptional set of (29.9) [eq:P34], the probability `ρ` that the inverse with the Gaussian potential
exceeds `L₁`, and the change of the exterior inverse on the cap. -/
theorem gauss_return {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale} {A τ γ L₁ ρ : ℝ}
    {t : Tile b q} {n : ℕ} {i j : Site (b * m * q)} (h : t.IsTileLaw s) (hp : s.p' = 0)
    (hA : 4 * s.p ≤ A) (hR : 4 * A ≤ s.R) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hγ : 0 < γ)
    (hi : tilePos b q m i ∉ tileSquare b q s.rc) (hj : tilePos b q m j ∉ tileSquare b q s.rc)
    (hij : i ≠ j) (hL : 1 ≤ L₁) (hs : 2 * L₁ * Real.exp (-(s.a₀ * s.v)) ≤ 1)
    (hcap : (noiseLaw (b * m * q)).real {g | L₁ < ‖scatResolvent (torusHam (b * m * q)
      fun x => g x / Real.sqrt s.M) (probeStr γ {i, j}) s.E 0‖} ≤ ρ) :
    ∫ g, ‖scatMatrix (torusHam (b * m * q) fun x => g x / Real.sqrt s.M) (probeStr γ {i, j})
        s.E 0 i j‖ ^ (1 / 2 : ℝ) ∂noiseLaw (b * m * q) ≤
      ∫ ω, ‖maskState s τ t (probeStr γ {i, j}) ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
          ∂fullLaw χ s A τ t (cutShift χ A s.p τ n s.R) m n +
        (m : ℝ) ^ 2 * ((totalShift χ A s.p τ n).real {y | s.R < |y|} +
          Real.exp (-(s.a₀ * s.v))) + ρ +
        (8 * γ * L₁ ^ 2 * Real.exp (-(s.a₀ * s.v))) ^ (1 / 2 : ℝ) := by
  classical
  set a := probeStr γ ({i, j} : Finset (Site (b * m * q))) with ha
  set δ := Real.exp (-(s.a₀ * s.v)) with hδdef
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have hM : 0 < Real.sqrt s.M := Real.sqrt_pos.2 h.M_pos
  have ha0 : ∀ x, 0 ≤ a x := fun x => by
    simp only [ha, probeStr]
    split_ifs
    exacts [hγ.le, le_rfl]
  have hν := cutShift_isCentralShift hχ h.p_pos hA hτ hτ1 hn hR
  obtain ⟨κ, hκ1, hκ2, hκ3⟩ := exists_cutShift_coupling hχ h.p_pos hA hτ hτ1 hn hR
  set ν := cutShift χ A s.p τ n s.R with hνdef
  have := hν.prob
  have hκp : IsProbabilityMeasure κ := by
    refine ⟨?_⟩
    have h1 := congrArg (fun μ : Measure ℝ => μ Set.univ) hκ2
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using h1
  set Q := totalShift χ A s.p τ n with hQdef
  have hQp : IsProbabilityMeasure Q := by
    rw [← hκ1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hl : IsProbabilityMeasure (t.law s ν) := Tile.law_isProbability h hν.prob hν.support
  set P := Measure.pi fun _ : Site m => (t.law s ν).prod κ with hP
  have hπ₁ : MeasurePreserving (fun (ω : Site m → t.Sample × ℝ × ℝ) c => ((ω c).1, (ω c).2.1)) P
      (Measure.pi fun _ : Site m => (t.law s ν).prod Q) :=
    measurePreserving_pi _ _ fun _ => (MeasurePreserving.id _).prod ⟨measurable_fst, hκ1⟩
  have hπ₂ : MeasurePreserving (fun (ω : Site m → t.Sample × ℝ × ℝ) c => ((ω c).1, (ω c).2.2)) P
      (Measure.pi fun _ : Site m => (t.law s ν).prod ν) :=
    measurePreserving_pi _ _ fun _ => (MeasurePreserving.id _).prod ⟨measurable_snd, hκ2⟩
  -- The clocks integrate out of the full law.
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsh := fun b => masked_shift_prob hχ A b
  set sh := Measure.pi fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal with hsh'
  have hsum : Measurable fun y : Option (Fin n) → ℝ => ∑ k, y k := by fun_prop
  have htile : MeasurePreserving (fun x : FullSample t n => (x.1, ∑ k, x.2.2 k))
      (fullTile χ s A τ t ν n) ((t.law s ν).prod Q) := by
    have h1 : MeasurePreserving (fun y : Option (Fin n) → ℝ => ∑ k, y k) sh Q := ⟨hsum, rfl⟩
    have h2 := h1.comp (measurePreserving_snd
      (μ := Measure.pi fun _ : Fin n => expMeasure 1) (ν := sh))
    exact (MeasurePreserving.id (t.law s ν)).prod h2
  have hft : IsProbabilityMeasure (fullTile χ s A τ t ν n) := by
    unfold fullTile
    infer_instance
  have hφ : MeasurePreserving (fun (ω : Site m → FullSample t n) c => ((ω c).1, ∑ k, (ω c).2.2 k))
      (fullLaw χ s A τ t ν m n) (Measure.pi fun _ : Site m => (t.law s ν).prod Q) :=
    measurePreserving_pi _ _ fun _ => htile
  -- No tile has the second alternative.
  have hγP : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hst : ∀ᵐ x ∂t.law s ν, x.1 ≠ 2 := by
    have := h.prior
    have : IsProbabilityMeasure t.present := ⟨h.mass⟩
    have h1 : t.law s ν (({2} : Set (Fin 3)) ×ˢ Set.univ) = 0 := by
      have h2 : ∀ d : Fin 3, d ≠ 2 → Measure.dirac d ({2} : Set (Fin 3)) = 0 := fun d hd => by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [hd]
      unfold Tile.law
      rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero, add_apply,
        Measure.prod_prod, Measure.prod_prod, h2 1 (by decide), h2 0 (by decide), zero_mul,
        zero_mul, add_zero]
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h1
    simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hx
    exact ⟨hx, Set.mem_univ _⟩
  -- The integrand.
  set F : (Site (b * m * q) → ℝ) → ℝ :=
    fun u => ‖scatMatrix (torusHam (b * m * q) u) a s.E 0 i j‖ ^ (1 / 2 : ℝ) with hF
  have hham : ∀ x y, Measurable fun u : Site (b * m * q) → ℝ => torusHam (b * m * q) u x y := by
    intro x y
    simp only [torusHam, Matrix.add_apply, Matrix.diagonal_apply]
    refine measurable_const.add ?_
    split_ifs
    exacts [measurable_pi_apply x, measurable_const]
  have hFm : Measurable F :=
    (masked_meas_scat (fun u => torusHam (b * m * q) u) (fun _ => a) s.E hham
      (fun _ => measurable_const) i j).norm.pow_const _
  have hF0 : ∀ u, 0 ≤ F u := fun u => Real.rpow_nonneg (norm_nonneg _) _
  have hF1 : ∀ u, F u ≤ 1 := fun u => by
    refine Real.rpow_le_one (norm_nonneg _) ?_ (by norm_num)
    exact entry_norm_bound_of_unitary
      (masked_scat_unitary (gr_ham_symm _ u) ha0 s.E).1 i j
  have hFint : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (G : Ω → Site (b * m * q) → ℝ), Measurable G → Integrable (fun ω => F (G ω)) μ := by
    intro Ω _ μ _ G hG
    refine Integrable.of_bound (hFm.comp hG).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hF0 _)]
    exact hF1 _
  -- The two potentials.
  set W₀ : (Site m → t.Sample × ℝ) → Site (b * m * q) → ℝ := fun z =>
    gluePot b q m s.M (fun c => (z c).1.2.2) +
      atCentres b q m fun c => if (z c).1.1 = 1 then (z c).2 else 0 with hW₀
  set V : (Site m → t.Sample × ℝ × ℝ) → Site (b * m * q) → ℝ := fun ω =>
    gluePot b q m s.M fun c => (t.complete ((ω c).1, (ω c).2.2)).2 with hVdef
  have hW₀m : Measurable W₀ := by
    refine Measurable.of_eval fun x => ?_
    simp only [hW₀, Pi.add_apply]
    refine Measurable.add ?_ (masked_meas_atCentres _ (fun c => ?_) x)
    · have h1 : Measurable fun z : Site m → t.Sample × ℝ => (z (tileOf b q m x)).1.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _)))
      exact ((measurable_pi_apply (tilePos b q m x)).comp h1).div_const _
    · refine Measurable.ite ?_ (measurable_snd.comp (measurable_pi_apply c)) measurable_const
      exact (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply c)))
        (measurableSet_singleton (1 : Fin 3))
  have hVm : Measurable V := by
    refine Measurable.of_eval fun x => ?_
    have h1 : Measurable fun ω : Site m → t.Sample × ℝ × ℝ =>
        (t.complete ((ω (tileOf b q m x)).1, (ω (tileOf b q m x)).2.2)).2 :=
      measurable_snd.comp ((gr_meas_complete h).comp
        ((measurable_fst.comp (measurable_pi_apply _)).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _)))))
    exact ((measurable_pi_apply (tilePos b q m x)).comp h1).div_const _
  set d : (Site (b * m * q) → ℝ) → Site (b * m * q) → ℝ :=
    fun g x => g x / Real.sqrt s.M with hd
  have hdm : Measurable d := Measurable.of_eval fun x => (measurable_pi_apply x).div_const _
  have hVlaw : P.map V = (noiseLaw (b * m * q)).map d := by
    have h1 := complete_gauss (m := m) h hp hν.prob hν.support
    have h2 : Measurable fun (w : Site m → t.Sample × ℝ) =>
        gluePot b q m s.M fun c => (t.complete (w c)).2 := by
      refine Measurable.of_eval fun x => ?_
      have h3 : Measurable fun w : Site m → t.Sample × ℝ =>
          (t.complete (w (tileOf b q m x))).2 :=
        measurable_snd.comp ((gr_meas_complete h).comp (measurable_pi_apply _))
      exact ((measurable_pi_apply (tilePos b q m x)).comp h3).div_const _
    rw [← hπ₂.map_eq, Measure.map_map h2 hπ₂.measurable] at h1
    exact h1
  have hnoise : IsProbabilityMeasure (noiseLaw (b * m * q)) := by
    unfold noiseLaw
    infer_instance
  have hLHS : ∫ g, F (d g) ∂noiseLaw (b * m * q) = ∫ ω, F (V ω) ∂P := by
    rw [← integral_map hdm.aemeasurable hFm.aestronglyMeasurable, ← hVlaw,
      integral_map hVm.aemeasurable hFm.aestronglyMeasurable]
  have hRHS : ∫ ω, ‖maskState s τ t a ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
      ∂fullLaw χ s A τ t ν m n = ∫ ω, F (W₀ fun c => ((ω c).1, (ω c).2.1)) ∂P := by
    have h1 : ∀ᵐ ω ∂fullLaw χ s A τ t ν m n,
        ‖maskState s τ t a ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ) =
          F (W₀ fun c => ((ω c).1, ∑ k, (ω c).2.2 k)) := by
      have h2 : ∀ᵐ ω ∂fullLaw χ s A τ t ν m n, ∀ c : Site m, (ω c).1.1 ≠ 2 := by
        rw [ae_all_iff]
        intro c
        have h3 : ∀ᵐ x ∂fullTile χ s A τ t ν n, x.1.1 ≠ 2 := by
          unfold fullTile
          exact Measure.quasiMeasurePreserving_fst.ae hst
        exact (measurePreserving_eval (fun _ : Site m => fullTile χ s A τ t ν n)
          c).quasiMeasurePreserving.ae h3
      refine h2.mono fun ω hω => ?_
      have h3 : (fun c => fullShift (decide (c ∈ (∅ : Finset (Site m)))) 0 (ω c)) =
          fun c => if (ω c).1.1 = 1 then ∑ k, (ω c).2.2 k else 0 := by
        funext c
        simp [fullShift]
      have h4 : (atCentres b q m fun c =>
          fullStr s τ (decide (c ∈ (∅ : Finset (Site m)))) 0 (ω c)) = 0 := by
        have h5 : (fun c => fullStr s τ (decide (c ∈ (∅ : Finset (Site m)))) 0 (ω c)) =
            fun _ => 0 := by
          funext c
          simp [fullStr, hω c]
        funext x
        unfold atCentres
        rw [Pi.zero_apply]
        split_ifs
        · exact congrFun h5 _
        · rfl
      unfold maskState
      rw [h3, h4, zero_add]
    calc _ = ∫ ω, (F ∘ W₀) (fun c => ((ω c).1, ∑ k, (ω c).2.2 k))
          ∂fullLaw χ s A τ t ν m n := integral_congr_ae h1
      _ = ∫ z, (F ∘ W₀) z ∂(fullLaw χ s A τ t ν m n).map
          (fun ω c => ((ω c).1, ∑ k, (ω c).2.2 k)) :=
        (integral_map hφ.measurable.aemeasurable (hFm.comp hW₀m).aestronglyMeasurable).symm
      _ = ∫ z, (F ∘ W₀) z ∂P.map (fun ω c => ((ω c).1, (ω c).2.1)) := by
        rw [hφ.map_eq, hπ₁.map_eq]
      _ = _ := integral_map hπ₁.measurable.aemeasurable (hFm.comp hW₀m).aestronglyMeasurable
  -- The exceptional events.
  set Bad₁ : Set (Site m → t.Sample × ℝ × ℝ) := ⋃ c : Site m, {ω | (ω c).2.1 ≠ (ω c).2.2}
    with hBad₁
  set Bad₂ : Set (Site m → t.Sample × ℝ × ℝ) := ⋃ c : Site m, (fun ω => (ω c).1) ⁻¹'
    {x : t.Sample | s.IsFine ∧ x.1 = 1 ∧ ¬ t.ExteriorOK s x.2.1 x.2.2} with hBad₂
  set Bad₃ : Set (Site m → t.Sample × ℝ × ℝ) :=
    V ⁻¹' {u | L₁ < ‖scatResolvent (torusHam (b * m * q) u) a s.E 0‖} with hBad₃
  set Bad₀ : Set (Site m → t.Sample × ℝ × ℝ) :=
    {ω | ¬ (IsUnit (scatArg (torusHam (b * m * q) (V ω)) a s.E 0).det ∧
      (∀ c, |(ω c).2.2| ≤ s.R) ∧ ∀ c, (ω c).1.1 ≠ 2)} with hBad₀
  have hcard : Fintype.card (Site m) = m ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hP₁ : P.real Bad₁ ≤ (m : ℝ) ^ 2 * Q.real {y | s.R < |y|} := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have h1 : ∀ c : Site m, P.real {ω | (ω c).2.1 ≠ (ω c).2.2} = Q.real {y | s.R < |y|} := by
      intro c
      have h2 : MeasurePreserving (fun ω : Site m → t.Sample × ℝ × ℝ => (ω c).2) P κ :=
        (measurePreserving_snd (μ := t.law s ν) (ν := κ)).comp
          (measurePreserving_eval (fun _ : Site m => (t.law s ν).prod κ) c)
      have h3 : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
        (measurableSet_eq_fun measurable_fst measurable_snd).compl
      rw [← hκ3]
      exact h2.measureReal_preimage h3.nullMeasurableSet
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul]
    push_cast
    rfl
  have hP₂ : P.real Bad₂ ≤ (m : ℝ) ^ 2 * δ := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have h1 : ∀ c : Site m, P.real ((fun ω : Site m → t.Sample × ℝ × ℝ => (ω c).1) ⁻¹'
        {x : t.Sample | s.IsFine ∧ x.1 = 1 ∧ ¬ t.ExteriorOK s x.2.1 x.2.2}) ≤ δ := by
      intro c
      refine ENNReal.toReal_le_of_le_ofReal hδ ?_
      have h2 : MeasurePreserving (fun ω : Site m → t.Sample × ℝ × ℝ => (ω c).1) P (t.law s ν) :=
        (measurePreserving_fst (μ := t.law s ν) (ν := κ)).comp
          (measurePreserving_eval (fun _ : Site m => (t.law s ν).prod κ) c)
      refine (Measure.le_map_apply h2.measurable.aemeasurable _).trans ?_
      rw [h2.map_eq]
      by_cases hf : s.IsFine
      swap
      · have h3 : {x : t.Sample | s.IsFine ∧ x.1 = 1 ∧ ¬ t.ExteriorOK s x.2.1 x.2.2} = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx => hf hx.1
        rw [h3, measure_empty]
        exact zero_le
      have := h.prior
      have : IsProbabilityMeasure t.present := ⟨h.mass⟩
      have : IsProbabilityMeasure (tileGauss (b * q)) := hγP
      set N := {w : t.Lab × TileField (b * q) | ¬ t.ExteriorOK s w.1 w.2} with hNdef
      have h4 : {x : t.Sample | s.IsFine ∧ x.1 = 1 ∧ ¬ t.ExteriorOK s x.2.1 x.2.2} ⊆
          ({1} : Set (Fin 3)) ×ˢ N := fun x hx => ⟨hx.2.1, hx.2.2⟩
      have h5 : ∀ d : Fin 3, d ≠ 1 → Measure.dirac d ({1} : Set (Fin 3)) = 0 := fun d hd => by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [hd]
      have h6 : ∀ M : Set (t.Lab × TileField (b * q)),
          t.law s ν (({1} : Set (Fin 3)) ×ˢ M) = ENNReal.ofReal s.p * t.present M := by
        intro M
        have h7 : Measure.dirac (1 : Fin 3) ({1} : Set (Fin 3)) = 1 := by
          rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
          simp
        unfold Tile.law
        rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero, add_apply,
          Measure.prod_prod, Measure.prod_prod, h7, h5 0 (by decide), zero_mul, add_zero, one_mul,
          smul_apply, smul_eq_mul]
      have h8 : ENNReal.ofReal s.p ≤ 1 := by
        have h9 := h6 Set.univ
        rw [h.mass, mul_one] at h9
        rw [← h9]
        exact prob_le_one
      refine (measure_mono h4).trans ?_
      rw [h6]
      exact (mul_le_mul' h8 (h.exterior hf)).trans_eq (one_mul _)
    refine (Finset.sum_le_sum fun c _ => h1 c).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    rfl
  have hP₃ : P.real Bad₃ ≤ ρ := by
    refine le_trans ?_ hcap
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have hne : (Real.sqrt s.M)⁻¹ ≠ 0 := inv_ne_zero hM.ne'
    let dE : (Site (b * m * q) → ℝ) ≃ᵐ (Site (b * m * q) → ℝ) :=
      MeasurableEquiv.piCongrRight fun _ =>
        (Homeomorph.mulRight₀ (Real.sqrt s.M)⁻¹ hne).toMeasurableEquiv
    have h1 : (dE : (Site (b * m * q) → ℝ) → Site (b * m * q) → ℝ) = d := by
      funext g x
      exact (div_eq_mul_inv _ _).symm
    refine (Measure.le_map_apply hVm.aemeasurable _).trans ?_
    rw [hVlaw, ← h1, MeasurableEquiv.map_apply, h1]
    exact le_rfl
  have hP₀ : P Bad₀ = 0 := by
    have h1 : ∀ᵐ ω ∂P, IsUnit (scatArg (torusHam (b * m * q) (V ω)) a s.E 0).det := by
      have hc : Continuous fun u : Site (b * m * q) → ℝ =>
          (scatArg (torusHam (b * m * q) u) a s.E 0).det := by
        refine Continuous.matrix_det (continuous_matrix fun x y => ?_)
        simp only [gr_arg]
        refine continuous_const.add ?_
        split_ifs
        · exact ((Complex.continuous_ofReal.comp (continuous_apply x)).sub
            continuous_const).sub continuous_const
        · exact continuous_const
      have hGm : MeasurableSet {u : Site (b * m * q) → ℝ |
          IsUnit (scatArg (torusHam (b * m * q) u) a s.E 0).det} := by
        have h2 : {u : Site (b * m * q) → ℝ |
            IsUnit (scatArg (torusHam (b * m * q) u) a s.E 0).det} =
            {u | (scatArg (torusHam (b * m * q) u) a s.E 0).det = 0}ᶜ := by
          ext u
          simp [isUnit_iff_ne_zero]
        rw [h2]
        exact (isClosed_eq hc continuous_const).measurableSet.compl
      have h3 : ∀ᵐ g ∂noiseLaw (b * m * q),
          IsUnit (scatArg (torusHam (b * m * q) (d g)) a s.E 0).det := by
        set A₀ : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
          scatArg (torusHam (b * m * q) 0) a s.E 0 with hA₀
        have h4 := Anderson2D.finite_ae_isUnit_det A₀ (c := (Real.sqrt s.M)⁻¹)
          (inv_ne_zero hM.ne')
        have h5 : ∀ g : Site (b * m * q) → ℝ, scatArg (torusHam (b * m * q) (d g)) a s.E 0 =
            A₀ + Matrix.diagonal fun x => ((((Real.sqrt s.M)⁻¹ * g x : ℝ)) : ℂ) := by
          intro g
          ext x y
          rw [Matrix.add_apply, hA₀, gr_arg, gr_arg, Matrix.diagonal_apply]
          by_cases hxy : x = y
          · rw [ite_eq_left hxy, ite_eq_left hxy, ite_eq_left hxy]
            simp only [hd, Pi.zero_apply]
            push_cast
            ring
          · rw [ite_eq_right hxy, ite_eq_right hxy, ite_eq_right hxy]
            simp
        simp only [h5]
        exact h4
      have h6 : ∀ᵐ u ∂P.map V, IsUnit (scatArg (torusHam (b * m * q) u) a s.E 0).det := by
        rw [hVlaw, ae_map_iff hdm.aemeasurable hGm]
        exact h3
      exact ae_of_ae_map hVm.aemeasurable h6
    have h2 : ∀ᵐ ω ∂P, ∀ c : Site m, |(ω c).2.2| ≤ s.R := by
      rw [ae_all_iff]
      intro c
      have h3 : ∀ᵐ z ∂κ, |z.2| ≤ s.R := by
        have h4 : ∀ᵐ y ∂κ.map Prod.snd, |y| ≤ s.R := by rw [hκ2]; exact hν.support
        exact ae_of_ae_map measurable_snd.aemeasurable h4
      have h5 : MeasurePreserving (fun ω : Site m → t.Sample × ℝ × ℝ => (ω c).2) P κ :=
        (measurePreserving_snd (μ := t.law s ν) (ν := κ)).comp
          (measurePreserving_eval (fun _ : Site m => (t.law s ν).prod κ) c)
      exact h5.quasiMeasurePreserving.ae h3
    have h7 : ∀ᵐ ω ∂P, ∀ c : Site m, (ω c).1.1 ≠ 2 := by
      rw [ae_all_iff]
      intro c
      have h5 : MeasurePreserving (fun ω : Site m → t.Sample × ℝ × ℝ => (ω c).1) P (t.law s ν) :=
        (measurePreserving_fst (μ := t.law s ν) (ν := κ)).comp
          (measurePreserving_eval (fun _ : Site m => (t.law s ν).prod κ) c)
      exact h5.quasiMeasurePreserving.ae hst
    rw [hBad₀, ← ae_iff]
    filter_upwards [h1, h2, h7] with ω h8 h9 h10
    exact ⟨h8, h9, h10⟩
  set Bad := Bad₁ ∪ Bad₂ ∪ Bad₃ ∪ Bad₀ with hBad
  have hPBad : P.real Bad ≤ (m : ℝ) ^ 2 * (Q.real {y | s.R < |y|} + δ) + ρ := by
    have h0 : P.real Bad₀ = 0 := by rw [measureReal_def, hP₀, ENNReal.toReal_zero]
    have h1 := measureReal_union_le (μ := P) (Bad₁ ∪ Bad₂ ∪ Bad₃) Bad₀
    have h2 := measureReal_union_le (μ := P) (Bad₁ ∪ Bad₂) Bad₃
    have h3 := measureReal_union_le (μ := P) Bad₁ Bad₂
    rw [mul_add]
    linarith
  -- The pointwise comparison.
  set C := (8 * γ * L₁ ^ 2 * δ) ^ (1 / 2 : ℝ) with hC
  have hC0 : 0 ≤ C := Real.rpow_nonneg (mul_nonneg (by positivity) hδ) _
  have hpt : ∀ ω, F (V ω) ≤ F (W₀ fun c => ((ω c).1, (ω c).2.1)) + C +
      (toMeasurable P Bad).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ Bad
    · rw [Set.indicator_of_mem (subset_toMeasurable P Bad hω)]
      have h1 := hF1 (V ω)
      have h2 := hF0 (W₀ fun c => ((ω c).1, (ω c).2.1))
      linarith
    have hind : 0 ≤ (toMeasurable P Bad).indicator (fun _ => (1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    rw [hBad] at hω
    simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hω
    have h5 : ∀ c, (ω c).2.1 = (ω c).2.2 := fun c => by
      by_contra h'
      exact h1 (Set.mem_iUnion.2 ⟨c, h'⟩)
    have h6 : IsUnit (scatArg (torusHam (b * m * q) (V ω)) a s.E 0).det ∧
        (∀ c, |(ω c).2.2| ≤ s.R) ∧ ∀ c, (ω c).1.1 ≠ 2 := by
      by_contra h'
      exact h4 h'
    have h7 : ‖scatResolvent (torusHam (b * m * q) (V ω)) a s.E 0‖ ≤ L₁ := not_lt.1 h3
    have h8 : s.IsFine → ∀ c, (ω c).1.1 = 1 →
        t.ExteriorOK s (ω c).1.2.1 (ω c).1.2.2 := fun hf c hc => by
      by_contra h'
      exact h2 (Set.mem_iUnion.2 ⟨c, hf, hc, h'⟩)
    have h9 := gr_point h hγ hi hj hij hL hs (fun c => (ω c).1) (fun c => (ω c).2.2) h6.2.1 h8
      (V ω) (W₀ fun c => ((ω c).1, (ω c).2.1)) rfl
      (by simp only [hW₀, h5]) h6.1 h7
    have h10 := gr_half h9 rfl
    have h11 : (4 * γ * L₁ ^ 2 * δ) ^ (1 / 2 : ℝ) ≤ C := by
      refine Real.rpow_le_rpow (mul_nonneg (by positivity) hδ) ?_ (by norm_num)
      refine mul_le_mul_of_nonneg_right ?_ hδ
      nlinarith [mul_nonneg hγ.le (sq_nonneg L₁)]
    change F (V ω) ≤ F (W₀ fun c => ((ω c).1, (ω c).2.1)) + (4 * γ * L₁ ^ 2 * δ) ^ (1 / 2 : ℝ)
      at h10
    linarith
  have hint : ∫ ω, F (V ω) ∂P ≤
      ∫ ω, F (W₀ fun c => ((ω c).1, (ω c).2.1)) ∂P + C + P.real Bad := by
    have h1 : Integrable (fun ω => F (W₀ fun c => ((ω c).1, (ω c).2.1))) P :=
      hFint P _ (hW₀m.comp hπ₁.measurable)
    have h2 : Integrable ((toMeasurable P Bad).indicator fun _ => (1 : ℝ)) P :=
      (integrable_const 1).indicator (measurableSet_toMeasurable _ _)
    have h4 : Integrable (fun ω => F (W₀ fun c => ((ω c).1, (ω c).2.1)) + C) P :=
      h1.add (integrable_const _)
    have h3 := integral_mono (hFint P V hVm) (h4.add h2) hpt
    simp only [Pi.add_apply] at h3
    rw [integral_add h4 h2, integral_add h1 (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_indicator_const _ (measurableSet_toMeasurable _ _), smul_eq_mul,
      mul_one, measureReal_def P (toMeasurable P Bad), measure_toMeasurable,
      ← measureReal_def] at h3
    exact h3
  change ∫ g, F (d g) ∂noiseLaw (b * m * q) ≤ _
  rw [hLHS, hRHS]
  linarith

end AndersonEdge
