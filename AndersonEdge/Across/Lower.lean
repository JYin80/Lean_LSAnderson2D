module

public import AndersonEdge.Across.RootFind
public import AndersonEdge.Plane.Total
public import AndersonEdge.Window.Schur
public import AndersonEdge.Count.Branch
public import AndersonEdge.Volume.Compare

/-!
# The lower bound of the density

(68.6) [disp:lower:5]: from (68.5) [disp:lower:4] and the averaging rule (5.1) [pt:schur] on the
whole scalar square, on tori of either parity and on the plane, at both edges.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- (68.6) [disp:lower:5] with the constant `c = c_*` and the cutoffs `lam₀`, `u₀`, `d₀`: with
`T = c u` the measure `ν` is at least `λ² |I| e^{-1.5T}` in every Borel window `I` of the strip
`[u - 1, u + 1]`, on tori of either parity with `λ l ≥ 3 e^{6 c (u + 1)}` and on the plane, for both
signs. On the plane `ν` is the mean of the full spectral measure at the origin. -/
def LowerDensityAt (c lam₀ u₀ d₀ : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ u : ℝ, u₀ ≤ u →
    lam ^ 2 * (u - edgeShift lam) ≤ d₀ → ∀ I ⊆ Set.Icc (u - 1) (u + 1), MeasurableSet I →
    ∀ X : Space, X.SideGE (3 * Real.exp (6 * (c * (u + 1))) / lam) →
      ENNReal.ofReal (lam ^ 2 * Real.exp (-1.5 * (c * u))) * volume I ≤
        X.total (invDisorder lam) (branchSet sg lam I) fun _ => 1

/-! ### A unit vector with a small image -/

section Small

variable {n : Type*} [Fintype n]

/-- The matrices that map some unit vector to a vector of length at most `c` form a closed set. -/
private theorem acrossLower_small_isClosed (c : ℝ) :
    IsClosed {S : n → n → ℂ | ∃ w : n → ℂ, ∑ x, ‖w x‖ ^ 2 = 1 ∧
      ∑ x, ‖∑ y, S x y * w y‖ ^ 2 ≤ c ^ 2} := by
  set U : Set (n → ℂ) := {w | ∑ x, ‖w x‖ ^ 2 = 1} with hU
  have hUc : IsCompact U := by
    refine (isCompact_univ_pi fun _ : n => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun w hw x _ => ?_
    have h1 : ‖w x‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun y _ => sq_nonneg ‖w y‖) (Finset.mem_univ x)).trans_eq hw
    rw [mem_closedBall_zero_iff]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  have h : IsClosed {p : (n → n → ℂ) × U | ∑ x, ‖∑ y, p.1 x y * (p.2 : n → ℂ) y‖ ^ 2 ≤ c ^ 2} :=
    isClosed_le (continuous_finsetSum _ fun x _ => (continuous_finsetSum _ fun y _ =>
      ((continuous_apply y).comp ((continuous_apply x).comp continuous_fst)).mul
        ((continuous_apply y).comp (continuous_subtypeVal.comp continuous_snd))).norm.pow 2)
      continuous_const
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext S
  constructor
  · rintro ⟨w, h1, h2⟩
    exact ⟨(S, ⟨w, h1⟩), h2, rfl⟩
  · rintro ⟨⟨S', w⟩, h2, rfl⟩
    exact ⟨w, w.property, h2⟩

/-- A self-adjoint matrix that maps a unit vector to a vector of length at most `c` has an
eigenvalue of modulus at most `c`. -/
private theorem acrossLower_small_eigenvalue [DecidableEq n] {S : Matrix n n ℂ} (hS : S.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) {w : n → ℂ} (hw : ∑ x, ‖w x‖ ^ 2 = 1)
    (h : ∑ x, ‖∑ y, S x y * w y‖ ^ 2 ≤ c ^ 2) : ∃ i, |hS.eigenvalues i| ≤ c := by
  by_contra! hne
  set b := hS.eigenvectorBasis with hb
  have h1 : ∀ i, inner ℂ (b i) (WithLp.toLp 2 (S.mulVec w)) =
      (hS.eigenvalues i : ℂ) * inner ℂ (b i) (WithLp.toLp 2 w) := fun i => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    have h2 : Matrix.vecMul (star ⇑(b i)) S = star (S.mulVec ⇑(b i)) := by
      rw [Matrix.star_mulVec, hS.eq]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, h2, hS.mulVec_eigenvectorBasis,
      star_smul, star_trivial, smul_dotProduct, Complex.real_smul, dotProduct_comm]
  have h2 := b.sum_sq_norm_inner_right (WithLp.toLp 2 w)
  have h3 := b.sum_sq_norm_inner_right (WithLp.toLp 2 (S.mulVec w))
  rw [EuclideanSpace.norm_sq_eq] at h2 h3
  simp only [hw] at h2
  have h4 : ∑ i, c ^ 2 * ‖inner ℂ (b i) (WithLp.toLp 2 w)‖ ^ 2 <
      ∑ i, ‖inner ℂ (b i) (WithLp.toLp 2 (S.mulVec w))‖ ^ 2 := by
    have h5 : ∀ i, c ^ 2 < |hS.eigenvalues i| ^ 2 := fun i =>
      pow_lt_pow_left₀ (hne i) hc two_ne_zero
    obtain ⟨j, hj⟩ : ∃ j, inner ℂ (b j) (WithLp.toLp 2 w) ≠ 0 := by
      by_contra! h0
      simp [h0] at h2
    simp only [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (h5 i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_right (h5 j) (pow_pos (norm_pos_iff.2 hj) 2)⟩
  rw [← Finset.mul_sum, h2, mul_one, h3] at h4
  exact absurd h (not_le.2 h4)

/-- A multiple `t` of a unit vector changes the length of a vector by at most `|t|`. -/
private theorem acrossLower_small_shift {a w : n → ℂ} {ε t : ℝ} (hε : 0 ≤ ε)
    (hw : ∑ x, ‖w x‖ ^ 2 = 1) (h : ∑ x, ‖a x + t * w x‖ ^ 2 ≤ ε ^ 2) :
    ∑ x, ‖a x‖ ^ 2 ≤ (ε + |t|) ^ 2 := by
  have e : ∀ f : n → ℂ, ∑ x, ‖f x‖ ^ 2 = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ n)‖ ^ 2 := fun f =>
    (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 f : EuclideanSpace ℂ n)).symm
  have hs : (WithLp.toLp 2 a : EuclideanSpace ℂ n) =
      WithLp.toLp 2 (fun x => a x + t * w x) - (t : ℂ) • WithLp.toLp 2 w := by
    ext x
    simp
  rw [e] at h hw ⊢
  have h1 := le_of_sq_le_sq h hε
  have h2 : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ n)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hw, one_pow])
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, h2, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith

end Small

/-! ### The interior matrix on the square -/

section Square

variable {l : ℕ} [NeZero l]

/-- A neighbour of a site at distance less than `ρ` from the origin is at distance at most `ρ`. -/
private theorem acrossLower_hop {ρ : ℕ} {x y : Site l} (hx : torusDist x 0 < ρ)
    (h : hopping l x y ≠ 0) : torusDist y 0 ≤ ρ := by
  have c : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h1 : ((1 : ZMod l).valMinAbs).natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  have hp : ∀ a : ZMod l, cyclicDist (a + 1) 0 ≤ cyclicDist a 0 + 1 := fun a => by
    rw [c, c, sub_zero, sub_zero]
    exact (ZMod.natAbs_valMinAbs_add_le a 1).trans
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_left h1 _))
  have hm : ∀ a : ZMod l, cyclicDist (a - 1) 0 ≤ cyclicDist a 0 + 1 := fun a => by
    have h2 : ((-1 : ZMod l).valMinAbs).natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
    rw [c, c, sub_zero, sub_zero, sub_eq_add_neg]
    exact (ZMod.natAbs_valMinAbs_add_le a (-1)).trans
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_left h2 _))
  have hy : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    exact h (by simp [hopping, c1, c2, c3, c4])
  have a1 := hp x.1
  have a2 := hp x.2
  have a3 := hm x.1
  have a4 := hm x.2
  simp only [torusDist, Prod.fst_zero, Prod.snd_zero] at hx ⊢
  rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero] <;>
    omega

/-- The rows of `K` at distance less than `ρ` from the origin do not leave the square. -/
private theorem acrossLower_row (sg lam κ E : ℝ) (V : Site l → ℝ) {ρ : ℕ} {x y : Site l}
    (hx : torusDist x 0 < ρ) (hy : y ∉ tball 0 ρ) : torusK sg lam κ E V x y = 0 := by
  have h1 : ¬torusDist y 0 ≤ ρ := fun h => hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have h2 : hopping l x y = 0 := by
    by_contra h
    exact h1 (acrossLower_hop hx h)
  have h3 : x ≠ y := by
    rintro rfl
    exact h1 hx.le
  simp [torusK, torusH, h2, h3]

/-- (68.5) [disp:lower:4] at the correction of the Schur complement: the correction is self-adjoint
and lives on the inner boundary of the square, so the Schur complement on the square maps some unit
vector to a vector of length at most `ε`. -/
private theorem acrossLower_schur_small {sg lam v ε : ℝ} {ρ : ℕ} {V : Site l → ℝ}
    (h : NearRoot sg lam v ε ρ V) {D : Finset (Site l)} (hD : D = tball 0 ρ) :
    ∃ w : D → ℂ, ∑ x, ‖w x‖ ^ 2 = 1 ∧
      ∑ x, ‖∑ y, schurOn (scaledK sg lam v V) D x y * w y‖ ^ 2 ≤ ε ^ 2 := by
  classical
  set K := scaledK sg lam v V with hK
  have hKH : K.IsHermitian := torusK_isHermitian _ _ _ _ _
  set S := schurOn K D with hS
  have hSH : S.IsHermitian := schurOn_isHermitian hKH D
  set B : Matrix (Site l) (Site l) ℂ := Matrix.of fun x y =>
    if h : x ∈ D ∧ y ∈ D then S ⟨x, h.1⟩ ⟨y, h.2⟩ - K x y else 0 with hB
  have hBH : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun x y => ?_
    simp only [hB, Matrix.of_apply]
    by_cases hxy : x ∈ D ∧ y ∈ D
    · rw [dite_eq_left hxy, dite_eq_left hxy.symm, star_sub, hSH.apply, hKH.apply]
    · rw [dite_eq_right hxy, dite_eq_right fun h => hxy h.symm, star_zero]
  have hrow : ∀ x y, B x y ≠ 0 → torusDist x 0 = ρ := by
    intro x y hxy
    by_contra hne
    refine hxy ?_
    simp only [hB, Matrix.of_apply]
    by_cases h1 : x ∈ D ∧ y ∈ D
    · have h0 : x ∈ tball 0 ρ := hD ▸ h1.1
      have h2 : torusDist x 0 < ρ := lt_of_le_of_ne (Finset.mem_filter.1 h0).2 hne
      rw [dite_eq_left h1, hS, schurOn_row K (x := ⟨x, h1.1⟩)
        (fun z hz => acrossLower_row _ _ _ _ _ h2 (hD ▸ hz)) ⟨y, h1.2⟩, sub_self]
    · rw [dite_eq_right h1]
  obtain ⟨w, h1, h2, h3⟩ := h B hBH fun x y hxy =>
    ⟨hrow x y hxy, hrow y x fun h0 => hxy (by rw [← hBH.apply, h0, star_zero])⟩
  rw [← hD] at h1 h3
  refine ⟨fun x => w x, ?_, ?_⟩
  · rw [Finset.sum_coe_sort D fun x => ‖w x‖ ^ 2, ← h2]
    exact Finset.sum_subset (Finset.subset_univ D) fun x _ hx => by
      rw [h1 x hx, norm_zero, zero_pow two_ne_zero]
  · rw [← Finset.sum_coe_sort D] at h3
    refine (Finset.sum_congr rfl fun x _ => ?_).trans_le h3
    have h4 : ((K + B).mulVec w) x = ∑ y : D, S x y * w y := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ D) fun y _ hy => by rw [h1 y hy, mul_zero],
        ← Finset.sum_coe_sort D]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h5 : (x : Site l) ∈ D ∧ (y : Site l) ∈ D := ⟨x.property, y.property⟩
      rw [Matrix.add_apply, hB, Matrix.of_apply, dite_eq_left h5, add_sub_cancel]
    rw [h4]

/-- A common shift on the square shifts the Schur complement, §4.2 [ext:3.2]. -/
private theorem acrossLower_schur_shift (K : Matrix (Site l) (Site l) ℂ) (D : Finset (Site l))
    (t : ℝ) (x y : D) : schurOn (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0) D x y =
      schurOn K D x y + if x = y then (t : ℂ) else 0 := by
  have hne : ∀ (x : D) (y : (Dᶜ : Finset (Site l))), (x : Site l) ≠ y := fun x y h =>
    Finset.mem_compl.1 y.property (h ▸ x.property)
  have h2 : (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0).submatrix
      (fun x : D => (x : Site l)) (fun y : (Dᶜ : Finset (Site l)) => (y : Site l)) =
        K.submatrix (fun x : D => (x : Site l)) fun y : (Dᶜ : Finset (Site l)) => (y : Site l) := by
    ext x y
    simp [Matrix.diagonal_apply_ne _ (hne x y)]
  have h3 : (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0).submatrix
      (fun x : (Dᶜ : Finset (Site l)) => (x : Site l)) (fun y : D => (y : Site l)) =
        K.submatrix (fun x : (Dᶜ : Finset (Site l)) => (x : Site l)) fun y : D => (y : Site l) := by
    ext x y
    simp [Matrix.diagonal_apply_ne _ (hne y x).symm]
  have h4 : compress (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0) Dᶜ =
      compress K Dᶜ := by
    ext x y
    by_cases h : x = y
    · subst h
      simp [compress, Finset.mem_compl.1 x.property]
    · simp [compress, Subtype.coe_injective.ne h]
  have h1 : compress (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0) D x y =
      compress K D x y + if x = y then (t : ℂ) else 0 := by
    by_cases h : x = y
    · subst h
      simp [compress]
    · simp [compress, h, Subtype.coe_injective.ne h]
  rw [schurOn, h2, h3, h4, Matrix.sub_apply, h1, schurOn, Matrix.sub_apply]
  ring

/-- The scalar on the square is replaced twice: only the second value remains, §4.2 [ext:3.2]. -/
private theorem acrossLower_mean_twice (D : Finset (Site l)) (g z : ℝ) (V : Site l → ℝ) :
    withMean D g (withMean D z V) = withMean D g V := by
  funext x
  by_cases hx : x ∈ D
  · have hc : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hx)
    have h1 : ∑ y ∈ D, withMean D z V y = D.card * (z / Real.sqrt D.card) := by
      have h2 : ∀ y ∈ D, withMean D z V y =
          V y + (z / Real.sqrt D.card - (∑ y ∈ D, V y) / D.card) := fun y hy => by
        simp only [withMean, hy, ite_true, centreOn]
        ring
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
      ring
    have h3 : centreOn D (withMean D z V) x = centreOn D V x := by
      rw [centreOn, h1, mul_div_cancel_left₀ _ hc]
      simp only [withMean, hx, ite_true]
      ring
    simp only [withMean, hx, ite_true] at h3 ⊢
    rw [h3]
  · simp [withMean, hx]

/-- The entries of the Schur complement at the residual field are Borel functions of the energy and
the field. -/
private theorem acrossLower_schur_measurable (sg lam κ : ℝ) (D : Finset (Site l)) (x y : D) :
    Measurable fun p : ℝ × (Site l → ℝ) =>
      schurOn (torusK sg lam κ (sg * p.1) (withMean D 0 p.2)) D x y := by
  have hK : ∀ u v : Site l, Measurable fun p : ℝ × (Site l → ℝ) =>
      torusK sg lam κ (sg * p.1) (withMean D 0 p.2) u v := fun u v => by
    have h1 : Measurable fun p : ℝ × (Site l → ℝ) => withMean D 0 p.2 u := by
      simp only [withMean, centreOn]
      split_ifs <;> fun_prop
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    refine Measurable.const_mul (Measurable.sub (by fun_prop) (Measurable.const_add ?_ _)) _
    split_ifs
    · exact Complex.measurable_ofReal.comp (h1.const_mul lam)
    · exact measurable_const
  simp only [schurOn, Matrix.sub_apply, Matrix.mul_apply]
  refine Measurable.sub (hK _ _) ?_
  exact Finset.measurable_sum _ fun u _ => (Finset.measurable_sum _ fun v _ =>
    (hK _ _).mul (matrix_inv_measurable (fun _ _ => hK _ _) v u)).mul (hK _ _)

/-! ### The scalar and the states -/

/-- The two-sided tail of a standard Gaussian variable. -/
private theorem acrossLower_tail {r : ℝ} (hr : 0 ≤ r) : gaussianReal 0 1 {t : ℝ | r < |t|} ≤
    ENNReal.ofReal (2 * Real.exp (-(r ^ 2 / 2))) := by
  have hm : ∀ t, mgf id (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := fun t => by
    rw [mgf_id_gaussianReal]
    simp
  have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) r hr
    (integrable_exp_mul_gaussianReal r)
  have h2 := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (-r) (neg_nonpos.2 hr)
    (integrable_exp_mul_gaussianReal (-r))
  rw [hm, ← Real.exp_add] at h1 h2
  rw [show -r * r + r ^ 2 / 2 = -(r ^ 2 / 2) by ring] at h1
  rw [show - -r * -r + (-r) ^ 2 / 2 = -(r ^ 2 / 2) by ring] at h2
  have hsub : {t : ℝ | r < |t|} ⊆ {t : ℝ | r ≤ id t} ∪ {t : ℝ | id t ≤ -r} := fun t ht => by
    rcases lt_abs.1 (show r < |t| from ht) with h | h
    · exact Or.inl h.le
    · exact Or.inr (by rw [Set.mem_ofPred_eq, id]; linarith)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (by linarith)))

/-- The states count with their mass on `D` and a weight at most one: the mean is at most the number
of sites of `D` times the density per site, (2.4) [eq:intensity]. -/
private theorem acrossLower_mass (hl : 0 < l) {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {sg : ℝ} (hsg : IsEdgeSign sg) (D : Finset (Site l))
    {G : ℝ → (Site l → ℝ) → ℝ≥0∞} (hG : ∀ E V, G E V ≤ 1) :
    ∫⁻ V, torusSum M J (fun e ψ => G e V * ENNReal.ofReal (profMass (fun _ => 1) D ψ))
        (fun x => sg * V x) ∂noiseLaw l ≤
      D.card * (Space.torus l hl).total M J fun _ => 1 := by
  set F : Site l → (Site l → ℝ) → ℝ≥0∞ := fun x => torusSum M J fun _ ψ => ‖ψ x‖ₑ ^ 2 * 1 with hF
  have hs := noiseLaw_sign (l := l) hsg
  have hFm : ∀ x, AEMeasurable (F x) (noiseLaw l) := fun x =>
    aemeasurable_torusSum hM hJ (by fun_prop) fun e ψ c hc => by
      have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
      rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]
  have hFs : ∀ x, AEMeasurable (fun V => F x fun y => sg * V y) (noiseLaw l) := fun x =>
    (hFm x).comp_quasiMeasurePreserving hs.quasiMeasurePreserving
  have hsite : ∀ x, ∫⁻ V, F x (fun y => sg * V y) ∂noiseLaw l =
      (Space.torus l hl).total M J fun _ => 1 := by
    intro x
    have h1 := lintegral_map' (μ := noiseLaw l) (f := F x) (g := fun V y => sg * V y)
      (by rw [hs.map_eq]; exact hFm x) hs.measurable.aemeasurable
    rw [hs.map_eq] at h1
    rw [← h1]
    simp only [Space.total, Space.intensity]
    exact lintegral_torusSum_site hM hJ (g := fun _ _ => 1) measurable_const
      (fun _ _ _ _ => Eq.refl (1 : ℝ≥0∞)) (fun _ _ _ => Eq.refl (1 : ℝ≥0∞)) x
  have hle : ∀ V : Site l → ℝ,
      torusSum M J (fun e ψ => G e V * ENNReal.ofReal (profMass (fun _ => 1) D ψ))
        (fun x => sg * V x) ≤ ∑ x ∈ D, F x fun y => sg * V y := by
    intro V
    simp only [hF, torusSum]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ h => ?_
    have h1 : ENNReal.ofReal (profMass (fun _ => 1) D ψ) = ∑ x ∈ D, ‖ψ x‖ₑ ^ 2 * 1 := by
      rw [profMass, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [one_mul, mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine (mul_le_of_le_one_left zero_le (hG e V)).trans (h1.trans_le ?_)
    exact Finset.sum_le_sum fun x _ =>
      le_iSup₂ (f := fun (φ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M (fun y => sg * V y) e φ) =>
        ‖φ x‖ₑ ^ 2 * 1) ψ h
  refine (lintegral_mono hle).trans (le_of_eq ?_)
  rw [lintegral_finsetSum' _ fun x _ => hFs x, Finset.sum_congr rfl fun x _ => hsite x,
    Finset.sum_const, nsmul_eq_mul]

end Square

/-! ### One root and the density -/


/-- The contribution of one root to the density, §68.3 [ss:lower:3]: the averaging rule
(5.1) [pt:schur] with the whole scalar square as both sets. The scalar has standard deviation
`1/(lam (2ρ + 1))` in the pencil, values beyond `r` standard deviations are discarded, and a root
within one standard deviation remains. -/
theorem near_root_density {sg lam ε p r : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hr : 0 ≤ r)
    {ρ l : ℕ} (hl : 0 < l) (hρ : 2 * ρ + 2 ≤ l) (hε0 : 0 ≤ ε)
    (hε : ε * (lam * (2 * ρ + 1)) ≤ 1) {I : Set ℝ}
    (hI : MeasurableSet I)
    (h : haveI : NeZero l := ⟨hl.ne'⟩
      ∀ v ∈ I, ENNReal.ofReal p ≤ noiseLaw l {V | NearRoot sg lam v ε ρ V}) :
    ENNReal.ofReal (lam / (2 * ρ + 1) * (gaussianPDFReal 0 1 (r + 1) *
        (p - 2 * Real.exp (-(r ^ 2 / 2))))) * volume I ≤
      (Space.torus l hl).total (invDisorder lam) (branchSet sg lam I) fun _ => 1 := by
  classical
  have : NeZero l := ⟨hl.ne'⟩
  have hprob : IsProbabilityMeasure (noiseLaw l) := by
    unfold noiseLaw
    infer_instance
  set M := invDisorder lam with hMdef
  have hM : 0 < M := by
    rw [hMdef, invDisorder]
    positivity
  set D := tball (0 : Site l) ρ with hDdef
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * ρ + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  rw [← hN] at hε ⊢
  have hcard : D.card = (2 * ρ + 1) ^ 2 := tball_card _ (by omega)
  have hcardN : (D.card : ℝ) = N ^ 2 := by rw [hcard, hN]; push_cast; ring
  have hsqrt : Real.sqrt D.card = N := by rw [hcardN, Real.sqrt_sq hN0.le]
  have hD : D.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  have hprof : profNorm D (fun _ => 1) = N := by
    rw [profNorm, ← hsqrt]
    simp
  have hθ : M * lam / N = 1 / (lam * N) := by
    rw [hMdef, invDisorder]
    field_simp
  have hθ0 : 0 < 1 / (lam * N) := by positivity
  set J := branchSet sg lam I with hJdef
  have hJ : MeasurableSet J := (measurableSet_branchSet_iff hsg hlam I).2 hI
  -- the event that the residual matrix has a root within `r + 1` standard deviations
  set c := 1 / (lam * N) * (r + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  set A : Set (ℝ × (Site l → ℝ)) := {p | ∃ w : D → ℂ, ∑ x, ‖w x‖ ^ 2 = 1 ∧
    ∑ x, ‖∑ y, schurOn (torusK sg lam M (sg * p.1) (withMean D 0 p.2)) D x y * w y‖ ^ 2 ≤
      c ^ 2} with hA
  have hAm : MeasurableSet A :=
    (Measurable.of_eval fun x => Measurable.of_eval fun y =>
      acrossLower_schur_measurable sg lam M D x y :
        Measurable fun (p : ℝ × (Site l → ℝ)) (x y : D) =>
          schurOn (torusK sg lam M (sg * p.1) (withMean D 0 p.2)) D x y)
      (acrossLower_small_isClosed (n := D) c).measurableSet
  have hinv : ∀ E z V, (E, withMean D z V) ∈ A ↔ (E, V) ∈ A := fun E z V => by
    simp only [hA, Set.mem_ofPred_eq, acrossLower_mean_twice]
  set G : ℝ → (Site l → ℝ) → ℝ≥0∞ := fun E V => A.indicator 1 (E, V) with hG
  have hAE : ∀ E, MeasurableSet {V | (E, V) ∈ A} := fun E => hAm.preimage measurable_prodMk_left
  have hGint : ∀ E, ∫⁻ V, G E V ∂noiseLaw l = noiseLaw l {V | (E, V) ∈ A} := fun E =>
    lintegral_indicator_one (hAE E)
  -- its probability
  have hP : ∀ E ∈ J, ENNReal.ofReal (p - 2 * Real.exp (-(r ^ 2 / 2))) ≤
      ∫⁻ V, G E V ∂noiseLaw l := by
    rintro _ ⟨v, hv, rfl⟩
    set E := branchEnergy sg lam v with hE
    have hsE : sg * E = shiftedEdge lam - lam ^ 2 * v := by
      have hs2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
      rw [hE, branchEnergy, ← mul_assoc, hs2, one_mul]
    set R : Set (Site l → ℝ) := {V | NearRoot sg lam v ε ρ V} with hR
    have hRm : MeasurableSet R := (nearRoot_isClosed sg lam v ε ρ).measurableSet
    have hTm : MeasurableSet {t : ℝ | r < |t|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hpt : ∀ (V : Site l → ℝ) (g : ℝ), R.indicator (1 : (Site l → ℝ) → ℝ≥0∞) (withMean D g V) ≤
        G E V + {t : ℝ | r < |t|}.indicator 1 g := by
      intro V g
      by_cases hV : withMean D g V ∈ R
      · by_cases hg : r < |g|
        · have hg' : g ∈ {t : ℝ | r < |t|} := hg
          rw [Set.indicator_of_mem hV, Set.indicator_of_mem hg', Pi.one_apply, Pi.one_apply]
          exact le_add_self
        · have hmem : (E, V) ∈ A := by
            obtain ⟨w, hw, hw'⟩ := acrossLower_schur_small
              (show NearRoot sg lam v ε ρ _ from hV) hDdef
            refine ⟨w, hw, ?_⟩
            set t : ℝ := -(M * lam / Real.sqrt D.card * g) with ht
            have h1 : ∀ x : D, ∑ y, schurOn (scaledK sg lam v (withMean D g V)) D x y * w y =
                (∑ y, schurOn (torusK sg lam M (sg * E) (withMean D 0 V)) D x y * w y) +
                  t * w x := by
              intro x
              rw [hsE, scaledK, ← hMdef, torusK_withMean, ← ht]
              simp only [acrossLower_schur_shift, add_mul, Finset.sum_add_distrib, ite_mul,
                zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            simp only [h1] at hw'
            refine (acrossLower_small_shift hε0 hw hw').trans
              (pow_le_pow_left₀ (by positivity) ?_ 2)
            have h2 : |t| ≤ 1 / (lam * N) * r := by
              rw [ht, hsqrt, hθ, abs_neg, abs_mul, abs_of_pos hθ0]
              exact mul_le_mul_of_nonneg_left (not_lt.1 hg) hθ0.le
            have h3 : ε ≤ 1 / (lam * N) := (le_div_iff₀ (by positivity)).2 hε
            rw [hc, mul_add, mul_one]
            linarith
          rw [Set.indicator_of_mem hV, hG]
          simp only [Set.indicator_of_mem hmem, Pi.one_apply]
          exact le_self_add
      · rw [Set.indicator_of_notMem hV]
        exact zero_le
    have h1 : ENNReal.ofReal p ≤ (∫⁻ V, G E V ∂noiseLaw l) +
        ENNReal.ofReal (2 * Real.exp (-(r ^ 2 / 2))) := by
      calc ENNReal.ofReal p ≤ noiseLaw l R := h v hv
        _ = ∫⁻ V, R.indicator 1 V ∂noiseLaw l := (lintegral_indicator_one hRm).symm
        _ = ∫⁻ V, ∫⁻ g, R.indicator 1 (withMean D g V) ∂gaussianReal 0 1 ∂noiseLaw l :=
            noise_split_mean D (measurable_one.indicator hRm)
        _ ≤ ∫⁻ V, (G E V + gaussianReal 0 1 {t : ℝ | r < |t|}) ∂noiseLaw l := by
            refine lintegral_mono fun V => (lintegral_mono (hpt V)).trans (le_of_eq ?_)
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator_one hTm]
        _ = (∫⁻ V, G E V ∂noiseLaw l) + gaussianReal 0 1 {t : ℝ | r < |t|} := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ _ := by gcongr; exact acrossLower_tail hr
    rw [ENNReal.ofReal_sub _ (by positivity)]
    exact tsub_le_iff_right.2 h1
  -- the averaging rule
  have key := window_root_ge hsg hlam hM hD (a := fun _ => 1) (fun _ _ => one_pos) hJ
    (G := G) (measurable_one.indicator hAm)
    (fun E z V => by
      rw [withProf_one]
      simp only [hG, Set.indicator_apply, hinv, Pi.one_apply])
    (r := fun _ => r + 1) measurable_const fun E _ => ae_of_all _ fun V hV => by
      obtain ⟨w, hw, hw'⟩ : (E, V) ∈ A := Set.mem_of_indicator_ne_zero hV
      rw [hprof, hθ, ← hc]
      have hS : schurW (torusK sg lam M (sg * E) (withProf D (fun _ => 1) 0 V)) D (fun _ => 1) =
          schurOn (torusK sg lam M (sg * E) (withMean D 0 V)) D := by
        rw [withProf_one]
        ext x y
        simp [schurW]
      refine acrossLower_small_eigenvalue (schurW_isHermitian (torusK_isHermitian sg lam M (sg * E)
        (withProf D (fun _ => 1) 0 V)) D fun _ => 1) hc0 hw ?_
      rw [hS]
      exact hw'
  have hup := key.trans (acrossLower_mass hl hM hJ hsg D (G := G) fun E V =>
    Set.indicator_le_self' (fun _ _ => zero_le) (E, V))
  rw [hprof] at hup
  -- division by the number of sites
  have hD0 : (D.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hD.card_pos.ne'
  refine (ENNReal.mul_le_mul_iff_right hD0 (ENNReal.natCast_ne_top _)).1 (le_trans ?_ hup)
  have hφ := gaussianPDFReal_nonneg 0 1 (r + 1)
  have hlow : ENNReal.ofReal (gaussianPDFReal 0 1 (r + 1) *
      (p - 2 * Real.exp (-(r ^ 2 / 2)))) * (ENNReal.ofReal (lam ^ 2) * volume I) ≤
        ∫⁻ E in J, gaussianPDF 0 1 (r + 1) * ∫⁻ V, G E V ∂noiseLaw l := by
    rw [← volume_branchSet hsg hlam I, ← setLIntegral_const]
    refine setLIntegral_mono' hJ fun E hE => ?_
    rw [ENNReal.ofReal_mul hφ, gaussianPDF]
    gcongr
    exact hP E hE
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hlow _)
  rw [← ENNReal.ofReal_natCast, hcardN, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc (ENNReal.ofReal (N / lam * _)), ← ENNReal.ofReal_mul' (sq_nonneg lam)]
  congr 2
  field_simp

/-- The exponents of (68.6) [disp:lower:5]: `-.75` from the square, `-1/2` from the density at
`√T + 1`, `-.05` from the probability, against `-1.5`. -/
theorem root_density_scales {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 10) : ∃ us₀ : ℝ, ∀ us lam : ℝ,
    us₀ ≤ us → 0 < lam → lam ≤ 1 / 20 → 0 ≤ c * us ∧
      Real.exp (-(0.85 * (c * (us - 1)))) * (lam * (2 * (rootRad lam c us : ℝ) + 1)) ≤ 1 ∧
      2 * (rootRad lam c us : ℝ) + 2 ≤ 3 * Real.exp (6 * (c * (us + 1))) / lam ∧
      lam ^ 2 * Real.exp (-1.5 * (c * us)) ≤ lam / (2 * (rootRad lam c us : ℝ) + 1) *
        (gaussianPDFReal 0 1 (√(c * us) + 1) * (Real.exp (-(0.05 * (c * (us + 1)))) -
          2 * Real.exp (-(√(c * us) ^ 2 / 2)))) := by
  refine ⟨100 / c, fun us lam hus hlam hlam' => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = c * us := ⟨_, rfl⟩
  have hT100 : 100 ≤ T := by rwa [hT, ← div_le_iff₀' hc]
  have e1 : c * (us - 1) = T - c := by rw [hT]; ring
  have e2 : c * (us + 1) = T + c := by rw [hT]; ring
  rw [e1, e2, ← hT]
  -- the side of the square
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (0.75 * T) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_exp (by linarith)
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (rootRad lam c us : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have hnA : lam * (2 * n) ≤ A := by
    have h1 : n ≤ A / (2 * lam) := by
      rw [hn, rootRad, ← hT, ← hA]
      exact Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  rw [← hn]
  have hside : lam * (2 * n + 1) ≤ 1.05 * A := by linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · -- the root window
    have h1 : 1.05 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-(0.85 * (T - c))) * (lam * (2 * n + 1))
        ≤ Real.exp (-(0.85 * (T - c))) * (Real.exp 1 * A) := by 
          exact mul_le_mul_of_nonneg_left
            (hside.trans (mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hA1)))
            (Real.exp_pos _).le
      _ = Real.exp (-(0.85 * (T - c)) + (1 + 0.75 * T)) := by
          rw [hA, ← Real.exp_add, ← Real.exp_add]
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  · -- the side of the torus
    rw [le_div_iff₀ hlam]
    have h1 : A ≤ Real.exp (6 * (T + c)) := by
      rw [hA]
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  · -- the density
    obtain ⟨s, hs⟩ : ∃ s, s = √T := ⟨_, rfl⟩
    have hs2 : s ^ 2 = T := by rw [hs]; exact Real.sq_sqrt (by linarith)
    have hs10 : 10 ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hs3 : 10 * s ≤ T := by rw [← hs2]; nlinarith
    rw [← hs, hs2]
    have hpdf : 1 / 3 * Real.exp (-(T / 2 + s + 1 / 2)) ≤ gaussianPDFReal 0 1 (s + 1) := by
      have h1 : √(2 * Real.pi) ≤ 3 :=
        Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      have h2 : 1 / 3 ≤ (√(2 * Real.pi))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) h1
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have e3 : -(s + 1) ^ 2 / 2 = -(T / 2 + s + 1 / 2) := by rw [← hs2]; ring
      rw [e3]
      gcongr
    have hbr : 1 / 2 * Real.exp (-(0.05 * (T + c))) ≤
        Real.exp (-(0.05 * (T + c))) - 2 * Real.exp (-(T / 2)) := by
      have h1 : 4 * Real.exp (-(T / 2)) ≤ Real.exp (-(0.05 * (T + c))) := by
        calc 4 * Real.exp (-(T / 2)) ≤ Real.exp 3 * Real.exp (-(T / 2)) := by
              gcongr
              linarith [Real.add_one_le_exp (3 : ℝ)]
          _ = Real.exp (3 + -(T / 2)) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      linarith
    have hfac : lam ^ 2 / (1.05 * A) ≤ lam / (2 * n + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexp : 7 * Real.exp (-1.5 * T) * A ≤
        Real.exp (-(T / 2 + s + 1 / 2)) * Real.exp (-(0.05 * (T + c))) := by
      calc 7 * Real.exp (-1.5 * T) * A ≤ Real.exp 6 * Real.exp (-1.5 * T) * A := by
            gcongr
            linarith [Real.add_one_le_exp (6 : ℝ)]
        _ = Real.exp (6 + -1.5 * T + 0.75 * T) := by rw [hA, Real.exp_add, Real.exp_add]
        _ ≤ Real.exp (-(T / 2 + s + 1 / 2) + -(0.05 * (T + c))) :=
            Real.exp_le_exp.2 (by linarith)
        _ = _ := Real.exp_add _ _
    calc lam ^ 2 * Real.exp (-1.5 * T)
        ≤ lam ^ 2 / (1.05 * A) * (1 / 3 * Real.exp (-(T / 2 + s + 1 / 2)) *
            (1 / 2 * Real.exp (-(0.05 * (T + c))))) := by
          have e4 : lam ^ 2 / (1.05 * A) * (1 / 3 * Real.exp (-(T / 2 + s + 1 / 2)) *
              (1 / 2 * Real.exp (-(0.05 * (T + c))))) = lam ^ 2 *
                (Real.exp (-(T / 2 + s + 1 / 2)) * Real.exp (-(0.05 * (T + c))) / (6.3 * A)) := by
            field_simp
            ring
          rw [e4]
          gcongr
          rw [le_div_iff₀ (by positivity)]
          have : 0 ≤ Real.exp (-1.5 * T) * A := by positivity
          linarith
      _ ≤ _ := by
          have h1 := gaussianPDFReal_nonneg 0 1 (s + 1)
          gcongr

/-- **(68.6) [disp:lower:5]** on tori and on the plane, for every constant `c` at which the rows of
the physical test square hold. -/
theorem lowerDensity {c us₀ d₁ : ℝ} (hc : 0 < c) (hc' : c < 1 / 10) (hd₁ : 0 < d₁)
    (h : ∀ us lam v : ℝ, us₀ ≤ us → 0 < lam → lam ^ 2 ≤ d₁ →
      lam ^ 2 * (us - edgeShift lam) ≤ d₁ → |v - us| ≤ 1 →
        ∃ (l : ℕ) (_ : NeZero l), HostRow c lam v l) :
    ∃ lam₀ u₀ : ℝ, 0 < lam₀ ∧ LowerDensityAt c lam₀ u₀ d₁ := by
  obtain ⟨u1, h1⟩ := near_root_prob hc hc'
  obtain ⟨u2, h2⟩ := root_density_scales hc hc'
  refine ⟨min (1 / 20) √d₁, max us₀ (max u1 u2), lt_min (by norm_num) (Real.sqrt_pos.2 hd₁), ?_⟩
  intro lam hlam hlam' sg hsg u hu hd I hI hIm
  have hl1 : lam ≤ 1 / 20 := hlam'.trans (min_le_left _ _)
  have hl2 : lam ^ 2 ≤ d₁ := by
    calc lam ^ 2 ≤ √d₁ ^ 2 := by gcongr; exact hlam'.trans (min_le_right _ _)
      _ = d₁ := Real.sq_sqrt hd₁.le
  have hu0 : us₀ ≤ u := (le_max_left _ _).trans hu
  have hu1 : u1 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu2 : u2 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  obtain ⟨hT, s1, s2, s3⟩ := h2 u lam hu2 hlam hl1
  -- the bound on every torus
  have key : ∀ (l : ℕ) (hl : 0 < l), 3 * Real.exp (6 * (c * (u + 1))) / lam ≤ l →
      ∀ I ⊆ Set.Icc (u - 1) (u + 1), MeasurableSet I →
        ENNReal.ofReal (lam ^ 2 * Real.exp (-1.5 * (c * u))) * volume I ≤
          (Space.torus l hl).total (invDisorder lam) (branchSet sg lam I) fun _ => 1 := by
    intro l hl hs I hI hIm
    have hρ : 2 * rootRad lam c u + 2 ≤ l := by exact_mod_cast s2.trans hs
    refine le_trans ?_ (near_root_density (p := Real.exp (-(0.05 * (c * (u + 1))))) hsg hlam
      (Real.sqrt_nonneg (c * u)) hl hρ (Real.exp_pos _).le s1 hIm ?_)
    · gcongr
    · intro v hv
      have : NeZero l := ⟨hl.ne'⟩
      have hv' := hI hv
      have hvu : |v - u| ≤ 1 := abs_le.2 ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
      obtain ⟨l', _, hrow⟩ := h u lam v hu0 hlam hl2 hd hvu
      refine le_trans ?_ ((h1 u lam v hu1 hlam hl1 hvu l' hrow sg hsg l hρ).trans
        (measure_mono fun V hV => ?_))
      · gcongr
        exact hv'.2
      · refine NearRoot.mono hV (Real.exp_pos _).le ?_
        gcongr
        exact hv'.1
  intro X hX
  cases X with
  | torus l hl => exact key l hl hX I hI hIm
  | plane =>
    set G := branchSet sg lam (Set.Ioo (u - 1) (u + 1)) with hG
    have hGo : IsOpen G := by
      have : G = (fun E => invDisorder lam * (shiftedEdge lam - sg * E)) ⁻¹'
          Set.Ioo (u - 1) (u + 1) := by
        ext E; rw [hG, mem_branchSet_iff hsg hlam]; rfl
      rw [this]
      exact isOpen_Ioo.preimage (by fun_prop)
    have hv : volume (I ∩ Set.Ioo (u - 1) (u + 1)) = volume I := by
      refine measure_congr ?_
      filter_upwards [(Ioo_ae_eq_Icc (μ := volume) (a := u - 1) (b := u + 1)).mem_iff] with x hx
      exact ⟨fun h => h.1, fun h => ⟨h, hx.2 (hI h)⟩⟩
    have hc1 : ∀ A : Set ℝ, ∫⁻ _ in branchSet sg lam A, ENNReal.ofReal (Real.exp (-1.5 * (c * u))) =
        ENNReal.ofReal (lam ^ 2 * Real.exp (-1.5 * (c * u))) * volume A := by
      intro A
      rw [setLIntegral_const, volume_branchSet hsg hlam, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]
    have h3 := total_ge_of_tori (M := invDisorder lam) (by unfold invDisorder; positivity) hGo
      (w := fun _ => ENNReal.ofReal (Real.exp (-1.5 * (c * u)))) measurable_const
      ⌈3 * Real.exp (6 * (c * (u + 1))) / lam⌉₊ (fun l hl hl' J hJ hJm => ?_)
      (J := branchSet sg lam (I ∩ Set.Ioo (u - 1) (u + 1)))
      (Set.image_mono Set.inter_subset_right)
      ((measurableSet_branchSet_iff hsg hlam _).2 (hIm.inter measurableSet_Ioo))
    · rw [hc1, hv] at h3
      refine h3.trans ?_
      refine lintegral_mono fun ω => lintegral_mono_set ?_
      exact Set.image_mono Set.inter_subset_left
    · have e : branchSet sg lam (branchEnergy sg lam ⁻¹' J) = J := branchSet_preimage hsg hlam J
      have hsub : branchEnergy sg lam ⁻¹' J ⊆ Set.Icc (u - 1) (u + 1) := by
        intro x hx
        have hx' := hJ hx
        rw [hG, mem_branchSet_iff hsg hlam] at hx'
        have : invDisorder lam * (shiftedEdge lam - sg * branchEnergy sg lam x) = x := by
          have hs2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
          have : sg * branchEnergy sg lam x = shiftedEdge lam - lam ^ 2 * x := by
            rw [branchEnergy, ← mul_assoc, hs2, one_mul]
          rw [this, invDisorder]
          field_simp
          ring
        rw [this] at hx'
        exact Set.Ioo_subset_Icc_self hx'
      have := key l hl (Nat.ceil_le.1 hl') _ hsub
        ((measurableSet_branchSet_iff hsg hlam _).1 (by rw [e]; exact hJm))
      rw [e] at this
      refine le_trans (le_of_eq ?_) this
      rw [← hc1, e]

end AndersonEdge
