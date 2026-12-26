module

public import AndersonEdge.Lift.Point

/-!
# The absolute row mass of the residual

§23.3 [sub:warm-lift-3]: (23.11) [eq:G50] for signed blocks, for the marked diagonal and for the
changes `V, V'`, and the total mass used by (24.1) [eq:G59].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

/-- The squares of the absolute values of the entries of a Hermitian matrix of operator norm at most
`t` have sum at most `rank · t²`. -/
private lemma rowMass_sq_entries {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {t : ℝ}
    (hn : ∀ v : n → ℂ, ∑ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖v a‖ ^ 2) :
    ∑ x, ∑ y, ‖A x y‖ ^ 2 ≤ A.rank * t ^ 2 := by
  classical
  have htr : ((∑ x, ∑ y, ‖A x y‖ ^ 2 : ℝ) : ℂ) = (A * A).trace := by
    unfold Matrix.trace
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hA.apply y x]
    exact (Complex.mul_conj' _).symm
  have hsq : (A * A).trace = ∑ i, (hA.eigenvalues i : ℂ) ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hsum : ∑ x, ∑ y, ‖A x y‖ ^ 2 = ∑ i, hA.eigenvalues i ^ 2 := by
    exact_mod_cast htr.trans hsq
  have hev : ∀ i, hA.eigenvalues i ^ 2 ≤ t ^ 2 := by
    intro i
    have h1 := hn (hA.eigenvectorBasis i).ofLp
    rw [hA.mulVec_eigenvectorBasis i] at h1
    have h2 : ∑ a, ‖(hA.eigenvectorBasis i).ofLp a‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h3 : ∑ a, ‖(hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp) a‖ ^ 2 =
        hA.eigenvalues i ^ 2 := by
      simp_rw [Pi.smul_apply, norm_smul, mul_pow]
      rw [← Finset.mul_sum, h2, mul_one, Real.norm_eq_abs, sq_abs]
    rwa [h3, h2, mul_one] at h1
  rw [hsum, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc ∑ i, hA.eigenvalues i ^ 2
      = ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), hA.eigenvalues i ^ 2 := by
        rw [Finset.sum_filter_of_ne]
        intro i _ h h0
        exact h (by rw [h0, zero_pow two_ne_zero])
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), t ^ 2 :=
        Finset.sum_le_sum fun i _ => hev i
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- At most `2R + 1` points of a cycle are within distance `R` of a given point. -/
private lemma rowMass_card_cycle {l : ℕ} [NeZero l] (a : ZMod l) (R : ℕ) :
    (Finset.univ.filter fun b => cyclicDist a b ≤ R).card ≤ 2 * R + 1 := by
  have hsub : (Finset.univ.filter fun b => cyclicDist a b ≤ R) ⊆
      (Finset.Icc (-(R : ℤ)) R).image fun n : ℤ => a + (n : ZMod l) := by
    intro b hb
    have h : cyclicDist a b ≤ R := (Finset.mem_filter.1 hb).2
    unfold cyclicDist at h
    refine Finset.mem_image.2 ?_
    rcases min_le_iff.1 h with h | h
    · refine ⟨-((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

/-- A torus ball of radius `R` has at most `(2R + 1)²` sites. -/
private lemma rowMass_card_ball {l : ℕ} [NeZero l] (x : Site l) (R : ℕ) :
    (Finset.univ.filter fun z => torusDist x z ≤ R).card ≤ (2 * R + 1) ^ 2 := by
  have hsub : (Finset.univ.filter fun z => torusDist x z ≤ R) ⊆
      (Finset.univ.filter fun b => cyclicDist x.1 b ≤ R) ×ˢ
        (Finset.univ.filter fun b => cyclicDist x.2 b ≤ R) := by
    intro z hz
    have h : max (cyclicDist x.1 z.1) (cyclicDist x.2 z.2) ≤ R := (Finset.mem_filter.1 hz).2
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_left _ _).trans h⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_right _ _).trans h⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul (rowMass_card_cycle _ _) (rowMass_card_cycle _ _)

/-- A lattice square of side `m` has at most `m²` sites. -/
private lemma rowMass_card_box {l : ℕ} (x : Site l) (m : ℕ) : (latBox x m m).card ≤ m * m := by
  unfold latBox
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]

/-- A cell of a layer of signed blocks has at most `(3K/h)²` sites. -/
private lemma rowMass_card_cell {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hh : 0 < h) (h1 : h ≤ 1) (hD : SignedLayers h K cg D)
    (j : Fin nl) (I : Fin (cg j).k₁ × Fin (cg j).k₂) :
    ((Finset.univ.filter fun z => (cg j).cell z = I).card : ℝ) ≤ (3 * K / h) ^ 2 := by
  have hK := hD.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKh : 1 ≤ K / h := (one_le_div hh).2 (h1.trans hK)
  rcases (Finset.univ.filter fun z => (cg j).cell z = I).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  have hsub : (Finset.univ.filter fun z => (cg j).cell z = I) ⊆
      Finset.univ.filter fun z => torusDist y z ≤ ⌊K / h⌋₊ := by
    intro z hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
    rw [le_div_iff₀ hh, mul_comm]
    exact hD.range j y z ((Finset.mem_filter.1 hy).2.trans (Finset.mem_filter.1 hz).2.symm)
  have hcard := (Finset.card_le_card hsub).trans (rowMass_card_ball y ⌊K / h⌋₊)
  have hfl : (⌊K / h⌋₊ : ℝ) ≤ K / h := Nat.floor_le (div_nonneg hK0 hh.le)
  calc ((Finset.univ.filter fun z => (cg j).cell z = I).card : ℝ)
      ≤ (((2 * ⌊K / h⌋₊ + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (3 * (K / h)) ^ 2 := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = (3 * K / h) ^ 2 := by ring

/-- The rows in a set of at most `m²` sites of one block have total absolute value at most
`3K³hm`. -/
private lemma rowMass_block {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hh : 0 < h) (h1 : h ≤ 1) (hD : SignedLayers h K cg D)
    (j : Fin nl) (I : Fin (cg j).k₁ × Fin (cg j).k₂) {B : Finset (Site l)} {m : ℕ}
    (hB : B.card ≤ m * m) :
    ∑ y ∈ B with (cg j).cell y = I, ∑ z, ‖D j y z‖ ≤ 3 * K ^ 3 * (h * m) := by
  have hK := hD.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter fun z => (cg j).cell z = I := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = B.filter fun y => (cg j).cell y = I := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℂ,
      A = Matrix.of fun x y => if (cg j).cell x = I then D j x y else 0 := ⟨_, rfl⟩
  -- the block is one of the subfamilies of `layers_sub`
  have hsub := layers_sub hD
    (Function.update (fun j' => (∅ : Finset (Fin (cg j').k₁ × Fin (cg j').k₂))) j {I})
  have e : (Matrix.of fun x y => if (cg j).cell x ∈
      Function.update (fun j' => (∅ : Finset (Fin (cg j').k₁ × Fin (cg j').k₂))) j {I} j then
        D j x y else 0) = A := by
    rw [hA]
    simp only [Function.update_self, Finset.mem_singleton]
  have hherm : A.IsHermitian := e ▸ (hsub.real j).1
  have hnorm : OpNormLe A (K * h ^ 2) := e ▸ hsub.norm j
  have hrank : (A.rank : ℝ) ≤ K := hA ▸ hD.rank j I
  have hHS : ∑ x, ∑ y, ‖A x y‖ ^ 2 ≤ (K ^ 2 * h ^ 2) ^ 2 := by
    refine (rowMass_sq_entries hherm hnorm).trans
      ((mul_le_mul_of_nonneg_right hrank (sq_nonneg _)).trans ?_)
    calc K * (K * h ^ 2) ^ 2 = K ^ 3 * h ^ 4 := by ring
      _ ≤ K ^ 4 * h ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) (by positivity)
      _ = (K ^ 2 * h ^ 2) ^ 2 := by ring
  have hsupp : ∑ y ∈ T, ∑ z, ‖D j y z‖ = ∑ p ∈ T ×ˢ S, ‖D j p.1 p.2‖ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun y hy => ?_
    refine (Finset.sum_subset (Finset.subset_univ S) fun z _ hz => ?_).symm
    rw [hT] at hy
    rw [hD.block j y z fun hc => hz ?_, norm_zero]
    rw [hS]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.symm.trans (Finset.mem_filter.1 hy).2⟩
  have hsq : ∑ p ∈ T ×ˢ S, ‖D j p.1 p.2‖ ^ 2 ≤ (K ^ 2 * h ^ 2) ^ 2 := by
    refine le_trans ?_ hHS
    rw [Finset.sum_product]
    refine le_trans (Finset.sum_le_sum fun y hy => ?_)
      (Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hT] at hy
    have hAy : ∀ z, A y z = D j y z := fun z => by
      rw [hA, Matrix.of_apply, ite_eq_left (Finset.mem_filter.1 hy).2]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => by rw [hAy]))
      (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
  have hcard : (((T ×ˢ S).card : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 * (3 * K / h) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul]
    refine mul_le_mul ?_ (hS ▸ rowMass_card_cell hh h1 hD j I) (Nat.cast_nonneg _)
      (sq_nonneg _)
    rw [pow_two]
    exact_mod_cast (hT ▸ Finset.card_filter_le _ _ : T.card ≤ B.card).trans hB
  rw [← hT, hsupp]
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    two_ne_zero).1 ?_
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  refine (mul_le_mul hcard hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- (23.11) [eq:G50] for the signed blocks: the absolute entries on the rows of a square of scaled
side `hm ≤ 1` have total at most `CK⁵hm`; by symmetry also on the columns. The bound holds for
every subfamily of blocks by `layers_sub`. -/
theorem layers_rowMass : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h K : ℝ) (nl : ℕ)
    (cg : Fin nl → CellGrid l) (D : Fin nl → Matrix (Site l) (Site l) ℂ), 0 < h → h ≤ 1 →
    SignedLayers h K cg D → ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ y ∈ latBox x m m, ∑ z, ‖(∑ j, D j) y z‖ ≤ C * K ^ 5 * (h * m) := by
  refine ⟨3, by norm_num, fun l _ h K nl cg D hh h1 hD x m hm hml hhm => ?_⟩
  have hK := hD.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have layer : ∀ j, ∑ y ∈ latBox x m m, ∑ z, ‖D j y z‖ ≤ K * (3 * K ^ 3 * (h * m)) := by
    intro j
    rw [← Finset.sum_fiberwise_of_maps_to (g := (cg j).cell)
      (t := (latBox x m m).image (cg j).cell) fun y hy => Finset.mem_image_of_mem _ hy]
    refine (Finset.sum_le_sum fun I _ =>
      rowMass_block hh h1 hD j I (rowMass_card_box x m)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hD.meet j x m hm hml hhm) (by positivity)
  calc ∑ y ∈ latBox x m m, ∑ z, ‖(∑ j, D j) y z‖
      ≤ ∑ y ∈ latBox x m m, ∑ z, ∑ j, ‖D j y z‖ := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        rw [Matrix.sum_apply]
        exact norm_sum_le _ _
    _ = ∑ j, ∑ y ∈ latBox x m m, ∑ z, ‖D j y z‖ := by
        rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ ≤ ∑ _j : Fin nl, K * (3 * K ^ 3 * (h * m)) := Finset.sum_le_sum fun j _ => layer j
    _ = nl * (K * (3 * K ^ 3 * (h * m))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ K * (K * (3 * K ^ 3 * (h * m))) := mul_le_mul_of_nonneg_right hD.layers (by positivity)
    _ = 3 * K ^ 5 * (h * m) := by ring

/-- (23.11) [eq:G50] for the marked diagonal, from (23.1) [eq:localdiag] and Cauchy–Schwarz. -/
theorem localDiag_rowMass {l : ℕ} [NeZero l] {h Cq : ℝ} {q : Site l → ℝ} (hh : 0 < h)
    (hC : 0 ≤ Cq) (hq : LocalDiag h Cq q) (x : Site l) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ l)
    (h3 : h * m ≤ 1) : ∑ y ∈ latBox x m m, |q y| ≤ Real.sqrt Cq * (h * m) := by
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    two_ne_zero).1 ?_
  calc (∑ y ∈ latBox x m m, |q y|) ^ 2
      ≤ (latBox x m m).card * ∑ y ∈ latBox x m m, |q y| ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (m * m : ℕ) * (Cq * h ^ 2) := by
        simp_rw [sq_abs]
        exact mul_le_mul (by exact_mod_cast rowMass_card_box x m) (hq x m h1 h2 h3)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = (Real.sqrt Cq * (h * m)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC]
        push_cast
        ring

/-- The sum of the absolute values of a row of a diagonal matrix is the absolute value of its
diagonal entry. -/
private lemma rowMass_diagonal {l : ℕ} [NeZero l] (g : Site l → ℂ) (y : Site l) :
    ∑ z, ‖diagonal g y z‖ = ‖g y‖ := by
  rw [Finset.sum_eq_single y]
  · rw [diagonal_apply_eq]
  · intro z _ hz
    rw [diagonal_apply_ne _ hz.symm, norm_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The rows of `M + diag g` are bounded by the rows of `M` and the values of `g`. -/
private lemma rowMass_add {l : ℕ} [NeZero l] (S : Finset (Site l))
    (M : Matrix (Site l) (Site l) ℂ) (g : Site l → ℂ) :
    ∑ y ∈ S, ∑ z, ‖(M + diagonal g) y z‖ ≤ (∑ y ∈ S, ∑ z, ‖M y z‖) + ∑ y ∈ S, ‖g y‖ := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← rowMass_diagonal g y, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Matrix.add_apply]
  exact norm_add_le _ _

/-- The rows of `−(M + diag q) + diag f` in a square of scaled side at most one, from the rows of
`M`, the sum of `|q|` and the bound `h²S` of `f`. -/
private lemma rowMass_change {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {q : Site l → ℝ}
    {f : Site l → ℂ} {h A B S : ℝ} {x : Site l} {m : ℕ} (hh : 0 ≤ h) (h3 : h * m ≤ 1)
    (hS : 0 ≤ S) (hM : ∑ y ∈ latBox x m m, ∑ z, ‖M y z‖ ≤ A * (h * m))
    (hq : ∑ y ∈ latBox x m m, |q y| ≤ B * (h * m)) (hf : ∀ y, ‖f y‖ ≤ h ^ 2 * S) :
    ∑ y ∈ latBox x m m, ∑ z, ‖(-(M + diagonal fun x => ((q x : ℝ) : ℂ)) + diagonal f) y z‖ ≤
      (A + B + S) * (h * m) := by
  have hres : ∑ y ∈ latBox x m m, ∑ z, ‖(-(M + diagonal fun x => ((q x : ℝ) : ℂ))) y z‖ ≤
      A * (h * m) + B * (h * m) := by
    simp only [Matrix.neg_apply, norm_neg]
    refine (rowMass_add _ _ _).trans (add_le_add hM ?_)
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  have hscal : ∑ y ∈ latBox x m m, ‖f y‖ ≤ S * (h * m) := by
    refine (Finset.sum_le_sum fun y _ => hf y).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((latBox x m m).card : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast rowMass_card_box x m
    refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) hS)).trans ?_
    have hhm : 0 ≤ h * m := mul_nonneg hh (Nat.cast_nonneg _)
    calc (m : ℝ) * m * (h ^ 2 * S) = (h * m) * (S * (h * m)) := by ring
      _ ≤ 1 * (S * (h * m)) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hS hhm)
      _ = S * (h * m) := one_mul _
  refine (rowMass_add _ _ _).trans ((add_le_add hres hscal).trans (le_of_eq ?_))
  ring

/-- The scalar part `h²(iu⁷ − b_wν)` of `V` and `V'` has modulus at most `h²(u⁷ + 2)` if
`|ν| ≤ 2u`. -/
private lemma rowMass_scalar {u h : ℝ} {ν : ℂ} (hu : 1 ≤ u) (hν : ‖ν‖ ≤ 2 * u) :
    ‖((h ^ 2 : ℝ) : ℂ) * (((u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw u : ℂ) * ν)‖ ≤
      h ^ 2 * (u ^ 7 + 2) := by
  have hu0 : 0 < u := by linarith
  have hb0 : 0 ≤ liftBw u := div_nonneg (Real.exp_pos _).le hu0.le
  have hb1 : liftBw u ≤ 1 / u := by
    refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) hu0.le
    linarith [Real.log_nonneg hu]
  have hbν : liftBw u * ‖ν‖ ≤ 2 := by
    refine (mul_le_mul hb1 hν (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hu0.le _)]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0]
    exact hbν

/-- (23.11) [eq:G50] for `V` and `V'`: the rows in a square of scaled side `hm ≤ 1` have total at
most `u^{C₀}hm`, on each grid, also when `h/h'` is exponentially small; `C₀` does not depend on `b,
B`. -/
theorem lift_rowMass (c : LiftPar) (hc : c.Ok) : ∃ C₀ : ℝ, 0 < C₀ ∧
    LiftFor c fun _ l l' _ _ P =>
      (∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → P.h * m ≤ 1 →
        ∑ y ∈ latBox x m m, ∑ z, ‖P.V y z‖ ≤ P.u ^ C₀ * (P.h * m)) ∧
      ∀ (a : Site l') (m : ℕ), 1 ≤ m → m ≤ l' → P.h' * m ≤ 1 →
        ∑ y ∈ latBox a m m, ∑ z, ‖P.V' y z‖ ≤ P.u ^ C₀ * (P.h' * m) := by
  obtain ⟨C, hC, hrow⟩ := layers_rowMass
  have hκ := hc.power
  refine ⟨5 * c.κ + 8, by linarith, 0, 0, fun b _ => ⟨1, fun B hB _ =>
    ⟨max (max 16 c.ym) (C * 32 ^ 5 + Real.sqrt (32 * c.Cq) + 3), fun l l' _ _ P hu hP => ?_⟩⟩⟩
  have hu16 : 16 ≤ P.u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hym : c.ym ≤ P.u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hA : C * 32 ^ 5 + Real.sqrt (32 * c.Cq) + 3 ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hmap := hP.grid.map
  have hh : 0 < P.h := hmap.mesh.1
  have hh' : 0 < P.h' := hh.trans_le hmap.mesh.2.1
  have hh1 : P.h ≤ 1 := hmap.mesh.2.1.trans hmap.mesh.2.2
  have hη : P.η ≤ 1 / 2 := by
    refine hP.grid.tol.trans ?_
    have h1 : P.u ^ (-B) ≤ P.u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : P.u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu16
    linarith
  -- the primed root is at most `2u`
  have hν : ∀ a, ‖P.ν a‖ ≤ 2 * P.u := fun a => by
    have h1 := norm_le_norm_add_norm_sub' (P.ν a) P.m
    have h2 := hP.host.near.2.2 a
    have h3 := hP.host.near.2.1
    have h4 := hP.host.center.2.2
    linarith
  -- one power of `u` above all the constants
  obtain ⟨W, hW⟩ : ∃ W, W = P.u ^ (5 * c.κ + 7) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := hW ▸ Real.one_le_rpow hu1 (by linarith)
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hW5 : (P.u ^ c.κ) ^ 5 ≤ W := by
    rw [hW, ← Real.rpow_mul_natCast hu0.le]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have hW7 : P.u ^ 7 ≤ W := by
    rw [hW, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have hfin : (C * 32 ^ 5 + Real.sqrt (32 * c.Cq) + 3) * W ≤ P.u ^ (5 * c.κ + 8) := by
    have e : P.u ^ (5 * c.κ + 8) = P.u * W := by
      rw [hW, show 5 * c.κ + 8 = 1 + (5 * c.κ + 7) by ring, Real.rpow_add hu0, Real.rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right hA hW0
  have hsum : C * (32 * P.u ^ c.κ) ^ 5 + Real.sqrt (32 * c.Cq) + (P.u ^ 7 + 2) ≤
      P.u ^ (5 * c.κ + 8) := by
    refine le_trans ?_ hfin
    have h1 : C * (32 * P.u ^ c.κ) ^ 5 ≤ C * 32 ^ 5 * W := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hW5 (mul_nonneg hC.le (by norm_num))
    have h2 : Real.sqrt (32 * c.Cq) ≤ Real.sqrt (32 * c.Cq) * W :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) hW1
    linear_combination h1 + h2 + hW7 + 2 * hW1
  have hsum' : C * (P.u ^ c.κ) ^ 5 + Real.sqrt c.Cq + (P.u ^ 7 + 2) ≤ P.u ^ (5 * c.κ + 8) := by
    refine le_trans ?_ hsum
    have hk : 0 ≤ P.u ^ c.κ := Real.rpow_nonneg hu0.le _
    have h1 : C * (P.u ^ c.κ) ^ 5 ≤ C * (32 * P.u ^ c.κ) ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk (by linarith) 5) hC.le
    have h2 : Real.sqrt c.Cq ≤ Real.sqrt (32 * c.Cq) :=
      Real.sqrt_le_sqrt (by linarith [hc.diag])
    linarith
  have hS : 0 ≤ P.u ^ 7 + 2 := by positivity
  refine ⟨fun x m hm hml hhm => ?_, fun a m hm hml hhm => ?_⟩
  · have h1 := hrow l P.h (32 * P.u ^ c.κ) P.nl _ _ hh hh1
      (lift_layers hmap hη hP.host.layers) x m hm hml hhm
    have h2 := localDiag_rowMass hh (mul_nonneg (by norm_num) hc.diag)
      (lift_localDiag hmap hη hc.diag hP.host.diag) x m hm hml hhm
    have h3 := rowMass_change (f := fun x => ((P.h ^ 2 : ℝ) : ℂ) *
        (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν (fibreSite P.a₀ x)))
      hh.le hhm hS h1 h2 fun y => rowMass_scalar hu1 (hν _)
    unfold LiftData.V LiftData.resid residSum
    exact h3.trans (mul_le_mul_of_nonneg_right hsum (mul_nonneg hh.le (Nat.cast_nonneg _)))
  · have hh'1 : P.h' ≤ 1 := hmap.mesh.2.2
    have h1 := hrow l' P.h' (P.u ^ c.κ) P.nl _ _ hh' hh'1 hP.host.layers a m hm hml hhm
    have h2 := localDiag_rowMass hh' hc.diag hP.host.diag a m hm hml hhm
    have h3 := rowMass_change (f := fun b => ((P.h' ^ 2 : ℝ) : ℂ) *
        (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν b))
      hh'.le hhm hS h1 h2 fun y => rowMass_scalar hu1 (hν _)
    unfold LiftData.V' residSum
    exact h3.trans (mul_le_mul_of_nonneg_right hsum' (mul_nonneg hh'.le (Nat.cast_nonneg _)))

/-- The squares of side `m` with corners `(im, km)`, `i, k ≤ ⌊l/m⌋`, cover the torus. -/
private lemma rowMass_cover {l : ℕ} [NeZero l] {m : ℕ} (hm : 0 < m) {F : Site l → ℝ}
    (hF : ∀ x, 0 ≤ F x) :
    ∑ x, F x ≤ ∑ i ∈ Finset.range (l / m + 1) ×ˢ Finset.range (l / m + 1),
      ∑ x ∈ latBox (((i.1 * m : ℕ) : ZMod l), ((i.2 * m : ℕ) : ZMod l)) m m, F x := by
  have one : ∀ s : ZMod l, s.val / m ∈ Finset.range (l / m + 1) ∧ s.val % m ∈ Finset.range m ∧
      ((s.val / m * m : ℕ) : ZMod l) + ((s.val % m : ℕ) : ZMod l) = s := by
    intro s
    refine ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt s).le)),
      Finset.mem_range.2 (Nat.mod_lt _ hm), ?_⟩
    rw [← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
  have hx : ∀ x : Site l, x ∈ latBox
      (((x.1.val / m * m : ℕ) : ZMod l), ((x.2.val / m * m : ℕ) : ZMod l)) m m := fun x => by
    unfold latBox
    exact Finset.mem_image.2 ⟨(x.1.val % m, x.2.val % m),
      Finset.mem_product.2 ⟨(one x.1).2.1, (one x.2).2.1⟩,
      Prod.ext (one x.1).2.2 (one x.2).2.2⟩
  calc ∑ x, F x
      ≤ ∑ x, ∑ i ∈ Finset.range (l / m + 1) ×ˢ Finset.range (l / m + 1),
          if x ∈ latBox (((i.1 * m : ℕ) : ZMod l), ((i.2 * m : ℕ) : ZMod l)) m m
          then F x else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine le_trans ?_ (Finset.single_le_sum (a := (x.1.val / m, x.2.val / m))
          (fun i _ => ?_) (Finset.mem_product.2 ⟨(one x.1).1, (one x.2).1⟩))
        · rw [ite_eq_left (hx x)]
        · split_ifs
          exacts [hF x, le_rfl]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The total mass of the residual, for the third line of (24.1) [eq:G59]: at most
`C(K⁵ + √C_*)(hL)²`, by summing (23.11) [eq:G50] over unit squares. -/
theorem resid_total : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h K Cq : ℝ) (nl : ℕ)
    (cg : Fin nl → CellGrid l) (D : Fin nl → Matrix (Site l) (Site l) ℂ) (q : Site l → ℝ), 0 < h →
    h ≤ 1 → 1 ≤ h * l → 0 ≤ Cq → SignedLayers h K cg D → LocalDiag h Cq q →
      ∑ x, ∑ y, ‖residSum D q x y‖ ≤ C * (K ^ 5 + Real.sqrt Cq) * (h * l) ^ 2 := by
  obtain ⟨C, hC, hrow⟩ := layers_rowMass
  refine ⟨8 * (C + 1), by positivity, fun l _ h K Cq nl cg D q hh h1 hl hCq hD hq => ?_⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hD.one_le
  -- the side of a unit square
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m :=
    hmd ▸ Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hh, one_mul]; exact h1)
  have hmh : (m : ℝ) ≤ 1 / h := hmd ▸ Nat.floor_le (by positivity)
  have hhm : h * m ≤ 1 := by rwa [le_div_iff₀ hh, mul_comm] at hmh
  have hml : m ≤ l := by
    have : (m : ℝ) ≤ l := hmh.trans (by rw [div_le_iff₀ hh, mul_comm]; exact hl)
    exact_mod_cast this
  have hhalf : 1 ≤ 2 * (h * m) := by
    have h2 : 1 / h < m + 1 := hmd ▸ Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh] at h2
    have h3 : h ≤ h * m := le_mul_of_one_le_right hh.le (by exact_mod_cast hm1)
    linear_combination h2 + h3
  have hsq : ∀ x : Site l, ∑ y ∈ latBox x m m, ∑ z, ‖residSum D q y z‖ ≤
      (C * K ^ 5 + Real.sqrt Cq) * (h * m) := by
    intro x
    have a := hrow l h K nl cg D hh h1 hD x m hm1 hml hhm
    have b := localDiag_rowMass hh hCq hq x m hm1 hml hhm
    unfold residSum
    refine (rowMass_add _ _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linear_combination a + b
  -- the number of squares
  have hn : ((l / m + 1 : ℕ) : ℝ) * (h * m) ≤ 2 * (h * l) := by
    have h2 : (((l / m : ℕ) : ℝ)) * m ≤ l := by exact_mod_cast Nat.div_mul_le_self l m
    have h3 : (m : ℝ) ≤ l := by exact_mod_cast hml
    have h4 : ((l / m + 1 : ℕ) : ℝ) * m ≤ 2 * l := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linear_combination h2 + h3
    calc ((l / m + 1 : ℕ) : ℝ) * (h * m) = h * (((l / m + 1 : ℕ) : ℝ) * m) := by ring
      _ ≤ h * (2 * l) := mul_le_mul_of_nonneg_left h4 hh.le
      _ = 2 * (h * l) := by ring
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = ((l / m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hnd] at hn
  have hn0 : 0 ≤ n := hnd ▸ Nat.cast_nonneg _
  have hn4 : n ≤ 4 * (h * l) := by
    have h2 := mul_le_mul_of_nonneg_left hhalf hn0
    linear_combination h2 + 2 * hn
  have hcount : n ^ 2 * (h * m) ≤ 8 * (h * l) ^ 2 := by
    have h2 := mul_le_mul hn4 hn (mul_nonneg hn0 (mul_nonneg hh.le (Nat.cast_nonneg _)))
      (by positivity)
    linear_combination h2
  calc ∑ x, ∑ y, ‖residSum D q x y‖
      ≤ ∑ i ∈ Finset.range (l / m + 1) ×ˢ Finset.range (l / m + 1),
          ∑ x ∈ latBox (((i.1 * m : ℕ) : ZMod l), ((i.2 * m : ℕ) : ZMod l)) m m,
            ∑ y, ‖residSum D q x y‖ :=
        rowMass_cover (by omega) fun x => Finset.sum_nonneg fun _ _ => norm_nonneg _
    _ ≤ ∑ _i ∈ Finset.range (l / m + 1) ×ˢ Finset.range (l / m + 1),
          (C * K ^ 5 + Real.sqrt Cq) * (h * m) := Finset.sum_le_sum fun i _ => hsq _
    _ = (C * K ^ 5 + Real.sqrt Cq) * (n ^ 2 * (h * m)) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, hnd,
          Nat.cast_mul]
        ring
    _ ≤ (C * K ^ 5 + Real.sqrt Cq) * (8 * (h * l) ^ 2) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ ((C + 1) * (K ^ 5 + Real.sqrt Cq)) * (8 * (h * l) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 : 0 ≤ K ^ 5 := pow_nonneg hK0 _
        have h3 := mul_nonneg hC.le (Real.sqrt_nonneg Cq)
        linear_combination h2 + h3
    _ = 8 * (C + 1) * (K ^ 5 + Real.sqrt Cq) * (h * l) ^ 2 := by ring

end AndersonEdge
