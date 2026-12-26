module

public import AndersonEdge.Cuts.Operator
public import Anderson2D.Grid.Space

/-!
# Two meshes on common pieces

One Gaussian field on two lattices, §8.1 [ss:proxy:1]. The unit square is cut into finitely many
pieces, with one standard Gaussian for each. A mesh is attached to the pieces by a map that sends a
piece to the cell containing it; two meshes are two such maps on the same pieces. The step functions
of `J_N` are read on the pieces.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-- The cell `C_x = x/N + [0, 1/N)²` of §8.1 [ss:proxy:1]. -/
def meshCell (N : ℕ) (x : Site N) : Set (ℝ × ℝ) :=
  Set.Ico ((x.1.val : ℝ) / N) ((x.1.val + 1) / N) ×ˢ
    Set.Ico ((x.2.val : ℝ) / N) ((x.2.val + 1) / N)

/-- A finite partition of the unit square into measurable pieces. The standard Gaussian of the piece
`i` is `W(S i) / √|S i|` for the white noise `W` of §8.1 [ss:proxy:1]. -/
structure IsPieces {ι : Type*} (S : ι → Set (ℝ × ℝ)) : Prop where
  /-- Every piece is measurable. -/
  meas : ∀ i, MeasurableSet (S i)
  /-- The pieces are disjoint. -/
  disj : Pairwise fun i j => Disjoint (S i) (S j)
  /-- The pieces cover the unit square. -/
  cover : ⋃ i, S i = Set.Ico 0 1 ×ˢ Set.Ico 0 1

/-- The pieces refine the mesh of side `N`: the piece `i` lies in the cell of `c i`. -/
def IsRefined (N : ℕ) {ι : Type*} (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) : Prop :=
  ∀ i, S i ⊆ meshCell N (c i)

/-- The area of a piece. -/
def pieceArea {ι : Type*} (S : ι → Set (ℝ × ℝ)) (i : ι) : ℝ := (volume (S i)).toReal

/-- The parameters of one mesh in §8.1 [ss:proxy:1]: `0 < h ≤ 1`, and `r = N h` is comparable to
`R ≥ 2` with the constant `A`. -/
structure IsMesh (A R h : ℝ) (N : ℕ) : Prop where
  /-- The scaled side is at least two. -/
  two_le : 2 ≤ R
  /-- The spacing is positive. -/
  pos : 0 < h
  /-- The spacing is at most one. -/
  le_one : h ≤ 1
  /-- The scaled side is at least `R / A`. -/
  le_side : R ≤ A * (N * h)
  /-- The scaled side is at most `A R`. -/
  side_le : N * h ≤ A * R

/-- The parameters of the two meshes, (8.1) [disp:proxy:1]. The ratio of the meshes is free, and
the second inequality of the paper follows from these conditions. -/
structure IsMeshPair (A R h h' : ℝ) (N N' : ℕ) : Prop where
  /-- The finer mesh. -/
  fst : IsMesh A R h N
  /-- The coarser mesh. -/
  snd : IsMesh A R h' N'
  /-- The order of the spacings. -/
  le : h ≤ h'
  /-- The two scaled sides are close. -/
  side : |N * h - N' * h'| ≤ A * R * h'

/-- The periodic max distance on the unit torus. -/
def squareDist (p q : ℝ × ℝ) : ℝ :=
  max |p.1 - q.1 - round (p.1 - q.1)| |p.2 - q.2 - round (p.2 - q.2)|

/-- The geometry of the tiles in §8.1 [ss:proxy:1]: the scaled diameter of a tile and the number of
tiles met by a scaled unit ball are at most `A`. -/
structure IsTiling {ι θ : Type*} (A R : ℝ) (S : ι → Set (ℝ × ℝ)) (tile : ι → θ) : Prop where
  /-- The scaled diameter of a tile. -/
  diam : ∀ i j, tile i = tile j → ∀ p ∈ S i, ∀ q ∈ S j, R * squareDist p q ≤ A
  /-- The number of tiles that meet a scaled unit ball. -/
  count : ∀ p : ℝ × ℝ,
    (({t | ∃ i, tile i = t ∧ ∃ q ∈ S i, R * squareDist p q ≤ 1} : Set θ).ncard : ℝ) ≤ A

/-- `K_N = h⁻²(4 - A - hV) + c_h - u` of §8.1 [ss:proxy:1]: the matrix `κ(E - H)` of §4 [ext:3] at
the disorder `h`, `κ = h⁻²` and `E = B_h - h² u`. -/
def meshK {N : ℕ} [NeZero N] (h u : ℝ) (V : Site N → ℝ) : Matrix (Site N) (Site N) ℂ :=
  torusK 1 h (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u) V

/-- The site of the cell that contains a point of the unit square. -/
def siteOf (N : ℕ) (p : ℝ × ℝ) : Site N := ((⌊N * p.1⌋ : ℤ), (⌊N * p.2⌋ : ℤ))

/-! ### Cells -/

private theorem cells_siteOf_eq {N : ℕ} [NeZero N] {x : Site N} {p : ℝ × ℝ}
    (hp : p ∈ meshCell N x) : siteOf N p = x := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key (a : ZMod N) (t : ℝ) (ht : t ∈ Set.Ico ((a.val : ℝ) / N) ((a.val + 1) / N)) :
      ((⌊(N : ℝ) * t⌋ : ℤ) : ZMod N) = a := by
    have h1 : ⌊(N : ℝ) * t⌋ = (a.val : ℤ) := by
      rw [Set.mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN] at ht
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [ht.1, ht.2]
    rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact Prod.ext (key _ _ hp.1) (key _ _ hp.2)

private theorem cells_subset_square {N : ℕ} [NeZero N] (x : Site N) :
    meshCell N x ⊆ Set.Ico 0 1 ×ˢ Set.Ico 0 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key (a : ZMod N) : Set.Ico ((a.val : ℝ) / N) ((a.val + 1) / N) ⊆ Set.Ico 0 1 :=
    Set.Ico_subset_Ico (by positivity)
      ((div_le_one hN).2 (by exact_mod_cast ZMod.val_lt a))
  exact Set.prod_mono (key _) (key _)

private theorem cells_volume {N : ℕ} (x : Site N) :
    volume (meshCell N x) = ENNReal.ofReal ((N : ℝ)⁻¹ ^ 2) := by
  have key (a : ℝ) : (a + 1) / N - a / N = (N : ℝ)⁻¹ := by ring
  rw [meshCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    key, key, ← ENNReal.ofReal_mul (by positivity), sq]

/-! ### Matrix norms -/

section Norms

open scoped Matrix.Norms.L2Operator

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']

omit [DecidableEq m] in
private theorem cells_norm_le_one (A : Matrix m n ℂ) (hA : A.conjTranspose * A = 1) :
    ‖A‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h2
  nlinarith [norm_nonneg A]

omit [DecidableEq m] in
private theorem cells_norm_sandwich (A : Matrix m n ℂ) (B : Matrix n n' ℂ) (C : Matrix n' m' ℂ)
    (hA : ‖A‖ ≤ 1) (hC : ‖C‖ ≤ 1) : ‖A * B * C‖ ≤ ‖B‖ :=
  calc ‖A * B * C‖ ≤ ‖A * B‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 * ‖B‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hC (norm_nonneg _)
          (by positivity)
    _ = ‖B‖ := by rw [one_mul, mul_one]

omit [DecidableEq m] [DecidableEq m'] in
private theorem cells_norm_submatrix (G : Matrix m n ℂ) (e : m' ≃ m) (f : n' ≃ n) :
    ‖G.submatrix e f‖ ≤ ‖G‖ := by
  classical
  have h : G.submatrix e f =
      (1 : Matrix m m ℂ).submatrix e (Equiv.refl m) * G *
        (1 : Matrix n n ℂ).submatrix (Equiv.refl n) f := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h]
  refine cells_norm_sandwich _ _ _ (cells_norm_le_one _ ?_) (cells_norm_le_one _ ?_)
  · rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
      Matrix.one_mul]
    exact Matrix.submatrix_id_id _
  · rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
      Matrix.one_mul]
    exact Matrix.submatrix_one_equiv f

omit [DecidableEq m] in
private theorem cells_opOn_univ (G : Matrix m n ℂ) : opOn G Finset.univ Finset.univ = ‖G‖ := by
  classical
  let e : (Finset.univ : Finset m) ≃ m := Equiv.subtypeUnivEquiv Finset.mem_univ
  let f : (Finset.univ : Finset n) ≃ n := Equiv.subtypeUnivEquiv Finset.mem_univ
  have h : opOn G Finset.univ Finset.univ = ‖G.submatrix e f‖ := rfl
  rw [h]
  refine le_antisymm (cells_norm_submatrix G e f) ?_
  have h1 := cells_norm_submatrix (G.submatrix e f) e.symm f.symm
  rwa [Matrix.submatrix_submatrix, e.self_comp_symm, f.self_comp_symm,
    Matrix.submatrix_id_id] at h1

private theorem cells_opOn_sandwich (J : Matrix m n ℂ) (hJ : J.conjTranspose * J = 1)
    (M : Matrix n n ℂ) :
    opOn (J * M * J.conjTranspose) Finset.univ Finset.univ = opOn M Finset.univ Finset.univ := by
  rw [cells_opOn_univ, cells_opOn_univ]
  have h1 : ‖J‖ ≤ 1 := cells_norm_le_one J hJ
  have h2 : ‖J.conjTranspose‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  refine le_antisymm (cells_norm_sandwich _ _ _ h1 h2) ?_
  have h3 : J.conjTranspose * (J * M * J.conjTranspose) * J = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul, Matrix.mul_assoc, hJ,
      Matrix.mul_one]
  exact le_of_eq_of_le (by rw [h3]) (cells_norm_sandwich _ _ _ h2 h1)

omit [DecidableEq m] [DecidableEq n] in
private theorem cells_hs_trace (G : Matrix m n ℂ) :
    ((∑ x, ∑ y, ‖G x y‖ ^ 2 : ℝ) : ℂ) = (G.conjTranspose * G).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => (Complex.conj_mul' _).symm

omit [DecidableEq m] in
private theorem cells_hsOn_sandwich (J : Matrix m n ℂ) (hJ : J.conjTranspose * J = 1)
    (M : Matrix n n ℂ) :
    hsOn (J * M * J.conjTranspose) Finset.univ Finset.univ = hsOn M Finset.univ Finset.univ := by
  unfold hsOn
  congr 1
  apply Complex.ofReal_injective
  rw [cells_hs_trace, cells_hs_trace]
  have h : (J * M * J.conjTranspose).conjTranspose * (J * M * J.conjTranspose) =
      J * (M.conjTranspose * M) * J.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J.conjTranspose J, hJ, Matrix.one_mul]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

end Norms

section Pieces

variable {ι : Type*} [Fintype ι] {N N' : ℕ} [NeZero N] [NeZero N']

/-- `V_x = N W(C_x)` of §8.1 [ss:proxy:1], through the Gaussians of the pieces. -/
def meshField (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (g : ι → ℝ) (x : Site N) : ℝ :=
  N * ∑ i with c i = x, Real.sqrt (pieceArea S i) * g i

/-- The isometry `J_N` of §8.1 [ss:proxy:1] in the orthonormal basis `1_{S i} / √|S i|` of the
pieces: a unit basis vector goes to `N 1_{C_x}`. -/
def meshIso (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) : Matrix ι (Site N) ℂ :=
  Matrix.of fun i x => if c i = x then ((N * Real.sqrt (pieceArea S i) : ℝ) : ℂ) else 0

/-- `J_N M J_N*` on the pieces, §8.1 [ss:proxy:1]. With `M = K_N⁻¹` it is `𝓡_N`. -/
def meshLift (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (M : Matrix (Site N) (Site N) ℂ) :
    Matrix ι ι ℂ :=
  meshIso S c * M * (meshIso S c).conjTranspose

omit [Fintype ι] [NeZero N] in
private theorem cells_piece_ne_top {S : ι → Set (ℝ × ℝ)} {c : ι → Site N}
    (hc : IsRefined N S c) (i : ι) : volume (S i) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [cells_volume]; exact ENNReal.ofReal_ne_top) (measure_mono (hc i))

private theorem cells_sum_area {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S)
    (hc : IsRefined N S c) (x : Site N) :
    (N : ℝ) ^ 2 * ∑ i with c i = x, pieceArea S i = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hU : (⋃ i ∈ Finset.univ.filter fun i => c i = x, S i) = meshCell N x := by
    refine Set.Subset.antisymm
      (Set.iUnion₂_subset fun i hi => (Finset.mem_filter.1 hi).2 ▸ hc i) fun p hp => ?_
    have hp' : p ∈ ⋃ i, S i := by
      rw [hS.cover]
      exact cells_subset_square x hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp'
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hi⟩
    rw [← cells_siteOf_eq (hc i hi), cells_siteOf_eq hp]
  have h := measure_biUnion_finset (μ := volume) (s := Finset.univ.filter fun i => c i = x)
    (hS.disj.set_pairwise _) (fun i _ => hS.meas i)
  rw [hU, cells_volume] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum fun i _ => cells_piece_ne_top hc i] at h'
  unfold pieceArea
  rw [← h']
  field_simp

/-- `J_N` is an isometry, §8.1 [ss:proxy:1]. -/
theorem meshIso_isometry {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S)
    (hc : IsRefined N S c) : (meshIso S c).conjTranspose * meshIso S c = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases h : x = y
  · subst h
    have hterm (i : ι) : star (meshIso S c i x) * meshIso S c i x =
        ((if c i = x then (N : ℝ) ^ 2 * pieceArea S i else 0 : ℝ) : ℂ) := by
      simp only [meshIso, Matrix.of_apply]
      split_ifs
      · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_mul_mul_comm,
          Real.mul_self_sqrt (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg), sq]
      · simp
    simp only [hterm, Matrix.one_apply_eq]
    rw [← Complex.ofReal_sum, ← Finset.sum_filter, ← Finset.mul_sum, cells_sum_area hS hc x,
      Complex.ofReal_one]
  · rw [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : c i = x
    · have hy : ¬ c i = y := fun h' => h (hi.symm.trans h')
      simp [meshIso, hy]
    · simp [meshIso, hi]

private theorem cells_gauss_dual (L : StrongDual ℝ ℝ) :
    charFunDual (ProbabilityTheory.gaussianReal 0 1) L =
      Complex.exp (-((L 1 : ℝ) : ℂ) ^ 2 / 2) := by
  have h : (fun v : ℝ => Complex.exp ((L v : ℂ) * Complex.I)) =
      fun v : ℝ => Complex.exp ((L 1 : ℂ) * (v : ℂ) * Complex.I) := by
    funext v
    rw [← Complex.ofReal_mul, mul_comm (L 1), ← smul_eq_mul v, ← map_smul, smul_eq_mul, mul_one]
  rw [charFunDual_apply, h, ← charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- The field of one mesh has the law of independent standard Gaussians, §8.1 [ss:proxy:1]. -/
theorem meshField_measurePreserving {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S)
    (hc : IsRefined N S c) : MeasurePreserving (meshField S c) (stdGauss ι) (noiseLaw N) := by
  classical
  let a : ι → ℝ := fun i => N * Real.sqrt (pieceArea S i)
  let A : Matrix (Site N) ι ℝ := Matrix.of fun x i => if c i = x then a i else 0
  let V : (ι → ℝ) →L[ℝ] (Site N → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hV : meshField S c = V := by
    funext g x
    change _ = ∑ i, (if c i = x then a i else 0) * g i
    simp only [meshField, a, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, ite_mul,
      zero_mul, mul_assoc]
  rw [hV]
  refine ⟨V.continuous.measurable, ?_⟩
  unfold stdGauss noiseLaw
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_pi, charFunDual_pi]
  simp only [cells_gauss_dual, ← Complex.exp_sum]
  congr 1
  have h1 (i : ι) : ((L.comp V).comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) 1 =
      a i * L (Pi.single (c i) 1) := by
    have h2 : V (Pi.single i 1) = a i • Pi.single (c i) (1 : ℝ) := by
      funext x
      change (A.mulVec (Pi.single i 1)) x = _
      rw [Matrix.mulVec_single_one]
      change (if c i = x then a i else 0) = _
      rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact if_congr eq_comm rfl rfl
    change L (V (Pi.single i 1)) = _
    rw [h2, map_smul, smul_eq_mul]
  have h3 : ∑ i, (a i * L (Pi.single (c i) 1)) ^ 2 =
      ∑ x : Site N, L (Pi.single x 1) ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ c]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h4 : ∀ i ∈ Finset.univ.filter (fun i => c i = x), (a i * L (Pi.single (c i) 1)) ^ 2 =
        L (Pi.single x 1) ^ 2 * ((N : ℝ) ^ 2 * pieceArea S i) := by
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
      simp only [a]
      rw [mul_pow, mul_pow,
        Real.sq_sqrt (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg), mul_comm]
    rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, ← Finset.mul_sum, cells_sum_area hS hc x,
      mul_one]
  simp only [h1, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  congr 2
  exact_mod_cast h3

omit [Fintype ι] in
/-- The corners of two cells with a common piece are at distance at most `1/N + 1/N'` in each
coordinate. This is the only relation between the two meshes that §8.4 [ss:proxy:4] uses. -/
theorem meshCell_corner_le {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'}
    (hc : IsRefined N S c) (hc' : IsRefined N' S c') {i : ι} (hi : (S i).Nonempty) :
    |((c i).1.val : ℝ) / N - (c' i).1.val / N'| ≤ 1 / N + 1 / N' ∧
      |((c i).2.val : ℝ) / N - (c' i).2.val / N'| ≤ 1 / N + 1 / N' := by
  obtain ⟨p, hp⟩ := hi
  have key (a b : ℕ) (t : ℝ) (ha : t ∈ Set.Ico ((a : ℝ) / N) ((a + 1) / N))
      (hb : t ∈ Set.Ico ((b : ℝ) / N') ((b + 1) / N')) :
      |(a : ℝ) / N - b / N'| ≤ 1 / N + 1 / N' := by
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨h3, h4⟩ := hb
    rw [add_div] at h2 h4
    have h5 : (0 : ℝ) ≤ 1 / N := by positivity
    have h6 : (0 : ℝ) ≤ 1 / N' := by positivity
    rw [abs_le]
    constructor <;> linarith
  exact ⟨key _ _ _ (hc i hp).1 (hc' i hp).1, key _ _ _ (hc i hp).2 (hc' i hp).2⟩

/-- The norms of `J_N M J_N*` are those of `M`, §8.1 [ss:proxy:1]. -/
theorem meshLift_norm [DecidableEq ι] {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S)
    (hc : IsRefined N S c) (M : Matrix (Site N) (Site N) ℂ) :
    opOn (meshLift S c M) Finset.univ Finset.univ = opOn M Finset.univ Finset.univ ∧
      hsOn (meshLift S c M) Finset.univ Finset.univ = hsOn M Finset.univ Finset.univ :=
  ⟨cells_opOn_sandwich _ (meshIso_isometry hS hc) M,
    cells_hsOn_sandwich _ (meshIso_isometry hS hc) M⟩

end Pieces

/-- `K_N` is self-adjoint, §8.1 [ss:proxy:1]. -/
theorem meshK_isHermitian {N : ℕ} [NeZero N] (h u : ℝ) (V : Site N → ℝ) :
    (meshK h u V).IsHermitian :=
  torusK_isHermitian _ _ _ _ V

/-- `K_N` in the form of §8.1 [ss:proxy:1], with `c_h = (2π)⁻¹ log(1/h)`, and as a multiple of the
pencil `H - E` at the energy `E = B_h - h² u`. -/
theorem meshK_eq {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (u : ℝ) (V : Site N → ℝ) :
    meshK h u V = (((h ^ 2)⁻¹ : ℝ) : ℂ) • ((4 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
          hopping N - Matrix.diagonal fun x => ((h * V x : ℝ) : ℂ)) +
        ((Real.log (1 / h) / (2 * Real.pi) - u : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) ∧
      meshK h u V = (-(((h ^ 2)⁻¹ : ℝ) : ℂ)) •
        pencil (invDisorder h) (shiftedEdge h - h ^ 2 * u) V := by
  constructor
  · have hE : shiftedEdge h - h ^ 2 * u =
        4 + h ^ 2 * (Real.log (1 / h) / (2 * Real.pi) - u) := by
      unfold shiftedEdge edgeShift invDisorder
      rw [Real.log_inv, Real.log_pow, one_div h, Real.log_inv]
      push_cast
      ring
    have hk : (((h ^ 2)⁻¹ : ℝ) : ℂ) * ((h ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hh.ne'), Complex.ofReal_one]
    unfold meshK torusK torusH
    rw [hE]
    generalize Real.log (1 / h) / (2 * Real.pi) - u = L
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, one_smul, add_smul,
      mul_smul, Complex.ofReal_ofNat, add_sub_right_comm, smul_add, ← mul_smul _ ((h ^ 2 : ℝ) : ℂ),
      hk, one_smul, sub_add_eq_sub_sub]
  · have hs : Real.sqrt (invDisorder h) = h⁻¹ := by
      rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hh.le]
    have hH : hamiltonian (invDisorder h) V = torusH 1 h V := by
      unfold hamiltonian torusH
      simp only [Complex.ofReal_one, one_smul, hs, div_inv_eq_mul, mul_comm h]
    rw [pencil, hH, meshK, torusK, neg_smul, ← smul_neg, neg_sub]

end AndersonEdge
