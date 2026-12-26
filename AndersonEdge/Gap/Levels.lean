module

public import AndersonEdge.Schur.Trace

/-!
# The ordered eigenvalues and the sums of the lowest ones

The sum `S_j` of the lowest `j` eigenvalues, §69.2 [ss:limit:2], item 3: it is a minimum of traces,
so along a line of real diagonal perturbations it is concave with a bounded slope, also where
eigenvalues cross.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The eigenvalue number `i`, counted from `0` in increasing order with multiplicity; the value is
`0` for `i` at least the size of the matrix. §69.2 [ss:limit:2]. -/
def level {K : Matrix n n ℂ} (hK : K.IsHermitian) (i : ℕ) : ℝ :=
  if h : i < Fintype.card n then hK.eigenvalues₀ ⟨Fintype.card n - 1 - i, by omega⟩ else 0

/-- The sum `S_j` of the lowest `j` eigenvalues, §69.2 [ss:limit:2], item 3. -/
def lowSum {K : Matrix n n ℂ} (hK : K.IsHermitian) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, level hK i

/-- The gap between the eigenvalues number `i` and `i + 1`, §69.2 [ss:limit:2]. -/
def levelGap {K : Matrix n n ℂ} (hK : K.IsHermitian) (i : ℕ) : ℝ := level hK (i + 1) - level hK i

/-- Two consecutive eigenvalues, counted with multiplicity, have the lower one at most `R` and
distance at most `ε`: the complement of the gap fact of §69.2 [ss:limit:2]. -/
def LowGap {K : Matrix n n ℂ} (hK : K.IsHermitian) (R ε : ℝ) : Prop :=
  ∃ i j : n, i ≠ j ∧ hK.eigenvalues i ≤ R ∧ hK.eigenvalues i ≤ hK.eigenvalues j ∧
    hK.eigenvalues j ≤ hK.eigenvalues i + ε

/-- `|∂Δ|² + 4 |⟨f, A g⟩|²` for the real diagonal `A = diag(a)` and a real pair `f`, `g`, the
summand of the display in §69.2 [ss:limit:2], item 2. -/
def pairSignal (a f g : n → ℝ) : ℝ :=
  (∑ x, a x * (g x ^ 2 - f x ^ 2)) ^ 2 + 4 * (∑ x, a x * f x * g x) ^ 2

/-- A matrix with a real diagonal added. -/
def addDiag (K : Matrix n n ℂ) (a : n → ℝ) : Matrix n n ℂ :=
  K + Matrix.diagonal fun x => ((a x : ℝ) : ℂ)

omit [Fintype n] in
/-- A real diagonal keeps a matrix self-adjoint. -/
theorem addDiag_isHermitian {K : Matrix n n ℂ} (hK : K.IsHermitian) (a : n → ℝ) :
    (addDiag K a).IsHermitian :=
  hK.add (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (a x)))

/-- The level number `i` is the entry of the decreasing list at the reversed position,
§69.2 [ss:limit:2]. -/
private theorem levels_eq_rev {K : Matrix n n ℂ} (hK : K.IsHermitian) (i : Fin (Fintype.card n)) :
    level hK i = hK.eigenvalues₀ i.rev := by
  unfold level
  rw [dite_eq_left i.isLt]
  exact congrArg _ (Fin.ext (by simp [Fin.val_rev]; omega))

/-- A numbering of the index set in the increasing order of the eigenvalues, the same for every
self-adjoint matrix, §69.2 [ss:limit:2]. -/
private theorem levels_reindex (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ e : Fin (Fintype.card n) ≃ n, ∀ {𝕜 : Type} [RCLike 𝕜] {M : Matrix n n 𝕜}
      (hM : M.IsHermitian) (i : Fin (Fintype.card n)),
      hM.eigenvalues (e i) = hM.eigenvalues₀ i.rev := by
  refine ⟨Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _)), fun hM i => ?_⟩
  unfold Matrix.IsHermitian.eigenvalues
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply]

/-- The ordered eigenvalues increase. -/
theorem level_mono {K : Matrix n n ℂ} (hK : K.IsHermitian) {i j : ℕ} (hij : i ≤ j)
    (hj : j < Fintype.card n) : level hK i ≤ level hK j := by
  unfold level
  rw [dite_eq_left (lt_of_le_of_lt hij hj), dite_eq_left hj]
  exact hK.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))

/-- The eigenvalue number `i` is at most `T` exactly when more than `i` eigenvalues are. -/
theorem level_le_iff {K : Matrix n n ℂ} (hK : K.IsHermitian) {i : ℕ} (hi : i < Fintype.card n)
    (T : ℝ) : level hK i ≤ T ↔ i < specCount hK T := by
  obtain ⟨e, he⟩ := levels_reindex n
  have hcount : specCount hK T =
      (Finset.univ.filter fun k : Fin (Fintype.card n) => level hK k ≤ T).card := by
    unfold specCount
    refine (Finset.card_equiv e fun k => ?_).symm
    simp [he hK, levels_eq_rev]
  rw [hcount]
  constructor
  · intro h
    have hsub : Finset.Iic (⟨i, hi⟩ : Fin (Fintype.card n)) ⊆
        Finset.univ.filter fun k : Fin (Fintype.card n) => level hK k ≤ T := by
      intro k hk
      rw [Finset.mem_filter]
      have hki : (k : ℕ) ≤ i := Fin.le_def.1 (Finset.mem_Iic.1 hk)
      exact ⟨Finset.mem_univ _, (level_mono hK hki hi).trans h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    exact Nat.lt_of_succ_le this
  · intro h
    by_contra hc
    have hsub : (Finset.univ.filter fun k : Fin (Fintype.card n) => level hK k ≤ T) ⊆
        Finset.Iio (⟨i, hi⟩ : Fin (Fintype.card n)) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_Iio]
      by_contra hk'
      exact hc ((level_mono hK (not_lt.1 hk' : i ≤ (k : ℕ)) k.isLt).trans hk.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    exact absurd h (not_lt.2 this)

/-- A small gap in terms of the ordered eigenvalues, §69.2 [ss:limit:2]. -/
theorem lowGap_iff {K : Matrix n n ℂ} (hK : K.IsHermitian) (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    LowGap hK R ε ↔ ∃ i : ℕ, i + 1 < Fintype.card n ∧ level hK i ≤ R ∧ levelGap hK i ≤ ε := by
  obtain ⟨e, he⟩ := levels_reindex n
  have hlev : ∀ k, hK.eigenvalues (e k) = level hK k := fun k => by
    rw [he hK, levels_eq_rev]
  unfold LowGap levelGap
  constructor
  · rintro ⟨x, y, hxy, hxR, hle, hge⟩
    obtain ⟨p, rfl⟩ := e.surjective x
    obtain ⟨q, rfl⟩ := e.surjective y
    simp only [hlev] at hxR hle hge
    have hpq : (p : ℕ) ≠ q := fun h => hxy (by rw [Fin.ext h])
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · refine ⟨p, lt_of_le_of_lt h q.isLt, hxR, ?_⟩
      have := level_mono hK (Nat.succ_le_of_lt h) q.isLt
      rw [Nat.succ_eq_add_one] at this
      linarith
    · have hq1 : (q : ℕ) + 1 < Fintype.card n := lt_of_le_of_lt h p.isLt
      have h1 : level hK (q + 1) ≤ level hK p := level_mono hK h p.isLt
      have h2 : level hK q ≤ level hK p := level_mono hK h.le p.isLt
      exact ⟨q, hq1, by linarith, by linarith⟩
  · rintro ⟨i, hi, hiR, hgap⟩
    have hi0 : i < Fintype.card n := by omega
    refine ⟨e ⟨i, hi0⟩, e ⟨i + 1, hi⟩, fun h => ?_, ?_, ?_, ?_⟩
    · exact Nat.succ_ne_self i (congrArg Fin.val (e.injective h)).symm
    · rw [hlev]; exact hiR
    · rw [hlev, hlev]; exact level_mono hK (Nat.le_succ i) hi
    · rw [hlev, hlev]; dsimp only; linarith

/-- The quadratic form of a self-adjoint matrix in an orthonormal eigenbasis,
§69.2 [ss:limit:2], item 3. -/
private theorem levels_form_eq {K : Matrix n n ℂ} (hK : K.IsHermitian) (v : n → ℂ) :
    (∑ x, star (v x) * K.mulVec v x).re =
      ∑ k, hK.eigenvalues k * ‖inner ℂ (hK.eigenvectorBasis k) (WithLp.toLp 2 v)‖ ^ 2 := by
  have hT : (Matrix.toEuclideanLin K).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hK
  have hTe : ∀ k, Matrix.toEuclideanLin K (hK.eigenvectorBasis k) =
      (hK.eigenvalues k : ℂ) • hK.eigenvectorBasis k := by
    intro k
    rw [Matrix.toLpLin_apply, hK.mulVec_eigenvectorBasis, WithLp.toLp_smul, WithLp.toLp_ofLp,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp
  have h1 : inner ℂ (WithLp.toLp 2 v) (Matrix.toEuclideanLin K (WithLp.toLp 2 v)) =
      ∑ x, star (v x) * K.mulVec v x := by
    rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [← h1, ← hK.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hT, hTe, inner_smul_left, Complex.conj_ofReal, mul_left_comm,
    ← inner_conj_symm (WithLp.toLp 2 v), Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Weights in `[0, 1]` of total `j` on increasing numbers give at least the sum of the first `j`
numbers, §69.2 [ss:limit:2], item 3. -/
private theorem levels_weighted {N j : ℕ} (hjN : j ≤ N) (f q : Fin N → ℝ) (hf : Monotone f)
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (hq : ∑ i, q i = j) :
    ∑ i : Fin N, (if (i : ℕ) < j then f i else 0) ≤ ∑ i, q i * f i := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hm : min j (N - 1) < N := by omega
  have hind : ∑ i : Fin N, (if (i : ℕ) < j then (1 : ℝ) else 0) = j := by
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hjN]
  have hkey : ∀ i : Fin N,
      0 ≤ (q i - if (i : ℕ) < j then 1 else 0) * (f i - f ⟨min j (N - 1), hm⟩) := by
    intro i
    split_ifs with hi
    · have : f i ≤ f ⟨min j (N - 1), hm⟩ :=
        hf (Fin.le_def.2 (show (i : ℕ) ≤ min j (N - 1) by omega))
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h1 i]) (by linarith)
    · have : f ⟨min j (N - 1), hm⟩ ≤ f i :=
        hf (Fin.le_def.2 (show min j (N - 1) ≤ (i : ℕ) by omega))
      exact mul_nonneg (by linarith [h0 i]) (by linarith)
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hkey i
  have hexp : ∑ i, (q i - if (i : ℕ) < j then 1 else 0) * (f i - f ⟨min j (N - 1), hm⟩) =
      (∑ i, q i * f i) - (∑ i : Fin N, if (i : ℕ) < j then f i else 0) -
        f ⟨min j (N - 1), hm⟩ * (∑ i, q i) +
        f ⟨min j (N - 1), hm⟩ * ∑ i : Fin N, (if (i : ℕ) < j then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hexp, hq, hind] at hsum
  linarith

/-- `S_j` as a sum over all positions, §69.2 [ss:limit:2], item 3. -/
private theorem levels_lowSum_eq {K : Matrix n n ℂ} (hK : K.IsHermitian) {j : ℕ}
    (hj : j ≤ Fintype.card n) :
    lowSum hK j = ∑ i : Fin (Fintype.card n), if (i : ℕ) < j then level hK i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then level hK i else 0), lowSum,
    ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- `S_j` is at most the trace of the form on `j` orthonormal vectors, §69.2 [ss:limit:2],
item 3. -/
theorem lowSum_le {K : Matrix n n ℂ} (hK : K.IsHermitian) {j : ℕ} (u : Fin j → n → ℂ)
    (hu : ∀ a b, ∑ x, star (u a x) * u b x = if a = b then 1 else 0) :
    lowSum hK j ≤ ∑ a, (∑ x, star (u a x) * K.mulVec (u a) x).re := by
  obtain ⟨e, he⟩ := levels_reindex n
  have hlev : ∀ k, hK.eigenvalues (e k) = level hK k := fun k => by
    rw [he hK, levels_eq_rev]
  have hon : Orthonormal ℂ fun a => WithLp.toLp 2 (u a) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct, mul_comm] using hu a b
  have hjN : j ≤ Fintype.card n := by
    simpa using hon.linearIndependent.fintype_card_le_finrank
  set p : n → ℝ := fun k =>
    ∑ a, ‖inner ℂ (hK.eigenvectorBasis k) (WithLp.toLp 2 (u a))‖ ^ 2 with hp
  have hp1 : ∀ k, p k ≤ 1 := by
    intro k
    have h := hon.sum_inner_products_le (hK.eigenvectorBasis k) (s := Finset.univ)
    rw [hK.eigenvectorBasis.orthonormal.1 k, one_pow] at h
    simpa only [hp, norm_inner_symm] using h
  have hpsum : ∑ k, p k = j := by
    simp only [hp]
    rw [Finset.sum_comm]
    simp only [OrthonormalBasis.sum_sq_norm_inner_right, hon.1, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hrhs : ∑ a, (∑ x, star (u a x) * K.mulVec (u a) x).re = ∑ k, hK.eigenvalues k * p k := by
    simp only [levels_form_eq hK, hp, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrhs, levels_lowSum_eq hK hjN, ← Equiv.sum_comp e fun k => hK.eigenvalues k * p k]
  have h := levels_weighted hjN (fun i : Fin (Fintype.card n) => level hK i) (fun i => p (e i))
    (fun a b hab => level_mono hK hab b.isLt)
    (fun i => Finset.sum_nonneg fun a _ => sq_nonneg _) (fun i => hp1 _)
    (by rw [Equiv.sum_comp e p]; exact hpsum)
  simpa only [hlev, mul_comm] using h

/-- The eigenvectors of the lowest `j` levels attain `S_j`, §69.2 [ss:limit:2], item 3. -/
private theorem levels_exists_frame {M : Matrix n n ℂ} (hM : M.IsHermitian) {j : ℕ}
    (hj : j ≤ Fintype.card n) :
    ∃ u : Fin j → n → ℂ, (∀ a b, ∑ x, star (u a x) * u b x = if a = b then 1 else 0) ∧
      lowSum hM j = ∑ a, (∑ x, star (u a x) * M.mulVec (u a) x).re := by
  obtain ⟨e, he⟩ := levels_reindex n
  have hinj : Function.Injective fun a : Fin j => e (Fin.castLE hj a) :=
    e.injective.comp (Fin.castLE_injective hj)
  refine ⟨fun a => ⇑(hM.eigenvectorBasis (e (Fin.castLE hj a))), fun a b => ?_, ?_⟩
  · have h := orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal
      (e (Fin.castLE hj a)) (e (Fin.castLE hj b))
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm, hinj.eq_iff] using h
  · rw [lowSum, ← Fin.sum_univ_eq_sum_range fun i => level hM i]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : level hM (a : ℕ) = hM.eigenvalues (e (Fin.castLE hj a)) := by
      rw [he hM, ← levels_eq_rev hM, Fin.val_castLE]
    rw [h]
    exact hM.eigenvalues_eq _

/-- The quadratic form after a real diagonal is added, §69.2 [ss:limit:2], item 3. -/
private theorem levels_form_addDiag (K : Matrix n n ℂ) (a : n → ℝ) (v : n → ℂ) :
    (∑ x, star (v x) * (addDiag K a).mulVec v x).re =
      (∑ x, star (v x) * K.mulVec v x).re + ∑ x, a x * ‖v x‖ ^ 2 := by
  have h : ∑ x, star (v x) * (addDiag K a).mulVec v x =
      (∑ x, star (v x) * K.mulVec v x) + ((∑ x, a x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [addDiag, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, mul_add,
      Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
    ring
  rw [h, Complex.add_re, Complex.ofReal_re]

/-- Along a line of real diagonal perturbations `S_j` is concave, with slope at most `j ‖A‖`, also
at crossings, §69.2 [ss:limit:2], item 3. -/
theorem lowSum_line {K : Matrix n n ℂ} (hK : K.IsHermitian) {j : ℕ} (hj : j ≤ Fintype.card n)
    (W a : n → ℝ) {α : ℝ} (ha : ∀ x, |a x| ≤ α) :
    ConcaveOn ℝ Set.univ (fun t : ℝ => lowSum (addDiag_isHermitian hK (W + t • a)) j) ∧
      ∀ s t : ℝ, |lowSum (addDiag_isHermitian hK (W + s • a)) j -
        lowSum (addDiag_isHermitian hK (W + t • a)) j| ≤ j * α * |s - t| := by
  -- the trace on a fixed frame is affine in the parameter
  have hform : ∀ (u : Fin j → n → ℂ) (s : ℝ),
      ∑ b, (∑ x, star (u b x) * (addDiag K (W + s • a)).mulVec (u b) x).re =
        (∑ b, ((∑ x, star (u b x) * K.mulVec (u b) x).re + ∑ x, W x * ‖u b x‖ ^ 2)) +
          s * ∑ b, ∑ x, a x * ‖u b x‖ ^ 2 := by
    intro u s
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [levels_form_addDiag, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- at every parameter an affine function with bounded slope touches `S_j` from above
  have key : ∀ t : ℝ, ∃ c d : ℝ, |d| ≤ j * α ∧
      lowSum (addDiag_isHermitian hK (W + t • a)) j = c + t * d ∧
      ∀ s : ℝ, lowSum (addDiag_isHermitian hK (W + s • a)) j ≤ c + s * d := by
    intro t
    obtain ⟨u, hu, hatt⟩ := levels_exists_frame (addDiag_isHermitian hK (W + t • a)) hj
    have hnorm : ∀ b, ∑ x, ‖u b x‖ ^ 2 = 1 := by
      intro b
      have h := hu b b
      rw [ite_eq_left rfl] at h
      have h2 : ∑ x, star (u b x) * u b x = ((∑ x, ‖u b x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
      rw [h2] at h
      exact_mod_cast h
    have hb : ∀ b, |∑ x, a x * ‖u b x‖ ^ 2| ≤ α := by
      intro b
      calc |∑ x, a x * ‖u b x‖ ^ 2| ≤ ∑ x, |a x * ‖u b x‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, α * ‖u b x‖ ^ 2 := Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u b x‖)]
          exact mul_le_mul_of_nonneg_right (ha x) (sq_nonneg _)
        _ = α := by rw [← Finset.mul_sum, hnorm b, mul_one]
    refine ⟨∑ b, ((∑ x, star (u b x) * K.mulVec (u b) x).re + ∑ x, W x * ‖u b x‖ ^ 2),
      ∑ b, ∑ x, a x * ‖u b x‖ ^ 2, ?_, hatt.trans (hform u t),
      fun s => (lowSum_le _ u hu).trans_eq (hform u s)⟩
    calc |∑ b, ∑ x, a x * ‖u b x‖ ^ 2| ≤ ∑ b, |∑ x, a x * ‖u b x‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin j, α := Finset.sum_le_sum fun b _ => hb b
      _ = j * α := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩, fun s t => ?_⟩
  · obtain ⟨c, d, -, heq, hle⟩ := key (p • x + q • y)
    have hx := mul_le_mul_of_nonneg_left (hle x) hp
    have hy := mul_le_mul_of_nonneg_left (hle y) hq
    have hcomb : p * (c + x * d) + q * (c + y * d) = c + (p • x + q • y) * d := by
      rw [smul_eq_mul, smul_eq_mul, show q = 1 - p by linarith]
      ring
    dsimp only
    rw [heq, smul_eq_mul p, smul_eq_mul q, ← hcomb]
    exact add_le_add hx hy
  · obtain ⟨c, d, hd, heq, hle⟩ := key t
    obtain ⟨c', d', hd', heq', hle'⟩ := key s
    have hbound : ∀ {m z : ℝ}, |m| ≤ j * α → z * m ≤ j * α * |z| := by
      intro m z hm
      calc z * m ≤ |z * m| := le_abs_self _
        _ = |m| * |z| := by rw [abs_mul, mul_comm]
        _ ≤ j * α * |z| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    have h1 := hbound (z := s - t) hd
    have h2 := hbound (z := t - s) hd'
    rw [abs_sub_comm t s] at h2
    have h3 := hle s
    have h4 := hle' t
    rw [abs_le]
    constructor <;> linarith

/-- A self-adjoint matrix with real entries is a real symmetric matrix with the same eigenvalues,
§69.2 [ss:limit:2], item 1. -/
private theorem levels_real {K : Matrix n n ℂ} (hK : K.IsHermitian) (hr : ∀ x y, (K x y).im = 0) :
    ∃ (A : Matrix n n ℝ) (hA : A.IsHermitian),
      A.map Complex.ofRealHom = K ∧ hA.eigenvalues₀ = hK.eigenvalues₀ := by
  have hKA : (K.map Complex.re).map Complex.ofRealHom = K := by
    ext x y
    simp [Complex.ext_iff, hr]
  have hA : (K.map Complex.re).IsHermitian := by
    refine Matrix.IsHermitian.ext fun x y => ?_
    rw [Matrix.map_apply, Matrix.map_apply, star_trivial, ← hK.apply x y, Complex.star_def,
      Complex.conj_re]
  refine ⟨K.map Complex.re, hA, hKA, ?_⟩
  have hroots : K.charpoly.roots =
      (K.map Complex.re).charpoly.roots.map Complex.ofRealHom := by
    have h : ((K.map Complex.re).map Complex.ofRealHom).charpoly.roots =
        (K.map Complex.re).charpoly.roots.map Complex.ofRealHom := by
      rw [Matrix.charpoly_map]
      exact hA.splits_charpoly.roots_map _
    rwa [hKA] at h
  have h1 := hA.sort_roots_charpoly_eq_eigenvalues₀
  have h2 := hK.sort_roots_charpoly_eq_eigenvalues₀
  have h3 : (RCLike.re : ℂ → ℝ) ∘ Complex.ofRealHom = (RCLike.re : ℝ → ℝ) := by
    funext x
    simp
  rw [hroots, Multiset.map_map, h3, h1] at h2
  exact List.ofFn_inj.1 h2

/-- A self-adjoint matrix with real entries has real orthonormal eigenvectors at two consecutive
eigenvalues, also when they are equal, §69.2 [ss:limit:2], item 1. -/
theorem exists_real_pair {K : Matrix n n ℂ} (hK : K.IsHermitian) (hr : ∀ x y, (K x y).im = 0)
    {i : ℕ} (hi : i + 1 < Fintype.card n) :
    ∃ f g : n → ℝ, ∑ x, f x ^ 2 = 1 ∧ ∑ x, g x ^ 2 = 1 ∧ ∑ x, f x * g x = 0 ∧
      K.mulVec (fun x => (f x : ℂ)) = (level hK i : ℂ) • (fun x => (f x : ℂ)) ∧
      K.mulVec (fun x => (g x : ℂ)) = (level hK (i + 1) : ℂ) • fun x => (g x : ℂ) := by
  obtain ⟨A, hA, hAK, hev⟩ := levels_real hK hr
  obtain ⟨e, he⟩ := levels_reindex n
  have hon : ∀ a b : n, ∑ x, hA.eigenvectorBasis a x * hA.eigenvectorBasis b x =
      if a = b then 1 else 0 := by
    intro a b
    have h := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal a b
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h
  have heig : ∀ k : Fin (Fintype.card n),
      K.mulVec (fun x => (hA.eigenvectorBasis (e k) x : ℂ)) =
        (level hK k : ℂ) • fun x => (hA.eigenvectorBasis (e k) x : ℂ) := by
    intro k
    funext x
    have h := Complex.ofRealHom.map_mulVec A (⇑(hA.eigenvectorBasis (e k))) x
    rw [hAK, hA.mulVec_eigenvectorBasis, he hA, hev, ← levels_eq_rev hK, Pi.smul_apply,
      smul_eq_mul, map_mul] at h
    exact h.symm
  have hne : e ⟨i, by omega⟩ ≠ e ⟨i + 1, hi⟩ := fun h =>
    Nat.succ_ne_self i (congrArg Fin.val (e.injective h)).symm
  refine ⟨⇑(hA.eigenvectorBasis (e ⟨i, by omega⟩)), ⇑(hA.eigenvectorBasis (e ⟨i + 1, hi⟩)),
    ?_, ?_, ?_, heig _, heig _⟩
  · simpa only [sq, ite_eq_left] using hon (e ⟨i, by omega⟩) (e ⟨i, by omega⟩)
  · simpa only [sq, ite_eq_left] using hon (e ⟨i + 1, hi⟩) (e ⟨i + 1, hi⟩)
  · simpa only [ite_eq_right hne] using hon (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩)

end AndersonEdge
