module

public import Anderson2D.Growth.Schedule

/-!
# Exterior products along a sequence of matrices

(32.11) [growth:initial], the recursion after it and one further site, §32.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-- `‖1‖ ≤ 1` for the operator norm, in every dimension. -/
private theorem exterior_norm_one_le (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

/-- A diagonal matrix with entries of modulus at most `c` has norm at most `c`. -/
private theorem exterior_norm_diagonal_le {n : ℕ} (v : Fin n → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, ‖v i‖ ≤ c) : ‖diagonal v‖ ≤ c := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).2 hv

private theorem exterior_sv_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) :
    0 ≤ sv M i :=
  LinearMap.singularValues_nonneg _ _

private theorem exterior_sv_le_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) :
    sv M i ≤ ‖M‖ :=
  sv_zero_eq_norm M ▸ (toEuclideanLin M).singularValues_antitone (Nat.zero_le i)

/-- A singular value frame: a unitary `U` whose columns `u_i` have orthogonal images `M u_i`
of length `s_i(M)`. -/
private theorem exterior_frame {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ,
      (M * U)ᴴ * (M * U) = diagonal fun i : Fin n => ((sv M i ^ 2 : ℝ) : ℂ) := by
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hS := (toEuclideanLin M).isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hn with hb
  set e := EuclideanSpace.basisFun (Fin n) ℂ with he
  refine ⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_unitary b, ?_⟩
  have hcol : ∀ k i, (M * e.toBasis.toMatrix b) k i = toEuclideanLin M (b i) k := fun k i => by
    simp [Matrix.mul_apply, Module.Basis.toMatrix_apply, e, toLpLin_apply, mulVec, dotProduct]
  ext i j
  have h1 : ((M * e.toBasis.toMatrix b)ᴴ * (M * e.toBasis.toMatrix b)) i j =
      inner ℂ (toEuclideanLin M (b i)) (toEuclideanLin M (b j)) := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, hcol, hcol, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [h1, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hS.apply_eigenvectorBasis hn,
    inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, diagonal_apply]
  split_ifs with h
  · subst h
    rw [mul_one, sv, (toEuclideanLin M).sq_singularValues_fin hn]
    rfl
  · rw [mul_zero]

/-- The diagonal of `A* A` holds the squared lengths of the columns. -/
private theorem exterior_gram_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (Aᴴ * A) i i = ((∑ k, ‖A k i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply, ← starRingEnd_apply]
  exact RCLike.conj_mul _

private theorem exterior_trace_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Finset.sum_comm, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => exterior_gram_apply A i

/-- Right multiplication by a unitary keeps `tr A* A`. -/
private theorem exterior_trace_unitary {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * Uᴴ = 1) : ((A * U)ᴴ * (A * U)).trace = (Aᴴ * A).trace := by
  rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    hU, Matrix.mul_one]

/-- The sum of the squared singular values is the squared Hilbert–Schmidt norm. -/
private theorem exterior_sum_sv_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin n, sv M i ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  obtain ⟨U, hU, hW⟩ := exterior_frame M
  have h := exterior_trace_unitary M U (mem_unitaryGroup_iff.1 hU)
  rw [hW, exterior_trace_gram, trace_diagonal, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

private theorem exterior_norm_entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ ‖M‖ := by
  have h := M.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  simp

/-- A matrix with entries of modulus at most `c` has norm at most `n c`. -/
private theorem exterior_norm_le_of_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {c : ℝ}
    (hc : ∀ i j, ‖M i j‖ ≤ c) : ‖M‖ ≤ n * c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim M 0]
    simp
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc ⟨0, hn⟩ ⟨0, hn⟩)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← sv_zero_eq_norm]
  calc sv M 0 ^ 2 ≤ ∑ i : Fin n, sv M i ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin n => sv M i ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ ⟨0, hn⟩)
    _ = ∑ i, ∑ j, ‖M i j‖ ^ 2 := exterior_sum_sv_sq M
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, c ^ 2 := by
        gcongr
        exact hc _ _
    _ = (n * c) ^ 2 := by
        simp
        ring

/-- `s_i(I + B) ≥ 1 - ‖B‖`. -/
private theorem exterior_le_sv_one_add {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) {i : ℕ}
    (hi : i < n) : 1 - ‖B‖ ≤ sv (1 + B) i := by
  have h1 : sv (1 : Matrix (Fin n) (Fin n) ℂ) i = 1 := by
    obtain ⟨U, hU, hW⟩ := exterior_frame (1 : Matrix (Fin n) (Fin n) ℂ)
    have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
    rw [Matrix.one_mul, hU'] at hW
    have h := congrFun (congrFun hW ⟨i, hi⟩) ⟨i, hi⟩
    rw [one_apply_eq, diagonal_apply_eq] at h
    have h2 : sv (1 : Matrix (Fin n) (Fin n) ℂ) i ^ 2 = 1 := by exact_mod_cast h.symm
    exact (pow_eq_one_iff_of_nonneg (exterior_sv_nonneg _ _) two_ne_zero).1 h2
  have h := sv_add_le (1 + B) (-B) i 0
  rw [add_neg_cancel_right, add_zero, sv_zero_eq_norm (-B), norm_neg, h1] at h
  linarith

/-- `|det(I + B)| ≤ exp(Re tr B + ‖B‖_HS² / 2)`. -/
private theorem exterior_det_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(1 + B).det‖ ≤ Real.exp (B.trace.re + (∑ i, ∑ j, ‖B i j‖ ^ 2) / 2) := by
  have hs : ∑ i : Fin n, sv (1 + B) i ^ 2 =
      n + 2 * B.trace.re + ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    have h : ∀ i j, ‖(1 + B) i j‖ ^ 2 =
        (if i = j then 1 + 2 * (B i i).re else 0) + ‖B i j‖ ^ 2 := fun i j => by
      rw [Matrix.add_apply, Matrix.one_apply]
      split_ifs with h
      · subst h
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
          Complex.normSq_one]
        simp
        ring
      · simp
    have ht : B.trace.re = ∑ i, (B i i).re := Complex.re_sum _ _
    rw [exterior_sum_sv_sq, ht]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    simp
  rw [norm_det_eq_prod_sv, ← Fin.prod_univ_eq_prod_range]
  refine (Finset.prod_le_prod₀ (g := fun i : Fin n => Real.exp ((sv (1 + B) i ^ 2 - 1) / 2))
    (fun _ _ => exterior_sv_nonneg _ _) fun i _ => ?_).trans_eq ?_
  · have := Real.add_one_le_exp ((sv (1 + B) i ^ 2 - 1) / 2)
    nlinarith [sq_nonneg (sv (1 + B) i - 1)]
  · rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_sub_distrib, hs]
    simp
    ring

/-- Omitting `l` singular values of `I + B`, `‖B‖ ≤ 1/2`, costs at most `2^l`. -/
private theorem exterior_omit_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : ‖B‖ ≤ 1 / 2)
    (l : ℕ) (hl : l ≤ n) :
    ∏ i ∈ Finset.range (n - l), sv (1 + B) i ≤ 2 ^ l * ‖(1 + B).det‖ := by
  have hlow : (1 / 2 : ℝ) ^ l ≤ ∏ i ∈ Finset.range l, sv (1 + B) (n - l + i) := by
    calc (1 / 2 : ℝ) ^ l = ∏ _i ∈ Finset.range l, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i hi => by
          have := exterior_le_sv_one_add B (i := n - l + i)
            (by rw [Finset.mem_range] at hi; omega)
          linarith
  have hsplit : ‖(1 + B).det‖ = (∏ i ∈ Finset.range (n - l), sv (1 + B) i) *
      ∏ i ∈ Finset.range l, sv (1 + B) (n - l + i) := by
    rw [norm_det_eq_prod_sv, ← Finset.prod_range_add, Nat.sub_add_cancel hl]
  have h := mul_le_mul_of_nonneg_left hlow (Finset.prod_nonneg (s := Finset.range (n - l))
    fun i _ => exterior_sv_nonneg (1 + B) i)
  rw [← hsplit] at h
  calc ∏ i ∈ Finset.range (n - l), sv (1 + B) i
      = 2 ^ l * ((∏ i ∈ Finset.range (n - l), sv (1 + B) i) * (1 / 2) ^ l) := by
        rw [mul_left_comm, ← mul_pow]
        norm_num
    _ ≤ 2 ^ l * ‖(1 + B).det‖ := mul_le_mul_of_nonneg_left h (by positivity)

/-- A product shifted by `k` places: `a_{i+k} ≤ b_i`. -/
private theorem exterior_prod_shift_le (a b : ℕ → ℝ) (k m : ℕ) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a (i + k) ≤ b i) : ∏ i ∈ Finset.range m, a i ≤
      (∏ i ∈ Finset.range (min m k), a i) * ∏ i ∈ Finset.range (m - k), b i := by
  rcases le_total m k with h | h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, Finset.prod_range_zero, mul_one]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right h, Nat.add_sub_cancel_left, Finset.prod_range_add]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ha _) fun i _ => ?_)
      (Finset.prod_nonneg fun i _ => ha i)
    rw [add_comm]
    exact hab i

/-- A step of the recursion: a shift of `k` places costs `b ^ k`, `b` a bound on the norm. -/
private theorem exterior_prod_step {n n' : ℕ} (M' : Matrix (Fin n') (Fin n') ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (k m : ℕ) {b : ℝ} (hb : 1 ≤ b) (hM' : ‖M'‖ ≤ b)
    (hk : ∀ i, sv M' (i + k) ≤ sv M i) :
    ∏ i ∈ Finset.range m, sv M' i ≤ b ^ k * ∏ i ∈ Finset.range (m - k), sv M i := by
  refine (exterior_prod_shift_le _ _ k m (exterior_sv_nonneg M') hk).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => exterior_sv_nonneg _ _))
  calc ∏ i ∈ Finset.range (min m k), sv M' i ≤ ∏ _i ∈ Finset.range (min m k), b :=
        Finset.prod_le_prod₀ (fun _ _ => exterior_sv_nonneg _ _) fun _ _ =>
          (exterior_sv_le_norm _ _).trans hM'
    _ = b ^ min m k := by simp
    _ ≤ b ^ k := pow_le_pow_right₀ hb (min_le_right _ _)

/-- `x ≲ √(1 + x²) - 1` above `1/16`. -/
private theorem exterior_high {s : ℝ} (hs : 1 / 16 < s) : s ≤ 33 * (√(1 + s ^ 2) - 1) := by
  have h : (s + 33) / 33 ≤ √(1 + s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- `x² ≲ √(1 + x²) - 1` below `1/16`. -/
private theorem exterior_low {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1 / 16) :
    s ^ 2 ≤ 3 * (√(1 + s ^ 2) - 1) := by
  have h3 : s ^ 2 ≤ 3 := by nlinarith
  have h : (s ^ 2 + 3) / 3 ≤ √(1 + s ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg s)])
  linarith

/-- The splitting `Z = Z_hi + Z_lo` at singular value `1/16` of §32: the rank of `Z_hi`, its
trace against a diagonal, the norm and the Hilbert–Schmidt norm of `Z_lo`. -/
private theorem exterior_split {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (X : ℝ)
    (hX : smoothTrace Z ≤ X) (D' : Fin n → ℂ) (hD : ∀ i, ‖D' i‖ ≤ 4) :
    ∃ (k : ℕ) (Zh : Matrix (Fin n) (Fin n) ℂ), Zh.rank ≤ k ∧ (k : ℝ) ≤ 528 * X ∧
      ∑ i ∈ Finset.range k, sv Z i ≤ 33 * X ∧ ‖Z - Zh‖ ≤ 1 / 16 ∧
      ∑ i, ∑ j, ‖(Z - Zh) i j‖ ^ 2 ≤ 3 * X ∧ ‖(diagonal D' * Zh).trace‖ ≤ 4 * (33 * X) := by
  obtain ⟨U, hU, hW⟩ := exterior_frame Z
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  set F := (Finset.range n).filter fun i => 1 / 16 < sv Z i with hF
  set k := F.card with hkF
  have hFk : F = Finset.range k := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_range.2 ?_) (by simp [k])
    have hi' := Finset.mem_filter.1 hi
    have hsub : Finset.range (i + 1) ⊆ F := fun j hj => by
      rw [Finset.mem_range] at hj
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hi'.2.trans_le
        ((toEuclideanLin Z).singularValues_antitone (by omega : j ≤ i))⟩
      have := Finset.mem_range.1 hi'.1
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  have hhi : ∀ i < k, 1 / 16 < sv Z i := fun i hi =>
    (Finset.mem_filter.1 (show i ∈ F by rw [hFk]; exact Finset.mem_range.2 hi)).2
  have hkn : k ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  have hlo : ∀ i < n, k ≤ i → sv Z i ≤ 1 / 16 := fun i hi hki => by
    by_contra h
    have : i ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, not_le.1 h⟩
    rw [hFk, Finset.mem_range] at this
    omega
  have hf0 : ∀ i, 0 ≤ √(1 + sv Z i ^ 2) - 1 := fun i => by
    have : 1 ≤ √(1 + sv Z i ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg (sv Z i)])
    linarith
  have hsum : ∑ i ∈ Finset.range k, sv Z i ≤ 33 * X := by
    calc ∑ i ∈ Finset.range k, sv Z i
        ≤ ∑ i ∈ Finset.range k, 33 * (√(1 + sv Z i ^ 2) - 1) :=
          Finset.sum_le_sum fun i hi => exterior_high (hhi i (Finset.mem_range.1 hi))
      _ ≤ 33 * smoothTrace Z := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono hkn) fun i _ _ => hf0 i) (by norm_num)
      _ ≤ 33 * X := by gcongr
  have hk : (k : ℝ) ≤ 528 * X := by
    have : ∑ _i ∈ Finset.range k, (1 / 16 : ℝ) ≤ ∑ i ∈ Finset.range k, sv Z i :=
      Finset.sum_le_sum fun i hi => (hhi i (Finset.mem_range.1 hi)).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  set p : Fin n → ℂ := fun i => if (i : ℕ) < k then 1 else 0 with hp
  set q : Fin n → ℂ := fun i => if (i : ℕ) < k then 0 else 1 with hq
  set Zh := Z * U * diagonal p * Uᴴ with hZh
  set W := Z * U * diagonal q with hWq
  have hZl : Z - Zh = W * Uᴴ := by
    have hpq : diagonal q = 1 - diagonal p := by
      rw [← diagonal_one, diagonal_sub]
      congr 1
      funext i
      simp only [p, q]
      split_ifs <;> simp
    rw [hWq, hpq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc Z U Uᴴ, hUU,
      Matrix.mul_one]
  have hWW : Wᴴ * W = diagonal fun i : Fin n =>
      ((if (i : ℕ) < k then 0 else sv Z i ^ 2 : ℝ) : ℂ) := by
    rw [hWq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Z * U)ᴴ, hW,
      diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [q, Pi.star_apply]
    split_ifs <;> simp
  have hlo2 : ∀ i : Fin n, ¬(i : ℕ) < k → sv Z i ^ 2 ≤ (1 / 16) ^ 2 := fun i h =>
    pow_le_pow_left₀ (exterior_sv_nonneg _ _) (hlo i i.isLt (not_lt.1 h)) 2
  refine ⟨k, Zh, ?_, hk, hsum, ?_, ?_, ?_⟩
  · refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [rank_diagonal]
    have hlt : ∀ i : {i : Fin n // p i ≠ 0}, (i.val : ℕ) < k := fun i => by
      by_contra h
      exact i.property (ite_eq_right h)
    refine (Fintype.card_le_of_injective (fun i => (⟨i.val, hlt i⟩ : Fin k))
      fun a c h => ?_).trans_eq (Fintype.card_fin k)
    exact Subtype.ext (Fin.ext (congrArg Fin.val h :))
  · rw [hZl, CStarRing.norm_mul_mem_unitary _
      (show Uᴴ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) from Unitary.star_mem hU)]
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [sq ‖W‖, ← l2_opNorm_conjTranspose_mul_self, hWW]
    refine exterior_norm_diagonal_le _ (by positivity) fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_zero]
      positivity
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact hlo2 i h
  · have h := exterior_trace_gram (Z - Zh)
    rw [hZl, exterior_trace_unitary W Uᴴ (by rw [conjTranspose_conjTranspose, hUU']), hWW,
      trace_diagonal, ← Complex.ofReal_sum, ← hZl] at h
    rw [← Complex.ofReal_injective h]
    calc ∑ i : Fin n, (if (i : ℕ) < k then 0 else sv Z i ^ 2)
        ≤ ∑ i : Fin n, 3 * (√(1 + sv Z i ^ 2) - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with h
          · exact mul_nonneg (by norm_num) (hf0 i)
          · exact exterior_low (exterior_sv_nonneg _ _) (hlo i i.isLt (not_lt.1 h))
      _ = 3 * smoothTrace Z := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => √(1 + sv Z i ^ 2) - 1)]
          rfl
      _ ≤ 3 * X := by gcongr
  · have e : (diagonal D' * Zh).trace = ∑ i, (Uᴴ * diagonal D' * (Z * U)) i i * p i := by
      rw [hZh, ← Matrix.mul_assoc, trace_mul_comm]
      have : Uᴴ * (diagonal D' * (Z * U * diagonal p)) =
          Uᴴ * diagonal D' * (Z * U) * diagonal p := by
        simp only [Matrix.mul_assoc]
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, mul_diagonal]
    have hent : ∀ i : Fin n, ‖(Uᴴ * diagonal D' * (Z * U)) i i‖ ≤ 4 * sv Z i := fun i => by
      have h1 : ∑ j, ‖U j i‖ ^ 2 = 1 := by
        have h := exterior_gram_apply U i
        rw [hUU', one_apply_eq] at h
        exact_mod_cast h.symm
      have h2 : ∑ j, ‖(Z * U) j i‖ ^ 2 = sv Z i ^ 2 := by
        have h := exterior_gram_apply (Z * U) i
        rw [hW, diagonal_apply_eq] at h
        exact_mod_cast h.symm
      have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖U j i‖)
        (fun j => ‖(Z * U) j i‖)
      rw [h1, h2, Real.sqrt_one, one_mul, Real.sqrt_sq (exterior_sv_nonneg _ _)] at h3
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (b := ∑ j, 4 * (‖U j i‖ * ‖(Z * U) j i‖)) ?_
      · rw [mul_diagonal, conjTranspose_apply, norm_mul, norm_mul, norm_star]
        calc ‖U j i‖ * ‖D' j‖ * ‖(Z * U) j i‖ ≤ ‖U j i‖ * 4 * ‖(Z * U) j i‖ := by
              gcongr
              exact hD j
          _ = _ := by ring
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    have hF' : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(Uᴴ * diagonal D' * (Z * U)) i i * p i‖
        ≤ ∑ i : Fin n, (if (i : ℕ) < k then 4 * sv Z i else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [p]
          split_ifs
          · rw [mul_one]
            exact hent i
          · rw [mul_zero, norm_zero]
      _ = 4 * ∑ i ∈ Finset.range k, sv Z i := by
          rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 4 * sv Z i else 0),
            ← Finset.sum_filter, hF', Finset.mul_sum]
      _ ≤ 4 * (33 * X) := by gcongr

/-- (32.11) [growth:initial]: the initial matrix with all the errors. -/
private theorem exterior_initial {n : ℕ} (Z E : Matrix (Fin n) (Fin n) ℂ) (X : ℝ) (hX : 1 ≤ X)
    (hΦ : smoothTrace Z ≤ X) (hdiag : ∑ i, ‖Z i i‖ ≤ X) (hE : ‖E‖ ≤ 1 / 16)
    (hNE : n * ‖E‖ ≤ 1) (D' : Fin n → ℂ) (hD : ∀ i, ‖D' i‖ ≤ 4) (l : ℕ) :
    ∏ i ∈ Finset.range (n - l), sv (1 + diagonal D' * (Z + E)) i ≤
      2 ^ l * Real.exp (1000 * X) := by
  obtain ⟨k, Zh, hrank, hk, hsum, hlo, hHS, htr⟩ := exterior_split Z X hΦ D' hD
  have hDn : ‖diagonal D'‖ ≤ 4 := exterior_norm_diagonal_le _ (by norm_num) hD
  set B := diagonal D' * (Z - Zh + E) with hBd
  set A := 1 + diagonal D' * (Z + E) with hA
  have hAB : A - (1 + B) = diagonal D' * Zh := by
    rw [hA, hBd, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub]
    abel
  have hB : ‖B‖ ≤ 1 / 2 := by
    refine (norm_mul_le _ _).trans ?_
    have h := (norm_add_le (Z - Zh) E).trans (add_le_add hlo hE)
    calc ‖diagonal D'‖ * ‖Z - Zh + E‖ ≤ 4 * (1 / 16 + 1 / 16) :=
          mul_le_mul hDn h (norm_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hsv : ∀ i, sv A i ≤ Real.exp (1 / 4 + 4 * sv Z i) := fun i => by
    have h1 : sv A i ≤ 4 * sv Z i + 5 / 4 := by
      have e : diagonal D' * Z * 1 + (1 + diagonal D' * E) = A := by
        rw [hA, Matrix.mul_one, Matrix.mul_add]
        abel
      have h := sv_add_le (diagonal D' * Z * 1) (1 + diagonal D' * E) i 0
      rw [add_zero, e, sv_zero_eq_norm (1 + diagonal D' * E)] at h
      have h2 : sv (diagonal D' * Z * 1) i ≤ 4 * sv Z i :=
        (sv_mul_mul_le _ _ _ _).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul hDn (exterior_norm_one_le n) (norm_nonneg _) (by norm_num)).trans_eq
            (mul_one _)) (exterior_sv_nonneg _ _))
      have h3 : ‖1 + diagonal D' * E‖ ≤ 5 / 4 := by
        refine (norm_add_le _ _).trans ?_
        have := (norm_mul_le (diagonal D') E).trans
          (mul_le_mul hDn hE (norm_nonneg _) (by norm_num))
        linarith [exterior_norm_one_le n]
      linarith
    linarith [Real.add_one_le_exp (1 / 4 + 4 * sv Z i)]
  have h1st : ∏ i ∈ Finset.range (min (n - l) k), sv A i ≤ Real.exp (264 * X) := by
    calc ∏ i ∈ Finset.range (min (n - l) k), sv A i
        ≤ ∏ i ∈ Finset.range (min (n - l) k), Real.exp (1 / 4 + 4 * sv Z i) :=
          Finset.prod_le_prod₀ (fun _ _ => exterior_sv_nonneg _ _) fun i _ => hsv i
      _ = Real.exp (∑ i ∈ Finset.range (min (n - l) k), (1 / 4 + 4 * sv Z i)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (264 * X) := by
          refine Real.exp_le_exp.2 ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (min_le_right _ _)) fun i _ _ => ?_).trans ?_)
          · linarith [exterior_sv_nonneg Z i]
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
            linarith
  have h2nd : ∏ i ∈ Finset.range (n - l - k), sv (1 + B) i ≤
      2 ^ (l + k) * Real.exp (189 * X) := by
    have e : n - l - k = n - min n (l + k) := by omega
    rw [e]
    refine (exterior_omit_le B hB _ (min_le_left _ _)).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ one_le_two (min_le_right _ _)) ?_ (norm_nonneg _)
      (by positivity)
    refine (exterior_det_le B).trans (Real.exp_le_exp.2 ?_)
    have hdt : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        ‖(diagonal D' * M).trace‖ ≤ 4 * ∑ i, ‖M i i‖ := fun M => by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [diag_apply, diagonal_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hD i) (norm_nonneg _)
    have hBt : B.trace = (diagonal D' * Z).trace - (diagonal D' * Zh).trace +
        (diagonal D' * E).trace := by
      rw [hBd, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub]
    have h1 : (diagonal D' * Z).trace.re ≤ 4 * X :=
      (Complex.re_le_norm _).trans ((hdt Z).trans (by gcongr))
    have h2 : -(132 * X) ≤ (diagonal D' * Zh).trace.re := by
      have := (abs_le.1 (Complex.abs_re_le_norm (diagonal D' * Zh).trace)).1
      linarith
    have h3 : (diagonal D' * E).trace.re ≤ 4 := by
      have h : ∑ i, ‖E i i‖ ≤ 1 := by
        refine (Finset.sum_le_sum fun i _ => exterior_norm_entry_le E i i).trans ?_
        rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (Complex.re_le_norm _).trans ((hdt E).trans (by linarith))
    have hEHS : ∑ i, ∑ j, ‖E i j‖ ^ 2 ≤ 1 / 16 := by
      rw [← exterior_sum_sv_sq]
      refine (Finset.sum_le_sum fun (i : Fin n) _ =>
        pow_le_pow_left₀ (exterior_sv_nonneg E i) (exterior_sv_le_norm E i) 2).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq, ← mul_assoc]
      exact (mul_le_mul hNE hE (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hBHS : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ 96 * X + 2 := by
      have h : ∀ i j, ‖B i j‖ ^ 2 ≤ 32 * ‖(Z - Zh) i j‖ ^ 2 + 32 * ‖E i j‖ ^ 2 := by
        intro i j
        have hb : ‖B i j‖ ≤ 4 * (‖(Z - Zh) i j‖ + ‖E i j‖) := by
          rw [hBd, diagonal_mul, norm_mul, Matrix.add_apply]
          exact mul_le_mul (hD i) (norm_add_le _ _) (norm_nonneg _) (by norm_num)
        have := pow_le_pow_left₀ (norm_nonneg _) hb 2
        nlinarith [sq_nonneg (‖(Z - Zh) i j‖ - ‖E i j‖)]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hre : B.trace.re = (diagonal D' * Z).trace.re - (diagonal D' * Zh).trace.re +
        (diagonal D' * E).trace.re := by
      rw [hBt, Complex.add_re, Complex.sub_re]
    linarith
  have hrk : (A - (1 + B)).rank ≤ k := by
    rw [hAB]
    exact (rank_mul_le_right _ _).trans hrank
  have hshift : ∀ i, sv A (i + k) ≤ sv (1 + B) i := fun i => by
    have h := sv_add_rank_le A (A - (1 + B)) i k hrk
    rwa [sub_sub_cancel] at h
  have h2k : (2 : ℝ) ^ k ≤ Real.exp (528 * X) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ zero_le_two h2 k
      _ = Real.exp k := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ _ := Real.exp_le_exp.2 hk
  calc ∏ i ∈ Finset.range (n - l), sv A i
      ≤ (∏ i ∈ Finset.range (min (n - l) k), sv A i) *
          ∏ i ∈ Finset.range (n - l - k), sv (1 + B) i :=
        exterior_prod_shift_le _ _ k (n - l) (exterior_sv_nonneg A) hshift
    _ ≤ Real.exp (264 * X) * (2 ^ (l + k) * Real.exp (189 * X)) :=
        mul_le_mul h1st h2nd (Finset.prod_nonneg fun _ _ => exterior_sv_nonneg _ _)
          (Real.exp_pos _).le
    _ = 2 ^ l * (Real.exp (264 * X) * 2 ^ k * Real.exp (189 * X)) := by
        rw [pow_add]
        ring
    _ ≤ 2 ^ l * (Real.exp (264 * X) * Real.exp (528 * X) * Real.exp (189 * X)) := by gcongr
    _ ≤ 2 ^ l * Real.exp (1000 * X) := by
        rw [← Real.exp_add, ← Real.exp_add]
        gcongr
        linarith

/-- (32.11) and the recursion after it: exterior products at every order for a sequence `Z_0, …,
Z_J` with increments `L_h + E_h`. -/
theorem exterior_growth :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N J : ℕ) (Z L E : ℕ → Matrix (Fin N) (Fin N) ℂ) (r : ℕ → ℕ) (ρ : ℕ → ℝ)
      (X : ℝ), 1 ≤ X → smoothTrace (Z 0) ≤ X → ∑ i, ‖Z 0 i i‖ ≤ X →
      (∀ h < J, Z (h + 1) - Z h = L h + E h ∧ (L h).rank ≤ r h ∧
        Real.log (2 + ‖Z (h + 1)‖) ≤ ρ h) →
      ∑ h ∈ Finset.range J, ‖E h‖ ≤ 1 / 16 → N * ∑ h ∈ Finset.range J, ‖E h‖ ≤ 1 →
      ∀ D' : Fin N → ℂ, (∀ i, ‖D' i‖ ≤ 4) → ∀ q ≤ N,
        ∏ i ∈ Finset.range (N - q), sv (1 + diagonal D' * Z J) i ≤
          2 ^ q * Real.exp (C * (X + ∑ h ∈ Finset.range J, (r h : ℝ) * ρ h)) := by
  refine ⟨1000, by norm_num, fun N J Z L E r ρ X hX hΦ hdiag hstep hE hNE D' hD q hq => ?_⟩
  set Et := ∑ h ∈ Finset.range J, E h with hEt
  have hEt1 : ‖Et‖ ≤ 1 / 16 := (norm_sum_le _ _).trans hE
  have hEt2 : N * ‖Et‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans hNE
  set A : ℕ → Matrix (Fin N) (Fin N) ℂ :=
    fun h => 1 + diagonal D' * (Z 0 + Et + ∑ k ∈ Finset.range h, L k) with hA
  have htel : ∀ h ≤ J, Z h = Z 0 + (∑ k ∈ Finset.range h, L k) + ∑ k ∈ Finset.range h, E k := by
    intro h hh
    rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k hk =>
      (hstep k ((Finset.mem_range.1 hk).trans_le hh)).1.symm, Finset.sum_range_sub,
      add_sub_cancel]
  have hρ : ∀ h < J, Real.log 2 ≤ ρ h := fun h hh =>
    (Real.log_le_log two_pos (le_add_of_nonneg_right (norm_nonneg _))).trans (hstep h hh).2.2
  have hnorm : ∀ h < J, ‖A (h + 1)‖ ≤ Real.exp (3 * ρ h) := by
    intro h hh
    have e : Z 0 + Et + ∑ k ∈ Finset.range (h + 1), L k =
        Z (h + 1) + ∑ k ∈ Finset.Ico (h + 1) J, E k := by
      rw [htel (h + 1) hh, Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt hh), ← hEt]
      abel
    have hIco : ‖∑ k ∈ Finset.Ico (h + 1) J, E k‖ ≤ 1 / 16 :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
        fun _ _ _ => norm_nonneg _).trans hE)
    have hZ : 2 + ‖Z (h + 1)‖ ≤ Real.exp (ρ h) :=
      (Real.log_le_iff_le_exp (by positivity)).1 (hstep h hh).2.2
    have hA1 : ‖A (h + 1)‖ ≤ 1 + 4 * (‖Z (h + 1)‖ + 1 / 16) := by
      simp only [A, e]
      exact (norm_add_le _ _).trans (add_le_add (exterior_norm_one_le N)
        ((norm_mul_le _ _).trans (mul_le_mul (exterior_norm_diagonal_le _ (by norm_num) hD)
          ((norm_add_le _ _).trans (add_le_add le_rfl hIco)) (norm_nonneg _) (by norm_num))))
    have h4 : (4 : ℝ) ≤ Real.exp (ρ h) * Real.exp (ρ h) := by
      nlinarith [norm_nonneg (Z (h + 1))]
    have h3 : Real.exp (3 * ρ h) = Real.exp (ρ h) * Real.exp (ρ h) * Real.exp (ρ h) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (ρ h)).le
    linarith
  have hshift : ∀ h < J, ∀ i, sv (A (h + 1)) (i + r h) ≤ sv (A h) i := by
    intro h hh i
    have e : A (h + 1) - A h = diagonal D' * L h := by
      simp only [A, Finset.sum_range_succ, Matrix.mul_add]
      abel
    have hrk : (A (h + 1) - A h).rank ≤ r h := by
      rw [e]
      exact (rank_mul_le_right _ _).trans (hstep h hh).2.1
    have h' := sv_add_rank_le (A (h + 1)) (A (h + 1) - A h) i (r h) hrk
    rwa [sub_sub_cancel] at h'
  have hit : ∀ h ≤ J, ∀ m, ∏ i ∈ Finset.range m, sv (A h) i ≤
      Real.exp (3 * ∑ k ∈ Finset.range h, (r k : ℝ) * ρ k) *
        ∏ i ∈ Finset.range (m - ∑ k ∈ Finset.range h, r k), sv (A 0) i := by
    intro h
    induction h with
    | zero => intro _ m; simp
    | succ h ih =>
      intro hh m
      have hh' : h < J := hh
      have h0 : 1 ≤ Real.exp (3 * ρ h) := Real.one_le_exp (by
        have := hρ h hh'
        have := Real.log_pos one_lt_two
        linarith)
      refine (exterior_prod_step _ _ (r h) m h0 (hnorm h hh') (hshift h hh')).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih hh'.le (m - r h)) (by positivity)).trans_eq ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Real.exp_natCast_mul, ← mul_assoc,
        ← Real.exp_add, Nat.sub_sub, add_comm (r h)]
      congr 2
      ring
  set R := ∑ k ∈ Finset.range J, r k with hR
  set S := ∑ k ∈ Finset.range J, (r k : ℝ) * ρ k with hS
  have hAJ : 1 + diagonal D' * Z J = A J := by
    simp only [A]
    rw [htel J le_rfl, ← hEt]
    congr 2
    abel
  have hA0 : A 0 = 1 + diagonal D' * (Z 0 + Et) := by simp [A]
  have hRS : (R : ℝ) * Real.log 2 ≤ S := by
    rw [hR, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hρ k (Finset.mem_range.1 hk)) (Nat.cast_nonneg _)
  have hS0 : 0 ≤ S := (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)).trans hRS
  have h0 := exterior_initial (Z 0) Et X hX hΦ hdiag hEt1 hEt2 D' hD (min N (q + R))
  have e : N - q - R = N - min N (q + R) := by omega
  have h2 : (2 : ℝ) ^ (min N (q + R)) ≤ 2 ^ q * Real.exp S := by
    refine (pow_le_pow_right₀ one_le_two (min_le_right _ _)).trans ?_
    rw [pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (2 : ℝ) ^ R = Real.exp (R * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log two_pos]
    rw [this]
    exact Real.exp_le_exp.2 hRS
  rw [hAJ]
  refine (hit J le_rfl (N - q)).trans ?_
  rw [← hR, ← hS, e, hA0]
  refine (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans ?_
  calc Real.exp (3 * S) * (2 ^ (min N (q + R)) * Real.exp (1000 * X))
      ≤ Real.exp (3 * S) * (2 ^ q * Real.exp S * Real.exp (1000 * X)) := by gcongr
    _ = 2 ^ q * Real.exp (3 * S + S + 1000 * X) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ 2 ^ q * Real.exp (1000 * (X + S)) := by
        gcongr
        linarith

/-- one further site: a bordered matrix against its compression, a change of rank at most two. -/
theorem exterior_add_site :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (i₀ : Fin (N + 1))
      (Y ρ : ℝ), 0 ≤ Y → Real.log (2 + ‖A‖) ≤ ρ →
      (∀ q ≤ N, ∏ i ∈ Finset.range (N - q),
        sv (1 + A.submatrix i₀.succAbove i₀.succAbove) i ≤ 2 ^ q * Real.exp Y) →
      ∀ q ≤ N + 1, ∏ i ∈ Finset.range (N + 1 - q), sv (1 + A) i ≤
        2 ^ q * Real.exp (Y + C * ρ) := by
  refine ⟨3, by norm_num, fun N A i₀ Y ρ hY hρ hold q _ => ?_⟩
  set B := 1 + A.submatrix i₀.succAbove i₀.succAbove with hB
  set V : Matrix (Fin (N + 1)) (Fin N) ℂ :=
    (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ).submatrix id i₀.succAbove with hV
  set M := 1 + A with hM
  set R := M - V * B * Vᴴ with hR
  have hVV : Vᴴ * V = 1 := by
    rw [hV, conjTranspose_submatrix, conjTranspose_one,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
      submatrix_one _ Fin.succAbove_right_injective]
  have hVn : ‖V‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self V
    rw [hVV] at h
    nlinarith [exterior_norm_one_le N, norm_nonneg V]
  have hVBV : ∀ i, sv (V * B * Vᴴ) i ≤ sv B i := fun i => by
    refine (sv_mul_mul_le V B Vᴴ i).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_left (exterior_sv_nonneg _ _)
      ((mul_le_mul hVn hVn (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hVs : ∀ a b, (V * B * Vᴴ) (i₀.succAbove a) (i₀.succAbove b) = B a b := fun a b => by
    have h1 : ∀ x y, V (i₀.succAbove x) y = if x = y then 1 else 0 := fun x y => by
      simp [V, Matrix.one_apply, Fin.succAbove_right_injective.eq_iff]
    simp [Matrix.mul_apply, h1, apply_ite (star : ℂ → ℂ)]
  set R1 := vecMulVec (Pi.single i₀ 1) (fun b => R i₀ b) with hR1
  set R2 := vecMulVec (fun a => if a = i₀ then 0 else R a i₀) (Pi.single i₀ 1) with hR2
  have hRR : R = R1 + R2 := by
    ext a b
    rw [Matrix.add_apply, hR1, hR2, vecMulVec_apply, vecMulVec_apply]
    by_cases ha : a = i₀
    · subst ha
      simp
    by_cases hb : b = i₀
    · subst hb
      simp [ha]
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
    rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, zero_mul, mul_zero, add_zero, hR,
      Matrix.sub_apply, hVs]
    simp [M, B, Matrix.one_apply, Fin.succAbove_right_injective.eq_iff]
  have hshift : ∀ i, sv M (i + 2) ≤ sv B i := fun i => by
    have h1 := sv_add_rank_le M R1 (i + 1) 1 (rank_vecMulVec_le _ _)
    have h2 := sv_add_rank_le (M - R1) R2 i 1 (rank_vecMulVec_le _ _)
    have e : M - R1 - R2 = V * B * Vᴴ := by
      rw [sub_sub, ← hRR, hR, sub_sub_cancel]
    rw [e] at h2
    exact (h1.trans h2).trans (hVBV i)
  have hZ : 2 + ‖A‖ ≤ Real.exp ρ := (Real.log_le_iff_le_exp (by positivity)).1 hρ
  have h2 : (2 : ℝ) ≤ Real.exp ρ := (le_add_of_nonneg_right (norm_nonneg _)).trans hZ
  have hMn : ‖M‖ ≤ Real.exp ρ := by
    refine (norm_add_le _ _).trans (le_trans ?_ hZ)
    exact add_le_add ((exterior_norm_one_le _).trans one_le_two) le_rfl
  have hold' : ∏ i ∈ Finset.range (N - (q + 1)), sv B i ≤ 2 ^ (q + 1) * Real.exp Y := by
    by_cases h : q + 1 ≤ N
    · exact hold (q + 1) h
    · rw [Nat.sub_eq_zero_of_le (by omega), Finset.prod_range_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (Real.one_le_exp hY)
  have e : N + 1 - q - 2 = N - (q + 1) := by omega
  refine (exterior_prod_step M B 2 (N + 1 - q) (one_le_two.trans h2) hMn hshift).trans ?_
  rw [e]
  refine (mul_le_mul_of_nonneg_left hold' (by positivity)).trans ?_
  have h3 : Real.exp (Y + 3 * ρ) = Real.exp ρ ^ 2 * Real.exp ρ * Real.exp Y := by
    rw [← pow_succ, ← Real.exp_natCast_mul, ← Real.exp_add, add_comm]
    norm_num
  rw [h3, pow_succ (2 : ℝ) q]
  calc Real.exp ρ ^ 2 * (2 ^ q * 2 * Real.exp Y)
      = 2 ^ q * (Real.exp ρ ^ 2 * 2 * Real.exp Y) := by ring
    _ ≤ 2 ^ q * (Real.exp ρ ^ 2 * Real.exp ρ * Real.exp Y) := by gcongr

/-- the norm of a weighted compression from its entries. -/
theorem weightA_norm_le {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℝ) (D' : Fin N → ℂ)
    (Wm b : ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ Wm) (hC : ∀ i j, ‖C i j‖ ≤ b) (hD : ∀ i, ‖D' i‖ ≤ 4) :
    ‖diagonal D' * weightA w C‖ ≤ 4 * N * Wm * b := by
  have hent : ∀ i j, ‖(diagonal D' * weightA w C) i j‖ ≤ 4 * Wm * b := fun i j => by
    have hWm : 0 ≤ Wm := (hw i).1.trans (hw i).2
    have hb : 0 ≤ b := (norm_nonneg _).trans (hC i j)
    have hs : ∀ x, ‖((√(w x) : ℝ) : ℂ)‖ ≤ √Wm := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hw x).2
    have h : ‖weightA w C i j‖ ≤ √Wm * b * √Wm := by
      rw [weightA, rdiag, mul_diagonal, diagonal_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hs i) (hC i j) (norm_nonneg _) (Real.sqrt_nonneg _)) (hs j)
        (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb)
    have h' : √Wm * b * √Wm = Wm * b := by
      rw [mul_right_comm, Real.mul_self_sqrt hWm]
    rw [diagonal_mul, norm_mul, mul_assoc]
    exact mul_le_mul (hD i) (h.trans_eq h') (norm_nonneg _) (by norm_num)
  exact (exterior_norm_le_of_entries _ hent).trans_eq (by ring)

end Anderson2D.Growth
